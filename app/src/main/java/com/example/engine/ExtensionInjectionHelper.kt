package com.example.engine

import android.annotation.SuppressLint
import android.content.Context
import android.net.Uri
import android.util.Base64
import android.webkit.ConsoleMessage
import android.webkit.CookieManager
import android.webkit.JavascriptInterface
import android.webkit.RenderProcessGoneDetail
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import androidx.webkit.ProfileStore
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import com.example.model.InstalledExtension
import com.example.storage.ExtensionRepository
import java.io.ByteArrayInputStream
import java.io.File
import java.lang.ref.WeakReference
import java.util.Locale
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.launch
import okhttp3.Cookie
import okhttp3.CookieJar
import okhttp3.HttpUrl
import okhttp3.Request
import org.json.JSONArray
import org.json.JSONObject

class ExtensionInjectionHelper(
  private val context: Context,
  private val extensionRepo: ExtensionRepository,
) {
  companion object {
    private val ES_MODULE_REGEX =
      Regex(
        "(?:^|[;\\n\\r{}])\\s*(?:import\\s*(?:[\\w*$]+(?:\\s*,|\\s+from)|\\{|\\*|['\"])|export\\s+(?:default|const|let|var|function|async\\s+function|class|\\{|\\*))|\\bimport\\.meta\\b"
      )

    fun stripCommentsAndStringsForModuleCheck(js: String): String {
      val sb = StringBuilder(js.length)
      var i = 0
      val n = js.length
      while (i < n) {
        val c = js[i]
        if (c == '/' && i + 1 < n && js[i + 1] == '/') {
          i += 2
          while (i < n && js[i] != '\n' && js[i] != '\r') i++
        } else if (c == '/' && i + 1 < n && js[i + 1] == '*') {
          i += 2
          while (i + 1 < n && !(js[i] == '*' && js[i + 1] == '/')) i++
          i += 2
        } else if (c == '\'' || c == '"' || c == '`') {
          val q = c
          sb.append(q)
          i++
          while (i < n) {
            val ch = js[i]
            if (ch == '\\') {
              i += 2
              continue
            }
            if (ch == q) {
              i++
              break
            }
            i++
          }
          sb.append(q)
        } else {
          sb.append(c)
          i++
        }
      }
      return sb.toString()
    }

    fun looksLikeEsModule(js: String): Boolean {
      if (js.isBlank()) return false
      return ES_MODULE_REGEX.containsMatchIn(stripCommentsAndStringsForModuleCheck(js))
    }

    fun computeFrameId(url: String, isTopFrame: Boolean = false): Int {
      if (isTopFrame) return 0
      var hash = 0
      for (ch in url) {
        hash = ((hash shl 5) - hash) + ch.code
      }
      val absHash = if (hash == Int.MIN_VALUE) 0 else kotlin.math.abs(hash)
      return (absHash % 900000) + 100
    }

    fun extractExtUrlTarget(urlString: String): Pair<String, String>? {
      val s = urlString.trim()
      if (s.isEmpty()) return null
      val withoutHash = s.substringBefore('#')
      val withoutQuery = withoutHash.substringBefore('?')
      val schemeEnd = withoutQuery.indexOf("://")
      if (schemeEnd <= 0) return null
      val scheme = withoutQuery.substring(0, schemeEnd).lowercase(Locale.US)
      val rest = withoutQuery.substring(schemeEnd + 3)
      val slashIdx = rest.indexOf('/')
      val host = (if (slashIdx >= 0) rest.substring(0, slashIdx) else rest).lowercase(Locale.US)
      val relPath = (if (slashIdx >= 0) rest.substring(slashIdx + 1) else "").trimStart('/').removePrefix("./")
      return when {
        (scheme == "https" || scheme == "http") && host.startsWith("ext-") && host.endsWith(".local") -> {
          val extId = host.removePrefix("ext-").removeSuffix(".local")
          if (extId.isNotBlank() && relPath.isNotBlank()) extId to relPath else null
        }
        scheme == "chrome-extension" || scheme == "moz-extension" -> {
          if (host.isNotBlank() && relPath.isNotBlank()) host to relPath else null
        }
        else -> null
      }
    }

    fun resolveSlotFromTabId(tabId: Int): Int? =
      when {
        tabId in 1000..1003 -> tabId - 1000
        tabId >= 1000 && (tabId - 1000) % 100 == 0 && (tabId - 1000) / 100 in 0..3 -> (tabId - 1000) / 100
        tabId >= 1000 -> (tabId - 1000) % 4
        tabId in 0..3 -> tabId
        else -> null
      }
  }

  private val scope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
  private val extStorageDir = File(context.filesDir, "user_ext_storage").apply { mkdirs() }
  private val extStores = ConcurrentHashMap<String, ConcurrentHashMap<String, String>>()
  private val extSessionStores = ConcurrentHashMap<String, ConcurrentHashMap<String, String>>()

  private val bgContainer = FrameLayout(context)
  private val bgWebViews = ConcurrentHashMap<String, WebView>()
  private val bgReadyFlags = ConcurrentHashMap<String, Boolean>()
  private val pendingBgMessages = ConcurrentHashMap<String, ConcurrentLinkedQueue<PendingBgMessage>>()
  private val pendingBgPorts = ConcurrentHashMap<String, ConcurrentLinkedQueue<PendingBgPortEvent>>()
  private val offscreenWebViews = ConcurrentHashMap<String, WebView>()
  private val offscreenReadyFlags = ConcurrentHashMap<String, Boolean>()
  private val pageWebViewRefs = arrayOfNulls<WeakReference<WebView>>(4)
  private val pageUrlRefs = Array(4) { "about:blank" }
  private val pageStatusRefs = Array(4) { "complete" }
  private val pageRunningRefs = BooleanArray(4) { false }
  private val activeSlotIndex = AtomicInteger(0)
  private val slotUserAgents = Array(4) { "" }
  private var activePopupRef: WeakReference<Pair<String, WebView>>? = null

  private data class SubframeMeta(
    val frameId: Int,
    val url: String,
    val updatedAt: Long,
  )

  private data class FrameMailboxEvent(
    val seq: Long,
    val act: String,
    val extId: String,
    val a: String,
    val b: String,
    val c: String,
    val createdAt: Long = System.currentTimeMillis(),
  )

  private val slotFrames = Array(4) { ConcurrentHashMap<Int, SubframeMeta>() }
  private val frameEventSeq = AtomicLong(1L)
  private val slotFrameEvents = Array(4) { ConcurrentLinkedQueue<FrameMailboxEvent>() }

  private data class PendingBgMessage(
    val slotIndex: Int,
    val reqId: String,
    val msgJson: String,
    val senderUrl: String,
    val frameId: Int = -1,
  )

  private data class PendingBgPortEvent(
    val kind: String,
    val portId: String,
    val slotIndex: Int,
    val nameOrJson: String,
    val senderUrl: String,
    val frameId: Int = -1,
  )

  private data class PendingDispatch(
    val extId: String,
    val slotIndex: Int,
    val remaining: AtomicInteger,
    val resolved: AtomicBoolean = AtomicBoolean(false),
  )

  private val pendingDispatches = ConcurrentHashMap<String, PendingDispatch>()
  private val resolvedPageReplies = ConcurrentHashMap<String, String>()
  private val resolvedFetchReplies = ConcurrentHashMap<String, String>()
  private val tabReplyTargets = ConcurrentHashMap<String, String>() // reqId -> extId
  private val activeTabPortIds = ConcurrentHashMap<String, Int>() // portId -> slotIndex

  var onExtensionLog: ((slotIndex: Int, message: String) -> Unit)? = null
  var cookieProvider: ((slotIndex: Int, url: String) -> String)? = null

  private fun resolveInstalledExtension(extId: String, relPath: String): InstalledExtension? {
    val all = extensionRepo.extensions.value
    all.firstOrNull { it.id.equals(extId, ignoreCase = true) }?.let { return it }
    if (relPath.isNotBlank()) {
      for (ext in all) {
        if (ext.enabled && extensionRepo.readExtensionBytes(ext, relPath) != null) {
          return ext
        }
      }
    }
    return null
  }

  fun resolveExtensionNavigationUrl(urlString: String): String? {
    val trimmed = urlString.trim()
    val lower = trimmed.lowercase(Locale.US)
    if (!lower.startsWith("chrome-extension://") && !lower.startsWith("moz-extension://")) return null
    val target = extractExtUrlTarget(trimmed) ?: return null
    val resolvedExt = resolveInstalledExtension(target.first, target.second) ?: return null
    val rawAfterHost = trimmed.substringAfter("://").substringAfter("/", "")
    val qIdx = rawAfterHost.indexOf('?')
    val hIdx = rawAfterHost.indexOf('#')
    val splitIdx = listOf(qIdx, hIdx).filter { it >= 0 }.minOrNull()
    val pathPart = if (splitIdx != null) rawAfterHost.substring(0, splitIdx) else rawAfterHost
    val tail = if (splitIdx != null) rawAfterHost.substring(splitIdx) else ""
    val cleanPath = Uri.decode(pathPart).trimStart('/').removePrefix("./")
    return "https://ext-${resolvedExt.id}.local/$cleanPath$tail"
  }

  fun getBackgroundContainer(): FrameLayout = bgContainer

  fun registerPageWebView(slotIndex: Int, webView: WebView?) {
    if (slotIndex in pageWebViewRefs.indices) {
      pageWebViewRefs[slotIndex] = if (webView != null) WeakReference(webView) else null
      if (webView == null) {
        pageUrlRefs[slotIndex] = "about:blank"
        pageStatusRefs[slotIndex] = "complete"
      }
    }
  }

  fun updatePageUrl(slotIndex: Int, url: String) {
    if (slotIndex in pageUrlRefs.indices && url.isNotBlank()) {
      pageUrlRefs[slotIndex] = url
    }
  }

  fun updateSlotMeta(
    slotIndex: Int,
    url: String? = null,
    status: String? = null,
    isRunning: Boolean? = null,
  ) {
    if (slotIndex !in pageUrlRefs.indices) return
    if (!url.isNullOrBlank()) pageUrlRefs[slotIndex] = url
    if (!status.isNullOrBlank()) pageStatusRefs[slotIndex] = status
    if (isRunning != null) {
      pageRunningRefs[slotIndex] = isRunning
      if (isRunning) activeSlotIndex.set(slotIndex)
    }
  }

  fun updateSlotUserAgent(slotIndex: Int, userAgent: String) {
    if (slotIndex in slotUserAgents.indices && userAgent.isNotBlank()) {
      slotUserAgents[slotIndex] = userAgent
    }
  }

  fun clearSlotFrames(slotIndex: Int) {
    if (slotIndex in slotFrames.indices) {
      slotFrames[slotIndex].clear()
    }
    if (slotIndex in slotFrameEvents.indices) {
      slotFrameEvents[slotIndex].clear()
    }
  }

  private fun recordAndNotifySubframe(slotIndex: Int, url: String) {
    if (slotIndex !in slotFrames.indices || !url.startsWith("http")) return
    val frameId = computeFrameId(url, isTopFrame = false)
    slotFrames[slotIndex][frameId] = SubframeMeta(frameId, url, System.currentTimeMillis())
    val tabId = 1000 + slotIndex
    val js =
      "window.__userExtNotifySubframeNav && window.__userExtNotifySubframeNav($tabId, $frameId, ${JSONObject.quote(url)});"
    for (wv in bgWebViews.values) {
      wv.post { wv.evaluateJavascript(js, null) }
    }
    for (wv in offscreenWebViews.values) {
      wv.post { wv.evaluateJavascript(js, null) }
    }
    activePopupRef?.get()?.second?.let { pwv ->
      pwv.post { pwv.evaluateJavascript(js, null) }
    }
  }

  private fun enqueueFrameEvent(
    slotIndex: Int,
    act: String,
    extId: String,
    p1: String,
    p2: String = "",
    p3: String = "",
  ): Long {
    val seq = frameEventSeq.incrementAndGet()
    if (slotIndex in slotFrameEvents.indices) {
      val q = slotFrameEvents[slotIndex]
      q.add(FrameMailboxEvent(seq, act, extId, p1, p2, p3))
      while (q.size > 120) q.poll()
    }
    return seq
  }

  fun notifyTabUpdated(slotIndex: Int, status: String, url: String) {
    if (slotIndex !in pageUrlRefs.indices) return
    pageUrlRefs[slotIndex] = url.ifBlank { pageUrlRefs[slotIndex] }
    pageStatusRefs[slotIndex] = status
    val tabId = 1000 + slotIndex
    val isAct = (slotIndex == resolveActiveSlot())
    val changeInfo = JSONObject().apply {
      put("status", status)
      if (url.isNotBlank()) put("url", url)
    }
    val tabObj = JSONObject().apply {
      put("id", tabId)
      put("windowId", 1)
      put("index", slotIndex)
      put("active", isAct)
      put("status", status)
      put("url", pageUrlRefs[slotIndex])
    }
    val js =
      "window.__userExtNotifyTabUpdated && window.__userExtNotifyTabUpdated($tabId, ${JSONObject.quote(changeInfo.toString())}, ${JSONObject.quote(tabObj.toString())});"
    for (wv in bgWebViews.values) {
      wv.post { wv.evaluateJavascript(js, null) }
    }
    for (wv in offscreenWebViews.values) {
      wv.post { wv.evaluateJavascript(js, null) }
    }
    activePopupRef?.get()?.second?.let { pwv ->
      pwv.post { pwv.evaluateJavascript(js, null) }
    }
  }

  private fun resolveActiveSlot(): Int {
    val cur = activeSlotIndex.get()
    if (cur in pageUrlRefs.indices && pageRunningRefs[cur]) return cur
    val firstRunning = pageRunningRefs.indexOfFirst { it }
    if (firstRunning >= 0) return firstRunning
    val firstNonBlank = pageUrlRefs.indexOfFirst { it.startsWith("http") }
    return if (firstNonBlank >= 0) firstNonBlank else 0
  }

  fun createPageBridge(): UserExtGlobalPageBridge = UserExtGlobalPageBridge()

  @SuppressLint("SetJavaScriptEnabled")
  fun syncBackgroundRunners() {
    val active =
      extensionRepo.extensions.value.filter {
        it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }
    val activeIds = active.map { it.id }.toSet()

    for (existingId in bgWebViews.keys.toList()) {
      if (existingId !in activeIds) {
        bgReadyFlags.remove(existingId)
        offscreenReadyFlags.remove(existingId)
        pendingBgMessages.remove(existingId)
        pendingBgPorts.remove(existingId)
        bgWebViews.remove(existingId)?.let { wv ->
          bgContainer.removeView(wv)
          runCatching {
            wv.stopLoading()
            wv.destroy()
          }
        }
        closeOffscreenWebView(existingId)
      }
    }

    for (ext in active) {
      if (bgWebViews.containsKey(ext.id)) continue
      runCatching {
        bgReadyFlags[ext.id] = false
        val wv = createWorkerContextWebView(ext, markBgReadyOnFinish = true)
        bgWebViews[ext.id] = wv
        bgContainer.addView(wv, FrameLayout.LayoutParams(1, 1))

        val shimTag =
          "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = true, isExtContext = true, slotIndex = -1))}</script>"
        val bgPage = ext.backgroundPage
        val (baseUrl, html) =
          if (!bgPage.isNullOrBlank()) {
            val rawPage =
              extensionRepo.readExtensionFile(ext, bgPage).orEmpty()
                .replace(
                  Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
                  "",
                )
            val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
            val headMatch = headRegex.find(rawPage)
            val patched =
              if (headMatch != null) {
                rawPage.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
              } else {
                "$shimTag$rawPage"
              }
            "https://ext-${ext.id}.local/${bgPage.trimStart('/')}" to patched
          } else {
            val scriptsHtml =
              ext.backgroundScripts.joinToString("\n") { rel ->
                val cleanRel = rel.trimStart('/').removePrefix("./")
                val js = extensionRepo.readExtensionFile(ext, cleanRel).orEmpty()
                val looksLikeModule = ext.backgroundModule || looksLikeEsModule(js)
                if (looksLikeModule) {
                  "<script type=\"module\" src=\"https://ext-${ext.id}.local/$cleanRel\"></script>"
                } else {
                  "<script src=\"https://ext-${ext.id}.local/$cleanRel\"></script>"
                }
              }
            val generated =
              """
              <!DOCTYPE html><html><head><meta charset="utf-8">
              $shimTag
              </head><body>
              $scriptsHtml
              </body></html>
              """.trimIndent()
            "https://ext-${ext.id}.local/background.html" to generated
          }

        wv.loadDataWithBaseURL(baseUrl, html, "text/html", "UTF-8", null)
        onExtensionLog?.invoke(resolveActiveSlot(), "[Ext:${ext.name}] Background runtime started")
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  private fun createWorkerContextWebView(
    ext: InstalledExtension,
    markBgReadyOnFinish: Boolean = false,
    markOffscreenReadyOnFinish: Boolean = false,
  ): WebView {
    return WebView(context).apply {
      setBackgroundColor(0x00000000)
      if (WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)) {
        runCatching {
          val workerProfile = ProfileStore.getInstance().getOrCreateProfile("meta_workers")
          WebViewCompat.setProfile(this, workerProfile.name)
        }
      }
      settings.apply {
        javaScriptEnabled = true
        domStorageEnabled = true
        @Suppress("DEPRECATION")
        databaseEnabled = true
        allowFileAccess = true
        allowContentAccess = true
        cacheMode = WebSettings.LOAD_NO_CACHE
        mixedContentMode = WebSettings.MIXED_CONTENT_COMPATIBILITY_MODE
        javaScriptCanOpenWindowsAutomatically = true
        mediaPlaybackRequiresUserGesture = false
        val baseUa = userAgentString ?: ""
        userAgentString = baseUa.replace("; wv)", ")").replace(" wv", "")
      }
      addJavascriptInterface(UserExtBridge(ext.id), "__UserExtBridge")
      webChromeClient =
        object : WebChromeClient() {
          override fun onConsoleMessage(consoleMessage: ConsoleMessage): Boolean {
            if (consoleMessage.messageLevel() == ConsoleMessage.MessageLevel.ERROR) {
              onExtensionLog?.invoke(
                resolveActiveSlot(),
                "[Ext:${ext.name}] ${consoleMessage.message()} (line ${consoleMessage.lineNumber()})",
              )
            }
            return super.onConsoleMessage(consoleMessage)
          }
        }
      webViewClient =
        object : WebViewClient() {
          override fun shouldInterceptRequest(
            view: WebView,
            request: WebResourceRequest,
          ): WebResourceResponse? {
            maybeInterceptExtensionResource(request)?.let { return it }
            return maybeInterceptExtContextExternalRequest(request)
          }

          override fun onPageFinished(view: WebView, url: String?) {
            super.onPageFinished(view, url)
            if (markBgReadyOnFinish) {
              view.postDelayed(
                {
                  if (bgWebViews[ext.id] === view && bgReadyFlags[ext.id] != true) {
                    bgReadyFlags[ext.id] = true
                    flushPendingBgMessages(ext.id)
                    flushPendingBgPorts(ext.id)
                    onExtensionLog?.invoke(resolveActiveSlot(), "[Ext:${ext.name}] Background ready")
                  }
                },
                80L,
              )
            }
            if (markOffscreenReadyOnFinish) {
              view.postDelayed(
                {
                  if (offscreenWebViews[ext.id] === view) {
                    offscreenReadyFlags[ext.id] = true
                  }
                },
                80L,
              )
            }
          }

          override fun onRenderProcessGone(
            view: WebView,
            detail: RenderProcessGoneDetail,
          ): Boolean {
            onExtensionLog?.invoke(
              resolveActiveSlot(),
              "[Ext:${ext.name}] Background worker renderer restarted (didCrash=${detail.didCrash()})",
            )
            bgContainer.post {
              if (bgWebViews[ext.id] === view) {
                bgWebViews.remove(ext.id)
                bgReadyFlags[ext.id] = false
                bgContainer.removeView(view)
                runCatching { view.destroy() }
                syncBackgroundRunners()
              } else if (offscreenWebViews[ext.id] === view) {
                offscreenWebViews.remove(ext.id)
                bgContainer.removeView(view)
                runCatching { view.destroy() }
              }
            }
            return true
          }
        }
    }
  }

  private fun openOffscreenWebView(extId: String, relUrl: String) {
    val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return
    bgContainer.post {
      closeOffscreenWebView(extId)
      runCatching {
        val cleanRel =
          extractExtUrlTarget(relUrl)?.second?.let { Uri.decode(it) }
            ?: Uri.decode(
              relUrl.substringAfter("ext-$extId.local/", relUrl).substringBefore('?').substringBefore('#'),
            ).trimStart('/').removePrefix("./")
        val rawHtml =
          extensionRepo.readExtensionFile(ext, cleanRel).orEmpty()
            .replace(
              Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
              "",
            )
        val shimTag =
          "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = false, isExtContext = true, slotIndex = -1))}</script>"
        val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
        val headMatch = headRegex.find(rawHtml)
        val patched =
          if (headMatch != null) {
            rawHtml.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
          } else {
            "$shimTag$rawHtml"
          }
        offscreenReadyFlags[extId] = false
        val offWv = createWorkerContextWebView(ext, markOffscreenReadyOnFinish = true)
        offscreenWebViews[extId] = offWv
        bgContainer.addView(offWv, FrameLayout.LayoutParams(1, 1))
        offWv.loadDataWithBaseURL("https://ext-$extId.local/$cleanRel", patched, "text/html", "UTF-8", null)
        onExtensionLog?.invoke(resolveActiveSlot(), "[Ext:${ext.name}] Offscreen document loaded ($cleanRel)")
      }
    }
  }

  private fun closeOffscreenWebView(extId: String) {
    offscreenReadyFlags.remove(extId)
    offscreenWebViews.remove(extId)?.let { wv ->
      bgContainer.post {
        bgContainer.removeView(wv)
        runCatching {
          wv.stopLoading()
          wv.destroy()
        }
      }
    }
  }

  private fun maybeInterceptExtContextExternalRequest(request: WebResourceRequest): WebResourceResponse? {
    if (!request.method.equals("GET", ignoreCase = true)) return null
    val url = request.url?.toString().orEmpty()
    if (!url.startsWith("http://") && !url.startsWith("https://")) return null
    if (extractExtUrlTarget(url) != null) return null
    val origin = request.requestHeaders["Origin"] ?: request.requestHeaders["origin"] ?: ""
    if (!origin.lowercase(Locale.US).startsWith("https://ext-")) return null

    return runCatching {
      val slotIdx = resolveActiveSlot()
      val hMap = mutableMapOf<String, String>()
      for ((k, v) in request.requestHeaders) {
        if (!k.equals("Accept-Encoding", ignoreCase = true) && !k.equals("Host", ignoreCase = true)) {
          hMap[k] = v
        }
      }
      if (hMap.keys.none { it.equals("Cookie", ignoreCase = true) }) {
        val ck = cookieProvider?.invoke(slotIdx, url).orEmpty()
        if (ck.isNotBlank()) hMap["Cookie"] = ck
      }
      if (hMap.keys.none { it.equals("User-Agent", ignoreCase = true) }) {
        slotUserAgents.getOrNull(slotIdx)?.takeIf { it.isNotBlank() }?.let { hMap["User-Agent"] = it }
      }
      val resp = NativeHttpClient.execute(url, "GET", hMap, "")
      val ct = resp.headers["content-type"] ?: "application/octet-stream"
      val mime = ct.substringBefore(';').trim().ifBlank { "application/octet-stream" }
      val enc = if (mime.startsWith("text/") || mime.contains("javascript") || mime.contains("json")) "UTF-8" else null
      val corsHdrs =
        mapOf(
          "Access-Control-Allow-Origin" to origin,
          "Access-Control-Allow-Credentials" to "true",
          "Access-Control-Expose-Headers" to "*",
          "Cross-Origin-Resource-Policy" to "cross-origin",
          "Content-Length" to resp.bodyBytes.size.toString(),
          "Vary" to "Origin",
        )
      WebResourceResponse(
        mime,
        enc,
        if (resp.status in 200..599) resp.status else 200,
        resp.statusText.ifBlank { "OK" },
        corsHdrs,
        ByteArrayInputStream(resp.bodyBytes),
      )
    }.getOrNull()
  }

  private fun buildSameOriginWorkerPreamble(extId: String): String {
    val origin = "https://ext-$extId.local"
    return """
      (function(){
        if (self.__metaExtWorkerInit) return;
        self.__metaExtWorkerInit = true;
        self.__EXT_ID = ${JSONObject.quote(extId)};
        self.__EXT_ORIGIN = ${JSONObject.quote(origin)};
        var _norm = function(u) {
          var s = String(u || '');
          return s.replace(/^(?:chrome|moz)-extension:\/\/[^/]+\//i, self.__EXT_ORIGIN + '/');
        };
        self.chrome = self.chrome || {
          runtime: {
            id: self.__EXT_ID,
            getURL: function(p){ return self.__EXT_ORIGIN + '/' + String(p || '').replace(/^(?:\.?\/)+/, ''); }
          }
        };
        self.browser = self.browser || self.chrome;
        var _bridgePort = null;
        var _bridgeQueue = [];
        var _pendingBridge = {};
        var _bseq = 1;
        var _flushQ = function() {
          if (!_bridgePort) return;
          while (_bridgeQueue.length) {
            try { _bridgePort.postMessage(_bridgeQueue.shift()); } catch(_){ break; }
          }
        };
        self.addEventListener('message', function(ev) {
          if (ev && ev.data && ev.data.__metaExtInitPort && ev.ports && ev.ports[0]) {
            _bridgePort = ev.ports[0];
            _bridgePort.onmessage = function(m) {
              var md = m && m.data;
              if (!md || !md.__metaExtWorkerFetchRes) return;
              var cb = _pendingBridge[md.reqId];
              if (!cb) return;
              delete _pendingBridge[md.reqId];
              if (md.ok) cb.resolve(md.data);
              else cb.reject(new Error(md.error || 'Worker fetch failed'));
            };
            _flushQ();
            if (typeof ev.stopImmediatePropagation === 'function') ev.stopImmediatePropagation();
          }
        });
        var _u8FromB64 = function(b64) {
          if (!b64) return new Uint8Array(0);
          var bin = atob(b64);
          var a = new Uint8Array(bin.length);
          for (var i = 0; i < bin.length; i++) a[i] = bin.charCodeAt(i);
          return a;
        };
        var _u8ToB64 = function(u8) {
          var p = [];
          for (var i = 0; i < u8.length; i += 0x8000) p.push(String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000)));
          return btoa(p.join(''));
        };
        var _bridgeFetch = function(u, ini, extId, extRel) {
          return new Promise(function(resolve, reject) {
            var reqId = 'wb_' + (_bseq++);
            _pendingBridge[reqId] = {
              resolve: function(d) {
                try {
                  var bytes = _u8FromB64(d.bodyBase64 || '');
                  var hdrs = new Headers();
                  if (d.headers) Object.keys(d.headers).forEach(function(k){ try { hdrs.append(k, String(d.headers[k])); } catch(_){} });
                  if (!hdrs.has('content-type') && d.contentType) hdrs.set('content-type', d.contentType);
                  var ns = (d.status === 204 || d.status === 205 || d.status === 304);
                  resolve(new Response(ns ? null : bytes, { status: d.status || 200, statusText: d.statusText || 'OK', headers: hdrs }));
                } catch(e) { reject(e); }
              },
              reject: reject
            };
            var hdrObj = {};
            if (ini && ini.headers) {
              if (typeof Headers !== 'undefined' && ini.headers instanceof Headers) ini.headers.forEach(function(v, k){ hdrObj[k] = v; });
              else if (typeof ini.headers === 'object') Object.assign(hdrObj, ini.headers);
            }
            var sendReq = function(bt, bb) {
              var msg = { __metaExtWorkerFetchReq: true, reqId: reqId, url: u, method: (ini && ini.method) || 'GET', headersObj: hdrObj, bodyText: bt, bodyBase64: bb, extId: extId || '', extRel: extRel || '' };
              if (_bridgePort) _bridgePort.postMessage(msg);
              else _bridgeQueue.push(msg);
            };
            var b = ini && ini.body;
            if (b === undefined || b === null) sendReq('', '');
            else if (typeof b === 'string') sendReq(b, '');
            else if (b instanceof ArrayBuffer) sendReq('', _u8ToB64(new Uint8Array(b)));
            else if (ArrayBuffer.isView(b)) sendReq('', _u8ToB64(new Uint8Array(b.buffer, b.byteOffset, b.byteLength)));
            else if (typeof Blob !== 'undefined' && b instanceof Blob) b.arrayBuffer().then(function(ab){ sendReq('', _u8ToB64(new Uint8Array(ab))); });
            else sendReq(String(b), '');
          });
        };
        var _origFetch = self.fetch;
        self.fetch = function(inp, ini) {
          var ru = typeof inp === 'string' ? inp : ((inp && (inp.url || inp.href)) || String(inp || ''));
          var nu = _norm(ru);
          if (nu.indexOf('://') < 0 && nu.indexOf('data:') !== 0 && nu.indexOf('blob:') !== 0) {
            try { nu = new URL(nu, self.location.href).href; } catch(_){}
          }
          if (nu.indexOf(self.__EXT_ORIGIN) === 0) {
            var nextInp = (nu !== ru) ? ((typeof Request !== 'undefined' && inp instanceof Request) ? new Request(nu, inp) : nu) : inp;
            return _origFetch(nextInp, ini);
          }
          if (nu.indexOf('http') === 0) {
            return _bridgeFetch(nu, ini).catch(function(){ return _origFetch(inp, ini); });
          }
          return _origFetch(inp, ini);
        };
        if (typeof self.XMLHttpRequest === 'function') {
          var _origOpen = self.XMLHttpRequest.prototype.open;
          self.XMLHttpRequest.prototype.open = function(m, ru) {
            var args = Array.prototype.slice.call(arguments);
            args[1] = _norm(ru);
            return _origOpen.apply(this, args);
          };
        }
        if (typeof self.importScripts === 'function') {
          var _origImp = self.importScripts.bind(self);
          self.importScripts = function() {
            var args = [];
            for (var i = 0; i < arguments.length; i++) args.push(_norm(arguments[i]));
            return _origImp.apply(self, args);
          };
        }
      })();
    """.trimIndent() + "\n"
  }

  fun maybeInterceptExtensionResource(request: WebResourceRequest): WebResourceResponse? {
    val uri = request.url ?: return null
    val target = extractExtUrlTarget(uri.toString()) ?: return null
    val extId = target.first
    val relPath = Uri.decode(target.second)

    val reqOrigin = request.requestHeaders["Origin"] ?: request.requestHeaders["origin"]
    val corsHeaders =
      if (!reqOrigin.isNullOrBlank() && reqOrigin != "null") {
        mapOf(
          "Access-Control-Allow-Origin" to reqOrigin,
          "Access-Control-Allow-Credentials" to "true",
          "Access-Control-Allow-Methods" to "GET, POST, HEAD, OPTIONS",
          "Access-Control-Allow-Headers" to "*",
          "Access-Control-Expose-Headers" to "*",
          "Cross-Origin-Resource-Policy" to "cross-origin",
          "Vary" to "Origin",
        )
      } else {
        mapOf(
          "Access-Control-Allow-Origin" to "*",
          "Access-Control-Allow-Methods" to "GET, POST, HEAD, OPTIONS",
          "Access-Control-Allow-Headers" to "*",
          "Access-Control-Expose-Headers" to "*",
          "Cross-Origin-Resource-Policy" to "cross-origin",
        )
      }
    if (request.method.equals("OPTIONS", ignoreCase = true)) {
      return WebResourceResponse("text/plain", "utf-8", 204, "No Content", corsHeaders, ByteArrayInputStream(ByteArray(0)))
    }

    val ext = resolveInstalledExtension(extId, relPath) ?: return null
    val bytes = extensionRepo.readExtensionBytes(ext, relPath) ?: return null
    val mime = guessMimeType(relPath)
    val finalBytes =
      when {
        mime == "text/html" -> {
          val rawHtml =
            bytes.toString(Charsets.UTF_8)
              .replace(
                Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
                "",
              )
          val shimTag =
            "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = false, isExtContext = true, slotIndex = -1))}</script>"
          val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
          val headMatch = headRegex.find(rawHtml)
          val patched =
            if (headMatch != null) {
              rawHtml.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
            } else {
              "$shimTag$rawHtml"
            }
          patched.toByteArray(Charsets.UTF_8)
        }
        mime == "application/javascript" && uri.getQueryParameter("_extw") == "1" -> {
          val preamble = buildSameOriginWorkerPreamble(ext.id).toByteArray(Charsets.UTF_8)
          preamble + bytes
        }
        else -> bytes
      }
    val encoding = if (mime.startsWith("text/") || mime == "application/javascript" || mime == "application/json") "UTF-8" else null
    val fullHeaders = corsHeaders + ("Content-Length" to finalBytes.size.toString())
    val streamBytes = if (request.method.equals("HEAD", ignoreCase = true)) ByteArray(0) else finalBytes
    return WebResourceResponse(mime, encoding, 200, "OK", fullHeaders, ByteArrayInputStream(streamBytes))
  }

  fun injectMatchingScripts(webView: WebView, url: String, runAt: String, slotIndex: Int) {
    val matches = extensionRepo.matchingRulesForUrl(url, runAtFilter = runAt)
    if (matches.isEmpty()) return

    val groupedByExt = matches.groupBy { it.first }
    for ((ext, rules) in groupedByExt) {
      val cssList = rules.flatMap { it.second.cssFiles }.distinct()
      val jsList = rules.flatMap { it.second.jsFiles }.distinct()
      if (cssList.isEmpty() && jsList.isEmpty()) continue

      val shimAndCss = StringBuilder()
      shimAndCss.append(buildExtensionShimJs(ext, isBackground = false, isExtContext = false, slotIndex = slotIndex)).append("\n")
      if (cssList.isNotEmpty()) {
        shimAndCss.append("(function(){\n")
        for (cssRel in cssList) {
          val css = extensionRepo.readExtensionFile(ext, cssRel) ?: continue
          val safeCssKey = "${ext.id}_${cssRel}".replace(Regex("[^a-zA-Z0-9_]"), "_")
          shimAndCss.append(
            """
            try {
              if (!document.getElementById('__userExtCss_$safeCssKey')) {
                var s = document.createElement('style');
                s.id = '__userExtCss_$safeCssKey';
                s.textContent = ${JSONObject.quote(css)};
                (document.head || document.documentElement).appendChild(s);
              }
            } catch(e){}
            """.trimIndent()
          ).append("\n")
        }
        shimAndCss.append("})();")
      }
      webView.evaluateJavascript(shimAndCss.toString(), null)

      for (jsRel in jsList) {
        val rawJs = extensionRepo.readExtensionFile(ext, jsRel) ?: continue
        val sanitizedJs = rawJs.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
        val safeJsKey = "${ext.id}_${jsRel}".replace(Regex("[^a-zA-Z0-9_]"), "_")
        val extIdQuoted = JSONObject.quote(ext.id)
        if (looksLikeEsModule(rawJs)) {
          val cleanRel = jsRel.trimStart('/').removePrefix("./")
          val modLoader =
            """
            (function(){
              var runKey = '__userExtRan_$safeJsKey';
              if (window[runKey]) return;
              window[runKey] = true;
              try {
                if (window.__metaExtChrome && window.__metaExtChrome[$extIdQuoted]) {
                  window.chrome = window.__metaExtChrome[$extIdQuoted];
                  window.browser = window.chrome;
                }
                var sc = document.createElement('script');
                sc.type = 'module';
                sc.src = 'https://ext-${ext.id}.local/$cleanRel';
                sc.onerror = function() {
                  try {
                    if (window.__UserExtGlobalBridge && window.__UserExtGlobalBridge.logMsg) {
                      window.__UserExtGlobalBridge.logMsg($slotIndex, ${JSONObject.quote(ext.name)}, 'Module load failed ($jsRel)');
                    }
                  } catch(_){}
                };
                (document.head || document.documentElement).appendChild(sc);
              } catch(e){}
            })();
            """.trimIndent()
          webView.evaluateJavascript(modLoader, null)
        } else {
          val directScript =
            """
            (function(){
              var runKey = '__userExtRan_$safeJsKey';
              if (window[runKey]) return;
              window[runKey] = true;
              var chrome = (window.__metaExtChrome && window.__metaExtChrome[$extIdQuoted]) || window.chrome;
              var browser = chrome;
              try {
            $sanitizedJs
              } catch(e) {
                try {
                  if (window.__UserExtGlobalBridge && window.__UserExtGlobalBridge.logMsg) {
                    window.__UserExtGlobalBridge.logMsg($slotIndex, ${JSONObject.quote(ext.name)}, 'Content script error ($jsRel): ' + (e && e.message || e));
                  }
                } catch(_){}
              }
            })();
            """.trimIndent()
          webView.evaluateJavascript(directScript, null)
        }
      }
    }
  }

  fun maybeInterceptSubframeForExtensions(
    request: WebResourceRequest,
    cookieManager: CookieManager,
    slotIndex: Int,
  ): WebResourceResponse? {
    if (request.isForMainFrame) return null
    if (!request.method.equals("GET", ignoreCase = true)) return null
    val url = request.url?.toString().orEmpty()
    val accept = request.requestHeaders["Accept"] ?: request.requestHeaders["accept"] ?: ""
    val lower = url.lowercase(Locale.US)
    val pathOnly = (request.url?.path ?: "").lowercase(Locale.US)

    val isNonDocSubresource =
      pathOnly.endsWith(".js") ||
        pathOnly.endsWith(".mjs") ||
        pathOnly.endsWith(".css") ||
        pathOnly.endsWith(".png") ||
        pathOnly.endsWith(".jpg") ||
        pathOnly.endsWith(".jpeg") ||
        pathOnly.endsWith(".gif") ||
        pathOnly.endsWith(".webp") ||
        pathOnly.endsWith(".svg") ||
        pathOnly.endsWith(".woff") ||
        pathOnly.endsWith(".woff2") ||
        pathOnly.endsWith(".wasm") ||
        pathOnly.endsWith(".mp3") ||
        pathOnly.endsWith(".wav") ||
        pathOnly.endsWith(".ogg") ||
        pathOnly.contains("/recaptcha/api2/payload") ||
        pathOnly.contains("/recaptcha/enterprise/payload") ||
        pathOnly.contains("/recaptcha/api2/reload") ||
        pathOnly.contains("/recaptcha/enterprise/reload") ||
        pathOnly.contains("/recaptcha/api2/userverify") ||
        pathOnly.contains("/recaptcha/enterprise/userverify") ||
        pathOnly.contains("/recaptcha/api2/clr") ||
        pathOnly.contains("/recaptcha/enterprise/clr") ||
        pathOnly.contains("/recaptcha/api2/replaceimage") ||
        pathOnly.contains("/recaptcha/enterprise/replaceimage") ||
        pathOnly.contains("/recaptcha/api2/log") ||
        pathOnly.contains("/recaptcha/enterprise/log") ||
        pathOnly.contains("/recaptcha/api2/webworker") ||
        pathOnly.contains("/recaptcha/enterprise/webworker")
    if (isNonDocSubresource) return null

    val isDocPath =
      pathOnly.contains("/recaptcha/") ||
        lower.contains("fbsbx.com/captcha") ||
        lower.contains("facebook.com/captcha") ||
        lower.contains("meta.com/captcha") ||
        lower.contains("hcaptcha.com") ||
        lower.contains("challenges.cloudflare.com")
    val isNoiseAdFrame =
      !isDocPath && (
        lower.contains("doubleclick.net") ||
          lower.contains("/activityi;") ||
          lower.contains("googletagmanager.com") ||
          lower.contains("googlesyndication.com") ||
          lower.contains("googleadservices.com") ||
          lower.contains("fbthirdpartypixel.com") ||
          lower.contains("/pagead/") ||
          lower.contains("/tr/?")
      )
    if (isNoiseAdFrame) return null

    val looksHtml =
      accept.contains("text/html", ignoreCase = true) ||
        isDocPath
    if (!looksHtml) return null

    val fetchUrl = extensionRepo.rewriteUrlForDnr(url, "sub_frame")
    val allFrameRules =
      (extensionRepo.matchingRulesForUrl(fetchUrl, runAtFilter = null, requireAllFrames = true) +
        extensionRepo.matchingRulesForUrl(url, runAtFilter = null, requireAllFrames = true))
        .distinctBy { it.first.id to it.second }
    val activeExts = extensionRepo.extensions.value.filter { it.enabled }
    if (allFrameRules.isEmpty() && (!isDocPath || activeExts.isEmpty())) return null

    return runCatching {
      val reqBuilder = Request.Builder().url(fetchUrl)
      var hasUa = false
      var hasLang = false
      var hasAccept = false
      for ((k, v) in request.requestHeaders) {
        if (
          !k.equals("Accept-Encoding", ignoreCase = true) &&
            !k.equals("Host", ignoreCase = true) &&
            !k.equals("Content-Length", ignoreCase = true) &&
            !k.equals("Connection", ignoreCase = true) &&
            !k.equals("Cookie", ignoreCase = true)
        ) {
          if (k.equals("User-Agent", ignoreCase = true)) hasUa = true
          if (k.equals("Accept-Language", ignoreCase = true)) hasLang = true
          if (k.equals("Accept", ignoreCase = true)) hasAccept = true
          runCatching { reqBuilder.header(k, v) }
        }
      }
      if (!hasUa) {
        val fallbackUa =
          slotUserAgents.getOrNull(slotIndex)?.takeIf { it.isNotBlank() }
            ?: "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36"
        reqBuilder.header("User-Agent", fallbackUa)
      }
      if (!hasLang) {
        reqBuilder.header("Accept-Language", "en-US,en;q=0.9")
      }
      if (!hasAccept) {
        reqBuilder.header("Accept", "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8")
      }
      val frameCookieJar =
        object : CookieJar {
          override fun loadForRequest(url: HttpUrl): List<Cookie> {
            val raw =
              cookieManager.getCookie(url.toString())?.takeIf { it.isNotBlank() }
                ?: cookieManager.getCookie(fetchUrl)
                ?: ""
            if (raw.isBlank()) return emptyList()
            return raw.split(";").mapNotNull { part ->
              val trimmed = part.trim()
              val eq = trimmed.indexOf('=')
              if (eq <= 0) return@mapNotNull null
              val name = trimmed.substring(0, eq).trim()
              val value = trimmed.substring(eq + 1).trim()
              if (name.isEmpty()) return@mapNotNull null
              runCatching {
                Cookie.Builder()
                  .name(name)
                  .value(value)
                  .domain(url.host)
                  .path("/")
                  .build()
              }.getOrNull()
            }
          }

          override fun saveFromResponse(url: HttpUrl, cookies: List<Cookie>) {
            val u = url.toString()
            for (c in cookies) {
              runCatching { cookieManager.setCookie(u, c.toString()) }
            }
          }
        }
      NativeHttpClient.client
        .newBuilder()
        .cookieJar(frameCookieJar)
        .build()
        .newCall(reqBuilder.build())
        .execute()
        .use { resp ->
        val finalUrl = resp.request.url.toString()
        for (sc in resp.headers("Set-Cookie")) {
          if (sc.isNotBlank()) {
            cookieManager.setCookie(url, sc)
            if (fetchUrl != url) cookieManager.setCookie(fetchUrl, sc)
            if (finalUrl != fetchUrl && finalUrl != url) cookieManager.setCookie(finalUrl, sc)
          }
        }
        val contentType = resp.header("Content-Type").orEmpty()
        if (!resp.isSuccessful || !contentType.contains("text/html", ignoreCase = true)) {
          if (isDocPath) {
            onExtensionLog?.invoke(
              slotIndex,
              "[ExtFrame] Skipped ${Uri.parse(fetchUrl).path ?: fetchUrl}: HTTP ${resp.code} ($contentType)",
            )
          }
          return@use null
        }
        val rawHtml = resp.body?.string() ?: return@use null
        // Strip meta CSP so extension captcha solver scripts, WASM, and workers execute inside iframe
        val html =
          rawHtml.replace(
            Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
            "",
          )

        val startPayload = StringBuilder()
        val bodyEndPayload = StringBuilder()

        if (allFrameRules.isEmpty()) {
          if (lower.contains("recaptcha") || lower.contains("hcaptcha") || lower.contains("challenges.cloudflare")) {
            onExtensionLog?.invoke(slotIndex, "[ExtFrame] No active extension rules matched ${Uri.parse(fetchUrl).path ?: fetchUrl}")
          }
          // Outer captcha wrapper frame (e.g. fbsbx.com/captcha): inject lightweight postMessage relay so nested reCAPTCHA frames stay connected
          startPayload.append(
            "<script>(function(){if(window.__metaExtRelayOnly)return;window.__metaExtRelayOnly=true;window.addEventListener('message',function(ev){var d=ev&&ev.data;if(!d||!d.__metaExtForward)return;for(var k=0;k<window.frames.length;k++){try{window.frames[k].postMessage(d,'*');}catch(_){}}});})();</script>"
          )
        } else {
          for ((ext, rules) in allFrameRules.groupBy { it.first }) {
            val startRules = rules.filter { it.second.runAt == "document_start" }
            val endRules = rules.filter { it.second.runAt == "document_end" }
            val idleRules = rules.filter { it.second.runAt != "document_start" && it.second.runAt != "document_end" }

            // Always emit the extension shim in <head> first so document_start and late listeners exist early
            startPayload.append("<script>")
            startPayload.append(safeInlineScript(buildExtensionShimJs(ext, isBackground = false, isExtContext = false, slotIndex = slotIndex)))
            startPayload.append("</script>")

            if (startRules.isNotEmpty()) {
              startPayload.append(
                buildSubframeExternalBlock(
                  ext = ext,
                  cssFiles = startRules.flatMap { it.second.cssFiles }.distinct(),
                  jsFiles = startRules.flatMap { it.second.jsFiles }.distinct(),
                  defer = false,
                  waitForLoad = false,
                  slotIndex = slotIndex,
                )
              )
            }
            if (endRules.isNotEmpty()) {
              bodyEndPayload.append(
                buildSubframeExternalBlock(
                  ext = ext,
                  cssFiles = endRules.flatMap { it.second.cssFiles }.distinct(),
                  jsFiles = endRules.flatMap { it.second.jsFiles }.distinct(),
                  defer = true,
                  waitForLoad = false,
                  slotIndex = slotIndex,
                )
              )
            }
            if (idleRules.isNotEmpty()) {
              bodyEndPayload.append(
                buildSubframeExternalBlock(
                  ext = ext,
                  cssFiles = idleRules.flatMap { it.second.cssFiles }.distinct(),
                  jsFiles = idleRules.flatMap { it.second.jsFiles }.distinct(),
                  defer = false,
                  waitForLoad = true,
                  slotIndex = slotIndex,
                )
              )
            }
            onExtensionLog?.invoke(slotIndex, "[Ext:${ext.name}] Active in frame: ${Uri.parse(fetchUrl).path ?: fetchUrl}")
          }
        }

        var modified = html
        if (startPayload.isNotEmpty()) {
          val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
          val headMatch = headRegex.find(modified)
          modified =
            if (headMatch != null) {
              modified.replaceRange(headMatch.range, "${headMatch.value}$startPayload")
            } else {
              "$startPayload$modified"
            }
        }
        if (bodyEndPayload.isNotEmpty()) {
          val bodyRegex = Regex("</body\\s*>", RegexOption.IGNORE_CASE)
          val bodyMatch = bodyRegex.findAll(modified).lastOrNull()
          modified =
            if (bodyMatch != null) {
              modified.replaceRange(bodyMatch.range, "$bodyEndPayload${bodyMatch.value}")
            } else {
              "$modified$bodyEndPayload"
            }
        }

        if (allFrameRules.isNotEmpty() || isDocPath) {
          recordAndNotifySubframe(slotIndex, finalUrl)
        }

        WebResourceResponse(
          "text/html",
          "UTF-8",
          200,
          "OK",
          emptyMap(),
          ByteArrayInputStream(modified.toByteArray(Charsets.UTF_8)),
        )
      }
    }.onFailure { t ->
      onExtensionLog?.invoke(slotIndex, "[ExtFrame] Error loading subframe: ${t.message}")
    }.getOrNull()
  }

  private fun safeInlineScript(js: String): String =
    js.replace("</script", "<\\/script", ignoreCase = true)

  private fun buildSubframeExternalBlock(
    ext: InstalledExtension,
    cssFiles: List<String>,
    jsFiles: List<String>,
    defer: Boolean,
    waitForLoad: Boolean,
    slotIndex: Int,
  ): String = buildString {
    val extIdQuoted = JSONObject.quote(ext.id)
    append("<script>try{if(window.__metaExtChrome&&window.__metaExtChrome[$extIdQuoted]){window.chrome=window.__metaExtChrome[$extIdQuoted];window.browser=window.chrome;}}catch(e){}</script>")
    for (cssRel in cssFiles) {
      val cleanCss = cssRel.trimStart('/').removePrefix("./")
      if (cleanCss.isNotBlank()) {
        append("<link rel=\"stylesheet\" href=\"https://ext-${ext.id}.local/$cleanCss\">")
      }
    }
    if (waitForLoad) {
      val entries = JSONArray()
      for (jsRel in jsFiles) {
        val cleanJs = jsRel.trimStart('/').removePrefix("./")
        if (cleanJs.isNotBlank()) {
          val raw = extensionRepo.readExtensionFile(ext, cleanJs).orEmpty()
          entries.put(
            JSONObject().apply {
              put("src", "https://ext-${ext.id}.local/$cleanJs")
              put("module", looksLikeEsModule(raw))
            }
          )
        }
      }
      if (entries.length() > 0) {
        val loaderJs =
          """
          (function(){
            var list = ${entries};
            var started = false;
            var run = function() {
              if (started) return;
              started = true;
              try {
                if (window.__metaExtChrome && window.__metaExtChrome[$extIdQuoted]) {
                  window.chrome = window.__metaExtChrome[$extIdQuoted];
                  window.browser = window.chrome;
                }
              } catch(_){}
              var idx = 0;
              var next = function() {
                if (idx >= list.length) return;
                var item = list[idx++];
                var sc = document.createElement('script');
                sc.async = false;
                if (item.module) sc.type = 'module';
                sc.src = item.src;
                sc.onload = function() {
                  try {
                    if (window.__metaExtChrome && window.__metaExtChrome[$extIdQuoted]) {
                      window.chrome = window.__metaExtChrome[$extIdQuoted];
                      window.browser = window.chrome;
                    }
                  } catch(_){}
                  next();
                };
                sc.onerror = function() {
                  try {
                    if (window.__UserExtGlobalBridge && window.__UserExtGlobalBridge.logMsg) {
                      window.__UserExtGlobalBridge.logMsg($slotIndex, ${JSONObject.quote(ext.name)}, 'Failed loading subframe script: ' + item.src);
                    }
                  } catch(_){}
                  next();
                };
                (document.head || document.documentElement || document.body).appendChild(sc);
              };
              next();
            };
            if (document.readyState === 'complete') {
              setTimeout(run, 10);
            } else {
              window.addEventListener('load', function(){ setTimeout(run, 10); }, { once: true });
              if (document.readyState === 'interactive') {
                setTimeout(run, 400);
              } else {
                document.addEventListener('DOMContentLoaded', function(){ setTimeout(run, 400); }, { once: true });
              }
            }
          })();
          """.trimIndent()
        append("<script>${safeInlineScript(loaderJs)}</script>")
      }
    } else {
      val deferAttr = if (defer) " defer" else ""
      for (jsRel in jsFiles) {
        val cleanJs = jsRel.trimStart('/').removePrefix("./")
        if (cleanJs.isNotBlank()) {
          val raw = extensionRepo.readExtensionFile(ext, cleanJs).orEmpty()
          val typeAttr = if (looksLikeEsModule(raw)) " type=\"module\"" else ""
          append("<script$typeAttr$deferAttr src=\"https://ext-${ext.id}.local/$cleanJs\"></script>")
        }
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  fun createPopupWebView(ext: InstalledExtension): WebView {
    return WebView(context).apply {
      setBackgroundColor(0xFF111827.toInt())
      if (WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)) {
        runCatching {
          val workerProfile = ProfileStore.getInstance().getOrCreateProfile("meta_workers")
          WebViewCompat.setProfile(this, workerProfile.name)
        }
      }
      settings.apply {
        javaScriptEnabled = true
        domStorageEnabled = true
        @Suppress("DEPRECATION")
        databaseEnabled = true
        allowFileAccess = true
        allowContentAccess = true
        cacheMode = WebSettings.LOAD_NO_CACHE
        setSupportZoom(false)
        builtInZoomControls = false
        displayZoomControls = false
        val baseUa = userAgentString ?: ""
        userAgentString = baseUa.replace("; wv)", ")").replace(" wv", "")
      }
      addJavascriptInterface(UserExtBridge(ext.id), "__UserExtBridge")
      webChromeClient =
        object : WebChromeClient() {
          override fun onConsoleMessage(consoleMessage: ConsoleMessage): Boolean {
            if (consoleMessage.messageLevel() == ConsoleMessage.MessageLevel.ERROR) {
              onExtensionLog?.invoke(resolveActiveSlot(), "[Popup:${ext.name}] ${consoleMessage.message()}")
            }
            return super.onConsoleMessage(consoleMessage)
          }
        }
      webViewClient =
        object : WebViewClient() {
          override fun shouldInterceptRequest(
            view: WebView,
            request: WebResourceRequest,
          ): WebResourceResponse? {
            return maybeInterceptExtensionResource(request)
          }

          override fun onPageStarted(view: WebView, url: String?, favicon: android.graphics.Bitmap?) {
            view.evaluateJavascript(
              buildExtensionShimJs(ext, isBackground = false, isExtContext = true, slotIndex = -1),
              null,
            )
          }
        }
      activePopupRef = WeakReference(ext.id to this)

      val popupRel = ext.popupPath ?: ext.optionsPath ?: "popup.html"
      val rawHtml =
        extensionRepo.readExtensionFile(ext, popupRel).orEmpty()
          .replace(
            Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy[\"']?[^>]*>", RegexOption.IGNORE_CASE),
            "",
          )
      val shimTag =
        "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = false, isExtContext = true, slotIndex = -1))}</script>"
      val headRegex = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE)
      val headMatch = headRegex.find(rawHtml)
      val patchedHtml =
        if (headMatch != null) {
          rawHtml.replaceRange(headMatch.range, "${headMatch.value}$shimTag")
        } else {
          "$shimTag$rawHtml"
        }
      val cleanRel = popupRel.trimStart('/').removePrefix("./")
      val baseUrl = "https://ext-${ext.id}.local/$cleanRel"
      loadDataWithBaseURL(baseUrl, patchedHtml, "text/html", "UTF-8", null)
    }
  }

  fun destroyAll() {
    for (wv in bgWebViews.values) {
      runCatching {
        bgContainer.removeView(wv)
        wv.stopLoading()
        wv.destroy()
      }
    }
    bgWebViews.clear()
    for (wv in offscreenWebViews.values) {
      runCatching {
        bgContainer.removeView(wv)
        wv.stopLoading()
        wv.destroy()
      }
    }
    offscreenWebViews.clear()
  }

  private fun getExtStore(extId: String): ConcurrentHashMap<String, String> {
    return extStores.getOrPut(extId) {
      val map = ConcurrentHashMap<String, String>()
      val file = File(extStorageDir, "$extId.json")
      if (file.exists()) {
        runCatching {
          val obj = JSONObject(file.readText(Charsets.UTF_8))
          val it = obj.keys()
          while (it.hasNext()) {
            val k = it.next()
            map[k] = obj.get(k).toString()
          }
        }
      }
      map
    }
  }

  private fun persistExtStore(extId: String, map: ConcurrentHashMap<String, String>) {
    scope.launch {
      runCatching {
        val obj = JSONObject()
        for ((k, v) in map) obj.put(k, v)
        File(extStorageDir, "$extId.json").writeText(obj.toString(), Charsets.UTF_8)
      }
    }
  }

  private fun getSessionStore(extId: String): ConcurrentHashMap<String, String> =
    extSessionStores.getOrPut(extId) { ConcurrentHashMap() }

  private fun performStorageGetFromMap(map: ConcurrentHashMap<String, String>, keysJson: String): String {
    val out = JSONObject()
    val trimmed = keysJson.trim()
    if (trimmed == "null" || trimmed.isEmpty()) {
      for ((k, v) in map) runCatching { out.put(k, parseVal(v)) }
      return out.toString()
    }
    val keys = mutableListOf<String>()
    if (trimmed.startsWith("[")) {
      val arr = JSONArray(trimmed)
      for (i in 0 until arr.length()) keys.add(arr.optString(i))
    } else if (trimmed.startsWith("{")) {
      val obj = JSONObject(trimmed)
      val it = obj.keys()
      while (it.hasNext()) {
        val k = it.next()
        keys.add(k)
        out.put(k, obj.get(k))
      }
    } else {
      keys.add(trimmed.trim('"'))
    }
    for (k in keys) {
      map[k]?.let { runCatching { out.put(k, parseVal(it)) } }
    }
    return out.toString()
  }

  private fun performStorageGet(extId: String, keysJson: String): String =
    performStorageGetFromMap(getExtStore(extId), keysJson)

  private fun performSessionStorageGet(extId: String, keysJson: String): String =
    performStorageGetFromMap(getSessionStore(extId), keysJson)

  private fun performStorageSet(extId: String, objJson: String) {
    val map = getExtStore(extId)
    val obj = runCatching { JSONObject(objJson) }.getOrNull() ?: return
    val changes = JSONObject()
    val it = obj.keys()
    while (it.hasNext()) {
      val k = it.next()
      val v = obj.get(k)
      val oldRaw = map[k]
      val newSerialized = if (v is String) JSONObject.quote(v) else v.toString()
      map[k] = newSerialized
      val changeEntry =
        JSONObject().apply {
          if (oldRaw != null) put("oldValue", parseVal(oldRaw))
          put("newValue", v)
        }
      changes.put(k, changeEntry)
    }
    persistExtStore(extId, map)
    broadcastStorageChanged(extId, changes.toString(), "local")
  }

  private fun performSessionStorageSet(extId: String, objJson: String) {
    val map = getSessionStore(extId)
    val obj = runCatching { JSONObject(objJson) }.getOrNull() ?: return
    val changes = JSONObject()
    val it = obj.keys()
    while (it.hasNext()) {
      val k = it.next()
      val v = obj.get(k)
      val oldRaw = map[k]
      val newSerialized = if (v is String) JSONObject.quote(v) else v.toString()
      map[k] = newSerialized
      val changeEntry =
        JSONObject().apply {
          if (oldRaw != null) put("oldValue", parseVal(oldRaw))
          put("newValue", v)
        }
      changes.put(k, changeEntry)
    }
    broadcastStorageChanged(extId, changes.toString(), "session")
  }

  private fun performStorageRemove(extId: String, keysJson: String) {
    val map = getExtStore(extId)
    val arr = runCatching { JSONArray(keysJson) }.getOrNull() ?: return
    val changes = JSONObject()
    for (i in 0 until arr.length()) {
      val k = arr.optString(i)
      val oldRaw = map.remove(k)
      if (oldRaw != null) {
        changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
      }
    }
    persistExtStore(extId, map)
    broadcastStorageChanged(extId, changes.toString(), "local")
  }

  private fun performSessionStorageRemove(extId: String, keysJson: String) {
    val map = getSessionStore(extId)
    val arr = runCatching { JSONArray(keysJson) }.getOrNull() ?: return
    val changes = JSONObject()
    for (i in 0 until arr.length()) {
      val k = arr.optString(i)
      val oldRaw = map.remove(k)
      if (oldRaw != null) {
        changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
      }
    }
    broadcastStorageChanged(extId, changes.toString(), "session")
  }

  private fun performStorageClear(extId: String) {
    val map = getExtStore(extId)
    val changes = JSONObject()
    for ((k, oldRaw) in map) {
      changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
    }
    map.clear()
    persistExtStore(extId, map)
    if (changes.length() > 0) {
      broadcastStorageChanged(extId, changes.toString(), "local")
    }
  }

  private fun performSessionStorageClear(extId: String) {
    val map = getSessionStore(extId)
    val changes = JSONObject()
    for ((k, oldRaw) in map) {
      changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
    }
    map.clear()
    if (changes.length() > 0) {
      broadcastStorageChanged(extId, changes.toString(), "session")
    }
  }

  private fun broadcastToFramesJs(
    action: String,
    extId: String,
    p1: String,
    p2: String = "",
    p3: String = "",
    evSeq: Long = 0L,
  ): String {
    return """
      (function(act, eid, a, b, c, seqId){
        if (seqId > 0) {
          window.__metaExtSeenEvSeq = window.__metaExtSeenEvSeq || {};
          window.__metaExtSeenEvSeq[seqId] = true;
        }
        if (act === 'storage' && window.__userExtNotifyStorageChanged) window.__userExtNotifyStorageChanged(eid, a, b);
        if (act === 'resolve' && window.__userExtResolvePageMsg) window.__userExtResolvePageMsg(eid, a, b);
        if (act === 'fetchResolve' && window.__userExtResolvePageFetch) window.__userExtResolvePageFetch(eid, a, b);
        if (act === 'contentMsg' && window.__userExtDispatchToContent) window.__userExtDispatchToContent(eid, a, b, c);
        if (act === 'portConnect' && window.__userExtOnPortConnectFromBg) window.__userExtOnPortConnectFromBg(eid, a, b, c);
        if (act === 'portMsg' && window.__userExtOnPortMessageFromBg) window.__userExtOnPortMessageFromBg(eid, a, b);
        if (act === 'portDisc' && window.__userExtOnPortDisconnectFromBg) window.__userExtOnPortDisconnectFromBg(eid, a);
        if (act === 'execScript' && window.__userExtExecScriptFromBg) window.__userExtExecScriptFromBg(eid, a, b, c);
        function relay(win){
          try {
            for (var i = 0; i < win.frames.length; i++) {
              try {
                win.frames[i].postMessage({ __metaExtForward: act, extId: eid, a: a, b: b, c: c, evSeq: seqId }, '*');
                relay(win.frames[i]);
              } catch(e){}
            }
          } catch(e){}
        }
        relay(window);
      })(${JSONObject.quote(action)}, ${JSONObject.quote(extId)}, ${JSONObject.quote(p1)}, ${JSONObject.quote(p2)}, ${JSONObject.quote(p3)}, $evSeq);
    """.trimIndent()
  }

  private fun broadcastStorageChanged(extId: String, changesJson: String, area: String = "local") {
    val bgJs =
      "window.__userExtNotifyStorageChanged && window.__userExtNotifyStorageChanged(${JSONObject.quote(extId)}, ${JSONObject.quote(changesJson)}, ${JSONObject.quote(area)});"
    bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(bgJs, null) } }
    offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(bgJs, null) } }
    activePopupRef?.get()?.let { (pExtId, pwv) ->
      if (pExtId == extId) {
        pwv.post { pwv.evaluateJavascript(bgJs, null) }
      }
    }
    for (idx in pageWebViewRefs.indices) {
      val wv = pageWebViewRefs[idx]?.get() ?: continue
      val evSeq = enqueueFrameEvent(idx, "storage", extId, changesJson, area)
      val pageJs = broadcastToFramesJs("storage", extId, changesJson, area, "", evSeq)
      wv.post { wv.evaluateJavascript(pageJs, null) }
    }
  }

  private fun flushPendingBgMessages(extId: String) {
    val queue = pendingBgMessages[extId] ?: return
    while (true) {
      val item = queue.poll() ?: break
      dispatchMessageToBackground(extId, item.slotIndex, item.reqId, item.msgJson, item.senderUrl, item.frameId)
    }
  }

  private fun flushPendingBgPorts(extId: String) {
    val queue = pendingBgPorts[extId] ?: return
    while (true) {
      val ev = queue.poll() ?: break
      when (ev.kind) {
        "connect" -> dispatchPortConnectToBg(extId, ev.slotIndex, ev.portId, ev.nameOrJson, ev.senderUrl, ev.frameId)
        "msg" -> dispatchPortMsgToBg(extId, ev.portId, ev.nameOrJson)
        "disc" -> dispatchPortDisconnectToBg(extId, ev.portId)
      }
    }
  }

  private fun dispatchMessageToBackground(
    extId: String,
    slotIndex: Int,
    reqId: String,
    msgJson: String,
    senderUrl: String,
    frameId: Int = -1,
  ) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    val hasBgSpec =
      extensionRepo.extensions.value.any {
        it.id == extId && it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }
    if (!isBgReady && offWv == null && (bgWv != null || hasBgSpec)) {
      pendingBgMessages.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgMessage(slotIndex, reqId, msgJson, senderUrl, frameId))
      if (bgWv == null) {
        bgContainer.post { syncBackgroundRunners() }
      }
      return
    }
    val targets = mutableListOf<WebView>()
    if (bgWv != null && isBgReady) targets.add(bgWv)
    if (offWv != null) targets.add(offWv)
    if (targets.isEmpty()) {
      resolvePageMessage(extId, slotIndex, reqId, "null")
      return
    }
    pendingDispatches[reqId] = PendingDispatch(extId, slotIndex, AtomicInteger(targets.size))
    val callJs =
      "window.__userExtDispatch && window.__userExtDispatch(${JSONObject.quote(reqId)}, $slotIndex, ${JSONObject.quote(msgJson)}, false, ${JSONObject.quote(senderUrl)}, $frameId);"
    for (target in targets) {
      target.post { target.evaluateJavascript(callJs, null) }
    }
  }

  private fun dispatchPortConnectToBg(
    extId: String,
    slotIndex: Int,
    portId: String,
    portName: String,
    senderUrl: String,
    frameId: Int = -1,
  ) {
    if (slotIndex in pageWebViewRefs.indices) {
      activeTabPortIds[portId] = slotIndex
    }
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    if (!isBgReady && offWv == null) {
      pendingBgPorts.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgPortEvent("connect", portId, slotIndex, portName, senderUrl, frameId))
      if (bgWv == null) bgContainer.post { syncBackgroundRunners() }
      return
    }
    val callJs =
      "window.__userExtOnPortConnect && window.__userExtOnPortConnect(${JSONObject.quote(portId)}, $slotIndex, ${JSONObject.quote(portName)}, ${JSONObject.quote(senderUrl)}, 0, $frameId);"
    if (bgWv != null && isBgReady) bgWv.post { bgWv.evaluateJavascript(callJs, null) }
    offWv?.let { it.post { it.evaluateJavascript(callJs, null) } }
  }

  private fun dispatchPortMsgToBg(extId: String, portId: String, msgJson: String) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    val isTabPort = activeTabPortIds.containsKey(portId)
    if (!isBgReady && offWv == null && !isTabPort) {
      pendingBgPorts.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgPortEvent("msg", portId, -1, msgJson, ""))
      return
    }
    val callJs =
      "window.__userExtOnPortMessage && window.__userExtOnPortMessage(${JSONObject.quote(portId)}, ${JSONObject.quote(msgJson)});"
    if (bgWv != null && isBgReady) bgWv.post { bgWv.evaluateJavascript(callJs, null) }
    offWv?.let { it.post { it.evaluateJavascript(callJs, null) } }
    if (isTabPort) {
      activePopupRef?.get()?.let { (pExtId, pwv) ->
        if (pExtId == extId) pwv.post { pwv.evaluateJavascript(callJs, null) }
      }
    }
  }

  private fun dispatchPortDisconnectToBg(extId: String, portId: String) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    val isTabPort = activeTabPortIds.remove(portId) != null
    if (!isBgReady && offWv == null && !isTabPort) {
      pendingBgPorts.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgPortEvent("disc", portId, -1, "", ""))
      return
    }
    val callJs =
      "window.__userExtOnPortDisconnect && window.__userExtOnPortDisconnect(${JSONObject.quote(portId)});"
    if (bgWv != null && isBgReady) bgWv.post { bgWv.evaluateJavascript(callJs, null) }
    offWv?.let { it.post { it.evaluateJavascript(callJs, null) } }
    if (isTabPort) {
      activePopupRef?.get()?.let { (pExtId, pwv) ->
        if (pExtId == extId) pwv.post { pwv.evaluateJavascript(callJs, null) }
      }
    }
  }

  private fun onWorkerReply(extId: String, slotIndex: Int, reqId: String, replyJson: String) {
    val dispatch = pendingDispatches[reqId]
    if (dispatch == null) {
      if (replyJson != "__NO_HANDLER__") {
        resolvePageMessage(extId, slotIndex, reqId, replyJson)
      }
      return
    }
    if (replyJson == "__NO_HANDLER__") {
      if (dispatch.remaining.decrementAndGet() <= 0 && dispatch.resolved.compareAndSet(false, true)) {
        pendingDispatches.remove(reqId)
        resolvePageMessage(extId, slotIndex, reqId, "null")
      }
    } else if (dispatch.resolved.compareAndSet(false, true)) {
      pendingDispatches.remove(reqId)
      resolvePageMessage(extId, slotIndex, reqId, replyJson)
    }
  }

  private fun resolvePageMessage(extId: String, slotIndex: Int, reqId: String, replyJson: String) {
    if (slotIndex in pageWebViewRefs.indices) {
      evictOldEntries(resolvedPageReplies)
      resolvedPageReplies[reqId] = replyJson
      val evSeq = enqueueFrameEvent(slotIndex, "resolve", extId, reqId, replyJson)
      val pageJs = broadcastToFramesJs("resolve", extId, reqId, replyJson, "", evSeq)
      pageWebViewRefs[slotIndex]?.get()?.let { wv ->
        wv.post { wv.evaluateJavascript(pageJs, null) }
      }
    } else {
      val popJs =
        "window.__userExtResolvePageMsg && window.__userExtResolvePageMsg(${JSONObject.quote(extId)}, ${JSONObject.quote(reqId)}, ${JSONObject.quote(replyJson)});"
      activePopupRef?.get()?.let { (pExtId, pwv) ->
        if (pExtId == extId) {
          pwv.post { pwv.evaluateJavascript(popJs, null) }
        }
      }
      bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(popJs, null) } }
      offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(popJs, null) } }
    }
  }

  private fun resolveWorkerTabOrScriptReply(extId: String, reqId: String, payloadJson: String) {
    val js =
      "window.__userExtResolveTabOrScript && window.__userExtResolveTabOrScript(${JSONObject.quote(reqId)}, ${JSONObject.quote(payloadJson)});"
    bgWebViews[extId]?.let { it.post { it.evaluateJavascript(js, null) } }
    offscreenWebViews[extId]?.let { it.post { it.evaluateJavascript(js, null) } }
    activePopupRef?.get()?.let { (pExtId, pwv) ->
      if (pExtId == extId) pwv.post { pwv.evaluateJavascript(js, null) }
    }
  }

  private fun evictOldEntries(map: ConcurrentHashMap<String, String>) {
    if (map.size > 500) {
      val it = map.keys.iterator()
      var evicted = 0
      while (it.hasNext() && evicted < 150) {
        it.next()
        it.remove()
        evicted++
      }
    }
  }

  private fun performNativeFetchToResultJson(
    slotIndex: Int,
    url: String,
    method: String,
    headersJson: String,
    bodyText: String,
    bodyBase64: String,
  ): String {
    val resolvedSlot = if (slotIndex in pageWebViewRefs.indices) slotIndex else resolveActiveSlot()
    return try {
      val hMap = mutableMapOf<String, String>()
      val obj = runCatching { JSONObject(headersJson) }.getOrNull()
      if (obj != null) {
        val it = obj.keys()
        while (it.hasNext()) {
          val k = it.next()
          hMap[k] = obj.optString(k)
        }
      }
      if (hMap.keys.none { it.equals("Cookie", ignoreCase = true) }) {
        val cookies = runCatching { cookieProvider?.invoke(resolvedSlot, url).orEmpty() }.getOrDefault("")
        if (cookies.isNotBlank()) hMap["Cookie"] = cookies
      }
      if (hMap.keys.none { it.equals("User-Agent", ignoreCase = true) }) {
        slotUserAgents.getOrNull(resolvedSlot)?.takeIf { it.isNotBlank() }?.let { hMap["User-Agent"] = it }
      }
      val decodedBytes =
        if (bodyBase64.isNotBlank()) {
          runCatching { Base64.decode(bodyBase64, Base64.DEFAULT) }.getOrNull()
        } else {
          null
        }
      val resp = NativeHttpClient.execute(url, method, hMap, bodyText, decodedBytes)
      val b64 = Base64.encodeToString(resp.bodyBytes, Base64.NO_WRAP)
      JSONObject()
        .apply {
          put("status", resp.status)
          put("statusText", resp.statusText)
          put("bodyText", resp.bodyText)
          put("bodyBase64", b64)
          put("contentType", resp.headers["content-type"] ?: "application/octet-stream")
          put("headers", JSONObject(resp.headers))
        }
        .toString()
    } catch (t: Throwable) {
      onExtensionLog?.invoke(resolvedSlot, "[ExtNet] ${url.take(90)} failed: ${t.message}")
      JSONObject().apply { put("error", t.message ?: "Fetch failed") }.toString()
    }
  }

  inner class UserExtGlobalPageBridge {
    @JavascriptInterface
    fun readExtResourceBase64(extId: String, relPath: String): String {
      val cleanRel = Uri.decode(relPath.substringBefore('?').substringBefore('#')).trimStart('/').removePrefix("./")
      if (cleanRel.isBlank()) return ""
      val ext = resolveInstalledExtension(extId, cleanRel) ?: return ""
      val bytes = extensionRepo.readExtensionBytes(ext, cleanRel) ?: return ""
      val mime = guessMimeType(cleanRel)
      val b64 = Base64.encodeToString(bytes, Base64.NO_WRAP)
      return JSONObject()
        .apply {
          put("ok", true)
          put("status", 200)
          put("statusText", "OK")
          put("contentType", mime)
          put("bodyBase64", b64)
        }
        .toString()
    }

    @JavascriptInterface
    fun storageGet(extId: String, keysJson: String): String = performStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSet(extId: String, objJson: String) = performStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageRemove(extId: String, keysJson: String) = performStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageClear(extId: String) = performStorageClear(extId)

    @JavascriptInterface
    fun sessionStorageGet(extId: String, keysJson: String): String = performSessionStorageGet(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageSet(extId: String, objJson: String) = performSessionStorageSet(extId, objJson)

    @JavascriptInterface
    fun sessionStorageRemove(extId: String, keysJson: String) = performSessionStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageClear(extId: String) = performSessionStorageClear(extId)

    @JavascriptInterface
    fun getLatestEventSeq(slotIndex: Int): Long {
      if (slotIndex in slotFrameEvents.indices) {
        val cutoff = System.currentTimeMillis() - 1500L
        val lastOldSeq = slotFrameEvents[slotIndex].lastOrNull { it.createdAt <= cutoff }?.seq
        if (lastOldSeq != null) return lastOldSeq
        val firstSeq = slotFrameEvents[slotIndex].firstOrNull()?.seq
        if (firstSeq != null) return (firstSeq - 1L).coerceAtLeast(0L)
      }
      return frameEventSeq.get()
    }

    @JavascriptInterface
    fun pollEvents(slotIndex: Int, afterSeq: Long): String {
      if (slotIndex !in slotFrameEvents.indices) return "[]"
      val arr = JSONArray()
      for (ev in slotFrameEvents[slotIndex]) {
        if (ev.seq > afterSeq) {
          arr.put(
            JSONObject().apply {
              put("seq", ev.seq)
              put("act", ev.act)
              put("extId", ev.extId)
              put("a", ev.a)
              put("b", ev.b)
              put("c", ev.c)
            }
          )
        }
      }
      return arr.toString()
    }

    @JavascriptInterface
    fun sendToBackground(extId: String, slotIndex: Int, reqId: String, msgJson: String) {
      dispatchMessageToBackground(extId, slotIndex, reqId, msgJson, "", -1)
    }

    @JavascriptInterface
    fun sendToBackgroundWithUrl(
      extId: String,
      slotIndex: Int,
      reqId: String,
      msgJson: String,
      senderUrl: String,
    ) {
      dispatchMessageToBackground(extId, slotIndex, reqId, msgJson, senderUrl, -1)
    }

    @JavascriptInterface
    fun sendToBackgroundWithFrame(
      extId: String,
      slotIndex: Int,
      reqId: String,
      msgJson: String,
      senderUrl: String,
      frameId: Int,
    ) {
      dispatchMessageToBackground(extId, slotIndex, reqId, msgJson, senderUrl, frameId)
    }

    @JavascriptInterface
    fun portConnect(
      extId: String,
      slotIndex: Int,
      portId: String,
      portName: String,
      senderUrl: String,
    ) {
      dispatchPortConnectToBg(extId, slotIndex, portId, portName, senderUrl, -1)
    }

    @JavascriptInterface
    fun portConnectWithFrame(
      extId: String,
      slotIndex: Int,
      portId: String,
      portName: String,
      senderUrl: String,
      frameId: Int,
    ) {
      dispatchPortConnectToBg(extId, slotIndex, portId, portName, senderUrl, frameId)
    }

    @JavascriptInterface
    fun portPostMessage(extId: String, portId: String, msgJson: String) {
      dispatchPortMsgToBg(extId, portId, msgJson)
    }

    @JavascriptInterface
    fun portDisconnect(extId: String, portId: String) {
      dispatchPortDisconnectToBg(extId, portId)
    }

    @JavascriptInterface
    fun replyFromContent(reqId: String, replyJson: String) {
      val extId = tabReplyTargets.remove(reqId) ?: return
      resolveWorkerTabOrScriptReply(extId, reqId, replyJson)
    }

    @JavascriptInterface
    fun takeReply(reqId: String): String? = resolvedPageReplies.remove(reqId)

    @JavascriptInterface
    fun takeFetchReply(reqId: String): String? = resolvedFetchReplies.remove(reqId)

    @JavascriptInterface
    fun nativeFetch(
      extId: String,
      slotIndex: Int,
      reqId: String,
      url: String,
      method: String,
      headersJson: String,
      bodyText: String,
      bodyBase64: String,
    ) {
      scope.launch {
        val idx = if (slotIndex in pageWebViewRefs.indices) slotIndex else resolveActiveSlot()
        val resultJson = performNativeFetchToResultJson(idx, url, method, headersJson, bodyText, bodyBase64)
        evictOldEntries(resolvedFetchReplies)
        resolvedFetchReplies[reqId] = resultJson
        val evSeq = enqueueFrameEvent(idx, "fetchResolve", extId, reqId, resultJson)
        val pageJs = broadcastToFramesJs("fetchResolve", extId, reqId, resultJson, "", evSeq)
        pageWebViewRefs.getOrNull(idx)?.get()?.let { wv ->
          wv.post { wv.evaluateJavascript(pageJs, null) }
        }
      }
    }

    @JavascriptInterface
    fun logMsg(slotIndex: Int, extName: String, msg: String) {
      if (msg.isNotBlank()) {
        onExtensionLog?.invoke(if (slotIndex in 0..3) slotIndex else resolveActiveSlot(), "[Ext:$extName] $msg")
      }
    }
  }

  inner class UserExtBridge(private val extId: String) {
    @JavascriptInterface
    fun storageGet(keysJson: String): String = performStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSet(objJson: String) = performStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageRemove(keysJson: String) = performStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageClear() = performStorageClear(extId)

    @JavascriptInterface
    fun sessionStorageGet(keysJson: String): String = performSessionStorageGet(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageSet(objJson: String) = performSessionStorageSet(extId, objJson)

    @JavascriptInterface
    fun sessionStorageRemove(keysJson: String) = performSessionStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun sessionStorageClear() = performSessionStorageClear(extId)

    @JavascriptInterface
    fun readAssetText(relPath: String): String {
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return ""
      return extensionRepo.readExtensionFile(ext, relPath).orEmpty()
    }

    @JavascriptInterface
    fun getTabUrl(slotIndex: Int): String {
      return if (slotIndex in pageUrlRefs.indices) pageUrlRefs[slotIndex] else ""
    }

    @JavascriptInterface
    fun getAllFrames(tabId: Int): String {
      val slot = resolveSlotFromTabId(tabId) ?: resolveActiveSlot()
      val arr = JSONArray()
      val mainUrl = if (slot in pageUrlRefs.indices) pageUrlRefs[slot] else "about:blank"
      arr.put(
        JSONObject().apply {
          put("frameId", 0)
          put("parentFrameId", -1)
          put("url", mainUrl)
        }
      )
      if (slot in slotFrames.indices) {
        val sorted = slotFrames[slot].values.sortedBy { it.updatedAt }
        for (sf in sorted) {
          arr.put(
            JSONObject().apply {
              put("frameId", sf.frameId)
              put("parentFrameId", 0)
              put("url", sf.url)
            }
          )
        }
      }
      return arr.toString()
    }

    @JavascriptInterface
    fun queryTabs(): String {
      val activeIdx = resolveActiveSlot()
      val arr = JSONArray()
      for (i in pageUrlRefs.indices) {
        val url = pageUrlRefs[i]
        arr.put(
          JSONObject().apply {
            put("id", 1000 + i)
            put("windowId", 1)
            put("index", i)
            put("active", i == activeIdx)
            put("status", pageStatusRefs[i])
            put("url", url)
          }
        )
      }
      return arr.toString()
    }

    @JavascriptInterface
    fun sendToBackground(reqId: String, msgJson: String) {
      dispatchMessageToBackground(extId, -1, reqId, msgJson, "", -1)
    }

    @JavascriptInterface
    fun sendToBackgroundWithUrl(reqId: String, msgJson: String, senderUrl: String) {
      dispatchMessageToBackground(extId, -1, reqId, msgJson, senderUrl, -1)
    }

    @JavascriptInterface
    fun sendToBackgroundWithFrame(reqId: String, msgJson: String, senderUrl: String, frameId: Int) {
      dispatchMessageToBackground(extId, -1, reqId, msgJson, senderUrl, frameId)
    }

    @JavascriptInterface
    fun replyFromBackground(slotIndex: Int, reqId: String, replyJson: String) {
      onWorkerReply(extId, slotIndex, reqId, replyJson)
    }

    @JavascriptInterface
    fun portConnectFromBg(portId: String, portName: String, senderUrl: String) {
      dispatchPortConnectToBg(extId, -1, portId, portName, senderUrl, -1)
    }

    @JavascriptInterface
    fun portConnectToTab(
      slotIndex: Int,
      portId: String,
      portName: String,
      frameId: Int,
      senderUrl: String,
    ) {
      val idx = if (slotIndex in pageWebViewRefs.indices) slotIndex else resolveActiveSlot()
      activeTabPortIds[portId] = idx
      val targetWv = pageWebViewRefs.getOrNull(idx)?.get() ?: return
      val metaJson =
        JSONObject().apply {
          put("frameId", frameId)
          put("senderUrl", senderUrl)
          put("tabId", 1000 + idx)
        }.toString()
      val evSeq = enqueueFrameEvent(idx, "portConnect", extId, portId, portName, metaJson)
      val js = broadcastToFramesJs("portConnect", extId, portId, portName, metaJson, evSeq)
      targetWv.post { targetWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun portPostMessage(portId: String, msgJson: String) {
      dispatchPortMsgToBg(extId, portId, msgJson)
    }

    @JavascriptInterface
    fun portDisconnect(portId: String) {
      dispatchPortDisconnectToBg(extId, portId)
    }

    @JavascriptInterface
    fun portPostMessageFromBg(slotIndex: Int, portId: String, msgJson: String) {
      val resolvedSlot =
        if (slotIndex in pageWebViewRefs.indices) slotIndex else (activeTabPortIds[portId] ?: -1)
      if (resolvedSlot in pageWebViewRefs.indices) {
        val targetWv = pageWebViewRefs[resolvedSlot]?.get() ?: return
        val evSeq = enqueueFrameEvent(resolvedSlot, "portMsg", extId, portId, msgJson)
        val js = broadcastToFramesJs("portMsg", extId, portId, msgJson, "", evSeq)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
      } else {
        val js =
          "window.__userExtOnPortMessageFromBg && window.__userExtOnPortMessageFromBg(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)}, ${JSONObject.quote(msgJson)});"
        activePopupRef?.get()?.let { (pExtId, pwv) ->
          if (pExtId == extId) pwv.post { pwv.evaluateJavascript(js, null) }
        }
        bgWebViews[extId]?.let { it.post { it.evaluateJavascript(js, null) } }
        offscreenWebViews[extId]?.let { it.post { it.evaluateJavascript(js, null) } }
      }
    }

    @JavascriptInterface
    fun portDisconnectFromBg(slotIndex: Int, portId: String) {
      val removedSlot = activeTabPortIds.remove(portId)
      val resolvedSlot =
        if (slotIndex in pageWebViewRefs.indices) slotIndex else (removedSlot ?: -1)
      if (resolvedSlot in pageWebViewRefs.indices) {
        val targetWv = pageWebViewRefs[resolvedSlot]?.get() ?: return
        val evSeq = enqueueFrameEvent(resolvedSlot, "portDisc", extId, portId)
        val js = broadcastToFramesJs("portDisc", extId, portId, "", "", evSeq)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
      } else {
        val js =
          "window.__userExtOnPortDisconnectFromBg && window.__userExtOnPortDisconnectFromBg(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)});"
        activePopupRef?.get()?.let { (pExtId, pwv) ->
          if (pExtId == extId) pwv.post { pwv.evaluateJavascript(js, null) }
        }
        bgWebViews[extId]?.let { it.post { it.evaluateJavascript(js, null) } }
        offscreenWebViews[extId]?.let { it.post { it.evaluateJavascript(js, null) } }
      }
    }

    @JavascriptInterface
    fun sendToTab(slotIndex: Int, msgJson: String) {
      sendToTabWithReply(slotIndex, "", -1, msgJson)
    }

    @JavascriptInterface
    fun sendToTabWithReply(slotIndex: Int, reqId: String, frameId: Int, msgJson: String) {
      val idx = if (slotIndex in pageWebViewRefs.indices) slotIndex else resolveActiveSlot()
      val targetWv = pageWebViewRefs.getOrNull(idx)?.get()
      if (targetWv == null) {
        if (reqId.isNotBlank()) resolveWorkerTabOrScriptReply(extId, reqId, "null")
        return
      }
      if (reqId.isNotBlank()) tabReplyTargets[reqId] = extId
      val evSeq = enqueueFrameEvent(idx, "contentMsg", extId, msgJson, reqId, frameId.toString())
      val js = broadcastToFramesJs("contentMsg", extId, msgJson, reqId, frameId.toString(), evSeq)
      targetWv.post { targetWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun executeScriptInTab(
      reqId: String,
      slotIndex: Int,
      allFrames: Boolean,
      frameIdsJson: String,
      filesJson: String,
      funcCode: String,
      argsJson: String,
      isFunc: Boolean,
    ) {
      val idx = if (slotIndex in pageWebViewRefs.indices) slotIndex else resolveActiveSlot()
      val targetWv = pageWebViewRefs.getOrNull(idx)?.get()
      if (targetWv == null) {
        resolveWorkerTabOrScriptReply(extId, reqId, "[]")
        return
      }
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId }
      val moduleUrls = JSONArray()
      var hasModuleFiles = false
      val codeToRun =
        if (isFunc) {
          funcCode
        } else if (ext != null) {
          val arr = runCatching { JSONArray(filesJson) }.getOrNull()
          buildString {
            if (arr != null) {
              for (i in 0 until arr.length()) {
                val raw = arr.optString(i)
                val rel = extractExtUrlTarget(raw)?.second ?: raw.trimStart('/').removePrefix("./")
                val fileJs = extensionRepo.readExtensionFile(ext, rel).orEmpty()
                if (fileJs.isNotBlank()) {
                  if (looksLikeEsModule(fileJs)) hasModuleFiles = true
                  moduleUrls.put("https://ext-${ext.id}.local/$rel")
                  append(fileJs).append("\n")
                }
              }
            }
          }
        } else {
          ""
        }
      if (codeToRun.isBlank()) {
        resolveWorkerTabOrScriptReply(extId, reqId, "[]")
        return
      }
      tabReplyTargets[reqId] = extId
      val optsJson =
        JSONObject().apply {
          put("allFrames", allFrames)
          put("frameIds", runCatching { JSONArray(frameIdsJson) }.getOrDefault(JSONArray()))
          put("isFunc", isFunc)
          put("argsJson", argsJson)
          put("isModule", !isFunc && hasModuleFiles)
          put("moduleUrls", moduleUrls)
        }.toString()
      val sanitizedCode = codeToRun.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
      val evSeq = enqueueFrameEvent(idx, "execScript", extId, reqId, sanitizedCode, optsJson)
      val js = broadcastToFramesJs("execScript", extId, reqId, sanitizedCode, optsJson, evSeq)
      targetWv.post { targetWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun insertCssInTab(slotIndex: Int, filesJson: String, cssText: String) {
      val idx = if (slotIndex in pageWebViewRefs.indices) slotIndex else resolveActiveSlot()
      val targetWv = pageWebViewRefs.getOrNull(idx)?.get() ?: return
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId }
      val combinedCss =
        buildString {
          if (cssText.isNotBlank()) append(cssText).append("\n")
          if (ext != null) {
            val arr = runCatching { JSONArray(filesJson) }.getOrNull()
            if (arr != null) {
              for (i in 0 until arr.length()) {
                val rel = arr.optString(i).trimStart('/').removePrefix("./")
                val c = extensionRepo.readExtensionFile(ext, rel).orEmpty()
                if (c.isNotBlank()) append(c).append("\n")
              }
            }
          }
        }
      if (combinedCss.isBlank()) return
      val js =
        """
        (function(css){
          function injectCss(doc){
            try {
              var s = doc.createElement('style');
              s.textContent = css;
              (doc.head || doc.documentElement).appendChild(s);
            } catch(e){}
          }
          injectCss(document);
          try {
            for (var i = 0; i < window.frames.length; i++) {
              try { if (window.frames[i].document) injectCss(window.frames[i].document); } catch(_){}
            }
          } catch(_){}
        })(${JSONObject.quote(combinedCss)});
        """.trimIndent()
      targetWv.post { targetWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun registerContentScripts(scriptsJson: String) {
      extensionRepo.registerDynamicContentScripts(extId, scriptsJson)
    }

    @JavascriptInterface
    fun getRegisteredContentScripts(filterJson: String): String =
      extensionRepo.getRegisteredContentScripts(extId, filterJson)

    @JavascriptInterface
    fun unregisterContentScripts(filterJson: String) {
      extensionRepo.unregisterDynamicContentScripts(extId, filterJson)
    }

    @JavascriptInterface
    fun createOffscreen(url: String) {
      openOffscreenWebView(extId, url)
    }

    @JavascriptInterface
    fun closeOffscreen() {
      closeOffscreenWebView(extId)
    }

    @JavascriptInterface
    fun hasOffscreen(): Boolean = offscreenWebViews.containsKey(extId)

    @JavascriptInterface
    fun isOffscreenReady(): Boolean = offscreenWebViews.containsKey(extId) && offscreenReadyFlags[extId] == true

    @JavascriptInterface
    fun logMsg(msg: String) {
      val name = extensionRepo.extensions.value.firstOrNull { it.id == extId }?.name ?: extId
      if (msg.isNotBlank()) onExtensionLog?.invoke(resolveActiveSlot(), "[Ext:$name] $msg")
    }

    @JavascriptInterface
    fun nativeFetch(reqId: String, url: String, method: String, headersJson: String, body: String) {
      nativeFetchWithBinary(reqId, url, method, headersJson, body, "")
    }

    @JavascriptInterface
    fun nativeFetchWithBinary(
      reqId: String,
      url: String,
      method: String,
      headersJson: String,
      bodyText: String,
      bodyBase64: String,
    ) {
      scope.launch {
        val resultJson = performNativeFetchToResultJson(resolveActiveSlot(), url, method, headersJson, bodyText, bodyBase64)
        val evalJs =
          "window.__userExtResolve && window.__userExtResolve(${JSONObject.quote(reqId)}, ${JSONObject.quote(resultJson)});"
        bgWebViews[extId]?.let { it.post { it.evaluateJavascript(evalJs, null) } }
        offscreenWebViews[extId]?.let { it.post { it.evaluateJavascript(evalJs, null) } }
        activePopupRef?.get()?.let { (pExtId, pwv) ->
          if (pExtId == extId) pwv.post { pwv.evaluateJavascript(evalJs, null) }
        }
      }
    }
  }

  private fun parseVal(raw: String): Any {
    val t = raw.trim()
    return runCatching {
      when {
        t == "null" -> JSONObject.NULL
        t == "true" -> true
        t == "false" -> false
        t.startsWith("{") -> JSONObject(t)
        t.startsWith("[") -> JSONArray(t)
        t.startsWith("\"") && t.endsWith("\"") -> JSONObject("{\"v\":$t}").getString("v")
        t.toLongOrNull() != null -> t.toLong()
        t.toDoubleOrNull() != null -> t.toDouble()
        else -> t
      }
    }.getOrDefault(t)
  }

  private fun guessMimeType(path: String): String {
    val lower = path.lowercase(Locale.US)
    return when {
      lower.endsWith(".js") || lower.endsWith(".mjs") || lower.endsWith(".cjs") -> "application/javascript"
      lower.endsWith(".html") || lower.endsWith(".htm") -> "text/html"
      lower.endsWith(".css") -> "text/css"
      lower.endsWith(".json") -> "application/json"
      lower.endsWith(".wasm") -> "application/wasm"
      lower.endsWith(".png") -> "image/png"
      lower.endsWith(".jpg") || lower.endsWith(".jpeg") -> "image/jpeg"
      lower.endsWith(".gif") -> "image/gif"
      lower.endsWith(".svg") -> "image/svg+xml"
      lower.endsWith(".webp") -> "image/webp"
      lower.endsWith(".mp3") -> "audio/mpeg"
      lower.endsWith(".wav") -> "audio/wav"
      lower.endsWith(".ogg") -> "audio/ogg"
      lower.endsWith(".m4a") -> "audio/mp4"
      lower.endsWith(".woff2") -> "font/woff2"
      lower.endsWith(".woff") -> "font/woff"
      lower.endsWith(".ttf") -> "font/ttf"
      lower.endsWith(".txt") -> "text/plain"
      else -> "application/octet-stream"
    }
  }

  private fun buildExtensionShimJs(
    ext: InstalledExtension,
    isBackground: Boolean,
    isExtContext: Boolean,
    slotIndex: Int,
  ): String {
    val extId = ext.id
    val safeSuffix = extId.replace("-", "_")
    val manifestObj =
      runCatching {
        if (ext.manifestJson.isNotBlank()) JSONObject(ext.manifestJson) else null
      }.getOrNull()
        ?: JSONObject().apply {
          put("manifest_version", 3)
          put("name", ext.name)
          put("version", ext.version)
          put("description", ext.description)
        }

    return """
      (function(){
        var EXT_ID = ${JSONObject.quote(extId)};
        var EXT_NAME = ${JSONObject.quote(ext.name)};
        var EXT_VER = ${JSONObject.quote(ext.version)};
        var SLOT_IDX = $slotIndex;
        var IS_BG = ${if (isBackground) "true" else "false"};
        var IS_EXT_CTX = ${if (isExtContext) "true" else "false"};
        if (window['__userExtShim_' + EXT_ID]) return;
        window['__userExtShim_' + EXT_ID] = true;

        window.__metaExtChrome = window.__metaExtChrome || {};

        var B = window.__UserExtBridge;
        var G = window.__UserExtGlobalBridge;

        function computeFrameId() {
          try {
            if (window === window.top) return 0;
            var h = String(location.href || '');
            var hash = 0;
            for (var i = 0; i < h.length; i++) {
              hash = ((hash << 5) - hash + h.charCodeAt(i)) | 0;
            }
            return (Math.abs(hash) % 900000) + 100;
          } catch(e) { return 1; }
        }
        var MY_FRAME_ID = computeFrameId();

        if (!window['__userExtErrHook_' + EXT_ID]) {
          window['__userExtErrHook_' + EXT_ID] = true;
          var reportErr = function(msg) {
            try {
              if (B && B.logMsg) B.logMsg(String(msg));
              else if (G && G.logMsg) G.logMsg(SLOT_IDX, EXT_NAME, String(msg));
            } catch(e){}
          };
          var isOurExtError = function(text) {
            if (IS_EXT_CTX) return true;
            var s = String(text || '');
            return s.indexOf('ext-' + EXT_ID + '.local') >= 0 || s.indexOf('chrome-extension://' + EXT_ID) >= 0;
          };
          window.addEventListener('error', function(ev) {
            if (!ev || !ev.message) return;
            var src = String(ev.filename || '') + ' ' + String((ev.error && ev.error.stack) || '');
            if (!isOurExtError(src)) return;
            reportErr('JS error: ' + ev.message);
          });
          window.addEventListener('unhandledrejection', function(ev) {
            var reason = ev && ev.reason;
            if (!reason) return;
            var txt = String((reason && reason.stack) || (reason && reason.message) || reason);
            if (!isOurExtError(txt)) return;
            reportErr('Promise error: ' + (reason.message || reason));
          });
        }

        var listeners = [];
        var portListeners = [];
        var installedListeners = [];
        var startupListeners = [];
        var storageListeners = [];
        var alarmListeners = [];
        var tabUpdatedListeners = [];
        var webNavBeforeListeners = [];
        var webNavCommittedListeners = [];
        var webNavDomListeners = [];
        var webNavCompletedListeners = [];
        var alarmsMap = {};
        var pendingFetch = {};
        var pendingMsgs = {};
        var pendingTabOrScriptReplies = {};
        var activePorts = {};
        var seq = 1;
        var INSTANCE_TAG = (SLOT_IDX >= 0 ? String(SLOT_IDX) : (IS_BG ? 'bg' : 'x')) + '_' + MY_FRAME_ID + '_' + Math.random().toString(36).slice(2, 7);
        function nextUid(prefix) {
          return prefix + '_${safeSuffix}_' + INSTANCE_TAG + '_' + (seq++);
        }
        function resolveSlotFromTabId(tabId) {
          var n = Number(tabId);
          if (!isFinite(n)) return 0;
          if (n >= 1000 && n <= 1003) return n - 1000;
          if (n >= 1000 && (n - 1000) % 100 === 0 && ((n - 1000) / 100) < 4) return Math.floor((n - 1000) / 100);
          if (n >= 1000) return (n - 1000) % 4;
          if (n >= 0 && n <= 3) return Math.floor(n);
          return 0;
        }

        function makeEvent(list) {
          return {
            addListener: function(fn){ if (typeof fn === 'function' && list.indexOf(fn) < 0) list.push(fn); },
            removeListener: function(fn){ var i = list.indexOf(fn); if (i >= 0) list.splice(i, 1); },
            hasListener: function(fn){ return list.indexOf(fn) >= 0; }
          };
        }

        function noopEvent() {
          return { addListener: function(){}, removeListener: function(){}, hasListener: function(){ return false; } };
        }

        function normalizeExtUrl(u) {
          var s = String(u || '');
          return s.replace(/^(?:chrome|moz)-extension:\/\/[^/]+\//i, 'https://ext-' + EXT_ID + '.local/');
        }

        function uint8ToBase64(u8) {
          var CHUNK = 0x8000;
          var parts = [];
          for (var i = 0; i < u8.length; i += CHUNK) {
            parts.push(String.fromCharCode.apply(null, u8.subarray(i, i + CHUNK)));
          }
          return btoa(parts.join(''));
        }

        function base64ToUint8(b64) {
          if (!b64) return new Uint8Array(0);
          var bin = atob(b64);
          var arr = new Uint8Array(bin.length);
          for (var i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
          return arr;
        }

        function extractHeadersObj(hdrs) {
          var out = {};
          if (!hdrs) return out;
          try {
            if (typeof Headers !== 'undefined' && hdrs instanceof Headers) {
              hdrs.forEach(function(v, k){ out[k] = v; });
            } else if (Array.isArray(hdrs)) {
              for (var i = 0; i < hdrs.length; i++) {
                if (hdrs[i] && hdrs[i].length >= 2) out[hdrs[i][0]] = hdrs[i][1];
              }
            } else if (typeof hdrs === 'object') {
              var ks = Object.keys(hdrs);
              for (var j = 0; j < ks.length; j++) out[ks[j]] = hdrs[ks[j]];
            }
          } catch(e){}
          return out;
        }

        function buildFetchResponse(r, url) {
          var cachedBytes = null;
          var getBytes = function() {
            if (!cachedBytes) cachedBytes = base64ToUint8(r.bodyBase64 || '');
            return cachedBytes;
          };
          var rawHdrs = r.headers || {};
          var hdrObj;
          if (typeof Headers === 'function') {
            hdrObj = new Headers();
            try {
              var hk = Object.keys(rawHdrs);
              for (var i = 0; i < hk.length; i++) hdrObj.append(hk[i], String(rawHdrs[hk[i]]));
            } catch(_){}
          } else {
            hdrObj = {
              get: function(n){ return rawHdrs[String(n || '').toLowerCase()] || null; },
              has: function(n){ return String(n || '').toLowerCase() in rawHdrs; },
              forEach: function(fn){ Object.keys(rawHdrs).forEach(function(k){ fn(rawHdrs[k], k, hdrObj); }); }
            };
          }
          var makeBodyStream = function() {
            if (typeof ReadableStream !== 'function') return null;
            return new ReadableStream({
              start: function(controller) {
                try {
                  var b = getBytes();
                  if (b.length > 0) controller.enqueue(b);
                  controller.close();
                } catch(e) { controller.error(e); }
              }
            });
          };
          if (typeof Response === 'function') {
            try {
              var nullBodyStatus = (r.status === 204 || r.status === 205 || r.status === 304);
              var nativeResp = new Response(nullBodyStatus ? null : getBytes(), {
                status: r.status || 200,
                statusText: r.statusText || '',
                headers: hdrObj
              });
              try { Object.defineProperty(nativeResp, 'url', { value: url }); } catch(_){}
              return nativeResp;
            } catch(_){}
          }
          var respObj = {
            ok: r.status >= 200 && r.status < 300,
            status: r.status,
            statusText: r.statusText || '',
            type: 'cors',
            redirected: false,
            bodyUsed: false,
            url: url,
            headers: hdrObj,
            body: makeBodyStream(),
            text: function(){
              respObj.bodyUsed = true;
              if (r.bodyText && !r.bodyBase64) return Promise.resolve(r.bodyText);
              if (r.bodyText !== undefined && r.bodyText !== null) return Promise.resolve(r.bodyText);
              try { return Promise.resolve(new TextDecoder('utf-8').decode(getBytes())); } catch(e){ return Promise.resolve(''); }
            },
            json: function(){
              return respObj.text().then(function(t){ return JSON.parse(t); });
            },
            arrayBuffer: function(){
              respObj.bodyUsed = true;
              var b = getBytes();
              return Promise.resolve(b.buffer.slice(b.byteOffset, b.byteOffset + b.byteLength));
            },
            bytes: function(){
              respObj.bodyUsed = true;
              return Promise.resolve(new Uint8Array(getBytes()));
            },
            blob: function(){
              respObj.bodyUsed = true;
              return Promise.resolve(new Blob([getBytes()], { type: r.contentType || 'application/octet-stream' }));
            },
            clone: function(){ return buildFetchResponse(r, url); }
          };
          return respObj;
        }

        function serializeRequestForNative(input, init) {
          var isReq = (typeof Request !== 'undefined' && input instanceof Request);
          var rawUrl = typeof input === 'string' ? input : ((input && input.url) || String(input || ''));
          var u = normalizeExtUrl(rawUrl);
          var method = (init && init.method) || (isReq && input.method) || 'GET';
          var hdrs = extractHeadersObj(isReq ? input.headers : null);
          if (init && init.headers) Object.assign(hdrs, extractHeadersObj(init.headers));
          var bodySource = (init && init.body !== undefined && init.body !== null) ? init.body : null;

          var encodeBodyPromise;
          if (bodySource === null && isReq && method.toUpperCase() !== 'GET' && method.toUpperCase() !== 'HEAD') {
            encodeBodyPromise = input.clone().arrayBuffer().then(function(buf){
              var u8 = new Uint8Array(buf);
              return u8.length ? { text: '', b64: uint8ToBase64(u8) } : { text: '', b64: '' };
            }).catch(function(){ return { text: '', b64: '' }; });
          } else if (bodySource === null) {
            encodeBodyPromise = Promise.resolve({ text: '', b64: '' });
          } else if (typeof bodySource === 'string') {
            encodeBodyPromise = Promise.resolve({ text: bodySource, b64: '' });
          } else if (typeof URLSearchParams !== 'undefined' && bodySource instanceof URLSearchParams) {
            if (!hdrs['Content-Type'] && !hdrs['content-type']) hdrs['Content-Type'] = 'application/x-www-form-urlencoded;charset=UTF-8';
            encodeBodyPromise = Promise.resolve({ text: bodySource.toString(), b64: '' });
          } else if (bodySource instanceof ArrayBuffer) {
            encodeBodyPromise = Promise.resolve({ text: '', b64: uint8ToBase64(new Uint8Array(bodySource)) });
          } else if (ArrayBuffer.isView(bodySource)) {
            encodeBodyPromise = Promise.resolve({ text: '', b64: uint8ToBase64(new Uint8Array(bodySource.buffer, bodySource.byteOffset, bodySource.byteLength)) });
          } else if (typeof Blob !== 'undefined' && bodySource instanceof Blob) {
            if (bodySource.type && !hdrs['Content-Type'] && !hdrs['content-type']) hdrs['Content-Type'] = bodySource.type;
            encodeBodyPromise = bodySource.arrayBuffer().then(function(buf){
              return { text: '', b64: uint8ToBase64(new Uint8Array(buf)) };
            });
          } else if (typeof FormData !== 'undefined' && bodySource instanceof FormData) {
            var boundary = '----MetaExtFormBoundary' + Math.random().toString(36).slice(2);
            var enc = new TextEncoder();
            var chunks = [];
            var entryPromises = [];
            bodySource.forEach(function(val, key) {
              if (typeof Blob !== 'undefined' && val instanceof Blob) {
                var fname = val.name || 'blob';
                var ftype = val.type || 'application/octet-stream';
                var head = '--' + boundary + '\r\nContent-Disposition: form-data; name="' + key + '"; filename="' + fname + '"\r\nContent-Type: ' + ftype + '\r\n\r\n';
                var p = val.arrayBuffer().then(function(buf){
                  chunks.push(enc.encode(head));
                  chunks.push(new Uint8Array(buf));
                  chunks.push(enc.encode('\r\n'));
                });
                entryPromises.push(p);
              } else {
                var part = '--' + boundary + '\r\nContent-Disposition: form-data; name="' + key + '"\r\n\r\n' + String(val) + '\r\n';
                chunks.push(enc.encode(part));
              }
            });
            encodeBodyPromise = Promise.all(entryPromises).then(function(){
              chunks.push(enc.encode('--' + boundary + '--\r\n'));
              var total = 0;
              for (var i = 0; i < chunks.length; i++) total += chunks[i].length;
              var merged = new Uint8Array(total);
              var off = 0;
              for (var j = 0; j < chunks.length; j++) { merged.set(chunks[j], off); off += chunks[j].length; }
              hdrs['Content-Type'] = 'multipart/form-data; boundary=' + boundary;
              return { text: '', b64: uint8ToBase64(merged) };
            });
          } else {
            encodeBodyPromise = Promise.resolve({ text: String(bodySource), b64: '' });
          }

          return encodeBodyPromise.then(function(b){
            return { url: u, method: method, headersObj: hdrs, bodyText: b.text, bodyBase64: b.b64 };
          });
        }

        function performNativeFetch(url, method, headersObj, bodyText, bodyBase64) {
          return new Promise(function(res, rej) {
            var id = nextUid('uf');
            pendingFetch[id] = {
              resolve: function(r){ res(buildFetchResponse(r, url)); },
              reject: rej
            };
            if (B && typeof B.nativeFetchWithBinary === 'function') {
              B.nativeFetchWithBinary(id, url, method, JSON.stringify(headersObj || {}), bodyText || '', bodyBase64 || '');
            } else if (B && typeof B.nativeFetch === 'function') {
              B.nativeFetch(id, url, method, JSON.stringify(headersObj || {}), bodyText || '');
            } else if (G && typeof G.nativeFetch === 'function') {
              var pollTimer = null;
              var done = false;
              var origCb = pendingFetch[id];
              pendingFetch[id] = {
                resolve: function(r){ done = true; if (pollTimer) clearInterval(pollTimer); origCb.resolve(r); },
                reject: function(e){ done = true; if (pollTimer) clearInterval(pollTimer); origCb.reject(e); }
              };
              if (typeof G.takeFetchReply === 'function') {
                pollTimer = setInterval(function(){
                  if (done) { clearInterval(pollTimer); return; }
                  try {
                    var rep = G.takeFetchReply(id);
                    if (rep !== null && rep !== undefined) {
                      window.__userExtResolvePageFetch(EXT_ID, id, String(rep));
                    }
                  } catch(_){}
                }, 30);
              }
              G.nativeFetch(EXT_ID, SLOT_IDX, id, url, method, JSON.stringify(headersObj || {}), bodyText || '', bodyBase64 || '');
            } else {
              delete pendingFetch[id];
              rej(new Error('Native fetch unavailable'));
            }
          });
        }

        function createLocalPortObj(portId, portName, senderObj, isBgSide) {
          var pMsgListeners = [];
          var pDiscListeners = [];
          var disconnected = false;
          var portObj = {
            name: portName || 'port',
            sender: senderObj,
            onMessage: makeEvent(pMsgListeners),
            onDisconnect: makeEvent(pDiscListeners),
            postMessage: function(m) {
              if (disconnected) return;
              var payload = JSON.stringify(m === undefined ? null : m);
              if (isBgSide) {
                if (B && B.portPostMessageFromBg) {
                  var slot = (senderObj && senderObj.tab && typeof senderObj.tab.id === 'number') ? (senderObj.tab.id - 1000) : -1;
                  B.portPostMessageFromBg(slot, portId, payload);
                }
              } else {
                if (G && G.portPostMessage) G.portPostMessage(EXT_ID, portId, payload);
                else if (B && B.portPostMessage) B.portPostMessage(portId, payload);
              }
            },
            disconnect: function() {
              if (disconnected) return;
              disconnected = true;
              delete activePorts[portId];
              if (isBgSide) {
                if (B && B.portDisconnectFromBg) {
                  var slot = (senderObj && senderObj.tab && typeof senderObj.tab.id === 'number') ? (senderObj.tab.id - 1000) : -1;
                  B.portDisconnectFromBg(slot, portId);
                }
              } else {
                if (G && G.portDisconnect) G.portDisconnect(EXT_ID, portId);
                else if (B && B.portDisconnect) B.portDisconnect(portId);
              }
            },
            __deliverMsg: function(msg) {
              for (var i = 0; i < pMsgListeners.length; i++) {
                try { pMsgListeners[i](msg, portObj); } catch(e){}
              }
            },
            __deliverDisconnect: function() {
              if (disconnected) return;
              disconnected = true;
              delete activePorts[portId];
              for (var i = 0; i < pDiscListeners.length; i++) {
                try { pDiscListeners[i](portObj); } catch(e){}
              }
            }
          };
          activePorts[portId] = portObj;
          return portObj;
        }

        function handleIncomingContentExec(reqId, codeOrFunc, optsJson) {
          var reply = function(arr) {
            if (G && G.replyFromContent) {
              G.replyFromContent(reqId, JSON.stringify(arr));
            }
          };
          try {
            var opts = JSON.parse(optsJson || '{}');
            var fIds = opts.frameIds || [];
            if (Array.isArray(fIds) && fIds.length > 0 && fIds.indexOf(MY_FRAME_ID) < 0) return;
            if (!opts.allFrames && MY_FRAME_ID !== 0 && (!Array.isArray(fIds) || fIds.length === 0)) return;
            var resVal = null;
            var chrome = window.__metaExtChrome[EXT_ID] || window.chrome;
            var browser = chrome;
            if (opts.isFunc) {
              var fn = (0, eval)('(' + codeOrFunc + ')');
              var args = JSON.parse(opts.argsJson || '[]');
              Promise.resolve(fn.apply(null, args)).then(function(r){
                reply([{ frameId: MY_FRAME_ID, result: r === undefined ? null : r }]);
              }, function(){
                reply([{ frameId: MY_FRAME_ID, result: null }]);
              });
            } else if (opts.isModule && Array.isArray(opts.moduleUrls) && opts.moduleUrls.length > 0) {
              var idx = 0;
              var loadNext = function() {
                if (idx >= opts.moduleUrls.length) {
                  reply([{ frameId: MY_FRAME_ID, result: null }]);
                  return;
                }
                var sc = document.createElement('script');
                sc.type = 'module';
                sc.src = opts.moduleUrls[idx++];
                sc.onload = loadNext;
                sc.onerror = loadNext;
                (document.head || document.documentElement || document.body).appendChild(sc);
              };
              loadNext();
            } else {
              resVal = (0, eval)(codeOrFunc);
              reply([{ frameId: MY_FRAME_ID, result: resVal === undefined ? null : resVal }]);
            }
          } catch(e) {
            reply([{ frameId: MY_FRAME_ID, error: String(e && e.message || e), result: null }]);
          }
        }

        function dispatchToLocalListeners(msg, senderObj, reqId, targetFrameId) {
          if (typeof targetFrameId === 'number' && targetFrameId >= 0 && targetFrameId !== MY_FRAME_ID) return;
          var replied = false;
          var sendReply = function(val) {
            if (replied) return;
            replied = true;
            if (reqId && G && G.replyFromContent) {
              G.replyFromContent(reqId, val === undefined ? 'null' : JSON.stringify(val));
            }
          };
          for (var i = 0; i < listeners.length; i++) {
            try {
              var r = listeners[i](msg, senderObj, sendReply);
              if (r && typeof r.then === 'function') {
                Promise.resolve(r).then(function(v){ if (v !== undefined) sendReply(v); }, function(){});
              }
            } catch(e){}
          }
        }

        var prevResolvePage = window.__userExtResolvePageMsg;
        window.__userExtResolvePageMsg = function(targetExtId, reqId, replyJson) {
          if (targetExtId === EXT_ID && pendingMsgs[reqId]) {
            var cb = pendingMsgs[reqId];
            delete pendingMsgs[reqId];
            try {
              var parsed = (replyJson === undefined || replyJson === '' || replyJson === 'null') ? undefined : JSON.parse(replyJson);
              cb(parsed);
            } catch(e){ cb(undefined); }
            return;
          }
          if (typeof prevResolvePage === 'function') prevResolvePage(targetExtId, reqId, replyJson);
        };

        var prevResolvePageFetch = window.__userExtResolvePageFetch;
        window.__userExtResolvePageFetch = function(targetExtId, reqId, json) {
          if (targetExtId === EXT_ID && pendingFetch[reqId]) {
            var cb = pendingFetch[reqId];
            delete pendingFetch[reqId];
            try {
              var d = JSON.parse(json);
              if (d.error) cb.reject(new Error(d.error));
              else cb.resolve(d);
            } catch(e){ cb.reject(e); }
            return;
          }
          if (typeof prevResolvePageFetch === 'function') prevResolvePageFetch(targetExtId, reqId, json);
        };

        function handleIncomingPortConnectFromBg(portId, portName, metaJson) {
          try {
            var meta = JSON.parse(metaJson || '{}');
            var tf = (meta.frameId !== undefined && meta.frameId !== null) ? Number(meta.frameId) : -1;
            if (tf >= 0 && tf !== MY_FRAME_ID) return;
            var senderObj = {
              id: EXT_ID,
              url: meta.senderUrl || ('https://ext-' + EXT_ID + '.local/'),
              frameId: 0
            };
            var p = createLocalPortObj(portId, portName || 'tabPort', senderObj, false);
            for (var i = 0; i < portListeners.length; i++) {
              try { portListeners[i](p); } catch(e){}
            }
          } catch(e){}
        }

        var prevStorageChanged = window.__userExtNotifyStorageChanged;
        window.__userExtNotifyStorageChanged = function(targetExtId, changesJson, areaName) {
          if (targetExtId === EXT_ID) {
            try {
              var ch = JSON.parse(changesJson || '{}');
              var area = areaName || 'local';
              for (var i = 0; i < storageListeners.length; i++) {
                try { storageListeners[i](ch, area); } catch(e){}
              }
            } catch(e){}
          }
          if (typeof prevStorageChanged === 'function') prevStorageChanged(targetExtId, changesJson, areaName);
        };

        var prevDispatchContent = window.__userExtDispatchToContent;
        window.__userExtDispatchToContent = function(targetExtId, msgJson, reqId, frameIdStr) {
          if (targetExtId === EXT_ID) {
            try {
              var msg = JSON.parse(msgJson || '{}');
              var tf = (frameIdStr !== undefined && frameIdStr !== '') ? Number(frameIdStr) : -1;
              dispatchToLocalListeners(msg, { id: EXT_ID }, reqId || '', tf);
            } catch(e){}
          }
          if (typeof prevDispatchContent === 'function') prevDispatchContent(targetExtId, msgJson, reqId, frameIdStr);
        };

        var prevPortConnectBg = window.__userExtOnPortConnectFromBg;
        window.__userExtOnPortConnectFromBg = function(targetExtId, portId, portName, metaJson) {
          if (targetExtId === EXT_ID) {
            handleIncomingPortConnectFromBg(portId, portName, metaJson);
          }
          if (typeof prevPortConnectBg === 'function') prevPortConnectBg(targetExtId, portId, portName, metaJson);
        };

        var prevPortMsgBg = window.__userExtOnPortMessageFromBg;
        window.__userExtOnPortMessageFromBg = function(targetExtId, portId, msgJson) {
          if (targetExtId === EXT_ID && activePorts[portId]) {
            try { activePorts[portId].__deliverMsg(JSON.parse(msgJson || 'null')); } catch(e){}
          }
          if (typeof prevPortMsgBg === 'function') prevPortMsgBg(targetExtId, portId, msgJson);
        };

        var prevPortDiscBg = window.__userExtOnPortDisconnectFromBg;
        window.__userExtOnPortDisconnectFromBg = function(targetExtId, portId) {
          if (targetExtId === EXT_ID && activePorts[portId]) {
            try { activePorts[portId].__deliverDisconnect(); } catch(e){}
          }
          if (typeof prevPortDiscBg === 'function') prevPortDiscBg(targetExtId, portId);
        };

        var prevExecBg = window.__userExtExecScriptFromBg;
        window.__userExtExecScriptFromBg = function(targetExtId, reqId, code, optsJson) {
          if (targetExtId === EXT_ID) {
            handleIncomingContentExec(reqId, code, optsJson);
          }
          if (typeof prevExecBg === 'function') prevExecBg(targetExtId, reqId, code, optsJson);
        };

        var seenEvMap = window.__metaExtSeenEvSeq = window.__metaExtSeenEvSeq || {};
        function handleMetaExtForwardEvent(d) {
          if (!d || d.extId !== EXT_ID) return;
          var evSeq = Number(d.evSeq || d.seq || 0);
          if (evSeq > 0) {
            if (seenEvMap[evSeq]) return;
            seenEvMap[evSeq] = true;
          }
          var act = d.__metaExtForward || d.act;
          if (act === 'resolve' && pendingMsgs[d.a]) {
            var cb = pendingMsgs[d.a];
            delete pendingMsgs[d.a];
            try {
              var parsed = (d.b === undefined || d.b === '' || d.b === 'null') ? undefined : JSON.parse(d.b);
              cb(parsed);
            } catch(e){ cb(undefined); }
          } else if (act === 'fetchResolve' && pendingFetch[d.a]) {
            window.__userExtResolvePageFetch(EXT_ID, d.a, d.b);
          } else if (act === 'storage') {
            window.__userExtNotifyStorageChanged(EXT_ID, d.a, d.b || 'local');
          } else if (act === 'contentMsg') {
            try {
              var cm = JSON.parse(d.a || '{}');
              var tf = (d.c !== undefined && d.c !== '') ? Number(d.c) : -1;
              dispatchToLocalListeners(cm, { id: EXT_ID }, d.b || '', tf);
            } catch(e){}
          } else if (act === 'portConnect') {
            handleIncomingPortConnectFromBg(d.a, d.b, d.c);
          } else if (act === 'portMsg' && activePorts[d.a]) {
            try { activePorts[d.a].__deliverMsg(JSON.parse(d.b || 'null')); } catch(e){}
          } else if (act === 'portDisc' && activePorts[d.a]) {
            try { activePorts[d.a].__deliverDisconnect(); } catch(e){}
          } else if (act === 'execScript') {
            handleIncomingContentExec(d.a, d.b, d.c);
          }
        }

        if (!window['__metaExtMsgRelay_' + EXT_ID]) {
          window['__metaExtMsgRelay_' + EXT_ID] = true;
          window.addEventListener('message', function(ev) {
            var d = ev && ev.data;
            if (!d || !d.__metaExtForward || d.extId !== EXT_ID) return;
            handleMetaExtForwardEvent(d);
            for (var k = 0; k < window.frames.length; k++) {
              try { window.frames[k].postMessage(d, '*'); } catch(e){}
            }
          });
          if (window !== window.top && SLOT_IDX >= 0 && G && typeof G.pollEvents === 'function') {
            var lastPollEvSeq = (typeof G.getLatestEventSeq === 'function') ? Number(G.getLatestEventSeq(SLOT_IDX) || 0) : 0;
            setInterval(function() {
              try {
                var rawEvs = G.pollEvents(SLOT_IDX, lastPollEvSeq);
                if (!rawEvs || rawEvs === '[]') return;
                var evList = JSON.parse(rawEvs);
                if (!Array.isArray(evList)) return;
                for (var ei = 0; ei < evList.length; ei++) {
                  var evObj = evList[ei];
                  if (evObj && Number(evObj.seq || 0) > lastPollEvSeq) {
                    lastPollEvSeq = Number(evObj.seq);
                  }
                  handleMetaExtForwardEvent(evObj);
                }
              } catch(_){}
            }, 120);
          }
        }

        window.__userExtResolve = function(id, json) {
          var cb = pendingFetch[id];
          if (!cb) return;
          delete pendingFetch[id];
          var d = JSON.parse(json);
          if (d.error) cb.reject(new Error(d.error));
          else cb.resolve(d);
        };

        window.__userExtResolveTabOrScript = function(reqId, payloadJson) {
          var cb = pendingTabOrScriptReplies[reqId];
          if (!cb) return;
          delete pendingTabOrScriptReplies[reqId];
          try { cb(payloadJson === undefined || payloadJson === '' || payloadJson === 'null' ? undefined : JSON.parse(payloadJson)); }
          catch(e) { cb(undefined); }
        };

        window.__userExtOnPortConnect = function(portId, fromSlot, portName, senderUrl, retryCount, explicitFrameId) {
          var retries = Number(retryCount) || 0;
          if (portListeners.length === 0 && retries < 40) {
            setTimeout(function(){
              window.__userExtOnPortConnect(portId, fromSlot, portName, senderUrl, retries + 1, explicitFrameId);
            }, 150);
            return;
          }
          var tabUrl = (B && B.getTabUrl) ? B.getTabUrl(Number(fromSlot)) : (senderUrl || '');
          var origin = '';
          try { origin = senderUrl ? new URL(senderUrl).origin : ''; } catch(_){}
          var resolvedFrameId = (typeof explicitFrameId === 'number' && explicitFrameId >= 0) ? explicitFrameId : ((senderUrl && tabUrl && senderUrl !== tabUrl) ? 1 : 0);
          var senderObj = {
            id: EXT_ID,
            url: senderUrl || tabUrl || '',
            origin: origin,
            frameId: resolvedFrameId,
            tab: Number(fromSlot) >= 0 ? { id: Number(fromSlot) + 1000, windowId: 1, index: Number(fromSlot), active: true, url: tabUrl || senderUrl || '' } : undefined
          };
          var p = createLocalPortObj(portId, portName, senderObj, true);
          for (var i = 0; i < portListeners.length; i++) {
            try { portListeners[i](p); } catch(e){}
          }
        };

        window.__userExtOnPortMessage = function(portId, msgJson, retryCount) {
          if (activePorts[portId]) {
            try { activePorts[portId].__deliverMsg(JSON.parse(msgJson || 'null')); } catch(e){}
          } else {
            var retries = Number(retryCount) || 0;
            if (retries < 40) {
              setTimeout(function(){ window.__userExtOnPortMessage(portId, msgJson, retries + 1); }, 150);
            }
          }
        };

        window.__userExtOnPortDisconnect = function(portId) {
          if (activePorts[portId]) {
            try { activePorts[portId].__deliverDisconnect(); } catch(e){}
          }
        };

        window.__userExtNotifyTabUpdated = function(tabId, changeInfoJson, tabObjJson) {
          try {
            var ci = JSON.parse(changeInfoJson || '{}');
            var tab = JSON.parse(tabObjJson || '{}');
            for (var i = 0; i < tabUpdatedListeners.length; i++) {
              try { tabUpdatedListeners[i](tabId, ci, tab); } catch(e){}
            }
            var navDetails = { tabId: tabId, url: tab.url || '', frameId: 0, parentFrameId: -1, timeStamp: Date.now() };
            if (ci.status === 'loading') {
              for (var j = 0; j < webNavBeforeListeners.length; j++) try { webNavBeforeListeners[j](navDetails); } catch(e){}
              for (var k = 0; k < webNavCommittedListeners.length; k++) try { webNavCommittedListeners[k](navDetails); } catch(e){}
            } else if (ci.status === 'complete') {
              for (var m = 0; m < webNavDomListeners.length; m++) try { webNavDomListeners[m](navDetails); } catch(e){}
              for (var n = 0; n < webNavCompletedListeners.length; n++) try { webNavCompletedListeners[n](navDetails); } catch(e){}
            }
          } catch(e){}
        };

        window.__userExtNotifySubframeNav = function(tabId, frameId, url) {
          try {
            var navDetails = { tabId: tabId, url: url || '', frameId: frameId, parentFrameId: 0, timeStamp: Date.now() };
            for (var j = 0; j < webNavBeforeListeners.length; j++) try { webNavBeforeListeners[j](navDetails); } catch(e){}
            for (var k = 0; k < webNavCommittedListeners.length; k++) try { webNavCommittedListeners[k](navDetails); } catch(e){}
            for (var m = 0; m < webNavDomListeners.length; m++) try { webNavDomListeners[m](navDetails); } catch(e){}
            for (var n = 0; n < webNavCompletedListeners.length; n++) try { webNavCompletedListeners[n](navDetails); } catch(e){}
          } catch(e){}
        };

        window.__userExtDispatch = function(reqId, fromSlot, msgJson, retryAttempt, senderUrl, explicitFrameId) {
          var msg = JSON.parse(msgJson || "{}");
          var replied = false;
          var sendResponse = function(reply) {
            if (replied) return;
            replied = true;
            if (B && typeof B.replyFromBackground === 'function') {
              var outJson = reply === undefined ? 'null' : JSON.stringify(reply);
              B.replyFromBackground(Number(fromSlot), String(reqId), outJson);
            }
          };
          var retries = typeof retryAttempt === 'number' ? retryAttempt : (retryAttempt ? 40 : 0);
          if (listeners.length === 0 && retries < 40) {
            setTimeout(function() {
              window.__userExtDispatch(reqId, fromSlot, msgJson, retries + 1, senderUrl, explicitFrameId);
            }, 150);
            return;
          }
          var tabUrl = (B && B.getTabUrl) ? B.getTabUrl(Number(fromSlot)) : (senderUrl || '');
          var origin = '';
          try { origin = senderUrl ? new URL(senderUrl).origin : ''; } catch(_){}
          var resolvedFrameId = (typeof explicitFrameId === 'number' && explicitFrameId >= 0) ? explicitFrameId : ((senderUrl && tabUrl && senderUrl !== tabUrl) ? 1 : 0);
          var sender = {
            id: EXT_ID,
            url: senderUrl || tabUrl || '',
            origin: origin,
            frameId: resolvedFrameId,
            tab: Number(fromSlot) >= 0 ? {
              id: Number(fromSlot) + 1000,
              windowId: 1,
              index: Number(fromSlot),
              active: true,
              url: tabUrl || senderUrl || ''
            } : undefined
          };
          var returnedTrue = false;
          var promises = [];
          for (var i = 0; i < listeners.length; i++) {
            try {
              var r = listeners[i](msg, sender, sendResponse);
              if (r === true) {
                returnedTrue = true;
              } else if (r && typeof r.then === 'function') {
                promises.push(Promise.resolve(r).then(function(val){
                  if (val !== undefined && !replied) sendResponse(val);
                }, function(){}));
              }
            } catch(e){
              if (B && B.logMsg) B.logMsg('onMessage err: ' + (e && e.message || e));
            }
          }
          if (promises.length > 0) {
            Promise.all(promises).then(function(){
              if (!replied && !returnedTrue) {
                replied = true;
                if (B && B.replyFromBackground) B.replyFromBackground(Number(fromSlot), String(reqId), '__NO_HANDLER__');
              }
            });
          } else if (!returnedTrue && !replied) {
            replied = true;
            if (B && B.replyFromBackground) {
              B.replyFromBackground(Number(fromSlot), String(reqId), '__NO_HANDLER__');
            }
          }
        };

        if (IS_BG && typeof window.importScripts !== 'function') {
          window.importScripts = function() {
            for (var i = 0; i < arguments.length; i++) {
              var p = normalizeExtUrl(String(arguments[i] || ''));
              var u = p.indexOf('://') >= 0 ? p : ('https://ext-' + EXT_ID + '.local/' + p.replace(/^\/+/, ''));
              var xhr = new XMLHttpRequest();
              xhr.open('GET', u, false);
              xhr.send(null);
              if (xhr.status >= 200 && xhr.status < 400 && xhr.responseText) {
                (0, eval)(xhr.responseText);
              }
            }
          };
        }

        (function() {
          var memCaches = {};
          var makeMemCache = function(name) {
            var store = memCaches[name] = memCaches[name] || {};
            var c = {
              match: function(req) {
                var k = typeof req === 'string' ? req : ((req && req.url) || String(req));
                var hit = store[k];
                return Promise.resolve(hit ? (hit.clone ? hit.clone() : hit) : undefined);
              },
              matchAll: function(req) {
                return c.match(req).then(function(r){ return r ? [r] : []; });
              },
              put: function(req, res) {
                var k = typeof req === 'string' ? req : ((req && req.url) || String(req));
                try { store[k] = res && res.clone ? res.clone() : res; } catch(_){ store[k] = res; }
                return Promise.resolve();
              },
              add: function(req) {
                var k = typeof req === 'string' ? req : ((req && req.url) || String(req));
                return fetch(req).then(function(r) {
                  if (r && r.ok) { try { store[k] = r.clone ? r.clone() : r; } catch(_){} }
                });
              },
              addAll: function(reqs) { return Promise.all((reqs || []).map(function(r){ return c.add(r); })); },
              delete: function(req) {
                var k = typeof req === 'string' ? req : ((req && req.url) || String(req));
                var had = k in store; delete store[k]; return Promise.resolve(had);
              },
              keys: function() {
                return Promise.resolve(Object.keys(store).map(function(u){ return typeof Request === 'function' ? new Request(u) : { url: u }; }));
              }
            };
            return c;
          };
          try {
            if (!window.caches || typeof window.caches.open !== 'function') {
              window.caches = {
                open: function(n) { return Promise.resolve(makeMemCache(String(n || 'default'))); },
                has: function(n) { return Promise.resolve(String(n || 'default') in memCaches); },
                delete: function(n) { var k = String(n || 'default'); var had = k in memCaches; delete memCaches[k]; return Promise.resolve(had); },
                keys: function() { return Promise.resolve(Object.keys(memCaches)); },
                match: function() { return Promise.resolve(undefined); }
              };
            } else if (!window.caches.__metaWrapped) {
              var origOpen = window.caches.open.bind(window.caches);
              window.caches.open = function(n) {
                try {
                  return Promise.resolve(origOpen(n)).catch(function(){ return makeMemCache(String(n || 'default')); });
                } catch(_) {
                  return Promise.resolve(makeMemCache(String(n || 'default')));
                }
              };
              window.caches.__metaWrapped = true;
            }
          } catch(_){}
        })();

        if (typeof window.Worker === 'function' && !window['__userExtWorkerPatched']) {
          window['__userExtWorkerPatched'] = true;
          var OrigWorker = window.Worker;
          var attachWorkerBridge = function(wk) {
            try {
              if (typeof MessageChannel !== 'function' || !wk || typeof wk.postMessage !== 'function') return wk;
              var ch = new MessageChannel();
              ch.port1.onmessage = function(ev) {
                var d = ev && ev.data;
                if (!d || !d.__metaExtWorkerFetchReq) return;
                var sendReply = function(ok, payload, errMsg) {
                  try { ch.port1.postMessage({ __metaExtWorkerFetchRes: true, reqId: d.reqId, ok: ok, data: payload, error: errMsg || '' }); } catch(_){}
                };
                if (d.extId && d.extRel && G && typeof G.readExtResourceBase64 === 'function') {
                  try {
                    var rawRes = G.readExtResourceBase64(d.extId, d.extRel);
                    if (rawRes) {
                      var parsedRes = JSON.parse(rawRes);
                      if (parsedRes && parsedRes.ok) {
                        sendReply(true, {
                          status: parsedRes.status || 200,
                          statusText: parsedRes.statusText || 'OK',
                          contentType: parsedRes.contentType || 'application/octet-stream',
                          headers: { 'content-type': parsedRes.contentType || 'application/octet-stream' },
                          bodyBase64: parsedRes.bodyBase64 || ''
                        });
                        return;
                      }
                    }
                  } catch(_){}
                }
                performNativeFetch(d.url, d.method || 'GET', d.headersObj || {}, d.bodyText || '', d.bodyBase64 || '').then(function(resp) {
                  return resp.arrayBuffer().then(function(ab) {
                    var hdrs = {};
                    if (resp.headers && resp.headers.forEach) resp.headers.forEach(function(v, k){ hdrs[k] = v; });
                    sendReply(true, {
                      status: resp.status,
                      statusText: resp.statusText,
                      contentType: hdrs['content-type'] || 'application/octet-stream',
                      headers: hdrs,
                      bodyBase64: uint8ToBase64(new Uint8Array(ab))
                    });
                  });
                }).catch(function(err) {
                  sendReply(false, null, (err && err.message) || 'Worker fetch failed');
                });
              };
              wk.postMessage({ __metaExtInitPort: true }, [ch.port2]);
            } catch(_){}
            return wk;
          };
          window.Worker = function(scriptURL, options) {
            var rawUrl = (scriptURL && typeof scriptURL === 'object' && scriptURL.href) ? scriptURL.href : String(scriptURL || '');
            var u = normalizeExtUrl(rawUrl);
            var m = u.match(/^https:\/\/ext-([^.]+)\.local\/(.*)$/i);
            if (m && location.origin === ('https://ext-' + m[1] + '.local')) {
              var hashIdx = u.indexOf('#');
              var basePart = hashIdx >= 0 ? u.slice(0, hashIdx) : u;
              var hashPart = hashIdx >= 0 ? u.slice(hashIdx) : '';
              var sep = basePart.indexOf('?') >= 0 ? '&' : '?';
              return attachWorkerBridge(new OrigWorker(basePart + sep + '_extw=1' + hashPart, options));
            }
            if (m && location.origin !== ('https://ext-' + m[1] + '.local')) {
              try {
                var wExtId = m[1];
                var baseDir = u.slice(0, u.lastIndexOf('/') + 1);
                var xhr = new XMLHttpRequest();
                xhr.open('GET', u, false);
                xhr.send(null);
                if (xhr.status >= 200 && xhr.status < 400 && xhr.responseText) {
                  var sharedPreamble =
                    'self.__EXT_ID=' + JSON.stringify(wExtId) + ';' +
                    'self.__EXT_BASE_URL=' + JSON.stringify(baseDir) + ';' +
                    'self.__EXT_ORIGIN=' + JSON.stringify('https://ext-' + wExtId + '.local') + ';' +
                    'self.chrome=self.chrome||{runtime:{id:self.__EXT_ID,getURL:function(p){return self.__EXT_ORIGIN+"/"+String(p||"").replace(/^(?:\\.?\\/)+/,"");}}};' +
                    'self.browser=self.browser||self.chrome;' +
                    'var _bp=null,_bq=[],_pb={},_bs=1;' +
                    'self.addEventListener("message",function(ev){if(ev&&ev.data&&ev.data.__metaExtInitPort&&ev.ports&&ev.ports[0]){_bp=ev.ports[0];_bp.onmessage=function(m){var md=m&&m.data;if(!md||!md.__metaExtWorkerFetchRes)return;var c=_pb[md.reqId];if(!c)return;delete _pb[md.reqId];if(md.ok)c.resolve(md.data);else c.reject(new Error(md.error||"Worker fetch failed"));};while(_bq.length){try{_bp.postMessage(_bq.shift());}catch(_){break;}}if(typeof ev.stopImmediatePropagation==="function")ev.stopImmediatePropagation();}});' +
                    'var _u8f=function(b){if(!b)return new Uint8Array(0);var s=atob(b),a=new Uint8Array(s.length);for(var i=0;i<s.length;i++)a[i]=s.charCodeAt(i);return a;};' +
                    'var _u8t=function(u){var p=[];for(var i=0;i<u.length;i+=0x8000)p.push(String.fromCharCode.apply(null,u.subarray(i,i+0x8000)));return btoa(p.join(""));};' +
                    'var _bf=function(url,ini,eid,erel){return new Promise(function(res,rej){var id="wb_"+(_bs++);_pb[id]={resolve:function(d){try{var bytes=_u8f(d.bodyBase64||"");var h=new Headers();if(d.headers)Object.keys(d.headers).forEach(function(k){try{h.append(k,String(d.headers[k]));}catch(_){}});if(!h.has("content-type")&&d.contentType)h.set("content-type",d.contentType);var ns=(d.status===204||d.status===205||d.status===304);res(new Response(ns?null:bytes,{status:d.status||200,statusText:d.statusText||"OK",headers:h}));}catch(e){rej(e);}},reject:rej};var ho={};if(ini&&ini.headers){if(typeof Headers!=="undefined"&&ini.headers instanceof Headers)ini.headers.forEach(function(v,k){ho[k]=v;});else if(typeof ini.headers==="object")Object.assign(ho,ini.headers);}var snd=function(bt,bb){var msg={__metaExtWorkerFetchReq:true,reqId:id,url:url,method:(ini&&ini.method)||"GET",headersObj:ho,bodyText:bt,bodyBase64:bb,extId:eid||"",extRel:erel||""};if(_bp)_bp.postMessage(msg);else _bq.push(msg);};var b=ini&&ini.body;if(b===undefined||b===null)snd("","");else if(typeof b==="string")snd(b,"");else if(b instanceof ArrayBuffer)snd("",_u8t(new Uint8Array(b)));else if(ArrayBuffer.isView(b))snd("",_u8t(new Uint8Array(b.buffer,b.byteOffset,b.byteLength)));else if(typeof Blob!=="undefined"&&b instanceof Blob)b.arrayBuffer().then(function(ab){snd("",_u8t(new Uint8Array(ab)));});else snd(String(b),"");});};' +
                    'var _origFetch=self.fetch;self.fetch=function(inp,ini){var ru=typeof inp==="string"?inp:((inp&&(inp.url||inp.href))||"");var nu=String(ru).replace(/^(?:chrome|moz)-extension:\\/\\/[^\\/]+\\//i,self.__EXT_ORIGIN+"/");if(nu&&nu.indexOf("://")<0&&nu.indexOf("data:")!==0&&nu.indexOf("blob:")!==0){try{nu=new URL(nu,self.__EXT_BASE_URL).href;}catch(_){}}var nextInp=(nu!==ru)?((typeof Request!=="undefined"&&inp instanceof Request)?new Request(nu,inp):nu):inp;var em=nu.match(/^https:\\/\\/ext-([^.]+)\\.local\\/([^?#]*)/i);if(em)return _origFetch(nextInp,ini).catch(function(){return _bf(nu,ini,em[1],decodeURIComponent(em[2]||""));});if(nu.indexOf("http")===0)return _origFetch(nextInp,ini).catch(function(){return _bf(nu,ini);});return _origFetch(nextInp,ini);};' +
                    'if(typeof self.XMLHttpRequest==="function"){var _origXhrOpen=self.XMLHttpRequest.prototype.open;self.XMLHttpRequest.prototype.open=function(mth,ru){var s=String(ru||"").replace(/^(?:chrome|moz)-extension:\\/\\/[^\\/]+\\//i,self.__EXT_ORIGIN+"/");if(s&&s.indexOf("://")<0&&s.indexOf("data:")!==0&&s.indexOf("blob:")!==0){try{s=new URL(s,self.__EXT_BASE_URL).href;}catch(_){}}var a=Array.prototype.slice.call(arguments);a[1]=s;return _origXhrOpen.apply(this,a);};}';
                  var classicImportShim =
                    'var _origImport=typeof self.importScripts==="function"?self.importScripts.bind(self):null;' +
                    'self.importScripts=function(){for(var i=0;i<arguments.length;i++){var raw=String(arguments[i]||"").replace(/^(?:chrome|moz)-extension:\\/\\/[^\\/]+\\//i,self.__EXT_ORIGIN+"/");var resolved=raw.indexOf("://")>=0?raw:new URL(raw,self.__EXT_BASE_URL).href;if(resolved.indexOf(self.__EXT_ORIGIN)===0){var x=new XMLHttpRequest();x.open("GET",resolved,false);x.send(null);if(x.status>=200&&x.status<400&&x.responseText)(0,eval)(x.responseText);}else if(_origImport){_origImport(resolved);}}};';
                  var isMod = options && options.type === 'module';
                  var workerSrc;
                  if (isMod) {
                    var resolveModSpec = function(spec) {
                      var s = String(spec || '').replace(/^(?:chrome|moz)-extension:\/\/[^/]+\//i, 'https://ext-' + wExtId + '.local/');
                      if (s.indexOf('./') === 0 || s.indexOf('../') === 0 || s.indexOf('/') === 0) {
                        try { return new URL(s, u).href; } catch(_){}
                      }
                      return s;
                    };
                    var modBody = xhr.responseText
                      .replace(/(\b(?:import|export)\b[^'"\n;]*?\bfrom\s*['"])([^'"]+)(['"])/g, function(_, p1, sp, p3){ return p1 + resolveModSpec(sp) + p3; })
                      .replace(/(\bimport\s*['"])([^'"]+)(['"])/g, function(_, p1, sp, p3){ return p1 + resolveModSpec(sp) + p3; })
                      .replace(/(\bimport\s*\(\s*['"])([^'"]+)(['"]\s*\))/g, function(_, p1, sp, p3){ return p1 + resolveModSpec(sp) + p3; })
                      .replace(/\bimport\.meta\.url\b/g, JSON.stringify(u));
                    workerSrc = sharedPreamble + '\n' + modBody;
                  } else {
                    workerSrc = sharedPreamble + classicImportShim + '\n' + xhr.responseText;
                  }
                  var blobUrl = URL.createObjectURL(new Blob([workerSrc], { type: 'application/javascript' }));
                  return attachWorkerBridge(new OrigWorker(blobUrl, options));
                }
              } catch(e){}
            }
            return attachWorkerBridge(new OrigWorker(u !== rawUrl ? u : scriptURL, options));
          };
          window.Worker.prototype = OrigWorker.prototype;
        }

        if (IS_BG) {
          self.clients = self.clients || {
            matchAll: function(){ return Promise.resolve([]); },
            claim: function(){ return Promise.resolve(); }
          };
          self.skipWaiting = self.skipWaiting || function(){ return Promise.resolve(); };
          self.registration = self.registration || {
            scope: 'https://ext-' + EXT_ID + '.local/',
            active: { state: 'activated' },
            update: function(){ return Promise.resolve(); }
          };
          if (!window['__metaExtSwEventsFired_' + EXT_ID]) {
            window['__metaExtSwEventsFired_' + EXT_ID] = true;
            var fireSwLifecycle = function() {
              try {
                var mkEvt = function(name) {
                  var ev = new Event(name);
                  ev.waitUntil = function(p) { return Promise.resolve(p); };
                  return ev;
                };
                self.dispatchEvent(mkEvt('install'));
                setTimeout(function() {
                  try { self.dispatchEvent(mkEvt('activate')); } catch(_){}
                }, 15);
              } catch(_){}
            };
            if (document.readyState === 'complete') setTimeout(fireSwLifecycle, 25);
            else window.addEventListener('load', function(){ setTimeout(fireSwLifecycle, 25); }, { once: true });
          }
        }

        function rewriteFetchInput(input, normUrl, rawUrl) {
          if (normUrl === rawUrl) return input;
          if (typeof Request !== 'undefined' && input instanceof Request) {
            return new Request(normUrl, input);
          }
          return normUrl;
        }

        if (!window['__metaExtFetchWrapped_' + EXT_ID]) {
          window['__metaExtFetchWrapped_' + EXT_ID] = true;
          var origFetch = window.fetch;
          if (IS_EXT_CTX && B) {
            window.fetch = function(input, init) {
              var rawUrl = typeof input === 'string' ? input : ((input && input.url) || (input && input.href) || String(input || ''));
              var normUrl = normalizeExtUrl(rawUrl);
              if (!normUrl.startsWith('http') || normUrl.startsWith('https://ext-' + EXT_ID + '.local/')) {
                return origFetch(rewriteFetchInput(input, normUrl, rawUrl), init);
              }
              return serializeRequestForNative(input, init).then(function(reqData){
                return performNativeFetch(reqData.url, reqData.method, reqData.headersObj, reqData.bodyText, reqData.bodyBase64);
              });
            };

            if (typeof window.XMLHttpRequest === 'function' && !window['__metaExtXhrWrapped']) {
              window['__metaExtXhrWrapped'] = true;
              var OrigXHR = window.XMLHttpRequest;
              window.XMLHttpRequest = function() {
                var inner = new OrigXHR();
                var _method = 'GET';
                var _url = '';
                var _async = true;
                var _headers = {};
                var _useNative = false;
                var _respType = '';
                var _listeners = {};
                var proxy = {
                  DONE: 4, OPENED: 1, HEADERS_RECEIVED: 2, LOADING: 3, UNSENT: 0,
                  readyState: 0, status: 0, statusText: '', responseText: '', response: null, responseURL: '', responseType: '', timeout: 0, withCredentials: false,
                  onreadystatechange: null, onload: null, onerror: null, onloadend: null, onprogress: null, onabort: null, ontimeout: null,
                  upload: { addEventListener: function(){}, removeEventListener: function(){} },
                  addEventListener: function(t, fn){ if (!_listeners[t]) _listeners[t] = []; _listeners[t].push(fn); },
                  removeEventListener: function(t, fn){ var l = _listeners[t]; if (l) { var i = l.indexOf(fn); if (i >= 0) l.splice(i, 1); } },
                  setRequestHeader: function(k, v){ _headers[k] = v; if (!_useNative) try { inner.setRequestHeader(k, v); } catch(_){} },
                  overrideMimeType: function(m){ if (!_useNative) try { inner.overrideMimeType(m); } catch(_){} },
                  getResponseHeader: function(k){
                    if (!_useNative) return inner.getResponseHeader(k);
                    return proxy.__resHeaders ? (proxy.__resHeaders[String(k || '').toLowerCase()] || null) : null;
                  },
                  getAllResponseHeaders: function(){
                    if (!_useNative) return inner.getAllResponseHeaders();
                    var h = proxy.__resHeaders || {};
                    return Object.keys(h).map(function(k){ return k + ': ' + h[k]; }).join('\r\n');
                  },
                  open: function(m, u, asyncFlag) {
                    _method = m || 'GET';
                    _url = normalizeExtUrl(String(u || ''));
                    _async = asyncFlag !== false;
                    _useNative = _async && _url.indexOf('http') === 0 && _url.indexOf('https://ext-' + EXT_ID + '.local/') !== 0;
                    proxy.readyState = 1;
                    if (!_useNative) {
                      inner.onreadystatechange = function(){
                        proxy.readyState = inner.readyState; proxy.status = inner.status; proxy.statusText = inner.statusText;
                        proxy.responseText = inner.responseType === '' || inner.responseType === 'text' ? inner.responseText : '';
                        proxy.response = inner.response; proxy.responseURL = inner.responseURL;
                        if (typeof proxy.onreadystatechange === 'function') proxy.onreadystatechange();
                        (_listeners.readystatechange || []).forEach(function(fn){ fn(); });
                      };
                      inner.onload = function(e){ if (typeof proxy.onload === 'function') proxy.onload(e); (_listeners.load || []).forEach(function(fn){ fn(e); }); };
                      inner.onerror = function(e){ if (typeof proxy.onerror === 'function') proxy.onerror(e); (_listeners.error || []).forEach(function(fn){ fn(e); }); };
                      inner.onloadend = function(e){ if (typeof proxy.onloadend === 'function') proxy.onloadend(e); (_listeners.loadend || []).forEach(function(fn){ fn(e); }); };
                      inner.responseType = proxy.responseType || '';
                      inner.open.apply(inner, arguments);
                    }
                  },
                  send: function(body) {
                    if (!_useNative) {
                      inner.responseType = proxy.responseType || '';
                      return inner.send(body);
                    }
                    _respType = proxy.responseType || '';
                    serializeRequestForNative(_url, { method: _method, headers: _headers, body: body }).then(function(reqData){
                      return performNativeFetch(reqData.url, reqData.method, reqData.headersObj, reqData.bodyText, reqData.bodyBase64);
                    }).then(function(resp){
                      proxy.status = resp.status;
                      proxy.statusText = resp.statusText;
                      proxy.responseURL = resp.url;
                      var hdrMap = {};
                      if (resp.headers && resp.headers.forEach) resp.headers.forEach(function(v, k){ hdrMap[String(k).toLowerCase()] = v; });
                      proxy.__resHeaders = hdrMap;
                      var finishRead = function(val, txt) {
                        proxy.response = val;
                        proxy.responseText = txt;
                        proxy.readyState = 4;
                        if (typeof proxy.onreadystatechange === 'function') proxy.onreadystatechange();
                        (_listeners.readystatechange || []).forEach(function(fn){ fn(); });
                        var ev = { type: 'load', target: proxy };
                        if (typeof proxy.onload === 'function') proxy.onload(ev);
                        (_listeners.load || []).forEach(function(fn){ fn(ev); });
                        if (typeof proxy.onloadend === 'function') proxy.onloadend(ev);
                        (_listeners.loadend || []).forEach(function(fn){ fn(ev); });
                      };
                      if (_respType === 'arraybuffer') resp.arrayBuffer().then(function(ab){ finishRead(ab, ''); });
                      else if (_respType === 'blob') resp.blob().then(function(bl){ finishRead(bl, ''); });
                      else if (_respType === 'json') resp.text().then(function(t){ try { finishRead(JSON.parse(t), t); } catch(_){ finishRead(null, t); } });
                      else resp.text().then(function(t){ finishRead(t, t); });
                    }).catch(function(err){
                      proxy.readyState = 4;
                      var ev = { type: 'error', target: proxy, error: err };
                      if (typeof proxy.onreadystatechange === 'function') proxy.onreadystatechange();
                      (_listeners.readystatechange || []).forEach(function(fn){ fn(); });
                      if (typeof proxy.onerror === 'function') proxy.onerror(ev);
                      (_listeners.error || []).forEach(function(fn){ fn(ev); });
                      if (typeof proxy.onloadend === 'function') proxy.onloadend(ev);
                      (_listeners.loadend || []).forEach(function(fn){ fn(ev); });
                    });
                  },
                  abort: function(){ if (!_useNative) try { inner.abort(); } catch(_){} }
                };
                return proxy;
              };
            }
          } else if (G && typeof origFetch === 'function') {
            window.fetch = function(input, init) {
              var rawUrl = typeof input === 'string' ? input : ((input && input.url) || (input && input.href) || '');
              var normUrl = normalizeExtUrl(rawUrl);
              if (normUrl.indexOf('https://ext-') === 0) {
                var extMatch = normUrl.match(/^https:\/\/ext-([^.]+)\.local\/([^?#]*)/i);
                return origFetch(rewriteFetchInput(input, normUrl, rawUrl), init).catch(function(err) {
                  if (extMatch && G && typeof G.readExtResourceBase64 === 'function') {
                    try {
                      var rawRes = G.readExtResourceBase64(extMatch[1], decodeURIComponent(extMatch[2] || ''));
                      if (rawRes) {
                        var parsed = JSON.parse(rawRes);
                        if (parsed && parsed.ok) {
                          return buildFetchResponse({
                            status: parsed.status || 200,
                            statusText: parsed.statusText || 'OK',
                            bodyBase64: parsed.bodyBase64 || '',
                            contentType: parsed.contentType || 'application/octet-stream',
                            headers: { 'content-type': parsed.contentType || 'application/octet-stream' }
                          }, normUrl);
                        }
                      }
                    } catch(_){}
                  }
                  throw err;
                });
              }
              if (normUrl.indexOf('http') !== 0) {
                return origFetch(input, init);
              }
              var targetOrigin = '';
              try { targetOrigin = new URL(normUrl, location.href).origin; } catch(_){}
              if (!targetOrigin || targetOrigin === location.origin) {
                return origFetch(input, init);
              }
              var reqClone = (typeof Request !== 'undefined' && input instanceof Request) ? input.clone() : input;
              return origFetch(input, init).catch(function(err) {
                return serializeRequestForNative(reqClone, init).then(function(reqData){
                  return performNativeFetch(reqData.url, reqData.method, reqData.headersObj, reqData.bodyText, reqData.bodyBase64);
                });
              });
            };

            if (typeof window.XMLHttpRequest === 'function' && !window['__metaExtContentXhrWrapped']) {
              window['__metaExtContentXhrWrapped'] = true;
              var OrigContentXHR = window.XMLHttpRequest;
              window.XMLHttpRequest = function() {
                var inner = new OrigContentXHR();
                var _method = 'GET';
                var _url = '';
                var _async = true;
                var _headers = {};
                var _fallbackUsed = false;
                var _listeners = {};
                var isExternalThirdParty = function(u) {
                  if (!u || u.indexOf('http') !== 0) return false;
                  try {
                    var parsed = new URL(u, location.href);
                    if (parsed.origin === location.origin) return false;
                    var h = parsed.hostname.toLowerCase();
                    if (h.endsWith('.local') || h.indexOf('google.com') >= 0 || h.indexOf('gstatic.com') >= 0 || h.indexOf('recaptcha.net') >= 0 || h.indexOf('meta.com') >= 0 || h.indexOf('facebook.com') >= 0 || h.indexOf('fbsbx.com') >= 0) return false;
                    return true;
                  } catch(_) { return false; }
                };
                var isExtOrThirdParty = function(u) {
                  if (!u || u.indexOf('http') !== 0) return false;
                  if (u.indexOf('https://ext-') === 0) return true;
                  return isExternalThirdParty(u);
                };
                var tryXhrFallback = function(errEvent, body) {
                  _fallbackUsed = true;
                  var rt = proxy.responseType || '';
                  var em = _url.match(/^https:\/\/ext-([^.]+)\.local\/([^?#]*)/i);
                  if (em && G && typeof G.readExtResourceBase64 === 'function') {
                    try {
                      var rawRes = G.readExtResourceBase64(em[1], decodeURIComponent(em[2] || ''));
                      if (rawRes) {
                        var parsedRes = JSON.parse(rawRes);
                        if (parsedRes && parsedRes.ok) {
                          var extResp = buildFetchResponse({
                            status: parsedRes.status || 200,
                            statusText: parsedRes.statusText || 'OK',
                            bodyBase64: parsedRes.bodyBase64 || '',
                            contentType: parsedRes.contentType || 'application/octet-stream',
                            headers: { 'content-type': parsedRes.contentType || 'application/octet-stream' }
                          }, _url);
                          proxy.status = extResp.status;
                          proxy.statusText = extResp.statusText;
                          proxy.responseURL = _url;
                          proxy.__resHeaders = { 'content-type': parsedRes.contentType || 'application/octet-stream' };
                          var finishExt = function(val, txt) {
                            proxy.response = val; proxy.responseText = txt; proxy.readyState = 4;
                            emitLocal('readystatechange', { type: 'readystatechange', target: proxy });
                            var ev = { type: 'load', target: proxy };
                            emitLocal('load', ev);
                            emitLocal('loadend', ev);
                          };
                          if (rt === 'arraybuffer') extResp.arrayBuffer().then(function(ab){ finishExt(ab, ''); });
                          else if (rt === 'blob') extResp.blob().then(function(bl){ finishExt(bl, ''); });
                          else if (rt === 'json') extResp.text().then(function(t){ try { finishExt(JSON.parse(t), t); } catch(_){ finishExt(null, t); } });
                          else extResp.text().then(function(t){ finishExt(t, t); });
                          return;
                        }
                      }
                    } catch(_){}
                  }
                  serializeRequestForNative(_url, { method: _method, headers: _headers, body: body }).then(function(reqData){
                    return performNativeFetch(reqData.url, reqData.method, reqData.headersObj, reqData.bodyText, reqData.bodyBase64);
                  }).then(function(resp){
                    proxy.status = resp.status;
                    proxy.statusText = resp.statusText;
                    proxy.responseURL = resp.url;
                    var hdrMap = {};
                    if (resp.headers && resp.headers.forEach) resp.headers.forEach(function(v, k){ hdrMap[String(k).toLowerCase()] = v; });
                    proxy.__resHeaders = hdrMap;
                    var finish = function(val, txt) {
                      proxy.response = val; proxy.responseText = txt; proxy.readyState = 4;
                      emitLocal('readystatechange', { type: 'readystatechange', target: proxy });
                      var ev = { type: 'load', target: proxy };
                      emitLocal('load', ev);
                      emitLocal('loadend', ev);
                    };
                    if (rt === 'arraybuffer') resp.arrayBuffer().then(function(ab){ finish(ab, ''); });
                    else if (rt === 'blob') resp.blob().then(function(bl){ finish(bl, ''); });
                    else if (rt === 'json') resp.text().then(function(t){ try { finish(JSON.parse(t), t); } catch(_){ finish(null, t); } });
                    else resp.text().then(function(t){ finish(t, t); });
                  }).catch(function(err){
                    proxy.readyState = 4;
                    emitLocal('readystatechange', { type: 'readystatechange', target: proxy });
                    emitLocal('error', err || errEvent);
                    emitLocal('loadend', err || errEvent);
                  });
                };
                var emitLocal = function(t, ev) {
                  var prop = proxy['on' + t];
                  if (typeof prop === 'function') try { prop.call(proxy, ev); } catch(_){}
                  var list = _listeners[t] || [];
                  for (var i = 0; i < list.length; i++) {
                    try { list[i].call(proxy, ev); } catch(_){}
                  }
                };
                var proxy = {
                  DONE: 4, OPENED: 1, HEADERS_RECEIVED: 2, LOADING: 3, UNSENT: 0,
                  readyState: 0, status: 0, statusText: '', responseText: '', response: null, responseURL: '', responseType: '', timeout: 0, withCredentials: false,
                  onreadystatechange: null, onload: null, onerror: null, onloadend: null, onprogress: null, onabort: null, ontimeout: null,
                  upload: inner.upload,
                  addEventListener: function(t, fn){ if (typeof fn === 'function') { if (!_listeners[t]) _listeners[t] = []; if (_listeners[t].indexOf(fn) < 0) _listeners[t].push(fn); } },
                  removeEventListener: function(t, fn){ var l = _listeners[t]; if (l) { var i = l.indexOf(fn); if (i >= 0) l.splice(i, 1); } },
                  setRequestHeader: function(k, v){ _headers[k] = v; inner.setRequestHeader(k, v); },
                  overrideMimeType: function(m){ inner.overrideMimeType(m); },
                  getResponseHeader: function(k){ return _fallbackUsed && proxy.__resHeaders ? (proxy.__resHeaders[String(k || '').toLowerCase()] || null) : inner.getResponseHeader(k); },
                  getAllResponseHeaders: function(){ return _fallbackUsed && proxy.__resHeaders ? Object.keys(proxy.__resHeaders).map(function(k){ return k + ': ' + proxy.__resHeaders[k]; }).join('\r\n') : inner.getAllResponseHeaders(); },
                  open: function(m, u, asyncFlag) {
                    _method = m || 'GET';
                    _url = normalizeExtUrl(String(u || ''));
                    _async = asyncFlag !== false;
                    var openArgs = Array.prototype.slice.call(arguments);
                    if (_url !== u) openArgs[1] = _url;
                    inner.open.apply(inner, openArgs);
                    proxy.readyState = 1;
                  },
                  send: function(body) {
                    inner.responseType = proxy.responseType || '';
                    inner.timeout = proxy.timeout || 0;
                    inner.withCredentials = Boolean(proxy.withCredentials);
                    inner.onreadystatechange = function() {
                      if (_fallbackUsed) return;
                      if (inner.readyState === 4 && inner.status === 0 && _async && isExtOrThirdParty(_url)) return;
                      proxy.readyState = inner.readyState; proxy.status = inner.status; proxy.statusText = inner.statusText;
                      try { proxy.responseText = (inner.responseType === '' || inner.responseType === 'text') ? inner.responseText : ''; } catch(_){}
                      try { proxy.response = inner.response; } catch(_){}
                      proxy.responseURL = inner.responseURL;
                      emitLocal('readystatechange', { type: 'readystatechange', target: proxy });
                    };
                    inner.onload = function(e){
                      if (_fallbackUsed) return;
                      if (inner.status === 0 && _async && isExtOrThirdParty(_url)) return;
                      emitLocal('load', e);
                    };
                    inner.onloadend = function(e){
                      if (_fallbackUsed) return;
                      if (inner.status === 0 && _async && isExtOrThirdParty(_url)) return;
                      emitLocal('loadend', e);
                    };
                    inner.onprogress = function(e){ if (!_fallbackUsed) emitLocal('progress', e); };
                    inner.onabort = function(e){ if (!_fallbackUsed) emitLocal('abort', e); };
                    inner.ontimeout = function(e){ if (!_fallbackUsed) emitLocal('timeout', e); };
                    inner.onerror = function(e) {
                      if (_async && isExtOrThirdParty(_url) && !_fallbackUsed) {
                        tryXhrFallback(e, body);
                        return;
                      }
                      emitLocal('error', e);
                    };
                    inner.send(body);
                  },
                  abort: function(){ try { inner.abort(); } catch(_){} }
                };
                return proxy;
              };
            }
          }
        }

        function doStorageGet(keys, cb) {
          if (typeof keys === 'function') { cb = keys; keys = null; }
          var r = {};
          try {
            var kArg = keys == null ? 'null' : JSON.stringify(typeof keys === 'string' ? [keys] : keys);
            var raw = B ? B.storageGet(kArg) : (G ? G.storageGet(EXT_ID, kArg) : '{}');
            r = JSON.parse(raw || '{}');
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(r); }, 0);
          return Promise.resolve(r);
        }

        function doStorageSet(obj, cb) {
          try {
            var payload = JSON.stringify(obj || {});
            if (B) B.storageSet(payload);
            else if (G) G.storageSet(EXT_ID, payload);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doStorageRemove(keys, cb) {
          try {
            var arr = JSON.stringify(Array.isArray(keys) ? keys : [keys]);
            if (B) B.storageRemove(arr);
            else if (G) G.storageRemove(EXT_ID, arr);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doStorageClear(cb) {
          try {
            if (B && B.storageClear) B.storageClear();
            else if (G && G.storageClear) G.storageClear(EXT_ID);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        var storageArea = {
          get: doStorageGet,
          set: doStorageSet,
          remove: doStorageRemove,
          clear: doStorageClear,
          getKeys: function(cb) {
            return doStorageGet(null, null).then(function(all){
              var ks = Object.keys(all || {});
              if (typeof cb === 'function') setTimeout(function(){ cb(ks); }, 0);
              return ks;
            });
          },
          getBytesInUse: function(keys, cb) {
            if (typeof keys === 'function') { cb = keys; keys = null; }
            return doStorageGet(keys, null).then(function(obj){
              var n = JSON.stringify(obj || {}).length;
              if (typeof cb === 'function') setTimeout(function(){ cb(n); }, 0);
              return n;
            });
          }
        };

        function doSessionGet(keys, cb) {
          if (typeof keys === 'function') { cb = keys; keys = null; }
          var r = {};
          try {
            var kArg = keys == null ? 'null' : JSON.stringify(typeof keys === 'string' ? [keys] : keys);
            var raw = (B && B.sessionStorageGet) ? B.sessionStorageGet(kArg) : (G && G.sessionStorageGet ? G.sessionStorageGet(EXT_ID, kArg) : '{}');
            r = JSON.parse(raw || '{}');
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(r); }, 0);
          return Promise.resolve(r);
        }

        var sessionArea = {
          get: doSessionGet,
          set: function(obj, cb) {
            try {
              var payload = JSON.stringify(obj || {});
              if (B && B.sessionStorageSet) B.sessionStorageSet(payload);
              else if (G && G.sessionStorageSet) G.sessionStorageSet(EXT_ID, payload);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          },
          remove: function(keys, cb) {
            try {
              var arr = JSON.stringify(Array.isArray(keys) ? keys : [keys]);
              if (B && B.sessionStorageRemove) B.sessionStorageRemove(arr);
              else if (G && G.sessionStorageRemove) G.sessionStorageRemove(EXT_ID, arr);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          },
          clear: function(cb) {
            try {
              if (B && B.sessionStorageClear) B.sessionStorageClear();
              else if (G && G.sessionStorageClear) G.sessionStorageClear(EXT_ID);
            } catch(e){}
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          },
          setAccessLevel: function(opts, cb) {
            if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
            return Promise.resolve();
          },
          getKeys: function(cb) {
            return doSessionGet(null, null).then(function(all){
              var ks = Object.keys(all || {});
              if (typeof cb === 'function') setTimeout(function(){ cb(ks); }, 0);
              return ks;
            });
          },
          getBytesInUse: function(keys, cb) {
            if (typeof keys === 'function') { cb = keys; keys = null; }
            return doSessionGet(keys, null).then(function(obj){
              var n = JSON.stringify(obj || {}).length;
              if (typeof cb === 'function') setTimeout(function(){ cb(n); }, 0);
              return n;
            });
          }
        };

        function sendMsgImpl(a, b, c) {
          var msg = a;
          var cb = typeof b === 'function' ? b : (typeof c === 'function' ? c : undefined);
          if (typeof a === 'string' && arguments.length >= 2 && typeof b !== 'function') {
            msg = b;
            cb = typeof c === 'function' ? c : undefined;
          }
          var reqId = nextUid('m');
          return new Promise(function(resolve) {
            var done = false;
            var pollTimer = null;
            var finish = function(val) {
              if (done) return;
              done = true;
              if (pollTimer !== null) {
                clearInterval(pollTimer);
                pollTimer = null;
              }
              resolve(val);
              if (typeof cb === 'function') {
                try { cb(val); } catch(e){}
              }
            };
            pendingMsgs[reqId] = finish;
            if (G && typeof G.takeReply === 'function') {
              pollTimer = setInterval(function() {
                if (done) {
                  clearInterval(pollTimer);
                  pollTimer = null;
                  return;
                }
                try {
                  var rep = G.takeReply(reqId);
                  if (rep !== null && rep !== undefined) {
                    window.__userExtResolvePageMsg(EXT_ID, reqId, String(rep));
                  }
                } catch(e){}
              }, 40);
            }
            setTimeout(function(){
              if (pendingMsgs[reqId]) {
                delete pendingMsgs[reqId];
                finish(undefined);
              }
            }, 60000);

            var payloadStr = JSON.stringify(msg === undefined ? {} : msg);
            var sUrl = String(location.href || '');
            if (G && typeof G.sendToBackgroundWithFrame === 'function') {
              G.sendToBackgroundWithFrame(EXT_ID, SLOT_IDX, reqId, payloadStr, sUrl, MY_FRAME_ID);
            } else if (G && typeof G.sendToBackgroundWithUrl === 'function') {
              G.sendToBackgroundWithUrl(EXT_ID, SLOT_IDX, reqId, payloadStr, sUrl);
            } else if (G && typeof G.sendToBackground === 'function') {
              G.sendToBackground(EXT_ID, SLOT_IDX, reqId, payloadStr);
            } else if (B && typeof B.sendToBackgroundWithFrame === 'function') {
              B.sendToBackgroundWithFrame(reqId, payloadStr, sUrl, MY_FRAME_ID);
            } else if (B && typeof B.sendToBackgroundWithUrl === 'function') {
              B.sendToBackgroundWithUrl(reqId, payloadStr, sUrl);
            } else if (B && typeof B.sendToBackground === 'function') {
              B.sendToBackground(reqId, payloadStr);
            } else {
              finish(undefined);
            }
          });
        }

        function queryTabsFiltered(q, cb) {
          var arr = [{ id: 1000, windowId: 1, index: 0, active: true, url: location.href, status: 'complete' }];
          try {
            if (B && typeof B.queryTabs === 'function') {
              var raw = JSON.parse(B.queryTabs() || '[]');
              if (Array.isArray(raw) && raw.length > 0) arr = raw;
            }
          } catch(e){}
          if (q && typeof q === 'object') {
            arr = arr.filter(function(t) {
              if (q.active !== undefined && Boolean(t.active) !== Boolean(q.active)) return false;
              if (q.index !== undefined && t.index !== q.index) return false;
              if (q.status !== undefined && t.status !== q.status) return false;
              if (q.url !== undefined) {
                var patterns = Array.isArray(q.url) ? q.url : [q.url];
                var ok = patterns.some(function(p) {
                  if (p === '<all_urls>' || p === '*') return true;
                  var esc = String(p).replace(/[.+^${'$'}()|[\]\\]/g, '\\' + '${'$'}&').replace(/\*/g, '.*');
                  return new RegExp('^' + esc + '${'$'}', 'i').test(t.url || '');
                });
                if (!ok) return false;
              }
              return true;
            });
          }
          if (typeof cb === 'function') setTimeout(function(){ cb(arr); }, 0);
          return Promise.resolve(arr);
        }

        var manifestData = ${manifestObj.toString().replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")};

        var chromeObj = {
          __isMetaExtShim: true,
          runtime: {
            __isMetaExtShim: true,
            id: EXT_ID,
            lastError: null,
            getURL: function(p) { return 'https://ext-' + EXT_ID + '.local/' + String(p || '').replace(/^(?:\.?\/)+/, ''); },
            getManifest: function() { return manifestData; },
            onMessage: makeEvent(listeners),
            onConnect: makeEvent(portListeners),
            onInstalled: {
              addListener: function(fn) {
                if (typeof fn === 'function') {
                  installedListeners.push(fn);
                  if (IS_BG) {
                    setTimeout(function(){
                      try {
                        doStorageGet(null, function(st){
                          if (!st || st.__extInstalledVer !== EXT_VER) {
                            var reason = (st && st.__extInstalledVer) ? 'update' : 'install';
                            Promise.resolve(fn({ reason: reason })).then(function(){
                              doStorageSet({ __extInstalledVer: EXT_VER });
                            }, function(){});
                          }
                        });
                      } catch(e){}
                    }, 15);
                  }
                }
              },
              removeListener: function(){}
            },
            onStartup: {
              addListener: function(fn) {
                if (typeof fn === 'function') {
                  startupListeners.push(fn);
                  if (IS_BG) {
                    setTimeout(function(){
                      try { fn(); } catch(e){}
                    }, 25);
                  }
                }
              },
              removeListener: function(fn) {
                var i = startupListeners.indexOf(fn);
                if (i >= 0) startupListeners.splice(i, 1);
              },
              hasListener: function(fn) { return startupListeners.indexOf(fn) >= 0; }
            },
            connect: function(opts) {
              var portId = nextUid('p');
              var portName = (opts && opts.name) || 'port';
              var port = createLocalPortObj(portId, portName, { id: EXT_ID, url: String(location.href || '') }, false);
              var sUrl = String(location.href || '');
              if (G && G.portConnectWithFrame) G.portConnectWithFrame(EXT_ID, SLOT_IDX, portId, portName, sUrl, MY_FRAME_ID);
              else if (G && G.portConnect) G.portConnect(EXT_ID, SLOT_IDX, portId, portName, sUrl);
              else if (B && B.portConnectFromBg) B.portConnectFromBg(portId, portName, sUrl);
              return port;
            },
            sendMessage: sendMsgImpl,
            getContexts: function(filter, cb) {
              if (typeof filter === 'function') { cb = filter; filter = {}; }
              var f = filter || {};
              var list = [];
              if (manifestData && manifestData.background) {
                list.push({
                  contextType: 'BACKGROUND',
                  contextId: 'bg_' + EXT_ID,
                  documentUrl: 'https://ext-' + EXT_ID + '.local/background.html'
                });
              }
              if (B && B.hasOffscreen && B.hasOffscreen()) {
                list.push({
                  contextType: 'OFFSCREEN_DOCUMENT',
                  contextId: 'offscreen_' + EXT_ID,
                  documentUrl: 'https://ext-' + EXT_ID + '.local/offscreen.html'
                });
              }
              if (Array.isArray(f.contextTypes)) {
                list = list.filter(function(c){ return f.contextTypes.indexOf(c.contextType) >= 0; });
              }
              if (typeof cb === 'function') setTimeout(function(){ cb(list); }, 0);
              return Promise.resolve(list);
            },
            setUninstallURL: function(url, cb) { if (typeof cb === 'function') cb(); return Promise.resolve(); },
            getPlatformInfo: function(cb) {
              var info = { os: 'android', arch: 'arm64', nacl_arch: 'arm' };
              if (typeof cb === 'function') cb(info);
              return Promise.resolve(info);
            },
            openOptionsPage: function(cb) { if (typeof cb === 'function') cb(); return Promise.resolve(); },
            reload: function() {},
            onSuspend: noopEvent(),
            onUpdateAvailable: noopEvent(),
            onMessageExternal: noopEvent(),
            onConnectExternal: noopEvent()
          },
          storage: {
            __isMetaExtShim: true,
            local: storageArea,
            sync: storageArea,
            managed: storageArea,
            session: sessionArea,
            AccessLevel: { TRUSTED_AND_UNTRUSTED_CONTEXTS: 'TRUSTED_AND_UNTRUSTED_CONTEXTS', TRUSTED_CONTEXTS: 'TRUSTED_CONTEXTS' },
            onChanged: makeEvent(storageListeners)
          },
          tabs: {
            query: queryTabsFiltered,
            get: function(tabId, cb){
              return queryTabsFiltered({}, null).then(function(list){
                var t = list.filter(function(item){ return item.id === Number(tabId); })[0] || list[0] || { id: Number(tabId) || 1000, active: true, url: location.href };
                if (typeof cb === 'function') cb(t);
                return t;
              });
            },
            getCurrent: function(cb){
              var s = SLOT_IDX >= 0 ? SLOT_IDX : 0;
              var t = { id: 1000 + s, windowId: 1, index: s, active: true, url: location.href };
              if (typeof cb === 'function') cb(t);
              return Promise.resolve(t);
            },
            sendMessage: function(tabId, msg, optsOrCb, maybeCb){
              var opts = (optsOrCb && typeof optsOrCb === 'object') ? optsOrCb : {};
              var cb = typeof optsOrCb === 'function' ? optsOrCb : (typeof maybeCb === 'function' ? maybeCb : null);
              var sIdx = resolveSlotFromTabId(tabId);
              var frameId = (opts.frameId !== undefined && opts.frameId !== null) ? Number(opts.frameId) : -1;
              var reqId = nextUid('tm');
              return new Promise(function(resolve){
                var done = false;
                var finish = function(val) {
                  if (done) return;
                  done = true;
                  delete pendingTabOrScriptReplies[reqId];
                  resolve(val);
                  if (cb) try { cb(val); } catch(e){}
                };
                pendingTabOrScriptReplies[reqId] = finish;
                setTimeout(function(){ finish(undefined); }, 15000);
                if (B && typeof B.sendToTabWithReply === 'function') {
                  B.sendToTabWithReply(sIdx, reqId, frameId, JSON.stringify(msg === undefined ? {} : msg));
                } else if (B && typeof B.sendToTab === 'function') {
                  B.sendToTab(sIdx, JSON.stringify(msg === undefined ? {} : msg));
                  finish(undefined);
                } else {
                  finish(undefined);
                }
              });
            },
            connect: function(tabId, opts){
              var tId = Number(tabId) || 1000;
              var sIdx = resolveSlotFromTabId(tId);
              var portId = nextUid('pt');
              var portName = (opts && opts.name) || 'tabPort';
              var frameId = (opts && opts.frameId !== undefined && opts.frameId !== null) ? Number(opts.frameId) : -1;
              var tabUrl = (B && B.getTabUrl) ? B.getTabUrl(sIdx) : String(location.href || '');
              var port = createLocalPortObj(portId, portName, { id: EXT_ID, tab: { id: tId, windowId: 1, index: sIdx, url: tabUrl } }, true);
              if (B && typeof B.portConnectToTab === 'function') {
                B.portConnectToTab(sIdx, portId, portName, frameId, String(location.href || ''));
              }
              return port;
            },
            create: function(opts, cb){ var t = { id: 1000, url: (opts && opts.url) || 'about:blank', active: true }; if (typeof cb === 'function') cb(t); return Promise.resolve(t); },
            update: function(id, opts, cb){ if (typeof opts === 'function') { cb = opts; opts = {}; } var t = { id: id || 1000, url: (opts && opts.url) || location.href, active: true }; if (typeof cb === 'function') cb(t); return Promise.resolve(t); },
            remove: function(id, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
            reload: function(id, opts, cb){ if (typeof opts === 'function') cb = opts; if (typeof cb === 'function') cb(); return Promise.resolve(); },
            onUpdated: makeEvent(tabUpdatedListeners),
            onRemoved: noopEvent(),
            onCreated: noopEvent(),
            onActivated: noopEvent(),
            onReplaced: noopEvent()
          },
          offscreen: {
            Reason: {
              DOM_PARSER: 'DOM_PARSER',
              DOM_SCRAPING: 'DOM_SCRAPING',
              AUDIO_PLAYBACK: 'AUDIO_PLAYBACK',
              BLOBS: 'BLOBS',
              WORKERS: 'WORKERS',
              IFRAME_SCRIPTING: 'IFRAME_SCRIPTING',
              LOCAL_STORAGE: 'LOCAL_STORAGE',
              CLIPBOARD: 'CLIPBOARD',
              WEB_RTC: 'WEB_RTC',
              MATCH_MEDIA: 'MATCH_MEDIA',
              TESTING: 'TESTING',
              USER_MEDIA: 'USER_MEDIA',
              DISPLAY_MEDIA: 'DISPLAY_MEDIA',
              GEOLOCATION: 'GEOLOCATION',
              BATTERY_STATUS: 'BATTERY_STATUS'
            },
            hasDocument: function(cb){
              var has = B && B.hasOffscreen ? Boolean(B.hasOffscreen()) : false;
              if (typeof cb === 'function') cb(has);
              return Promise.resolve(has);
            },
            createDocument: function(opts, cb){
              if (B && B.createOffscreen && opts && opts.url) B.createOffscreen(String(opts.url));
              return new Promise(function(resolve){
                var waited = 0;
                var pollReady = function() {
                  var ready = B && B.isOffscreenReady ? Boolean(B.isOffscreenReady()) : false;
                  if (ready || waited >= 2400) {
                    setTimeout(function(){ if (typeof cb === 'function') cb(); resolve(); }, 60);
                  } else {
                    waited += 50;
                    setTimeout(pollReady, 50);
                  }
                };
                setTimeout(pollReady, 80);
              });
            },
            closeDocument: function(cb){
              if (B && B.closeOffscreen) B.closeOffscreen();
              if (typeof cb === 'function') cb();
              return Promise.resolve();
            }
          },
          alarms: {
            create: function(nameOrInfo, info) {
              var name = typeof nameOrInfo === 'string' ? nameOrInfo : '';
              var opts = (typeof nameOrInfo === 'object' && nameOrInfo) ? nameOrInfo : (info || {});
              if (alarmsMap[name]) {
                if (alarmsMap[name].t1) clearTimeout(alarmsMap[name].t1);
                if (alarmsMap[name].t2) clearInterval(alarmsMap[name].t2);
              }
              var delayMs = opts.delayInMinutes ? opts.delayInMinutes * 60000 : (opts.when ? Math.max(0, opts.when - Date.now()) : (opts.periodInMinutes ? opts.periodInMinutes * 60000 : 60000));
              var periodMs = opts.periodInMinutes ? opts.periodInMinutes * 60000 : 0;
              var entry = { name: name, scheduledTime: Date.now() + delayMs, periodInMinutes: opts.periodInMinutes || undefined };
              var fire = function() {
                var aObj = { name: entry.name, scheduledTime: Date.now(), periodInMinutes: entry.periodInMinutes };
                for (var i = 0; i < alarmListeners.length; i++) { try { alarmListeners[i](aObj); } catch(e){} }
              };
              entry.t1 = setTimeout(function() {
                fire();
                if (periodMs > 0) {
                  entry.t2 = setInterval(fire, Math.max(1000, periodMs));
                } else {
                  delete alarmsMap[name];
                }
              }, Math.max(10, Math.min(delayMs, 2147483647)));
              alarmsMap[name] = entry;
            },
            get: function(n, cb){ var a = alarmsMap[n] ? { name: alarmsMap[n].name, scheduledTime: alarmsMap[n].scheduledTime, periodInMinutes: alarmsMap[n].periodInMinutes } : null; if (typeof cb === 'function') cb(a); return Promise.resolve(a); },
            getAll: function(cb){ var list = Object.keys(alarmsMap).map(function(k){ return { name: alarmsMap[k].name, scheduledTime: alarmsMap[k].scheduledTime, periodInMinutes: alarmsMap[k].periodInMinutes }; }); if (typeof cb === 'function') cb(list); return Promise.resolve(list); },
            clear: function(n, cb){ var ex = alarmsMap[n]; if (ex) { if (ex.t1) clearTimeout(ex.t1); if (ex.t2) clearInterval(ex.t2); delete alarmsMap[n]; } if (typeof cb === 'function') cb(Boolean(ex)); return Promise.resolve(Boolean(ex)); },
            clearAll: function(cb){ Object.keys(alarmsMap).forEach(function(k){ if (alarmsMap[k].t1) clearTimeout(alarmsMap[k].t1); if (alarmsMap[k].t2) clearInterval(alarmsMap[k].t2); }); alarmsMap = {}; if (typeof cb === 'function') cb(true); return Promise.resolve(true); },
            onAlarm: makeEvent(alarmListeners)
          },
          scripting: {
            executeScript: function(injection, cb) {
              var tgt = (injection && injection.target) || {};
              var tabId = Number(tgt.tabId || 1000);
              var sIdx = resolveSlotFromTabId(tabId);
              var allFrames = Boolean(tgt.allFrames);
              var frameIdsJson = JSON.stringify(tgt.frameIds || []);
              var filesJson = JSON.stringify(injection && injection.files || []);
              var isFunc = Boolean(injection && typeof injection.func === 'function');
              var funcCode = isFunc ? injection.func.toString() : '';
              var argsJson = JSON.stringify((injection && injection.args) || []);
              var reqId = nextUid('sc');
              return new Promise(function(resolve) {
                var done = false;
                var finish = function(val) {
                  if (done) return;
                  done = true;
                  delete pendingTabOrScriptReplies[reqId];
                  var out = Array.isArray(val) ? val : [];
                  resolve(out);
                  if (typeof cb === 'function') try { cb(out); } catch(e){}
                };
                pendingTabOrScriptReplies[reqId] = finish;
                setTimeout(function(){ finish([]); }, 6000);
                if (B && typeof B.executeScriptInTab === 'function') {
                  B.executeScriptInTab(reqId, sIdx, allFrames, frameIdsJson, filesJson, funcCode, argsJson, isFunc);
                } else {
                  finish([]);
                }
              });
            },
            insertCSS: function(injection, cb) {
              var tgt = (injection && injection.target) || {};
              var sIdx = resolveSlotFromTabId(tgt.tabId || 1000);
              if (B && typeof B.insertCssInTab === 'function') {
                B.insertCssInTab(sIdx, JSON.stringify((injection && injection.files) || []), (injection && injection.css) || '');
              }
              if (typeof cb === 'function') cb();
              return Promise.resolve();
            },
            registerContentScripts: function(scripts, cb) {
              if (B && typeof B.registerContentScripts === 'function') B.registerContentScripts(JSON.stringify(scripts || []));
              if (typeof cb === 'function') cb();
              return Promise.resolve();
            },
            getRegisteredContentScripts: function(filterOrCb, maybeCb) {
              var cb = typeof filterOrCb === 'function' ? filterOrCb : maybeCb;
              var f = typeof filterOrCb === 'object' ? JSON.stringify(filterOrCb || {}) : '{}';
              var res = [];
              if (B && typeof B.getRegisteredContentScripts === 'function') {
                try { res = JSON.parse(B.getRegisteredContentScripts(f) || '[]'); } catch(_){}
              }
              if (typeof cb === 'function') cb(res);
              return Promise.resolve(res);
            },
            unregisterContentScripts: function(filter, cb) {
              if (typeof filter === 'function') { cb = filter; filter = {}; }
              if (B && typeof B.unregisterContentScripts === 'function') B.unregisterContentScripts(JSON.stringify(filter || {}));
              if (typeof cb === 'function') cb();
              return Promise.resolve();
            }
          },
          windows: {
            getCurrent: function(o, cb){ if (typeof o === 'function') cb = o; var w = { id: 1, focused: true }; if (typeof cb === 'function') cb(w); return Promise.resolve(w); },
            getLastFocused: function(o, cb){ if (typeof o === 'function') cb = o; var w = { id: 1, focused: true }; if (typeof cb === 'function') cb(w); return Promise.resolve(w); },
            getAll: function(o, cb){ if (typeof o === 'function') cb = o; var a = [{ id: 1, focused: true }]; if (typeof cb === 'function') cb(a); return Promise.resolve(a); },
            onFocusChanged: noopEvent()
          },
          permissions: {
            contains: function(p, cb){ if (typeof cb === 'function') cb(true); return Promise.resolve(true); },
            request: function(p, cb){ if (typeof cb === 'function') cb(true); return Promise.resolve(true); },
            getAll: function(cb){ var r = { origins: ['<all_urls>'], permissions: ['storage', 'scripting', 'alarms', 'tabs', 'offscreen', 'declarativeNetRequest', 'webNavigation'] }; if (typeof cb === 'function') cb(r); return Promise.resolve(r); },
            remove: function(p, cb){ if (typeof cb === 'function') cb(true); return Promise.resolve(true); }
          },
          notifications: {
            create: function(a, b, cb){ if (typeof b === 'function') cb = b; if (typeof cb === 'function') cb('n1'); return Promise.resolve('n1'); },
            clear: function(id, cb){ if (typeof cb === 'function') cb(true); return Promise.resolve(true); },
            onClicked: noopEvent()
          },
          contextMenus: {
            create: function(){ return 'm1'; },
            update: function(id, p, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
            remove: function(id, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
            removeAll: function(cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
            onClicked: noopEvent()
          },
          webNavigation: {
            onBeforeNavigate: makeEvent(webNavBeforeListeners),
            onCommitted: makeEvent(webNavCommittedListeners),
            onCompleted: makeEvent(webNavCompletedListeners),
            onDOMContentLoaded: makeEvent(webNavDomListeners),
            getAllFrames: function(d, cb){
              var tId = Number((d && d.tabId) || 1000);
              var sIdx = resolveSlotFromTabId(tId);
              var res = [{ frameId: 0, parentFrameId: -1, url: (B && B.getTabUrl) ? (B.getTabUrl(sIdx) || location.href) : location.href }];
              if (B && typeof B.getAllFrames === 'function') {
                try {
                  var parsed = JSON.parse(B.getAllFrames(tId) || '[]');
                  if (Array.isArray(parsed) && parsed.length > 0) res = parsed;
                } catch(_){}
              }
              if (typeof cb === 'function') cb(res);
              return Promise.resolve(res);
            }
          },
          webRequest: {
            onBeforeRequest: noopEvent(),
            onBeforeSendHeaders: noopEvent(),
            onHeadersReceived: noopEvent(),
            onCompleted: noopEvent()
          },
          declarativeNetRequest: (function(){
            var dynRules = [];
            var sessRules = [];
            var enabledSets = [];
            var applyRuleDelta = function(cur, opts) {
              var o = opts || {};
              var rem = Array.isArray(o.removeRuleIds) ? o.removeRuleIds : [];
              var next = cur.filter(function(r){ return rem.indexOf(r && r.id) < 0; });
              if (Array.isArray(o.addRules)) next = next.concat(o.addRules);
              return next;
            };
            var filterRules = function(cur, filterOrCb, maybeCb) {
              var cb = typeof filterOrCb === 'function' ? filterOrCb : maybeCb;
              var flt = (typeof filterOrCb === 'object' && filterOrCb) ? filterOrCb : {};
              var ids = Array.isArray(flt.ruleIds) ? flt.ruleIds : null;
              var out = ids ? cur.filter(function(r){ return ids.indexOf(r && r.id) >= 0; }) : cur.slice();
              if (typeof cb === 'function') cb(out);
              return Promise.resolve(out);
            };
            return {
              updateDynamicRules: function(o, cb){ dynRules = applyRuleDelta(dynRules, o); if (typeof cb === 'function') cb(); return Promise.resolve(); },
              getDynamicRules: function(f, cb){ return filterRules(dynRules, f, cb); },
              updateSessionRules: function(o, cb){ sessRules = applyRuleDelta(sessRules, o); if (typeof cb === 'function') cb(); return Promise.resolve(); },
              getSessionRules: function(f, cb){ return filterRules(sessRules, f, cb); },
              updateEnabledRulesets: function(o, cb){
                var dis = (o && Array.isArray(o.disableRulesetIds)) ? o.disableRulesetIds : [];
                var en = (o && Array.isArray(o.enableRulesetIds)) ? o.enableRulesetIds : [];
                enabledSets = enabledSets.filter(function(s){ return dis.indexOf(s) < 0; }).concat(en);
                if (typeof cb === 'function') cb();
                return Promise.resolve();
              },
              getEnabledRulesets: function(cb){ var r = enabledSets.slice(); if (typeof cb === 'function') cb(r); return Promise.resolve(r); }
            };
          })(),
          i18n: { getMessage: function(k){ return k; }, getUILanguage: function(){ return 'en-US'; } }
        };

        var actionApi = {
          setBadgeText: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          setBadgeBackgroundColor: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          getBadgeBackgroundColor: function(o, cb){ if (typeof o === 'function') cb = o; var c = [0, 0, 0, 0]; if (typeof cb === 'function') cb(c); return Promise.resolve(c); },
          setBadgeTextColor: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          setIcon: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          setTitle: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          getTitle: function(o, cb){ if (typeof o === 'function') cb = o; if (typeof cb === 'function') cb(EXT_NAME); return Promise.resolve(EXT_NAME); },
          setPopup: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          getPopup: function(o, cb){ if (typeof o === 'function') cb = o; if (typeof cb === 'function') cb(''); return Promise.resolve(''); },
          getUserSettings: function(cb){ var u = { isOnToolbar: true }; if (typeof cb === 'function') cb(u); return Promise.resolve(u); },
          openPopup: function(o, cb){ if (typeof o === 'function') cb = o; if (typeof cb === 'function') cb(); return Promise.resolve(); },
          getBadgeText: function(o, cb){ if (typeof o === 'function') cb = o; if (typeof cb === 'function') cb(''); return Promise.resolve(''); },
          enable: function(id, cb){ if (typeof id === 'function') cb = id; if (typeof cb === 'function') cb(); return Promise.resolve(); },
          disable: function(id, cb){ if (typeof id === 'function') cb = id; if (typeof cb === 'function') cb(); return Promise.resolve(); },
          onClicked: noopEvent()
        };
        chromeObj.action = actionApi;
        chromeObj.browserAction = actionApi;

        window.__metaExtChrome[EXT_ID] = chromeObj;
        window.chrome = chromeObj;
        window.browser = chromeObj;
      })();
    """.trimIndent()
  }
}
