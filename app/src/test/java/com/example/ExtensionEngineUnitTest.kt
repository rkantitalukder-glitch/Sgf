package com.example

import com.example.engine.ExtensionInjectionHelper
import com.example.model.ContentScriptRule
import com.example.model.InstalledExtension
import com.example.storage.ExtensionRepository
import java.nio.ByteBuffer
import java.nio.ByteOrder
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

class ExtensionEngineUnitTest {

  @Test
  fun recaptcha_aliases_match_enterprise_and_recaptcha_net_frames() {
    assertTrue(
      ExtensionRepository.matchesWithCaptchaAliases(
        "*://*.google.com/recaptcha/api2/*",
        "https://www.google.com/recaptcha/enterprise/bframe?hl=en&v=123",
      )
    )
    assertTrue(
      ExtensionRepository.matchesWithCaptchaAliases(
        "https://www.google.com/recaptcha/*",
        "https://recaptcha.net/recaptcha/enterprise/anchor?k=6Lc",
      )
    )
    assertTrue(
      ExtensionRepository.matchesWithCaptchaAliases(
        "*://*.recaptcha.net/recaptcha/*",
        "https://www.google.com/recaptcha/enterprise/bframe?hl=en",
      )
    )
    assertTrue(
      ExtensionRepository.matchesWithCaptchaAliases(
        "*://www.recaptcha.net/recaptcha/api2/*",
        "https://www.google.com/recaptcha/enterprise/anchor?k=abc",
      )
    )
    assertTrue(
      ExtensionRepository.matchesWithCaptchaAliases(
        "https://google.com/recaptcha/*",
        "https://www.google.com/recaptcha/enterprise/bframe?hl=en",
      )
    )
    assertTrue(
      ExtensionRepository.matchesWithCaptchaAliases(
        "*://*.hcaptcha.com/*",
        "https://newassets.hcaptcha.com/captcha/v1/hcaptcha.html",
      )
    )
    assertFalse(
      ExtensionRepository.matchesWithCaptchaAliases(
        "*://*.google.com/recaptcha/*",
        "https://auth.meta.com/checkpoints/",
      )
    )
  }

  @Test
  fun wildcard_globs_match_include_and_exclude_patterns() {
    assertTrue(
      ExtensionRepository.matchWildcardGlob(
        "*://*/recaptcha/*/bframe?*",
        "https://www.google.com/recaptcha/enterprise/bframe?hl=en&v=abc",
      )
    )
    assertFalse(
      ExtensionRepository.matchWildcardGlob(
        "*://*/recaptcha/*/bframe?*",
        "https://www.google.com/recaptcha/enterprise/anchor?k=abc",
      )
    )
    assertTrue(
      ExtensionRepository.matchesGlobWithCaptchaAliases(
        "*://*/recaptcha/api2/anchor*",
        "https://recaptcha.net/recaptcha/enterprise/anchor?k=abc",
      )
    )
    assertTrue(
      ExtensionRepository.matchesGlobWithCaptchaAliases(
        "*://www.google.com/recaptcha/api2/bframe*",
        "https://www.recaptcha.net/recaptcha/enterprise/bframe?hl=en",
      )
    )
    assertTrue(
      ExtensionRepository.matchesGlobWithCaptchaAliases(
        "*recaptcha/api2/bframe*",
        "https://www.google.com/recaptcha/enterprise/bframe?hl=en",
      )
    )
    assertFalse(
      ExtensionRepository.matchesGlobWithCaptchaAliases(
        "*://*/recaptcha/api2/anchor*",
        "https://auth.meta.com/checkpoints/",
      )
    )
  }

  @Test
  fun extractExtUrlTarget_parses_extension_schemes_and_ignores_web_urls() {
    assertEquals(
      "abc123" to "js/solver.js",
      ExtensionInjectionHelper.extractExtUrlTarget("https://ext-abc123.local/js/solver.js?v=1"),
    )
    assertEquals(
      "ext999" to "models/model.onnx",
      ExtensionInjectionHelper.extractExtUrlTarget("chrome-extension://ext999/models/model.onnx#frag"),
    )
    assertEquals(
      "ext777" to "worker.js",
      ExtensionInjectionHelper.extractExtUrlTarget("moz-extension://ext777/worker.js"),
    )
    assertEquals(
      null,
      ExtensionInjectionHelper.extractExtUrlTarget("https://www.google.com/recaptcha/enterprise/bframe"),
    )
  }

  @Test
  fun resolveSlotFromTabId_maps_all_four_tabs_accurately() {
    assertEquals(0, ExtensionInjectionHelper.resolveSlotFromTabId(1000))
    assertEquals(1, ExtensionInjectionHelper.resolveSlotFromTabId(1001))
    assertEquals(2, ExtensionInjectionHelper.resolveSlotFromTabId(1002))
    assertEquals(3, ExtensionInjectionHelper.resolveSlotFromTabId(1003))
    assertEquals(0, ExtensionInjectionHelper.resolveSlotFromTabId(1000))
    assertEquals(1, ExtensionInjectionHelper.resolveSlotFromTabId(1100))
    assertEquals(2, ExtensionInjectionHelper.resolveSlotFromTabId(1200))
    assertEquals(3, ExtensionInjectionHelper.resolveSlotFromTabId(1300))
    assertEquals(0, ExtensionInjectionHelper.resolveSlotFromTabId(0))
    assertEquals(3, ExtensionInjectionHelper.resolveSlotFromTabId(3))
    assertEquals(null, ExtensionInjectionHelper.resolveSlotFromTabId(-1))
  }

  @Test
  fun computeFrameId_returns_zero_for_top_and_deterministic_subframe_id() {
    assertEquals(0, ExtensionInjectionHelper.computeFrameId("https://auth.meta.com/", isTopFrame = true))
    val subId1 = ExtensionInjectionHelper.computeFrameId("https://www.google.com/recaptcha/enterprise/bframe?hl=en", isTopFrame = false)
    val subId2 = ExtensionInjectionHelper.computeFrameId("https://www.google.com/recaptcha/enterprise/bframe?hl=en", isTopFrame = false)
    assertEquals(subId1, subId2)
    assertTrue(subId1 in 100..900099)
  }

  @Test
  fun findZipOffset_handles_zip_crx2_and_crx3() {
    val zipStub = byteArrayOf(0x50, 0x4B, 0x03, 0x04, 0x14, 0x00)
    assertEquals(0, ExtensionRepository.findZipOffset(zipStub))

    val crx3Header =
      ByteBuffer.allocate(16).order(ByteOrder.LITTLE_ENDIAN).apply {
        put("Cr24".toByteArray())
        putInt(3)
        putInt(4)
        putInt(0x11223344)
      }.array()
    assertEquals(16, ExtensionRepository.findZipOffset(crx3Header + zipStub))

    val crx2Header =
      ByteBuffer.allocate(24).order(ByteOrder.LITTLE_ENDIAN).apply {
        put("Cr24".toByteArray())
        putInt(2)
        putInt(4)
        putInt(4)
        putInt(1)
        putInt(2)
      }.array()
    assertEquals(24, ExtensionRepository.findZipOffset(crx2Header + zipStub))
  }

  @Test
  fun looksLikeEsModule_detects_minified_and_standard_modules_without_false_positives() {
    assertTrue(ExtensionInjectionHelper.looksLikeEsModule("import{x}from'./a.js';export{x};"))
    assertTrue(ExtensionInjectionHelper.looksLikeEsModule("  export default async function solve() {}"))
    assertTrue(ExtensionInjectionHelper.looksLikeEsModule("const u = new URL('m.wasm', import.meta.url);"))
    assertFalse(ExtensionInjectionHelper.looksLikeEsModule("(function(){ console.log('classic'); })();"))
    assertFalse(ExtensionInjectionHelper.looksLikeEsModule("async function load(){ return import('./chunk.js'); }"))
    assertFalse(
      ExtensionInjectionHelper.looksLikeEsModule(
        """var msg = "import.meta.url"; /* export default 1 */ var a = 'import x from "y"';"""
      )
    )
  }

  @Test
  fun model_defaults_preserve_globs_world_and_manifest() {
    val rule =
      ContentScriptRule(
        matches = listOf("<all_urls>"),
        excludeMatches = emptyList(),
        jsFiles = listOf("content.js"),
        cssFiles = emptyList(),
        runAt = "document_idle",
        allFrames = true,
      )
    assertEquals("ISOLATED", rule.world)
    assertTrue(rule.includeGlobs.isEmpty())

    val ext =
      InstalledExtension(
        id = "ext123",
        name = "Solver",
        version = "1.0",
        description = "",
        enabled = true,
        directoryPath = "/tmp/ext123",
        popupPath = null,
        backgroundScripts = listOf("bg.js"),
        contentScripts = listOf(rule),
      )
    assertEquals("", ext.manifestJson)
  }

  @Test
  fun native_http_client_provides_browser_user_agent() {
    val ua = com.example.engine.NativeHttpClient.DEFAULT_USER_AGENT
    assertTrue(ua.contains("Mozilla/5.0"))
    assertTrue(ua.contains("Chrome/"))
    assertFalse(ua.contains("okhttp", ignoreCase = true))
  }
}
