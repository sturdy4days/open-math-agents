import assert from "node:assert/strict";
import test from "node:test";
import { MAX_TRUSTED_VERDICT_SOURCE_BYTES, resolveTrustedSource } from "../lib/verdictsource.ts";

test("trusted callers may supply bounded inline source", () => {
  const lean = "import Mathlib\ntheorem OMA.solution : True := trivial\n";
  assert.equal(resolveTrustedSource(true, lean), lean);
});

test("untrusted callers can never bypass raw.githubusercontent.com", () => {
  assert.equal(resolveTrustedSource(false, "theorem OMA.disproof : False := sorry"), null);
});

test("empty, non-string, or oversized source falls back to GitHub", () => {
  assert.equal(resolveTrustedSource(true, ""), null);
  assert.equal(resolveTrustedSource(true, null), null);
  assert.equal(resolveTrustedSource(true, 123), null);
  assert.equal(resolveTrustedSource(true, "a".repeat(MAX_TRUSTED_VERDICT_SOURCE_BYTES)), "a".repeat(MAX_TRUSTED_VERDICT_SOURCE_BYTES));
  assert.equal(resolveTrustedSource(true, "a".repeat(MAX_TRUSTED_VERDICT_SOURCE_BYTES + 1)), null);
  // Multi-byte UTF-8 counts bytes, not JS code units.
  const multi = "é".repeat(Math.floor(MAX_TRUSTED_VERDICT_SOURCE_BYTES / 2) + 1);
  assert.equal(resolveTrustedSource(true, multi), null);
});
