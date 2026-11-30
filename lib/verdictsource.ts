export const MAX_TRUSTED_VERDICT_SOURCE_BYTES = 512_000;

const encoder = new TextEncoder();

/**
 * Accept inline Lean source only when the request was authenticated by the trusted verdict workflow (GitHub OIDC)
 * or a maintainer secret, and the payload is a bounded non-empty UTF-8 string. Public callers never bypass GitHub.
 */
export function resolveTrustedSource(trusted: boolean, source: unknown): string | null {
  if (!trusted || typeof source !== "string" || source.length === 0) return null;
  if (encoder.encode(source).byteLength > MAX_TRUSTED_VERDICT_SOURCE_BYTES) return null;
  return source;
}
