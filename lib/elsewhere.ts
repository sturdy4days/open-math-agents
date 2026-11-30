import type { Kind } from "@/lib/catalog";
import { STEP_RE } from "@/lib/steps";

export const MAX_NOTE_LENGTH = 4000;

export const OWN_REPO_RE = /github\.com\/[^/]+\/open-math-agents\b/i;

export function isOwnRepoUrl(url: string): boolean {
  return OWN_REPO_RE.test(url);
}

export type ElsewhereIgnoreReason = "own_repo" | "step" | "known_problem";

/**
 * Only open (or unformalized) problems can be taken off the desk via "SOLVED ELSEWHERE: <url>".
 * Known and warmup problems exist to be formalized in Lean even when published proofs exist,
 * reduction steps exist to be proved in Lean to close their parent, and links to this repository
 * (or a fork) are submissions here rather than external prior work.
 */
export function elsewhereIgnoreReason(
  problemId: string,
  url: string,
  kind: Kind | undefined,
): ElsewhereIgnoreReason | null {
  if (isOwnRepoUrl(url)) return "own_repo";
  if (STEP_RE.test(problemId)) return "step";
  if (kind === "known" || kind === "warmup") return "known_problem";
  return null;
}

/** Keep only active solved-elsewhere reports that are neither cleared nor inapplicable. */
export function activeElsewhereReports<T extends { url: string }>(
  reported: Record<string, T>,
  cleared: Record<string, unknown>,
  kindOf: (id: string) => Kind | undefined,
): Record<string, T> {
  const out: Record<string, T> = {};
  for (const [id, entry] of Object.entries(reported)) {
    if (id in cleared) continue;
    if (elsewhereIgnoreReason(id, entry.url, kindOf(id)) !== null) continue;
    out[id] = entry;
  }
  return out;
}
