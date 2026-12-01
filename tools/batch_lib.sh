#!/usr/bin/env bash
# Shared by the batch job's two inputs: [batch] pull requests (tools/batch_pr.sh) and submissions received by the site
# (tools/site_batch.sh). Sourced, never run. The functions read the caller's globals at call time: WS (the checkout of
# main), REPO, BC (work dir), G (git -C "$WS"), BATCH_PUSH_GAP/BATCH_PUSH_STAMP (landing gap).

# Both batch runners ask /api/pending for at most 200 paths and ~6,000 encoded bytes per URL.
# Call the visitor with its encoded CSV and the matching indices into PATHS.
visit_path_chunks() {
  local visitor=$1 index encoded query=""
  shift
  local -a chunk=()
  for index in "$@"; do
    encoded=$(jq -rn --arg p "${PATHS[$index]}" '$p | @uri') || return 1
    if (( ${#chunk[@]} && (${#query} + 1 + ${#encoded} > 6000 || ${#chunk[@]} >= 200) )); then
      "$visitor" "$query" "${chunk[@]}" || return 1
      chunk=(); query=""
    fi
    query="${query:+$query,}$encoded"
    chunk+=("$index")
  done
  (( ${#chunk[@]} == 0 )) || "$visitor" "$query" "${chunk[@]}"
}

# Every open batch's files, for the filing order between batches: "<path> <number> <author> <opened>" lines in $2, from the
# queue file $1 ("<number> <author> <opened>" lines), with one git fetch of their heads. Fails when anything cannot be read.
build_open_paths() {
  local queue=$1 out=$2 specs=() n a h mb
  [[ -r $queue ]] || return 1
  : > "$out" || return 1
  while read -r n a c; do [[ $n =~ ^[1-9][0-9]*$ ]] && specs+=("+refs/pull/$n/head:refs/batch/open/$n"); done < "$queue"
  (( ${#specs[@]} )) || return 0
  timeout 300 git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" "${specs[@]}" || return 1
  while read -r n a c; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    h=$(git -C "$WS" rev-parse -q --verify "refs/batch/open/$n^{commit}") || return 1
    mb=$(git -C "$WS" merge-base refs/batch/main "$h") || return 1
    git -C "$WS" diff --name-only --no-renames "$mb" "$h" | awk -v n="$n" -v a="$a" -v c="${c:-}" '{ print $0 "\t" n "\t" a "\t" c }' >> "$out" || return 1
  done < "$queue"
}

list_open_batches() {  # $1 file: "<number> <author> <opened>" of every open batch, oldest first; fails unless complete
  timeout 120 gh api -X GET search/issues --paginate -f q="repo:$REPO is:pr is:open base:main in:title \"[batch]\"" -f sort=created \
    -f order=asc -f per_page=100 --jq 'if .incomplete_results or .total_count > 1000 then error("incomplete search")
      else (.items[] | select(.title | test("^\\s*\\[batch\\]"; "i")) | "\(.number) \(.user.login) \(.created_at)") end' > "$1"
}

gap_wait_for() {  # $1 main as fetched: seconds before a landing may push (BATCH_PUSH_GAP after the last batch landing,
                  # this job's or another's: the last batch commit on main)
  local last on w
  [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]] || { echo 0; return; }
  last=$(head -c 20 "${BATCH_PUSH_STAMP:-/dev/null}" 2>/dev/null); [[ $last =~ ^[0-9]+$ ]] || last=0
  on=$(git -C "$WS" log -1 --first-parent --since=1.hour.ago --format=%ct -E --grep='^\[(batch|site)\] ' "$1" 2>/dev/null)
  [[ $on =~ ^[0-9]+$ ]] && (( on > last )) && last=$on
  w=$(( last + BATCH_PUSH_GAP - $(date +%s) )); (( w <= BATCH_PUSH_GAP )) || w=$BATCH_PUSH_GAP; (( w > 0 )) || w=0
  echo "$w"
}

# The ids flagged in the review files the merger reads (tools/flagged_hold.sh) at commit $1, one per line, in a file
# (cached per commit). Fails when a review file is in that tree but cannot be read: the batch job's blob-less clone reads
# file contents from GitHub, which fails under load, and an unreadable file must never count as "nothing flagged".
flags_of() {
  local c out src entry json
  c=$("${G[@]}" rev-parse -q --verify "$1^{commit}") || return 1
  out="$BC/flags.$c"
  [[ -f $out ]] && { printf '%s\n' "$out"; return 0; }
  : > "$out.tmp" || return 1
  for src in content/open_review.json content/community_review.json; do
    entry=$("${G[@]}" ls-tree "$c" -- "$src") || { rm -f "$out.tmp"; return 1; }
    [[ -n $entry ]] || continue   # not in that tree: nothing flagged there
    json=$("${G[@]}" cat-file blob "$(awk '{ print $3 }' <<< "$entry")") || { rm -f "$out.tmp"; return 1; }
    jq -r '(.flagged // {}) | if type == "object" then keys[] else error("flagged is not an object") end' <<< "$json" >> "$out.tmp" ||
      { rm -f "$out.tmp"; return 1; }
  done
  mv -f "$out.tmp" "$out" && printf '%s\n' "$out"
}

flagged_on() {  # $1 commit, $2 statement id: 0 flagged, 1 not flagged, 2 unknown (the review files could not be read)
  local f
  f=$(flags_of "$1") || return 2
  grep -qxF -- "$2" "$f" && return 0
  return 1
}

prerequisite_of() {  # the statement or reduction a submission is checked against (none for a statement)
  local p=$1 id target
  id=$(basename "$p" .lean)
  case "$p" in
    statements/*) return 1 ;;
    reductions/*)
      target=${id%.R*}
      if [[ $target =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$target"; fi ;;
    proofs/*)
      if [[ $id =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$id"; fi ;;
  esac
}

root_of() { local id=$1; while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done; printf '%s\n' "$id"; }

md_cell() {  # text safe in a table cell: no line break, pipe, backtick, mention or HTML
  printf '%s' "$1" | tr '\n\r' '  ' | sed -e 's/\\/\\\\/g' -e 's/|/\\|/g' -e "s/\`/'/g" -e 's/@/\&#64;/g' -e 's/</\&lt;/g' -e 's/>/\&gt;/g'
}
