#!/usr/bin/env bash
# Says, for each file of the corpus, whether `tlala parse` and SANY's parser (tla2tools.jar 1.7.4)
# agree that it is valid TLA+, and fails on any answer that sany/known-gaps.tsv doesn't expect.
#
#   scripts/sany-compare.sh <tlala binary>
#
# The corpus: tests/specs/*.tla and sany/corpus/ (tinkworks' own specs, and proof and operator probes
# that SANY accepts or rejects, so a wrong accept fails too), the mixes of operators that
# scripts/precedence-cases.sh writes, and tlaplus/Examples' specifications/ at the commit in
# sany/pins.tsv. tlala exit 0 or 4 means valid, 1 invalid; any other exit fails. SANY's side is
# sany/Parse.java, in up to four JVMs: the parser and the check of the module's name against
# the file's, as `tlala parse` reads only the file it is given.
#
# Fails when a file disagrees and isn't listed, when a listed file agrees now (delete its line), and
# when a listed file's tlala exit code or path changed. The list can only shrink. Fails before the
# comparison when a line of the list has no issue or repeats a file.
#
# Fails too when a file of sany/corpus/ is named Bad... and SANY accepts it, or isn't and SANY rejects
# it: the name records SANY's verdict, so a probe that isn't the mistake it claims to be is noticed.
#
# Fails too when sany/trees.tsv, which holds tlala's trees to SANY's in `cargo t`, isn't what
# sany/Tree.java prints.
#
# Needs git, curl and java 11+. Downloads go to $SANY_DIR (default target/sany), checked against
# sany/pins.tsv, and are reused while they match it.
set -euo pipefail
[[ $# -eq 1 ]] || { sed -n '2,25s/^# \{0,1\}//p' "$0" >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
tlala=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
[[ -x "$tlala" ]] || { echo "sany-compare: $1 is not an executable" >&2; exit 2; }
work=${SANY_DIR:-$root/target/sany}
pins=$root/sany/pins.tsv
gaps=$root/sany/known-gaps.tsv

sum() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
sums() { if command -v sha256sum >/dev/null; then xargs -0 sha256sum; else xargs -0 shasum -a 256; fi; }
tree_sum() { (cd "$1" && find "$2" -name '*.tla' -type f | LC_ALL=C sort | tr '\n' '\0' | sums) | sum | cut -d' ' -f1; }

mkdir -p "$work/cache"
IFS=$'\t' read -r _ jar_name jar_url jar_want < <(awk -F'\t' '$1 == "jar"' "$pins")
jar=$work/cache/$jar_name-$jar_want.jar
if [[ ! -f "$jar" ]]; then
  curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --connect-timeout 5 --max-time 60 -o "$jar.part" "$jar_url"
  mv "$jar.part" "$jar"
fi
# On every run: a cached jar runs too, and may have been changed or cut short since.
got=$(sum "$jar" | cut -d' ' -f1)
[[ "$got" == "$jar_want" ]] || { echo "sany-compare: $jar_name: SHA-256 $got, pinned $jar_want: deleted it, run again" >&2; rm -f "$jar"; exit 1; }

# A gap has a path, an exit code and an issue, and one line.
awk -F'\t' '
  /^#/ || !NF { next }
  NF != 3 || $2 !~ /^[0-9]+$/ || $3 !~ /#[0-9]+/ { print "sany-compare: sany/known-gaps.tsv:" FNR ": not a path, an exit code and an issue"; bad = 1 }
  $1 in line { print "sany-compare: sany/known-gaps.tsv:" FNR ": " $1 " is on line " line[$1] " too"; bad = 1 }
  { line[$1] = FNR }
  END { exit bad }
' "$gaps" >&2

# The corpus, under the names the known-gaps list uses.
corpus=$work/corpus
rm -rf "$corpus"
mkdir -p "$corpus/tests/specs" "$corpus/sany"
cp "$root"/tests/specs/*.tla "$corpus/tests/specs/"
cp -R "$root/sany/corpus" "$corpus/sany/corpus"
"$root/scripts/precedence-cases.sh" "$corpus/generated/precedence"
while IFS=$'\t' read -r _ name url commit dir want; do
  repo=$work/cache/$name
  if [[ "$(git -C "$repo" rev-parse HEAD 2>/dev/null)" != "$commit" ]]; then
    rm -rf "$repo"
    git init -q "$repo"
    git -C "$repo" fetch -q --depth 1 --filter=blob:none "$url" "$commit"
    git -C "$repo" sparse-checkout set --no-cone "/$dir/**/*.tla"
    git -C "$repo" checkout -q FETCH_HEAD
  fi
  got=$(tree_sum "$repo" "$dir")
  [[ "$got" == "$want" ]] || { echo "sany-compare: $name $commit: $dir/*.tla SHA-256 $got, pinned $want" >&2; exit 1; }
  mkdir -p "$corpus/$name"
  cp -R "$repo/$dir" "$corpus/$name/$dir"
done < <(awk -F'\t' '$1 == "repo"' "$pins")

cd "$corpus"
find . -name '*.tla' -type f | sed 's#^\./##' | LC_ALL=C sort >"$work/files.txt"
[[ -s "$work/files.txt" ]] || { echo "sany-compare: the corpus is empty" >&2; exit 1; }

start=$(date +%s)
# SANY's side is shared out over a few JVMs: it keeps its state in static fields, which rules out threads.
jvms=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)
((jvms <= 4)) || jvms=4
java=(java -XX:+UseSerialGC -XX:TieredStopAtLevel=1 -cp "$jar")
rm -f "$work"/part.*
awk -v n="$jvms" -v part="$work/part." '{ print > (part NR % n) }' "$work/files.txt"
pids=()
for part in "$work"/part.*; do
  "${java[@]}" "$root/sany/Parse.java" <"$part" >"$part.tsv" &
  pids+=($!)
done
"${java[@]}" "$root/sany/Tree.java" <"$root/sany/trees.tsv" >"$work/trees.tsv" &
pids+=($!)
# The exit code is the worst file's: each file's own is in its line, and a file with no line is an error below.
tr '\n' '\0' <"$work/files.txt" | xargs -0 "$tlala" parse --table >"$work/tlala.tsv" || true
for pid in "${pids[@]}"; do wait "$pid" || { echo "sany-compare: SANY's side failed" >&2; exit 1; }; done
cat "$work"/part.*.tsv >"$work/sany.tsv"
rm -f "$work"/part.*
diff -u "$root/sany/trees.tsv" "$work/trees.tsv" >&2 || { echo "sany-compare: sany/trees.tsv isn't what SANY says (+)" >&2; exit 1; }
echo "sany-compare: $(wc -l <"$work/files.txt" | tr -d ' ') files, tlala and SANY in $(($(date +%s) - start)) s"

awk -F'\t' -v gaps="sany/known-gaps.tsv" '
  FILENAME == ARGV[1] { if ($0 !~ /^#/ && NF) { want[$1] = $2; issue[$1] = $3; line[$1] = FNR } next }
  FILENAME == ARGV[2] { code[$1] = $2; tsaid[$1] = $3; next }
  {
    f = $1; seen[f] = 1; s = $2
    if (f ~ /^sany\/corpus\// && (f ~ /\/Bad[^\/]*$/) != (s == "reject")) {
      print "misnamed probe: " f ": SANY says " s ". A file of sany/corpus is named Bad... exactly when SANY rejects it."
      bad++
    }
    if (!(f in code)) { print "error: " f ": tlala gave no answer"; bad++; next }
    c = code[f]
    if (c == 0 || c == 4) t = "accept"; else if (c == 1) t = "reject"
    else { print "error: " f ": tlala exited " c ": " tsaid[f]; bad++; next }
    if (t != s) {
      if (!(f in want)) {
        print "new disagreement: " f ": tlala exits " c " (" tsaid[f] "), SANY says " s (s == "reject" ? " (" $3 ")" : "") \
          ". Fix it, or add a line to " gaps " with the issue that covers it."
        bad++
      } else if (want[f] != c) {
        print "changed: " f ": tlala exits " c ", " gaps ":" line[f] " says " want[f] ". Update the exit code there."
        bad++
      } else listed++
    } else if (f in want) {
      print "fixed: " f " (" issue[f] "): tlala and SANY agree now. Delete line " line[f] " of " gaps "."
      bad++
    } else agree++
  }
  END {
    for (f in code) if (!(f in seen)) { print "error: " f ": SANY gave no answer"; bad++ }
    for (f in want) if (!(f in seen)) { print "stale: " f " is not in the corpus. Delete line " line[f] " of " gaps "."; bad++ }
    printf "sany-compare: %d agree, %d known gaps, %d problems\n", agree, listed, bad
    exit (bad > 0)
  }
' "$gaps" "$work/tlala.tsv" "$work/sany.tsv"
