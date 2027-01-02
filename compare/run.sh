#!/usr/bin/env bash
# Repeats the comparison of TLC 1.7.4, tla-mc, tlx and tlala on the specs of tinkworks' repositories
# (compare/README.md). By hand only: it needs Java, which CI does not have.
#
#   compare/run.sh all        setup, run, mutants and report: the whole comparison
#   compare/run.sh setup      fetch the repositories at their pinned commits, the TLC jars and the
#                             two Rust checkers (checksums verified; nothing else is downloaded)
#   compare/run.sh run [..]   check every config with every tool  (compare.py run --help)
#   compare/run.sh mutants    check each broken spec of compare/mutants.tsv with every tool
#   compare/run.sh shortest   rerun TLC with one worker where a Rust checker's counterexample is shorter
#   compare/run.sh cases      the small cases of compare/cases/ (one construct each)
#   compare/run.sh small      is TLC's answer to each case in tests/checks still the recorded one?
#   compare/run.sh report     write compare/results/*.tsv from the runs, then RESULTS.md
#
# tlala itself is target/release/tlala, or $TLALA. Only its answers, on 8 configs at a time:
#   compare/run.sh run --tools tlala --jobs 8 --workers 2
# Needs: git, curl, java 11+, python3, cargo (1.88+) and a C compiler (tlx builds tree-sitter).
# Everything it writes goes under $COMPARE_DIR (default: target/compare) except compare/results/.
# The whole run takes about 6 hours on 4 cores; a run that stops resumes where it was.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=${COMPARE_DIR:-$root/target/compare}
export COMPARE_DIR=$work

sum() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

setup() {
  for tool in git curl java python3 cargo cc; do
    command -v "$tool" >/dev/null || { echo "compare: $tool is not installed" >&2; exit 1; }
  done
  mkdir -p "$work/repos" "$work/tools/bin"
  while IFS=$'\t' read -r _ name url commit; do
    dir=$work/repos/$name
    if [[ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" != "$commit" ]]; then
      rm -rf "$dir"
      git init -q "$dir"
      git -C "$dir" fetch -q --depth 1 "$url" "$commit"
      git -C "$dir" checkout -q FETCH_HEAD
    fi
    echo "repo $name $(git -C "$dir" rev-parse HEAD)"
  done < <(awk -F'\t' '$1 == "repo"' "$here/pins.tsv")
  while IFS=$'\t' read -r _ name url want file; do
    jar=$work/tools/$name.jar
    if [[ ! -f "$jar" ]]; then
      curl --proto '=https' --tlsv1.2 -fsSL --retry 3 -o "$jar.part" "$url"
      if [[ -n "$file" ]]; then
        mv "$jar.part" "$jar.zip"
        python3 -I -c 'import sys, zipfile; sys.stdout.buffer.write(zipfile.ZipFile(sys.argv[1]).read(sys.argv[2]))' \
          "$jar.zip" "$file" >"$jar.part" || { echo "compare: $name: no $file in $url" >&2; exit 1; }
        rm "$jar.zip"
      fi
      mv "$jar.part" "$jar"
    fi
    got=$(sum "$jar" | cut -d' ' -f1)
    [[ "$got" == "$want" ]] || { echo "compare: $name: sha256 $got, pinned $want" >&2; rm -f "$jar"; exit 1; }
    echo "jar $name $got"
  done < <(awk -F'\t' '$1 == "jar"' "$here/pins.tsv")
  while IFS=$'\t' read -r _ name version want; do
    if [[ ! -x "$work/tools/bin/$name" ]]; then
      cargo install --locked --version "=$version" --root "$work/tools" "$name"
    fi
    crate=$(ls "${CARGO_HOME:-$HOME/.cargo}"/registry/cache/*/"$name-$version.crate")
    got=$(sum "$crate" | cut -d' ' -f1)
    [[ "$got" == "$want" ]] || { echo "compare: $name $version: crate sha256 $got, pinned $want" >&2; exit 1; }
    echo "crate $name $version $got"
  done < <(awk -F'\t' '$1 == "crate"' "$here/pins.tsv")
}

report() {
  python3 -I "$here/compare.py" report
  python3 -I "$here/tables.py"
}

cmd=${1:-}
shift || true
case "$cmd" in
  setup) setup ;;
  run | mutants | shortest | cases) python3 -I "$here/compare.py" "$cmd" "$@" ;;
  small) python3 -I "$here/small.py" "$work/tools/tlc-1.7.4.jar" --check ;;
  report) report ;;
  all)
    setup
    python3 -I "$here/compare.py" run --timeout 2400 "$@"
    python3 -I "$here/compare.py" mutants "$@"
    python3 -I "$here/compare.py" shortest --timeout 1800
    python3 -I "$here/compare.py" cases
    report
    ;;
  *) sed -n '2,20s/^# \{0,1\}//p' "$0" >&2; exit 2 ;;
esac
