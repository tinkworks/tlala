#!/usr/bin/env bash
# Runs `tlala parse` on every .tla file of the repositories in compare/pins.tsv, at the commits there,
# and writes a table of each file, its exit code and, where that isn't 0, what tlala said: for exit 4
# the construct it doesn't read yet.
#
#   compare/parse.sh <tlala binary> [pins.tsv] [table.tsv]
#
# The table is compare/results/parse.tsv unless named. It is written whole or not at all, also when a
# file fails. Exits 1 when a file's exit code isn't 0 or 4, when a repository can't be fetched and when
# one has no .tla file.
#
# Needs git, and no Java. The files go to $COMPARE_DIR/specs (default target/compare/specs), apart
# from the whole checkouts of compare/run.sh, and are reused while they are
# unchanged from the pinned commit.
set -euo pipefail
[[ $# -ge 1 && $# -le 3 ]] || { sed -n '2,14s/^# \{0,1\}//p' "$0" >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
[[ -f "$1" && -x "$1" ]] || { echo "compare: $1 is not an executable" >&2; exit 2; }
tlala=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
pins=${2:-$root/compare/pins.tsv}
table=${3:-$root/compare/results/parse.tsv}
specs=${COMPARE_DIR:-$root/target/compare}/specs

fetch() { # <name> <url> <commit>
  local dir=$specs/$1
  if [[ "$(git -C "$dir" rev-parse --verify -q HEAD 2>/dev/null)" == "$3" && -z "$(git -C "$dir" status --porcelain)" ]]; then
    return 0
  fi
  rm -rf "$dir"
  git init -q "$dir" &&
    git -C "$dir" fetch -q --depth 1 --filter=blob:none "$2" "$3" &&
    git -C "$dir" sparse-checkout set --no-cone '*.tla' &&
    git -C "$dir" -c advice.detachedHead=false checkout -q FETCH_HEAD
}

mkdir -p "$specs"
specs=$(cd "$specs" && pwd)
repos=$(awk -F'\t' '$1 == "repo" { print $2 "\t" $3 "\t" $4 }' "$pins")
[[ -n "$repos" ]] || { echo "compare: $pins names no repository" >&2; exit 1; }

# All at once: they are eight small downloads.
names=() pids=()
while IFS=$'\t' read -r name url commit; do
  fetch "$name" "$url" "$commit" &
  names+=("$name") pids+=("$!")
done <<<"$repos"
failed=0
for i in "${!pids[@]}"; do
  wait "${pids[$i]}" || { echo "compare: ${names[$i]} can't be fetched" >&2; failed=1; }
done
[[ $failed == 0 ]] || exit 1

part=$table.part
trap 'rm -f "$part"' EXIT
printf 'file\texit\tsaid\n' >"$part"
files=0 unread=0 bad=0
for name in "${names[@]}"; do
  found=0
  while IFS= read -r -d '' path; do
    file=$name/$path code=0
    said=$(cd "$specs" && "$tlala" parse "$file" 2>&1) || code=$?
    case $code in
      0) said= ;;
      4) unread=$((unread + 1)) ;;
      *) bad=$((bad + 1)) && echo "compare: exit $code: $said" >&2 ;;
    esac
    said=${said%%$'\n'*} # without the file's name, which is the first column
    said=${said#"$file:"}
    printf '%s\t%s\t%s\n' "$file" "$code" "${said//$'\t'/ }" >>"$part"
    found=$((found + 1))
  done < <(git -C "$specs/$name" ls-files -z '*.tla')
  [[ $found -gt 0 ]] || { echo "compare: $name has no .tla file" >&2; exit 1; }
  files=$((files + found))
done
mv "$part" "$table"
echo "compare: $files files: $((files - unread - bad)) parsed, $unread not read yet, $bad failed"
[[ $bad == 0 ]]
