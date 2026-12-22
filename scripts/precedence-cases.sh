#!/usr/bin/env bash
# Writes one module per mix of operators to <dir>, for scripts/sany-compare.sh to put to tlala and
# SANY: whether each parses says whether the operators' precedence ranges overlap (#30).
#
#   scripts/precedence-cases.sh <dir>
#
# Every pair of infix operators (`a + b * c`); every prefix operator before and after each infix
# one (`~ a = b`, `a * - b`); every postfix operator after each infix and prefix one (`a = b'`,
# `[] a'`); each prefix operator before each (`- ~ a`); each synonym after its twin
# (`a /\ b \land c`); and every triple of a dozen operators from across the table
# (`a => b /\ c \/ d`). One spelling per operator, SANY's. Files are named by kind and index, so a
# change to the lists renames them.
set -euo pipefail
[[ $# -eq 1 ]] || { sed -n '2,13s/^# \{0,1\}//p' "$0" >&2; exit 2; }
out=$1
mkdir -p "$out"

infix=('=>' '\equiv' '~>' '-+->' '\land' '\lor' '=' '/=' '<' '>' '\leq' '\geq' '\in' '\notin' '\subseteq'
  '\subset' '\supseteq' '\supset' '\prec' '\preceq' '\succ' '\succeq' '\sqsubseteq' '\sqsubset' '\sqsupset'
  '\sqsupseteq' '\sim' '\simeq' '\ll' '\gg' '\asymp' '\approx' '\cong' '\doteq' '\propto' '|-' '|=' '-|' '=|' ':='
  '::=' '\cdot' '@@' ':>' '<:' '\union' '\intersect' "\\" '..' '...' '$' '$$' '??' '##' '\uplus' '\sqcap' '\sqcup'
  '!!' '\wr' '|' '||' '%%' '%' '+' '++' '\oplus' '\times' '-' '--' '\ominus' '*' '**' '&' '&&' '\odot' '\otimes'
  '\o' '\star' '\bigcirc' '\bullet' '/' '//' '\oslash' '\div' '^' '^^')
prefix=('\lnot' '[]' '<>' 'ENABLED' 'UNCHANGED' 'SUBSET' 'UNION' 'DOMAIN' '-')
postfix=("'" '^+' '^*' '^#')
# Each synonym and the spelling SANY's table gives it.
synonyms=('<=>' '\equiv' "/\\" '\land' '\/' '\lor' '#' '/=' '<=' '\leq' '=<' '\leq' '>=' '\geq' '\cup' '\union'
  '\cap' '\intersect' '\X' '\times' '(+)' '\oplus' '(-)' '\ominus' '(.)' '\odot' '(\X)' '\otimes' '(/)' '\oslash'
  '\circ' '\o')
# A dozen operators from across the table; the range of `\cdot` overlaps most others.
triple=('=>' '\land' '\lor' '=' '\cdot' '\union' "\\" '$' '+' '-' '*' '^')

case_() { printf -- '---- MODULE %s ----\nX == %s\n====\n' "$1" "$2" >"$out/$1.tla"; }

for i in "${!infix[@]}"; do
  for j in "${!infix[@]}"; do case_ "Infix_${i}_$j" "a ${infix[i]} b ${infix[j]} c"; done
  for j in "${!prefix[@]}"; do
    case_ "PrefixInfix_${j}_$i" "${prefix[j]} a ${infix[i]} b"
    case_ "InfixPrefix_${i}_$j" "a ${infix[i]} ${prefix[j]} b"
  done
  for j in "${!postfix[@]}"; do case_ "InfixPostfix_${i}_$j" "a ${infix[i]} b${postfix[j]}"; done
done
for i in "${!prefix[@]}"; do
  for j in "${!postfix[@]}"; do case_ "PrefixPostfix_${i}_$j" "${prefix[i]} a${postfix[j]}"; done
  for j in "${!prefix[@]}"; do case_ "PrefixPrefix_${i}_$j" "${prefix[i]} ${prefix[j]} a"; done
done
for ((i = 0; i < ${#synonyms[@]}; i += 2)); do
  case_ "Synonym_$i" "a ${synonyms[i]} b ${synonyms[i + 1]} c"
done
for i in "${!triple[@]}"; do
  for j in "${!triple[@]}"; do
    for k in "${!triple[@]}"; do case_ "Triple_${i}_${j}_$k" "a ${triple[i]} b ${triple[j]} c ${triple[k]} d"; done
  done
done
