#!/bin/sh
# Size of the Lean development, as quoted in paper/. Run: sh scripts/stats.sh
cd "$(dirname "$0")/.." || exit 1
printf "%-28s %6s %6s %6s\n" file lines thms defs
total_l=0; total_t=0; total_d=0
for f in DtwLean/*.lean; do
  l=$(wc -l < "$f" | tr -d ' ')
  t=$(grep -cE '^(@\[[^]]*\] *)?(protected )?(theorem|lemma) ' "$f")
  d=$(grep -cE '^(@\[[^]]*\] *)?(noncomputable )?(def|structure|abbrev|instance) ' "$f")
  printf "%-28s %6s %6s %6s\n" "$f" "$l" "$t" "$d"
  total_l=$((total_l + l)); total_t=$((total_t + t)); total_d=$((total_d + d))
done
printf "%-28s %6s %6s %6s\n" TOTAL "$total_l" "$total_t" "$total_d"
