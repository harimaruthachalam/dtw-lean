"""Fail unless every `#print axioms` line uses only propext, Classical.choice, Quot.sound.

Usage: lake env lean scripts/Axioms.lean | python3 scripts/check_axioms.py
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
lines = [l for l in sys.stdin.read().splitlines() if l.strip()]
bad, n = [], 0
for l in lines:
    m = re.match(r"'(.+)' depends on axioms: \[(.*)\]", l)
    if m:
        n += 1
        used = {a.strip() for a in m.group(2).split(",") if a.strip()}
        if not used <= ALLOWED:
            bad.append((m.group(1), sorted(used - ALLOWED)))
    elif "does not depend on any axioms" in l:
        n += 1
    else:
        bad.append(("unparsed line", l))
print(f"checked {n} theorems")
for b in bad:
    print("BAD:", b)
sys.exit(1 if bad or n == 0 else 0)
