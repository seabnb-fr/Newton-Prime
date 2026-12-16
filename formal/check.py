"""Require a report for every named theorem, allowing only Lean foundational axioms."""
import pathlib, re, sys, collections
files = sorted(pathlib.Path(".").glob("*.lean"))
expected = []
for p in files:
    if p.stem == "Audit":
        continue
    namespace = ""
    for line in p.read_text().splitlines():
        if line.startswith("namespace "):
            namespace = line.split()[1]+"."
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",line):
            sys.exit(f"Review prohibited declaration in {p}")
        m = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) (\w+)",line)
        if m:
            expected.append(namespace+m[1])
seen = []
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not m:
        sys.exit("Unexpected audit output "+line)
    if m[2] and set(m[2].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        sys.exit("Unexpected dependency "+line)
    seen.append(m[1])
if not expected or collections.Counter(seen) != collections.Counter(expected):
    sys.exit(f"Audit mismatch. Missing {set(expected)-set(seen)}. Extra {set(seen)-set(expected)}")
print(f"Verified {len(seen)} named theorems across {len(files)-1} modules.")
