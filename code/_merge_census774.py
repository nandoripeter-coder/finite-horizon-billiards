"""merge the census shard logs (forward and reverse) into results/d4free/lean-census-774.json (planes keyed by basis)"""
import ast, glob, json, re
planes = {}
pat = re.compile(r"^plane (\[\[.*?\]\]): Gram (\d+), p0 (\(.*?\)) margin ([\d.]+) -> delta ([\d.]+), cap \|P\|\^2 <= ([\d.inf]+), (\d+) \(alpha,beta\)")
for fn in sorted(glob.glob("results/d4free/lean-census-774-s*.out")):
    for line in open(fn):
        m = pat.match(line)
        if not m:
            continue
        basis = ast.literal_eval(m.group(1))
        key = json.dumps(basis)
        planes[key] = {"basis": basis, "gram": int(m.group(2)), "p0": list(ast.literal_eval(m.group(3))),
                       "margin": float(m.group(4)), "delta": float(m.group(5)), "cap": float(m.group(6)),
                       "count": int(m.group(7))}
print(len(planes), "distinct planes")
if len(planes) == 122:
    json.dump({"planes": list(planes.values()), "census": []}, open("results/d4free/lean-census-774.json", "w"))
    print("wrote results/d4free/lean-census-774.json; min margin", min(p["margin"] for p in planes.values()))
