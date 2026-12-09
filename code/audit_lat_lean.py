"""Audit: the Lean data of a general-lattice table (Gi, sG, Dl, ballsL in <NS>/Data.lean) equals the json table
exactly.  usage: audit_lat_lean.py table.json NS"""
import os as _os, sys as _sys
ROOT = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))   # the repository root
_sys.path.insert(0, _os.path.join(ROOT, "code"))
import sys, json, re
from fractions import Fraction as F
path, NS = sys.argv[1], sys.argv[2]
d = json.load(open(path))
src = open(f'{ROOT}/lean/Horizon/{NS}/Data.lean').read()
gi = [int(x) for x in re.search(r'def Gi : Sym3 := ⟨([^⟩]*)⟩', src).group(1).split(',')]
sG = int(re.search(r'def sG : Int := (-?\d+)', src).group(1)); Dl = int(re.search(r'def Dl : Int := (-?\d+)', src).group(1))
G = [[gi[0], gi[1], gi[2]], [gi[1], gi[3], gi[4]], [gi[2], gi[4], gi[5]]]
Gj = [[F(x) for x in r] for r in d['gram']]
okG = all(F(G[i][j], sG) == Gj[i][j] for i in range(3) for j in range(3))
blk = src[src.index('def ballsL'):src.index(']', src.index('def ballsL'))]
balls = [tuple(int(t) for t in re.findall(r'-?\d+', b)) for b in re.findall(r'⟨⟨([^⟩]*)⟩, *\d+, *\d+⟩', blk)]
rads = [tuple(int(t) for t in m) for m in re.findall(r'⟩, *(\d+), *(\d+)⟩', blk)]
lean = sorted((tuple(F(c, Dl) % 1 for c in b), F(rn, rd)) for b, (rn, rd) in zip(balls, rads))
js = sorted((tuple(F(x) % 1 for x in b[:3]), F(b[3])) for b in d['balls'])
print(f'{NS}: Gram equal: {okG}; balls: lean {len(lean)} json {len(js)}; identical: {lean == js}')
sys.exit(0 if okG and lean == js else 1)
