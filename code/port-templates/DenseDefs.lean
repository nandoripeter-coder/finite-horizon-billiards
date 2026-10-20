/-
  The density table, checked: the arithmetic behind BOTH branches that need the configuration to
  be dense along a normal.

  For each primitive `n` with `|n| ≤ C_T/r` (i.e. `n·n ≤ 101`) and each residue `k` in `[0,300)`,
  `DenseData.lean` carries a ball index `j` and an integer `m`.  Writing
  `d = k - ⟪c_j,n⟫ + m·300`, the row also carries `dmax`, and what is checked here is

    * `|d| ≤ dmax` for every residue -- linear comparisons, so the 543900 of them are cheap;
    * `(2·dmax+1)² · 10⁸ < 207389160000 · (n·n)` once per normal.

  The second is `α < r|n|` cleared of denominators, with `α = (2 dmax + 1)/600` the worst distance
  from a real `s` to an achievable height: rounding `s·300` to an integer costs `1/600` and the
  table costs `dmax/300`.  It is simultaneously

    * the `k = 2` hypothesis of Corollary 4.3, and
    * the positivity of the denominator of the cap
      `cap(n) = (n·n)/4 / (r² − α²/(n·n))`, which is what decides membership of the index set.

  Worst case over all 1813 normals is `dmax = 5`, clearing by 25.6×.
-/
import Horizon.DataEq

namespace Horizon

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- One residue: the emitted `(j, m)` puts a height within `dmax/D` of `k/D` (`D = Deq`). -/
def denseAt (n : V3) (dmax : Int) (k : Nat) (e : Nat × Int) : Bool :=
  match ballsEq[e.1]? with
  | some b =>
      let d := (k : Int) - dot b.c n + e.2 * Deq
      (d ≤ dmax) && (-d ≤ dmax)
  | none => false

/-- `α < r|n|` for `α = (2 dmax + 1)/(2D)` and `r = rn/rd`, cleared of denominators:
`(2 dmax + 1)²·rd² < 4·rn²·D²·|n|²`. -/
def capOk (n : V3) (dmax : Int) : Bool :=
  (2 * dmax + 1) * (2 * dmax + 1) * 100000000 < 207389160000 * dot n n

/-- Every residue of one normal, plus the normal's own two facts.

`List.zip (List.range …)` rather than indexed access: `q.2[k]?` is linear, so indexing `D`
entries of a `D`-element list was quadratic. -/
def denseFor (q : V3 × Int × List (Nat × Int)) : Bool :=
  (List.zip (List.range q.2.2.length) q.2.2).all (fun e => denseAt q.1 q.2.1 e.1 e.2)
  && (q.2.2.length == Deq.toNat) && (0 ≤ q.2.1) && capOk q.1 q.2.1

def denseOn (l : List (V3 × Int × List (Nat × Int))) : Bool := l.all denseFor

end Horizon
