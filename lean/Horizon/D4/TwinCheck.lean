/-
  d = 4: the computable half of `Twin.lean` (no Mathlib), so that large instances (`T774.Star`) are decided
  in a light environment: `twin`, `carry`, `ballBeq`, `splitIdx`.
-/
import Horizon.D4.Check

namespace Horizon.D4

/-- Shift by `(1/2,1/2,1/2,1/2)` on the grid `1/DG`, reduced mod 1. -/
def twin (b : Ball) : Ball :=
  ⟨⟨(b.c.a + 1500000) % 3000000, (b.c.b + 1500000) % 3000000, (b.c.c + 1500000) % 3000000,
    (b.c.d + 1500000) % 3000000⟩, b.rn, b.rd⟩

/-- The integer part removed by `twin`. -/
def carry (b : Ball) : V4 :=
  ⟨(b.c.a + 1500000) / 3000000, (b.c.b + 1500000) / 3000000, (b.c.c + 1500000) / 3000000,
    (b.c.d + 1500000) / 3000000⟩

/-- Boolean equality of balls (integer fields only). -/
def ballBeq (x y : Ball) : Bool :=
  x.c.a == y.c.a && x.c.b == y.c.b && x.c.c == y.c.c && x.c.d == y.c.d && x.rn == y.rn && x.rd == y.rd

/-- Table ball `b` is rep `jf.1`, or its twin if `jf.2`. -/
def okCov (reps : List Ball) (b : Ball) (jf : Nat × Bool) : Bool :=
  match reps[jf.1]? with
  | some b0 => ballBeq (if jf.2 then twin b0 else b0) b
  | none => false

/-- Rep `b0` is table ball `ii.1` and its twin is table ball `ii.2`. -/
def okIn (balls : List Ball) (b0 : Ball) (ii : Nat × Nat) : Bool :=
  (match balls[ii.1]? with | some b => ballBeq b0 b | none => false) &&
  (match balls[ii.2]? with | some b => ballBeq (twin b0) b | none => false)

/-- The split conditions as one decidable check, with explicit indices. -/
def splitIdx (balls reps : List Ball) (cov : List (Nat × Bool)) (inn : List (Nat × Nat)) : Bool :=
  balls.length == cov.length && (balls.zip cov).all (fun x => okCov reps x.1 x.2) &&
  reps.length == inn.length && (reps.zip inn).all (fun x => okIn balls x.1 x.2)

end Horizon.D4
