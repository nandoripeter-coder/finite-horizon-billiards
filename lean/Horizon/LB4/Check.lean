/-
  LB4, layer 1: the integer certificate checker (no Mathlib), any radii, three balls.

  Parameters: c0 = 0 and c1, c2 ∈ ℝ³ and radii r0, r1, r2, flattened to 9 coordinates
  (c1x c1y c1z c2x c2y c2z r0 r1 r2).  A box gives integer bounds `lo k ≤ S·x_k ≤ hi k`
  with the scale `S = 2^40`.  A certificate is a bisection tree; its leaves are
    * `ord`   : the box misses  c1x ≤ c1y ≤ c1z,
    * `rord`  : the box misses  r0 ≥ r1 ≥ r2,
    * `pair`  : two balls of positive radius are forced to overlap,
    * `hole`  : the line `q + t p` stays at distance ≥ r_i from every centre c_i + ℤ³.
  `Sound.lean` proves what a successful check means for real points.
-/

namespace Horizon.LB4

/-- The common scale `2^40`. -/
def SC : Int := 1099511627776

structure Bx where
  lo : List Int
  hi : List Int
deriving Repr

def Bx.l (b : Bx) (k : Nat) : Int := b.lo.getD k 0
def Bx.h (b : Bx) (k : Nat) : Int := b.hi.getD k 0
def Bx.setLo (b : Bx) (k : Nat) (m : Int) : Bx := ⟨b.lo.set k m, b.hi⟩
def Bx.setHi (b : Bx) (k : Nat) (m : Int) : Bx := ⟨b.lo, b.hi.set k m⟩

/-- Bounds of coordinate `k` of ball `i` (ball 0 is the origin). -/
def bl (b : Bx) (i k : Nat) : Int := if i = 0 then 0 else b.l (3 * (i - 1) + k)
def bh (b : Bx) (i k : Nat) : Int := if i = 0 then 0 else b.h (3 * (i - 1) + k)

inductive T where
  | node (d : Nat) (l r : T)
  | ord
  | rord
  | pair (i j : Nat) (n0 n1 n2 : Int)
  | hole (p0 p1 p2 q0 q1 q2 : Int)
deriving Repr

/-- max of x² over [a, b] (for a ≤ b). -/
def maxsq (a b : Int) : Int := max (a * a) (b * b)
/-- min of x² over [a, b] (for a ≤ b). -/
def minsq (a b : Int) : Int := if 0 ≤ a then a * a else if b ≤ 0 then b * b else 0

/-- upper / lower bounds of S²|c1|² over the box. -/
def n1hi (b : Bx) : Int := maxsq (b.l 0) (b.h 0) + maxsq (b.l 1) (b.h 1) + maxsq (b.l 2) (b.h 2)
def n1lo (b : Bx) : Int := minsq (b.l 0) (b.h 0) + minsq (b.l 1) (b.h 1) + minsq (b.l 2) (b.h 2)

/-- S²|c_i - c_j + n|² is at most `pairHi`. -/
def pairTerm (b : Bx) (i j k : Nat) (n : Int) : Int :=
  maxsq (bl b i k - bh b j k + n * SC) (bh b i k - bl b j k + n * SC)

def pairOK (b : Bx) (i j : Nat) (n0 n1 n2 : Int) : Bool :=
  decide (i < 3) && decide (j < 3) && decide (i ≠ j)
  && decide (0 < b.l (6 + i)) && decide (0 < b.l (6 + j))
  && decide (pairTerm b i j 0 n0 + pairTerm b i j 1 n1 + pairTerm b i j 2 n2
        < (b.l (6 + i) + b.l (6 + j)) * (b.l (6 + i) + b.l (6 + j)))

/-- Range of `r · c_i` over the box, for an integer row `r`. -/
def linLo (b : Bx) (i : Nat) (r0 r1 r2 : Int) : Int :=
  (if 0 ≤ r0 then r0 * bl b i 0 else r0 * bh b i 0)
  + (if 0 ≤ r1 then r1 * bl b i 1 else r1 * bh b i 1)
  + (if 0 ≤ r2 then r2 * bl b i 2 else r2 * bh b i 2)
def linHi (b : Bx) (i : Nat) (r0 r1 r2 : Int) : Int :=
  (if 0 ≤ r0 then r0 * bh b i 0 else r0 * bl b i 0)
  + (if 0 ≤ r1 then r1 * bh b i 1 else r1 * bl b i 1)
  + (if 0 ≤ r2 then r2 * bh b i 2 else r2 * bl b i 2)

/-- Lower bound (scaled by S) of the distance from [A/S, B/S] to ℤ. -/
def delta (A B : Int) : Int :=
  let k := A / SC
  if k * SC ≤ A ∧ B ≤ (k + 1) * SC then min (A - k * SC) ((k + 1) * SC - B) else 0

def rowDelta (b : Bx) (i : Nat) (r0 r1 r2 q0 q1 q2 : Int) : Int :=
  let qa := r0 * q0 + r1 * q1 + r2 * q2
  delta (qa - linHi b i r0 r1 r2) (qa - linLo b i r0 r1 r2)

/-- Rows of `x ↦ x × p`: (x × p)_0 = x1 p2 - x2 p1, (x × p)_1 = x2 p0 - x0 p2, (x × p)_2 = x0 p1 - x1 p0. -/
def ballOK (b : Bx) (i : Nat) (p0 p1 p2 q0 q1 q2 : Int) : Bool :=
  let d0 := rowDelta b i 0 p2 (-p1) q0 q1 q2
  let d1 := rowDelta b i (-p2) 0 p0 q0 q1 q2
  let d2 := rowDelta b i p1 (-p0) 0 q0 q1 q2
  decide ((p0 * p0 + p1 * p1 + p2 * p2) * maxsq (b.l (6 + i)) (b.h (6 + i)) ≤ d0 * d0 + d1 * d1 + d2 * d2)

def holeOK (b : Bx) (p0 p1 p2 q0 q1 q2 : Int) : Bool :=
  decide (p0 * p0 + p1 * p1 + p2 * p2 ≠ 0)
  && ballOK b 0 p0 p1 p2 q0 q1 q2 && ballOK b 1 p0 p1 p2 q0 q1 q2
  && ballOK b 2 p0 p1 p2 q0 q1 q2

def check : Bx → T → Bool
  | b, .node d l r =>
      let m := (b.l d + b.h d) / 2
      check (b.setHi d m) l && check (b.setLo d m) r
  | b, .ord => decide (b.h 1 < b.l 0) || decide (b.h 2 < b.l 1)
  | b, .rord => decide (b.h 6 < b.l 7) || decide (b.h 7 < b.l 8)
  | b, .pair i j n0 n1 n2 => pairOK b i j n0 n1 n2
  | b, .hole p0 p1 p2 q0 q1 q2 => holeOK b p0 p1 p2 q0 q1 q2

/-- The root box: c1 ∈ [0,1/2]³, c2 ∈ [0,1]³, radii ∈ [0,1/2]. -/
def root : Bx := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [SC / 2, SC / 2, SC / 2, SC, SC, SC, SC / 2, SC / 2, SC / 2]⟩

end Horizon.LB4
