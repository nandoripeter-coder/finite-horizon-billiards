/-
  The finite check behind `cover_line` for EQUAL radii.

  The planar branch of the trichotomy needs, for every primitive `n` and every real `s`, a centre
  plus translate within `r|n|` of `s`.  The achievable heights are `{<c,n>/D mod 1} + ℤ`, so the
  condition is exactly that the largest gap between consecutive heights is below `2r|n|` --- and
  cleared of denominators that is `gap² · rd² < 4 · rn² · (n·n) · D²`, pure integer arithmetic.

  For `|n| > 1/(2r)` it is automatic: rounding to the nearest integer multiple puts `s` within
  `1/2 < r|n|` of a translate of the ball at the origin.  So only `|n| ≤ 1/(2r) = 6.59` needs a
  check, which is 517 primitive `n` up to sign.

  Why the heights are DATA rather than recomputed.  Max-gap needs them sorted, and sorting 320
  values 517 times is more kernel work than the whole disjointness check.  Instead `GapData.lean`
  carries them sorted and tagged with the ball they came from, and the kernel verifies in `O(m)`
  per `n` that each tag is honest, that the list is sorted, and that the gaps are small.  Only
  the SUBSET direction is needed for soundness --- extra heights can only shrink gaps --- so
  nothing has to be proved complete.

  WHAT THIS FILE DOES AND DOES NOT DO.  It establishes the arithmetic side of `cover_line`:
  `gapsOk = true`; the real-number statement `cover_line` needs is not derived in this file.
-/
import Horizon.GapData

namespace Horizon

set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

/-- `(h, j)` is honest: `h` really is the height of ball `j` along `n`, reduced mod `D`. -/
def heightOk (n : V3) (p : Int × Nat) : Bool :=
  match ballsEq[p.2]? with
  | some b => p.1 == ((dot b.c n) % Deq + Deq) % Deq
  | none   => false

/-- The gaps of a sorted height list, including the wrap-around, all satisfy
`gap² rd² < 4 rn² (n·n) D²`; and the list is sorted and honest. -/
def gapsOkFor (rn rd : Int) (n : V3) (hs : List (Int × Nat)) : Bool :=
  hs.all (heightOk n)
  && (List.zip hs hs.tail).all (fun q => q.1.1 < q.2.1)          -- strictly sorted
  && match hs, hs.reverse with
     | (h0, _) :: _, (hl, _) :: _ =>
         let bnd := 4 * rn * rn * (dot n n) * Deq * Deq
         ((List.zip hs hs.tail).all
             (fun q => (q.2.1 - q.1.1) * (q.2.1 - q.1.1) * (rd * rd) < bnd))
         && ((Deq - hl + h0) * (Deq - hl + h0) * (rd * rd) < bnd)
     | _, _ => false

/-- Every one of the 517 short normals passes.

One `decide` over all of them ran two hours at 6.3 GB before being killed; the data is chunked
and each chunk decided separately, then assembled by `List.all_append` -- the same shape the
certificate needed, and the same lesson. -/
def gapsOkOn (l : List (V3 × List (Int × Nat))) : Bool :=
  l.all (fun q => gapsOkFor 759 10000 q.1 q.2)
theorem gapChunk0_ok : gapsOkOn gapChunk0 = true := by decide
theorem gapChunk1_ok : gapsOkOn gapChunk1 = true := by decide
theorem gapChunk2_ok : gapsOkOn gapChunk2 = true := by decide
theorem gapChunk3_ok : gapsOkOn gapChunk3 = true := by decide
theorem gapChunk4_ok : gapsOkOn gapChunk4 = true := by decide
theorem gapChunk5_ok : gapsOkOn gapChunk5 = true := by decide
theorem gapChunk6_ok : gapsOkOn gapChunk6 = true := by decide
theorem gapChunk7_ok : gapsOkOn gapChunk7 = true := by decide
theorem gapChunk8_ok : gapsOkOn gapChunk8 = true := by decide
theorem gapChunk9_ok : gapsOkOn gapChunk9 = true := by decide
theorem gapChunk10_ok : gapsOkOn gapChunk10 = true := by decide
theorem gapChunk11_ok : gapsOkOn gapChunk11 = true := by decide
theorem gapChunk12_ok : gapsOkOn gapChunk12 = true := by decide
theorem gapChunk13_ok : gapsOkOn gapChunk13 = true := by decide
theorem gapChunk14_ok : gapsOkOn gapChunk14 = true := by decide
theorem gapChunk15_ok : gapsOkOn gapChunk15 = true := by decide
theorem gapChunk16_ok : gapsOkOn gapChunk16 = true := by decide
theorem gapChunk17_ok : gapsOkOn gapChunk17 = true := by decide
theorem gapChunk18_ok : gapsOkOn gapChunk18 = true := by decide
theorem gapChunk19_ok : gapsOkOn gapChunk19 = true := by decide
theorem gapChunk20_ok : gapsOkOn gapChunk20 = true := by decide
theorem gapChunk21_ok : gapsOkOn gapChunk21 = true := by decide
theorem gapChunk22_ok : gapsOkOn gapChunk22 = true := by decide
theorem gapChunk23_ok : gapsOkOn gapChunk23 = true := by decide
theorem gapChunk24_ok : gapsOkOn gapChunk24 = true := by decide
theorem gapChunk25_ok : gapsOkOn gapChunk25 = true := by decide

set_option maxHeartbeats 4000000 in
/-- Every chunk passes, hence every one of the 517 normals.

Stated over a list OF chunks rather than over their concatenation: `List.all_cons` gives
right-nested conjunctions that a flat anonymous constructor closes, whereas `List.all_append` on a
26-way `++` chain did not terminate at any heartbeat limit I tried. -/
theorem gaps_ok : gapChunks.all gapsOkOn = true := by
  simp only [gapChunks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨gapChunk0_ok, gapChunk1_ok, gapChunk2_ok, gapChunk3_ok, gapChunk4_ok, gapChunk5_ok, gapChunk6_ok, gapChunk7_ok, gapChunk8_ok, gapChunk9_ok, gapChunk10_ok, gapChunk11_ok, gapChunk12_ok, gapChunk13_ok, gapChunk14_ok, gapChunk15_ok, gapChunk16_ok, gapChunk17_ok, gapChunk18_ok, gapChunk19_ok, gapChunk20_ok, gapChunk21_ok, gapChunk22_ok, gapChunk23_ok, gapChunk24_ok, gapChunk25_ok⟩

#print axioms gaps_ok

end Horizon
