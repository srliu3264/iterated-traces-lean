import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE2_2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Aligned
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiCoreL_TenEqE2`: G4's ten-strand part E2 is the γ₁-frame `rebrConj` chain `xL_tenPiE2` between the bracketing `rebr`s (F5)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:23Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2`).
One `sorry` (`xL_tenEqE2`); helpers `xL_tenEqE2_`. Profile: rebr + the whisker-nesting / block-split gap (the `XiCoreL_Tmpl<P>Eq` method:
a8b00's `beta_parse` uniform form of G4's cell is a `rebrConj` chain with the same atoms — `tenE2_uniform.txt` in `lean/.sandbox/G3/rightA/xiL/cores/`
— whose whiskers are one `tlW` of the prefix tensor per hexagon and whose interchanges are split by G4's bracketing, against the generator's nested
per-strand `tlW`s and block splits: `rebrConj_tl_tl_assoc` iterated, `icW_shift_inert`, `icW_natural_left/right`, `rebrConj_ctx`, `rebr_eq_cell`).
Taker: an emitter hand (a450e / a8b00 / a9fa's canon-rfl method). CORES_L.md §3.4 F5.

## What it says
`tenStrandBraidCompatE2 Y₁ … Y₁₀ : (tenWordAfterE1 …).eval ≅ (tenWordAfterE2 …).eval` (ThreeFoldBraidCompat.TenStrandE2: the interchanges and merges forming `β2` and moving it to its place) equals
`xL_tenPiE2` (XiCoreL_TenPi: the same atoms in G4's order, as `rebrConj` factors over the stations `xL_tpE1End`, `xL_tpE2End` of the generator) at the strands
`X_i := Obj.atom Y_i`, between the `rebr`s that change the bracketing of the end words (the same positioned braidings; the braids proofs are the
named theorems below). Both sides are cells `Π'-after-E2-start → Π'-after-E2-end` in γ₁'s FRAME (`G2a`, `G2b` with the bundle `Zb`, `s1 = ⟦(1 2)▷(5 6)⟧`,
`s2 … s8` on the strand `7`); the strands are generic objects `Y₁ … Y₁₀ : B`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tenEqE2_br1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenWordAfterE1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids = (xL_tpE1End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids := by
  simp only [tenWordAfterE1, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tenEqE2_br2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (xL_tpE2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids = (tenWordAfterE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids := by
  simp only [tenWordAfterE2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **G4's part E2 is the Word chain** (between the bracketing `rebr`s). -/
theorem xL_tenEqE2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    tenStrandBraidCompatE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ =
      (rebr (tenWordAfterE1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tpE1End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (xL_tenEqE2_br1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) ≪≫ xL_tenPiE2 (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀) ≪≫
        (rebr (xL_tpE2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (tenWordAfterE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_br2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) := by
  rw [xL_tenEqE2_g4_aligned]
  unfold xL_tenPiE2 xL_tenPiE2_1 xL_tenPiE2_2
  simp only [Iso.trans_assoc]
  rw [xLal_shift (b' := (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2296 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))), xLal_shift (b' := (Word.comp (pe2216
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2327
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))), xLal_shift (b' := (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      (Word.comp (pe2403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))),
      xLal_shift (b' := (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2425 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2437 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))), xLal_shift (b' := (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2500 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2511 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2491 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀))))), xLal_shift (b' := (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2568 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      (pe2579 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2549 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))), xLal_shift_last]

end

end TwoDualizableData

end Cattrace
