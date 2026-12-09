import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE3_3
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE3Aligned
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiCoreL_TenEqE3`: G4's ten-strand part E3 is the γ₁-frame `rebrConj` chain `xL_tenPiE3` between the bracketing `rebr`s (F5)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:23Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE3`).
One `sorry` (`xL_tenEqE3`); helpers `xL_tenEqE3_`. Profile: rebr + the whisker-nesting / block-split gap (the `XiCoreL_Tmpl<P>Eq` method:
a8b00's `beta_parse` uniform form of G4's cell is a `rebrConj` chain with the same atoms — `tenE3_uniform.txt` in `lean/.sandbox/G3/rightA/xiL/cores/`
— whose whiskers are one `tlW` of the prefix tensor per hexagon and whose interchanges are split by G4's bracketing, against the generator's nested
per-strand `tlW`s and block splits: `rebrConj_tl_tl_assoc` iterated, `icW_shift_inert`, `icW_natural_left/right`, `rebrConj_ctx`, `rebr_eq_cell`).
Taker: an emitter hand (a450e / a8b00 / a9fa's canon-rfl method). CORES_L.md §3.4 F5.

## What it says
`tenStrandBraidCompatE3 Y₁ … Y₁₀ : (tenWordAfterE2 …).eval ≅ (tenWordJ …).eval` (ThreeFoldBraidCompat.TenStrandE3: the split of `s1`, the interchanges and merges forming `β4` and `β3`) equals
`xL_tenPiE3` (XiCoreL_TenPi: the same atoms in G4's order, as `rebrConj` factors over the stations `xL_tpE2End`, `xL_tpEnd` of the generator) at the strands
`X_i := Obj.atom Y_i`, between the `rebr`s that change the bracketing of the end words (the same positioned braidings; the braids proofs are the
named theorems below). Both sides are cells `Π'-after-E3-start → Π'-after-E3-end` in γ₁'s FRAME (`G2a`, `G2b` with the bundle `Zb`, `s1 = ⟦(1 2)▷(5 6)⟧`,
`s2 … s8` on the strand `7`); the strands are generic objects `Y₁ … Y₁₀ : B`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tenEqE3_br1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenWordAfterE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids = (xL_tpE2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids := by
  simp only [tenWordAfterE2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tenEqE3_br2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (xL_tpEnd (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids = (tenWordJ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids := by
  simp only [tenWordJ, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **G4's part E3 is the Word chain** (between the bracketing `rebr`s). -/
theorem xL_tenEqE3 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    tenStrandBraidCompatE3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ =
      (rebr (tenWordAfterE2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tpE2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (xL_tenEqE3_br1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) ≪≫ xL_tenPiE3 (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀) ≪≫
        (rebr (xL_tpEnd (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (tenWordJ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE3_br2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) := by
  rw [xL_tenEqE3_g4_aligned]
  unfold xL_tenPiE3 xL_tenPiE3_1 xL_tenPiE3_2 xL_tenPiE3_3
  simp only [Iso.trans_assoc]
  rw [xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3169 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3172 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe3105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀)))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp
      (pe3212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3222 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe3208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))), xLal_shift (b' := (Word.comp
      (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3237 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
      (Word.comp (pe3247 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3255 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe358 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3104 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀) (Word.comp (Word.comp (pe3285 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3299 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe3281 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))),
      xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3275 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.comp (pe3335 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3345 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe390 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3103 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀)))))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3390 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))), xLal_shift (b' := (Word.comp
      (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
      (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
      (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
      Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.comp (pe3487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3495 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀)) (pe3474 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄
      Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3546 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3529 Y₁ Y₂ Y₃ Y₄
      Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3474 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3584 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3529 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3474 Y₁ Y₂ Y₃ Y₄
      Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))), xLal_shift (b' := (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      (Word.comp (pe3613 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3609 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))), xLal_shift_last]

end

end TwoDualizableData

end Cattrace
