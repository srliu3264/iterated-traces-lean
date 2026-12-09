import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE1_2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1Aligned
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiCoreL_TenEqE1`: G4's ten-strand part E1 is the γ₁-frame `rebrConj` chain `xL_tenPiE1` between the bracketing `rebr`s (F5)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:23Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1`).
One `sorry` (`xL_tenEqE1`); helpers `xL_tenEqE1_`. Profile: rebr + the whisker-nesting / block-split gap (the `XiCoreL_Tmpl<P>Eq` method:
a8b00's `beta_parse` uniform form of G4's cell is a `rebrConj` chain with the same atoms — `tenE1_uniform.txt` in `lean/.sandbox/G3/rightA/xiL/cores/`
— whose whiskers are one `tlW` of the prefix tensor per hexagon and whose interchanges are split by G4's bracketing, against the generator's nested
per-strand `tlW`s and block splits: `rebrConj_tl_tl_assoc` iterated, `icW_shift_inert`, `icW_natural_left/right`, `rebrConj_ctx`, `rebr_eq_cell`).
Taker: an emitter hand (a450e / a8b00 / a9fa's canon-rfl method). CORES_L.md §3.4 F5.

## What it says
`tenStrandBraidCompatE1 Y₁ … Y₁₀ : (tenWordAfterD2 …).eval ≅ (tenWordAfterE1 …).eval` (ThreeFoldBraidCompat.TenStrandE1: three hexagon splittings, a merge, two interchanges and the merge into `β1`) equals
`xL_tenPiE1` (XiCoreL_TenPi: the same atoms in G4's order, as `rebrConj` factors over the stations `xL_tpD2End`, `xL_tpE1End` of the generator) at the strands
`X_i := Obj.atom Y_i`, between the `rebr`s that change the bracketing of the end words (the same positioned braidings; the braids proofs are the
named theorems below). Both sides are cells `Π'-after-E1-start → Π'-after-E1-end` in γ₁'s FRAME (`G2a`, `G2b` with the bundle `Zb`, `s1 = ⟦(1 2)▷(5 6)⟧`,
`s2 … s8` on the strand `7`); the strands are generic objects `Y₁ … Y₁₀ : B`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tenEqE1_br1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenWordAfterD2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids = (xL_tpD2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids := by
  simp only [tenWordAfterD2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tenEqE1_br2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (xL_tpE1End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids = (tenWordAfterE1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids := by
  simp only [tenWordAfterE1, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **G4's part E1 is the Word chain** (between the bracketing `rebr`s). -/
theorem xL_tenEqE1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    tenStrandBraidCompatE1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ =
      (rebr (tenWordAfterD2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tpD2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (xL_tenEqE1_br1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) ≪≫ xL_tenPiE1 (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀) ≪≫
        (rebr (xL_tpE1End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (tenWordAfterE1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_br2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) := by
  rw [xL_tenEqE1_g4_aligned]
  unfold xL_tenPiE1 xL_tenPiE1_1 xL_tenPiE1_2
  simp only [Iso.trans_assoc]
  rw [xLal_shift (b' := (Word.comp (pe1179 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe1149 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1158 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1131 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1225 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1118 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))), xLal_shift (b' := (Word.comp (pe1179
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe1149 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1142
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1131 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1225
      Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1255 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1276 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe171 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1117 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))), xLal_shift (b' := (Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀) (pe1360 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1336 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))), xLal_shift
      (b' := (Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
      Y₉ Y₁₀) (Word.comp (Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀))))), xLal_shift (b' := (Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.comp
      (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1445 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀))))), xLal_shift (b' := (Word.comp (Word.comp (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1504 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1478 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))), xLal_shift_last]

end

end TwoDualizableData

end Cattrace
