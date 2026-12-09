import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiB_1
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqBAligned
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiCoreL_TenEqB`: G4's ten-strand part B is the γ₁-frame `rebrConj` chain `xL_tenPiB` between the bracketing `rebr`s (F5)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:23Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqB`).
One `sorry` (`xL_tenEqB`); helpers `xL_tenEqB_`. Profile: rebr + the whisker-nesting / block-split gap (the `XiCoreL_Tmpl<P>Eq` method:
a8b00's `beta_parse` uniform form of G4's cell is a `rebrConj` chain with the same atoms — `tenB_uniform.txt` in `lean/.sandbox/G3/rightA/xiL/cores/`
— whose whiskers are one `tlW` of the prefix tensor per hexagon and whose interchanges are split by G4's bracketing, against the generator's nested
per-strand `tlW`s and block splits: `rebrConj_tl_tl_assoc` iterated, `icW_shift_inert`, `icW_natural_left/right`, `rebrConj_ctx`, `rebr_eq_cell`).
Taker: an emitter hand (a450e / a8b00 / a9fa's canon-rfl method). CORES_L.md §3.4 F5.

## What it says
`tenStrandBraidCompatB Y₁ … Y₁₀ : (tenWordAfterA …).eval ≅ (tenWordAfterB …).eval` (ThreeFoldBraidCompat.TenStrandB: the hexagon `S` at `(2 3) ▷ 7`, the syllepsis `ν(7,3)`) equals
`xL_tenPiB` (XiCoreL_TenPi: the same atoms in G4's order, as `rebrConj` factors over the stations `xcLA_W8`, `xL_tpBEnd` of the generator) at the strands
`X_i := Obj.atom Y_i`, between the `rebr`s that change the bracketing of the end words (the same positioned braidings; the braids proofs are the
named theorems below). Both sides are cells `Π'-after-B-start → Π'-after-B-end` in γ₁'s FRAME (`G2a`, `G2b` with the bundle `Zb`, `s1 = ⟦(1 2)▷(5 6)⟧`,
`s2 … s8` on the strand `7`); the strands are generic objects `Y₁ … Y₁₀ : B`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tenEqB_br1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenWordAfterA Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids = (xcLA_W8 (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids := by
  simp only [tenWordAfterA, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tenEqB_br2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (xL_tpBEnd (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids = (tenWordAfterB Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids := by
  simp only [tenWordAfterB, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **G4's part B is the Word chain** (between the bracketing `rebr`s). -/
theorem xL_tenEqB (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    tenStrandBraidCompatB Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ =
      (rebr (tenWordAfterA Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xcLA_W8 (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (xL_tenEqB_br1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) ≪≫ xL_tenPiB (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀) ≪≫
        (rebr (xL_tpBEnd (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (tenWordAfterB Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqB_br2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) := by
  rw [xL_tenEqB_g4_aligned]
  unfold xL_tenPiB xL_tenPiB_1
  simp only [Iso.trans_assoc]
  rw [xLal_shift (b' := (Word.comp (pb210 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pb180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pb189 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
      Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pb173 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pb147 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pb248 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
      Y₈ Y₉ Y₁₀) (Word.comp (pb245 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pb119 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))), xLal_shift_last]

end

end TwoDualizableData

end Cattrace
