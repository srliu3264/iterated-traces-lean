import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiD2_2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2Aligned
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiCoreL_TenEqD2`: G4's ten-strand part D2 is the γ₁-frame `rebrConj` chain `xL_tenPiD2` between the bracketing `rebr`s (F5)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:23Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2`).
One `sorry` (`xL_tenEqD2`); helpers `xL_tenEqD2_`. Profile: rebr + the whisker-nesting / block-split gap (the `XiCoreL_Tmpl<P>Eq` method:
a8b00's `beta_parse` uniform form of G4's cell is a `rebrConj` chain with the same atoms — `tenD2_uniform.txt` in `lean/.sandbox/G3/rightA/xiL/cores/`
— whose whiskers are one `tlW` of the prefix tensor per hexagon and whose interchanges are split by G4's bracketing, against the generator's nested
per-strand `tlW`s and block splits: `rebrConj_tl_tl_assoc` iterated, `icW_shift_inert`, `icW_natural_left/right`, `rebrConj_ctx`, `rebr_eq_cell`).
Taker: an emitter hand (a450e / a8b00 / a9fa's canon-rfl method). CORES_L.md §3.4 F5.

## What it says
`tenStrandBraidCompatD2 Y₁ … Y₁₀ : (tenWordAfterD1 …).eval ≅ (tenWordAfterD2 …).eval` (ThreeFoldBraidCompat.TenStrandD2: two hexagon merges, the exchange cell at `b_{(2 3 4),9}`, a hexagon splitting, two interchanges, the syllepsis `ν(8,9)`) equals
`xL_tenPiD2` (XiCoreL_TenPi: the same atoms in G4's order, as `rebrConj` factors over the stations `xL_tpD1End`, `xL_tpD2End` of the generator) at the strands
`X_i := Obj.atom Y_i`, between the `rebr`s that change the bracketing of the end words (the same positioned braidings; the braids proofs are the
named theorems below). Both sides are cells `Π'-after-D2-start → Π'-after-D2-end` in γ₁'s FRAME (`G2a`, `G2b` with the bundle `Zb`, `s1 = ⟦(1 2)▷(5 6)⟧`,
`s2 … s8` on the strand `7`); the strands are generic objects `Y₁ … Y₁₀ : B`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tenEqD2_br1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (tenWordAfterD1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids = (xL_tpD1End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids := by
  simp only [tenWordAfterD1, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tenEqD2_br2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    (xL_tpD2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)).braids = (tenWordAfterD2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).braids := by
  simp only [tenWordAfterD2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **G4's part D2 is the Word chain** (between the bracketing `rebr`s). -/
theorem xL_tenEqD2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) :
    tenStrandBraidCompatD2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ =
      (rebr (tenWordAfterD1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tpD1End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (xL_tenEqD2_br1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) ≪≫ xL_tenPiD2 (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀) ≪≫
        (rebr (xL_tpD2End (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀)) (tenWordAfterD2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_br2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) : _ ≅ _) := by
  rw [xL_tenEqD2_g4_aligned]
  unfold xL_tenPiD2 xL_tenPiD2_1 xL_tenPiD2_2
  simp only [Iso.trans_assoc]
  rw [xLal_shift (b' := (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2307 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
      Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))), xLal_shift (b' := (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp
      (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2347 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂
      Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))), xLal_shift (b' := (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
      (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
      (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2413 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2414 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))), xLal_shift (b' := (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
      Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.comp (pd2493 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2506 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀)) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2483 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))), xLal_shift (b' := (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2520 Y₁ Y₂ Y₃ Y₄ Y₅
      Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2558 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2570 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2483 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
      Y₁₀)))))), xLal_shift (b' := (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2520 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2586 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2611 Y₁
      Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2470 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2414 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))), xLal_shift_last]

end

end TwoDualizableData

end Cattrace
