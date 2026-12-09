import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailId1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailId2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailId3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailId4

/-! # `XiCoreL_S1Id_TailId`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). **The identification**: `xcLS1_chainLHS` at the ten atoms is the refined `xcLS1_cellH` chain whiskered by the prefix `P` and the
tail `Q`, between the bookkeeping cells to the stations `xcLS1_WZ`, `xcLS1_WPi` — with the chain written out (`xcLS1_tailId_cS`,
`xcLS1_tail_chainLHS_eq`) and as `xcLS1_tail_cellHs d`, i.e. `xcLS1_cellH d (A ⊗ d.dual)` retyped (`xcLS1_tail_chainLHS_eq'`, through
`xcLS1_tail_subst`). The Tail assembly uses the primed form. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `xcLS1_tail_chainS` with the refined words written out: the four pieces composed. -/
def xcLS1_tailId_cS (d : TwoDualizableData A) : (xcLS1_tailId_HWx_0 d).eval ≅ (xcLS1_tailId_HWx_14 d).eval :=
  xcLS1_tailId_cS_1 d ≪≫ xcLS1_tailId_cS_2 d ≪≫ xcLS1_tailId_cS_3 d ≪≫ xcLS1_tailId_cS_4 d

set_option maxHeartbeats 4000000 in
/-- `xcLS1_tail_chainS` is its written-out form. -/
theorem xcLS1_tailId_cS_eq (d : TwoDualizableData A) : xcLS1_tail_chainS d = xcLS1_tailId_cS d := by
  delta xcLS1_tail_chainS xcLS1_tailId_cS xcLS1_tail_chainS_1 xcLS1_tail_chainS_2 xcLS1_tail_chainS_3 xcLS1_tail_chainS_4
    xcLS1_tailId_cS_1 xcLS1_tailId_cS_2 xcLS1_tailId_cS_3 xcLS1_tailId_cS_4
  dsimp only [xcLS1_tail_S, xcLS1_tail_σ, Word.subst, Word.fill, Obj.subst, Obj.fill]
  rfl

/-- **`xcLS1_chainLHS` is the refined chain, written out, whiskered by the prefix and the tail**, for any prefix `P` and tail `Q`
with the braids of `G2a^Z G2b^Z G1` and of `s8`. -/
theorem xcLS1_tail_chainLHS_eq (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) =
      rebr (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (P.comp ((xcLS1_tailId_HWx_0 d).comp Q)) (xcLS1_tailId_brS_0 d P Q hP hQ).symm ≪≫
        (wlIso P (wrIso (xcLS1_tailId_cS d) Q) ≪≫ rebr (P.comp ((xcLS1_tailId_HWx_14 d).comp Q)) (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_tailId_brS_14 d P Q hP hQ)) := by
  rw [xcLS1_tailId_chainLHS_eq_g]
  delta xcLS1_tailId_cS
  simp only [wrIso_trans, wlIso_trans]
  rw [xcLS1_tailId_piece_1 d P Q hP hQ, xcLS1_tailId_piece_2 d P Q hP hQ, xcLS1_tailId_piece_3 d P Q hP hQ,
    xcLS1_tailId_piece_4 d P Q hP hQ]
  ext
  simp only [Iso.trans_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans, rebr_hom_self, Category.id_comp,
    Category.comp_id]

end

end TwoDualizableData

end Cattrace
