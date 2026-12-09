import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW8

/-! # `XiCoreL_S1Transport.ShapeW9`: the W shape, piece A — the idle rest, and the brick against the statement's right-hand side

HELPER MODULE (G1 worker, W hand, 2026-10-30; prefix `xcLS1_tw_`). The statement carries an idle 1-cell `e` on the rest with `ι : e ≅ U_T`;
its right-hand side at `(e, ι)` equals its right-hand side at `(U_T, refl)`: 𝕋 and 𝔼 at `e` are the conjugates of those at `U_T` by the
inserted cells (`xcLS1_tw_𝕋_conj`, `xcLS1_tw_𝔼_conj`, ShapeW4), the pasting of conjugates is a conjugate (`xcLS1_tw_squarePaste_conj`), the
two sink forms carry the same cells (`xcLS1_tw_sinkBr_cocycle`, `xcLS1_tw_sinkD2_cocycle`, the nested constraints split), and everything
cancels after one whisker exchange (`xcLS1_tw_inner_conj`). With `xcLS1_tw_main₀` (ShapeW8) this gives `xcLS1_tw_main`: G4's brick equals the
statement's right-hand side on the explicit 1-cells, for every `e`, `ι`; `ShapeW_stmt` is this by `exact` (the statement writes the same
cells on the `Word.eval`s). No `sorry`; footprint: standard axioms, the bookkeeping node (`rebr`), `xcLS1_tw_B7_sq`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Cancellation of an inverse pair under a left whisker and over a right whisker. -/
theorem xcLS1_tw_wlwr'_inv_hom_assoc {a b c d : B} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') (k : c ⟶ d) {z : a ⟶ d}
    (m : f ≫ h' ≫ k ⟶ z) : f ◁ (η.inv ▷ k) ≫ f ◁ (η.hom ▷ k) ≫ m = m := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

section Idle
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (e : T.eval ⟶ T.eval)

/-- The statement's 𝕋 at the idle rest `e`, on the explicit 1-cells. -/
def xcLS1_tw_𝕋exE :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (F ⊗ₘ (𝟙 W ⊗ₘ e)))) ≫ xcLS1_tw_tplIEx Z₁ Z₂ W T ≅
      xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T ≫ (F ⊗ₘ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) e)))
    (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ e)))
    (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) e))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) e))
    (compNat (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
      (compNat (assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
        (whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e)))))

theorem xcLS1_tw_𝕋exE_eq : xcLS1_tW𝕋 Z₁ Z₂ W F e = xcLS1_tw_𝕋exE y₁ y₂ Z₁ Z₂ W T F e := rfl

/-- The statement's 𝔼 at the idle rest `e`, on the explicit 1-cells. -/
def xcLS1_tw_𝔼exE :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ e)) ≫ lunit (W ⊗ T.eval)))) ≫ xcLS1_tw_tplEEx Z₁ Z₂ W T ≅
      xcLS1_tw_tplIEx Z₁ Z₂ W T ≫
        ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))) ≫ lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)))) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
      (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) e) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) e).symm)))
    (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ e)))
    (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) e))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W)) e))
    (compNat (assocNat ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
      (compNat
        (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e) ≪≫
          whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T.eval)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)) _ ≪≫ α_ _ _ _)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e))) _ ≪≫
          α_ _ _ _)))

theorem xcLS1_tw_𝔼exE_eq : xcLS1_tW𝔼 Z₁ Z₂ W e = xcLS1_tw_𝔼exE Z₁ Z₂ W T e := rfl

/-- The statement's inner block at the idle rest `e` with `ι : e ≅ U_T`: the end sink form, the transport-and-erase square inverted, the start
sink form, the fired bookkeeping (on the explicit 1-cells). -/
def xcLS1_tw_innerEx (ι : e ≅ 𝟙 T.eval) :
    xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T ≫ xcLS1_tw_Send F Z₁ Z₂ W T ≅ xcLS1_tw_Ssrc F Z₁ Z₂ W T ≫ xcLS1_tw_cr'Ex Z₁ Z₂ W T :=
  whiskerLeftIso (xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T)
      (xcLS1_tSinkBr F (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e))) (xcLS1_tιCons W (xcLS1_tιCons Z₁ (xcLS1_tιCons Z₂ ι)))).symm ≪≫
    (squarePaste (xcLS1_tw_𝕋exE y₁ y₂ Z₁ Z₂ W T F e) (xcLS1_tw_𝔼exE Z₁ Z₂ W T e)).symm ≪≫
    whiskerRightIso (xcLS1_tSinkD2 Z₁ Z₂ F (𝟙 W ⊗ₘ e) (xcLS1_tιCons W ι)) (xcLS1_tw_tplEEx Z₁ Z₂ W T) ≪≫
    whiskerLeftIso (xcLS1_tw_Ssrc F Z₁ Z₂ W T) (xcLS1_tw_R₂ Z₁ Z₂ W T)

/-- **The inner block does not depend on the idle rest**: at `(e, ι)` it is the inner block at `(U_T, refl)`. -/
theorem xcLS1_tw_inner_conj (ι : e ≅ 𝟙 T.eval) :
    xcLS1_tw_innerEx y₁ y₂ Z₁ Z₂ W T F e ι = xcLS1_tw_innerEx y₁ y₂ Z₁ Z₂ W T F (𝟙 T.eval) (Iso.refl _) := by
  unfold xcLS1_tw_innerEx xcLS1_tw_𝕋exE xcLS1_tw_𝔼exE
  rw [xcLS1_tw_𝕋_conj F Z₁ Z₂ W ι, xcLS1_tw_𝔼_conj Z₁ Z₂ W ι, xcLS1_tw_squarePaste_conj, xcLS1_tw_ι₃_split,
    xcLS1_tw_sinkBr_cocycle, xcLS1_tw_ι₁_split W ι, xcLS1_tw_sinkD2_cocycle]
  simp only [tlIso_eq_tlWhisk]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [xcLS1_t_wrwr_inv_hom_assoc, xcLS1_t_wlwr_inv_hom_assoc]
  slice_lhs 3 4 => rw [← whiskerLeft_comp, ← whisker_exchange, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [xcLS1_t_wlwlwr_inv_hom_assoc, xcLS1_tw_wlwr'_inv_hom_assoc]

/-- **G4's W brick is the statement's right-hand side**, on the explicit 1-cells, for every idle rest `e` with `ι : e ≅ U_T`
(`xcLS1_tw_inner_conj` then `xcLS1_tw_main₀`). -/
theorem xcLS1_tw_main (ι : e ≅ 𝟙 T.eval) :
    sinkAcrossWg F Z₁ Z₂ W T.eval =
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tw_R₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_Send F Z₁ Z₂ W T) ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval))) (xcLS1_tw_innerEx y₁ y₂ Z₁ Z₂ W T F e ι) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tw_M₀ex y₁ y₂ Z₁ Z₂ W T F) (xcLS1_tw_cr'Ex Z₁ Z₂ W T) := by
  rw [xcLS1_tw_inner_conj]
  unfold sinkAcrossWg
  rw [xcLS1_tw_main₀ y₁ y₂ Z₁ Z₂ W T F, Iso.symm_symm_eq]
  rfl

end Idle

end
end TwoDualizableData
end Cattrace
