import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvNat6

/-!
# The Boxes identity (H-C), part 7: the slot conversion is natural in the carried block (packaged)

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). (C1) `convSlotGen_cube` with the conversion and the carried
closing's passage as single cells: `convSlotGen_cube_cells` with the cells folded back (`convSlotGen`, `slotToCarriedGen`,
`prefixRegroupNoF`, `closingPass` and the four packaged cells unfolded on both sides).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')
variable (P S S' R' : B) (eS : S' ⊗ S ⟶ unitObj B)

set_option maxHeartbeats 3200000 in
/-- **(C1) The slot conversion is natural in the carried block**: `convSlotGen eS Bx R'`, then `u` passing the carried closing
(`closingPass`), `a•_{Bx,P,S'} ⊗ U_{Bz}` (`k6Gen` lifted) and `a•_{Bx,By,Bz}` (`k6Gen`), equals `u` passing `a•_{Bx,P,R'}` (`k6Gen`) and the
two slot letters (`blockInterchange`), then `convSlotGen eS Bx' R'`. -/
theorem convSlotGen_cube :
    𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (convSlotGen eS Bx R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (u ⊗ₘ 𝟙 P) R').hom)) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (carriedCloseGen eS (Bx' ⊗ P) R')) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (Bx' ⊗ P) R') ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (Bx' ⊗ P) R') =
    𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ◁ ((k6Gen u P R').hom)) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((blockInterchange u (blockCloseGen eS P ⊗ₘ 𝟙 R')).hom ▷ (assocInv Bx' P R')) ⊗≫
      (blockInterchange u (assocInv (P ⊗ S') S R')).hom ▷ ((𝟙 Bx' ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx' P R') ⊗≫
      (u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ◁ ((convSlotGen eS Bx' R').hom) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (Bx' ⊗ P) R') := by
  have h := convSlotGen_cube_cells (u := u) (P := P) (S := S) (S' := S') (R' := R') (eS := eS)
  simp only [pentLiftCell, k16LiftCell, rtuLiftCell, auLiftCell, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  simp only [convSlotGen, slotToCarriedGen, prefixRegroupNoF, closingPass, closePass3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

end Cattrace.MonoidalBicategory
