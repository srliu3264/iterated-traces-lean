import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Paper.PairSwapWordEquationCastsB
import Cattrace.Paper.PairSwapCastWordAlgebra

/-! # `Cattrace.Paper.ThreeBlockOpeningsLetters`: the generating atoms of the (O) S7 goal as interchanger letters (G2 lower hand)

For the S7 sorting of `lem_shadow_three_block_openings_agree_lower` (`Cattrace.ShadowDatum.shadowThreeBlockOpeningsAgree_S7`,
`threeblock_s7/PLAN.md`): every atom of the goal that is not a cast is, up to casts, one interchanger letter
`(interchanger f g).hom/.inv` in a whiskering frame (`CastWord₁ atom letter`, the cast-word predicates of
`Cattrace.Paper.PairSwapCastWordAlgebra`). Under the quasistrict ruling:
* `unitBlockMerge f g = Σ_{f,g}⁻¹` (`pswB_unitBlockMerge_eq`, the merge `blockUnitMerge` a cast);
* `blockInterchange f g = Σ_{f,g}⁻¹` (`blockInterchange_eq_interchanger_symm`);
* `compTensorRightId f g h = (g ⊗ U_X) ◁ Σ_{h,f}⁻¹`, `tensorIdCompLeft f g h = Σ_{f,g}⁻¹ ▷ (U_{X'} ⊗ h)` (G4's T6/T7
  `compTensorRightId_hom_eq`, `tensorIdCompLeft_hom_eq`);
* the box cells `k3`, `k10` (`ShadowRearrangement`) and `w10` (`ShadowThreeBlockOpeningCells`), `(blockInterchange f g) ⊗ U_Z` between
  two `tensorRightComp` casts, are `Σ_{f,g}⁻¹ ⊗ U_Z` (`*_castWord₁_map₂`) and, conjugated by `a•_{X,Y,Z} ◁ − ▷ a_{X',Y',Z}`,
  `Σ_{f, g ⊗ U_Z}⁻¹` (`*_castWord₁`, G1's (D-i) `interchanger_tensorHom_id_assoc_conj` inverted: `dOneInv_castWord₁`).
The `.inv` twins are the same letters with `.hom`. Nothing here is a cell-level row (`isCast_*`, `*_hom_eqToHom`, `*_eq_sigma`: a4ed's
dictionary); strictness per section by `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `unitBlockMerge f g` is the letter `Σ_{f,g}⁻¹` (its `blockUnitMerge` half is a cast). -/
theorem unitBlockMerge_castWord₁ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    CastWord₁ (unitBlockMerge f g).hom (interchanger f g).inv := by
  rw [pswB_unitBlockMerge_eq]
  exact ⟨rfl, (isCast_blockUnitMerge f g).choose, by
    simp only [Iso.trans_hom, Iso.symm_hom, eqToHom_refl, Category.id_comp, IsCast.eq_eqToHom (isCast_blockUnitMerge f g)]⟩

/-- `(unitBlockMerge f g)⁻¹` is the letter `Σ_{f,g}`. -/
theorem unitBlockMerge_inv_castWord₁ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    CastWord₁ (unitBlockMerge f g).inv (interchanger f g).hom :=
  CastWord₁.inv_of_hom (e₁ := (interchanger f g).symm) (unitBlockMerge_castWord₁ f g)

/-- `blockInterchange f g` is the letter `Σ_{f,g}⁻¹`. -/
theorem blockInterchange_castWord₁ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    CastWord₁ (blockInterchange f g).hom (interchanger f g).inv :=
  CastWord₁.of_eq (p := rfl) (q := rfl) (by rw [blockInterchange_hom_eq_interchanger_inv]; simp)

/-- `(blockInterchange f g)⁻¹` is the letter `Σ_{f,g}`. -/
theorem blockInterchange_inv_castWord₁ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    CastWord₁ (blockInterchange f g).inv (interchanger f g).hom :=
  CastWord₁.of_eq (p := rfl) (q := rfl) (by rw [blockInterchange_eq_interchanger_symm]; simp)

/-- T7 as a letter: `compTensorRightId f g h` is `Σ_{h,f}⁻¹` whiskered on the left by `g ⊗ U_X`. -/
theorem compTensorRightId_castWord₁ {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    CastWord₁ (compTensorRightId f g h).hom ((g ⊗ₘ 𝟙 X) ◁ (interchanger h f).inv) :=
  CastWord₁.of_eq (p := compTensorRightId_src_eq f g h) (q := compTensorRightId_tgt_eq f g h)
    (by rw [compTensorRightId_hom_eq, blockInterchange_hom_eq_interchanger_inv])

/-- T7 inverted: `(compTensorRightId f g h)⁻¹` is `(g ⊗ U_X) ◁ Σ_{h,f}`. -/
theorem compTensorRightId_inv_castWord₁ {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    CastWord₁ (compTensorRightId f g h).inv ((g ⊗ₘ 𝟙 X) ◁ (interchanger h f).hom) := by
  have := CastWord₁.inv_of_hom (e₁ := whiskerLeftIso (g ⊗ₘ 𝟙 X) (interchanger h f).symm) (compTensorRightId_castWord₁ f g h)
  simpa only [whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv] using this

/-- T6 as a letter: `tensorIdCompLeft f g h` is `Σ_{f,g}⁻¹` whiskered on the right by `U_{X'} ⊗ h`. -/
theorem tensorIdCompLeft_castWord₁ {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    CastWord₁ (tensorIdCompLeft f g h).hom ((interchanger f g).inv ▷ (𝟙 X' ⊗ₘ h)) :=
  CastWord₁.of_eq (p := tensorIdCompLeft_src_eq f g h) (q := tensorIdCompLeft_tgt_eq f g h)
    (by rw [tensorIdCompLeft_hom_eq, blockInterchange_hom_eq_interchanger_inv])

/-- T6 inverted: `(tensorIdCompLeft f g h)⁻¹` is `Σ_{f,g} ▷ (U_{X'} ⊗ h)`. -/
theorem tensorIdCompLeft_inv_castWord₁ {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    CastWord₁ (tensorIdCompLeft f g h).inv ((interchanger f g).hom ▷ (𝟙 X' ⊗ₘ h)) := by
  have := CastWord₁.inv_of_hom (e₁ := whiskerRightIso (interchanger f g).symm (𝟙 X' ⊗ₘ h)) (tensorIdCompLeft_castWord₁ f g h)
  simpa only [whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv] using this

/-- (D-i) inverted, as a letter: `Σ_{f,k}⁻¹ ⊗ U_Z` conjugated by `a•_{X,Y,Z} ◁ − ▷ a_{X',Y',Z}` is `Σ_{f, k ⊗ U_Z}⁻¹`. -/
theorem dOneInv_castWord₁ {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    CastWord₁ ((assocInv X Y Z ◁ (tensorFun B).map₂ ((interchanger f k).inv ×ₘ 𝟙 (𝟙 Z))) ▷ assoc X' Y' Z)
      (interchanger f (k ⊗ₘ 𝟙 Z)).inv := by
  have h : CastWord₁ (whiskerRightIso (whiskerLeftIso (assocInv X Y Z)
      ((tensorFun B).map₂Iso (Iso.prod (interchanger f k) (Iso.refl (𝟙 Z))))) (assoc X' Y' Z)).hom
      (interchanger f (k ⊗ₘ 𝟙 Z)).hom :=
    ⟨interchanger_tensorHom_id_src_eq_assoc f k Z, (interchanger_tensorHom_id_tgt_eq_assoc f k Z).symm, by
      simp only [whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom]
      exact interchanger_tensorHom_id_assoc_conj f k Z⟩
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod, Iso.refl_inv] using
    CastWord₁.inv_of_hom h

/-- (D-i) as a letter: `Σ_{f,k} ⊗ U_Z` conjugated by `a•_{X,Y,Z} ◁ − ▷ a_{X',Y',Z}` is `Σ_{f, k ⊗ U_Z}`. -/
theorem dOne_castWord₁ {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    CastWord₁ ((assocInv X Y Z ◁ (tensorFun B).map₂ ((interchanger f k).hom ×ₘ 𝟙 (𝟙 Z))) ▷ assoc X' Y' Z)
      (interchanger f (k ⊗ₘ 𝟙 Z)).hom :=
  ⟨interchanger_tensorHom_id_src_eq_assoc f k Z, (interchanger_tensorHom_id_tgt_eq_assoc f k Z).symm,
    interchanger_tensorHom_id_assoc_conj f k Z⟩

end Generic

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section BoxCells
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S X Y Z : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- (k2b) `k3` is `Σ_{C'_S, M}⁻¹ ⊗ U_{R'}` (the two `tensorRightComp` are casts). -/
theorem k3_castWord₁_map₂ (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) :
    CastWord₁ (dR.k3 dS M).hom ((tensorFun B).map₂ ((interchanger dS.coev M).inv ×ₘ 𝟙 (𝟙 dR.dual))) := by
  refine ⟨(isCast_tensorRightComp _ _ _).choose, (IsCastIso.inv (isCast_tensorRightComp _ _ _)).choose, ?_⟩
  unfold ShadowDatum.k3
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom, blockInterchange_hom_eq_interchanger_inv,
    IsCast.eq_eqToHom (isCast_tensorRightComp _ _ _), IsCast.eq_eqToHom (IsCastIso.inv (isCast_tensorRightComp _ _ _))]

/-- (k2b) `k3`, conjugated by `a•_{I,R,R'} ◁ − ▷ a_{S⊗S',S,R'}`, is the letter `Σ_{C'_S, M ⊗ U_{R'}}⁻¹`. -/
theorem k3_castWord₁ (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) :
    CastWord₁ ((assocInv (unitObj B) R dR.dual ◁ (dR.k3 dS M).hom) ▷ assoc (S ⊗ dS.dual) S dR.dual)
      (interchanger dS.coev (M ⊗ₘ 𝟙 dR.dual)).inv :=
  (((k3_castWord₁_map₂ dR dS M).whiskerLeft _).whiskerRight _).trans (dOneInv_castWord₁ dS.coev M dR.dual)

/-- (k3) `k10` is `Σ_{N, E'_S}⁻¹ ⊗ U_{R'}`. -/
theorem k10_castWord₁_map₂ (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    CastWord₁ (dR.k10 dS N).hom ((tensorFun B).map₂ ((interchanger N dS.ev).inv ×ₘ 𝟙 (𝟙 dR.dual))) := by
  refine ⟨(isCast_tensorRightComp _ _ _).choose, (IsCastIso.inv (isCast_tensorRightComp _ _ _)).choose, ?_⟩
  unfold ShadowDatum.k10
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom, blockInterchange_hom_eq_interchanger_inv,
    IsCast.eq_eqToHom (isCast_tensorRightComp _ _ _), IsCast.eq_eqToHom (IsCastIso.inv (isCast_tensorRightComp _ _ _))]

/-- (k3) `k10`, conjugated by `a•_{S,S'⊗S,R'} ◁ − ▷ a_{R,I,R'}`, is the letter `Σ_{N, E'_S ⊗ U_{R'}}⁻¹`. -/
theorem k10_castWord₁ (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    CastWord₁ ((assocInv S (dS.dual ⊗ S) dR.dual ◁ (dR.k10 dS N).hom) ▷ assoc R (unitObj B) dR.dual)
      (interchanger N (dS.ev ⊗ₘ 𝟙 dR.dual)).inv :=
  (((k10_castWord₁_map₂ dR dS N).whiskerLeft _).whiskerRight _).trans (dOneInv_castWord₁ N dS.ev dR.dual)

/-- (w3) `w10` is `Σ_{N, E'_Y}⁻¹ ⊗ U_{X'}`. -/
theorem w10_castWord₁_map₂ (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    CastWord₁ (dX.w10 dY N).hom ((tensorFun B).map₂ ((interchanger N dY.ev).inv ×ₘ 𝟙 (𝟙 dX.dual))) := by
  refine ⟨(isCast_tensorRightComp _ _ _).choose, (IsCastIso.inv (isCast_tensorRightComp _ _ _)).choose, ?_⟩
  unfold ShadowDatum.w10
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom, blockInterchange_hom_eq_interchanger_inv,
    IsCast.eq_eqToHom (isCast_tensorRightComp _ _ _), IsCast.eq_eqToHom (IsCastIso.inv (isCast_tensorRightComp _ _ _))]

/-- (w3) `w10`, conjugated by `a•_{Y,Y'⊗Y,X'} ◁ − ▷ a_{Z,I,X'}`, is the letter `Σ_{N, E'_Y ⊗ U_{X'}}⁻¹`. -/
theorem w10_castWord₁ (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    CastWord₁ ((assocInv Y (dY.dual ⊗ Y) dX.dual ◁ (dX.w10 dY N).hom) ▷ assoc Z (unitObj B) dX.dual)
      (interchanger N (dY.ev ⊗ₘ 𝟙 dX.dual)).inv :=
  (((w10_castWord₁_map₂ dX dY N).whiskerLeft _).whiskerRight _).trans (dOneInv_castWord₁ N dY.ev dX.dual)

end BoxCells

end ShadowDatum

end Cattrace
