import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambda
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The cells of `κ` against a SOURCE passenger: the generic facts (no datum)

Proved, no `sorry` (proved by SHEAF G4 hand PS2, 2026-12-02); typed over and bound to `MonoidalBicategoryWeak`. For a passenger
letter that comes from the LEFT (`f` first, the box `g` second). Everything here is a landed lemma with the merges of the passenger
named, or a consequence of landed lemmas; no datum, no triangle 2-cell.

* `passMerge₃ Z f g W`, `passMerge₉ Z f g W`: the passenger letter joins the box letter under `(U_Z ⊗ −) ⊗ U_W` / `U_Z ⊗ (− ⊗ U_W)`;
* `k2Gen_comp_pass`, `k3Gen_comp_pass`, `k8Gen_comp_pass`: the landed `k2Gen_comp_hom`, `k3Gen_comp_hom`, `k8Gen_comp_hom` with the
  merges named (the hypotheses of `Passenger.passHead_move_assoc`, `Passenger.passHead_absorb_assoc`);
* `unitBlockMerge_pass_merge`: `unitBlockMerge f k` at `τ : g₁ ⊙ g₂ ≅ k`, the passenger letter `g₁` first (the hypothesis of
  `Passenger.passHead_merge`) — the landed `unitBlockMerge_comp_right` and `unitBlockMerge_natural_right`;
* `tensorRightComp_head_assoc`: the associativity of the tensorator of `− ⊗ U_W` with the FIRST letter split off — the landed
  `tensorRightComp_comp_assoc`, inverted;
* `lunitInvTensor_crossNat`: `lunitInvTensor − W` is natural for the passenger — the landed `lunitInvTensor_natural_left`, with the
  crossing of `L• ⊙ a•` written as `Passenger.crossPaste`.

(The fact on `unitBlockMerge f (g ⊙ h)` with the passenger letter `h` crossing `f ⊗ U` — the hypothesis of
`Passenger.leftRoute_merge` — is the landed `unitBlockMerge_comp_right_interchange`; it is cited where it is used, not restated.)

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The passenger letter `(U_Z ⊗ f) ⊗ U_W` joins the box letter `(U_Z ⊗ g) ⊗ U_W` from the left. -/
def passMerge₃ (Z : B) {X Y V : B} (f : X ⟶ Y) (g : Y ⟶ V) (W : B) :
    ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 W) ≅ (𝟙 Z ⊗ₘ (f ≫ g)) ⊗ₘ 𝟙 W :=
  tensorRightComp (𝟙 Z ⊗ₘ f) (𝟙 Z ⊗ₘ g) W ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp Z f g) (Iso.refl (𝟙 W)))

/-- The passenger letter `U_Z ⊗ (f ⊗ U_W)` joins the box letter `U_Z ⊗ (g ⊗ U_W)` from the left. -/
def passMerge₉ (Z : B) {X Y V : B} (f : X ⟶ Y) (g : Y ⟶ V) (W : B) :
    (𝟙 Z ⊗ₘ (f ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 W)) ≅ 𝟙 Z ⊗ₘ ((f ≫ g) ⊗ₘ 𝟙 W) :=
  tensorLeftComp Z (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) (tensorRightComp f g W))

/-- `k2Gen` at the box with its passenger: the landed `k2Gen_comp_hom`, the merge named. -/
theorem k2Gen_comp_pass (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k2Gen W (f ≫ g)).hom =
      (tensorRightComp f g W).inv ▷ (lunitInv Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 W) ◁ (k2Gen W g).hom ≫ (α_ _ _ _).inv ≫
        (k2Gen W f).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (lunitInv X ⊗ₘ 𝟙 W) ◁ (passMerge₃ (unitObj B) f g W).hom := by
  have h := k2Gen_comp_hom W f g
  simp only [passMerge₃, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

/-- `k3Gen` at the box with its passenger: the landed `k3Gen_comp_hom`, the merges named. -/
theorem k3Gen_comp_pass {A A' X Y Z : B} (C : unitObj B ⟶ A ⊗ A') (f : X ⟶ Y) (g : Y ⟶ Z) (W : B) :
    (k3Gen C (f ≫ g) W).hom =
      (passMerge₃ (unitObj B) f g W).inv ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ◁ (k3Gen C g W).hom ≫ (α_ _ _ _).inv ≫
        (k3Gen C f W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ (passMerge₃ (A ⊗ A') f g W).hom := by
  have h := k3Gen_comp_hom C f g W
  simp only [passMerge₃, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  exact h

/-- `k8Gen` at the box with its passenger: the landed `k8Gen_comp_hom`, the merges named. -/
theorem k8Gen_comp_pass (Z : B) {X Y V : B} (f : X ⟶ Y) (g : Y ⟶ V) (W : B) :
    (k8Gen Z (f ≫ g) W).hom =
      assocInv Z X W ◁ (passMerge₃ Z f g W).inv ≫ (α_ _ _ _).inv ≫ (k8Gen Z f W).hom ▷ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (𝟙 Z ⊗ₘ (f ⊗ₘ 𝟙 W)) ◁ (k8Gen Z g W).hom ≫ (α_ _ _ _).inv ≫ (passMerge₉ Z f g W).hom ▷ assocInv Z V W := by
  have h := k8Gen_comp_hom Z f g W
  simp only [passMerge₃, passMerge₉, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  exact h

/-- **`unitBlockMerge f k` at `τ : g₁ ⊙ g₂ ≅ k`, the passenger letter `g₁` first**: the merge of `U ⊗ g₁` with `U ⊗ g₂` followed by
`unitBlockMerge f k` is `unitBlockMerge f g₂` followed by the merge `tensorIdCompLeft f g₁ g₂` (then `τ`). -/
theorem unitBlockMerge_pass_merge {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') {k : Y ⟶ Y'}
    (τ : g₁ ≫ g₂ ≅ k) :
    (tensorLeftComp X g₁ g₂ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) τ)).hom ▷ (f ⊗ₘ 𝟙 Y') ≫
        (unitBlockMerge f k).hom =
      (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g₁) ◁ (unitBlockMerge f g₂).hom ≫
        (tensorIdCompLeft f g₁ g₂ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).hom := by
  have hc := unitBlockMerge_comp_right f g₁ g₂
  have hn := unitBlockMerge_natural_right f τ.hom
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, Category.assoc]
  rw [hn, hc]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]

/-- **The associativity of the tensorator of `− ⊗ U_W`, the first letter split off**: the merge of `u ⊗ U` with `(v ⊙ w) ⊗ U`,
re-bracketed, and split into `(u ⊙ v) ⊗ U` and `w ⊗ U`, is the split of `(v ⊙ w) ⊗ U` followed by the merge of `u ⊗ U` with
`v ⊗ U`. -/
theorem tensorRightComp_head_assoc {X₀ X₁ X₂ X₃ : B} (u : X₀ ⟶ X₁) (v : X₁ ⟶ X₂) (w : X₂ ⟶ X₃) (W : B) :
    (tensorRightComp u (v ≫ w) W).hom ≫ (tensorFun B).map₂ ((α_ u v w).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (u ≫ v) w W).inv =
      (u ⊗ₘ 𝟙 W) ◁ (tensorRightComp v w W).inv ≫ (α_ _ _ _).inv ≫ (tensorRightComp u v W).hom ▷ (w ⊗ₘ 𝟙 W) := by
  have h := tensorRightComp_comp_assoc (W := W) u v w
  have hA : tensorRightComp (u ≫ v) w W ≪≫ (tensorFun B).map₂Iso (Iso.prod (α_ u v w) (Iso.refl (𝟙 W))) =
      whiskerRightIso (tensorRightComp u v W).symm (w ⊗ₘ 𝟙 W) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (u ⊗ₘ 𝟙 W) (tensorRightComp v w W) ≪≫ tensorRightComp u (v ≫ w) W := by
    ext
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.symm_hom]
    exact h
  have hI := congrArg Iso.inv hA
  simp only [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.symm_inv, Category.assoc] at hI
  rw [hI, Iso.hom_inv_id_assoc]

/-- **`lunitInvTensor − W` is natural for the passenger**: the passenger crosses `L•_X ⊗ U_W` (by `k2Gen W z`), then
`lunitInvTensor`, is `lunitInvTensor`, then the passenger crosses `L•_{X⊗W} ⊙ a•_{I,X,W}` (the naturality of `L•` at `z ⊗ U_W`, named
by the landed typed def `DualPair.lunitInvNat`, inverted; then `k8Gen I z W` inverted). The landed `lunitInvTensor_natural_left`. -/
theorem lunitInvTensor_crossNat {X : B} (z : X ⟶ X) (W : B) :
    (k2Gen W z).hom ≫ (lunitInvTensor X W).hom ▷ ((𝟙 (unitObj B) ⊗ₘ z) ⊗ₘ 𝟙 W) =
      (z ⊗ₘ 𝟙 W) ◁ (lunitInvTensor X W).hom ≫
        (Passenger.crossPaste (DualPair.lunitInvNat (z ⊗ₘ 𝟙 W)).symm (k8Gen (unitObj B) z W).symm).hom := by
  simp only [Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom]
  exact lunitInvTensor_natural_left z W

end Cattrace.MonoidalBicategory
