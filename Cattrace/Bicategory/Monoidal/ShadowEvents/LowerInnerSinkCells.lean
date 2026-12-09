import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural

/-!
# The four cells of `κ` that meet the INNER sink are natural in it

SHEAF G4 hand CCL, 2026-12-02. In `κ_{R,S}(M, N)` the sink `E'_S` of the inner datum `dS` enters inside the zigzag box `T_S` and is
carried to the necklace by twenty cells; four of them are not exchanges (`(k19) = unitBlockMerge E'_R E'_S` is the library's
`unitBlockMerge_natural_right`): for `ψ : dS.ev ⟶ e''`

* `(k1)`: the tensorators splitting `(M ⊙ T_S ⊙ N) ⊗ 1` — six uses of the naturality of `tensorRightComp`;
* `(k10)`: the interchange of `N` and `E'_S` under `− ⊗ 1` — `blockInterchange_natural_right` between two tensorators;
* `(k14)`: the pseudonaturality cell of `b` at `(a ⊙ (U_R ⊗ E'_S) ⊙ R_R, U_{R'})` between `tensorRightComp₃` and `tensorLeftComp₃` —
  `braidNat_natural` and the naturality of the two triple tensorators in their middle 1-cell (`braidPassCell_natural_mid`);
* `(k16)`: the naturality of `a` at `(U_{R'}, U_R, E'_S)` and `tensorIdLeft` — `assocNat_natural₃_weak`, `tensorIdLeft_natural_weak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Tensorators

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `tensorRightComp₃ a y r W` is natural in its middle 1-cell `y`. -/
theorem tensorRightComp₃_natural_mid {X₀ X₁ X₂ X₃ : B} (a : X₀ ⟶ X₁) {y y' : X₁ ⟶ X₂} (η : y ⟶ y') (r : X₂ ⟶ X₃)
    (W : B) :
    (a ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (r ⊗ₘ 𝟙 W)) ≫ (tensorRightComp₃ a y' r W).hom =
      (tensorRightComp₃ a y r W).hom ≫ (tensorFun B).map₂ ((a ◁ (η ▷ r)) ×ₘ 𝟙 (𝟙 W)) := by
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, tensorRightComp_natural_left, whiskerLeft_comp_assoc,
    tensorRightComp_natural_right]

/-- `tensorLeftComp₃ W a y r` is natural in its middle 1-cell `y`. -/
theorem tensorLeftComp₃_natural_mid (W : B) {X₀ X₁ X₂ X₃ : B} (a : X₀ ⟶ X₁) {y y' : X₁ ⟶ X₂} (η : y ⟶ y')
    (r : X₂ ⟶ X₃) :
    (𝟙 W ⊗ₘ a) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ r)) ≫ (tensorLeftComp₃ W a y' r).hom =
      (tensorLeftComp₃ W a y r).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ (η ▷ r))) := by
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, DualPair.tensorLeftComp_natural_left, whiskerLeft_comp_assoc,
    DualPair.tensorLeftComp_natural_right]

/-- `(tensorLeftComp₃ W a y r).inv` is natural in its middle 1-cell `y`. -/
theorem tensorLeftComp₃_inv_natural_mid (W : B) {X₀ X₁ X₂ X₃ : B} (a : X₀ ⟶ X₁) {y y' : X₁ ⟶ X₂} (η : y ⟶ y')
    (r : X₂ ⟶ X₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ (η ▷ r))) ≫ (tensorLeftComp₃ W a y' r).inv =
      (tensorLeftComp₃ W a y r).inv ≫ (𝟙 W ⊗ₘ a) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ r)) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorLeftComp₃_natural_mid, Iso.inv_hom_id_assoc]

end Tensorators

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section BraidPass

variable {X₀ X₁ X₂ X₃ : B} (a : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (r : X₂ ⟶ X₃) (W : B)

/-- The shape of `(k14)` for an arbitrary middle 1-cell `y`: three factors `− ⊗ U_W` carried across `b_{−,W}` by the pseudonaturality
cell of `b` at `(a ⊙ y ⊙ r, U_W)`, between the two triple tensorators. -/
def braidPassCell :
    (a ⊗ₘ 𝟙 W) ≫ (y ⊗ₘ 𝟙 W) ≫ (r ⊗ₘ 𝟙 W) ≫ braid X₃ W ≅
      braid X₀ W ≫ (𝟙 W ⊗ₘ a) ≫ (𝟙 W ⊗ₘ y) ≫ (𝟙 W ⊗ₘ r) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp₃ a y r W) (braid X₃ W) ≪⊗≫
    braidNat (a ≫ y ≫ r) (𝟙 W) ≪⊗≫
    whiskerLeftIso (braid X₀ W) (tensorLeftComp₃ W a y r).symm ≪⊗≫
    Iso.refl _

/-- `braidPassCell`, unfolded. -/
theorem braidPassCell_hom :
    (braidPassCell a y r W).hom =
      𝟙 _ ⊗≫ (tensorRightComp₃ a y r W).hom ▷ braid X₃ W ⊗≫ (braidNat (a ≫ y ≫ r) (𝟙 W)).hom ⊗≫
        braid X₀ W ◁ (tensorLeftComp₃ W a y r).inv ⊗≫ 𝟙 _ := rfl

variable {a r W} in
/-- `braidPassCell a y r W` is natural in its middle 1-cell `y`. -/
theorem braidPassCell_natural_mid {y y' : X₁ ⟶ X₂} (η : y ⟶ y') :
    (a ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ ((r ⊗ₘ 𝟙 W) ≫ braid X₃ W)) ≫ (braidPassCell a y' r W).hom =
      (braidPassCell a y r W).hom ≫
        braid X₀ W ◁ ((𝟙 W ⊗ₘ a) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ r))) := by
  have t1 := tensorRightComp₃_natural_mid a η r W
  have t2 := braidNat_natural (a ◁ (η ▷ r)) (𝟙 (𝟙 W))
  have t3 := tensorLeftComp₃_inv_natural_mid W a η r
  rw [braidPassCell_hom, braidPassCell_hom]
  calc (a ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ ((r ⊗ₘ 𝟙 W) ≫ braid X₃ W)) ≫
          (𝟙 _ ⊗≫ (tensorRightComp₃ a y' r W).hom ▷ braid X₃ W ⊗≫ (braidNat (a ≫ y' ≫ r) (𝟙 W)).hom ⊗≫
            braid X₀ W ◁ (tensorLeftComp₃ W a y' r).inv ⊗≫ 𝟙 _)
      = 𝟙 _ ⊗≫ ((a ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (r ⊗ₘ 𝟙 W)) ≫
            (tensorRightComp₃ a y' r W).hom) ▷ braid X₃ W ⊗≫
          (braidNat (a ≫ y' ≫ r) (𝟙 W)).hom ⊗≫ braid X₀ W ◁ (tensorLeftComp₃ W a y' r).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp₃ a y r W).hom ≫ (tensorFun B).map₂ ((a ◁ (η ▷ r)) ×ₘ 𝟙 (𝟙 W))) ▷ braid X₃ W ⊗≫
          (braidNat (a ≫ y' ≫ r) (𝟙 W)).hom ⊗≫ braid X₀ W ◁ (tensorLeftComp₃ W a y' r).inv ⊗≫ 𝟙 _ := by
        rw [t1]
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a y r W).hom ▷ braid X₃ W ⊗≫
          ((tensorFun B).map₂ ((a ◁ (η ▷ r)) ×ₘ 𝟙 (𝟙 W)) ▷ braid X₃ W ≫ (braidNat (a ≫ y' ≫ r) (𝟙 W)).hom) ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a y' r).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a y r W).hom ▷ braid X₃ W ⊗≫
          ((braidNat (a ≫ y ≫ r) (𝟙 W)).hom ≫ braid X₀ W ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ (η ▷ r)))) ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a y' r).inv ⊗≫ 𝟙 _ := by
        rw [t2]
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a y r W).hom ▷ braid X₃ W ⊗≫ (braidNat (a ≫ y ≫ r) (𝟙 W)).hom ⊗≫
          braid X₀ W ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ (η ▷ r))) ≫ (tensorLeftComp₃ W a y' r).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a y r W).hom ▷ braid X₃ W ⊗≫ (braidNat (a ≫ y ≫ r) (𝟙 W)).hom ⊗≫
          braid X₀ W ◁ ((tensorLeftComp₃ W a y r).inv ≫
            (𝟙 W ⊗ₘ a) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ r))) ⊗≫ 𝟙 _ := by
        rw [t3]
    _ = _ := by bicategory

end BraidPass

variable {R S : B} (dR : ShadowEvents R) (dS : ShadowEvents S)
  {e'' : dS.dual ⊗ S ⟶ unitObj B} (ψ : dS.ev ⟶ e'') (M : R ⟶ S) (N : S ⟶ R)

/-- `(k14)` is `braidPassCell` at the middle 1-cell `U_R ⊗ E'_S`. -/
theorem k14_eq_braidPassCell :
    k14 dR dS = braidPassCell (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual := rfl

/-- `(k14)` is natural in the inner sink. -/
theorem k14_natural_innerSink :
    (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ) ×ₘ 𝟙 (𝟙 dR.dual)) ▷
          ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual)) ≫ (k14 dR (dS.withSink e'')).hom =
      (k14 dR dS).hom ≫
        braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ)) ▷ (𝟙 dR.dual ⊗ₘ runit R))) :=
  braidPassCell_natural_mid (a := assoc R dS.dual S) (r := runit R) (W := dR.dual)
    ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ))

/-- `(k16)` is natural in the inner sink. -/
theorem k16_natural_innerSink :
    assoc dR.dual R (dS.dual ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ)) ≫
        (k16 dR (dS.withSink e'')).hom =
      (k16 dR dS).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ψ) ▷ assoc dR.dual R (unitObj B) := by
  have h1 : assoc dR.dual R (dS.dual ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ)) ≫
        (assocNat (𝟙 dR.dual) (𝟙 R) e'').inv =
      (assocNat (𝟙 dR.dual) (𝟙 R) dS.ev).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual ⊗ₘ 𝟙 R) ×ₘ ψ) ▷ assoc dR.dual R (unitObj B) := by
    rw [Iso.comp_inv_eq, Category.assoc, assocNat_natural₃_weak, Iso.inv_hom_id_assoc]
  have h2 := tensorIdLeft_natural_weak dR.dual R ψ
  simp only [k16, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h1, ← comp_whiskerRight, h2, comp_whiskerRight]

/-- `(k10)`, unfolded. -/
theorem k10_hom (dR : ShadowEvents R) (dS : ShadowEvents S) (N : S ⟶ R) :
    (k10 dR dS N).hom =
      (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (N ⊗ₘ 𝟙 (unitObj B)) dR.dual).hom ≫
        (tensorFun B).map₂ ((blockInterchange N dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (N ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 R ⊗ₘ dS.ev) dR.dual).inv := rfl

/-- `(k10)` is natural in the inner sink. -/
theorem k10_natural_innerSink :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ ψ) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫
        (k10 dR (dS.withSink e'') N).hom =
      (k10 dR dS N).hom ≫
        ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ◁
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ) ×ₘ 𝟙 (𝟙 dR.dual)) := by
  rw [k10_hom, k10_hom, tensorRightComp_natural_left_assoc]
  erw [map₂_mkHom_comp_id_assoc, blockInterchange_natural_right, ← map₂_mkHom_comp_id_assoc]
  rw [Category.assoc]
  erw [tensorRightComp_inv_natural_right]
  exact congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm

/-- `(k1)` is natural in the inner sink: the 2-cell `M ◁ (T(ψ) ▷ N)` under `− ⊗ 1` becomes `(1 ⊗ ψ) ⊗ 1` on the fifth factor. -/
theorem k1_natural_innerSink :
    (tensorFun B).map₂ ((M ◁ (zigSinkMap dS ψ ▷ N)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (k1 dR (dS.withSink e'') M N).hom =
      (k1 dR dS M N).hom ≫
        (M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
            ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ ψ) ×ₘ 𝟙 (𝟙 dR.dual)) ▷
              ((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))))) := by
  simp only [k1, zigSinkMap, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.comp_id]
  erw [tensorRightComp_inv_natural_right_assoc]
  rw [← whiskerLeft_comp_assoc]
  erw [tensorRightComp_inv_natural_left_assoc]
  rw [← comp_whiskerRight]
  erw [tensorRightComp_inv_natural_right_assoc]
  rw [← whiskerLeft_comp]
  erw [tensorRightComp_inv_natural_right_assoc]
  rw [← whiskerLeft_comp]
  erw [tensorRightComp_inv_natural_right_assoc]
  rw [← whiskerLeft_comp]
  erw [tensorRightComp_inv_natural_left]
  bicategory

end Cattrace.ShadowEvents
