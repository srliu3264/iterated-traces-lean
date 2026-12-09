import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# The evaluator shift along `f ⊗ U_W`: `shiftCell (f ⊗ U_W) g` in letters

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, the second evaluator-shift brick, `f = a•_{X',Y,Z}`): `evalGen_comp_evaluator_shift`
(EvalGenShift) reduces `evalGen ((f ⊗ U_W) ⊙ u) g` to `shiftCell (f ⊗ U_W) g ▷ u`, and here `shiftCell (f ⊗ U_W) g` is read in letters,
for ANY `f : P ⟶ P'`: the interchange of `f ⊗ U` past `U ⊗ r_W` and past `U ⊗ (U_W ⊗ g)` (`interchanger`), and the naturality of `a` at
`(f, U_W, U_A)` with its unit constraint (`assocNatFirst`): `shiftCell_tensorRight`, `evalGen_comp_tensorRight`.

Proof. The modification axiom of `ρ` at `(f, U_W)` read backwards (`rightTwoUnitor_naturality_inv`, `rightTwoUnitorTgtNat_inv_eq`) turns
`ρ_{P,W}⁻¹ ▷ (f ⊗ U_W) ⊙ R_{f ⊗ U_W}⁻¹` into `a`'s naturality at `(f, U_W, U_I)` under `U_{P⊗W} ⊗ g`, the unit swap `R_{U_W}` under
`f ⊗ −` (the unit axiom of `R` at `U_W`, which is `interchanger f (r_W)` up to the unit constraint `ι_{W,I}`: `whiskerNatLeft_runitNat_id_inv`) and
`ρ_{P',W}⁻¹`. The content is `k16Gen_tensorRight_shift`: `k16Gen P W g` through the strand `f ⊗ U` — both sides are `a_{(f, U_W, g)}⁻¹` between
unit constraints, by `StrongTrans.naturality_iso_comp_hom` of `a` at `(U_P, U_W, g) ≫ (f, U_W, U_I)` and `(f, U_W, U_A) ≫ (U_{P'}, U_W, g)`
(`assocNat_tr_raw₁/₂`, inverted `assocNat_tr_inv₁/₂`), with the raw constraints identified (`trSrcIso₁_tensorIdLeft`,
`trSrcIso₂_tensorIdLeft`, `trTgtIso₁_hom_eq`: the pseudofunctor unit axioms of `⊗`). Binders: the weakest class that has the cells.
G2 hand et, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

variable {P P' W A : B} (f : P ⟶ P') (g : A ⟶ unitObj B)

/-- The source constraint of `a` at `(U_P, U_W, g) ≫ (f, U_W, U_I)` against `(f, U_W, g)`, raw. -/
def trSrcIso₁ : (f ⊗ₘ 𝟙 W) ⊗ₘ g ≅ ((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ≫ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ f) (λ_ (𝟙 W)))) (ρ_ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 P ×ₘ 𝟙 W) (f ×ₘ 𝟙 W)) (Iso.refl (g ≫ 𝟙 (unitObj B)))) ≪≫
    (tensorFun B).mapComp ((𝟙 P ⊗ₘ 𝟙 W) ×ₘ g) ((f ⊗ₘ 𝟙 W) ×ₘ 𝟙 (unitObj B))

/-- The target constraint of `a` at `(U_P, U_W, g) ≫ (f, U_W, U_I)` against `(f, U_W, g)`, raw. -/
def trTgtIso₁ : (𝟙 P ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B))) ≅ f ⊗ₘ (𝟙 W ⊗ₘ g) :=
  (((tensorFun B).mapComp (𝟙 P ×ₘ (𝟙 W ⊗ₘ g)) (f ×ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B)))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 P ≫ f)) ((tensorFun B).mapComp (𝟙 W ×ₘ g) (𝟙 W ×ₘ 𝟙 (unitObj B))).symm)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ f) ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)) (ρ_ g))))

/-- The source constraint of `a` at `(f, U_W, U_A) ≫ (U_{P'}, U_W, g)` against `(f, U_W, g)`, raw. -/
def trSrcIso₂ : (f ⊗ₘ 𝟙 W) ⊗ₘ g ≅ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ≫ ((𝟙 P' ⊗ₘ 𝟙 W) ⊗ₘ g) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ f) (ρ_ (𝟙 W)))) (λ_ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (f ×ₘ 𝟙 W) (𝟙 P' ×ₘ 𝟙 W)) (Iso.refl (𝟙 A ≫ g))) ≪≫
    (tensorFun B).mapComp ((f ⊗ₘ 𝟙 W) ×ₘ 𝟙 A) ((𝟙 P' ⊗ₘ 𝟙 W) ×ₘ g)

/-- The target constraint of `a` at `(f, U_W, U_A) ≫ (U_{P'}, U_W, g)` against `(f, U_W, g)`, raw. -/
def trTgtIso₂ : (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 A)) ≫ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≅ f ⊗ₘ (𝟙 W ⊗ₘ g) :=
  (((tensorFun B).mapComp (f ×ₘ (𝟙 W ⊗ₘ 𝟙 A)) (𝟙 P' ×ₘ (𝟙 W ⊗ₘ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ 𝟙 P')) ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 A) (𝟙 W ×ₘ g)).symm)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W)) (λ_ g))))

/-- `a_{(f, U_W, g)}` as the pasting of `a_{(U_P, U_W, g)}` (slot first) and `a_{(f, U_W, U_I)}` (strand), raw constraints:
`StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells, transported along `(λ, λ, ρ)`. -/
theorem assocNat_tr_raw₁ :
    (assocNat f (𝟙 W) g).hom =
      (trSrcIso₁ f g).hom ▷ assoc P' W (unitObj B) ≫ (α_ _ _ _).hom ≫
        ((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 P) (𝟙 W) g).hom ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        assoc P W A ◁ (trTgtIso₁ f g).hom := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (𝟙 P ×ₘ (𝟙 W ×ₘ g)) (f ×ₘ (𝟙 W ×ₘ 𝟙 (unitObj B)))
    ((λ_ f).prod ((λ_ (𝟙 W)).prod (ρ_ g)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 P ×ₘ (𝟙 W ×ₘ g)) (f ×ₘ (𝟙 W ×ₘ 𝟙 (unitObj B)))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  simp only [trSrcIso₁, trTgtIso₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `a_{(f, U_W, g)}` as the pasting of `a_{(f, U_W, U_A)}` (strand first) and `a_{(U_{P'}, U_W, g)}` (slot), raw. -/
theorem assocNat_tr_raw₂ :
    (assocNat f (𝟙 W) g).hom =
      (trSrcIso₂ f g).hom ▷ assoc P' W (unitObj B) ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 P') (𝟙 W) g).hom ≫ (α_ _ _ _).inv ≫
        (assocNat f (𝟙 W) (𝟙 A)).hom ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        assoc P W A ◁ (trTgtIso₂ f g).hom := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (f ×ₘ (𝟙 W ×ₘ 𝟙 A)) (𝟙 P' ×ₘ (𝟙 W ×ₘ g))
    ((ρ_ f).prod ((ρ_ (𝟙 W)).prod (λ_ g)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (f ×ₘ (𝟙 W ×ₘ 𝟙 A)) (𝟙 P' ×ₘ (𝟙 W ×ₘ g))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  simp only [trSrcIso₂, trTgtIso₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `assocNat_tr_raw₁` inverted: `a_{(U,U,g)}⁻¹` then `a_{(f,U,U_I)}⁻¹` is `a_{(f,U_W,g)}⁻¹` between the raw constraints. -/
theorem assocNat_tr_inv₁ :
    (assocNat (𝟙 P) (𝟙 W) g).inv ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        ((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc P W A ◁ (trTgtIso₁ f g).hom ≫ (assocNat f (𝟙 W) g).inv ≫
        (trSrcIso₁ f g).hom ▷ assoc P' W (unitObj B) := by
  have key : (α_ _ _ _).hom ≫ ((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 P) (𝟙 W) g).hom ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      assoc P W A ◁ (trTgtIso₁ f g).hom =
      (trSrcIso₁ f g).inv ▷ assoc P' W (unitObj B) ≫ (assocNat f (𝟙 W) g).hom := by
    rw [assocNat_tr_raw₁ f g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ ((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 P) (𝟙 W) g).hom ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B))))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- `assocNat_tr_raw₂` inverted: `a_{(f,U,U_A)}⁻¹` then `a_{(U,U,g)}⁻¹` is `a_{(f,U_W,g)}⁻¹` between the raw constraints. -/
theorem assocNat_tr_inv₂ :
    (assocNat f (𝟙 W) (𝟙 A)).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 P') (𝟙 W) g).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc P W A ◁ (trTgtIso₂ f g).hom ≫ (assocNat f (𝟙 W) g).inv ≫
        (trSrcIso₂ f g).hom ▷ assoc P' W (unitObj B) := by
  have key : (α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 P') (𝟙 W) g).hom ≫ (α_ _ _ _).inv ≫
      (assocNat f (𝟙 W) (𝟙 A)).hom ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
      assoc P W A ◁ (trTgtIso₂ f g).hom =
      (trSrcIso₂ f g).inv ▷ assoc P' W (unitObj B) ≫ (assocNat f (𝟙 W) g).hom := by
    rw [assocNat_tr_raw₂ f g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 P') (𝟙 W) g).hom ≫ (α_ _ _ _).inv ≫
      (assocNat f (𝟙 W) (𝟙 A)).hom ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable {P P' W A : B} (f : P ⟶ P') (g : A ⟶ unitObj B)

/-- The source constraint `trSrcIso₁` with `k16Gen`'s unit constraint: `unitBlockMerge⁻¹` at `(f ⊗ U_W, g)`. -/
theorem trSrcIso₁_tensorIdLeft :
    (trSrcIso₁ f g).hom ≫ (tensorIdLeft P W g).hom ▷ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) =
      (unitBlockMerge (f ⊗ₘ 𝟙 W) g).inv := by
  simp only [trSrcIso₁, tensorIdLeft, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (tensorFun B).map₂ ((λ_ f).inv ×ₘ (λ_ (𝟙 W)).inv) ≫ ((tensorFun B).mapComp (𝟙 P ×ₘ 𝟙 W) (f ×ₘ 𝟙 W)).hom ≫
        ((tensorFun B).mapId (P, W)).hom ▷ (f ⊗ₘ 𝟙 W) = (λ_ (f ⊗ₘ 𝟙 W)).inv
    have hl := (tensorFun B).map₂_left_unitor (f ×ₘ 𝟙 W)
    have hl' : ((tensorFun B).mapComp (𝟙 P ×ₘ 𝟙 W) (f ×ₘ 𝟙 W)).hom ≫ ((tensorFun B).mapId (P, W)).hom ▷ (f ⊗ₘ 𝟙 W) =
        (tensorFun B).map₂ (λ_ (f ×ₘ 𝟙 W)).hom ≫ (λ_ (f ⊗ₘ 𝟙 W)).inv := by
      erw [hl]; simp
    rw [hl', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ f).inv ×ₘ (λ_ (𝟙 W)).inv) ≫ (λ_ (f ×ₘ 𝟙 W)).hom = 𝟙 (f ×ₘ 𝟙 W) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]
  · show (ρ_ g).inv ≫ 𝟙 (g ≫ 𝟙 (unitObj B)) ≫ 𝟙 g ▷ 𝟙 (unitObj B) = (ρ_ g).inv
    simp

/-- The source constraint `trSrcIso₂` with `k16Gen`'s unit constraint: `blockUnitMerge⁻¹` at `(f ⊗ U_W, g)`. -/
theorem trSrcIso₂_tensorIdLeft :
    (trSrcIso₂ f g).hom ≫ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (tensorIdLeft P' W g).hom =
      (blockUnitMerge (f ⊗ₘ 𝟙 W) g).inv := by
  simp only [trSrcIso₂, tensorIdLeft, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerLeft]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (tensorFun B).map₂ ((ρ_ f).inv ×ₘ (ρ_ (𝟙 W)).inv) ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 W) (𝟙 P' ×ₘ 𝟙 W)).hom ≫
        (f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (P', W)).hom = (ρ_ (f ⊗ₘ 𝟙 W)).inv
    have hr := (tensorFun B).map₂_right_unitor (f ×ₘ 𝟙 W)
    have hr' : ((tensorFun B).mapComp (f ×ₘ 𝟙 W) (𝟙 P' ×ₘ 𝟙 W)).hom ≫ (f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (P', W)).hom =
        (tensorFun B).map₂ (ρ_ (f ×ₘ 𝟙 W)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 W)).inv := by
      erw [hr]; simp
    rw [hr', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((ρ_ f).inv ×ₘ (ρ_ (𝟙 W)).inv) ≫ (ρ_ (f ×ₘ 𝟙 W)).hom = 𝟙 (f ×ₘ 𝟙 W) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]
  · show (λ_ g).inv ≫ 𝟙 (𝟙 A ≫ g) ≫ 𝟙 A ◁ 𝟙 g = (λ_ g).inv
    simp

/-- The target constraints: the unit constraint `ι_{W,I}` under `(U_P ⊗ (U_W ⊗ g)) ⊙ (f ⊗ −)` followed by `trTgtIso₁` is
`interchanger f (U_W ⊗ g)⁻¹`, `ι_{W,A}⁻¹` under `f ⊗ −` and `trTgtIso₂`. -/
theorem trTgtIso₁_hom_eq :
    (𝟙 P ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (tensorIdRight f W (unitObj B)).inv ≫ (trTgtIso₁ f g).hom =
      (interchanger f (𝟙 W ⊗ₘ g)).inv ≫ (tensorIdRight f W A).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (trTgtIso₂ f g).hom := by
  simp only [trTgtIso₁, trTgtIso₂, interchanger, tensorIdRight, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  erw [Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc, mapComp_hom_comp_map₂_whiskerRight_assoc]
  simp only [Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
  rw [cancel_epi]
  congr 1
  refine Prod.ext ?_ ?_
  · show 𝟙 P ◁ 𝟙 f ≫ 𝟙 (𝟙 P ≫ f) ≫ (λ_ f).hom = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ 𝟙 f ▷ 𝟙 P' ≫ 𝟙 (f ≫ 𝟙 P') ≫ (ρ_ f).hom
    simp
  · show (tensorFun B).map (𝟙 W ×ₘ g) ◁ ((tensorFun B).mapId (W, unitObj B)).inv ≫
        ((tensorFun B).mapComp (𝟙 W ×ₘ g) (𝟙 W ×ₘ 𝟙 (unitObj B))).inv ≫ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ (ρ_ g).hom) =
      ((ρ_ (𝟙 W ⊗ₘ g)).hom ≫ (λ_ (𝟙 W ⊗ₘ g)).inv) ≫ ((tensorFun B).mapId (W, A)).inv ▷ (𝟙 W ⊗ₘ g) ≫
        ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 A) (𝟙 W ×ₘ g)).inv ≫ (tensorFun B).map₂ ((ρ_ (𝟙 W)).hom ×ₘ (λ_ g).hom)
    have hr := (tensorFun B).map₂_right_unitor (𝟙 W ×ₘ g)
    have hl := (tensorFun B).map₂_left_unitor (𝟙 W ×ₘ g)
    have er : ((λ_ (𝟙 W)).hom ×ₘ (ρ_ g).hom) = (ρ_ (𝟙 W ×ₘ g)).hom := by
      rw [Bicategory.unitors_equal]; rfl
    have el : ((ρ_ (𝟙 W)).hom ×ₘ (λ_ g).hom) = (λ_ (𝟙 W ×ₘ g)).hom := by
      rw [← Bicategory.unitors_equal]; rfl
    rw [er, el]
    erw [hr, hl]
    simp


/-- `k16Gen P W g` through the strand `f ⊗ U_W`: `k16Gen P W g`, the unit constraint `ι_{W,I}⁻¹` under `f ⊗ −`, `a`'s naturality at
`(f, U_W, U_I)` and `blockInterchange (f ⊗ U_W) g` equal `interchanger f (U_W ⊗ g)⁻¹`, `ι_{W,A}⁻¹` under `f ⊗ −`, `a`'s naturality at
`(f, U_W, U_A)` and `k16Gen P' W g`: both are `a_{(f, U_W, g)}⁻¹` between the constraints (`assocNat_tr_inv₁`, `assocNat_tr_inv₂`,
`trSrcIso₁_tensorIdLeft`, `trSrcIso₂_tensorIdLeft`, `trTgtIso₁_hom_eq`). -/
theorem k16Gen_tensorRight_shift :
    (k16Gen P W g).hom ▷ (f ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫ (α_ _ _ _).hom ≫
        (𝟙 (P ⊗ W) ⊗ₘ g) ◁ (assoc P W (unitObj B) ◁ (tensorIdRight f W (unitObj B)).inv ≫
          (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv) ≫ (α_ _ _ _).inv ≫
        (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) =
      (α_ _ _ _).hom ≫
        assoc P W A ◁ ((interchanger f (𝟙 W ⊗ₘ g)).inv ≫ (tensorIdRight f W A).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g))) ≫
        (α_ _ _ _).inv ≫ (assocNat f (𝟙 W) (𝟙 A)).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (k16Gen P' W g).hom ≫ (α_ _ _ _).inv := by
  have hC := trTgtIso₁_hom_eq (W := W) f g
  have hS₁ : (trSrcIso₁ f g).hom ≫ (tensorIdLeft P W g).hom ▷ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ≫
      (blockInterchange (f ⊗ₘ 𝟙 W) g).hom = (blockUnitMerge (f ⊗ₘ 𝟙 W) g).inv := by
    rw [← Category.assoc, trSrcIso₁_tensorIdLeft, blockInterchange, Iso.trans_hom, Iso.inv_hom_id_assoc, Iso.symm_hom]
  have hS₂ := trSrcIso₂_tensorIdLeft (W := W) f g
  have hS₁' : (trSrcIso₁ f g).hom ▷ assoc P' W (unitObj B) ≫
      (tensorIdLeft P W g).hom ▷ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ▷ assoc P' W (unitObj B) ≫
      (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) =
      (blockUnitMerge (f ⊗ₘ 𝟙 W) g).inv ▷ assoc P' W (unitObj B) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hS₁]
  have hL : (k16Gen P W g).hom ▷ (f ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫ (α_ _ _ _).hom ≫
      (𝟙 (P ⊗ W) ⊗ₘ g) ◁ (assoc P W (unitObj B) ◁ (tensorIdRight f W (unitObj B)).inv ≫
        (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv) ≫ (α_ _ _ _).inv ≫
      (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) =
      (α_ _ _ _).hom ≫ assoc P W A ◁ ((𝟙 P ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (tensorIdRight f W (unitObj B)).inv ≫
        (trTgtIso₁ f g).hom) ≫ (assocNat f (𝟙 W) g).inv ≫ (blockUnitMerge (f ⊗ₘ 𝟙 W) g).inv ▷ assoc P' W (unitObj B) := by
    calc _ = (assocNat (𝟙 P) (𝟙 W) g).inv ▷ (f ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫
            (((tensorIdLeft P W g).hom ▷ assoc P W (unitObj B)) ▷ (f ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫
              ((𝟙 (P ⊗ W) ⊗ₘ g) ≫ assoc P W (unitObj B)) ◁ (tensorIdRight f W (unitObj B)).inv) ≫
            (α_ _ _ _).hom ≫ (𝟙 (P ⊗ W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
            (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) := by
          simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = (assocNat (𝟙 P) (𝟙 W) g).inv ▷ (f ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫
            ((((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ≫ assoc P W (unitObj B)) ◁ (tensorIdRight f W (unitObj B)).inv ≫
              ((tensorIdLeft P W g).hom ▷ assoc P W (unitObj B)) ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B)))) ≫
            (α_ _ _ _).hom ≫ (𝟙 (P ⊗ W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
            (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) := by
          rw [← whisker_exchange ((tensorIdLeft P W g).hom ▷ assoc P W (unitObj B)) (tensorIdRight f W (unitObj B)).inv]
      _ = ((assocNat (𝟙 P) (𝟙 W) g).inv ▷ (f ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫
              (((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ≫ assoc P W (unitObj B)) ◁ (tensorIdRight f W (unitObj B)).inv) ≫
            (α_ _ _ _).hom ≫
            ((tensorIdLeft P W g).hom ▷ (assoc P W (unitObj B) ≫ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B)))) ≫
              (𝟙 (P ⊗ W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv) ≫ (α_ _ _ _).inv ≫
            (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) := by
          bicategory
      _ = ((assoc P W A ≫ (𝟙 P ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (tensorIdRight f W (unitObj B)).inv ≫
              (assocNat (𝟙 P) (𝟙 W) g).inv ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B)))) ≫
            (α_ _ _ _).hom ≫
            (((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv ≫
              (tensorIdLeft P W g).hom ▷ (((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc P' W (unitObj B))) ≫ (α_ _ _ _).inv ≫
            (blockInterchange (f ⊗ₘ 𝟙 W) g).hom ▷ assoc P' W (unitObj B) := by
          rw [← whisker_exchange (assocNat (𝟙 P) (𝟙 W) g).inv (tensorIdRight f W (unitObj B)).inv,
            ← whisker_exchange (tensorIdLeft P W g).hom (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv]
      _ = (assoc P W A ≫ (𝟙 P ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (tensorIdRight f W (unitObj B)).inv ≫
            ((assocNat (𝟙 P) (𝟙 W) g).inv ▷ (f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
              ((𝟙 P ⊗ₘ 𝟙 W) ⊗ₘ g) ◁ (assocNat f (𝟙 W) (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv) ≫
            ((tensorIdLeft P W g).hom ▷ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ≫ (blockInterchange (f ⊗ₘ 𝟙 W) g).hom) ▷
              assoc P' W (unitObj B) := by
          bicategory
      _ = _ := by
          rw [assocNat_tr_inv₁ f g]
          simp only [Category.assoc, comp_whiskerRight]
          rw [hS₁']
          bicategory
  have hR : (α_ _ _ _).hom ≫
      assoc P W A ◁ ((interchanger f (𝟙 W ⊗ₘ g)).inv ≫ (tensorIdRight f W A).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g))) ≫
      (α_ _ _ _).inv ≫ (assocNat f (𝟙 W) (𝟙 A)).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
      ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (k16Gen P' W g).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc P W A ◁ ((interchanger f (𝟙 W ⊗ₘ g)).inv ≫ (tensorIdRight f W A).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫
        (trTgtIso₂ f g).hom) ≫ (assocNat f (𝟙 W) g).inv ≫ (blockUnitMerge (f ⊗ₘ 𝟙 W) g).inv ▷ assoc P' W (unitObj B) := by
    calc _ = (α_ _ _ _).hom ≫
            assoc P W A ◁ ((interchanger f (𝟙 W ⊗ₘ g)).inv ≫ (tensorIdRight f W A).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g))) ≫
            (α_ _ _ _).inv ≫
            ((assocNat f (𝟙 W) (𝟙 A)).inv ▷ (𝟙 P' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
              ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 P') (𝟙 W) g).inv ≫ (α_ _ _ _).inv) ≫
            (((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (tensorIdLeft P' W g).hom) ▷ assoc P' W (unitObj B) := by
          simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = _ := by
          rw [assocNat_tr_inv₂ f g]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, ← whiskerLeft_comp, ← whiskerLeft_comp_assoc]
          rw [hS₂]
  rw [hL, hR, hC]

end Weak

section Struct2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

variable {P P' W : B} (f : P ⟶ P')

/-- `R_{(U_W)}` under `f ⊗ −`, inverted: `interchanger f (R_W)⁻¹` followed by the unit constraint `ι_{W,I}⁻¹` under `f ⊗ −`. -/
theorem whiskerNatLeft_runitNat_id_inv :
    (whiskerNatLeft f (runitNat (𝟙 W))).inv =
      (interchanger f (runit W)).inv ≫
        (tensorIdRight f W (unitObj B)).inv ▷ (𝟙 P' ⊗ₘ runit W) := by
  -- the unit axiom of `R` at `U_W` (`StrongTrans.naturality_id` of `(runitEquiv B).hom`; the weak reading of
  -- `SlotRemovalSteps.runitNat_id`, kept local: G3's `unitloop_weak` states the same `runitNat_id_weak`)
  have hid : runitNat (𝟙 W) = unitSwapIso ((tensorFun B).mapId (W, unitObj B)) (Iso.refl (𝟙 W)) (runit W) := by
    have h := (runitEquiv B).hom.naturality_id W
    simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
    have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectL B (unitObj B)).mapId W) = Iso.refl _ := by
      ext
      show (tensorFun B).map₂ (eqToHom rfl) = _
      rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
    rw [e] at h
    erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, whiskerLeft_id, Category.comp_id] at h
    ext
    rw [unitSwapIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id]
    exact h
  rw [hid]
  simp only [whiskerNatLeft, interchanger, unitSwapIso, tensorIdRight, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  rw [cancel_epi]
  erw [cancel_mono]
  try (congr 1; exact Prod.ext (by simp [prod_comp]) (by simp [prod_comp]))

end Struct2


section Weak2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `blockInterchange f g` is `interchanger f g` read backwards (the weak-binder twin of `blockInterchange_eq_interchanger_symm`). -/
theorem blockInterchange_eq_interchanger_symm_weak {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    blockInterchange f g = (interchanger f g).symm := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  rw [cancel_epi, cancel_mono]
  congr 1


variable {X' X'' W A : B} (q : X' ⟶ X'') (g : A ⟶ unitObj B)

/-- **Shift 2, the content.** `shiftCell (q ⊗ U_W) g` in letters: the two block interchanges of `q ⊗ U` past `U ⊗ R_W` and `U ⊗ (U_W ⊗ g)`
and `a`'s naturality at `(q, U_W, U_A)` (`assocNatFirst`). Proof: the modification axiom of `ρ` at `(q, U_W)` backwards, the unit axiom of
`R` at `U_W` under `q ⊗ −`, two whisker exchanges and `k16Gen_tensorRight_shift`. -/
theorem shiftCell_tensorRight :
    shiftCell (q ⊗ₘ 𝟙 W) g =
      𝟙 ((assoc X' W A ≫ (𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit W)) ≫ (q ⊗ₘ 𝟙 W)) ⊗≫
        assoc X' W A ◁ (𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (blockInterchange q (runit W)).hom ⊗≫
        assoc X' W A ◁ ((blockInterchange q (𝟙 W ⊗ₘ g)).hom ▷ (𝟙 X'' ⊗ₘ runit W)) ⊗≫
        (assocNatFirst q W A).inv ▷ ((𝟙 X'' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 X'' ⊗ₘ runit W)) ⊗≫
        𝟙 (((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ≫ (assoc X'' W A ≫ (𝟙 X'' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 X'' ⊗ₘ runit W))) := by
  have hρ : (rightTwoUnitor X' W).inv ▷ (q ⊗ₘ 𝟙 W) ≫ (runitNat (q ⊗ₘ 𝟙 W)).inv =
      (α_ _ _ _).hom ≫ assoc X' W (unitObj B) ◁ (whiskerNatLeft q (runitNat (𝟙 W))).inv ≫ (α_ _ _ _).inv ≫
        (assocNat q (𝟙 W) (𝟙 (unitObj B))).inv ▷ (𝟙 X'' ⊗ₘ runit W) ≫ (α_ _ _ _).hom ≫
        ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X'' W).inv := by
    have h0 := rightTwoUnitor_naturality_inv q (𝟙 W)
    rw [rightTwoUnitorTgtNat_inv_eq] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  rw [whiskerNatLeft_runitNat_id_inv] at hρ
  have hK := k16Gen_tensorRight_shift (W := W) q g
  rw [shiftCell, blockInterchange_eq_interchanger_symm_weak q (runit W),
    blockInterchange_eq_interchanger_symm_weak q (𝟙 W ⊗ₘ g), Iso.symm_hom, Iso.symm_hom, evalWindow_inv]
  calc _ = 𝟙 _ ⊗≫ (k16Gen X' W g).hom ▷ ((𝟙 X' ⊗ₘ runit W) ≫ (q ⊗ₘ 𝟙 W)) ⊗≫
          (𝟙 (X' ⊗ W) ⊗ₘ g) ◁ ((rightTwoUnitor X' W).inv ▷ (q ⊗ₘ 𝟙 W) ≫ (runitNat (q ⊗ₘ 𝟙 W)).inv) ⊗≫
          (blockInterchange (q ⊗ₘ 𝟙 W) g).hom ▷ runit (X'' ⊗ W) ⊗≫
          ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (evalWindow X'' W g).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k16Gen X' W g).hom ▷ ((𝟙 X' ⊗ₘ runit W) ≫ (q ⊗ₘ 𝟙 W)) ≫
            ((𝟙 (X' ⊗ W) ⊗ₘ g) ≫ assoc X' W (unitObj B)) ◁ (interchanger q (runit W)).inv) ⊗≫
          (𝟙 (X' ⊗ W) ⊗ₘ g) ◁ (assoc X' W (unitObj B) ◁ (tensorIdRight q W (unitObj B)).inv ≫
            (assocNat q (𝟙 W) (𝟙 (unitObj B))).inv) ▷ (𝟙 X'' ⊗ₘ runit W) ⊗≫
          (((𝟙 (X' ⊗ W) ⊗ₘ g) ≫ ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B))) ◁ (rightTwoUnitor X'' W).inv ≫
            (blockInterchange (q ⊗ₘ 𝟙 W) g).hom ▷ runit (X'' ⊗ W)) ⊗≫
          ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (evalWindow X'' W g).hom ⊗≫ 𝟙 _ := by
        rw [hρ]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assoc X' W A ≫ (𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (interchanger q (runit W)).inv ≫
            (k16Gen X' W g).hom ▷ ((q ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫ (𝟙 X'' ⊗ₘ runit W))) ⊗≫
          (𝟙 (X' ⊗ W) ⊗ₘ g) ◁ (assoc X' W (unitObj B) ◁ (tensorIdRight q W (unitObj B)).inv ≫
            (assocNat q (𝟙 W) (𝟙 (unitObj B))).inv) ▷ (𝟙 X'' ⊗ₘ runit W) ⊗≫
          ((blockInterchange (q ⊗ₘ 𝟙 W) g).hom ▷ (assoc X'' W (unitObj B) ≫ (𝟙 X'' ⊗ₘ runit W)) ≫
            (((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ≫ (𝟙 (X'' ⊗ W) ⊗ₘ g)) ◁ (rightTwoUnitor X'' W).inv) ⊗≫
          ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (evalWindow X'' W g).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k16Gen X' W g).hom (interchanger q (runit W)).inv,
          whisker_exchange (blockInterchange (q ⊗ₘ 𝟙 W) g).hom (rightTwoUnitor X'' W).inv]
    _ = 𝟙 _ ⊗≫ (assoc X' W A ≫ (𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (interchanger q (runit W)).inv ⊗≫
          ((k16Gen X' W g).hom ▷ (q ⊗ₘ 𝟙 (W ⊗ unitObj B)) ≫ (α_ _ _ _).hom ≫
            (𝟙 (X' ⊗ W) ⊗ₘ g) ◁ (assoc X' W (unitObj B) ◁ (tensorIdRight q W (unitObj B)).inv ≫
              (assocNat q (𝟙 W) (𝟙 (unitObj B))).inv) ≫ (α_ _ _ _).inv ≫
            (blockInterchange (q ⊗ₘ 𝟙 W) g).hom ▷ assoc X'' W (unitObj B)) ▷ (𝟙 X'' ⊗ₘ runit W) ⊗≫
          (((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ≫ (𝟙 (X'' ⊗ W) ⊗ₘ g)) ◁ (rightTwoUnitor X'' W).inv ⊗≫
          ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (evalWindow X'' W g).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc X' W A ≫ (𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (interchanger q (runit W)).inv ⊗≫
          ((α_ _ _ _).hom ≫
            assoc X' W A ◁ ((interchanger q (𝟙 W ⊗ₘ g)).inv ≫ (tensorIdRight q W A).inv ▷ (𝟙 X'' ⊗ₘ (𝟙 W ⊗ₘ g))) ≫
            (α_ _ _ _).inv ≫ (assocNat q (𝟙 W) (𝟙 A)).inv ▷ (𝟙 X'' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
            ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (k16Gen X'' W g).hom ≫ (α_ _ _ _).inv) ▷ (𝟙 X'' ⊗ₘ runit W) ⊗≫
          (((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ≫ (𝟙 (X'' ⊗ W) ⊗ₘ g)) ◁ (rightTwoUnitor X'' W).inv ⊗≫
          ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (evalWindow X'' W g).hom ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ assoc X' W A ◁ (𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (interchanger q (runit W)).inv ⊗≫
          assoc X' W A ◁ ((interchanger q (𝟙 W ⊗ₘ g)).inv ▷ (𝟙 X'' ⊗ₘ runit W)) ⊗≫
          (assocNatFirst q W A).inv ▷ ((𝟙 X'' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 X'' ⊗ₘ runit W)) ⊗≫
          ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ (((α_ _ _ _).inv ≫ (k16Gen X'' W g).hom ▷ (𝟙 X'' ⊗ₘ runit W) ≫ (α_ _ _ _).hom ≫
            (𝟙 (X'' ⊗ W) ⊗ₘ g) ◁ (rightTwoUnitor X'' W).inv) ≫ (evalWindow X'' W g).hom) ⊗≫ 𝟙 _ := by
        simp only [assocNatFirst, Iso.trans_inv, whiskerLeftIso_inv]
        bicategory
    _ = _ := by
        rw [← evalWindow_inv, Iso.inv_hom_id, whiskerLeft_id]
        bicategory

/-- **Shift 2** — the evaluator `(q ⊗ U_W) ⊙ u`, `q : X' ⟶ X''`, `u : X'' ⊗ W ⟶ T` (a 1-cell on the first factor of the pair).
The window of `(X', W)` is natural in `X'`: `U_{X'} ⊗ R_W` and `U_{X'} ⊗ (U_W ⊗ g)` pass `q ⊗ U` by `blockInterchange q (R_W)`,
`blockInterchange q (U_W ⊗ g)`, and `a_{X',W,A} ⊙ (q ⊗ U_{W⊗A}) = ((q ⊗ U_W) ⊗ U_A) ⊙ a_{X'',W,A}` is `assocNatFirst q W A`.
Proof: unfold `evalGen`; `k16Gen X' W g` against `k16Gen X'' W g` is `assocNat`'s pseudofunctoriality in the first strand (`assocNat_natural₁`,
`KappaMirrorGenericCellsNatural`/`PentagonInvPairNatural2`), `rightTwoUnitor X' W` against `rightTwoUnitor X'' W` is `rightTwoUnitor_naturality`
at `(q, 𝟙 W)`; `runitNat ((q ⊗ U) ⊙ u)`, `unitBlockMerge ((q ⊗ U) ⊙ u) g` as in `evalGen_comp_evaluator` (with `(q ⊗ U_W)` for `(U_{X'} ⊗ v)`:
the mirror bookkeeping, `tensorRightComp` for `tensorLeftComp`). -/
theorem evalGen_tensorRight_evaluator {X' X'' W T A : B} (q : X' ⟶ X'') (u : X'' ⊗ W ⟶ T) (g : A ⟶ unitObj B) :
    evalGen ((q ⊗ₘ 𝟙 W) ≫ u) g =
      𝟙 _ ⊗≫
      assoc X' W A ◁ ((𝟙 X' ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((blockInterchange q (runit W)).hom ▷ u)) ⊗≫
      assoc X' W A ◁ ((blockInterchange q (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X'' ⊗ₘ runit W) ≫ u)) ⊗≫
      (assocNatFirst q W A).inv ▷ ((𝟙 X'' ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 X'' ⊗ₘ runit W) ≫ u) ⊗≫
      ((q ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A) ◁ evalGen u g ⊗≫
      (tensorIdCompRight g (q ⊗ₘ 𝟙 W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
  rw [evalGen_comp_evaluator_shift, shiftCell_tensorRight]
  bicategory

end Weak2

end Cattrace.MonoidalBicategory
