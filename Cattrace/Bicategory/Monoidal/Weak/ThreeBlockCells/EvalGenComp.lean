import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.TensorInterchange

/-!
# `evalGen` at a composite evaluator `(U_{X'} ⊗ v) ⊙ u` (EV-S2u)

For the evaluation link (`EVAL_LINK_PLAN.md` §5e): the S2 decomposition of rightB's `evalGen` in its evaluator, for an evaluator of the
form `(U_{X'} ⊗ v) ⊙ u` with `v : X₀ ⟶ X` and `u : X' ⊗ X ⟶ T` (`evalGen_comp_evaluator`). The `v` is peeled off the evaluator and
carried to the slot: `U_{X'} ⊗ (r_{X₀} ⊙ v ⟶ (v ⊗ U_I) ⊙ r_X)` (`runitNat v⁻¹`), `U_{X'} ⊗ ((U_{X₀} ⊗ g) ⊙ (v ⊗ U_I) ⟶ (v ⊗ U_A) ⊙ (U_X ⊗ g))`
(`blockInterchange v g`), the naturality of `a` at `(U_{X'}, v, U_A)`, then `evalGen u g` and the merge `tensorIdCompRight`.

The proof: `runitNat_comp_inv`, `unitBlockMerge_comp_left`, the modification axiom of `ρ` at `(U_{X'}, v)` read backwards
(`rightTwoUnitor_naturality_inv`, `rightTwoUnitorTgtNat_inv_eq`, `whiskerNatLeft_id_inv`), the merges `blockUnitMerge_compTensorRightId`
(the pseudofunctoriality of `⊗`), and the content `k16Gen_evaluator_shift`: the slot cell `k16Gen X' X₀ g` through the evaluator strand —
both sides are `a_{(U_{X'}, v, g)}⁻¹` between unit constraints, by `StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells
`(U, U, g) ≫ (U, v, U_I)` and `(U, v, U_A) ≫ (U, U, g)` (`assocNat_shift_raw₁/₂`, inverted as `assocNat_shift_inv₁/₂`) with the raw
constraints identified (`shiftSrcIso₁_tensorIdLeft`, `shiftSrcIso₂_tensorIdLeft`, `shiftTgtIso₁_hom_eq`: the pseudofunctor unit axioms
`map₂_left_unitor`, `map₂_right_unitor` of `⊗`). Generic helpers for any pseudofunctor: the compositor against whiskered 2-cells and the
associator, inverse forms. Binders: the weakest class that has the cells. G2 hand et, 2026-11-14.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

/-! ### Generic: the compositor of a pseudofunctor against whiskered 2-cells (`TensorInterchange` has the inverse forms) and the associator -/

section Pseudofunctor

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- `map₂_whisker_right` solved for `(mapComp f k) ≫ map₂ η ▷ F k`. -/
@[reassoc]
theorem mapComp_hom_comp_map₂_whiskerRight {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c) :
    (F.mapComp f k).hom ≫ F.map₂ η ▷ F.map k = F.map₂ (η ▷ k) ≫ (F.mapComp g k).hom := by
  rw [F.map₂_whisker_right η k, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `map₂_whisker_left` solved for `(mapComp f g) ≫ F f ◁ map₂ η`. -/
@[reassoc]
theorem mapComp_hom_comp_map₂_whiskerLeft {a b c : C} (f : a ⟶ b) {g k : b ⟶ c} (η : g ⟶ k) :
    (F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η = F.map₂ (f ◁ η) ≫ (F.mapComp f k).hom := by
  rw [F.map₂_whisker_left f η, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `map₂_associator` solved for the two inverse compositors on the left. -/
@[reassoc]
theorem mapComp_inv_whiskerRight_comp_mapComp_inv {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv =
      (α_ _ _ _).hom ≫ F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv ≫ F.map₂ (α_ f g h).inv := by
  rw [← cancel_mono (F.map₂ (α_ f g h).hom)]
  simp only [Category.assoc, ← F.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [F.map₂_associator]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]

end Pseudofunctor

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `U_Y ⊗ −` on a square, inverse: the tensorator conjugate of `⊗` applied to `(U, square⁻¹)`. -/
theorem whiskerNatLeft_id_inv (Y : B) {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatLeft (𝟙 Y) n).inv =
      (tensorLeftComp Y s y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ n.inv) ≫ (tensorLeftComp Y x s').inv := by
  simp only [tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

variable {X' X₀ X A : B} (v : X₀ ⟶ X) (g : A ⟶ unitObj B)

/-- The source constraint of `a` at `(U_{X'}, U_{X₀}, g) ≫ (U_{X'}, v, U_I)` against `(U_{X'}, v, g)`, raw. -/
def shiftSrcIso₁ : (𝟙 X' ⊗ₘ v) ⊗ₘ g ≅ ((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 X')) (λ_ v))) (ρ_ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X' ×ₘ 𝟙 X₀) (𝟙 X' ×ₘ v)) (Iso.refl (g ≫ 𝟙 (unitObj B)))) ≪≫
    (tensorFun B).mapComp ((𝟙 X' ⊗ₘ 𝟙 X₀) ×ₘ g) ((𝟙 X' ⊗ₘ v) ×ₘ 𝟙 (unitObj B))

/-- The target constraint of `a` at `(U_{X'}, U_{X₀}, g) ≫ (U_{X'}, v, U_I)` against `(U_{X'}, v, g)`, raw. -/
def shiftTgtIso₁ : (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≅ 𝟙 X' ⊗ₘ (v ⊗ₘ g) :=
  (((tensorFun B).mapComp (𝟙 X' ×ₘ (𝟙 X₀ ⊗ₘ g)) (𝟙 X' ×ₘ (v ⊗ₘ 𝟙 (unitObj B)))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X' ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 X₀ ×ₘ g) (v ×ₘ 𝟙 (unitObj B))).symm)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 X')) ((tensorFun B).map₂Iso (Iso.prod (λ_ v) (ρ_ g))))

/-- The source constraint of `a` at `(U_{X'}, v, U_A) ≫ (U_{X'}, U_X, g)` against `(U_{X'}, v, g)`, raw. -/
def shiftSrcIso₂ : (𝟙 X' ⊗ₘ v) ⊗ₘ g ≅ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ≫ ((𝟙 X' ⊗ₘ 𝟙 X) ⊗ₘ g) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 X')) (ρ_ v))) (λ_ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X' ×ₘ v) (𝟙 X' ×ₘ 𝟙 X)) (Iso.refl (𝟙 A ≫ g))) ≪≫
    (tensorFun B).mapComp ((𝟙 X' ⊗ₘ v) ×ₘ 𝟙 A) ((𝟙 X' ⊗ₘ 𝟙 X) ×ₘ g)

/-- The target constraint of `a` at `(U_{X'}, v, U_A) ≫ (U_{X'}, U_X, g)` against `(U_{X'}, v, g)`, raw. -/
def shiftTgtIso₂ : (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 A)) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≅ 𝟙 X' ⊗ₘ (v ⊗ₘ g) :=
  (((tensorFun B).mapComp (𝟙 X' ×ₘ (v ⊗ₘ 𝟙 A)) (𝟙 X' ×ₘ (𝟙 X ⊗ₘ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X' ≫ 𝟙 X')) ((tensorFun B).mapComp (v ×ₘ 𝟙 A) (𝟙 X ×ₘ g)).symm)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 X')) ((tensorFun B).map₂Iso (Iso.prod (ρ_ v) (λ_ g))))

/-- `a_{(U_{X'}, v, g)}` as the pasting of `a_{(U_{X'}, U_{X₀}, g)}` (slot first) and `a_{(U_{X'}, v, U_I)}` (evaluator strand), with
the raw constraints: `StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells, transported along `(λ, λ, ρ)`. -/
theorem assocNat_shift_raw₁ :
    (assocNat (𝟙 X') v g).hom =
      (shiftSrcIso₁ (X' := X') v g).hom ▷ assoc X' X (unitObj B) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X') (𝟙 X₀) g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        assoc X' X₀ A ◁ (shiftTgtIso₁ (X' := X') v g).hom := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (𝟙 X' ×ₘ (𝟙 X₀ ×ₘ g)) (𝟙 X' ×ₘ (v ×ₘ 𝟙 (unitObj B)))
    ((λ_ (𝟙 X')).prod ((λ_ v).prod (ρ_ g)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X' ×ₘ (𝟙 X₀ ×ₘ g)) (𝟙 X' ×ₘ (v ×ₘ 𝟙 (unitObj B)))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  simp only [shiftSrcIso₁, shiftTgtIso₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `a_{(U_{X'}, v, g)}` as the pasting of `a_{(U_{X'}, v, U_A)}` (evaluator strand first) and `a_{(U_{X'}, U_X, g)}` (slot), raw. -/
theorem assocNat_shift_raw₂ :
    (assocNat (𝟙 X') v g).hom =
      (shiftSrcIso₂ (X' := X') v g).hom ▷ assoc X' X (unitObj B) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 X') (𝟙 X) g).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X') v (𝟙 A)).hom ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        assoc X' X₀ A ◁ (shiftTgtIso₂ (X' := X') v g).hom := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (𝟙 X' ×ₘ (v ×ₘ 𝟙 A)) (𝟙 X' ×ₘ (𝟙 X ×ₘ g))
    ((λ_ (𝟙 X')).prod ((ρ_ v).prod (λ_ g)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X' ×ₘ (v ×ₘ 𝟙 A)) (𝟙 X' ×ₘ (𝟙 X ×ₘ g))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  simp only [shiftSrcIso₂, shiftTgtIso₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The modification axiom of `ρ` read backwards: the inverse squares. -/
theorem rightTwoUnitor_naturality_inv {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (rightTwoUnitorTgtNat f g).inv ≫ ((f ⊗ₘ g) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X' Y').inv =
      (rightTwoUnitor X Y).inv ▷ (f ⊗ₘ g) ≫ (rightTwoUnitorSrcNat f g).inv := by
  have e : whiskerLeftIso ((f ⊗ₘ g) ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor X' Y') ≪≫ rightTwoUnitorTgtNat f g =
      rightTwoUnitorSrcNat f g ≪≫ whiskerRightIso (rightTwoUnitor X Y) (f ⊗ₘ g) :=
    Iso.ext (by simpa using rightTwoUnitor_naturality f g)
  have := congrArg Iso.inv e
  simpa only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv] using this

/-- The inverse of the target square of `ρ`'s naturality, letter by letter. -/
theorem rightTwoUnitorTgtNat_inv_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (rightTwoUnitorTgtNat f g).inv =
      (α_ _ _ _).hom ≫ assoc X Y (unitObj B) ◁ (whiskerNatLeft f (runitNat g)).inv ≫ (α_ _ _ _).inv ≫
        (assocNat f g (𝟙 (unitObj B))).inv ▷ (𝟙 X' ⊗ₘ runit Y') ≫ (α_ _ _ _).hom := by
  simp only [rightTwoUnitorTgtNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]

/-- The two ways of merging `(f ⊗ U_A) ⊙ (U_{X'} ⊗ g) ⊙ (h ⊗ U_I)` into `(f ⊙ h) ⊗ g` agree (the pseudofunctoriality of `⊗`). -/
theorem blockUnitMerge_compTensorRightId {X X' T A : B} (f : X ⟶ X') (h : X' ⟶ T) (g : A ⟶ unitObj B) :
    (α_ _ _ _).inv ≫ (blockUnitMerge f g).hom ▷ (h ⊗ₘ 𝟙 (unitObj B)) ≫ (compTensorRightId g f h).hom =
      (f ⊗ₘ 𝟙 A) ◁ (unitBlockMerge h g).hom ≫ (tensorIdCompRight g f h).hom := by
  simp only [blockUnitMerge, compTensorRightId, unitBlockMerge, tensorIdCompRight, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  erw [Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc,
    mapComp_inv_whiskerRight_comp_mapComp_inv_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · show (α_ f (𝟙 X') h).inv ≫ (ρ_ f).hom ▷ h ≫ 𝟙 (f ≫ h) = f ◁ (λ_ h).hom ≫ 𝟙 (f ≫ h)
    bicategory
  · show (α_ (𝟙 A) g (𝟙 (unitObj B))).inv ≫ (λ_ g).hom ▷ 𝟙 (unitObj B) ≫ (ρ_ g).hom = 𝟙 A ◁ (ρ_ g).hom ≫ (λ_ g).hom
    bicategory

variable {X' X₀ X A : B} (v : X₀ ⟶ X) (g : A ⟶ unitObj B)

/-- The source constraint `shiftSrcIso₁` with `k16Gen`'s unit constraint: `unitBlockMerge⁻¹` at `(U_{X'} ⊗ v, g)`. -/
theorem shiftSrcIso₁_tensorIdLeft :
    (shiftSrcIso₁ (X' := X') v g).hom ≫ (tensorIdLeft X' X₀ g).hom ▷ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) =
      (unitBlockMerge (𝟙 X' ⊗ₘ v) g).inv := by
  simp only [shiftSrcIso₁, tensorIdLeft, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (tensorFun B).map₂ ((λ_ (𝟙 X')).inv ×ₘ (λ_ v).inv) ≫ ((tensorFun B).mapComp (𝟙 X' ×ₘ 𝟙 X₀) (𝟙 X' ×ₘ v)).hom ≫
        ((tensorFun B).mapId (X', X₀)).hom ▷ (𝟙 X' ⊗ₘ v) = (λ_ (𝟙 X' ⊗ₘ v)).inv
    have hl := (tensorFun B).map₂_left_unitor (𝟙 X' ×ₘ v)
    have hl' : ((tensorFun B).mapComp (𝟙 X' ×ₘ 𝟙 X₀) (𝟙 X' ×ₘ v)).hom ≫ ((tensorFun B).mapId (X', X₀)).hom ▷ (𝟙 X' ⊗ₘ v) =
        (tensorFun B).map₂ (λ_ (𝟙 X' ×ₘ v)).hom ≫ (λ_ (𝟙 X' ⊗ₘ v)).inv := by
      erw [hl]; simp
    rw [hl', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ (𝟙 X')).inv ×ₘ (λ_ v).inv) ≫ (λ_ (𝟙 X' ×ₘ v)).hom = 𝟙 (𝟙 X' ×ₘ v) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]
  · show (ρ_ g).inv ≫ 𝟙 (g ≫ 𝟙 (unitObj B)) ≫ 𝟙 g ▷ 𝟙 (unitObj B) = (ρ_ g).inv
    simp

/-- The source constraint `shiftSrcIso₂` with `k16Gen`'s unit constraint: `blockUnitMerge⁻¹` at `(U_{X'} ⊗ v, g)`. -/
theorem shiftSrcIso₂_tensorIdLeft :
    (shiftSrcIso₂ (X' := X') v g).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (tensorIdLeft X' X g).hom =
      (blockUnitMerge (𝟙 X' ⊗ₘ v) g).inv := by
  simp only [shiftSrcIso₂, tensorIdLeft, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerLeft]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (tensorFun B).map₂ ((λ_ (𝟙 X')).inv ×ₘ (ρ_ v).inv) ≫ ((tensorFun B).mapComp (𝟙 X' ×ₘ v) (𝟙 X' ×ₘ 𝟙 X)).hom ≫
        (𝟙 X' ⊗ₘ v) ◁ ((tensorFun B).mapId (X', X)).hom = (ρ_ (𝟙 X' ⊗ₘ v)).inv
    have hr := (tensorFun B).map₂_right_unitor (𝟙 X' ×ₘ v)
    have hr' : ((tensorFun B).mapComp (𝟙 X' ×ₘ v) (𝟙 X' ×ₘ 𝟙 X)).hom ≫ (𝟙 X' ⊗ₘ v) ◁ ((tensorFun B).mapId (X', X)).hom =
        (tensorFun B).map₂ (ρ_ (𝟙 X' ×ₘ v)).hom ≫ (ρ_ (𝟙 X' ⊗ₘ v)).inv := by
      erw [hr]; simp
    rw [hr', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ (𝟙 X')).inv ×ₘ (ρ_ v).inv) ≫ (ρ_ (𝟙 X' ×ₘ v)).hom = 𝟙 (𝟙 X' ×ₘ v) :=
      Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]
  · show (λ_ g).inv ≫ 𝟙 (𝟙 A ≫ g) ≫ 𝟙 A ◁ 𝟙 g = (λ_ g).inv
    simp

/-- The target constraints: `U_{X'} ⊗ blockInterchange v g` followed by `shiftTgtIso₂` is `shiftTgtIso₁`. -/
theorem shiftTgtIso₁_hom_eq :
    (tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv ≫
        (shiftTgtIso₂ (X' := X') v g).hom =
      (shiftTgtIso₁ (X' := X') v g).hom := by
  simp only [shiftTgtIso₁, shiftTgtIso₂, tensorLeftComp, blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
  rw [cancel_epi]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [prod_comp]
    simp
  · show 𝟙 _ ≫ (((tensorFun B).mapComp (𝟙 X₀ ×ₘ g) (v ×ₘ 𝟙 (unitObj B))).inv ≫
        (tensorFun B).map₂ (((λ_ v).hom ×ₘ (ρ_ g).hom) ≫ ((ρ_ v).inv ×ₘ (λ_ g).inv)) ≫
        ((tensorFun B).mapComp (v ×ₘ 𝟙 A) (𝟙 X ×ₘ g)).hom) ≫ 𝟙 _ ≫
        ((tensorFun B).mapComp (v ×ₘ 𝟙 A) (𝟙 X ×ₘ g)).inv ≫ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ (λ_ g).hom) =
      ((tensorFun B).mapComp (𝟙 X₀ ×ₘ g) (v ×ₘ 𝟙 (unitObj B))).inv ≫ (tensorFun B).map₂ ((λ_ v).hom ×ₘ (ρ_ g).hom)
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [cancel_epi, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)

/-- `a_{(U,U,g)}⁻¹` then `a_{(U,v,U_I)}⁻¹` (the slot evaluated, then the evaluator strand) is `a_{(U_{X'},v,g)}⁻¹` between the raw
constraints — `assocNat_shift_raw₁` inverted. -/
theorem assocNat_shift_inv₁ :
    (assocNat (𝟙 X') (𝟙 X₀) g).inv ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc X' X₀ A ◁ (shiftTgtIso₁ (X' := X') v g).hom ≫ (assocNat (𝟙 X') v g).inv ≫
        (shiftSrcIso₁ (X' := X') v g).hom ▷ assoc X' X (unitObj B) := by
  have key : (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 X') (𝟙 X₀) g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      assoc X' X₀ A ◁ (shiftTgtIso₁ (X' := X') v g).hom =
      (shiftSrcIso₁ (X' := X') v g).inv ▷ assoc X' X (unitObj B) ≫ (assocNat (𝟙 X') v g).hom := by
    rw [assocNat_shift_raw₁ (X' := X') v g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 X') (𝟙 X₀) g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- `a_{(U,v,U_A)}⁻¹` then `a_{(U,U,g)}⁻¹` (the evaluator strand, then the slot) is `a_{(U_{X'},v,g)}⁻¹` between the raw constraints —
`assocNat_shift_raw₂` inverted. -/
theorem assocNat_shift_inv₂ :
    (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 X') (𝟙 X) g).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc X' X₀ A ◁ (shiftTgtIso₂ (X' := X') v g).hom ≫ (assocNat (𝟙 X') v g).inv ≫
        (shiftSrcIso₂ (X' := X') v g).hom ▷ assoc X' X (unitObj B) := by
  have key : (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 X') (𝟙 X) g).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 X') v (𝟙 A)).hom ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
      assoc X' X₀ A ◁ (shiftTgtIso₂ (X' := X') v g).hom =
      (shiftSrcIso₂ (X' := X') v g).inv ▷ assoc X' X (unitObj B) ≫ (assocNat (𝟙 X') v g).hom := by
    rw [assocNat_shift_raw₂ (X' := X') v g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 X') (𝟙 X) g).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 X') v (𝟙 A)).hom ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- **The slot cell `k16Gen` through the evaluator strand.** `k16Gen X' X₀ g` followed by the naturality of `a` at
`(U, v, U_I)` and `blockInterchange (U ⊗ v) g` equals `U_{X'} ⊗ blockInterchange v g`, the naturality of `a` at `(U, v, U_A)` and
`k16Gen X' X g`: both are `a_{(U_{X'}, v, g)}⁻¹` between the constraints (`assocNat_shift_inv₁`, `assocNat_shift_inv₂`,
`shiftSrcIso₁_tensorIdLeft`, `shiftSrcIso₂_tensorIdLeft`, `shiftTgtIso₁_eq`). -/
theorem k16Gen_evaluator_shift :
    (k16Gen X' X₀ g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange (𝟙 X' ⊗ₘ v) g).hom ▷ assoc X' X (unitObj B) =
      (α_ _ _ _).hom ≫
        assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫
        (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv := by
  have hC₂ : (tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv ≫
      (shiftTgtIso₂ (X' := X') v g).hom = (shiftTgtIso₁ (X' := X') v g).hom := by
    exact shiftTgtIso₁_hom_eq v g
  have hS₁ : (shiftSrcIso₁ (X' := X') v g).hom ≫ (tensorIdLeft X' X₀ g).hom ▷ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ≫
      (blockInterchange (𝟙 X' ⊗ₘ v) g).hom = (blockUnitMerge (𝟙 X' ⊗ₘ v) g).inv := by
    rw [← Category.assoc, shiftSrcIso₁_tensorIdLeft, blockInterchange, Iso.trans_hom, Iso.inv_hom_id_assoc, Iso.symm_hom]
  have hS₂ := shiftSrcIso₂_tensorIdLeft (X' := X') v g
  have hL : (k16Gen X' X₀ g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
      (blockInterchange (𝟙 X' ⊗ₘ v) g).hom ▷ assoc X' X (unitObj B) =
      (α_ _ _ _).hom ≫ assoc X' X₀ A ◁ (shiftTgtIso₁ (X' := X') v g).hom ≫ (assocNat (𝟙 X') v g).inv ≫
        (blockUnitMerge (𝟙 X' ⊗ₘ v) g).inv ▷ assoc X' X (unitObj B) := by
    calc _ = (assocNat (𝟙 X') (𝟙 X₀) g).inv ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
            (((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫
              (tensorIdLeft X' X₀ g).hom ▷ (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc X' X (unitObj B))) ≫
            (α_ _ _ _).inv ≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).hom ▷ assoc X' X (unitObj B) := by
          rw [whisker_exchange (tensorIdLeft X' X₀ g).hom (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv]
          simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = ((assocNat (𝟙 X') (𝟙 X₀) g).inv ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
            ((𝟙 X' ⊗ₘ 𝟙 X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv) ≫
            ((tensorIdLeft X' X₀ g).hom ▷ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).hom) ▷
              assoc X' X (unitObj B) := by
          bicategory
      _ = _ := by
          rw [assocNat_shift_inv₁ (X' := X') v g]
          simp only [Category.assoc, ← comp_whiskerRight]
          rw [hS₁]
  have hR : (α_ _ _ _).hom ≫
      assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫
      (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
      ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc X' X₀ A ◁ (shiftTgtIso₁ (X' := X') v g).hom ≫ (assocNat (𝟙 X') v g).inv ≫
        (blockUnitMerge (𝟙 X' ⊗ₘ v) g).inv ▷ assoc X' X (unitObj B) := by
    calc _ = (α_ _ _ _).hom ≫
            assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫
              (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫ (α_ _ _ _).inv ≫
            ((assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
              ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (assocNat (𝟙 X') (𝟙 X) g).inv ≫ (α_ _ _ _).inv) ≫
            (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (tensorIdLeft X' X g).hom) ▷ assoc X' X (unitObj B) := by
          simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = _ := by
          rw [assocNat_shift_inv₂ (X' := X') v g]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, ← whiskerLeft_comp, ← whiskerLeft_comp_assoc]
          rw [hS₂, hC₂]
  rw [hL, hR]

/-- **EV-S2u.** `evalGen` at the evaluator `(U_{X'} ⊗ v) ⊙ u`: `v` moves from the evaluator into the slot (`U_{X'} ⊗ runitNat v⁻¹`,
`U_{X'} ⊗ blockInterchange v g`, the naturality of `a` at `(U_{X'}, v, U_A)`), then `evalGen u g`, then the merge `tensorIdCompRight`.
Proof: `runitNat_comp_inv`, `unitBlockMerge_comp_left`, the modification axiom of `ρ` at `(U_{X'}, v)` (`rightTwoUnitor_naturality_inv`),
`k16Gen_evaluator_shift` (the slot cell through the evaluator strand), `blockUnitMerge_compTensorRightId` (the merges), and two whisker exchanges. -/
theorem evalGen_comp_evaluator {X' X₀ X T A : B} (v : X₀ ⟶ X) (u : X' ⊗ X ⟶ T) (g : A ⟶ unitObj B) :
    evalGen ((𝟙 X' ⊗ₘ v) ≫ u) g =
      𝟙 _ ⊗≫
        assoc X' X₀ A ◁ ((𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g)) ◁
          (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫
            (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u)) ⊗≫
        assoc X' X₀ A ◁ (((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫
            (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
        (assocNat (𝟙 X') v (𝟙 A)).inv ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
        ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ evalGen u g ⊗≫
        (tensorIdCompRight g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
  have hρ : (rightTwoUnitor X' X₀).inv ▷ (𝟙 X' ⊗ₘ v) ≫ (runitNat (𝟙 X' ⊗ₘ v)).inv =
      (α_ _ _ _).hom ≫ assoc X' X₀ (unitObj B) ◁ ((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ▷ (𝟙 X' ⊗ₘ runit X) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X' X).inv := by
    have h0 := rightTwoUnitor_naturality_inv (𝟙 X') v
    rw [rightTwoUnitorTgtNat_inv_eq, whiskerNatLeft_id_inv] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  have hK := k16Gen_evaluator_shift (X' := X') v g
  have hT := blockUnitMerge_compTensorRightId (𝟙 X' ⊗ₘ v) u g
  have hbI : (blockInterchange (𝟙 X' ⊗ₘ v) g).inv ≫ (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom = (blockUnitMerge (𝟙 X' ⊗ₘ v) g).hom := by
    simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [evalGen]
  rw [runitNat_comp_inv, unitBlockMerge_comp_left]
  calc _ = 𝟙 _ ⊗≫ (k16Gen X' X₀ g).hom ▷ ((𝟙 X' ⊗ₘ runit X₀) ≫ (𝟙 X' ⊗ₘ v) ≫ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((rightTwoUnitor X' X₀).inv ▷ (𝟙 X' ⊗ₘ v) ≫ (runitNat (𝟙 X' ⊗ₘ v)).inv) ▷ u) ⊗≫
          (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((tensorRightComp (𝟙 X' ⊗ₘ v) u (unitObj B)).hom ≫ (tensorRightComp (𝟙 X' ⊗ₘ v) u (unitObj B)).inv) ▷ runit T) ⊗≫
          (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k16Gen X' X₀ g).hom ▷ (((𝟙 X' ⊗ₘ runit X₀) ≫ (𝟙 X' ⊗ₘ v)) ≫ u) ≫ ((𝟙 (X' ⊗ X₀) ⊗ₘ g) ≫ assoc X' X₀ (unitObj B)) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u)) ⊗≫
          (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ▷ (𝟙 X' ⊗ₘ runit X) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X' X).inv) ▷ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv) ⊗≫
          (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, hρ]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ≫ (k16Gen X' X₀ g).hom ▷ (((𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ u)) ⊗≫
          (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ▷ (𝟙 X' ⊗ₘ runit X) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X' X).inv) ▷ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv) ⊗≫
          (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k16Gen X' X₀ g).hom (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u)]
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫
          ((k16Gen X' X₀ g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (((blockInterchange (𝟙 X' ⊗ₘ v) g).hom ≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).inv) ▷ (assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor X' X).inv ▷ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv ⊗≫ (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫ ((k16Gen X' X₀ g).hom ▷ (𝟙 X' ⊗ₘ (v ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ (assocNat (𝟙 X') v (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).hom ▷ assoc X' X (unitObj B)) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).inv ▷ (assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor X' X).inv ▷ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv ⊗≫ (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).inv ▷ (assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor X' X).inv ▷ u) ⊗≫ (𝟙 (X' ⊗ X₀) ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv ⊗≫ (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          ((blockInterchange (𝟙 X' ⊗ₘ v) g).inv ▷ ((assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ u) ≫ ((𝟙 (X' ⊗ X₀) ⊗ₘ g) ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 (unitObj B))) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv)) ⊗≫
          (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          ((((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ≫ (𝟙 (X' ⊗ X) ⊗ₘ g)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ≫ (blockInterchange (𝟙 X' ⊗ₘ v) g).inv ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T)) ⊗≫
          (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (blockInterchange (𝟙 X' ⊗ₘ v) g).inv ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv)]
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫ (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ≫ (𝟙 (X' ⊗ X) ⊗ₘ g)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ⊗≫
          ((α_ _ _ _).inv ≫ ((blockInterchange (𝟙 X' ⊗ₘ v) g).inv ≫ (unitBlockMerge (𝟙 X' ⊗ₘ v) g).hom) ▷ (u ⊗ₘ 𝟙 (unitObj B)) ≫ (compTensorRightId g (𝟙 X' ⊗ₘ v) u).hom) ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc X' X₀ A ≫ (𝟙 X' ⊗ₘ (𝟙 X₀ ⊗ₘ g))) ◁ (((tensorLeftComp X' (runit X₀) v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (runitNat v).inv) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 (unitObj B)) (runit X)).inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assoc X' X₀ A ◁ ((tensorLeftComp X' (𝟙 X₀ ⊗ₘ g) (v ⊗ₘ 𝟙 (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (blockInterchange v g).hom) ≫ (tensorLeftComp X' (v ⊗ₘ 𝟙 A) (𝟙 X ⊗ₘ g)).inv) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X') v (𝟙 A)).inv ▷ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (k16Gen X' X g).hom ≫ (α_ _ _ _).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫ (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ≫ (𝟙 (X' ⊗ X) ⊗ₘ g)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ⊗≫
          (((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 A) ◁ (unitBlockMerge u g).hom ≫ (tensorIdCompRight g (𝟙 X' ⊗ₘ v) u).hom) ▷ runit T ⊗≫ 𝟙 _ := by
        rw [hbI, hT]
    _ = _ := by
        bicategory

end Weak

end Cattrace.MonoidalBicategory
