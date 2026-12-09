import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeCompLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.ComponentModification

/-!
# `evalGenMirror` at a composite evaluator `(U_{X'} ⊗ v) ⊙ u` (EV-S2u)

For the evaluation link (`EVAL_LINK_PLAN.md` §5e): the S2 decomposition of rightB's `evalGenMirror` in its evaluator, for an evaluator of the
form `(U_{X'} ⊗ v) ⊙ u` with `v : X₀ ⟶ X` and `u : X' ⊗ X ⟶ T` (`evalGen_comp_evaluator_mirror`). The `v` is peeled off the evaluator and
carried to the slot: `U_{X'} ⊗ (r_{X₀} ⊙ v ⟶ (v ⊗ U_I) ⊙ r_X)` (`lunitNat v⁻¹`), `U_{X'} ⊗ ((U_{X₀} ⊗ g) ⊙ (v ⊗ U_I) ⟶ (v ⊗ U_A) ⊙ (U_X ⊗ g))`
(`blockInterchange v g`), the naturality of `a` at `(U_{X'}, v, U_A)`, then `evalGenMirror u g` and the merge `tensorIdCompLeft`.

The proof: `runitNat_comp_inv_mirror`, `blockUnitMerge_comp_right`, the modification axiom of `ρ` at `(U_{X'}, v)` read backwards
(`rightTwoUnitor_naturality_inv_mirror`, `rightTwoUnitorTgtNat_inv_eq_mirror`, `whiskerNatRight_id_inv_weak`), the merges `blockUnitMerge_compTensorRightId_mirror`
(the pseudofunctoriality of `⊗`), and the content `k16Gen_evaluator_shift_mirror`: the slot cell `k6Gen X' X₀ g` through the evaluator strand —
both sides are `a_{(U_{X'}, v, g)}⁻¹` between unit constraints, by `StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells
`(U, U, g) ≫ (U, v, U_I)` and `(U, v, U_A) ≫ (U, U, g)` (`assocNat_shift_raw₁_mirror/₂`, inverted as `assocNat_shift_inv₁_mirror/₂`) with the raw
constraints identified (`shiftSrcIso₁_tensorIdLeft_mirror`, `shiftSrcIso₂_tensorIdLeft_mirror`, `shiftTgtIso₁_hom_eq_mirror`: the pseudofunctor unit axioms
`map₂_left_unitor`, `map₂_right_unitor` of `⊗`). Generic helpers for any pseudofunctor: the compositor against whiskered 2-cells and the
associator, inverse forms. Binders: the weakest class that has the cells. G2 hand et, 2026-11-14.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory


section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `U_Y ⊗ −` on a square, inverse: the tensorator conjugate of `⊗` applied to `(U, square⁻¹)`. -/
theorem whiskerNatRight_id_inv_weak (Y : B) {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatRight n (𝟙 Y)).inv =
      (tensorRightComp s y Y).hom ≫ (tensorFun B).map₂ (n.inv ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp x s' Y).inv := by
  simp only [tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

variable {X' X₀ X A : B} (v : X₀ ⟶ X) (g : A ⟶ unitObj B)

/-- The source constraint of `a` at `(U_{X'}, U_{X₀}, g) ≫ (U_{X'}, v, U_I)` against `(U_{X'}, v, g)`, raw. -/
def shiftSrcIso₁Mirror : g ⊗ₘ (v ⊗ₘ 𝟙 X') ≅ (g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ≫ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) :=
  ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) ((tensorFun B).map₂Iso (Iso.prod (λ_ v) (λ_ (𝟙 X')))))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (g ≫ 𝟙 (unitObj B))) ((tensorFun B).mapComp (𝟙 X₀ ×ₘ 𝟙 X') (v ×ₘ 𝟙 X'))) ≪≫
    (tensorFun B).mapComp (g ×ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) (𝟙 (unitObj B) ×ₘ (v ⊗ₘ 𝟙 X'))

/-- The target constraint of `a` at `(U_{X'}, U_{X₀}, g) ≫ (U_{X'}, v, U_I)` against `(U_{X'}, v, g)`, raw. -/
def shiftTgtIso₁Mirror : ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X') ≫ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≅ (g ⊗ₘ v) ⊗ₘ 𝟙 X' :=
  (((tensorFun B).mapComp ((g ⊗ₘ 𝟙 X₀) ×ₘ 𝟙 X') ((𝟙 (unitObj B) ⊗ₘ v) ×ₘ 𝟙 X')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (g ×ₘ 𝟙 X₀) (𝟙 (unitObj B) ×ₘ v)).symm (Iso.refl (𝟙 X' ≫ 𝟙 X')))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) (λ_ v))) (λ_ (𝟙 X')))

/-- The source constraint of `a` at `(U_{X'}, v, U_A) ≫ (U_{X'}, U_X, g)` against `(U_{X'}, v, g)`, raw. -/
def shiftSrcIso₂Mirror : g ⊗ₘ (v ⊗ₘ 𝟙 X') ≅ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (g ⊗ₘ (𝟙 X ⊗ₘ 𝟙 X')) :=
  ((tensorFun B).map₂Iso (Iso.prod (λ_ g) ((tensorFun B).map₂Iso (Iso.prod (ρ_ v) (λ_ (𝟙 X')))))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ≫ g)) ((tensorFun B).mapComp (v ×ₘ 𝟙 X') (𝟙 X ×ₘ 𝟙 X'))) ≪≫
    (tensorFun B).mapComp (𝟙 A ×ₘ (v ⊗ₘ 𝟙 X')) (g ×ₘ (𝟙 X ⊗ₘ 𝟙 X'))

/-- The target constraint of `a` at `(U_{X'}, v, U_A) ≫ (U_{X'}, U_X, g)` against `(U_{X'}, v, g)`, raw. -/
def shiftTgtIso₂Mirror : ((𝟙 A ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≅ (g ⊗ₘ v) ⊗ₘ 𝟙 X' :=
  (((tensorFun B).mapComp ((𝟙 A ⊗ₘ v) ×ₘ 𝟙 X') ((g ⊗ₘ 𝟙 X) ×ₘ 𝟙 X')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 A ×ₘ v) (g ×ₘ 𝟙 X)).symm (Iso.refl (𝟙 X' ≫ 𝟙 X')))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ g) (ρ_ v))) (λ_ (𝟙 X')))

/-- `a_{(U_{X'}, v, g)}` as the pasting of `a_{(U_{X'}, U_{X₀}, g)}` (slot first) and `a_{(U_{X'}, v, U_I)}` (evaluator strand), with
the raw constraints: `StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells, transported along `(λ, λ, ρ)`. -/
theorem assocNat_shift_raw₁_mirror :
    (assocInvNat g v (𝟙 X')).hom =
      (shiftSrcIso₁Mirror (X' := X') v g).hom ▷ assocInv (unitObj B) X X' ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat g (𝟙 X₀) (𝟙 X')).hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        assocInv A X₀ X' ◁ (shiftTgtIso₁Mirror (X' := X') v g).hom := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (g ×ₘ (𝟙 X₀ ×ₘ 𝟙 X')) (𝟙 (unitObj B) ×ₘ (v ×ₘ 𝟙 X'))
    ((ρ_ g).prod ((λ_ v).prod (λ_ (𝟙 X'))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (g ×ₘ (𝟙 X₀ ×ₘ 𝟙 X')) (𝟙 (unitObj B) ×ₘ (v ×ₘ 𝟙 X'))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  simp only [shiftSrcIso₁Mirror, shiftTgtIso₁Mirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `a_{(U_{X'}, v, g)}` as the pasting of `a_{(U_{X'}, v, U_A)}` (evaluator strand first) and `a_{(U_{X'}, U_X, g)}` (slot), raw. -/
theorem assocNat_shift_raw₂_mirror :
    (assocInvNat g v (𝟙 X')).hom =
      (shiftSrcIso₂Mirror (X' := X') v g).hom ▷ assocInv (unitObj B) X X' ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (assocInvNat g (𝟙 X) (𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 A) v (𝟙 X')).hom ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        assocInv A X₀ X' ◁ (shiftTgtIso₂Mirror (X' := X') v g).hom := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (𝟙 A ×ₘ (v ×ₘ 𝟙 X')) (g ×ₘ (𝟙 X ×ₘ 𝟙 X'))
    ((λ_ g).prod ((ρ_ v).prod (λ_ (𝟙 X'))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 A ×ₘ (v ×ₘ 𝟙 X')) (g ×ₘ (𝟙 X ×ₘ 𝟙 X'))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  simp only [shiftSrcIso₂Mirror, shiftTgtIso₂Mirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- The naturality of the source transformation of `leftTwoUnitorAssocInv` at `(g, f)`: `L` at `g ⊗ f`
(the mirror of `rightTwoUnitorSrcNat f g = runitNat (f ⊗ g)`). -/
abbrev leftTwoUnitorAssocInvSrcNat {X X' Y Y' : B} (g : Y ⟶ Y') (f : X ⟶ X') :
    (𝟙 (unitObj B) ⊗ₘ (g ⊗ₘ f)) ≫ lunit (Y' ⊗ X') ≅ lunit (Y ⊗ X) ≫ (g ⊗ₘ f) :=
  lunitNat (g ⊗ₘ f)

/-- The naturality of the target transformation of `leftTwoUnitorAssocInv` at `(g, f)`: `a•` at `(U_I, g, f)` then `L` at `g` under
`− ⊗ f` (the mirror of `rightTwoUnitorTgtNat f g = compNat (assocNat f g U) (whiskerNatLeft f (runitNat g))`). -/
def leftTwoUnitorAssocInvTgtNat {X X' Y Y' : B} (g : Y ⟶ Y') (f : X ⟶ X') :
    (𝟙 (unitObj B) ⊗ₘ (g ⊗ₘ f)) ≫ (assocInv (unitObj B) Y' X' ≫ (lunit Y' ⊗ₘ 𝟙 X')) ≅
      (assocInv (unitObj B) Y X ≫ (lunit Y ⊗ₘ 𝟙 X)) ≫ (g ⊗ₘ f) :=
  compNat (assocInvNat (𝟙 (unitObj B)) g f) (whiskerNatRight (lunitNat g) f)

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The modification axiom of `leftTwoUnitorAssocInv` at `(g, f)` (the weak twin of BrickNatSink's `leftTwoUnitorAssocInv_isModif_strand`):
`λ`'s axiom under `a•` with the counit of `a` at `(U_I, g, f)`; the mirror of `rightTwoUnitor_naturality`. -/
theorem leftTwoUnitorAssocInv_isModif_strand_weak {r r₂ T T₂ : B} (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif (compNat (assocInvNat (𝟙 (unitObj B)) g k) (whiskerNatRight (lunitNat g) k))
      (lunitNat (g ⊗ₘ k)) (leftTwoUnitorAssocInv r₂ T₂).hom (leftTwoUnitorAssocInv r T).hom := by
  have h := leftTwoUnitor_isModif g k
  unfold leftTwoUnitorSrcNat leftTwoUnitorTgtNat at h
  unfold leftTwoUnitorAssocInv
  exact (h.whiskerLeft (assocInvNat (𝟙 (unitObj B)) g k)).comp
    ((IsModif.associator_inv _ _ _).comp
      (((assocCounit_isModif (𝟙 (unitObj B)) g k).whiskerRight _).comp (IsModif.leftUnitor _)))

/-- The modification axiom of `ρ` read backwards: the inverse squares. -/
theorem rightTwoUnitor_naturality_inv_mirror {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (leftTwoUnitorAssocInvTgtNat g f).inv ≫ (𝟙 (unitObj B) ⊗ₘ (g ⊗ₘ f)) ◁ (leftTwoUnitorAssocInv Y' X').hom =
      (leftTwoUnitorAssocInv Y X).hom ▷ (g ⊗ₘ f) ≫ (leftTwoUnitorAssocInvSrcNat g f).inv := by
  have h := leftTwoUnitorAssocInv_isModif_strand_weak g f
  unfold IsModif at h
  simp only [leftTwoUnitorAssocInvTgtNat, leftTwoUnitorAssocInvSrcNat]
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse of the target square of `ρ`'s naturality, letter by letter. -/
theorem rightTwoUnitorTgtNat_inv_eq_mirror {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (leftTwoUnitorAssocInvTgtNat g f).inv =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) Y X ◁ (whiskerNatRight (lunitNat g) f).inv ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 (unitObj B)) g f).inv ▷ (lunit Y' ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom := by
  simp only [leftTwoUnitorAssocInvTgtNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]

/-- The two ways of merging `(f ⊗ U_A) ⊙ (U_{X'} ⊗ g) ⊙ (h ⊗ U_I)` into `(f ⊙ h) ⊗ g` agree (the pseudofunctoriality of `⊗`). -/
theorem blockUnitMerge_compTensorRightId_mirror {X X' T A : B} (f : X ⟶ X') (h : X' ⟶ T) (g : A ⟶ unitObj B) :
    (α_ _ _ _).inv ≫ (unitBlockMerge g f).hom ▷ (𝟙 (unitObj B) ⊗ₘ h) ≫ (compTensorLeftId g f h).hom =
      (𝟙 A ⊗ₘ f) ◁ (blockUnitMerge g h).hom ≫ (tensorIdCompLeft g f h).hom := by
  simp only [unitBlockMerge, compTensorLeftId, blockUnitMerge, tensorIdCompLeft, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  erw [Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc,
    mapComp_inv_whiskerRight_comp_mapComp_inv_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · show (α_ (𝟙 A) g (𝟙 (unitObj B))).inv ≫ (λ_ g).hom ▷ 𝟙 (unitObj B) ≫ (ρ_ g).hom = 𝟙 A ◁ (ρ_ g).hom ≫ (λ_ g).hom
    bicategory
  · show (α_ f (𝟙 X') h).inv ≫ (ρ_ f).hom ▷ h ≫ 𝟙 (f ≫ h) = f ◁ (λ_ h).hom ≫ 𝟙 (f ≫ h)
    bicategory

variable {X' X₀ X A : B} (v : X₀ ⟶ X) (g : A ⟶ unitObj B)

/-- The source constraint `shiftSrcIso₁Mirror` with `k6Gen`'s unit constraint: `blockUnitMerge⁻¹` at `(U_{X'} ⊗ v, g)`. -/
theorem shiftSrcIso₁_tensorIdLeft_mirror :
    (shiftSrcIso₁Mirror (X' := X') v g).hom ≫ (tensorIdRight g X₀ X').hom ▷ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) =
      (blockUnitMerge g (v ⊗ₘ 𝟙 X')).inv := by
  simp only [shiftSrcIso₁Mirror, tensorIdRight, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (ρ_ g).inv ≫ 𝟙 (g ≫ 𝟙 (unitObj B)) ≫ 𝟙 g ▷ 𝟙 (unitObj B) = (ρ_ g).inv
    simp
  · show (tensorFun B).map₂ ((λ_ v).inv ×ₘ (λ_ (𝟙 X')).inv) ≫ ((tensorFun B).mapComp (𝟙 X₀ ×ₘ 𝟙 X') (v ×ₘ 𝟙 X')).hom ≫
        ((tensorFun B).mapId (X₀, X')).hom ▷ (v ⊗ₘ 𝟙 X') = (λ_ (v ⊗ₘ 𝟙 X')).inv
    have hl := (tensorFun B).map₂_left_unitor (v ×ₘ 𝟙 X')
    have hl' : ((tensorFun B).mapComp (𝟙 X₀ ×ₘ 𝟙 X') (v ×ₘ 𝟙 X')).hom ≫ ((tensorFun B).mapId (X₀, X')).hom ▷ (v ⊗ₘ 𝟙 X') =
        (tensorFun B).map₂ (λ_ (v ×ₘ 𝟙 X')).hom ≫ (λ_ (v ⊗ₘ 𝟙 X')).inv := by
      erw [hl]; simp
    rw [hl', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ v).inv ×ₘ (λ_ (𝟙 X')).inv) ≫ (λ_ (v ×ₘ 𝟙 X')).hom = 𝟙 (v ×ₘ 𝟙 X') := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]

/-- The source constraint `shiftSrcIso₂Mirror` with `k6Gen`'s unit constraint: `unitBlockMerge⁻¹` at `(U_{X'} ⊗ v, g)`. -/
theorem shiftSrcIso₂_tensorIdLeft_mirror :
    (shiftSrcIso₂Mirror (X' := X') v g).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (tensorIdRight g X X').hom =
      (unitBlockMerge g (v ⊗ₘ 𝟙 X')).inv := by
  simp only [shiftSrcIso₂Mirror, tensorIdRight, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerLeft]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (λ_ g).inv ≫ 𝟙 (𝟙 A ≫ g) ≫ 𝟙 A ◁ 𝟙 g = (λ_ g).inv
    simp
  · show (tensorFun B).map₂ ((ρ_ v).inv ×ₘ (λ_ (𝟙 X')).inv) ≫ ((tensorFun B).mapComp (v ×ₘ 𝟙 X') (𝟙 X ×ₘ 𝟙 X')).hom ≫
        (v ⊗ₘ 𝟙 X') ◁ ((tensorFun B).mapId (X, X')).hom = (ρ_ (v ⊗ₘ 𝟙 X')).inv
    have hr := (tensorFun B).map₂_right_unitor (v ×ₘ 𝟙 X')
    have hr' : ((tensorFun B).mapComp (v ×ₘ 𝟙 X') (𝟙 X ×ₘ 𝟙 X')).hom ≫ (v ⊗ₘ 𝟙 X') ◁ ((tensorFun B).mapId (X, X')).hom =
        (tensorFun B).map₂ (ρ_ (v ×ₘ 𝟙 X')).hom ≫ (ρ_ (v ⊗ₘ 𝟙 X')).inv := by
      erw [hr]; simp
    rw [hr', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((ρ_ v).inv ×ₘ (λ_ (𝟙 X')).inv) ≫ (ρ_ (v ×ₘ 𝟙 X')).hom = 𝟙 (v ×ₘ 𝟙 X') :=
      Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]

/-- The target constraints: `U_{X'} ⊗ blockInterchange v g` followed by `shiftTgtIso₂Mirror` is `shiftTgtIso₁Mirror`. -/
theorem shiftTgtIso₁_hom_eq_mirror :
    (tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫
        (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv ≫
        (shiftTgtIso₂Mirror (X' := X') v g).hom =
      (shiftTgtIso₁Mirror (X' := X') v g).hom := by
  simp only [shiftTgtIso₁Mirror, shiftTgtIso₂Mirror, tensorRightComp, blockInterchange, blockUnitMerge, unitBlockMerge, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
  rw [cancel_epi]
  congr 1
  refine Prod.ext ?_ ?_
  · show 𝟙 _ ≫ (((tensorFun B).mapComp (g ×ₘ 𝟙 X₀) (𝟙 (unitObj B) ×ₘ v)).inv ≫
        (tensorFun B).map₂ (((ρ_ g).hom ×ₘ (λ_ v).hom) ≫ ((λ_ g).inv ×ₘ (ρ_ v).inv)) ≫
        ((tensorFun B).mapComp (𝟙 A ×ₘ v) (g ×ₘ 𝟙 X)).hom) ≫ 𝟙 _ ≫
        ((tensorFun B).mapComp (𝟙 A ×ₘ v) (g ×ₘ 𝟙 X)).inv ≫ (tensorFun B).map₂ ((λ_ g).hom ×ₘ (ρ_ v).hom) =
      ((tensorFun B).mapComp (g ×ₘ 𝟙 X₀) (𝟙 (unitObj B) ×ₘ v)).inv ≫ (tensorFun B).map₂ ((ρ_ g).hom ×ₘ (λ_ v).hom)
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [cancel_epi, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  · simp only [prod_comp]
    simp

/-- `a_{(U,U,g)}⁻¹` then `a_{(U,v,U_I)}⁻¹` (the slot evaluated, then the evaluator strand) is `a_{(U_{X'},v,g)}⁻¹` between the raw
constraints — `assocNat_shift_raw₁_mirror` inverted. -/
theorem assocNat_shift_inv₁_mirror :
    (assocInvNat g (𝟙 X₀) (𝟙 X')).inv ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ (shiftTgtIso₁Mirror (X' := X') v g).hom ≫ (assocInvNat g v (𝟙 X')).inv ≫
        (shiftSrcIso₁Mirror (X' := X') v g).hom ▷ assocInv (unitObj B) X X' := by
  have key : (α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat g (𝟙 X₀) (𝟙 X')).hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
      assocInv A X₀ X' ◁ (shiftTgtIso₁Mirror (X' := X') v g).hom =
      (shiftSrcIso₁Mirror (X' := X') v g).inv ▷ assocInv (unitObj B) X X' ≫ (assocInvNat g v (𝟙 X')).hom := by
    rw [assocNat_shift_raw₁_mirror (X' := X') v g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat g (𝟙 X₀) (𝟙 X')).hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X'))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- `a_{(U,v,U_A)}⁻¹` then `a_{(U,U,g)}⁻¹` (the evaluator strand, then the slot) is `a_{(U_{X'},v,g)}⁻¹` between the raw constraints —
`assocNat_shift_raw₂_mirror` inverted. -/
theorem assocNat_shift_inv₂_mirror :
    (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (assocInvNat g (𝟙 X) (𝟙 X')).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ (shiftTgtIso₂Mirror (X' := X') v g).hom ≫ (assocInvNat g v (𝟙 X')).inv ≫
        (shiftSrcIso₂Mirror (X' := X') v g).hom ▷ assocInv (unitObj B) X X' := by
  have key : (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (assocInvNat g (𝟙 X) (𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat (𝟙 A) v (𝟙 X')).hom ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
      assocInv A X₀ X' ◁ (shiftTgtIso₂Mirror (X' := X') v g).hom =
      (shiftSrcIso₂Mirror (X' := X') v g).inv ▷ assocInv (unitObj B) X X' ≫ (assocInvNat g v (𝟙 X')).hom := by
    rw [assocNat_shift_raw₂_mirror (X' := X') v g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (assocInvNat g (𝟙 X) (𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat (𝟙 A) v (𝟙 X')).hom ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X'))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- **The slot cell `k6Gen` through the evaluator strand.** `k6Gen X' X₀ g` followed by the naturality of `a` at
`(U, v, U_I)` and `blockInterchange (U ⊗ v) g` equals `U_{X'} ⊗ blockInterchange v g`, the naturality of `a` at `(U, v, U_A)` and
`k6Gen X' X g`: both are `a_{(U_{X'}, v, g)}⁻¹` between the constraints (`assocNat_shift_inv₁_mirror`, `assocNat_shift_inv₂_mirror`,
`shiftSrcIso₁_tensorIdLeft_mirror`, `shiftSrcIso₂_tensorIdLeft_mirror`, `shiftTgtIso₁_eq`). -/
theorem k16Gen_evaluator_shift_mirror :
    (k6Gen g X₀ X').hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange g (v ⊗ₘ 𝟙 X')).inv ▷ assocInv (unitObj B) X X' =
      (α_ _ _ _).hom ≫
        assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫
          (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫
        (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv := by
  have hC₂ : (tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫
      (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv ≫
      (shiftTgtIso₂Mirror (X' := X') v g).hom = (shiftTgtIso₁Mirror (X' := X') v g).hom := by
    exact shiftTgtIso₁_hom_eq_mirror v g
  have hS₁ : (shiftSrcIso₁Mirror (X' := X') v g).hom ≫ (tensorIdRight g X₀ X').hom ▷ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫
      (blockInterchange g (v ⊗ₘ 𝟙 X')).inv = (unitBlockMerge g (v ⊗ₘ 𝟙 X')).inv := by
    rw [← Category.assoc, shiftSrcIso₁_tensorIdLeft_mirror, blockInterchange, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id_assoc]
  have hS₂ := shiftSrcIso₂_tensorIdLeft_mirror (X' := X') v g
  have hL : (k6Gen g X₀ X').hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
      (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫ (α_ _ _ _).inv ≫
      (blockInterchange g (v ⊗ₘ 𝟙 X')).inv ▷ assocInv (unitObj B) X X' =
      (α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ (shiftTgtIso₁Mirror (X' := X') v g).hom ≫ (assocInvNat g v (𝟙 X')).inv ≫
        (unitBlockMerge g (v ⊗ₘ 𝟙 X')).inv ▷ assocInv (unitObj B) X X' := by
    calc _ = (assocInvNat g (𝟙 X₀) (𝟙 X')).inv ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
            ((g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫
              (tensorIdRight g X₀ X').hom ▷ ((𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ assocInv (unitObj B) X X')) ≫
            (α_ _ _ _).inv ≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).inv ▷ assocInv (unitObj B) X X' := by
          rw [whisker_exchange (tensorIdRight g X₀ X').hom (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv]
          simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = ((assocInvNat g (𝟙 X₀) (𝟙 X')).inv ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
            (g ⊗ₘ (𝟙 X₀ ⊗ₘ 𝟙 X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫ (α_ _ _ _).inv) ≫
            ((tensorIdRight g X₀ X').hom ▷ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).inv) ▷
              assocInv (unitObj B) X X' := by
          bicategory
      _ = _ := by
          rw [assocNat_shift_inv₁_mirror (X' := X') v g]
          simp only [Category.assoc, ← comp_whiskerRight]
          rw [hS₁]
  have hR : (α_ _ _ _).hom ≫
      assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫
        (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫
      (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
      (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ (shiftTgtIso₁Mirror (X' := X') v g).hom ≫ (assocInvNat g v (𝟙 X')).inv ≫
        (unitBlockMerge g (v ⊗ₘ 𝟙 X')).inv ▷ assocInv (unitObj B) X X' := by
    calc _ = (α_ _ _ _).hom ≫
            assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫
              (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫ (α_ _ _ _).inv ≫
            ((assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
              (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (assocInvNat g (𝟙 X) (𝟙 X')).inv ≫ (α_ _ _ _).inv) ≫
            ((𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (tensorIdRight g X X').hom) ▷ assocInv (unitObj B) X X' := by
          simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = _ := by
          rw [assocNat_shift_inv₂_mirror (X' := X') v g]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, ← whiskerLeft_comp, ← whiskerLeft_comp_assoc]
          rw [hS₂, hC₂]
  rw [hL, hR]

/-- **EV-S2u.** `evalGenMirror` at the evaluator `(U_{X'} ⊗ v) ⊙ u`: `v` moves from the evaluator into the slot (`U_{X'} ⊗ lunitNat v⁻¹`,
`U_{X'} ⊗ blockInterchange v g`, the naturality of `a` at `(U_{X'}, v, U_A)`), then `evalGenMirror u g`, then the merge `tensorIdCompLeft`.
Proof: `runitNat_comp_inv_mirror`, `blockUnitMerge_comp_right`, the modification axiom of `ρ` at `(U_{X'}, v)` (`rightTwoUnitor_naturality_inv_mirror`),
`k16Gen_evaluator_shift_mirror` (the slot cell through the evaluator strand), `blockUnitMerge_compTensorRightId_mirror` (the merges), and two whisker exchanges. -/
theorem evalGen_comp_evaluator_mirror {X' X₀ X T A : B} (v : X₀ ⟶ X) (u : X ⊗ X' ⟶ T) (g : A ⟶ unitObj B) :
    evalGenMirror ((v ⊗ₘ 𝟙 X') ≫ u) g =
      𝟙 _ ⊗≫
        assocInv A X₀ X' ◁ (((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X') ◁
          (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫
            (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u)) ⊗≫
        assocInv A X₀ X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫
            (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫
            (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
        (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ (((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
        (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ evalGenMirror u g ⊗≫
        (tensorIdCompLeft g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  have hρ : (leftTwoUnitorAssocInv X₀ X').hom ▷ (v ⊗ₘ 𝟙 X') ≫ (lunitNat (v ⊗ₘ 𝟙 X')).inv =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) X₀ X' ◁ ((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ▷ (lunit X ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (leftTwoUnitorAssocInv X X').hom := by
    have h0 := rightTwoUnitor_naturality_inv_mirror (𝟙 X') v
    rw [rightTwoUnitorTgtNat_inv_eq_mirror, whiskerNatRight_id_inv_weak] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  have hK := k16Gen_evaluator_shift_mirror (X' := X') v g
  have hT := blockUnitMerge_compTensorRightId_mirror (v ⊗ₘ 𝟙 X') u g
  have hbI : (blockInterchange g (v ⊗ₘ 𝟙 X')).hom ≫ (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom = (unitBlockMerge g (v ⊗ₘ 𝟙 X')).hom := by
    simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [evalGenMirror]
  rw [runitNat_comp_inv_mirror, blockUnitMerge_comp_right]
  calc _ = 𝟙 _ ⊗≫ (k6Gen g X₀ X').hom ▷ ((lunit X₀ ⊗ₘ 𝟙 X') ≫ (v ⊗ₘ 𝟙 X') ≫ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (((leftTwoUnitorAssocInv X₀ X').hom ▷ (v ⊗ₘ 𝟙 X') ≫ (lunitNat (v ⊗ₘ 𝟙 X')).inv) ▷ u) ⊗≫
          (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ ((𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (lunitNat u).inv) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (((tensorLeftComp (unitObj B) (v ⊗ₘ 𝟙 X') u).hom ≫ (tensorLeftComp (unitObj B) (v ⊗ₘ 𝟙 X') u).inv) ▷ lunit T) ⊗≫
          (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k6Gen g X₀ X').hom ▷ (((lunit X₀ ⊗ₘ 𝟙 X') ≫ (v ⊗ₘ 𝟙 X')) ≫ u) ≫ ((g ⊗ₘ 𝟙 (X₀ ⊗ X')) ≫ assocInv (unitObj B) X₀ X') ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u)) ⊗≫
          (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (((assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ▷ (lunit X ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (leftTwoUnitorAssocInv X X').hom) ▷ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ ((𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (lunitNat u).inv) ⊗≫
          (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, hρ]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ≫ (k6Gen g X₀ X').hom ▷ ((((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ u)) ⊗≫
          (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (((assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ▷ (lunit X ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (leftTwoUnitorAssocInv X X').hom) ▷ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ ((𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (lunitNat u).inv) ⊗≫
          (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k6Gen g X₀ X').hom (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u)]
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫
          ((k6Gen g X₀ X').hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫ (α_ _ _ _).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (((blockInterchange g (v ⊗ₘ 𝟙 X')).inv ≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).hom) ▷ (assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (lunitNat u).inv ⊗≫ (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫ ((k6Gen g X₀ X').hom ▷ ((𝟙 (unitObj B) ⊗ₘ v) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (assocInvNat (𝟙 (unitObj B)) v (𝟙 X')).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).inv ▷ assocInv (unitObj B) X X') ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).hom ▷ (assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (lunitNat u).inv ⊗≫ (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫ (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).hom ▷ (assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u) ⊗≫ (g ⊗ₘ 𝟙 (X₀ ⊗ X')) ◁ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (lunitNat u).inv ⊗≫ (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫ (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          ((blockInterchange g (v ⊗ₘ 𝟙 X')).hom ▷ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ u) ≫ ((g ⊗ₘ 𝟙 (X₀ ⊗ X')) ≫ (𝟙 (unitObj B) ⊗ₘ (v ⊗ₘ 𝟙 X'))) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv)) ⊗≫
          (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫ (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (((𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (g ⊗ₘ 𝟙 (X ⊗ X'))) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ≫ (blockInterchange g (v ⊗ₘ 𝟙 X')).hom ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T)) ⊗≫
          (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (blockInterchange g (v ⊗ₘ 𝟙 X')).hom ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv)]
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫ (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫ ((𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (g ⊗ₘ 𝟙 (X ⊗ X'))) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ⊗≫
          ((α_ _ _ _).inv ≫ ((blockInterchange g (v ⊗ₘ 𝟙 X')).hom ≫ (blockUnitMerge g (v ⊗ₘ 𝟙 X')).hom) ▷ (𝟙 (unitObj B) ⊗ₘ u) ≫ (compTensorLeftId g (v ⊗ₘ 𝟙 X') u).hom) ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A X₀ X' ≫ ((g ⊗ₘ 𝟙 X₀) ⊗ₘ 𝟙 X')) ◁ (((tensorRightComp (lunit X₀) v X').hom ≫ (tensorFun B).map₂ ((lunitNat v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ v) (lunit X) X').inv) ▷ u) ⊗≫ ((α_ _ _ _).hom ≫ assocInv A X₀ X' ◁ ((tensorRightComp (g ⊗ₘ 𝟙 X₀) (𝟙 (unitObj B) ⊗ₘ v) X').hom ≫ (tensorFun B).map₂ ((blockInterchange g v).inv ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp (𝟙 A ⊗ₘ v) (g ⊗ₘ 𝟙 X) X').inv) ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) v (𝟙 X')).inv ▷ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (k6Gen g X X').hom ≫ (α_ _ _ _).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫ ((𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (g ⊗ₘ 𝟙 (X ⊗ X'))) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ⊗≫
          ((𝟙 A ⊗ₘ (v ⊗ₘ 𝟙 X')) ◁ (blockUnitMerge g u).hom ≫ (tensorIdCompLeft g (v ⊗ₘ 𝟙 X') u).hom) ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [hbI, hT]
    _ = _ := by
        bicategory

end Weak

end Cattrace.MonoidalBicategory
