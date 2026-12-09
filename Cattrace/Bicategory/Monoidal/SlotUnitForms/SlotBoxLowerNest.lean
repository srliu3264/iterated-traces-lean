import Cattrace.Bicategory.Monoidal.SlotUnitForms.LowerOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-! # The slot bricks at the closed slot, part `SlotBoxLowerNest`: the lowering of a box and the nest coherence

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a1c63, 2026-10-26; the nest glue by G1's aa36163). The
generic, sorry-free layer shared by the two openings of the nested closed slot (`LowerOpenUnnest` for `T_A`, `UpperOpenUnnest`
for `T*_A`):

* `slotBoxLower'`: the lowering of a box `f : y₁ ⟶ y₁'` from the pair rest to the strand rest (`slotBoxLower` for a box that is
  not an endo-1-cell; `slotBoxLower'_eq`), its composition law `slotBoxLower'_comp` (`L(f ⊙ g)` is the tensorators, the unit of
  `a` inserted, `L f`, `L g`, the tensorator; the right triangle identity of `a ⊣ a•` (`Jump`'s `assoc_right_triangle`, inlined), `tensorIdRight_merge_core`) and its naturality in the
  box `slotBoxLower'_natural`;
* the nest coherence `nestAssoc` (`ν : (Φ_Y ⊗ U_T) ⊙ a ⊙ (U ⊗ a) ⊙ (U ⊗ (U ⊗ a)) ≅ a ⊙ Φ_{Y⊗T}`) and its mate `nestAssocInv` (`ν•`);
* `map₂_prod_id_leftUnitor_inv'` (`λ⁻¹ ⊗ U` through the tensorator);
* the nest glue `lowerOpen_nestGlue` (the (G) block law of item 4', shared by the upper twin: inserting `a ⊙ a•` and then
  `Φ ⊙ Φ•` inside equals inserting `(Φ₀ ⊙ Φ₀•) ⊗ U_R`, splitting it, inserting `a ⊙ a•` and applying `ν•`, `ν`; the zigzag of
  `Φ_{A*} ⊣ Φ_{A*}•` tensored with `U_R`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory


variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `slotBoxLower` for a box `f : y₁ ⟶ y₁'` on the first strand that is not an endo-1-cell (the same cells; the twin of
`slotBoxUpper'`): `a• ⊙ ((f ⊗ U_{y₂}) ⊗ U_R) ⊙ a ≅ f ⊗ U_{y₂ ⊗ R}`. -/
def slotBoxLower' {y₁ y₁' y₂ : B} (f : y₁ ⟶ y₁') (R : B) :
    assocInv y₁ y₂ R ≫ ((f ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁' y₂ R ≅ f ⊗ₘ 𝟙 (y₂ ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat f (𝟙 y₂) (𝟙 R)).symm ≪≫
      whiskerRightIso (tensorIdRight f y₂ R) (assocInv y₁' y₂ R)) (assoc y₁' y₂ R) ≪⊗≫
    whiskerLeftIso (f ⊗ₘ 𝟙 (y₂ ⊗ R)) (assocCounit y₁' y₂ R) ≪⊗≫ Iso.refl _

theorem slotBoxLower'_eq {y₁ y₂ : B} (f : y₁ ⟶ y₁) (R : B) : slotBoxLower' (y₂ := y₂) f R = slotBoxLower f R := rfl

/-- The unit constraints `tensorIdRight` of two letters merge through the tensorator into the unit constraint of their
composite: the pseudofunctor laws of `⊗` (`mapComp` naturality, the unit law `mapComp_id_left_hom` at `(y₂, R)`, the
naturality of `λ`). -/
theorem tensorIdRight_merge_core {y₁ y₁' y₁'' : B} (f : y₁ ⟶ y₁') (g : y₁' ⟶ y₁'') (y₂ R : B) :
    (tensorFun B).map₂ (a := (y₁, y₂ ⊗ R)) (b := (y₁', y₂ ⊗ R)) (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷
          (g ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁
          (tensorFun B).map₂ (a := (y₁', y₂ ⊗ R)) (b := (y₁'', y₂ ⊗ R)) (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom) =
      ((tensorFun B).mapComp (f ×ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) (g ×ₘ (𝟙 y₂ ⊗ₘ 𝟙 R))).inv ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ
          (((tensorFun B).mapComp (𝟙 y₂ ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ 𝟙 R)).inv ≫
            (tensorFun B).map₂ ((λ_ (𝟙 y₂)).hom ×ₘ (λ_ (𝟙 R)).hom))) ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapId (y₂, R)).hom) := by
  rw [map₂_whiskerRight_eq, whiskerLeft_map₂_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  have hu : ((tensorFun B).mapComp (𝟙 y₂ ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ 𝟙 R)).inv ≫
      (tensorFun B).map₂ ((λ_ (𝟙 y₂)).hom ×ₘ (λ_ (𝟙 R)).hom) =
        ((tensorFun B).mapId (y₂, R)).hom ▷ (𝟙 y₂ ⊗ₘ 𝟙 R) ≫ (λ_ (𝟙 y₂ ⊗ₘ 𝟙 R)).hom := by
    have h : ((tensorFun B).mapComp (𝟙 y₂ ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ 𝟙 R)).hom =
        (tensorFun B).map₂ ((λ_ (𝟙 y₂)).hom ×ₘ (λ_ (𝟙 R)).hom) ≫ (λ_ (𝟙 y₂ ⊗ₘ 𝟙 R)).inv ≫
          ((tensorFun B).mapId (y₂, R)).inv ▷ (𝟙 y₂ ⊗ₘ 𝟙 R) :=
      (tensorFun B).mapComp_id_left_hom (𝟙 (y₂, R))
    rw [Iso.inv_comp_eq, h]
    simp
  apply Prod.ext
  · simp
  · dsimp
    rw [hu]
    simp only [Category.assoc, leftUnitor_naturality]

/-- **The composition law of the lowered box**: the lowering of `f ⊙ g` is the two letters split (`tensorRightComp`), the unit
`a ⊙ a•` inserted between them, the two lowerings, and the letters merged again. -/
theorem slotBoxLower'_comp {y₁ y₁' y₁'' y₂ : B} (f : y₁ ⟶ y₁') (g : y₁' ⟶ y₁'') (R : B) :
    slotBoxLower' (y₂ := y₂) (f ≫ g) R =
      whiskerLeftIso (assocInv y₁ y₂ R)
          (whiskerRightIso (trWhisk (tensorRightComp f g y₂).symm R ≪≫ (tensorRightComp (f ⊗ₘ 𝟙 y₂) (g ⊗ₘ 𝟙 y₂) R).symm)
            (assoc y₁'' y₂ R)) ≪⊗≫
        whiskerLeftIso (assocInv y₁ y₂ R ≫ ((f ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R))
          (whiskerRightIso (assocUnit y₁' y₂ R) (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ≪⊗≫
        whiskerRightIso (slotBoxLower' f R) (assocInv y₁' y₂ R ≫ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ≪⊗≫
        whiskerLeftIso (f ⊗ₘ 𝟙 (y₂ ⊗ R)) (slotBoxLower' g R) ≪⊗≫
        tensorRightComp f g (y₂ ⊗ R) := by
  ext
  rw [slotBoxLower', slotBoxLower', slotBoxLower',
    BraidedMonoidalBicategory.assocInvNat_split (Iso.refl (f ≫ g)) (λ_ (𝟙 y₂)).symm (λ_ (𝟙 R)).symm]
  simp only [bicategoricalIsoComp, tensorIdRight, tensorRightComp, trWhisk, squarePaste, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  -- the common normal form: the split tensorators, the two naturality cells, the merged tensorators, the counit
  calc _ = 𝟙 (assocInv y₁ y₂ R ≫ (((f ≫ g) ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (assocInv y₁ y₂ R ◁ (tensorFun B).map₂
          (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ
            (λ_ (𝟙 R)).inv)) ▷ assoc y₁'' y₂ R ⊗≫
        (assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom) ▷ assoc y₁'' y₂ R ⊗≫
        ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ▷ assoc y₁'' y₂ R ⊗≫
        ((f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocInvNat g (𝟙 y₂) (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
        (((tensorFun B).mapComp (f ×ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) (g ×ₘ (𝟙 y₂ ⊗ₘ 𝟙 R))).inv ▷ assocInv y₁'' y₂ R) ▷ assoc y₁'' y₂ R ⊗≫
        ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ
            (((tensorFun B).mapComp (𝟙 y₂ ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ 𝟙 R)).inv ≫
              (tensorFun B).map₂ ((λ_ (𝟙 y₂)).hom ×ₘ (λ_ (𝟙 R)).hom))) ▷ assocInv y₁'' y₂ R) ▷ assoc y₁'' y₂ R ⊗≫
        ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁'' y₂ R) ▷ assoc y₁'' y₂ R ⊗≫
        ((f ≫ g) ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        -- step A: the two tensorators of the split merge (product 2-cells compose componentwise)
        have hA : ∀ {P Q : B} {u u' : P ⟶ Q} (X : u ⟶ u') {k : R ⟶ R} (Y : 𝟙 R ⟶ k),
            (tensorFun B).map₂ (a := (P, R)) (b := (Q, R)) (X ×ₘ 𝟙 (𝟙 R)) ≫
                (tensorFun B).map₂ (a := (P, R)) (b := (Q, R)) (𝟙 u' ×ₘ Y) =
              (tensorFun B).map₂ (a := (P, R)) (b := (Q, R)) (X ×ₘ Y) := by
          intro P Q u u' X k Y
          rw [← PrelaxFunctor.map₂_comp]
          congr 1
          exact Prod.ext (by simp) (by simp)
        symm
        rw [← Bicategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, hA]
        -- F₁: the same cells, bracketed so that the unit `η` sits next to the naturality cell of `f`
        calc _ = assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ
                  (λ_ (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
              assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom ▷ assoc y₁'' y₂ R ⊗≫
              ((assocInv y₁ y₂ R ≫ ((f ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁
                  ((assocUnit y₁' y₂ R).hom ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ≫
                (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷
                  ((assoc y₁' y₂ R ≫ assocInv y₁' y₂ R) ≫ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R))) ⊗≫
              ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁' y₂ R) ▷
                ((assoc y₁' y₂ R ≫ assocInv y₁' y₂ R) ≫ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (((assocCounit y₁' y₂ R).hom ▷ assocInv y₁' y₂ R) ▷
                (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (((tensorFun B).map₂ (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁'' y₂ R) ▷
                assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
              ((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ⊗≫
              (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom) := by
                bicategory
          -- the unit `η` passes the naturality cell of `f` and the unit constraint of `f` (two interchanges)
          _ = assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ
                  (λ_ (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
              assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom ▷ assoc y₁'' y₂ R ⊗≫
              (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
              (((f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫ assocInv y₁' y₂ R) ◁
                  ((assocUnit y₁' y₂ R).hom ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ≫
                ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁' y₂ R) ▷
                  ((assoc y₁' y₂ R ≫ assocInv y₁' y₂ R) ≫ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R))) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (((assocCounit y₁' y₂ R).hom ▷ assocInv y₁' y₂ R) ▷
                (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (((tensorFun B).map₂ (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁'' y₂ R) ▷
                assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
              ((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ⊗≫
              (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom) := by
                rw [whisker_exchange (assocInvNat f (𝟙 y₂) (𝟙 R)).inv
                  ((assocUnit y₁' y₂ R).hom ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R))]
                bicategory
          -- the zigzag `a• ◁ η ; ε ▷ a•` of the adjoint equivalence `a ⊣ a•` is the identity
          _ = assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ
                  (λ_ (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
              assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom ▷ assoc y₁'' y₂ R ⊗≫
              (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
              ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁' y₂ R) ▷
                (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInv y₁' y₂ R ◁ (assocUnit y₁' y₂ R).hom ≫ (α_ _ _ _).inv ≫
                  (assocCounit y₁' y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (((tensorFun B).map₂ (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁'' y₂ R) ▷
                assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
              ((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ⊗≫
              (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom) := by
                have ex2 : ((f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫ assocInv y₁' y₂ R) ◁
                      ((assocUnit y₁' y₂ R).hom ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ≫
                    ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁' y₂ R) ▷
                      ((assoc y₁' y₂ R ≫ assocInv y₁' y₂ R) ≫ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) =
                    ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁' y₂ R) ▷
                      (𝟙 _ ≫ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) ≫
                    ((f ⊗ₘ 𝟙 (y₂ ⊗ R)) ≫ assocInv y₁' y₂ R) ◁
                      ((assocUnit y₁' y₂ R).hom ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R)) :=
                  whisker_exchange _ _
                rw [ex2]
                bicategory
          -- the unit constraint of `f` passes the naturality cell of `g`; the zigzag is the identity
          _ = assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ
                  (λ_ (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
              assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom ▷ assoc y₁'' y₂ R ⊗≫
              (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
              ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷
                  ((assocInv y₁' y₂ R ≫ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ≫ assoc y₁'' y₂ R) ≫
                (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R)) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (((tensorFun B).map₂ (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁'' y₂ R) ▷
                assoc y₁'' y₂ R) ⊗≫
              (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
              ((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ⊗≫
              (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom) := by
                have hT : ∀ X Y Z : B, assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫
                    (assocCounit X Y Z).hom ▷ assocInv X Y Z = (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
                  fun X Y Z => (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj.right_triangle_explicit
                rw [hT]
                bicategory
          _ = _ := by
                have ex3 : (f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) ≫
                    (tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷
                      (((g ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫ assocInv y₁'' y₂ R) ≫ assoc y₁'' y₂ R) =
                    (tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷
                      ((assocInv y₁' y₂ R ≫ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ≫ assoc y₁'' y₂ R) ≫
                    (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) :=
                  whisker_exchange _ _
                rw [← ex3]
                -- the counit of the last letter passes the merged tensorators; the unit constraints merge
                calc _ = assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                      (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫
                        ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ (λ_ (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
                    assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom ▷
                      assoc y₁'' y₂ R ⊗≫
                    (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
                    (f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) ⊗≫
                    (((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ (g ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫
                        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (tensorFun B).map₂ (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom)) ▷
                      assocInv y₁'' y₂ R) ▷ assoc y₁'' y₂ R ⊗≫
                    (((f ⊗ₘ 𝟙 (y₂ ⊗ R)) ≫ (g ⊗ₘ 𝟙 (y₂ ⊗ R))) ◁ (assocCounit y₁'' y₂ R).hom ≫
                      (((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ≫
                        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom)) ▷ 𝟙 (y₁'' ⊗ (y₂ ⊗ R))) ⊗≫
                    𝟙 ((f ≫ g) ⊗ₘ 𝟙 (y₂ ⊗ R)) := by
                      bicategory
                  _ = assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                      (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫
                        ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ (λ_ (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
                    assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom ▷
                      assoc y₁'' y₂ R ⊗≫
                    (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
                    (f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R) ⊗≫
                    (((tensorFun B).map₂ (a := (y₁, y₂ ⊗ R)) (b := (y₁', y₂ ⊗ R))
                          (𝟙 f ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ (g ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫
                        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (tensorFun B).map₂ (a := (y₁', y₂ ⊗ R)) (b := (y₁'', y₂ ⊗ R))
                          (𝟙 g ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ≫
                        ((tensorFun B).mapComp (f ×ₘ 𝟙 (y₂ ⊗ R)) (g ×ₘ 𝟙 (y₂ ⊗ R))).inv ≫
                        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (y₂ ⊗ R))).hom)) ▷ assocInv y₁'' y₂ R) ▷
                      assoc y₁'' y₂ R ⊗≫
                    ((f ≫ g) ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom ⊗≫ 𝟙 ((f ≫ g) ⊗ₘ 𝟙 (y₂ ⊗ R)) := by
                      rw [whisker_exchange]
                      bicategory
                  _ = 𝟙 (assocInv y₁ y₂ R ≫ (((f ≫ g) ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
                    (assocInv y₁ y₂ R ◁ (tensorFun B).map₂
                      (((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 y₂)).inv) ≫
                        ((tensorFun B).mapComp (f ×ₘ 𝟙 y₂) (g ×ₘ 𝟙 y₂)).hom) ×ₘ (λ_ (𝟙 R)).inv)) ▷ assoc y₁'' y₂ R ⊗≫
                    (assocInv y₁ y₂ R ◁ ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R) ((g ⊗ₘ 𝟙 y₂) ×ₘ 𝟙 R)).hom) ▷
                      assoc y₁'' y₂ R ⊗≫
                    ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ▷ assoc y₁'' y₂ R ⊗≫
                    ((f ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocInvNat g (𝟙 y₂) (𝟙 R)).inv) ▷ assoc y₁'' y₂ R ⊗≫
                    (((tensorFun B).mapComp (f ×ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) (g ×ₘ (𝟙 y₂ ⊗ₘ 𝟙 R))).inv ▷ assocInv y₁'' y₂ R) ▷
                      assoc y₁'' y₂ R ⊗≫
                    ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ
                        (((tensorFun B).mapComp (𝟙 y₂ ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ 𝟙 R)).inv ≫
                          (tensorFun B).map₂ ((λ_ (𝟙 y₂)).hom ×ₘ (λ_ (𝟙 R)).hom))) ▷ assocInv y₁'' y₂ R) ▷
                      assoc y₁'' y₂ R ⊗≫
                    ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapId (y₂, R)).hom) ▷ assocInv y₁'' y₂ R) ▷
                      assoc y₁'' y₂ R ⊗≫
                    ((f ≫ g) ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom ⊗≫ 𝟙 _ := by
                      rw [tensorIdRight_merge_core]
                      bicategory

/-- `slotBoxLower'` is natural in the box. -/
theorem slotBoxLower'_natural {y₁ y₁' y₂ : B} {f f' : y₁ ⟶ y₁'} (e : f ≅ f') (R : B) :
    slotBoxLower' (y₂ := y₂) f R ≪≫ trWhisk e (y₂ ⊗ R) =
      whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (trWhisk (trWhisk e y₂) R) (assoc y₁' y₂ R)) ≪≫
        slotBoxLower' f' R := by
  have h1 := assocInvNat_natural (B := B) e.hom (𝟙 (𝟙 y₂)) (𝟙 (𝟙 R))
  have hid : (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ 𝟙 (𝟙 R)) = 𝟙 (𝟙 y₂ ⊗ₘ 𝟙 R) := (tensorFun B).map₂_id _
  rw [hid] at h1
  have h1' : assocInv y₁ y₂ R ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 y₂)) ×ₘ 𝟙 (𝟙 R)) ≫
      (assocInvNat f' (𝟙 y₂) (𝟙 R)).inv =
      (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 y₂ ⊗ₘ 𝟙 R)) ▷ assocInv y₁' y₂ R := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  ext
  simp only [slotBoxLower', bicategoricalIsoComp, trWhisk, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁' y₂ R ⊗≫
          ((tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ assoc y₁' y₂ R ⊗≫
          ((f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ≫
            (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (y₂ ⊗ R))) ▷ 𝟙 (y₁' ⊗ (y₂ ⊗ R))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁' y₂ R ⊗≫
          ((tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ assoc y₁' y₂ R ⊗≫
          ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (y₂ ⊗ R))) ▷ (assocInv y₁' y₂ R ≫ assoc y₁' y₂ R) ≫
            (f' ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁' y₂ R ⊗≫
          (((tensorIdRight f y₂ R).hom ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (y₂ ⊗ R)))) ▷ assocInv y₁' y₂ R) ▷
            assoc y₁' y₂ R ⊗≫
          (f' ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInvNat f (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁' y₂ R ⊗≫
          (((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 y₂ ⊗ₘ 𝟙 R)) ≫ (tensorIdRight f' y₂ R).hom) ▷ assocInv y₁' y₂ R) ▷
            assoc y₁' y₂ R ⊗≫
          (f' ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ⊗≫ 𝟙 _ := by
        rw [← tensorIdRight_natural]
    _ = 𝟙 _ ⊗≫ ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫
            (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 y₂ ⊗ₘ 𝟙 R)) ▷ assocInv y₁' y₂ R) ▷ assoc y₁' y₂ R ⊗≫
          ((tensorIdRight f' y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ assoc y₁' y₂ R ⊗≫
          (f' ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 y₂)) ×ₘ 𝟙 (𝟙 R)) ≫
            (assocInvNat f' (𝟙 y₂) (𝟙 R)).inv) ▷ assoc y₁' y₂ R ⊗≫
          ((tensorIdRight f' y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ assoc y₁' y₂ R ⊗≫
          (f' ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ⊗≫ 𝟙 _ := by
        rw [h1']
    _ = _ := by
        bicategory

/-- **The nest coherence** `ν`: the re-nesting `Φ_Y = srcNest z₁ z₂ r Y` tensored with `U_T` and followed by the three
associators `a ⊙ (U ⊗ a) ⊙ (U ⊗ (U ⊗ a))` of the deeper rest is `a_{z₁⊗(z₂⊗r),Y,T}` followed by the re-nesting `Φ_{Y⊗T}`:
the tensorator, the naturality of `a` at `(U_{z₁}, a, U_T)`, `U_{z₁} ⊗ π_{z₂,r,Y,T}` (`tensorLeftComp₃`), `π_{z₁,z₂⊗r,Y,T}`. -/
def nestAssoc (z₁ z₂ r Y T : B) :
    (srcNest z₁ z₂ r Y ⊗ₘ 𝟙 T) ≫
        (assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc r Y T))) ≅
      assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ srcNest z₁ z₂ r (Y ⊗ T) :=
  whiskerRightIso (tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).symm _ ≪⊗≫
    whiskerLeftIso (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)
      (whiskerRightIso (assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T))
        ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc r Y T)))) ≪⊗≫
    whiskerLeftIso ((assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T)
      (tensorLeftComp₃ z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ assoc r Y T) ≪≫
        tlWhisk z₁ (pentagonator z₂ r Y T) ≪≫
        (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).symm) ≪⊗≫
    whiskerRightIso (pentagonator z₁ (z₂ ⊗ r) Y T) (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)) ≪⊗≫ Iso.refl _

/-- The mate `ν•` of `nestAssoc` along `Φ_Y ⊣ Φ_Y•` and `Φ_{Y⊗T} ⊣ Φ_{Y⊗T}•`: `(Φ_Y• ⊗ U_T) ⊙ a ≅ (a ⊙ (U ⊗ a) ⊙ (U ⊗ (U ⊗ a))) ⊙
Φ_{Y⊗T}•` — insert `Φ_{Y⊗T} ⊙ Φ_{Y⊗T}•` (`srcNestCounit⁻¹`), `ν⁻¹`, cancel `(Φ_Y• ⊙ Φ_Y) ⊗ U_T` (`srcNestUnit⁻¹`, the tensorator,
the unit constraint). -/
def nestAssocInv (z₁ z₂ r Y T : B) :
    (srcNestInv z₁ z₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≅
      (assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc r Y T))) ≫
        srcNestInv z₁ z₂ r (Y ⊗ T) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((srcNestInv z₁ z₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ (z₂ ⊗ r)) Y T)
      (srcNestCounit z₁ z₂ r (Y ⊗ T)).symm ≪⊗≫
    whiskerLeftIso (srcNestInv z₁ z₂ r Y ⊗ₘ 𝟙 T)
      (whiskerRightIso (nestAssoc z₁ z₂ r Y T).symm (srcNestInv z₁ z₂ r (Y ⊗ T))) ≪⊗≫
    whiskerRightIso
      (tensorRightComp (srcNestInv z₁ z₂ r Y) (srcNest z₁ z₂ r Y) T ≪≫ trWhisk (srcNestUnit z₁ z₂ r Y).symm T ≪≫
        (tensorFun B).mapId (z₁ ⊗ (z₂ ⊗ (r ⊗ Y)), T))
      ((assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc r Y T))) ≫
        srcNestInv z₁ z₂ r (Y ⊗ T)) ≪⊗≫ Iso.refl _

/-- `map₂ (λ⁻¹ ×ₘ 𝟙)` through the tensorator (`tensorRightMerge_id_left` inverted; the `MonoidalBicategory`-level twin of
`JumpXiStretch.map₂_prod_id_leftUnitor_hom`). -/
theorem map₂_prod_id_leftUnitor_inv' {Y Z : B} (f : Y ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((λ_ f).inv ×ₘ 𝟙 (𝟙 W)) =
      (λ_ (f ⊗ₘ 𝟙 W)).inv ≫ ((tensorFun B).mapId (Y, W)).inv ▷ (f ⊗ₘ 𝟙 W) ≫ (tensorRightComp (𝟙 Y) f W).hom := by
  have h := tensorRightMerge_id_left (B := B) f W
  rw [tensorRightMerge_eq_tensorRightComp_hom] at h
  have h' : (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp (𝟙 Y) f W).inv ≫ (((tensorFun B).mapId (Y, W)).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (λ_ (f ⊗ₘ 𝟙 W)).hom) := by
    rw [← h, Iso.inv_hom_id_assoc]
  let Ml : (tensorFun B).map ((𝟙 Y ≫ f) ×ₘ 𝟙 W) ≅ (tensorFun B).map (f ×ₘ 𝟙 W) :=
    (tensorFun B).map₂Iso (Iso.prod (λ_ f) (Iso.refl (𝟙 W)) : ((𝟙 Y ≫ f) ×ₘ 𝟙 W) ≅ (f ×ₘ 𝟙 W))
  have hi : (tensorFun B).map₂ ((λ_ f).inv ×ₘ 𝟙 (𝟙 W)) = Ml.inv := rfl
  have hh : (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 W)) = Ml.hom := rfl
  rw [hi]
  apply Iso.inv_ext
  rw [← hh, h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]


section NestGlue

variable (z₁ z₂ r Y T : B)

/-! The nest glue, generic in the objects: the nest `Φ_X = srcNest z₁ z₂ r X`, the box strand `Mg = z₁ ⊗ (z₂ ⊗ r)`, the pair rest `Y`,
the deeper rest `T`. -/

set_option hygiene false in
local notation "Mg" => (z₁ ⊗ (z₂ ⊗ r))
set_option hygiene false in
local notation "N₀g" => srcNest z₁ z₂ r Y
set_option hygiene false in
local notation "N₀ig" => srcNestInv z₁ z₂ r Y
set_option hygiene false in
local notation "Ng" => srcNest z₁ z₂ r (Y ⊗ T)
set_option hygiene false in
local notation "Nig" => srcNestInv z₁ z₂ r (Y ⊗ T)
set_option hygiene false in
local notation "Φg" => (assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc r Y T)))

/-! the atoms of `nestGlue` (object-generic). -/
set_option hygiene false in
local notation "N₀Rg" => (srcNest z₁ z₂ r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "N₀iRg" => (srcNestInv z₁ z₂ r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "aMg" => assoc (z₁ ⊗ (z₂ ⊗ r)) Y T
set_option hygiene false in
local notation "aMig" => assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T
set_option hygiene false in
local notation "etaAg" => (assocUnit (z₁ ⊗ (z₂ ⊗ r)) Y T).hom
set_option hygiene false in
local notation "epsIg" => (srcNestCounit z₁ z₂ r (Y ⊗ T)).inv
set_option hygiene false in
local notation "nuHg" => (nestAssoc z₁ z₂ r Y T).hom
set_option hygiene false in
local notation "nuIg" => (nestAssoc z₁ z₂ r Y T).inv
set_option hygiene false in
local notation "uWg" => (whiskerRightEquivUnit (srcNestCounit z₁ z₂ r Y).symm T).hom
set_option hygiene false in
local notation "cWg" => (whiskerRightEquivCounit (srcNestUnit z₁ z₂ r Y).symm T).hom

/-- **(G) The nest glue.** Inserting `a ⊙ a•` at `(Mg, A*, T)` and then `Φ_{A*⊗T} ⊙ Φ_{A*⊗T}•` inside equals inserting
`(Φ_{A*} ⊙ Φ_{A*}•) ⊗ U_R`, splitting it, inserting `a ⊙ a•` after `Φ_{A*}• ⊗ U_R` and applying `ν•`, `ν`: the zigzag of
`Φ_{A*} ⊣ Φ_{A*}•` tensored with `U_R` (`srcNestInv_left_triangle`) and the pseudofunctor laws of `⊗`.
Proved by G1's worker aa36163 (2026-10-26): the left triangle of `Φ_{A*} ⊣ Φ_{A*}•` (`srcNestAdj`) whiskered by `U_R`
(`whiskerRightEquiv_left_triangle`), two definitional identifications of the tensored unit and counit (`whiskerRightEquivUnit`,
`whiskerRightEquivCounit`), `nestAssocInv` unfolded, a nine-step calc with two interchanges and `bicategory`. -/
theorem nestGlue :
    assocUnit (z₁ ⊗ (z₂ ⊗ r)) Y T ≪⊗≫
      whiskerLeftIso (assoc (z₁ ⊗ (z₂ ⊗ r)) Y T)
        (whiskerRightIso (srcNestCounit z₁ z₂ r (Y ⊗ T)).symm (assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T)) ≪⊗≫
      Iso.refl (assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ Ng ≫ Nig ≫ assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T) =
    (tensorIdIso ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Y) T).symm ≪≫ trWhisk (srcNestCounit z₁ z₂ r Y).symm T ≪≫
      (tensorRightComp N₀g N₀ig T).symm ≪⊗≫
      whiskerLeftIso (N₀g ⊗ₘ 𝟙 T) (whiskerLeftIso (N₀ig ⊗ₘ 𝟙 T) (assocUnit (z₁ ⊗ (z₂ ⊗ r)) Y T)) ≪⊗≫
      whiskerLeftIso (N₀g ⊗ₘ 𝟙 T) (whiskerRightIso (nestAssocInv z₁ z₂ r Y T) (assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T)) ≪⊗≫
      whiskerRightIso (nestAssoc z₁ z₂ r Y T) (Nig ≫ assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T) ≪⊗≫ Iso.refl _ := by
  -- the left triangle identity of `Φ_{A*} ⊣ Φ_{A*}•` (unit `srcNestCounit⁻¹`, counit `srcNestUnit⁻¹`), from `srcNestAdj`
  have tri₀ : (srcNestCounit z₁ z₂ r Y).symm.hom ▷ N₀g ≫ (α_ N₀g N₀ig N₀g).hom ≫
      N₀g ◁ (srcNestUnit z₁ z₂ r Y).symm.hom = (λ_ N₀g).hom ≫ (ρ_ N₀g).inv := by
    have h := (srcNestAdj z₁ z₂ r Y).left_triangle_explicit
    simp only [srcNestAdj, adjOfTriangle] at h
    rw [srcNestCounit_eq]
    simp only [srcNestUnit, Iso.symm_hom, Iso.symm_inv]
    exact h
  -- the same identity tensored with `U_R` (the pseudofunctor laws of `⊗`)
  have tri := whiskerRightEquiv_left_triangle (srcNestCounit z₁ z₂ r Y).symm
    (srcNestUnit z₁ z₂ r Y).symm tri₀ T
  -- the right side's unit and `nestAssocInv`'s counit are the whiskered unit and counit
  have hu : (tensorIdIso ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Y) T).inv ≫ (trWhisk (srcNestCounit z₁ z₂ r Y).symm T).hom ≫
      (tensorRightComp N₀g N₀ig T).inv = uWg := rfl
  have hc : (tensorRightComp N₀ig N₀g T).hom ≫ (trWhisk (srcNestUnit z₁ z₂ r Y).symm T).hom ≫
      ((tensorFun B).mapId (z₁ ⊗ (z₂ ⊗ (r ⊗ Y)), T)).hom = cWg := rfl
  ext
  simp only [nestAssocInv, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp,
    Category.comp_id]
  rw [reassoc_of% hu, hc]
  symm
  calc _ = 𝟙 _ ⊗≫
          (uWg ▷ 𝟙 (((z₁ ⊗ (z₂ ⊗ r)) ⊗ Y) ⊗ T) ≫
            (N₀Rg ≫ N₀iRg) ◁ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig))) ⊗≫
          (N₀Rg ≫ N₀iRg) ◁ ((nuIg ▷ Nig) ▷ aMig) ⊗≫ N₀Rg ◁ ((cWg ▷ (Φg ≫ Nig)) ▷ aMig) ⊗≫ nuHg ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 (((z₁ ⊗ (z₂ ⊗ r)) ⊗ Y) ⊗ T) ◁ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig)) ≫
            uWg ▷ (aMg ≫ Ng ≫ Nig ≫ aMig)) ⊗≫
          (N₀Rg ≫ N₀iRg) ◁ ((nuIg ▷ Nig) ▷ aMig) ⊗≫ N₀Rg ◁ ((cWg ▷ (Φg ≫ Nig)) ▷ aMig) ⊗≫ nuHg ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange uWg]
    _ = 𝟙 _ ⊗≫ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig)) ⊗≫
          (uWg ▷ (((aMg ≫ Ng) ≫ Nig) ≫ aMig) ≫ (N₀Rg ≫ N₀iRg) ◁ ((nuIg ▷ Nig) ▷ aMig)) ⊗≫
          N₀Rg ◁ ((cWg ▷ (Φg ≫ Nig)) ▷ aMig) ⊗≫ nuHg ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig)) ⊗≫
          (𝟙 (((z₁ ⊗ (z₂ ⊗ r)) ⊗ Y) ⊗ T) ◁ ((nuIg ▷ Nig) ▷ aMig) ≫ uWg ▷ (((N₀Rg ≫ Φg) ≫ Nig) ≫ aMig)) ⊗≫
          N₀Rg ◁ ((cWg ▷ (Φg ≫ Nig)) ▷ aMig) ⊗≫ nuHg ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange uWg]
    _ = 𝟙 _ ⊗≫ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig)) ⊗≫ (nuIg ▷ Nig) ▷ aMig ⊗≫
          ((uWg ▷ N₀Rg ≫ (α_ _ _ _).hom ≫ N₀Rg ◁ cWg) ▷ Φg) ▷ (Nig ≫ aMig) ⊗≫ nuHg ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig)) ⊗≫ (nuIg ▷ Nig) ▷ aMig ⊗≫
          (((λ_ N₀Rg).hom ≫ (ρ_ N₀Rg).inv) ▷ Φg) ▷ (Nig ≫ aMig) ⊗≫ nuHg ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        rw [tri]
    _ = 𝟙 _ ⊗≫ (etaAg ⊗≫ aMg ◁ (epsIg ▷ aMig) ⊗≫ 𝟙 (aMg ≫ Ng ≫ Nig ≫ aMig)) ⊗≫ (nuIg ≫ nuHg) ▷ (Nig ≫ aMig) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory


end NestGlue

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A) (R : B)

/-! Local names (file-local notation; `A`, `d`, `R` are the section's). -/

set_option hygiene false in
local notation "M" => (A ⊗ (d.dual ⊗ A))
set_option hygiene false in
local notation "N₀" => srcNest A d.dual A d.dual
set_option hygiene false in
local notation "N₀i" => srcNestInv A d.dual A d.dual
set_option hygiene false in
local notation "N" => srcNest A d.dual A (d.dual ⊗ R)
set_option hygiene false in
local notation "Ni" => srcNestInv A d.dual A (d.dual ⊗ R)

set_option hygiene false in
local notation "Φ" => (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R)))

/-! (G), G1: local names for the atoms of `lowerOpen_nestGlue`. -/
set_option hygiene false in
local notation "N₀R" => (srcNest A d.dual A d.dual ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "N₀iR" => (srcNestInv A d.dual A d.dual ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "aM" => assoc (A ⊗ (d.dual ⊗ A)) d.dual R
set_option hygiene false in
local notation "aMi" => assocInv (A ⊗ (d.dual ⊗ A)) d.dual R
set_option hygiene false in
local notation "etaA" => (assocUnit (A ⊗ (d.dual ⊗ A)) d.dual R).hom
set_option hygiene false in
local notation "epsI" => (srcNestCounit A d.dual A (d.dual ⊗ R)).inv
set_option hygiene false in
local notation "nuH" => (nestAssoc A d.dual A d.dual R).hom
set_option hygiene false in
local notation "nuI" => (nestAssoc A d.dual A d.dual R).inv
set_option hygiene false in
local notation "uW" => (whiskerRightEquivUnit (srcNestCounit A d.dual A d.dual).symm R).hom
set_option hygiene false in
local notation "cW" => (whiskerRightEquivCounit (srcNestUnit A d.dual A d.dual).symm R).hom

/-- **(G) The nest glue.** Inserting `a ⊙ a•` at `(M, A*, R)` and then `Φ_{A*⊗R} ⊙ Φ_{A*⊗R}•` inside equals inserting
`(Φ_{A*} ⊙ Φ_{A*}•) ⊗ U_R`, splitting it, inserting `a ⊙ a•` after `Φ_{A*}• ⊗ U_R` and applying `ν•`, `ν`: the zigzag of
`Φ_{A*} ⊣ Φ_{A*}•` tensored with `U_R` (`srcNestInv_left_triangle`) and the pseudofunctor laws of `⊗`.
Proved by G1's worker aa36163 (2026-10-26): the left triangle of `Φ_{A*} ⊣ Φ_{A*}•` (`srcNestAdj`) whiskered by `U_R`
(`whiskerRightEquiv_left_triangle`), two definitional identifications of the tensored unit and counit (`whiskerRightEquivUnit`,
`whiskerRightEquivCounit`), `nestAssocInv` unfolded, a nine-step calc with two interchanges and `bicategory`. -/
theorem lowerOpen_nestGlue :
    assocUnit M d.dual R ≪⊗≫
      whiskerLeftIso (assoc M d.dual R)
        (whiskerRightIso (srcNestCounit A d.dual A (d.dual ⊗ R)).symm (assocInv M d.dual R)) ≪⊗≫
      Iso.refl (assoc M d.dual R ≫ N ≫ Ni ≫ assocInv M d.dual R) =
    (tensorIdIso (M ⊗ d.dual) R).symm ≪≫ trWhisk (srcNestCounit A d.dual A d.dual).symm R ≪≫
      (tensorRightComp N₀ N₀i R).symm ≪⊗≫
      whiskerLeftIso (N₀ ⊗ₘ 𝟙 R) (whiskerLeftIso (N₀i ⊗ₘ 𝟙 R) (assocUnit M d.dual R)) ≪⊗≫
      whiskerLeftIso (N₀ ⊗ₘ 𝟙 R) (whiskerRightIso (nestAssocInv A d.dual A d.dual R) (assocInv M d.dual R)) ≪⊗≫
      whiskerRightIso (nestAssoc A d.dual A d.dual R) (Ni ≫ assocInv M d.dual R) ≪⊗≫ Iso.refl _ :=
  nestGlue A d.dual A d.dual R

end TwoDualizableData

end Cattrace
