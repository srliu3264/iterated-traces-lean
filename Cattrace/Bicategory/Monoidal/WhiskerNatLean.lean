import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# Pseudonaturality facts of the unitors and of `⊗` on squares — the parent-clean home

G3 hand BU, 2026-11-18 (the lead's GO of 01:54Z/01:56Z; PLAN.md §13.2/§13.8 of `lean/.sandbox/G3/braiding_unit_plan_BU/`). A MOVE, not a
restatement: the following declarations of G3's `SlotUnitForms.Hex`, `SlotUnitForms.FuseLift` and `SlotUnitForms.Modif` live here now, with
the same namespaces, the same statement texts and their proofs carried over (re-proved from clean ingredients only where a proof used the
dirty root `SlotUnitForms`: `postNat_whiskerLeft/Right` now use Mathlib's `map₂_whisker_left/right` directly instead of the root's
`whiskerLeft_map₂_eq`/`map₂_whiskerRight_eq`). Those three modules import this one and drop the moved declarations, so every importer keeps
every name. Why: the cones of `SlotUnitForms.*` reach the parent `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak` (through
`SlotUnitForms → SlotGenericCellsGamma1 → SlotGenericCells → UnitEndomorphismSymmetric → UnitEndomorphismComparison`), and the assembly of that
parent needs these facts (G1 CR's `UnitIdentityLambdaMuUpsilonDirect` for T1/T2: `whiskerNatRight_id_hom`, `whiskerNatLeft_id_hom`;
G3's `SlotUnitForms.UnitLoop` for T3: `runitInvNaturality_comp`, `whiskerNatLeft_id_hom`, `compNat_symm_symm`, `runitNat_comp`,
`whiskerNatLeft_runitNat_id`). Import closure: `ModificationAxioms` (15), `SlotRemovalSteps` (57), `ShadowRearrangement` (31),
`NecklaceMoves` (41), `TensorWith` (9) — all parent-clean (NL's `closure.py`).

Moved from `Hex`: `whiskerNatLeft_id_hom`, `runitInvNaturality_comp`, `whiskerNatRight_id_hom`. From `FuseLift`: `compNat_symm_symm`,
`runitNat_comp`, `whiskerNatLeft_unitSwapIso'`, `whiskerNatLeft_runitNat_id`. From `Modif`: `whiskerLeftIso_refl'`, `postNat_whiskerLeft`,
`postNat_whiskerRight`, `map₂Iso_prod_refl`, `postNat_symm'`. SECOND MOVE (after trial 21, for `SlotUnitForms.UnitLoop`): from `Modif`,
`whiskerNatRight_unitSwapIso`, `whiskerNatRight_runitNat_id` (the right twins of the FuseLift pair); from `SlotUnitForms.SinkCarry`, `lunitNat_comp` (the left twin of
`runitNat_comp`); and the parent-clean twins `runitInvNaturality_natural_iso`, `lunitInvNaturality_natural_iso` of SlotGenericCells's `…_natural` (iso-argument form).
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- The pasting of two squares is the `compNat` of the squares read backwards, read backwards. -/
theorem compNat_symm_symm {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    compNat σ.symm τ.symm = (squarePaste σ τ).symm := by
  ext
  simp [compNat, squarePaste]

end Generic

section IsoAlgebra

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

theorem whiskerLeftIso_refl' {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : whiskerLeftIso f (Iso.refl g) = Iso.refl (f ≫ g) := by
  ext; simp

end IsoAlgebra

section PostNatWhisker

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D)

/-- A 2-cell on the lower-right side of a carried square is carried with it: `postNat H m ; H g ◁ H φ = postNat H (m ; g ◁ φ)`
(Mathlib's `map₂_whisker_left`). -/
theorem postNat_whiskerLeft {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b b' : S ⟶ R}
    (m : a ≫ g' ≅ g ≫ b) (φ : b ≅ b') :
    postNat H m ≪≫ whiskerLeftIso (H.map g) (H.map₂Iso φ) = postNat H (m ≪≫ whiskerLeftIso g φ) := by
  have hw : H.map g ◁ H.map₂ φ.hom = (H.mapComp g b).inv ≫ H.map₂ (g ◁ φ.hom) ≫ (H.mapComp g b').hom := by
    rw [H.map₂_whisker_left]; simp
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc, hw,
    Iso.hom_inv_id_assoc, PrelaxFunctor.map₂_comp]

/-- A 2-cell on the upper-left side of a carried square is carried with it: `H ψ ▷ H g' ; postNat H m = postNat H (ψ ▷ g' ; m)`
(Mathlib's `map₂_whisker_right`). -/
theorem postNat_whiskerRight {P Q R S : C} {a a' : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R}
    (ψ : a' ≅ a) (m : a ≫ g' ≅ g ≫ b) :
    whiskerRightIso (H.map₂Iso ψ) (H.map g') ≪≫ postNat H m = postNat H (whiskerRightIso ψ g' ≪≫ m) := by
  have hw : H.map₂ ψ.hom ▷ H.map g' = (H.mapComp a' g').inv ≫ H.map₂ (ψ.hom ▷ g') ≫ (H.mapComp a g').hom := by
    rw [H.map₂_whisker_right]; simp
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc, hw,
    Iso.hom_inv_id_assoc, PrelaxFunctor.map₂_comp]

end PostNatWhisker

/-- The inverse of a carried square is the carried inverse square. -/
theorem postNat_symm' {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D)
    {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R} (m : a ≫ g' ≅ g ≫ b) :
    (postNat H m).symm = postNat H m.symm := by
  ext
  simp only [postNat, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]

section MonoidalWeak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `⊗` applied to a pair of identity 2-isomorphisms is the identity 2-isomorphism. -/
theorem map₂Iso_prod_refl {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (Iso.refl g)) = Iso.refl (f ⊗ₘ g) := by
  ext
  show (tensorFun B).map₂ (𝟙 (f ×ₘ g)) = 𝟙 _
  rw [PrelaxFunctor.map₂_id]

/-- `U_Y ⊗ −` on a square, as the tensorator conjugate of `⊗` applied to `(U, square)`. -/
theorem whiskerNatLeft_id_hom (Y : B) {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatLeft (𝟙 Y) n).hom =
      (tensorLeftComp Y x s').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ n.hom) ≫ (tensorLeftComp Y s y).inv := by
  rw [← postNat_tensorLeft, postNat_hom, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, Iso.symm_inv, Iso.symm_hom]
  rfl

/-- `− ⊗ U_Y` on a square, as the tensorator conjugate (`postNat (tensorRight Y)`). -/
theorem whiskerNatRight_id_hom (Y : B) {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatRight n (𝟙 Y)).hom =
      (tensorRightComp x s' Y).hom ≫ (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp s y Y).inv := by
  rw [← postNat_tensorRight, postNat_hom, tensorRight_mapComp_eq, tensorRight_mapComp_eq, Iso.symm_inv, Iso.symm_hom]
  rfl

/-- The naturality of `R•` composes: at `E₁ ⊙ E₂` it is the pasting of the two naturalities, the tensorator merging
`(E₁ ⊗ U) ⊙ (E₂ ⊗ U)` (the right-unitor twin of `lunitInvNaturality_comp`). -/
theorem runitInvNaturality_comp {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    runitInvNaturality (E₁ ≫ E₂) =
      squarePaste (runitInvNaturality E₁) (runitInvNaturality E₂) ≪≫
        whiskerLeftIso (runitInv R) (tensorRightComp E₁ E₂ (unitObj B)) := by
  have hc : (runitInvNaturality (E₁ ≫ E₂)).hom ≫ runitInv R ◁ ((tensorRight (unitObj B)).mapComp E₁ E₂).hom =
      (Iso.refl (E₁ ≫ E₂)).hom ▷ runitInv R'' ≫ (α_ _ _ _).hom ≫ E₁ ◁ (runitInvNaturality E₂).hom ≫
        (α_ _ _ _).inv ≫ (runitInvNaturality E₁).hom ▷ (E₂ ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom :=
    (runitEquiv B).inv.naturality_comp E₁ E₂
  rw [tensorRight_mapComp_eq] at hc
  simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom] at hc
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom]
  rw [← cancel_mono (runitInv R ◁ (tensorRightComp E₁ E₂ (unitObj B)).inv)]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  exact hc

/-- The pseudonaturality of `R` at a composite is the pasting of its two components, through `tensorRightComp` (the twin
of `lunitNat_comp`). -/
theorem runitNat_comp {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    runitNat (E₁ ≫ E₂) =
      whiskerRightIso (tensorRightComp E₁ E₂ (unitObj B)).symm (runit R'') ≪≫ squarePaste (runitNat E₁) (runitNat E₂) := by
  have hc : (runitNat (E₁ ≫ E₂)).hom ≫ runit R ◁ (Iso.refl (E₁ ≫ E₂)).hom =
      ((tensorRight (unitObj B)).mapComp E₁ E₂).hom ▷ runit R'' ≫ (α_ _ _ _).hom ≫
        (E₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat E₂).hom ≫ (α_ _ _ _).inv ≫ (runitNat E₁).hom ▷ E₂ ≫ (α_ _ _ _).hom :=
    (runitEquiv B).hom.naturality_comp E₁ E₂
  rw [tensorRight_mapComp_eq] at hc
  simp only [Iso.refl_hom, whiskerLeft_id, Category.comp_id, Iso.symm_hom] at hc
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, squarePaste_hom, Iso.symm_hom]
  exact hc

/-- `whiskerNatLeft f` of a unit-swap square is `blockInterchange f g`⁻¹ between the unit constraints (the left twin of
`whiskerNatRight_unitSwapIso`). -/
theorem whiskerNatLeft_unitSwapIso' {Y Y' : B} {e : Y ⟶ Y} {e' : Y' ⟶ Y'} (ι : e ≅ 𝟙 Y) (ι' : e' ≅ 𝟙 Y') (g : Y ⟶ Y')
    {X X' : B} (f : X ⟶ X') :
    whiskerNatLeft f (unitSwapIso ι ι' g) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ι)) (𝟙 X' ⊗ₘ g) ≪≫ (blockInterchange f g).symm ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ι'.symm)) := by
  rw [whiskerNatLeft_eq_postNat, blockInterchange_eq_postNat, postNat_symm', postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals simp [unitSwapIso]

/-- `whiskerNatLeft f (runitNat (𝟙 Y))` is `blockInterchange f (runit Y)`⁻¹ after the unit constraint `tensorIdRight`
(`runitNat_id`; the left twin of `whiskerNatRight_runitNat_id`). -/
theorem whiskerNatLeft_runitNat_id {X X' : B} (f : X ⟶ X') (Y : B) :
    whiskerNatLeft f (runitNat (𝟙 Y)) =
      whiskerRightIso (tensorIdRight f Y (unitObj B)) (𝟙 X' ⊗ₘ runit Y) ≪≫ (blockInterchange f (runit Y)).symm := by
  rw [runitNat_id, whiskerNatLeft_unitSwapIso', Iso.refl_symm, map₂Iso_prod_refl, whiskerLeftIso_refl', Iso.trans_refl]
  rfl

/-- `whiskerNatRight` of a unit swap `unitSwapIso ι ι' f : e ⊙ f ≅ f ⊙ e'` (`ι : e ≅ U_X`, `ι' : e' ≅ U_{X'}`) with `G` on the
right is the block interchange `blockInterchange f G` conjugated by `⊗(ι, 1_G)` and `⊗(ι'⁻¹, 1_G)`: the uniform conversion of
`runitNat_id`, `assocNat_id_id_id`, `assocInvNat_id_id_id` into the `blockInterchange` squares of the slot bricks. -/
theorem whiskerNatRight_unitSwapIso {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (f : X ⟶ X')
    {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (unitSwapIso ι ι' f) G =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ι (Iso.refl G))) (f ⊗ₘ 𝟙 R') ≪≫ blockInterchange f G ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 R) ((tensorFun B).map₂Iso (Iso.prod ι'.symm (Iso.refl G))) := by
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat, postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals simp [unitSwapIso]

/-- `whiskerNatRight (runitNat (𝟙 X)) G` is `blockInterchange (runit X) G` read from the split box `(U_X ⊗ U_I) ⊗ G`
(`runitNat_id`, `whiskerNatRight_unitSwapIso`). -/
theorem whiskerNatRight_runitNat_id (X : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (runitNat (𝟙 X)) G =
      whiskerRightIso (tensorIdLeft X (unitObj B) G) (runit X ⊗ₘ 𝟙 R') ≪≫ blockInterchange (runit X) G := by
  rw [runitNat_id, whiskerNatRight_unitSwapIso, Iso.refl_symm, map₂Iso_prod_refl]
  ext
  simp [tensorIdLeft]

/-- The naturality of `R•`'s pseudonaturality cell in the 1-cell it transports, for an invertible 2-cell `φ : M ≅ M'` (the twin of SlotGenericCells's
`runitInvNaturality_natural`, which takes the 2-cell `α : M ⟶ M'`; stated here for the iso so that the text differs, rule 5; parent-clean: Mathlib's
`naturality_naturality` of `(runitEquiv B).inv`). -/
theorem runitInvNaturality_natural_iso {X Y : B} {M M' : X ⟶ Y} (φ : M ≅ M') :
    φ.hom ▷ runitInv Y ≫ (runitInvNaturality M').hom =
      (runitInvNaturality M).hom ≫ runitInv X ◁ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (unitObj B))) :=
  (runitEquiv B).inv.naturality_naturality φ.hom

/-- The left twin: the naturality of `L•`'s pseudonaturality cell for an invertible 2-cell (twin of SlotGenericCells's `lunitInvNaturality_natural`). -/
theorem lunitInvNaturality_natural_iso {X Y : B} {M M' : X ⟶ Y} (φ : M ≅ M') :
    φ.hom ▷ lunitInv Y ≫ (lunitInvNaturality M').hom =
      (lunitInvNaturality M).hom ≫ lunitInv X ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ.hom) :=
  (lunitEquiv B).inv.naturality_naturality φ.hom

end MonoidalWeak

end MonoidalBicategory

/-! ### `lunitNat_comp`, kept at its landed full name `Cattrace.lunitNat_comp`

`SlotUnitForms/SinkCarry.lean` declared it in `namespace Cattrace` (with `open MonoidalBicategory`), so its full name is
`Cattrace.lunitNat_comp`, not `Cattrace.MonoidalBicategory.lunitNat_comp`. The move keeps the full name, so that every user
(`SlotUnitForms/UnitLoop`, SinkCarry itself) resolves it exactly as before and the move is a move, not a rename
(rule 2 of `import_prune_check.py`). -/

section LunitNatComp

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The pseudonaturality of `L` at a composite is the pasting of its two components, through `tensorLeftComp I` (the
twin of `lunitInvNaturality_comp`). -/
theorem lunitNat_comp {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    lunitNat (E₁ ≫ E₂) =
      whiskerRightIso (tensorLeftComp (unitObj B) E₁ E₂).symm (lunit R'') ≪≫
        squarePaste (lunitNat E₁) (lunitNat E₂) := by
  have hc : (lunitNat (E₁ ≫ E₂)).hom ≫ lunit R ◁ (Iso.refl (E₁ ≫ E₂)).hom =
      ((tensorLeft (unitObj B)).mapComp E₁ E₂).hom ▷ lunit R'' ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ E₁) ◁ (lunitNat E₂).hom ≫ (α_ _ _ _).inv ≫ (lunitNat E₁).hom ▷ E₂ ≫ (α_ _ _ _).hom :=
    (lunitEquiv B).hom.naturality_comp E₁ E₂
  rw [tensorLeft_mapComp_eq] at hc
  simp only [Iso.refl_hom, whiskerLeft_id, Category.comp_id, Iso.symm_hom] at hc
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, squarePaste_hom, Iso.symm_hom]
  exact hc

end LunitNatComp

end Cattrace
