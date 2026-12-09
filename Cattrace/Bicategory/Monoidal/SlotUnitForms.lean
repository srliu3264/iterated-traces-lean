import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SyllepsisInsert
import Cattrace.Bicategory.EquivalenceConjugation
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma1

/-!
# The slot bricks at the closed slot: unit forms and naturality

DAG node `lem_slot_unit_forms`. The closed-slot identities `gamma1Slot_eq`, `gamma1SlotR_eq`
(`lem_3_fold_twisting_gamma1_eq_slot`, `lem_3_fold_twisting_gamma1_eq_slot_right`) state that the slot families
`gamma1Slot Z`, `gamma1SlotR Z` of `def_3_fold_twisting_gamma1` at the closed slot `Z₁ = T*_A ⊗ U_{A*}` (left; the right
twin at `U ⊗ T_A`) are `γ₁` conjugated by the opening of the triangle `T*` into its source `E*_8` and sink `C*_7`
(`upperTriangleOpen`; `gamma1SlotC1Open`, `gamma1SlotBOpen`). The generated slot programs `g1sA`, `g1sB` carry the slot
through the word with the slot bricks of `NecklaceSlotMoves` (`slotConj`, `slotIso`, `slotBoxUpper`, `slotPast`,
`slotAcrossCrossW`, `slotConjCancel`, `slotBoxSinkFuse`); `γ₁`'s programs move the opened events instead. This module
holds what the step-by-step comparison needs: the slot bricks at `Z₁`, i.e. at a slot of the form `f ⊗ U` (a box `f` on
one strand of the pair), and their naturality in the slot, so that every slot step of the program at `Z₁` is identified
with the corresponding moves of `γ₁`.

* `boxThroughBraid f : b_{y₁,y₂} ⊙ (f ⊗ U_{y₁}) ⊙ b_{y₂,y₁} ≅ U_{y₁} ⊗ f` (`braidNat f (𝟙 y₁)`, the syllepsis): the cell
  of the opening step `slotBOpenStep2` of `gamma1SlotBOpen` at `f = T*_A`, `(y₁, y₂) = (A*, A)`;
  `conjSlotOpen f T := slotIso (boxThroughBraid f) T ≪≫ slotBoxUpper f T`: the opening of the conjugated slot
  `b ⊙ (f ⊗ U) ⊙ b'` with the rest `T` into the box `U_{y₁} ⊗ (f ⊗ U_T)` (steps 2 and 3 of `gamma1SlotBOpen`, which are
  `slotIso (boxThroughBraid T*) A*` and `slotBoxUpper T* A*` under the whiskerings; step 1 is `slotConj Z₁ A*`, the first
  step of `g1sB` at `Z₁`: checked by `rfl` in the worker's scratch, not stated here since the generated modules are above
  this one).
* `boxAcrossCross f T`: the box `U_{y₁} ⊗ (f ⊗ U_T)` carried across the crossing `⟦y₁ ▷ y₂⟧` into the slot
  `(f ⊗ U_{y₁}) ⊗ U_T` on `(y₂, y₁)` (`a•_{(U, f, U)}`, the tensorator, `b_{(U_{y₁}, f)}`, the unit of `a`): the opened
  form of `slotConjCancel (f ⊗ U) T` (step 16 of `g1sB`).
* `slotPast_natural_iso`: `slotPast` is natural in the slot (the iso form of `slotPast_natural` of `SlotGenericCells`):
  the box moves past the closed slot (steps 3, 12, 13, 17, 18 of `g1sB`) are the same moves past the opened slot.
* the right twin's bricks (G3 worker ad855, merged verbatim): `slotSplit` (the slot `Z₁ ⊙ Z₂` as two slots),
  `slotIso_trans`, `slotIso_refl` (functoriality of `slotIso`), `slotBoxUpper_natural` (naturality of `slotBoxUpper` in the
  box), `slotBoxLower` (the box on the lower strand, the closed slot's shape on the right).
* `blockInterchange_comp`: the interchange of a composite block `u ⊙ v` with `G` is the pasting of the two interchanges
  through `tensorRightComp` (the opened triangle moves past `G` as its two events do; `slotPast_comp` reads it), with the
  tensorator sandwiches `whiskerLeft_map₂_eq`, `map₂_whiskerRight_eq`, `whiskerLeft_mapComp_assoc_inv`,
  `mapComp_whiskerRight_assoc_hom` it rests on.
* `slotBoxSinkFuseNat`, `slotBoxSinkFuse_natural`: `slotBoxSinkFuse` as a natural iso of the slot functors (the
  `SlotGenericCells` toolkit, component by component `rfl`) and its naturality in the slot: the fusion `Zs, P, C2 ↦ ZPC2`
  (step 19 of `g1sB`) commutes with the opening of the slot, so the tail opening of `ZPC2` (`gamma1SlotC1Open`) is the
  opening of `Zs` followed by the fusion.

* v3: the conjugated-slot identity `slotConjCancel_box` (U1): `slotConjCancel (f ⊗ U_{y₁}) T = (conjSlotOpen f T ▷ crossing)
  ≪≫ boxAcrossCross f T`, from the core `boxThroughBraid_braidNat` (`braidNat_through_syllepsis`, the modification axiom
  of the syllepsis at `(f, U)`, and the symmetry axiom `syllepsis_symmetry`), the box lemma `slotBoxUpper_assocInvNat`
  (box out of the slot and back in = the unit of `a`, by the right triangle identity of `a`) and the restructuring
  `conjSlotOpen_boxAcrossCross`; `slotConj_natural`, `slotConjCancel_natural` (naturality of `slotConj`,
  `slotConjCancel` in the slot content, read from G4's natural isos `slotConjNatK`, `slotConjCancelNatK` of
  `SlotGenericCellsGamma1` at the content functor `𝟭`); the square
  calculus and the composition laws of the right twin (G3 worker ad855, merged verbatim): `compNat_assoc`,
  `compNat_conj_*`, `compNat_unitSwap`, `compNat_sandwich`, `splitSq`, `compNat_split`, `slotKappa(Inv)`,
  `slotPast_eq_compNat`, `slotSplit_eq_splitSq`, `sinkBottomPast_eq_compNat`, `srcBottomPast_eq_compNat`,
  `lunitNat_lunitInvNaturality`, `slotPast_comp`, `slotPast_sinkSrc`.
* v4: the unnesting of the opened slot at depth (ad855): `srcRegroup` (the mirror of `sinkRegroup`), `slotBoxUpper'` (a
  non-endo box), `TwoDualizableData.sinkRegroupInv`, `slotSinkEventUnnest`, `slotSrcEventUnnest`, `slotEventsUnnestR`
  (so `slotIso (d.lowerTriangleOpen d.dual) R ≪≫ slotEventsUnnestR d R` is the right's tailOpen for the canonical-form
  words); and its left twin (v5): `slotSrcEventUnnestL`, `slotSinkEventUnnestL`, `slotEventsUnnest d R :
  a• ≫ ((E8' ≫ C7') ⊗ₘ 𝟙 R) ≫ a ≅ E8_R ≫ C7_R` with `E8' ≫ C7'` the target of `upperTriangleOpen d d.dual`, so that
  `slotIso (d.upperTriangleOpen d.dual) R ≪≫ slotEventsUnnest d R` is the left's tailOpen of a bare slot `Zs` at `Z₁`.

## Relation to G4's natural-iso modules

`SlotGenericCellsGamma1` (G4) packages the γ₁ slot bricks as natural isos in the slot *content* (`slotConjNatK`,
`slotConjCancelNatK`, `slotBoxSinkFuseNatK`, …, with a content functor `K`); this module reads the equational naturality
lemmas off them (`slotConj_natural`, `slotConjCancel_natural` from `slotConjNatK`/`slotConjCancelNatK` at `K = 𝟭`;
`slotBoxSinkFuseNat` of v2 is the `K = 𝟭` instance of `slotBoxSinkFuseNatK`, kept since landed). `assocInvNat_natural_third`
of `SlotRemovalSteps` is the instance `f = 𝟙 X`, `g = 𝟙 Y` of `SlotGenericCellsGamma2.assocInvNat_natural₃` (with the
identity 2-cell written as `𝟙` in place of `map₂ (𝟙 ×ₘ 𝟙)`); `sinkBottomPast_natural_right` there has no counterpart here
(`sinkBottomPast_eq_compNat` reads the brick as a `compNat`, a different statement).

## The two square templates (for the bridge author)

(T1) *Box past a 2-cell on a disjoint factor*, the shape of `slotPast_natural_iso`, `slotBoxSinkFuse_natural`,
`slotConj_natural`, `slotConjCancel_natural`: `brick Z ≪≫ whiskerRightIso (slotIso e R) rest = whiskerLeftIso rest'
(slotIso e R') ≪≫ brick Z'` — the slot content changes by `e` while the brick moves. Proof template: package the brick as
a natural iso of the slot functors (`compPairF`, `constF`, `tensorRF`, `slotBlockF`; `compPairNatIsoLeft/Right`,
`constNatIso`, `constMergeNatIso`, `tensorRightCompNatLeft/Right`, the `≪⊗≫` glue by `bicatCompNat _ _ (by slot_glue)`),
check `brickNat_app : (brickNat …).app Z = brick Z … := rfl`, and read `NatTrans.naturality`:
`ext; have h := (brickNat …).hom.naturality e.hom; simp only [compPairF_obj, constF_obj, Functor.comp_obj,
Functor.comp_map, Functor.id_obj, Functor.id_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
brickNat_hom_app] at h; simp only [slotIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]; exact h`.

(T2) *Box past the closed slot = box past the opened events*: `blockInterchange_comp` / `blockInterchange_comp_compNat`
(the interchange of `u ⊙ v` is the `compNat` of the two interchanges), `slotPast_comp` (`slotPast` at `Z₁ ⊙ Z₂` through
`slotSplit`), `slotPast_sinkSrc`, and at `f = T*` the opening `conjSlotOpen` with `slotConjCancel_box`. Unfolding lines
that work for such identities: `ext; simp only [the definitions, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Category.id_comp,
Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]` — keep `slotBoxUpper`,
`tensorRightComp` and `tensorRightIso₁₁` folded (`slotIso_hom'`), so that every 1-cell stays in `⊗ₘ` form and the atoms
match — then a `calc` whose coherence steps are closed by `bicategory` and whose content steps are single rewrites
(`← whisker_exchange`, a naturality lemma such as `tensorRightIso₁₁_tensorRightComp`, the right triangle identity
`CategoryTheory.Bicategory.Equivalence.right_triangle_hom' ((assocEquiv B).app (y₁, y₂, T))`, the syllepsis axioms). For
the tensorator identities the sandwich lemmas (`whiskerLeft_map₂_eq`, `map₂_whiskerRight_eq`,
`whiskerLeft_mapComp_assoc_inv`, `mapComp_whiskerRight_assoc_hom`, `@[reassoc]`) bring both sides to
`χ⁻¹ ; ⊗(2-cell of B × B) ; χ`, and `Prod.ext` with `simp` finishes.

* v6: `slotPast_boxUpper` (U2, the box moves of `g1sB` at `Zt`, steps 3, 12, 13, 14 through `conjSlotOpen`):
  `slotPast (U_{y₁} ⊗ f) G ≪≫ (slotBoxUpper f R ▷ _) = (_ ◁ slotBoxUpper f R') ≪≫ tlComp₂₂ y₁ (blockInterchange f G)`,
  from the diamond `assocInvNat_box_diamond` (the two pastings of `a•`'s naturality at `(U, f, G)`: `assocInvNat_comp`
  twice, `assocInvNat_natural` at the unitors, the tensorator identities `diamond_T`, `diamond_S`, the latter through
  the general `Pseudofunctor.unit_box`), the modification axiom `assocCounit_isModif (U, U, G)` and two
  `whisker_exchange`s; stated under `[SymmetricMonoidalBicategory B]` since `assocInvNat_comp` is.

* v7: the slot block on a 2-cell `slotCell θ R` (with `slotIso_hom_eq_slotCell`), `slotConj_natural₂`,
  `slotConjCancel_natural₂` (the naturality of `slotConj`, `slotConjCancel` at a 2-cell `θ : Z ⟶ Z'` of the content, for
  the non-invertible `π₀` of the dual-triangle bridges), the unit slot `unitSlot y₁ y₂ R` and `slotBoxUpper_id`
  (`slotBoxUpper (𝟙 y₂) R` = the unit slot then the unit boxes `(tlWhisk y₁ ι_{y₂,R} ; ι_{y₁,y₂⊗R})⁻¹`, from
  `assocInvNat_id_id_id`, restated through `tensorIdIso` as `assocInvNat_id_id_id'`).

* v8: the unnesting block (`sinkRegroupInv`, `slotSinkEventUnnest`, `slotSrcEventUnnest`, `slotEventsUnnestR`,
  `slotSrcEventUnnestL`, `slotSinkEventUnnestL`, `slotEventsUnnest`) now lives in `Cattrace.TwoDualizableData`, no longer
  nested inside `Cattrace.MonoidalBicategory` (same statements and proofs); the parts list below.

Part modules (they import this one, under `Cattrace.Bicategory.Monoidal.SlotUnitForms.`): `Syllepsis` (the de-mated
sylleptic axiom `syllepsis_tensor_left` with its mate calculus), `Modif` (the `IsModif` calculus of the mates and
tensorators, `slotPast_boxLower`, the lower-triangle lemmas, the regrouped source carry), `SrcCarry` and `SinkCarry` (the
composition laws of the source and sink carries), `Fuse` (the fused sink `ZPC2` of the side-B tail: `slotBoxSinkFuse_isModif`,
`slotBoxSinkFuse_sinkBottomPast`, the bricks `crossOverT`, `slotOverT`, `boxOverT`), `Hex` (the letter hexagons of the
carries), `SrcAcross` (the side-B source bricks), `EvSlot` (the unit slot and `C_E` in events), `Inserts` (the generic
insertion facts), `UpperTriangle` (`upperTriangleOpen_isModif`, `upperTriangleOpen_natural`, `upperTriangleOpen_slide`),
`Jump`, `MergeAssoc`, `TriangleCoherence`; to come: `XiCore` (the generic cores of the Ξ squares) and, in `Fuse`, the fuse
lemma `slotBoxSinkFuse_slideOverT` of the crossing steps.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section SlotNaturality

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `slotPast` is natural in the slot, in the form of isomorphisms (the landed `slotPast_natural` of
`SlotGenericCells`): a 2-cell `e : Z ≅ Z'` of the slot commutes with the move of `G` past it. With `e` the opening of
the slot at `Z₁`, every box move of a slot program past the closed slot (`g1sB` steps 3, 12, 13, 17, 18) is the same move
past the opened slot. -/
theorem slotPast_natural_iso {y₁ y₂ R R' : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (G : R ⟶ R') :
    slotPast Z G ≪≫ whiskerRightIso (slotIso e R) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (slotIso e R') ≪≫ slotPast Z' G := by
  ext
  simp only [slotIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact (slotPast_natural e.hom G).symm

end SlotNaturality

section SlotBricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-! ### The right twin's slot bricks (G3 worker ad855), merged verbatim -/

/-- The slot `Z₁ ⊙ Z₂` on the pair `(y₁, y₂)` with the rest `R` is the slot `Z₁` followed by the slot `Z₂`
(`tensorRightComp`, the unit of `a` inserted at the middle `(y₁ ⊗ y₂) ⊗ R`). -/
def slotSplit {y₁ y₂ : B} (Z₁ Z₂ : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (R : B) :
    assocInv y₁ y₂ R ≫ ((Z₁ ≫ Z₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅
      (assocInv y₁ y₂ R ≫ (Z₁ ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ≫ (assocInv y₁ y₂ R ≫ (Z₂ ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) :=
  (whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (tensorRightComp Z₁ Z₂ R).symm (assoc y₁ y₂ R)) :
      assocInv y₁ y₂ R ≫ ((Z₁ ≫ Z₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅
        assocInv y₁ y₂ R ≫ ((Z₁ ⊗ₘ 𝟙 R) ≫ (Z₂ ⊗ₘ 𝟙 R)) ≫ assoc y₁ y₂ R) ≪⊗≫
    (whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (Z₁ ⊗ₘ 𝟙 R)
      (whiskerRightIso (assocUnit y₁ y₂ R) ((Z₂ ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R))) :
      assocInv y₁ y₂ R ≫ (Z₁ ⊗ₘ 𝟙 R) ≫ 𝟙 ((y₁ ⊗ y₂) ⊗ R) ≫ (Z₂ ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅
        assocInv y₁ y₂ R ≫ (Z₁ ⊗ₘ 𝟙 R) ≫ (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ≫ (Z₂ ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ≪⊗≫
    Iso.refl _

/-- `slotIso` is functorial in the isomorphism of slot 1-cells. -/
theorem slotIso_trans {y₁ y₂ : B} {Z Z' Z'' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (e' : Z' ≅ Z'') (R : B) :
    slotIso (e ≪≫ e') R = slotIso e R ≪≫ slotIso e' R := by
  ext
  simp only [slotIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  rw [show (e.hom ×ₘ 𝟙 (𝟙 R)) ≫ (e'.hom ×ₘ 𝟙 (𝟙 R)) = (e.hom ≫ e'.hom) ×ₘ 𝟙 (𝟙 R) from
    Prod.hom_ext rfl (Category.comp_id _)]

/-- `slotIso` at the identity is the identity. -/
theorem slotIso_refl {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (R : B) : slotIso (Iso.refl Z) R = Iso.refl _ := by
  ext
  simp only [slotIso, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [show (𝟙 Z ×ₘ 𝟙 (𝟙 R)) = 𝟙 (Z ×ₘ 𝟙 R) from rfl, PrelaxFunctor.map₂_id, id_whiskerRight,
    Bicategory.whiskerLeft_id]

/-- `slotBoxUpper` is natural in the box: the slot `U_{y₁} ⊗ f` rewritten by `U ⊗ e` is the box rewritten by `e`. -/
theorem slotBoxUpper_natural {y₁ y₂ : B} {f f' : y₂ ⟶ y₂} (e : f ≅ f') (R : B) :
    slotIso (tlWhisk y₁ e) R ≪≫ slotBoxUpper f' R = slotBoxUpper f R ≪≫ tlWhisk y₁ (trWhisk e R) := by
  ext
  simp only [slotIso, slotBoxUpper, tlWhisk, trWhisk, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso, Category.id_comp, Category.comp_id,
    Category.assoc, id_whiskerRight]
  have h' : assocInv y₁ y₂ R ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ e.hom) ×ₘ 𝟙 (𝟙 R)) ≫
      (assocInvNat (𝟙 y₁) f' (𝟙 R)).inv = (assocInvNat (𝟙 y₁) f (𝟙 R)).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 R))) ▷ assocInv y₁ y₂ R := by
    rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
    exact assocInvNat_natural (𝟙 (𝟙 y₁)) e.hom (𝟙 (𝟙 R))
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h', comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The slot `f ⊗ U_{y₂}` (a box on the lower strand of the pair) with the rest `R` is the box `f` on `y₁` with the rest
`y₂ ⊗ R` (the naturality of `a•` at `(f, U, U)`, the unit constraint, the counit of `a`): the lower twin of `slotBoxUpper`,
the shape of the closed slot `Z₁' = T_A ⊗ U` before `lowerTriangleOpen d (y₂ ⊗ R)` opens it at its depth. -/
def slotBoxLower {y₁ y₂ : B} (f : y₁ ⟶ y₁) (R : B) :
    assocInv y₁ y₂ R ≫ ((f ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅ f ⊗ₘ 𝟙 (y₂ ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat f (𝟙 y₂) (𝟙 R)).symm ≪≫
      whiskerRightIso (tensorIdRight f y₂ R) (assocInv y₁ y₂ R)) (assoc y₁ y₂ R) ≪⊗≫
    whiskerLeftIso (f ⊗ₘ 𝟙 (y₂ ⊗ R)) (assocCounit y₁ y₂ R) ≪⊗≫ Iso.refl _

end SlotBricks

section Sandwich

/-! ### The tensorator sandwiches: a pseudofunctor's associativity and whiskering axioms, solved for the whiskered
constraints (`F f ◁ χ_{g,h} ; α⁻¹ ; χ⁻¹_{f,g} ▷ F h = χ⁻¹_{f,g⊙h} ; F(α⁻¹) ; χ_{f⊙g,h}` and its kin) -/

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor's image of a left whiskering, solved for the whiskering: `F f ◁ F η = χ⁻¹ ; F (f ◁ η) ; χ`. -/
@[reassoc]
theorem whiskerLeft_map₂_eq {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    F.map f ◁ F.map₂ η = (F.mapComp f g).inv ≫ F.map₂ (f ◁ η) ≫ (F.mapComp f h).hom := by
  rw [F.map₂_whisker_left]; simp

/-- A pseudofunctor's image of a right whiskering, solved for the whiskering. -/
@[reassoc]
theorem map₂_whiskerRight_eq {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    F.map₂ η ▷ F.map h = (F.mapComp f h).inv ≫ F.map₂ (η ▷ h) ≫ (F.mapComp g h).hom := by
  rw [F.map₂_whisker_right]; simp

/-- The associativity of the tensorators, read as a sandwich: `F f ◁ χ_{g,h} ; α⁻¹ ; χ⁻¹_{f,g} ▷ F h`. -/
@[reassoc]
theorem whiskerLeft_mapComp_assoc_inv {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map f ◁ (F.mapComp g h).hom ≫ (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h =
      (F.mapComp f (g ≫ h)).inv ≫ F.map₂ (α_ f g h).inv ≫ (F.mapComp (f ≫ g) h).hom := by
  rw [eq_comm, Iso.inv_comp_eq, F.mapComp_assoc_right_hom_assoc]; simp

/-- The associativity of the tensorators, read as a sandwich: `χ_{f,g} ▷ F h ; α ; F f ◁ χ⁻¹_{g,h}`. -/
@[reassoc]
theorem mapComp_whiskerRight_assoc_hom {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.mapComp f g).hom ▷ F.map h ≫ (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ (F.mapComp g h).inv =
      (F.mapComp (f ≫ g) h).inv ≫ F.map₂ (α_ f g h).hom ≫ (F.mapComp f (g ≫ h)).hom := by
  rw [eq_comm, Iso.inv_comp_eq, F.mapComp_assoc_left_hom_assoc]; simp

end Sandwich

section BlockInterchangeComp

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (U2) **The interchange of a composite block** `u ⊙ v` with `G` is the pasting of the two interchanges through the
tensorator `tensorRightComp u v`: `blockInterchange (u ⊙ v) G = ((U ⊗ G) ◁ χ⁻¹) ; α⁻¹ ; (blockInterchange u G ▷ (v ⊗ U)) ;
α ; ((u ⊗ U) ◁ blockInterchange v G) ; α⁻¹ ; (χ ▷ (U ⊗ G))` (the middle five factors are `compNat` of the two squares).
The opened triangle `T* = (U ⊗ E*_8) ⊙ C*_7` moves past `G` as its two events do; `slotPast_comp` (the right twin) reads
it. Proof: both sides are the sandwich `χ⁻¹ ; ⊗(2-cell of B × B) ; χ` by the associativity of the tensorator
(`whiskerLeft_mapComp_assoc_inv`, `mapComp_whiskerRight_assoc_hom`) and its naturality on whiskerings
(`whiskerLeft_map₂_eq`, `map₂_whiskerRight_eq`); the two 2-cells of `B × B` agree componentwise by coherence. -/
theorem blockInterchange_comp {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    blockInterchange (u ≫ v) G =
      whiskerLeftIso (𝟙 X ⊗ₘ G) (tensorRightComp u v Y').symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (blockInterchange u G) (v ⊗ₘ 𝟙 Y') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v G) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorRightComp u v Y) (𝟙 X'' ⊗ₘ G) := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, tensorRightComp, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_mapComp_assoc_inv_assoc (tensorFun B) (𝟙 X ×ₘ G) (u ×ₘ 𝟙 Y') (v ×ₘ 𝟙 Y'),
    whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc,
    mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ G) (v ×ₘ 𝟙 Y'), Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_mapComp_assoc_inv_assoc (tensorFun B) (u ×ₘ 𝟙 Y) (v ×ₘ 𝟙 Y) (𝟙 X'' ×ₘ G), Iso.hom_inv_id_assoc,
    map₂_whiskerRight_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  apply Prod.ext
  all_goals (dsimp; simp)

/-- `blockInterchange_comp` in the square calculus: the middle five factors are `compNat` of the two interchange squares
(the form `slotPast_comp` and the right twin's bricks use). -/
theorem blockInterchange_comp_compNat {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    blockInterchange (u ≫ v) G =
      whiskerLeftIso (𝟙 X ⊗ₘ G) (tensorRightComp u v Y').symm ≪≫
        compNat (blockInterchange u G) (blockInterchange v G) ≪≫
        whiskerRightIso (tensorRightComp u v Y) (𝟙 X'' ⊗ₘ G) := by
  rw [blockInterchange_comp]
  ext
  simp [compNat]

end BlockInterchangeComp


/-! ### The square calculus and the composition laws of the slot bricks (G3 worker ad855, merged verbatim) -/

section Squares

variable {C : Type u} [Bicategory.{w, v} C]

/-- `compNat` is associative up to the associators of the vertical sides. -/
theorem compNat_assoc {P Q R S T U V W : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {s₃ : S ⟶ T} {t₁ : P ⟶ U}
    {y₁ : U ⟶ R} {t₂ : U ⟶ V} {y₂ : V ⟶ S} {t₃ : V ⟶ W} {y : W ⟶ T} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁)
    (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y) :
    compNat (compNat n₁ n₂) n₃ =
      whiskerLeftIso x (α_ s₁ s₂ s₃) ≪≫ compNat n₁ (compNat n₂ n₃) ≪≫ whiskerRightIso (α_ t₁ t₂ t₃).symm y := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- An isomorphism of the first upper side moves out of `compNat` as a whiskering. -/
theorem compNat_conj_upper {P Q R S T U : C} {x : P ⟶ Q} {s₁ s₁' : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (e : s₁' ≅ s₁) (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerLeftIso x e ≪≫ n) m = whiskerLeftIso x (whiskerRightIso e s₂) ≪≫ compNat n m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, 
    comp_whiskerRight]
  bicategory

/-- An isomorphism of the first lower side moves out of `compNat` as a whiskering. -/
theorem compNat_conj_lower {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ t₁' : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (e : t₁ ≅ t₁') (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (n ≪≫ whiskerRightIso e y₁) m = compNat n m ≪≫ whiskerRightIso (whiskerRightIso e t₂) y := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, 
    comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- An isomorphism of the middle side passes from the first square to the second. -/
theorem compNat_conj_middle {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (e : y₁ ≅ y₁') (m : y₁' ≫ s₂ ≅ t₂ ≫ y) :
    compNat (n ≪≫ whiskerLeftIso t₁ e) m = compNat n (whiskerRightIso e s₂ ≪≫ m) := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- An isomorphism of the second upper side moves out of `compNat` as a whiskering (one `whisker_exchange`). -/
theorem compNat_conj_upper₂ {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ s₂' : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (f : s₂' ≅ s₂) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat n (whiskerLeftIso y₁ f ≪≫ m) = whiskerLeftIso x (whiskerLeftIso s₁ f) ≪≫ compNat n m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- An isomorphism of the second lower side moves out of `compNat` as a whiskering. -/
theorem compNat_conj_lower₂ {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ t₂' : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (f : t₂ ≅ t₂') :
    compNat n (m ≪≫ whiskerRightIso f y) = compNat n m ≪≫ whiskerRightIso (whiskerLeftIso t₁ f) y := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  rw [associator_inv_naturality_middle]

/-- Pasting the unit swap of an identity-like factor `e ≅ U` before a square is conjugating the square by the unit
constraints (one `whisker_exchange`). -/
theorem compNat_unitSwap {X X' Q T : C} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X')
    {s : X' ⟶ Q} {t : X ⟶ T} {y : T ⟶ Q} (m : g ≫ s ≅ t ≫ y) :
    compNat (unitSwapIso ι ι' g).symm m =
      whiskerLeftIso g (whiskerRightIso ι' s ≪≫ λ_ s) ≪≫ m ≪≫
        whiskerRightIso ((λ_ t).symm ≪≫ whiskerRightIso ι.symm t) y := by
  ext
  simp only [compNat_hom, unitSwapIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  bicategory

/-- `compNat_assoc` read from the right-nested side. -/
theorem compNat_assoc' {P Q R S T U V W : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {s₃ : S ⟶ T} {t₁ : P ⟶ U}
    {y₁ : U ⟶ R} {t₂ : U ⟶ V} {y₂ : V ⟶ S} {t₃ : V ⟶ W} {y : W ⟶ T} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁)
    (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y) :
    compNat n₁ (compNat n₂ n₃) =
      whiskerLeftIso x (α_ s₁ s₂ s₃).symm ≪≫ compNat (compNat n₁ n₂) n₃ ≪≫ whiskerRightIso (α_ t₁ t₂ t₃) y := by
  rw [compNat_assoc]; ext; simp

theorem whiskerLeftIso_trans' {a b c : C} (f : a ⟶ b) {g h k : b ⟶ c} (e : g ≅ h) (e' : h ≅ k) :
    whiskerLeftIso f (e ≪≫ e') = whiskerLeftIso f e ≪≫ whiskerLeftIso f e' := by ext; simp

theorem whiskerRightIso_trans' {a b c : C} {g h k : a ⟶ b} (e : g ≅ h) (e' : h ≅ k) (f : b ⟶ c) :
    whiskerRightIso (e ≪≫ e') f = whiskerRightIso e f ≪≫ whiskerRightIso e' f := by ext; simp

theorem whiskerLeftIso_trans_assoc {a b c : C} (f : a ⟶ b) {g h k : b ⟶ c} {l : a ⟶ c} (e : g ≅ h) (e' : h ≅ k)
    (m : f ≫ k ≅ l) : whiskerLeftIso f e ≪≫ (whiskerLeftIso f e' ≪≫ m) = whiskerLeftIso f (e ≪≫ e') ≪≫ m := by
  ext; simp

theorem whiskerRightIso_trans_assoc {a b c : C} {g h k : a ⟶ b} (e : g ≅ h) (e' : h ≅ k) (f : b ⟶ c) {l : a ⟶ c}
    (m : k ≫ f ≅ l) : whiskerRightIso e f ≪≫ (whiskerRightIso e' f ≪≫ m) = whiskerRightIso (e ≪≫ e') f ≪≫ m := by
  ext; simp

/-- Isomorphisms of both sides of the second square move out of `compNat` as whiskerings. -/
theorem compNat_sandwich {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ s₂' : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ t₂' : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (F : s₂' ≅ s₂) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (G : t₂ ≅ t₂') :
    compNat n (whiskerLeftIso y₁ F ≪≫ m ≪≫ whiskerRightIso G y) =
      whiskerLeftIso x (whiskerLeftIso s₁ F) ≪≫ compNat n m ≪≫ whiskerRightIso (whiskerLeftIso t₁ G) y := by
  rw [compNat_conj_upper₂, compNat_conj_lower₂]

/-- The splitting of a slot block `p ⊙ (s ⊙ q)` along `e : s₁ ⊙ s₂ ≅ s` and a unit `u : U_M ≅ q₁ ⊙ p₁` at the middle
object `M` of the split: the generic form of `slotSplit` (`e = tensorRightComp Z₁ Z₂ R`, `q₁ = a`, `p₁ = a•`,
`u = assocUnit y₁ y₂ R`) and of `slotSinkSrc` (`s₁ = F ⊗ U`, `s₂ = S ⊗ U`, `q₁ = L_R`, `p₁ = L•_R`, `u = lunitUnitIso' R`). -/
def splitSq {X Y M Y₁ : C} {p : Y ⟶ X} {q : X ⟶ Y} {s₁ : X ⟶ M} {s₂ : M ⟶ X} {s : X ⟶ X} {q₁ : M ⟶ Y₁}
    {p₁ : Y₁ ⟶ M} (e : s₁ ≫ s₂ ≅ s) (u : 𝟙 M ≅ q₁ ≫ p₁) :
    p ≫ (s ≫ q) ≅ (p ≫ (s₁ ≫ q₁)) ≫ (p₁ ≫ (s₂ ≫ q)) :=
  (whiskerLeftIso p (whiskerRightIso e.symm q) : p ≫ (s ≫ q) ≅ p ≫ ((s₁ ≫ s₂) ≫ q)) ≪⊗≫
    (whiskerLeftIso p (whiskerLeftIso s₁ (whiskerRightIso u (s₂ ≫ q))) :
      p ≫ (s₁ ≫ 𝟙 M ≫ (s₂ ≫ q)) ≅ p ≫ (s₁ ≫ (q₁ ≫ p₁) ≫ (s₂ ≫ q))) ≪⊗≫ Iso.refl _

/-- **The composition law of a slot-type square.** A square `κ⁻ ; b ; κ` around a slot `s = s₁ ⊙ s₂` whose middle
square `b` is `compNat b₁ b₂` conjugated by the splitting `e`, followed by the splitting of the slot block, is the
pasting of the two squares `κ⁻ ; b₁ ; κ` and `κ⁻ ; b₂ ; κ` after the splitting, provided `κ ; κ⁻` is the unit swap
of `q ⊙ p ≅ U` (the modification axiom of the unit `u`). -/
theorem compNat_split {Y Y' X X' M M' Y₁ Y₁' : C} {A : Y ⟶ Y'} {p : Y ⟶ X} {p' : Y' ⟶ X'} {U : X ⟶ X'}
    {q : X ⟶ Y} {q' : X' ⟶ Y'} {s₁ : X ⟶ M} {s₂ : M ⟶ X} {s : X ⟶ X} {s₁' : X' ⟶ M'} {s₂' : M' ⟶ X'}
    {s' : X' ⟶ X'} {U₁ : M ⟶ M'} {q₁ : M ⟶ Y₁} {p₁ : Y₁ ⟶ M} {q₁' : M' ⟶ Y₁'} {p₁' : Y₁' ⟶ M'} {A₁ : Y₁ ⟶ Y₁'}
    (κi : A ≫ p' ≅ p ≫ U) (b₁ : U ≫ s₁' ≅ s₁ ≫ U₁) (b₂ : U₁ ≫ s₂' ≅ s₂ ≫ U) (κ : U ≫ q' ≅ q ≫ A)
    (κ₁ : U₁ ≫ q₁' ≅ q₁ ≫ A₁) (κ₁i : A₁ ≫ p₁' ≅ p₁ ≫ U₁) (e : s₁ ≫ s₂ ≅ s) (e' : s₁' ≫ s₂' ≅ s')
    (u : 𝟙 M ≅ q₁ ≫ p₁) (u' : 𝟙 M' ≅ q₁' ≫ p₁') (hU : compNat κ₁ κ₁i = (unitSwapIso u.symm u'.symm U₁).symm) :
    compNat κi (compNat (whiskerLeftIso U e'.symm ≪≫ compNat b₁ b₂ ≪≫ whiskerRightIso e U) κ) ≪≫
        whiskerRightIso (splitSq e u) A =
      whiskerLeftIso A (splitSq e' u') ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (compNat κi (compNat b₁ κ₁)) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (compNat κ₁i (compNat b₂ κ)) ≪≫ (α_ _ _ _).symm := by
  show _ = whiskerLeftIso A (splitSq e' u') ≪≫ compNat (compNat κi (compNat b₁ κ₁)) (compNat κ₁i (compNat b₂ κ))
  rw [compNat_assoc κi (compNat b₁ κ₁), compNat_assoc b₁ κ₁, compNat_assoc' κ₁ κ₁i, hU, compNat_unitSwap,
    compNat_conj_upper (e'.symm), compNat_conj_lower _ e, compNat_assoc b₁ b₂]
  simp only [Iso.trans_assoc, whiskerLeftIso_trans_assoc, ← whiskerRightIso_trans']
  rw [compNat_sandwich b₁]
  simp only [Iso.trans_assoc, whiskerLeftIso_trans_assoc, ← whiskerRightIso_trans']
  rw [compNat_sandwich κi, compNat_sandwich κi]
  have hP : splitSq e' u' = whiskerLeftIso p' (whiskerRightIso e'.symm q' ≪≫ α_ s₁' s₂' q') ≪≫
      (whiskerLeftIso p' (α_ s₁' q₁' (p₁' ≫ s₂' ≫ q') ≪≫ whiskerLeftIso s₁' ((α_ q₁' p₁' (s₂' ≫ q')).symm ≪≫
        whiskerRightIso u'.symm (s₂' ≫ q') ≪≫ λ_ (s₂' ≫ q')))).symm ≪≫
      (α_ p' (s₁' ≫ q₁') (p₁' ≫ s₂' ≫ q')).symm := by
    ext
    simp only [splitSq, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.left'_iso,
      Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
      id_whiskerRight]
  have hS : splitSq e u = (whiskerLeftIso p ((α_ s₁ s₂ q).symm ≪≫ whiskerRightIso e q)).symm ≪≫
      whiskerLeftIso p (whiskerLeftIso s₁ ((λ_ (s₂ ≫ q)).symm ≪≫ whiskerRightIso u.symm.symm (s₂ ≫ q) ≪≫
        α_ q₁ p₁ (s₂ ≫ q)) ≪≫ (α_ s₁ q₁ (p₁ ≫ s₂ ≫ q)).symm) ≪≫ (α_ p (s₁ ≫ q₁) (p₁ ≫ s₂ ≫ q)).symm := by
    ext
    simp only [splitSq, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.left'_iso,
      Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
      id_whiskerRight]
  rw [hP, hS]
  simp only [Iso.trans_assoc, whiskerLeftIso_trans_assoc, ← whiskerRightIso_trans',
    Iso.symm_self_id, 
    Iso.self_symm_id_assoc, Iso.trans_refl]

end Squares

section SlotComp

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The square `κ⁻ : (U ⊗ (U ⊗ G)) ⊙ a• ≅ a• ⊙ (U_{y₁⊗y₂} ⊗ G)` of `slotPast` (the naturality of `a•` at `(U, U, G)` and
the unit constraint). -/
def slotKappaInv (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ assocInv y₁ y₂ R' ≅ assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ G) :=
  assocInvNat (𝟙 y₁) (𝟙 y₂) G ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ G)

/-- The square `κ : (U_{y₁⊗y₂} ⊗ G) ⊙ a ≅ a ⊙ (U ⊗ (U ⊗ G))` of `slotPast`. -/
def slotKappa (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    (𝟙 (y₁ ⊗ y₂) ⊗ₘ G) ≫ assoc y₁ y₂ R' ≅ assoc y₁ y₂ R ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) :=
  whiskerRightIso (tensorIdLeft y₁ y₂ G).symm (assoc y₁ y₂ R') ≪≫ assocNat (𝟙 y₁) (𝟙 y₂) G

/-- `slotPast Z G` is the pasting of the three squares `κ⁻`, `blockInterchange Z G`, `κ`. -/
theorem slotPast_eq_compNat {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    slotPast Z G = compNat (slotKappaInv y₁ y₂ G) (compNat (blockInterchange Z G) (slotKappa y₁ y₂ G)) := by
  ext
  simp only [slotPast, slotKappaInv, slotKappa, compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]

/-- The unit axiom of the squares `κ`, `κ⁻`: `κ ; κ⁻` carries `U_{y₁⊗y₂} ⊗ G` through `a ⊙ a•`, which is the unit swap of
`a ⊙ a• ≅ U` past it (the modification axiom `assocUnit_isModif` of the unit of `a`, conjugated by `tensorIdLeft`). -/
theorem slotKappa_kappaInv (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    compNat (slotKappa y₁ y₂ G) (slotKappaInv y₁ y₂ G) =
      (unitSwapIso (assocUnit y₁ y₂ R).symm (assocUnit y₁ y₂ R').symm (𝟙 (y₁ ⊗ y₂) ⊗ₘ G)).symm := by
  have h := (assocUnit_isModif (𝟙 y₁) (𝟙 y₂) G).eq
  simp only [compNat_hom, idNat_hom] at h
  ext
  simp only [compNat_hom, slotKappa, slotKappaInv, unitSwapIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  have h' : (α_ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G) (assoc y₁ y₂ R') (assocInv y₁ y₂ R')).inv ≫
      (assocNat (𝟙 y₁) (𝟙 y₂) G).hom ▷ assocInv y₁ y₂ R' ≫
      (α_ (assoc y₁ y₂ R) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G) (assocInv y₁ y₂ R')).hom ≫
      assoc y₁ y₂ R ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) G).hom ≫
      (α_ (assoc y₁ y₂ R) (assocInv y₁ y₂ R) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G)).inv =
    ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G) ◁ (assocUnit y₁ y₂ R').inv ≫
      (((ρ_ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G)).hom ≫ (λ_ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G)).inv) ≫
        (assocUnit y₁ y₂ R).hom ▷ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G)) := by
    rw [← h, ← Category.assoc (((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G) ◁ (assocUnit y₁ y₂ R').inv), ← Bicategory.whiskerLeft_comp,
      Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp]
  rw [← associator_inv_naturality_left_assoc, associator_inv_naturality_right, reassoc_of% h',
    ← whisker_exchange_assoc, rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.comp_id]

theorem slotSplit_eq_splitSq {y₁ y₂ : B} (Z₁ Z₂ : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (R : B) :
    slotSplit Z₁ Z₂ R = splitSq (tensorRightComp Z₁ Z₂ R) (assocUnit y₁ y₂ R) := rfl

theorem slotSinkSrc_eq_splitSq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (R : B) :
    slotSinkSrc F S R = splitSq (tensorRightComp F S R) (lunitUnitIso' R) := rfl

/-- `sinkBottomPast F G` is the pasting of `κ⁻`, `blockInterchange F G` and the naturality of `L`. -/
theorem sinkBottomPast_eq_compNat {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ R') :
    sinkBottomPast F G = compNat (slotKappaInv y₁ y₂ G) (compNat (blockInterchange F G) (lunitNat G)) := by
  ext
  simp only [sinkBottomPast, slotKappaInv, compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]

/-- `srcBottomPast S G` is the pasting of the naturality of `L•`, `blockInterchange S G` and `κ`. -/
theorem srcBottomPast_eq_compNat {z₁ z₂ R R' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (G : R ⟶ R') :
    srcBottomPast S G = compNat (lunitInvNaturality G) (compNat (blockInterchange S G) (slotKappa z₁ z₂ G)) := by
  ext
  simp only [srcBottomPast, slotKappa, compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    id_whiskerRight]

/-- The unit axiom of the naturality squares of `L`, `L•`: the modification axiom `lunitUnit_isModif`. -/
theorem lunitNat_lunitInvNaturality {R R' : B} (G : R ⟶ R') :
    compNat (lunitNat G) (lunitInvNaturality G) =
      (unitSwapIso (lunitUnitIso' R).symm (lunitUnitIso' R').symm (𝟙 (unitObj B) ⊗ₘ G)).symm := by
  have h : (𝟙 (unitObj B) ⊗ₘ G) ◁ (lunitUnitIso' R').hom ≫ (compNat (lunitNat G) (lunitInvNaturality G)).hom =
      ((ρ_ (𝟙 (unitObj B) ⊗ₘ G)).hom ≫ (λ_ (𝟙 (unitObj B) ⊗ₘ G)).inv) ≫
        (lunitUnitIso' R).hom ▷ (𝟙 (unitObj B) ⊗ₘ G) := (lunitUnit_isModif G).eq
  have h' : (compNat (lunitNat G) (lunitInvNaturality G)).hom = (𝟙 (unitObj B) ⊗ₘ G) ◁ (lunitUnitIso' R').inv ≫
      (((ρ_ (𝟙 (unitObj B) ⊗ₘ G)).hom ≫ (λ_ (𝟙 (unitObj B) ⊗ₘ G)).inv) ≫
        (lunitUnitIso' R).hom ▷ (𝟙 (unitObj B) ⊗ₘ G)) := by
    rw [← h, ← Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  ext
  rw [h']
  simp only [unitSwapIso, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]

/-- `slotPast` at a composite slot `Z₁ ⊙ Z₂` is the two bricks through `slotSplit` (`blockInterchange` of a composite). -/
theorem slotPast_comp {y₁ y₂ R R' : B} (Z₁ Z₂ : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    slotPast (Z₁ ≫ Z₂) G ≪≫ whiskerRightIso (slotSplit Z₁ Z₂ R) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (slotSplit Z₁ Z₂ R') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (slotPast Z₁ G) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (slotPast Z₂ G) ≪≫ (α_ _ _ _).symm := by
  rw [slotPast_eq_compNat, slotPast_eq_compNat, slotPast_eq_compNat, blockInterchange_comp_compNat,
    slotSplit_eq_splitSq, slotSplit_eq_splitSq]
  exact compNat_split _ _ _ _ _ _ _ _ _ _ (slotKappa_kappaInv y₁ y₂ G)

/-- `slotPast` at a slot `F ⊙ S` (a sink then a source on the pair) is `sinkBottomPast F G` then `srcBottomPast S G`,
through `slotSinkSrc` (the node's step 2: the transport of a composite is the composite of the transports). -/
theorem slotPast_sinkSrc {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    slotPast (F ≫ S) G ≪≫ whiskerRightIso (slotSinkSrc F S R) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (slotSinkSrc F S R') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (sinkBottomPast F G) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (srcBottomPast S G) ≪≫
        (α_ _ _ _).symm := by
  rw [slotPast_eq_compNat, sinkBottomPast_eq_compNat, srcBottomPast_eq_compNat, blockInterchange_comp_compNat,
    slotSinkSrc_eq_splitSq, slotSinkSrc_eq_splitSq]
  exact compNat_split _ _ _ _ _ _ _ _ _ _ (lunitNat_lunitInvNaturality G)

end SlotComp

section BoxOut

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- (B) The box read out of the slot (`slotBoxUpper`) and carried back in past the next `a•` (`assocInvNat`) is the
cancellation of `a ⊙ a•` between the two events by the unit of `a`. -/
theorem slotBoxUpper_assocInvNat {y₁ y₂ T : B} (f : y₂ ⟶ y₂) {W : B} (R : (y₁ ⊗ y₂) ⊗ T ⟶ W) :
    (slotBoxUpper f T).hom ▷ (assocInv y₁ y₂ T ≫ R) ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 y₁) f (𝟙 T)).hom ▷ R ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ assocInv y₁ y₂ T ◁ (α_ _ _ _).hom ≫
        assocInv y₁ y₂ T ◁ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ◁ ((α_ _ _ _).inv ≫ (assocUnit y₁ y₂ T).inv ▷ R ≫ (λ_ R).hom) := by
  simp only [slotBoxUpper, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, 
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, 
    id_whiskerRight]
  have tri : (α_ (assocInv y₁ y₂ T) (assoc y₁ y₂ T) (assocInv y₁ y₂ T)).inv ≫
      (assocCounit y₁ y₂ T).hom ▷ assocInv y₁ y₂ T ≫ (λ_ (assocInv y₁ y₂ T)).hom =
      assocInv y₁ y₂ T ◁ (assocUnit y₁ y₂ T).inv ≫ (ρ_ (assocInv y₁ y₂ T)).hom := by
    rw [Iso.inv_comp_eq]
    exact (CategoryTheory.Bicategory.Equivalence.right_triangle_hom' ((assocEquiv B).app (y₁, y₂, T))).symm
  calc _ = (α_ (assocInv y₁ y₂ T) (((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ R)).hom ≫
        assocInv y₁ y₂ T ◁ (α_ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ R)).hom ≫
        assocInv y₁ y₂ T ◁ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ◁ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) R).inv ≫
        (α_ (assocInv y₁ y₂ T) ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ≫ R)).inv ≫
        (assocInvNat (𝟙 y₁) f (𝟙 T)).inv ▷ ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ≫ R) ≫
        (α_ (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) (assocInv y₁ y₂ T) ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ≫ R)).hom ≫
        (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) ◁ (α_ (assocInv y₁ y₂ T) (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) R).inv ≫
        (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) ◁ (((α_ (assocInv y₁ y₂ T) (assoc y₁ y₂ T) (assocInv y₁ y₂ T)).inv ≫
          (assocCounit y₁ y₂ T).hom ▷ assocInv y₁ y₂ T ≫ (λ_ (assocInv y₁ y₂ T)).hom) ▷ R) ≫
        (α_ (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) (assocInv y₁ y₂ T) R).inv ≫ (assocInvNat (𝟙 y₁) f (𝟙 T)).hom ▷ R ≫
        (α_ (assocInv y₁ y₂ T) ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) R).hom := by bicategory
    _ = (α_ (assocInv y₁ y₂ T) (((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ R)).hom ≫
        assocInv y₁ y₂ T ◁ (α_ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ R)).hom ≫
        assocInv y₁ y₂ T ◁ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ◁ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) R).inv ≫
        (α_ (assocInv y₁ y₂ T) ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ≫ R)).inv ≫
        (assocInvNat (𝟙 y₁) f (𝟙 T)).inv ▷ ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ≫ R) ≫
        ((𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) ≫ assocInv y₁ y₂ T) ◁ ((assocUnit y₁ y₂ T).inv ▷ R) ≫
        ((𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) ≫ assocInv y₁ y₂ T) ◁ (λ_ R).hom ≫ (assocInvNat (𝟙 y₁) f (𝟙 T)).hom ▷ R ≫
        (α_ (assocInv y₁ y₂ T) ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T) R).hom := by
      rw [tri]
      bicategory
    _ = _ := by
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
      bicategory

end BoxOut

/-! ### Unnesting the opened slot at depth (the right twin's `slotEventsUnnestR`; G3 worker ad855, merged verbatim up to
the direction of `assocInvNat` in `srcRegroup`) -/

section Unnest

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A source on `(z₁, z₂)` with the rest `r ⊗ T` above regrouped onto the block `z₁ ⊗ (z₂ ⊗ r)` (the mirror of
`sinkRegroup`): `L•_{r⊗T} ⊙ (S ⊗ U_{r⊗T}) ⊙ a ≅ ((L•_r ⊙ (S ⊗ U_r) ⊙ a) ⊗ U_T) ⊙ a ⊙ (U ⊗ a)` (Stay's `λ` for `L•`,
the naturality of `a•` at `(S, U, U)`, the unit constraint, the pentagonator, the counit of `a`). -/
def srcRegroup {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) :
    lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T) ≅
      ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 T) ≫
        (assoc z₁ (z₂ ⊗ r) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T)) :=
  (whiskerRightIso (tensorRightComp₃ (lunitInv r) (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) T).symm
      (assoc z₁ (z₂ ⊗ r) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T)) ≪⊗≫
    whiskerRightIso (lunitInvTensor r T)
      (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T) ≫ (assoc z₁ z₂ r ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T)) ≪⊗≫
    whiskerLeftIso (lunitInv (r ⊗ T))
      (whiskerRightIso (assocInvNat S (𝟙 r) (𝟙 T)).symm
        ((assoc z₁ z₂ r ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T))) ≪⊗≫
    whiskerLeftIso (lunitInv (r ⊗ T))
      (whiskerRightIso (tensorIdRight S r T)
        (assocInv (z₁ ⊗ z₂) r T ≫ (assoc z₁ z₂ r ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T))) ≪⊗≫
    whiskerLeftIso (lunitInv (r ⊗ T)) (whiskerLeftIso (S ⊗ₘ 𝟙 (r ⊗ T))
      (whiskerLeftIso (assocInv (z₁ ⊗ z₂) r T) (pentagonator z₁ z₂ r T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocCounit (z₁ ⊗ z₂) r T) (assoc z₁ z₂ (r ⊗ T)) ≪≫ λ_ _)) ≪⊗≫
    Iso.refl _).symm

/-- `slotBoxUpper` for a box `f : y₂ ⟶ y₂'` that is not an endo-1-cell (the same cells). -/
def slotBoxUpper' {y₁ y₂ y₂' : B} (f : y₂ ⟶ y₂') (R : B) :
    assocInv y₁ y₂ R ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂' R ≅ 𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 y₁) f (𝟙 R)).symm (assoc y₁ y₂' R) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) (assocCounit y₁ y₂' R) ≪⊗≫ Iso.refl _

end Unnest

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- The sink `E_6` on `(A*, A)` with the rest `A*`, tensored with `U_R`, is the sink with the rest `A* ⊗ R` after the
associators `a ⊙ (U ⊗ a)` (`sinkRegroup d.ev d.dual R` read backwards, the units of `a`). -/
def sinkRegroupInv (R : B) :
    (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 R ≅
      assoc d.dual (A ⊗ d.dual) R ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual R) ≫
        (assocInv d.dual A (d.dual ⊗ R) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ lunit (d.dual ⊗ R)) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (assocUnit d.dual (A ⊗ d.dual) R)
      ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 R) ≪⊗≫
    whiskerLeftIso (assoc d.dual (A ⊗ d.dual) R)
      (whiskerRightIso (whiskerLeftEquivUnit d.dual (assocUnit A d.dual R))
        (assocInv d.dual (A ⊗ d.dual) R ≫ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc d.dual (A ⊗ d.dual) R ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual R))
      (sinkRegroup d.ev d.dual R).symm ≪⊗≫ Iso.refl _

/-- The sink half of the unnesting: `E_6` opened at the pair level, tensored with `U_R` and followed by `a`, is the
associator chain `Φ` to the canonical stacking followed by the canonical sink event at depth 1 with the rest `A* ⊗ R`
(the naturality of `a` at `(U, E_6, U)`, `sinkRegroupInv` under `U_A ⊗ −`, the tensorator). -/
def slotSinkEventUnnest (R : B) :
    ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 R) ≫ assoc A d.dual R ≅
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R))) ≫
        (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ R) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ lunit (d.dual ⊗ R))) :=
  assocNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 R) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) R)
      (tlWhisk A (sinkRegroupInv d R) ≪≫ (tensorLeftComp₃ A _ _ _).symm) ≪⊗≫ Iso.refl _

/-- The source half of the unnesting: `a•` followed by `C_5` opened at the pair level tensored with `U_R` and the chain
`Φ` is the canonical source event at the bottom with the rest `A ⊗ (A* ⊗ R)` (`srcRegroup`, the naturality of the
source event in its rest `srcBottomPast d.coev a`, the counit of `a`). -/
def slotSrcEventUnnest (R : B) :
    assocInv A d.dual R ≫
        ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 R) ≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R))) ≅
      lunitInv (A ⊗ (d.dual ⊗ R)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv A d.dual R)
      (whiskerRightIso (srcRegroup d.coev (A ⊗ d.dual) R).symm (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R))) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual R) (srcBottomPast d.coev (assoc A d.dual R)).symm ≪⊗≫
    whiskerRightIso (assocCounit A d.dual R)
      (lunitInv (A ⊗ (d.dual ⊗ R)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ R))) ≪⊗≫
    Iso.refl _

/-- **The unnesting of the opened closed slot at depth** (the right twin of `slotEventsUnnest`): the slot
`C_5 ⊙ E_6` (the target of `lowerTriangleOpen d d.dual`) in canonical slot form with the rest `R` is the canonical
source event `C_5` at the bottom of `A ⊗ (A* ⊗ R)` followed by the canonical sink event `E_6` on `(A*, A)` at depth 1
(the tensorator splitting the slot, the two halves `slotSrcEventUnnest`, `slotSinkEventUnnest`). -/
def slotEventsUnnestR (R : B) :
    assocInv A d.dual R ≫
        (((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ⊗ₘ 𝟙 R) ≫ assoc A d.dual R ≅
      (lunitInv (A ⊗ (d.dual ⊗ R)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ R))) ≫
        (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ R) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ lunit (d.dual ⊗ R))) :=
  whiskerLeftIso (assocInv A d.dual R) (whiskerRightIso (tensorRightComp _ _ R).symm (assoc A d.dual R)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual R ≫
        ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 R))
      (slotSinkEventUnnest d R) ≪⊗≫
    whiskerRightIso (slotSrcEventUnnest d R)
      (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ R) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ lunit (d.dual ⊗ R))) ≪⊗≫ Iso.refl _

/-- The interface check: the pair-level opening followed by the unnesting is the slot at depth opened into the
canonical events. -/
example (R : B) :
    assocInv A d.dual R ≫ ((d.T ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 R) ≫ assoc A d.dual R ≅
      (lunitInv (A ⊗ (d.dual ⊗ R)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ R))) ≫
        (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ R) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ lunit (d.dual ⊗ R))) :=
  slotIso (d.lowerTriangleOpen d.dual) R ≪≫ slotEventsUnnestR d R


/-! The left twin: `E*_8` source on the upper strand, `C*_7` sink at the top (`slotEventsUnnest`). -/

/-- The source half of the left unnesting: `E*_8` opened at the pair level (under `A`, with the rest `A*`), tensored with
`U_R` after `a•`, followed by the chain `Φ`, is the canonical source event `E*_8` at depth 1 with the rest `A* ⊗ R` (the
naturality of `a•` at `(U, E*, U)`, the counit of `a`, `tensorLeftComp₃`, `srcRegroup d.evDual A* R`). -/
def slotSrcEventUnnestL (R : B) :
    assocInv A d.dual R ≫
        ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 R) ≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R))) ≅
      𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ R) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ assoc d.dual A (d.dual ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 R)).symm
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) R)
        ((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R)))) ≪⊗≫
    (tensorLeftComp₃ A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 R)
      (assoc d.dual (A ⊗ d.dual) R) (𝟙 d.dual ⊗ₘ assoc A d.dual R) ≪≫
      tlWhisk A (srcRegroup d.evDual d.dual R).symm)

/-- The sink half of the left unnesting: `C*_7` opened at the pair level (on `(A, A*)` at the top, with the rest `A ⊗ A*`),
tensored with `U_R` and followed by `a`, is the chain `Φ` followed by the canonical sink event `C*_7` at the top with the
rest `A ⊗ (A* ⊗ R)` (the units of `a`, `sinkRegroup d.coevDual (A ⊗ A*) R` backwards, `sinkBottomPast` at `a`). -/
def slotSinkEventUnnestL (R : B) :
    ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 R) ≫
        assoc A d.dual R ≅
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R))) ≫
        (assocInv A d.dual (A ⊗ (d.dual ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ lunit (A ⊗ (d.dual ⊗ R))) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) R)
      (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 R) ≫
        assoc A d.dual R) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) R)
      (whiskerRightIso (whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) R))
        (assocInv A (d.dual ⊗ (A ⊗ d.dual)) R ≫
          ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 R) ≫
          assoc A d.dual R)) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R))
      (whiskerRightIso (sinkRegroup d.coevDual (A ⊗ d.dual) R).symm (assoc A d.dual R)) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R))
      (sinkBottomPast d.coevDual (assoc A d.dual R)).symm ≪⊗≫ Iso.refl _

/-- **The unnesting of the opened closed slot at depth** (the left twin of `slotEventsUnnestR`): the slot `E*_8 ⊙ C*_7`
(the target of `upperTriangleOpen d d.dual`) in canonical slot form with the rest `R` is the canonical source event `E*_8`
at depth 1 (under `A`, with the rest `A* ⊗ R`) followed by the canonical sink event `C*_7` on `(A, A*)` at the top with the
rest `A ⊗ (A* ⊗ R)` (the tensorator splitting the slot, the two halves `slotSinkEventUnnestL`, `slotSrcEventUnnestL`). So
`slotIso (d.upperTriangleOpen d.dual) R ≪≫ slotEventsUnnest d R` is the left's `tailOpen` of a bare slot `Zs` at `Z₁`. -/
def slotEventsUnnest (R : B) :
    assocInv A d.dual R ≫
        (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
          (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 R) ≫
        assoc A d.dual R ≅
      (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ R) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ assoc d.dual A (d.dual ⊗ R))) ≫
        (assocInv A d.dual (A ⊗ (d.dual ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ lunit (A ⊗ (d.dual ⊗ R))) :=
  whiskerLeftIso (assocInv A d.dual R) (whiskerRightIso (tensorRightComp _ _ R).symm (assoc A d.dual R)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual R ≫
        ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 R))
      (slotSinkEventUnnestL d R) ≪⊗≫
    whiskerRightIso (slotSrcEventUnnestL d R)
      (assocInv A d.dual (A ⊗ (d.dual ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ lunit (A ⊗ (d.dual ⊗ R))) ≪⊗≫
    Iso.refl _

/-- The interface check: the pair-level opening followed by the unnesting is the slot at depth opened into the canonical
events (the left's `tailOpen` of `Zs` at `Z₁`). -/
example (R : B) :
    assocInv A d.dual R ≫ ((d.TStar ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 R) ≫ assoc A d.dual R ≅
      (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ R) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ R)) ≫ assoc d.dual A (d.dual ⊗ R))) ≫
        (assocInv A d.dual (A ⊗ (d.dual ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫ lunit (A ⊗ (d.dual ⊗ R))) :=
  slotIso (d.upperTriangleOpen d.dual) R ≪≫ slotEventsUnnest d R

end TwoDualizableData

namespace MonoidalBicategory

/-! ### The box move past the slot `U ⊗ f` read as a box (U2): `slotPast_boxUpper`, through the diamond of `a•`'s
naturality (`assocInvNat_box_diamond`) and the modification axiom of the counit of `a` -/

section UnitBox
variable {C : Type u} [Bicategory.{w, v} C] {D : Type u} [Bicategory.{w, v} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor's unit constraints around an endo-1-cell `u : a ⟶ a`: reading `F(U ⊙ u)` through `χ`, `ι` and the
unitors of `D` to `F(u ⊙ U)` is `F` of the unitors of `C` (the unit axioms `mapComp_id_left`, `mapComp_id_right`). -/
theorem Pseudofunctor.unit_box {a : C} (u : a ⟶ a) :
    (F.mapComp (𝟙 a) u).hom ≫ (F.mapId a).hom ▷ F.map u ≫ (λ_ (F.map u)).hom ≫ (ρ_ (F.map u)).inv ≫
        F.map u ◁ (F.mapId a).inv =
      F.map₂ ((λ_ u).hom ≫ (ρ_ u).inv) ≫ (F.mapComp u (𝟙 a)).hom := by
  rw [F.mapComp_id_left_hom, F.mapComp_id_right_hom]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    Iso.inv_hom_id, Category.comp_id]

end UnitBox

section Diamond

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
variable {y₂ R R' : B} (y₁ : B) (f : y₂ ⟶ y₂) (G : R ⟶ R')

/-- (i) The box interchange under `U_{y₁} ⊗ −` against the tensorators of `assocInvNat_comp` at `(U⊙U, U⊙f, G⊙U)` and
`(U⊙U, f⊙U, U⊙G)`: `tlComp₂₂ y₁ (blockInterchange f G) ; T₂⁻¹ = T₁⁻¹ ; ⊗(U, ⊗(β, γ))`. -/
theorem diamond_T :
    (tlComp₂₂ y₁ (blockInterchange f G)).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ≫ 𝟙 y₁)) ((tensorFun B).mapComp (f ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ G))) ≪≫
          (tensorFun B).mapComp (𝟙 y₁ ×ₘ (f ⊗ₘ 𝟙 R)) (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G))).inv =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ≫ 𝟙 y₁)) ((tensorFun B).mapComp (𝟙 y₂ ×ₘ G) (f ×ₘ 𝟙 R'))) ≪≫
          (tensorFun B).mapComp (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G)) (𝟙 y₁ ×ₘ (f ⊗ₘ 𝟙 R'))).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ
          (tensorFun B).map₂ (((λ_ f).hom ≫ (ρ_ f).inv) ×ₘ ((ρ_ G).hom ≫ (λ_ G).inv))) := by
  simp only [tlComp₂₂, tensorLeftComp, blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  apply Prod.ext <;> simp

/-- (ii) The interchange of the blocks `(U ⊗ U) ⊗ G` and `(U ⊗ f) ⊗ U` through `tensorIdLeft` against the tensorators of
`assocInvNat_comp`: `S₁ ; (ι ▷ _) ; blockInterchange (U ⊗ f) G ; (_ ◁ ι⁻¹) = ⊗(⊗(U, β), γ) ; S₂`. -/
theorem diamond_S :
    ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 y₁ ×ₘ 𝟙 y₂) (𝟙 y₁ ×ₘ f)) (Iso.refl (G ≫ 𝟙 R'))) ≪≫
          (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G) ((𝟙 y₁ ⊗ₘ f) ×ₘ 𝟙 R')).hom ≫
        ((tensorIdLeft y₁ y₂ G).hom ▷ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R') ≫ (blockInterchange (𝟙 y₁ ⊗ₘ f) G).hom ≫
          ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ (tensorIdLeft y₁ y₂ G).inv) =
      (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ ((λ_ f).hom ≫ (ρ_ f).inv)) ×ₘ
          ((ρ_ G).hom ≫ (λ_ G).inv)) ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 y₁ ×ₘ f) (𝟙 y₁ ×ₘ 𝟙 y₂)) (Iso.refl (𝟙 R ≫ G))) ≪≫
          (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ f) ×ₘ 𝟙 R) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G)).hom := by
  simp only [tensorIdLeft, blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc]
  rw [map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · have h := Pseudofunctor.unit_box (tensorFun B) (𝟙 y₁ ×ₘ f)
    rw [show (𝟙 (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ ((λ_ f).hom ≫ (ρ_ f).inv) : (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ (𝟙 y₂ ≫ f) ⟶ (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ (f ≫ 𝟙 y₂)) =
      (λ_ (𝟙 y₁ ×ₘ f)).hom ≫ (ρ_ (𝟙 y₁ ×ₘ f)).inv from Prod.ext (by simp [Bicategory.unitors_equal]) rfl]
    exact h
  · simp

end Diamond

section DiamondBraided

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {y₂ R R' : B} (y₁ : B) (f : y₂ ⟶ y₂) (G : R ⟶ R')

set_option quotPrecheck false

local notation "aI" => assocInv y₁ y₂ R
local notation "aI'" => assocInv y₁ y₂ R'
local notation "T₁a" => (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ≫ 𝟙 y₁)) ((tensorFun B).mapComp (𝟙 y₂ ×ₘ G) (f ×ₘ 𝟙 R')))
local notation "T₁b" => (tensorFun B).mapComp (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G)) (𝟙 y₁ ×ₘ (f ⊗ₘ 𝟙 R'))
local notation "T₂a" => (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ≫ 𝟙 y₁)) ((tensorFun B).mapComp (f ×ₘ 𝟙 R) (𝟙 y₂ ×ₘ G)))
local notation "T₂b" => (tensorFun B).mapComp (𝟙 y₁ ×ₘ (f ⊗ₘ 𝟙 R)) (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G))
local notation "S₁a" => (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 y₁ ×ₘ 𝟙 y₂) (𝟙 y₁ ×ₘ f)) (Iso.refl (G ≫ 𝟙 R')))
local notation "S₁b" => (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G) ((𝟙 y₁ ⊗ₘ f) ×ₘ 𝟙 R')
local notation "S₂a" => (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 y₁ ×ₘ f) (𝟙 y₁ ×ₘ 𝟙 y₂)) (Iso.refl (𝟙 R ≫ G)))
local notation "S₂b" => (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ f) ×ₘ 𝟙 R) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G)
local notation "θT" => (tensorFun B).map₂ (𝟙 (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ (tensorFun B).map₂ (((λ_ f).hom ≫ (ρ_ f).inv) ×ₘ ((ρ_ G).hom ≫ (λ_ G).inv)))
local notation "θS" => (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁ ≫ 𝟙 y₁) ×ₘ ((λ_ f).hom ≫ (ρ_ f).inv)) ×ₘ ((ρ_ G).hom ≫ (λ_ G).inv))

/-- The core of the diamond: the two pastings of `assocInvNat` around the interchange agree. -/
theorem diamond_core :
    (squarePaste (assocInvNat (𝟙 y₁) (𝟙 y₂) G) (assocInvNat (𝟙 y₁) f (𝟙 R'))).hom ≫
        assocInv y₁ y₂ R ◁ ((tensorIdLeft y₁ y₂ G).hom ▷ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R') ≫
          (blockInterchange (𝟙 y₁ ⊗ₘ f) G).hom ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ (tensorIdLeft y₁ y₂ G).inv) =
      (tlComp₂₂ y₁ (blockInterchange f G)).hom ▷ assocInv y₁ y₂ R' ≫
        (squarePaste (assocInvNat (𝟙 y₁) f (𝟙 R)) (assocInvNat (𝟙 y₁) (𝟙 y₂) G)).hom := by
  have h1 := congrArg Iso.hom (assocInvNat_comp (𝟙 y₁) (𝟙 y₁) (𝟙 y₂) f G (𝟙 R'))
  have h2 := congrArg Iso.hom (assocInvNat_comp (𝟙 y₁) (𝟙 y₁) f (𝟙 y₂) (𝟙 R) G)
  have hn := assocInvNat_natural (𝟙 (𝟙 y₁ ≫ 𝟙 y₁)) ((λ_ f).hom ≫ (ρ_ f).inv) ((ρ_ G).hom ≫ (λ_ G).inv)
  have dT := diamond_T y₁ f G
  have dS := diamond_S y₁ f G
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp] at h1 h2 dT dS ⊢
  have h1' : (T₁a).hom ▷ aI' ≫ (T₁b).hom ▷ aI' ≫
      (squarePaste (assocInvNat (𝟙 y₁) (𝟙 y₂) G) (assocInvNat (𝟙 y₁) f (𝟙 R'))).hom =
      (assocInvNat (𝟙 y₁ ≫ 𝟙 y₁) (𝟙 y₂ ≫ f) (G ≫ 𝟙 R')).hom ≫ aI ◁ (S₁a).hom ≫ aI ◁ (S₁b).hom := by
    rw [h1]; simp only [Category.assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom, Category.comp_id]
  have h2' : (squarePaste (assocInvNat (𝟙 y₁) f (𝟙 R)) (assocInvNat (𝟙 y₁) (𝟙 y₂) G)).hom ≫
      aI ◁ (S₂b).inv ≫ aI ◁ (S₂a).inv =
      (T₂b).inv ▷ aI' ≫ (T₂a).inv ▷ aI' ≫ (assocInvNat (𝟙 y₁ ≫ 𝟙 y₁) (f ≫ 𝟙 y₂) (𝟙 R ≫ G)).hom := by
    rw [h2]; simp only [inv_hom_whiskerRight_assoc]
  have dT' : (T₁a).hom ▷ aI' ≫ (T₁b).hom ▷ aI' ≫ (tlComp₂₂ y₁ (blockInterchange f G)).hom ▷ aI' =
      θT ▷ aI' ≫ (T₂a).hom ▷ aI' ≫ (T₂b).hom ▷ aI' := by
    rw [← cancel_mono ((T₂b).inv ▷ aI'), ← cancel_mono ((T₂a).inv ▷ aI')]
    simp only [Category.assoc, Category.comp_id,
      ← comp_whiskerRight, dT, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  have dS' : aI ◁ (S₁a).hom ≫ aI ◁ (S₁b).hom ≫ aI ◁ (tensorIdLeft y₁ y₂ G).hom ▷ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R') ≫
      aI ◁ (blockInterchange (𝟙 y₁ ⊗ₘ f) G).hom ≫ aI ◁ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ (tensorIdLeft y₁ y₂ G).inv ≫
      aI ◁ (S₂b).inv ≫ aI ◁ (S₂a).inv = aI ◁ θS := by
    simp only [← whiskerLeft_comp, reassoc_of% dS, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← cancel_epi ((T₁b).hom ▷ aI'), ← cancel_epi ((T₁a).hom ▷ aI'), ← cancel_mono (aI ◁ (S₂b).inv),
    ← cancel_mono (aI ◁ (S₂a).inv)]
  simp only [Category.assoc]
  rw [reassoc_of% h1', reassoc_of% dT', h2', dS']
  simp only [hom_inv_whiskerRight_assoc]
  exact hn.symm

local notation "Gm" => (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))
local notation "Gb" => ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G)
local notation "Wb" => ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R)
local notation "Wb'" => ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R')
local notation "W'" => (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R))
local notation "W''" => (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R'))

/-- (K) **The diamond of `a•`'s naturality around the box interchange**: moving `G` into the bracketed stacking
(`assocInvNat (U, U, G)`), interchanging it with the block `(U ⊗ f) ⊗ U` through `tensorIdLeft`, and reading the box out
(`assocInvNat (U, f, U)⁻¹`) is reading the box out at `R'`, interchanging `f` with `G` under `U_{y₁} ⊗ −`
(`tlComp₂₂ y₁ (blockInterchange f G)`), and moving `G` in — the two pastings of `assocInvNat (U, f, G)`
(`assocInvNat_comp` twice, `assocInvNat_natural` at the unitors, the tensorator identities `diamond_T`, `diamond_S`). -/
theorem assocInvNat_box_diamond :
    (assocInvNat (𝟙 y₁) (𝟙 y₂) G).hom ▷ Wb' ≫ (α_ aI Gb Wb').hom ≫
        aI ◁ ((tensorIdLeft y₁ y₂ G).hom ▷ Wb') ≫ aI ◁ (blockInterchange (𝟙 y₁ ⊗ₘ f) G).hom ≫
        aI ◁ (Wb ◁ (tensorIdLeft y₁ y₂ G).inv) ≫ (α_ aI Wb Gb).inv ≫ (assocInvNat (𝟙 y₁) f (𝟙 R)).inv ▷ Gb =
      (α_ Gm aI' Wb').hom ≫ Gm ◁ (assocInvNat (𝟙 y₁) f (𝟙 R')).inv ≫ (α_ Gm W'' aI').inv ≫
        (tlComp₂₂ y₁ (blockInterchange f G)).hom ▷ aI' ≫ (α_ W' Gm aI').hom ≫
        W' ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) G).hom ≫ (α_ W' aI Gb).inv := by
  have hc := diamond_core y₁ f G
  simp only [squarePaste_hom, whiskerLeft_comp, Category.assoc] at hc
  rw [← cancel_epi ((α_ Gm W'' aI').hom ≫ Gm ◁ (assocInvNat (𝟙 y₁) f (𝟙 R')).hom ≫ (α_ Gm aI' Wb').inv),
    ← cancel_mono ((assocInvNat (𝟙 y₁) f (𝟙 R)).hom ▷ Gb ≫ (α_ aI Wb Gb).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  exact hc

/-- (U2) **The move past the slot `U ⊗ f` read as a box**: `slotPast (U_{y₁} ⊗ f) G` conjugated by `slotBoxUpper f` at
both ends is the interchange of the box `f` with `G` under `U_{y₁} ⊗ −` (`tlComp₂₂ y₁ (blockInterchange f G)`): the
diamond `assocInvNat_box_diamond`, the modification axiom of the counit of `a` at `(U, U, G)`, one `whisker_exchange`.
The matched square of a box move of `g1sB` at `Z₁` (steps 3, 12, 13, 14 through `conjSlotOpen`). -/
theorem slotPast_boxUpper :
    slotPast (𝟙 y₁ ⊗ₘ f) G ≪≫ whiskerRightIso (slotBoxUpper f R) Gm =
      whiskerLeftIso Gm (slotBoxUpper f R') ≪≫ tlComp₂₂ y₁ (blockInterchange f G) := by
  ext
  simp only [slotPast, slotBoxUpper, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]
  have hmod := assocCounit_isModif (𝟙 y₁) (𝟙 y₂) G
  simp only [IsModif, compNat, idNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hmod
  calc _ = (α_ Gm aI' (Wb' ≫ assoc y₁ y₂ R')).inv ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) G).hom ▷ (Wb' ≫ assoc y₁ y₂ R') ≫
        (α_ aI Gb (Wb' ≫ assoc y₁ y₂ R')).hom ≫ aI ◁ (α_ Gb Wb' (assoc y₁ y₂ R')).inv ≫
        aI ◁ ((tensorIdLeft y₁ y₂ G).hom ▷ Wb') ▷ assoc y₁ y₂ R' ≫
        aI ◁ (blockInterchange (𝟙 y₁ ⊗ₘ f) G).hom ▷ assoc y₁ y₂ R' ≫
        aI ◁ (Wb ◁ (tensorIdLeft y₁ y₂ G).inv) ▷ assoc y₁ y₂ R' ≫ aI ◁ (α_ Wb Gb (assoc y₁ y₂ R')).hom ≫
        (α_ aI Wb (Gb ≫ assoc y₁ y₂ R')).inv ≫
        ((aI ≫ Wb) ◁ (assocNat (𝟙 y₁) (𝟙 y₂) G).hom ≫
          (assocInvNat (𝟙 y₁) f (𝟙 R)).inv ▷ (assoc y₁ y₂ R ≫ Gm)) ≫
        (α_ W' aI (assoc y₁ y₂ R ≫ Gm)).hom ≫ W' ◁ (α_ aI (assoc y₁ y₂ R) Gm).inv ≫
        W' ◁ ((assocCounit y₁ y₂ R).hom ▷ Gm) ≫ W' ◁ (λ_ Gm).hom := by bicategory
    _ = (α_ Gm aI' (Wb' ≫ assoc y₁ y₂ R')).inv ≫ (α_ (Gm ≫ aI') Wb' (assoc y₁ y₂ R')).inv ≫
        ((assocInvNat (𝟙 y₁) (𝟙 y₂) G).hom ▷ Wb' ≫ (α_ aI Gb Wb').hom ≫
          aI ◁ ((tensorIdLeft y₁ y₂ G).hom ▷ Wb') ≫ aI ◁ (blockInterchange (𝟙 y₁ ⊗ₘ f) G).hom ≫
          aI ◁ (Wb ◁ (tensorIdLeft y₁ y₂ G).inv) ≫ (α_ aI Wb Gb).inv ≫
          (assocInvNat (𝟙 y₁) f (𝟙 R)).inv ▷ Gb) ▷ assoc y₁ y₂ R' ≫
        (α_ (W' ≫ aI) Gb (assoc y₁ y₂ R')).hom ≫ (W' ≫ aI) ◁ (assocNat (𝟙 y₁) (𝟙 y₂) G).hom ≫
        (α_ W' aI (assoc y₁ y₂ R ≫ Gm)).hom ≫ W' ◁ (α_ aI (assoc y₁ y₂ R) Gm).inv ≫
        W' ◁ ((assocCounit y₁ y₂ R).hom ▷ Gm) ≫ W' ◁ (λ_ Gm).hom := by
      rw [whisker_exchange]
      bicategory
    _ = Gm ◁ (α_ aI' Wb' (assoc y₁ y₂ R')).inv ≫ Gm ◁ ((assocInvNat (𝟙 y₁) f (𝟙 R')).inv ▷ assoc y₁ y₂ R') ≫
        Gm ◁ (α_ W'' aI' (assoc y₁ y₂ R')).hom ≫ (α_ Gm W'' (aI' ≫ assoc y₁ y₂ R')).inv ≫
        (tlComp₂₂ y₁ (blockInterchange f G)).hom ▷ (aI' ≫ assoc y₁ y₂ R') ≫
        (α_ W' Gm (aI' ≫ assoc y₁ y₂ R')).hom ≫
        W' ◁ ((α_ Gm aI' (assoc y₁ y₂ R')).inv ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) G).hom ▷ assoc y₁ y₂ R' ≫
          (α_ aI Gb (assoc y₁ y₂ R')).hom ≫ aI ◁ (assocNat (𝟙 y₁) (𝟙 y₂) G).hom ≫
          (α_ aI (assoc y₁ y₂ R) Gm).inv ≫ (assocCounit y₁ y₂ R).hom ▷ Gm) ≫ W' ◁ (λ_ Gm).hom := by
      rw [assocInvNat_box_diamond]
      bicategory
    _ = Gm ◁ (α_ aI' Wb' (assoc y₁ y₂ R')).inv ≫ Gm ◁ ((assocInvNat (𝟙 y₁) f (𝟙 R')).inv ▷ assoc y₁ y₂ R') ≫
        Gm ◁ (α_ W'' aI' (assoc y₁ y₂ R')).hom ≫ (α_ Gm W'' (aI' ≫ assoc y₁ y₂ R')).inv ≫
        ((tlComp₂₂ y₁ (blockInterchange f G)).hom ▷ (aI' ≫ assoc y₁ y₂ R') ≫
          (W' ≫ Gm) ◁ (assocCounit y₁ y₂ R').hom) ≫ (ρ_ (W' ≫ Gm)).hom := by
      rw [← hmod]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

end DiamondBraided

/-! ### The slot block on a 2-cell, the unit slot and `slotBoxUpper` at the identity box (v7) -/

section SlotCell

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The slot block on a 2-cell `θ : Z ⟶ Z'` of the slot content (the `.hom` of `slotIso` for an iso, and
`(slotBlockF y₁ y₂ R).map θ` of `SlotGenericCells`): `a• ◁ ((θ ⊗ U_R) ▷ a)`. -/
abbrev slotCell {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (θ : Z ⟶ Z') (R : B) :
    assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ⟶ assocInv y₁ y₂ R ≫ (Z' ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R :=
  assocInv y₁ y₂ R ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 R)) ▷ assoc y₁ y₂ R)

theorem slotIso_hom_eq_slotCell {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (R : B) :
    (slotIso e R).hom = slotCell e.hom R := by
  simp only [slotIso, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- The unit slot: the slot block with content `U_{y₁} ⊗ U_{y₂}` is the identity, through the unit constraints
`tensorIdLeft y₁ y₂ U_R ; ι_{y₁⊗y₂,R}`, the left unitor of `a` and the counit of `a`. -/
def unitSlot (y₁ y₂ R : B) : assocInv y₁ y₂ R ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅ 𝟙 (y₁ ⊗ (y₂ ⊗ R)) :=
  whiskerLeftIso (assocInv y₁ y₂ R)
      (whiskerRightIso (tensorIdLeft y₁ y₂ (𝟙 R) ≪≫ tensorIdIso (y₁ ⊗ y₂) R) (assoc y₁ y₂ R) ≪≫
        λ_ (assoc y₁ y₂ R)) ≪≫
    assocCounit y₁ y₂ R

/-- `assocInvNat_id_id_id` with the unit constraints written through `tensorIdIso` (the same terms). -/
theorem assocInvNat_id_id_id' (X Y Z : B) :
    assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      unitSwapIso (tlWhisk X (tensorIdIso Y Z) ≪≫ tensorIdIso X (Y ⊗ Z))
        (tensorIdLeft X Y (𝟙 Z) ≪≫ tensorIdIso (X ⊗ Y) Z) (assocInv X Y Z) :=
  assocInvNat_id_id_id X Y Z

/-- `slotBoxUpper` at the identity box: the unit slot followed by the unit boxes
`(tlWhisk y₁ ι_{y₂,R} ; ι_{y₁,y₂⊗R})⁻¹` (from `assocInvNat_id_id_id`, the naturality of `a•` at the identities). -/
theorem slotBoxUpper_id (y₁ y₂ R : B) :
    slotBoxUpper (y₁ := y₁) (𝟙 y₂) R =
      unitSlot y₁ y₂ R ≪≫ (tlWhisk y₁ (tensorIdIso y₂ R) ≪≫ tensorIdIso y₁ (y₂ ⊗ R)).symm := by
  ext
  calc (slotBoxUpper (y₁ := y₁) (𝟙 y₂) R).hom
      = assocInv y₁ y₂ R ◁ ((tensorIdLeft y₁ y₂ (𝟙 R) ≪≫ tensorIdIso (y₁ ⊗ y₂) R).hom ▷ assoc y₁ y₂ R) ≫
          (α_ (assocInv y₁ y₂ R) (𝟙 ((y₁ ⊗ y₂) ⊗ R)) (assoc y₁ y₂ R)).inv ≫
          (ρ_ (assocInv y₁ y₂ R)).hom ▷ assoc y₁ y₂ R ≫ (λ_ (assocInv y₁ y₂ R ≫ assoc y₁ y₂ R)).inv ≫
          ((tlWhisk y₁ (tensorIdIso y₂ R) ≪≫ tensorIdIso y₁ (y₂ ⊗ R)).inv ▷ (assocInv y₁ y₂ R ≫ assoc y₁ y₂ R) ≫
            (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).hom) ≫
          (ρ_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R))).hom := by
        simp only [slotBoxUpper, assocInvNat_id_id_id', unitSwapIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
          BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso,
          Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        simp only [unitSlot, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
          Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end SlotCell

end MonoidalBicategory

namespace BraidedMonoidalBicategory

section BoxSlot

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A box `f` on the strand `y₂` conjugated by the crossings of the pair `(y₁, y₂)`:
`b_{y₁,y₂} ⊙ (f ⊗ U_{y₁}) ⊙ b_{y₂,y₁} ≅ U_{y₁} ⊗ f` (`braidNat f (𝟙 y₁)` carries the box through the second crossing,
the syllepsis `ν_{y₁,y₂}` cancels `b ⊙ b`). The cell of the opening step `slotBOpenStep2` of `gamma1SlotBOpen`, at
`f = T*_A`, `(y₁, y₂) = (A*, A)`. -/
noncomputable def boxThroughBraid {y₁ y₂ : B} (f : y₂ ⟶ y₂) :
    braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁ ≅ 𝟙 y₁ ⊗ₘ f :=
  whiskerLeftIso (braid y₁ y₂) (braidNat f (𝟙 y₁)) ≪⊗≫ whiskerRightIso (syllepsis y₁ y₂) (𝟙 y₁ ⊗ₘ f) ≪⊗≫
    Iso.refl _

/-- The opening of the conjugated slot `b ⊙ (f ⊗ U) ⊙ b'` on `(y₁, y₂)` with the rest `T` into the box `f` on `y₂`
under `U_{y₁} ⊗ −`: `slotIso (boxThroughBraid f) T ≪≫ slotBoxUpper f T` (steps 2 and 3 of `gamma1SlotBOpen`; step 1,
`slotConj Z₁ T`, is the first step of `g1sB` at `Z₁`). -/
noncomputable def conjSlotOpen {y₁ y₂ : B} (f : y₂ ⟶ y₂) (T : B) :
    (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≅
      𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T) :=
  slotIso (boxThroughBraid f) T ≪≫ slotBoxUpper f T

/-- The box `U_{y₁} ⊗ (f ⊗ U_T)` on `y₂` carried across the crossing `⟦y₁ ▷ y₂⟧` (with the rest `T`) into the slot
`(f ⊗ U_{y₁}) ⊗ U_T` on `(y₂, y₁)`: `a•_{(U, f, U)}`, the tensorator, `b_{(U_{y₁}, f)}`, the unit of `a`. The opened
form of `slotConjCancel (f ⊗ U) T` (step 16 of `g1sB`, the conjugated slot against the crossing `G2b`). -/
noncomputable def boxAcrossCross {y₁ y₂ : B} (f : y₂ ⟶ y₂) (T : B) :
    (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T)) ≫ ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) ≅
      ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) ≫
        (assocInv y₂ y₁ T ≫ ((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 y₁) f (𝟙 T)) ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T)
      (whiskerRightIso (tensorRightComp (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂) T ≪≫
        tensorRightIso₁₁ (braidNat (𝟙 y₁) f) T ≪≫ (tensorRightComp (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁) T).symm)
        (assoc y₂ y₁ T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₂ y₁ T) (((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T)) ≪⊗≫
    Iso.refl _

end BoxSlot

/-! ### `slotBoxSinkFuse` as a natural iso of the slot functors, and its naturality (U4) -/

section SinkFuse

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (y₁ y₂ T : B) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B)

local notation "aIT" => assocInv y₁ y₂ T
local notation "aT" => assoc y₁ y₂ T
local notation "Sk" => (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)
local notation "Pb" => (P ⊗ₘ 𝟙 (y₂ ⊗ T))
local notation "Pbb" => (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))
local notation "PT" => ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T)
local notation "cc" u => constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) u
local notation "slotF" => (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)
local notation "Hom" => (y₁ ⊗ (y₂ ⊗ T) ⟶ T)

abbrev sfW0 : slotF ⥤ Hom := compPairF (slotBlockF y₁ y₂ T) (cc (Pb ≫ Sk))
abbrev sfW1 : slotF ⥤ Hom :=
  compPairF (compPairF (cc aIT) (tensorRF (𝟙 T) _ _)) (compPairF (cc aT) (compPairF (cc Pb) (cc Sk)))
abbrev sfW1' : slotF ⥤ Hom :=
  compPairF (compPairF (cc aIT) (tensorRF (𝟙 T) _ _)) (compPairF (cc aT) (compPairF (cc Pbb) (cc Sk)))
abbrev sfW2 : slotF ⥤ Hom :=
  compPairF (compPairF (cc aIT) (tensorRF (𝟙 T) _ _)) (compPairF (compPairF (cc aT) (cc Pbb)) (cc Sk))
abbrev sfW2' : slotF ⥤ Hom :=
  compPairF (compPairF (cc aIT) (tensorRF (𝟙 T) _ _)) (compPairF (compPairF (cc PT) (cc aT)) (cc Sk))
abbrev sfW3 : slotF ⥤ Hom :=
  compPairF (compPairF (cc aIT) (compPairF (tensorRF (𝟙 T) _ _) (cc PT)))
    (compPairF (compPairF (cc aT) (cc aIT)) (cc ((F ⊗ₘ 𝟙 T) ≫ lunit T)))
abbrev sfW3' : slotF ⥤ Hom :=
  compPairF (compPairF (cc aIT) (compPairF (tensorRF (𝟙 T) _ _) (cc PT)))
    (compPairF (cc (𝟙 ((y₁ ⊗ y₂) ⊗ T))) (cc ((F ⊗ₘ 𝟙 T) ≫ lunit T)))
abbrev sfW4 : slotF ⥤ Hom :=
  compPairF (cc aIT)
    (compPairF (compPairF (tensorRF (𝟙 T) _ _) (compPairF (cc PT) (cc (F ⊗ₘ 𝟙 T)))) (cc (lunit T)))
abbrev sfW5 : slotF ⥤ Hom :=
  compPairF (cc aIT) (compPairF (compPairF (𝟭 slotF) (cc ((P ⊗ₘ 𝟙 y₂) ≫ F)) ⋙ tensorRF (𝟙 T) _ _) (cc (lunit T)))

example (Z : slotF) : (sfW0 y₁ y₂ T P F).obj Z =
    (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫
      (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) := rfl
example (Z : slotF) : (sfW5 y₁ y₂ T P F).obj Z =
    assocInv y₁ y₂ T ≫ ((Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T := rfl

noncomputable def sfP1 : sfW1 y₁ y₂ T P F ≅ sfW1' y₁ y₂ T P F :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (tensorIdRight P y₂ T).symm) _))
noncomputable def sfP2 : sfW2 y₁ y₂ T P F ≅ sfW2' y₁ y₂ T P F :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constPairNatIso (assocNat P (𝟙 y₂) (𝟙 T)).symm) _)
noncomputable def sfP3 : sfW3 y₁ y₂ T P F ≅ sfW3' y₁ y₂ T P F :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constMergeNatIso (assocUnit y₁ y₂ T).symm) _)
noncomputable def sfP4 : sfW4 y₁ y₂ T P F ≅ sfW5 y₁ y₂ T P F :=
  compPairNatIsoRight _ (compPairNatIsoLeft
    (compPairNatIsoRight _ (constMergeNatIso (tensorRightComp (P ⊗ₘ 𝟙 y₂) F T)) ≪≫
      tensorRightCompNatLeft (𝟭 slotF) ((P ⊗ₘ 𝟙 y₂) ≫ F) T) _)

/-- `slotBoxSinkFuse` as a natural iso of the slot functors (`sfW0 ≅ sfW5`), constructor by constructor as
`slotAcrossCrossWNat` of `SlotGenericCells`: its component at `Z` is `slotBoxSinkFuse Z P F T` by `rfl`. -/
noncomputable def slotBoxSinkFuseNat : sfW0 y₁ y₂ T P F ≅ sfW5 y₁ y₂ T P F :=
  bicatCompNat (reflNat _) (bicatCompNat (sfP1 y₁ y₂ T P F) (bicatCompNat (sfP2 y₁ y₂ T P F)
    (bicatCompNat (sfP3 y₁ y₂ T P F) (bicatCompNat (sfP4 y₁ y₂ T P F) (reflNat _) (by slot_glue))
      (by slot_glue)) (by slot_glue)) (by slot_glue)) (by slot_glue)

theorem slotBoxSinkFuseNat_app (Z : slotF) :
    (slotBoxSinkFuseNat y₁ y₂ T P F).app Z = slotBoxSinkFuse Z P F T := rfl

theorem slotBoxSinkFuseNat_hom_app (Z : slotF) :
    (slotBoxSinkFuseNat y₁ y₂ T P F).hom.app Z = (slotBoxSinkFuse Z P F T).hom := rfl

/-- (U4) `slotBoxSinkFuse` is natural in the slot: the fusion of `Z ⊙ (P ⊗ U) ⊙ F` after a 2-cell `e : Z ≅ Z'` of the
slot is the fusion followed by `e` inside the fused sink (`NatTrans.naturality` of `slotBoxSinkFuseNat`). With `e` the
opening of `Z₁`, the tail opening of `ZPC2` (`gamma1SlotC1Open`: `upperTriangleOpen` inside the fused sink) is the
opening of the slot `Zs` followed by the fusion (step 19 of `g1sB`). -/
theorem slotBoxSinkFuse_natural {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (P : y₁ ⟶ y₁)
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    whiskerRightIso (slotIso e T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫
        slotBoxSinkFuse Z' P F T =
      slotBoxSinkFuse Z P F T ≪≫
        whiskerLeftIso (assocInv y₁ y₂ T)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (whiskerRightIso e ((P ⊗ₘ 𝟙 y₂) ≫ F)) (Iso.refl (𝟙 T))))
            (lunit T)) := by
  ext
  have h := (slotBoxSinkFuseNat y₁ y₂ T P F).hom.naturality e.hom
  simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, slotBoxSinkFuseNat_hom_app] at h
  simp only [slotIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact h

end SinkFuse

section ConjCore

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The modification axiom of the syllepsis `ν_{y₂,y₁}` at `(f, U_{y₁})`, solved for the two pseudonaturality cells:
carrying the box `f ⊗ U` through `b_{y₂,y₁}` then `b_{y₁,y₂}` is cancelling `b' ⊙ b` after the box and reinserting it
before. -/
theorem braidNat_through_syllepsis {y₁ y₂ : B} (f : y₂ ⟶ y₂) :
    (braidNat f (𝟙 y₁)).hom ▷ braid y₁ y₂ ≫ (α_ (braid y₂ y₁) (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂)).hom ≫
        braid y₂ y₁ ◁ (braidNat (𝟙 y₁) f).hom =
      (α_ (f ⊗ₘ 𝟙 y₁) (braid y₂ y₁) (braid y₁ y₂)).hom ≫ (f ⊗ₘ 𝟙 y₁) ◁ (syllepsis y₂ y₁).hom ≫
        (ρ_ (f ⊗ₘ 𝟙 y₁)).hom ≫ (λ_ (f ⊗ₘ 𝟙 y₁)).inv ≫ (syllepsis y₂ y₁).inv ▷ (f ⊗ₘ 𝟙 y₁) ≫
        (α_ (braid y₂ y₁) (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁)).hom := by
  have h := syllepsis_insert_either_side f (𝟙 y₁)
  rw [← cancel_mono (braid y₂ y₁ ◁ (braidNat (𝟙 y₁) f).inv)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  rw [← cancel_epi ((ρ_ (f ⊗ₘ 𝟙 y₁)).inv ≫ (f ⊗ₘ 𝟙 y₁) ◁ (syllepsis y₂ y₁).inv ≫
    (α_ (f ⊗ₘ 𝟙 y₁) (braid y₂ y₁) (braid y₁ y₂)).inv)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  exact h

/-- The core of the conjugated-slot identity, on the pair alone. -/
theorem boxThroughBraid_braidNat {y₁ y₂ : B} (f : y₂ ⟶ y₂) :
    whiskerRightIso (boxThroughBraid f) (braid y₁ y₂) ≪≫ braidNat (𝟙 y₁) f =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁)) (syllepsis y₂ y₁) ≪⊗≫ Iso.refl _ :
        (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) ≫ braid y₁ y₂ ≅ braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁)) := by
  ext
  simp only [boxThroughBraid, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight, 
    id_whiskerRight]
  calc _ = (α_ (braid y₁ y₂) ((f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ ((braidNat f (𝟙 y₁)).hom ▷ braid y₁ y₂) ≫
        (α_ (braid y₁ y₂) (braid y₂ y₁ ≫ (𝟙 y₁ ⊗ₘ f)) (braid y₁ y₂)).inv ≫
        (α_ (braid y₁ y₂) (braid y₂ y₁) (𝟙 y₁ ⊗ₘ f)).inv ▷ braid y₁ y₂ ≫
        (α_ (braid y₁ y₂ ≫ braid y₂ y₁) (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂)).hom ≫
        (syllepsis y₁ y₂).hom ▷ ((𝟙 y₁ ⊗ₘ f) ≫ braid y₁ y₂) ≫ 𝟙 (y₁ ⊗ y₂) ◁ (braidNat (𝟙 y₁) f).hom ≫
        (λ_ (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁))).hom := by bicategory
    _ = (α_ (braid y₁ y₂) ((f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ ((braidNat f (𝟙 y₁)).hom ▷ braid y₁ y₂ ≫
          (α_ (braid y₂ y₁) (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂)).hom ≫ braid y₂ y₁ ◁ (braidNat (𝟙 y₁) f).hom) ≫
        (α_ (braid y₁ y₂) (braid y₂ y₁) (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁))).inv ≫
        (syllepsis y₁ y₂).hom ▷ (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁)) ≫ (λ_ (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁))).hom := by
      rw [← whisker_exchange_assoc]
      bicategory
    _ = (α_ (braid y₁ y₂) ((f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ ((α_ (f ⊗ₘ 𝟙 y₁) (braid y₂ y₁) (braid y₁ y₂)).hom ≫
          (f ⊗ₘ 𝟙 y₁) ◁ (syllepsis y₂ y₁).hom ≫ (ρ_ (f ⊗ₘ 𝟙 y₁)).hom ≫ (λ_ (f ⊗ₘ 𝟙 y₁)).inv ≫
          (syllepsis y₂ y₁).inv ▷ (f ⊗ₘ 𝟙 y₁) ≫ (α_ (braid y₂ y₁) (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁)).hom) ≫
        (α_ (braid y₁ y₂) (braid y₂ y₁) (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁))).inv ≫
        (syllepsis y₁ y₂).hom ▷ (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁)) ≫ (λ_ (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁))).hom := by
      rw [braidNat_through_syllepsis]
    _ = (α_ (braid y₁ y₂) ((f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ (α_ (f ⊗ₘ 𝟙 y₁) (braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ ((f ⊗ₘ 𝟙 y₁) ◁ (syllepsis y₂ y₁).hom) ≫ braid y₁ y₂ ◁ (ρ_ (f ⊗ₘ 𝟙 y₁)).hom ≫
        braid y₁ y₂ ◁ (λ_ (f ⊗ₘ 𝟙 y₁)).inv ≫ (α_ (braid y₁ y₂) (𝟙 (y₂ ⊗ y₁)) (f ⊗ₘ 𝟙 y₁)).inv ≫
        (braid y₁ y₂ ◁ (syllepsis y₂ y₁).inv) ▷ (f ⊗ₘ 𝟙 y₁) ≫
        (α_ (braid y₁ y₂) (braid y₂ y₁) (braid y₁ y₂)).inv ▷ (f ⊗ₘ 𝟙 y₁) ≫
        ((syllepsis y₁ y₂).hom ▷ braid y₁ y₂ ≫ (λ_ (braid y₁ y₂)).hom) ▷ (f ⊗ₘ 𝟙 y₁) := by
      bicategory
    _ = (α_ (braid y₁ y₂) ((f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ (α_ (f ⊗ₘ 𝟙 y₁) (braid y₂ y₁) (braid y₁ y₂)).hom ≫
        braid y₁ y₂ ◁ ((f ⊗ₘ 𝟙 y₁) ◁ (syllepsis y₂ y₁).hom) ≫ braid y₁ y₂ ◁ (ρ_ (f ⊗ₘ 𝟙 y₁)).hom ≫
        braid y₁ y₂ ◁ (λ_ (f ⊗ₘ 𝟙 y₁)).inv ≫ (α_ (braid y₁ y₂) (𝟙 (y₂ ⊗ y₁)) (f ⊗ₘ 𝟙 y₁)).inv ≫
        (braid y₁ y₂ ◁ (syllepsis y₂ y₁).inv) ▷ (f ⊗ₘ 𝟙 y₁) ≫
        (braid y₁ y₂ ◁ (syllepsis y₂ y₁).hom) ▷ (f ⊗ₘ 𝟙 y₁) ≫ (ρ_ (braid y₁ y₂)).hom ▷ (f ⊗ₘ 𝟙 y₁) := by
      rw [SymmetricMonoidalBicategory.syllepsis_symmetry]
      bicategory
    _ = _ := by
      rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight,
        Category.id_comp]
      bicategory

end ConjCore

/-! ### Naturality of `slotConj`, `slotConjCancel` in the slot content (from G4's natural isos `slotConjNatK`,
`slotConjCancelNatK` of `SlotGenericCellsGamma1`, at the content functor `K = 𝟭`) -/

section ConjNat

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `slotConj` is natural in the slot content: a 2-cell `e : Z ≅ Z'` of the slot inside the crossings passes through
the fusion into the conjugated slot as `b ◁ e ▷ b'` (`NatTrans.naturality` of `slotConjNatK y₁ y₂ (𝟭 _) T`). The slot
cell `α = (△* ⊗ U)⁻¹ ; π₀` of the dual-triangle bridges passes through `RhoB` step 1 / `BOpen` step 1 by it. -/
theorem slotConj_natural {y₁ y₂ : B} {Z Z' : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁} (e : Z ≅ Z') (T : B) :
    whiskerLeftIso ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T)
        (whiskerRightIso (slotIso e T) ((assocInv y₂ y₁ T ≫ (braid y₂ y₁ ⊗ₘ 𝟙 T)) ≫ assoc y₁ y₂ T)) ≪≫
        slotConj Z' T =
      slotConj Z T ≪≫ slotIso (whiskerLeftIso (braid y₁ y₂) (whiskerRightIso e (braid y₂ y₁))) T := by
  ext
  have h := (slotConjNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.naturality e.hom
  have h0 : ∀ Z, (slotConjNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.app Z = (slotConj Z T).hom := fun _ => rfl
  simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, h0] at h
  simp only [slotIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact h

/-- `slotConjCancel` is natural in the slot content: a 2-cell `e : Z ≅ Z'` of the conjugated slot (as `b ◁ e ▷ b'`)
passes through the cancellation to the slot after the crossing (`NatTrans.naturality` of
`slotConjCancelNatK y₁ y₂ (𝟭 _) T`). -/
theorem slotConjCancel_natural {y₁ y₂ : B} {Z Z' : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁} (e : Z ≅ Z') (T : B) :
    whiskerRightIso (slotIso (whiskerLeftIso (braid y₁ y₂) (whiskerRightIso e (braid y₂ y₁))) T)
        ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) ≪≫ slotConjCancel Z' T =
      slotConjCancel Z T ≪≫
        whiskerLeftIso ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) (slotIso e T) := by
  ext
  have h := (slotConjCancelNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.naturality e.hom
  have h0 : ∀ Z, (slotConjCancelNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.app Z = (slotConjCancel Z T).hom :=
    fun _ => rfl
  simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, h0] at h
  simp only [slotIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact h

end ConjNat

section ConjNat₂

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `slotConj_natural` for a 2-cell `θ : Z ⟶ Z'` of the slot content (not necessarily invertible, as `π₀` of the
dual-triangle bridges): `NatTrans.naturality` of `slotConjNatK y₁ y₂ (𝟭 _) T` at `θ`. -/
theorem slotConj_natural₂ {y₁ y₂ : B} {Z Z' : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁} (θ : Z ⟶ Z') (T : B) :
    ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) ◁
        (slotCell θ T ▷ ((assocInv y₂ y₁ T ≫ (braid y₂ y₁ ⊗ₘ 𝟙 T)) ≫ assoc y₁ y₂ T)) ≫ (slotConj Z' T).hom =
      (slotConj Z T).hom ≫ slotCell (braid y₁ y₂ ◁ θ ▷ braid y₂ y₁) T := by
  have h := (slotConjNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.naturality θ
  have h0 : ∀ Z, (slotConjNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.app Z = (slotConj Z T).hom := fun _ => rfl
  simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, h0] at h
  exact h

/-- `slotConjCancel_natural` for a 2-cell `θ : Z ⟶ Z'`: `NatTrans.naturality` of `slotConjCancelNatK y₁ y₂ (𝟭 _) T`. -/
theorem slotConjCancel_natural₂ {y₁ y₂ : B} {Z Z' : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁} (θ : Z ⟶ Z') (T : B) :
    slotCell (braid y₁ y₂ ◁ θ ▷ braid y₂ y₁) T ▷ ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) ≫
        (slotConjCancel Z' T).hom =
      (slotConjCancel Z T).hom ≫
        ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T) ◁ slotCell θ T := by
  have h := (slotConjCancelNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.naturality θ
  have h0 : ∀ Z, (slotConjCancelNatK y₁ y₂ (𝟭 (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) T).hom.app Z = (slotConjCancel Z T).hom :=
    fun _ => rfl
  simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, h0] at h
  exact h

end ConjNat₂

section TensorRightIso

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `tensorRightIso₁₁` is functorial in the isomorphism. -/
theorem tensorRightIso₁₁_trans {X Y : B} {s t u : X ⟶ Y} (e₁ : s ≅ t) (e₂ : t ≅ u) (W : B) :
    tensorRightIso₁₁ (e₁ ≪≫ e₂) W = tensorRightIso₁₁ e₁ W ≪≫ tensorRightIso₁₁ e₂ W := by
  ext
  simp only [tensorRightIso₁₁, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    ← PrelaxFunctor.map₂_comp]
  rw [show (e₁.hom ×ₘ 𝟙 (𝟙 W)) ≫ (e₂.hom ×ₘ 𝟙 (𝟙 W)) = (e₁.hom ≫ e₂.hom) ×ₘ 𝟙 (𝟙 W) from
    Prod.hom_ext rfl (Category.comp_id _)]

/-- `tensorRightComp x y W` is natural in `x`, read on `tensorRightIso₁₁` (`tensorRightComp_natural_left`). -/
theorem tensorRightIso₁₁_tensorRightComp {X Y Z : B} {x x' : X ⟶ Y} (e : x ≅ x') (y : Y ⟶ Z) (W : B) :
    (tensorRightIso₁₁ e W).hom ▷ (y ⊗ₘ 𝟙 W) ≫ (tensorRightComp x' y W).hom =
      (tensorRightComp x y W).hom ≫ (tensorRightIso₁₁ (whiskerRightIso e y) W).hom := by
  simp only [tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  exact tensorRightComp_natural_left e.hom y W

/-- `slotIso` on homs, with the tensorator read as `tensorRightIso₁₁`. -/
theorem slotIso_hom' {y₁ y₂ T : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') :
    (slotIso e T).hom = assocInv y₁ y₂ T ◁ ((tensorRightIso₁₁ e T).hom ▷ assoc y₁ y₂ T) := rfl

end TensorRightIso

/-! ### The conjugated-slot identity (U1): `slotConjCancel` at a box is the opening followed by the box across the crossing -/

section Restructure

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {y₁ y₂ : B} (f : y₂ ⟶ y₂) (T : B)

local notation "aI" => assocInv y₁ y₂ T
local notation "a" => assoc y₁ y₂ T
local notation "aI'" => assocInv y₂ y₁ T
local notation "a'" => assoc y₂ y₁ T
local notation "bT" => (braid y₁ y₂ ⊗ₘ 𝟙 T)
local notation "Zt" => (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁)
local notation "ZtT" => ((braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) ⊗ₘ 𝟙 T)
local notation "Wb" => ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 T)
local notation "W'" => (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 T))
local notation "ZT" => ((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T)
local notation "cross" => ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T)
local notation "R" => ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T)

/-- (A) The opened conjugated slot carried across the crossing is `slotConjCancel`'s shape with the core
`boxThroughBraid f ▷ b ≪≫ braidNat (𝟙 y₁) f` in place of the syllepsis cancellation. -/
theorem conjSlotOpen_boxAcrossCross :
    whiskerRightIso (conjSlotOpen f T) cross ≪≫ boxAcrossCross f T =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (aI ≫ ZtT) (whiskerRightIso (assocUnit y₁ y₂ T).symm R) ≪⊗≫
        whiskerLeftIso aI
          (whiskerRightIso (tensorRightComp Zt (braid y₁ y₂) T ≪≫
              tensorRightIso₁₁ (whiskerRightIso (boxThroughBraid f) (braid y₁ y₂) ≪≫ braidNat (𝟙 y₁) f) T ≪≫
              (tensorRightComp (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁) T).symm) a') ≪⊗≫
        whiskerLeftIso (aI ≫ bT) (whiskerRightIso (assocUnit y₂ y₁ T) (ZT ≫ a')) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [conjSlotOpen, boxAcrossCross, slotIso_hom', bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  calc _ = (α_ aI (ZtT ≫ a) cross).hom ≫ aI ◁ (α_ ZtT a cross).hom ≫
        aI ◁ ((tensorRightIso₁₁ (boxThroughBraid f) T).hom ▷ (a ≫ cross)) ≫ aI ◁ (α_ Wb a cross).inv ≫
        (α_ aI (Wb ≫ a) cross).inv ≫ (aI ≫ (Wb ≫ a)) ◁ (α_ aI bT a').hom ≫
        ((slotBoxUpper f T).hom ▷ (aI ≫ R) ≫ (α_ W' aI R).inv ≫ (assocInvNat (𝟙 y₁) f (𝟙 T)).hom ▷ R ≫
          (α_ aI Wb R).hom) ≫
        aI ◁ (α_ Wb bT a').inv ≫ aI ◁ (tensorRightComp (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂) T).hom ▷ a' ≫
        aI ◁ (tensorRightIso₁₁ (braidNat (𝟙 y₁) f) T).hom ▷ a' ≫
        aI ◁ (tensorRightComp (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁) T).inv ▷ a' ≫ aI ◁ (α_ bT ZT a').hom ≫
        aI ◁ bT ◁ (λ_ (ZT ≫ a')).inv ≫ (α_ aI bT (𝟙 ((y₂ ⊗ y₁) ⊗ T) ≫ ZT ≫ a')).inv ≫
        (aI ≫ bT) ◁ (assocUnit y₂ y₁ T).hom ▷ (ZT ≫ a') ≫ (α_ aI bT ((a' ≫ aI') ≫ ZT ≫ a')).hom ≫
        aI ◁ bT ◁ (α_ a' aI' (ZT ≫ a')).hom ≫ (α_ aI bT (a' ≫ aI' ≫ ZT ≫ a')).inv ≫
        (α_ (aI ≫ bT) a' (aI' ≫ ZT ≫ a')).inv := by bicategory
    _ = (α_ aI (ZtT ≫ a) cross).hom ≫ aI ◁ (α_ ZtT a cross).hom ≫ aI ◁ (ZtT ◁ (a ◁ (α_ aI bT a').hom)) ≫
        aI ◁ ((tensorRightIso₁₁ (boxThroughBraid f) T).hom ▷ (a ≫ (aI ≫ R)) ≫
          Wb ◁ ((α_ a aI R).inv ≫ (assocUnit y₁ y₂ T).inv ▷ R ≫ (λ_ R).hom)) ≫
        aI ◁ (α_ Wb bT a').inv ≫ aI ◁ (tensorRightComp (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂) T).hom ▷ a' ≫
        aI ◁ (tensorRightIso₁₁ (braidNat (𝟙 y₁) f) T).hom ▷ a' ≫
        aI ◁ (tensorRightComp (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁) T).inv ▷ a' ≫ aI ◁ (α_ bT ZT a').hom ≫
        aI ◁ bT ◁ (λ_ (ZT ≫ a')).inv ≫ (α_ aI bT (𝟙 ((y₂ ⊗ y₁) ⊗ T) ≫ ZT ≫ a')).inv ≫
        (aI ≫ bT) ◁ (assocUnit y₂ y₁ T).hom ▷ (ZT ≫ a') ≫ (α_ aI bT ((a' ≫ aI') ≫ ZT ≫ a')).hom ≫
        aI ◁ bT ◁ (α_ a' aI' (ZT ≫ a')).hom ≫ (α_ aI bT (a' ≫ aI' ≫ ZT ≫ a')).inv ≫
        (α_ (aI ≫ bT) a' (aI' ≫ ZT ≫ a')).inv := by
      rw [slotBoxUpper_assocInvNat]
      bicategory
    _ = (α_ aI (ZtT ≫ a) cross).hom ≫ aI ◁ (α_ ZtT a cross).hom ≫ aI ◁ (ZtT ◁ (a ◁ (α_ aI bT a').hom)) ≫
        aI ◁ (ZtT ◁ ((α_ a aI R).inv ≫ (assocUnit y₁ y₂ T).inv ▷ R ≫ (λ_ R).hom)) ≫ aI ◁ (α_ ZtT bT a').inv ≫
        aI ◁ (((tensorRightIso₁₁ (boxThroughBraid f) T).hom ▷ bT ≫
          (tensorRightComp (𝟙 y₁ ⊗ₘ f) (braid y₁ y₂) T).hom) ▷ a') ≫
        aI ◁ (tensorRightIso₁₁ (braidNat (𝟙 y₁) f) T).hom ▷ a' ≫
        aI ◁ (tensorRightComp (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁) T).inv ▷ a' ≫ aI ◁ (α_ bT ZT a').hom ≫
        aI ◁ bT ◁ (λ_ (ZT ≫ a')).inv ≫ (α_ aI bT (𝟙 ((y₂ ⊗ y₁) ⊗ T) ≫ ZT ≫ a')).inv ≫
        (aI ≫ bT) ◁ (assocUnit y₂ y₁ T).hom ▷ (ZT ≫ a') ≫ (α_ aI bT ((a' ≫ aI') ≫ ZT ≫ a')).hom ≫
        aI ◁ bT ◁ (α_ a' aI' (ZT ≫ a')).hom ≫ (α_ aI bT (a' ≫ aI' ≫ ZT ≫ a')).inv ≫
        (α_ (aI ≫ bT) a' (aI' ≫ ZT ≫ a')).inv := by
      rw [← whisker_exchange]
      bicategory
    _ = (α_ aI (ZtT ≫ a) cross).hom ≫ aI ◁ (α_ ZtT a cross).hom ≫ aI ◁ (ZtT ◁ (a ◁ (α_ aI bT a').hom)) ≫
        aI ◁ (ZtT ◁ ((α_ a aI R).inv ≫ (assocUnit y₁ y₂ T).inv ▷ R ≫ (λ_ R).hom)) ≫ aI ◁ (α_ ZtT bT a').inv ≫
        aI ◁ (tensorRightComp Zt (braid y₁ y₂) T).hom ▷ a' ≫
        aI ◁ (((tensorRightIso₁₁ (whiskerRightIso (boxThroughBraid f) (braid y₁ y₂)) T).hom ≫
          (tensorRightIso₁₁ (braidNat (𝟙 y₁) f) T).hom) ▷ a') ≫
        aI ◁ (tensorRightComp (braid y₁ y₂) (f ⊗ₘ 𝟙 y₁) T).inv ▷ a' ≫ aI ◁ (α_ bT ZT a').hom ≫
        aI ◁ bT ◁ (λ_ (ZT ≫ a')).inv ≫ (α_ aI bT (𝟙 ((y₂ ⊗ y₁) ⊗ T) ≫ ZT ≫ a')).inv ≫
        (aI ≫ bT) ◁ (assocUnit y₂ y₁ T).hom ▷ (ZT ≫ a') ≫ (α_ aI bT ((a' ≫ aI') ≫ ZT ≫ a')).hom ≫
        aI ◁ bT ◁ (α_ a' aI' (ZT ≫ a')).hom ≫ (α_ aI bT (a' ≫ aI' ≫ ZT ≫ a')).inv ≫
        (α_ (aI ≫ bT) a' (aI' ≫ ZT ≫ a')).inv := by
      rw [tensorRightIso₁₁_tensorRightComp]
      bicategory
    _ = _ := by
      rw [← Iso.trans_hom, ← tensorRightIso₁₁_trans]
      bicategory

/-- (U1) **The conjugated-slot identity at a box.** `slotConjCancel (f ⊗ U_{y₁}) T` (the syllepsis `ν_{y₂,y₁}` cancels
`b' ⊙ b`) is the opening of the conjugated slot (`conjSlotOpen`, through `ν_{y₁,y₂}`) followed by the box carried across
the crossing (`boxAcrossCross`, through `b_{(U_{y₁}, f)}`): `conjSlotOpen_boxAcrossCross` puts the right side into
`slotConjCancel`'s shape and `boxThroughBraid_braidNat` (the symmetry axiom `syllepsis_symmetry y₁ y₂` with the
modification axiom of the syllepsis at `(f, U_{y₁})`) identifies the cores. Step 16 of `g1sB` at `Z₁` against the opened
word. -/
theorem slotConjCancel_box :
    slotConjCancel (f ⊗ₘ 𝟙 y₁) T = whiskerRightIso (conjSlotOpen f T) cross ≪≫ boxAcrossCross f T := by
  rw [conjSlotOpen_boxAcrossCross, boxThroughBraid_braidNat]
  rfl

end Restructure

end BraidedMonoidalBicategory

end Cattrace
