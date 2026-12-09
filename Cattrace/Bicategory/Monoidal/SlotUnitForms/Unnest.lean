import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.EvSlot
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperTriangle

/-!
# The opened slot at depth: the unnesting as a modification, and the stage squares' shapes (G3, side B)

DAG: the stage squares of `lem_3_fold_twisting_gamma1_eq_slot`, side (B) (`gamma1Slot_sideB`): the slot program's step at
the closed slot `Z₁ = T*_A ⊗ U` against the opening of the slot into the canonical events `E*_8`, `C*_7`
(`slotIso (upperTriangleOpen d d.dual) R ≪≫ slotEventsUnnest d R`).

v1: the word-level shapes of a 1 ↦ 2 split square (`split_rest_of`, the twin of `merge_rest_of`; `split_rest_of_inv` with the
carry read backwards). v2: **the unnesting is a modification in the rest**: `sinkRegroup_isModif_rest` (the sink twin of
`srcRegroup_isModif_rest`, through `pentRev_isModif_unit_unit_rest`), the two halves `slotSinkEventUnnestL_isModif`,
`slotSrcEventUnnestL_isModif`, `slotEventsUnnest_isModif`, and the core `slotOpenUnnest_isModif` for the opening
`slotIso (upperTriangleOpen d d.dual) R ≪≫ slotEventsUnnest d R` of the closed slot `Z₁`, with its split form
`slotOpenUnnest_split` (the hypothesis of `tlComp_lift_split`): lifted twice through `U ⊗ −` and whiskered by the rest of the
word it closes the Zs stage squares `g1eBStg17A`, `g1eBStg18A`, `g1eBStg23WBlk7` of G4's side-B parts.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Shapes

variable {B : Type u} [Bicategory.{w, v} B]

/-- The split shape of a stage square, whiskered by the rest of the word (the twin of `merge_rest_of`): the carry `C` of
the composite `F` past `S` followed by the split `DD` of its output, against the split `G` of `F` followed by the two
carries. From the split identity `H` (`sinkBottomPast_split`, `srcBottomPast_split`, or their lifts `tlComp_lift_split`). -/
theorem split_rest_of {X R' R'' P Q Q' T : B} {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'}
    {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ C.hom ▷ rest ≫ (α_ _ _ _).hom ≫ S ◁ (DD.hom ▷ rest ≫ (α_ _ _ _).hom) =
      G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫ F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom := by
  simp only [squarePaste_hom] at H
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (C.hom ≫ S ◁ DD.hom) ▷ rest ≫ (α_ _ _ _).hom ≫ S ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [← H]
    bicategory

/-- The split shape with the carry read backwards (the orientation of the Zs cores): the inverse carry followed by the
split of the input, against the split of the output followed by the two inverse carries. From the same split identity
`H` as `split_rest_of`. -/
theorem split_rest_of_inv {X R' R'' P Q Q' T : B} {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {S'' : R'' ⟶ Q}
    {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ C.inv ▷ rest ≫ (α_ _ _ _).hom ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom =
      S ◁ (DD.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.inv ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) := by
  have H' : C.inv ≫ G.hom ▷ S'' = S ◁ DD.hom ≫ (squarePaste C₁ C₂).inv := by
    rw [← cancel_mono (squarePaste C₁ C₂).hom, Category.assoc, Category.assoc, H, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at H'
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (C.inv ≫ G.hom ▷ S'') ▷ rest ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [H']
    bicategory

end Shapes

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- The pasting `squarePaste σ τ` is the inverse of the pasting `compNat` of the inverse squares. -/
theorem squarePaste_eq_compNat_symm {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ τ = (compNat σ.symm τ.symm).symm := by
  ext
  simp only [squarePaste, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]

end Generic

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The unit of `a` at `(U, U, G)`, read from `U_{y₁⊗y₂} ⊗ G`: `assocUnit` satisfies the modification axiom from the
identity square to `κ ; κ⁻` (`assocUnit_isModif` conjugated by `tensorIdLeft`; the monoidal form of Fuse's
`slotKappa_kappaInv_isModif`). -/
theorem assocUnit_slotKappa_isModif (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    IsModif (idNat (𝟙 (y₁ ⊗ y₂) ⊗ₘ G)) (compNat (slotKappa y₁ y₂ G) (slotKappaInv y₁ y₂ G))
      (assocUnit y₁ y₂ R').hom (assocUnit y₁ y₂ R).hom := by
  have h := ((assocUnit_isModif (𝟙 y₁) (𝟙 y₂) G).preWhisker (tensorIdLeft y₁ y₂ G).symm).postWhisker
    (tensorIdLeft y₁ y₂ G)
  have e₁ : compNat (slotKappa y₁ y₂ G) (slotKappaInv y₁ y₂ G) =
      (whiskerRightIso (tensorIdLeft y₁ y₂ G).symm (assoc y₁ y₂ R' ≫ assocInv y₁ y₂ R') ≪≫
        compNat (assocNat (𝟙 y₁) (𝟙 y₂) G) (assocInvNat (𝟙 y₁) (𝟙 y₂) G)) ≪≫
        whiskerLeftIso (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ G) := by
    unfold slotKappa slotKappaInv
    rw [compNat_conj_first, compNat_conj_last, Iso.trans_assoc]
  have e₂ : (whiskerRightIso (tensorIdLeft y₁ y₂ G).symm (𝟙 ((y₁ ⊗ y₂) ⊗ R')) ≪≫ idNat ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G)) ≪≫
      whiskerLeftIso (𝟙 ((y₁ ⊗ y₂) ⊗ R)) (tensorIdLeft y₁ y₂ G) = idNat (𝟙 (y₁ ⊗ y₂) ⊗ₘ G) := by
    ext
    simp [idNat]
  rw [← e₁, e₂] at h
  exact h

/-- The naturality of `a•` at `(U_X, U_{Y⊗Z}, G)` is that at `(U_X, U_Y ⊗ U_Z, G)` conjugated by the unit constraint
`ι_{Y,Z}` on the middle factor (`assocInvNat_natural` at `(1, ι, 1)`; the middle twin of `assocInvNat_tensorIdLeft`). -/
theorem assocInvNat_tensorIdMid (X Y Z : B) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdLeft Y Z G))) (assocInv X (Y ⊗ Z) R') ≪≫
        assocInvNat (𝟙 X) (𝟙 (Y ⊗ Z)) G =
      assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ 𝟙 Z) G ≪≫ whiskerLeftIso (assocInv X (Y ⊗ Z) R)
        ((tensorFun B).map₂Iso (Iso.prod (tlWhisk X ((tensorFun B).mapId (Y, Z))) (Iso.refl G))) := by
  have h := assocInvNat_natural (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom (𝟙 G)
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tensorIdLeft, tlWhisk, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact h

/-- `assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ 𝟙 Z) G` closed by the unit constraint `⊗(ι₃, 1)` on the way out is `slotKappaInv X (Y ⊗ Z) G`
opened by `⊗(1, ι_{Y,Z} ⊗ 1)` on the way in (the middle twin of `slotKappaInvIn_eq`). -/
theorem slotKappaInvMid_eq (X Y Z : B) {R R' : B} (G : R ⟶ R') :
    assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ 𝟙 Z) G ≪≫ whiskerLeftIso (assocInv X (Y ⊗ Z) R)
        ((tensorFun B).map₂Iso (Iso.prod (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z))
          (Iso.refl G))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdLeft Y Z G))) (assocInv X (Y ⊗ Z) R') ≪≫
        slotKappaInv X (Y ⊗ Z) G := by
  rw [map₂Iso_prod_trans, whiskerLeftIso_trans', ← Iso.trans_assoc, ← assocInvNat_tensorIdMid, Iso.trans_assoc]
  rfl

/-- **The reversed pentagonator is natural in its last strand**, at the identity boxes `U_{y₁}`, `U_{y₂}`, `U_r` and with
the events written through `κ⁻` (the `pentRev` twin of `pentagonator_isModif_unit_unit_rest`; from `pentRev_isModif` by
`pentRevIn_eq`, `slotKappaInvMid_eq`, `slotKappaInvIn_eq`, `whiskerNatLeft_whiskerLeftIso`). -/
theorem pentRev_isModif_unit_unit_rest (y₁ y₂ r : B) {T T' : B} (t : T ⟶ T') :
    IsModif (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ r t))
        (compNat (slotKappaInv y₁ (y₂ ⊗ r) t) (blockInterchange (assocInv y₁ y₂ r) t)))
      (compNat (slotKappaInv y₁ y₂ (𝟙 r ⊗ₘ t)) (slotKappaInv (y₁ ⊗ y₂) r t))
      (pentRev y₁ y₂ r T').hom (pentRev y₁ y₂ r T).hom := by
  have h := (pentRev_isModif (𝟙 y₁) (𝟙 y₂) (𝟙 r) t).postWhisker ((tensorFun B).map₂Iso
    (Iso.prod (tensorIdLeft y₁ y₂ (𝟙 r) ≪≫ (tensorFun B).mapId (y₁ ⊗ y₂, r)) (Iso.refl t)))
  rw [compNat_whiskerLeft, compNat_whiskerLeft, pentRevIn_eq, ← compNat_conj_middle, slotKappaInvMid_eq,
    ← compNat_whiskerRight, ← compNat_conj_middle, ← whiskerNatLeft_whiskerLeftIso, compNat_whiskerLeft,
    slotKappaInvIn_eq, ← compNat_conj_middle] at h
  exact h

/-- `⊗` applied to `(1, a⁻¹)` is the inverse of `⊗` applied to `(1, a)` (the second-factor twin of `map₂Iso_prod_symm`). -/
theorem map₂Iso_prod_refl_symm {X X' Y Y' : B} (k : X ⟶ X') {f g : Y ⟶ Y'} (a : f ≅ g) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl k) a.symm : (k ×ₘ g) ≅ (k ×ₘ f)) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl k) a : (k ×ₘ f) ≅ (k ×ₘ g))).symm := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.symm_hom, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]

/-- **The sink regrouping is a modification in the rest** (the sink twin of `srcRegroup_isModif_rest`): along `t : T ⟶ T'`,
the instances `sinkRegroup F r T`, `sinkRegroup F r T'` satisfy the modification axiom from the carry
`sinkBottomPast F (U_r ⊗ t)` to the pasting of the two squares of the re-nesting (`U ⊗ κ⁻_{y₂,r}`, `κ⁻_{y₁,y₂⊗r}`) with
`blockInterchange sink t` (the regrouped sink passed by the event). Factor by factor: the tensorator
(`tensorRightComp_inv_isModif` twice), the reversed pentagonator (`pentRev_isModif_unit_unit_rest`), `a•`
(`assocInvNat_rest_isModif`), the unit constraint (`tensorIdRight_isModif`), Stay's `λ` (`leftTwoUnitorAssocInv_isModif`). -/
theorem sinkRegroup_isModif_rest {y₁ y₂ T T' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) (t : T ⟶ T') :
    IsModif (sinkBottomPast F (𝟙 r ⊗ₘ t))
      (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ r t)) (slotKappaInv y₁ (y₂ ⊗ r) t))
        (blockInterchange (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) t))
      (sinkRegroup F r T').hom (sinkRegroup F r T).hom := by
  have h₅₀ := leftTwoUnitorAssocInv_isModif r t
  rw [whiskerNatRight_lunitNat_id] at h₅₀
  rw [sinkBottomPast_eq_compNat]
  unfold sinkRegroup
  simp only [Iso.symm_hom]
  refine IsModif.symm ?_
  refine IsModif.bicategoricalIsoComp
    (IsModif.whiskerLeft (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ r t)) (slotKappaInv y₁ (y₂ ⊗ r) t))
      ((tensorRightComp_inv_isModif (assocInv y₁ y₂ r) ((F ⊗ₘ 𝟙 r) ≫ lunit r) t).comp
        (IsModif.whiskerLeft (blockInterchange (assocInv y₁ y₂ r) t)
          (tensorRightComp_inv_isModif (F ⊗ₘ 𝟙 r) (lunit r) t)))) ?_
    (IsModif.bicategoricalIsoComp
      ((pentRev_isModif_unit_unit_rest y₁ y₂ r t).whiskerRight
        (compNat (blockInterchange (F ⊗ₘ 𝟙 r) t) (blockInterchange (lunit r) t))) ?_
    (IsModif.bicategoricalIsoComp
      (((assocInvNat_rest_isModif F r t).symm.whiskerRight (blockInterchange (lunit r) t)).whiskerLeft
        (slotKappaInv y₁ y₂ (𝟙 r ⊗ₘ t))) ?_
    (IsModif.bicategoricalIsoComp
      (((tensorIdRight_isModif F r t).whiskerRight
        (compNat (slotKappaInv (unitObj B) r t) (blockInterchange (lunit r) t))).whiskerLeft
        (slotKappaInv y₁ y₂ (𝟙 r ⊗ₘ t))) ?_
    (IsModif.bicategoricalIsoComp
      ((h₅₀.whiskerLeft (blockInterchange F (𝟙 r ⊗ₘ t))).whiskerLeft (slotKappaInv y₁ y₂ (𝟙 r ⊗ₘ t))) ?_
    (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Mono

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The sink carry is natural in the passed event along a square**: for a square `m : x ⊙ E₂ ≅ E₁ ⊙ y` of events on the
rest, the inverse carries `(sinkBottomPast F E₂)⁻¹`, `(sinkBottomPast F E₁)⁻¹` satisfy the modification axiom from the
pasting of the carry past `x` with `m` to the pasting of `m` whiskered under the pair with the carry past `y`
(`sinkBottomPast_swap` read as an axiom). -/
theorem sinkBottomPast_isModif_square {y₁ y₂ R R₁ R₂ R₂' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {x : R ⟶ R₁}
    {E₂ : R₁ ⟶ R₂'} {E₁ : R ⟶ R₂} {y : R₂ ⟶ R₂'} (m : x ≫ E₂ ≅ E₁ ≫ y) :
    IsModif (compNat (sinkBottomPast F x) m)
      (compNat (whiskerNatLeft (𝟙 y₁) (whiskerNatLeft (𝟙 y₂) m)) (sinkBottomPast F y))
      (sinkBottomPast F E₂).inv (sinkBottomPast F E₁).inv := by
  have h := sinkBottomPast_swap F m
  simp only [tlComp₂₂_eq_whiskerNatLeft, squarePaste_hom, Category.assoc] at h
  have h' := congrArg (fun z => (α_ _ _ _).inv ≫ z ≫ (α_ _ _ _).inv) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  unfold IsModif
  simp only [compNat_hom, Category.assoc]
  rw [← cancel_epi ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ x)) ◁ (sinkBottomPast F E₂).hom),
    ← cancel_mono ((sinkBottomPast F E₁).hom ▷ y)]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight, Category.comp_id]
  exact h'

end Braided

end MonoidalBicategory


namespace TwoDualizableData

open MonoidalBicategory

section Unnest

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- **The sink half of the left unnesting is a modification in the rest**: along `G : R ⟶ R'` the instances of
`slotSinkEventUnnestL` satisfy the axiom from the pasting of `blockInterchange C*_7 G` with `κ_{A,A*}` to the pasting of
the squares of the re-nesting chain `Φ` (`κ`, `U ⊗ κ`, `U ⊗ (U ⊗ κ)`) with the carry `sinkBottomPast C* (U ⊗ (U ⊗ G))`.
Factor by factor: the unit of `a` (`assocUnit_slotKappa_isModif`), the whiskered unit (`whiskerLeftEquivUnit_isModif`),
the regrouping (`sinkRegroup_isModif_rest`), the carry along `κ` (`sinkBottomPast_isModif_square`). -/
theorem slotSinkEventUnnestL_isModif {R R' : B} (G : R ⟶ R') :
    IsModif
      (compNat (blockInterchange (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) G)
        (slotKappa A d.dual G))
      (compNat (compNat (slotKappa A (d.dual ⊗ (A ⊗ d.dual)) G)
          (compNat (whiskerNatLeft (𝟙 A) (slotKappa d.dual (A ⊗ d.dual) G))
            (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual G)))))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G))))
      (d.slotSinkEventUnnestL R').hom (d.slotSinkEventUnnestL R).hom := by
  have h₁ := (assocUnit_slotKappa_isModif A (d.dual ⊗ (A ⊗ d.dual)) G).whiskerRight
    (compNat (blockInterchange (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
      lunit (A ⊗ d.dual)) G) (slotKappa A d.dual G))
  have h₂ := ((whiskerLeftEquivUnit_isModif (assocUnit_slotKappa_isModif d.dual (A ⊗ d.dual) G) A).whiskerRight
    (compNat (slotKappaInv A (d.dual ⊗ (A ⊗ d.dual)) G)
      (compNat (blockInterchange (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        lunit (A ⊗ d.dual)) G) (slotKappa A d.dual G)))).whiskerLeft (slotKappa A (d.dual ⊗ (A ⊗ d.dual)) G)
  have h₃ := ((sinkRegroup_isModif_rest d.coevDual (A ⊗ d.dual) G).symm.whiskerRight (slotKappa A d.dual G)).whiskerLeft
    (compNat (slotKappa A (d.dual ⊗ (A ⊗ d.dual)) G) (whiskerNatLeft (𝟙 A) (slotKappa d.dual (A ⊗ d.dual) G)))
  have h₄ := (sinkBottomPast_isModif_square d.coevDual (slotKappa A d.dual G)).whiskerLeft
    (compNat (slotKappa A (d.dual ⊗ (A ⊗ d.dual)) G) (whiskerNatLeft (𝟙 A) (slotKappa d.dual (A ⊗ d.dual) G)))
  unfold TwoDualizableData.slotSinkEventUnnestL
  refine (IsModif.leftUnitor_inv _).trans (IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_
    (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.bicategoricalIsoComp h₄ ?_ (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The source half of the left unnesting is a modification in the rest**: along `G : R ⟶ R'` the instances of
`slotSrcEventUnnestL` satisfy the axiom from the pasting of `κ⁻_{A,A*}`, `blockInterchange E*_8 G` and the squares of the
re-nesting chain `Φ` to the carry `U_A ⊗ srcBottomPast E* (U ⊗ G)` of the source event at depth one. Factor by factor: the
naturality of `a•` at the source (`assocInvNat_middle_isModif`, with `srcIn_eq`, `srcOut_eq`, `slotKappaInvMid_eq`), the
counit of `a` (`assocCounit_isModif`, `slotKappaInv_kappa`), the tensorator (`tensorLeftComp₃_isModif`), the regrouping
carried through `U_A ⊗ −` (`IsModif.map₂` of `srcRegroup_isModif_rest`). -/
theorem slotSrcEventUnnestL_isModif {R R' : B} (G : R ⟶ R') :
    IsModif
      (compNat (slotKappaInv A d.dual G)
        (compNat (blockInterchange (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) G)
          (compNat (slotKappa A (d.dual ⊗ (A ⊗ d.dual)) G)
            (compNat (whiskerNatLeft (𝟙 A) (slotKappa d.dual (A ⊗ d.dual) G))
              (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual G)))))))
      (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ G)))
      (d.slotSrcEventUnnestL R').hom (d.slotSrcEventUnnestL R).hom := by
  have h₁₀ := (assocInvNat_middle_isModif A (unitSwapIso (Iso.refl (𝟙 d.dual))
      ((tensorFun B).mapId (d.dual, A ⊗ d.dual)) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      G).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (tlWhisk A ((tensorFun B).mapId (d.dual, A ⊗ d.dual)) ≪≫
      (tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))) (Iso.refl G)))
  rw [compNat_whiskerLeft, compNat_whiskerLeft, ← srcIn_eq, srcOut_eq, whiskerNatLeft_whiskerLeftIso,
    compNat_conj_middle] at h₁₀
  erw [slotKappaInvMid_eq] at h₁₀
  rw [map₂Iso_prod_refl_symm, ← Iso.trans_assoc] at h₁₀
  erw [whiskerRightIso_symm_self] at h₁₀
  rw [Iso.refl_trans, ← compNat_conj_middle] at h₁₀
  have h₁ := h₁₀.whiskerRight (compNat (slotKappa A (d.dual ⊗ (A ⊗ d.dual)) G)
    (compNat (whiskerNatLeft (𝟙 A) (slotKappa d.dual (A ⊗ d.dual) G))
      (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual G)))))
  have hc := assocCounit_isModif (𝟙 A) (𝟙 (d.dual ⊗ (A ⊗ d.dual))) G
  rw [← slotKappaInv_kappa] at hc
  have h₂ := (hc.whiskerRight (compNat (whiskerNatLeft (𝟙 A) (slotKappa d.dual (A ⊗ d.dual) G))
    (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual G))))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (blockInterchange (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) G))
  have h₃ := tensorLeftComp₃_isModif A
    (blockInterchange (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) G)
    (slotKappa d.dual (A ⊗ d.dual) G) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual G))
  have h₄ := IsModif.map₂ (tensorLeft A) (srcRegroup_isModif_rest d.evDual d.dual G).symm
  simp only [postNat_tensorLeft] at h₄
  rw [tlComp₂₂_eq_whiskerNatLeft]
  unfold TwoDualizableData.slotSrcEventUnnestL
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp h₁ ?_
    (IsModif.bicategoricalIsoComp h₂ ?_ (h₃.trans h₄)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The left unnesting is a modification in the rest**: along `G : R ⟶ R'` the instances of `slotEventsUnnest`
satisfy the axiom from `slotPast (E*_8 ⊙ C*_7) G` to the pasting of the source carry `U_A ⊗ srcBottomPast E* (U ⊗ G)`
with the sink carry `sinkBottomPast C* (U ⊗ (U ⊗ G))` (the tensorator `tensorRightComp_inv_isModif`, the two halves
`slotSinkEventUnnestL_isModif`, `slotSrcEventUnnestL_isModif`; the `≪⊗≫` glue is structural). -/
theorem slotEventsUnnest_isModif {R R' : B} (G : R ⟶ R') :
    IsModif
      (slotPast ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
        (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) G)
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ G)))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G))))
      (d.slotEventsUnnest R').hom (d.slotEventsUnnest R).hom := by
  have h₁ := ((tensorRightComp_inv_isModif (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) G).whiskerRight
    (slotKappa A d.dual G)).whiskerLeft (slotKappaInv A d.dual G)
  have h₂ := (d.slotSinkEventUnnestL_isModif G).whiskerLeft (compNat (slotKappaInv A d.dual G)
    (blockInterchange (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) G))
  have h₃ := (d.slotSrcEventUnnestL_isModif G).whiskerRight (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)))
  rw [slotPast_eq_compNat]
  unfold TwoDualizableData.slotEventsUnnest
  refine IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_
    (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.id _)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight]
    bicategory

/-- **The opening of the closed slot `Z₁ = T*_A ⊗ U` into the canonical events is a modification in the rest**: the
opening `slotIso (upperTriangleOpen d d.dual) R ≪≫ slotEventsUnnest d R` satisfies the axiom from `slotPast Z₁ G` to the
pasting of the carries of `E*_8` (at depth one) and `C*_7` (`slotCell_isModif` at `upperTriangleOpen`, then
`slotEventsUnnest_isModif`). -/
theorem slotOpenUnnest_isModif {R R' : B} (G : R ⟶ R') :
    IsModif (slotPast (d.TStar ⊗ₘ 𝟙 d.dual) G)
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ G)))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G))))
      (slotIso (d.upperTriangleOpen d.dual) R' ≪≫ d.slotEventsUnnest R').hom
      (slotIso (d.upperTriangleOpen d.dual) R ≪≫ d.slotEventsUnnest R).hom := by
  simp only [Iso.trans_hom, slotIso_hom_eq_slotCell]
  exact (slotCell_isModif (d.upperTriangleOpen d.dual).hom G).comp (d.slotEventsUnnest_isModif G)

/-- `slotOpenUnnest_isModif` in the split shape of the stage squares (the hypothesis of `tlComp_lift_split`,
`split_rest_of`, `split_rest_of_inv`): the opening at `R` whiskered by the event, then the two inverse carries pasted, is
the inverse slot move followed by the opening at `R'`. -/
theorem slotOpenUnnest_split {R R' : B} (G : R ⟶ R') :
    (slotIso (d.upperTriangleOpen d.dual) R ≪≫ d.slotEventsUnnest R).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)) ≫
        (squarePaste (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ G))).symm
          (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G))).symm).hom =
      (slotPast (d.TStar ⊗ₘ 𝟙 d.dual) G).symm.hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)) ◁ (slotIso (d.upperTriangleOpen d.dual) R' ≪≫ d.slotEventsUnnest R').hom := by
  have h := (d.slotOpenUnnest_isModif G).eq
  simp only [squarePaste_eq_compNat_symm, Iso.symm_symm_eq, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Unnest

end TwoDualizableData

end Cattrace
