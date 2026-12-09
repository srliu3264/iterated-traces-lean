import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells

/-!
# Hexagon tools for side-A block 25 (G3 worker a0426, 2026-10-26)

Generic lemmas over `SlotUnitForms.Hex`, `SlotUnitForms.UnitCarry`, `SlotUnitForms.StageSquares` and `Jump` for the block
square (25, 1) of
`lem_3_fold_twisting_gamma1_eq_slot` (DAG node `lem_gamma1_slot_eq_block_25`): the right-unitor mates are natural in
both strands, the un-nesting of a right insertion is a modification, the associator is compatible with the interchange,
and the hexagon calculus of `Hex` gains the moves that paste a letter hexagon with letters appended or prepended on the
`g`-side.

* `IsModif.conj_eq`, `IsModif.conj_eq'`, `IsModif.of_conj`, `IsModif.of_conj_eq`, `IsModif.symm_iso_eq`: a modification
  between two squares as an equation of conjugated squares, and back.
* `runitAssoc_block_isModif'`, `runitInvTensor_block_isModif'` (the twins along the unitored strand of `UnitCarry`'s),
  `runitUnit_unitSq_isModif`, `whiskerNatLeft_idNat_unit`, `runitAssoc_isModif`, `runitInvTensor_isModif`: Stay's `ρ` for
  `R•` (`runitInvTensor`) is natural in both strands.
* `whiskerNatLeft_idNat_isModif`, `whiskerNatRight_idNat_isModif`, `assocNat_interchange_isModif`,
  `assocNat_interchange_isModif'`: the unit constraints and the associator against the interchange.
* `topInsertUnnest'`, `topInsertUnnest_eq`, `topInsertUnnest_isModif`: the un-nesting of a right insertion is a
  modification; `blockInterchange_symm_eq_whiskerNatLeft`, `blockInterchange_rightIns_isModif`: the interchange with a
  nested right insertion is the right-insertion carry across `f ⊗ U`, un-nested.
* `trans_whiskerLeftIso_symm`, `hex_conj_events_g`, `whiskerNatRight_conj_edges`, `assocNat_conj_thd`,
  `assocNat_conj_snd`, `assocNat_conj_snd_symm`, `braidNat_conj_fst`: conjugations of squares and hexagons by unit
  constraints and by the arguments of the naturality squares.
* `hex_id_letter`, `compNat_idNat_conj`, `compNat_lunitInv_conj`, `compNat_refl_conj`, `hex_extend_g`: a letter hexagon
  extended by letters appended on the `g`-side; `swapTransport`, `hex_id_letter'`, `compNat_idNat_conj'`,
  `compNat_factor_conj`, `hex_shift_b`, `swapTransport_compNat_unit`: letters prepended on the `g`-side, the first swap
  transported.
* `IsModif.symm_iso`, `IsModif.trans'`, `IsModif.compNat_left`, `IsModif.compNat_right`, `IsModif.compNat_reassoc`,
  `IsModif.compNat_reassoc_inv`: modifications invert, compose, and pass through `compNat`.
* `srcRegroup_hex_bi`, `swapTransport_blockInterchange_split`, `blockInterchange_rightIns_conj`, `unnestEdge`,
  `tlComp₂₂_srcBottomPastR_isModif`: the regroup hexagon with the interchange `blockInterchange (srcAt S r) t` as its
  swap, and the three un-nesting levels of a nested right insertion (`blockInterchange_split`,
  `blockInterchange_rightIns_isModif`, `topInsertUnnest_isModif`) in the `hex_shift_b` / `hex_conj_events'` forms.
* `tlComp₂₂_conj_letters`, `tlComp₂₂_whiskerLeft`, `tlComp₂₂_whiskerRight`, `tlComp₂₂_trans`, `tlWhisk_trans_assoc`,
  `tlWhisk_lunitInv_tensorLeftComp`: `tlComp₂₂` against the conjugations of its letters and against composition; the
  left unitor through `U_W ⊗ −`.
* `pentRevCell`, `pentRev_eq_rebr` (namespace `Cattrace.BraidedMonoidalBicategory`): the inverse pentagonator `pentRev`
  as the rewriting `rebr` of its formal `Cell`.


**v2 (G3 worker a0426, block (25, 1) REF identities).** Generic additions, all independent of JumpStageIII: the plain-category square solvers `trans_symm_eq_symm_trans_of_eq`, `trans_symm_eq_symm_trans_of_eq₂`; section `Hex25Generic`: `compNat_lunitInv_eq`, `hex_idNat`, `leftUnitor_inv_iso_natural`, `leftUnitor_inv_iso_natural_assoc`, `rightUnitor_iso_natural`, `rightUnitor_iso_natural_assoc`, `squarePaste_cancel_mid'`, `squarePaste_conj_w`, `squarePaste_whiskerLeft_after`, `squarePaste_whiskerLeft_letter`, `srcBottomPast_rightIns_eq`, `srcBottomPast_rightIns_symm_eq`, `srcNestRightIns`, `srcNestRightIns_eq_squarePaste`, `tlComp₁₂_symm_symm`, `tlComp₂₂_lunitInv_eq`, `tlComp₂₂_lunitInv_eq'`, `tlComp₂₂_lunitInv_isModif`, `tlComp₂₂_srcBottomPastR_conj`, `tlWhisk_leftUnitor_tensorIdIso`, `tlWhisk_rightUnitor`, `topInsertUnnest_conj`, `unit_letter_cancel`, `unit_letter_cancel_assoc`, `unnestStep_eq_unnestEdge`, `whiskerLeftIso_exchange_cancel`, `whiskerLeftIso_exchange_cancel_assoc`, `whiskerLeftIso_self_symm_assoc`, `whiskerLeftIso_symm''`, `whiskerLeftIso_symm_self_assoc`, `whiskerLeftIso_whiskerRightIso_exchange_assoc`, `whiskerRightIso_exchange_cancel`, `whiskerRightIso_exchange_cancel_assoc`, `whiskerRightIso_self_symm_assoc`, `whiskerRightIso_symm''`, `whiskerRightIso_symm_self_assoc`; section `CellPaste` (namespace `Cattrace.BraidedMonoidalBicategory`): `Cell.sPaste`, `Cell.sPaste_eval`, `tlIso_eq_tlWhisk`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

/-! `tensorLeftComp_whiskerNatLeft_isModif` is a450e's (part `UnitCarry`, identical statement); it is used below. -/

section RightUnitorMates

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `Swallowtail.runitAssoc X Y : R_{X⊗Y} ⊙ (U_X ⊗ R•_Y) ≅ a_{X,Y,I}` is natural in the strand being unitored: along
`g : Y ⟶ Y'` its instances satisfy the modification axiom from `compNat (runitNat (U_X ⊗ g)) (whiskerNatLeft (𝟙 X)
(runitInvNaturality g))` to `assocNat (𝟙 X) g (𝟙 I)` (the modification axiom of `ρ`, the left tensorator, the unit of `R`;
mirror of `lunitAssocInv_block_isModif`; a450e's `runitAssoc_block_isModif` of `UnitCarry` is the twin along the rest strand). -/
theorem runitAssoc_block_isModif' {Y Y' : B} (g : Y ⟶ Y') (X : B) :
    IsModif (compNat (runitNat (𝟙 X ⊗ₘ g)) (whiskerNatLeft (𝟙 X) (runitInvNaturality g)))
      (assocNat (𝟙 X) g (𝟙 (unitObj B))) (Swallowtail.runitAssoc X Y').hom (Swallowtail.runitAssoc X Y).hom := by
  have h4 := rightTwoUnitor_isModif (𝟙 X) g
  unfold rightTwoUnitorTgtNat rightTwoUnitorSrcNat at h4
  have h6 := tensorLeftComp_whiskerNatLeft_isModif (runitNat g) (runitInvNaturality g) (𝟙 X)
  have h7 := IsModif.map₂ (tensorFun B)
    ((IsModif.id (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm)).prod (runitUnit_isModif g).symm)
  have h8 := IsModif.mapId (tensorFun B) (𝟙 X ×ₘ (g ⊗ₘ 𝟙 (unitObj B)))
  rw [idNat_prod] at h8
  unfold Swallowtail.runitAssoc
  exact (h4.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp (IsModif.rightUnitor (assocNat (𝟙 X) g (𝟙 (unitObj B))))))))

/-- `runitInvTensor X Y : U_X ⊗ R•_Y ≅ R•_{X⊗Y} ⊙ a_{X,Y,I}` is natural in the strand being unitored: along `g : Y ⟶ Y'`
the axiom from `whiskerNatLeft (𝟙 X) (runitInvNaturality g)` to `compNat (runitInvNaturality (U_X ⊗ g)) (assocNat (𝟙 X) g
(𝟙 I))` (the counit of `R` and `runitAssoc_block_isModif'`; mirror of `lunitInvTensor_block_isModif`). -/
theorem runitInvTensor_block_isModif' (X : B) {Y Y' : B} (g : Y ⟶ Y') :
    IsModif (whiskerNatLeft (𝟙 X) (runitInvNaturality g))
      (compNat (runitInvNaturality (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (unitObj B))))
      (runitInvTensor X Y').hom (runitInvTensor X Y).hom := by
  unfold runitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((runitCounit_isModif (𝟙 X ⊗ₘ g)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((runitAssoc_block_isModif' g X).whiskerLeft _)))

/-- The unit `η^R_Y : 𝟙 ≅ R_Y ⊙ R•_Y` read at the identity 1-cell with the box `U_Y ⊗ U_I` on one side (mirror of
`lunitUnit_unitSq_isModif`). -/
theorem runitUnit_unitSq_isModif (Y : B) :
    IsModif (compNat (runitNat (𝟙 Y)) (λ_ (runitInv Y) ≪≫ (ρ_ (runitInv Y)).symm))
      (idNat (𝟙 Y ⊗ₘ 𝟙 (unitObj B)) ≪≫ whiskerLeftIso (𝟙 (Y ⊗ unitObj B)) (tensorIdIso Y (unitObj B)))
      (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y).inv (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y).inv := by
  have h := (runitUnit_isModif (𝟙 Y)).symm
  have e := runitInvNaturality_id_unit Y
  unfold runitInvNaturality at e
  rw [e] at h
  have h' := h.postWhisker (tensorIdIso Y (unitObj B))
  have e₂ : compNat (runitNat (𝟙 Y)) (λ_ (runitInv Y) ≪≫ (ρ_ (runitInv Y)).symm) =
      compNat (runitNat (𝟙 Y)) (unitSwapIso (Iso.refl (𝟙 Y)) (tensorIdIso Y (unitObj B)) (runitInv Y)) ≪≫
        whiskerLeftIso (runit Y ≫ runitInv Y) (tensorIdIso Y (unitObj B)) := by
    rw [compNat_whiskerLeft]
    congr 1
    ext
    simp [unitSwapIso]
  rw [e₂]
  exact h'

/-- `whiskerNatLeft` of a unit square `idNat a ; (𝟙 ◁ φ)`, `φ : a ≅ U_Q`, with `f` on the left (mirror of
`whiskerNatRight_idNat_unit`). -/
theorem whiskerNatLeft_idNat_unit {Q : B} {a : Q ⟶ Q} (φ : a ≅ 𝟙 Q) {X X' : B} (f : X ⟶ X') :
    whiskerNatLeft f (idNat a ≪≫ whiskerLeftIso (𝟙 Q) φ) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) φ)) (𝟙 X' ⊗ₘ 𝟙 Q) ≪≫
        postNat (tensorFun B) (Iso.prod (idNat f) (idNat (𝟙 Q))) := by
  rw [whiskerNatLeft_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  · show (ρ_ f).hom ≫ (λ_ f).inv = 𝟙 f ▷ 𝟙 X' ≫ (ρ_ f).hom ≫ (λ_ f).inv
    simp
  · show ((ρ_ a).hom ≫ (λ_ a).inv) ≫ 𝟙 Q ◁ φ.hom = φ.hom ▷ 𝟙 Q ≫ (ρ_ (𝟙 Q)).hom ≫ (λ_ (𝟙 Q)).inv
    bicategory

/-- `Swallowtail.runitAssoc X Y` is natural in the rest strand `X`: along `f : X ⟶ X'` the axiom from
`compNat (runitNat (f ⊗ U_Y)) (whiskerNatLeft f (l ; r⁻¹ at R•_Y))` to `assocNat f (𝟙 Y) (𝟙 I) ; (𝟙 ◁ tensorIdRight)`
(mirror of `lunitAssocInv_isModif`). -/
theorem runitAssoc_isModif (Y : B) {X X' : B} (f : X ⟶ X') :
    IsModif (compNat (runitNat (f ⊗ₘ 𝟙 Y)) (whiskerNatLeft f (λ_ (runitInv Y) ≪≫ (ρ_ (runitInv Y)).symm)))
      (assocNat f (𝟙 Y) (𝟙 (unitObj B)) ≪≫ whiskerLeftIso (assoc X Y (unitObj B)) (tensorIdRight f Y (unitObj B)))
      (Swallowtail.runitAssoc X' Y).hom (Swallowtail.runitAssoc X Y).hom := by
  have h4 := rightTwoUnitor_isModif f (𝟙 Y)
  unfold rightTwoUnitorTgtNat rightTwoUnitorSrcNat at h4
  have h6 := tensorLeftComp_whiskerNatLeft_isModif (runitNat (𝟙 Y)) (λ_ (runitInv Y) ≪≫ (ρ_ (runitInv Y)).symm) f
  have h7 := IsModif.map₂ (tensorFun B) ((IsModif.id (ρ_ f ≪≫ (λ_ f).symm)).prod (runitUnit_unitSq_isModif Y))
  have h8 := (IsModif.mapId (tensorFun B) (f ×ₘ 𝟙 (Y ⊗ unitObj B))).preWhisker (tensorIdRight f Y (unitObj B))
  rw [idNat_prod] at h8
  unfold tensorIdRight at h8
  have e8 : whiskerNatLeft f (idNat (𝟙 Y ⊗ₘ 𝟙 (unitObj B)) ≪≫
        whiskerLeftIso (𝟙 (Y ⊗ unitObj B)) (tensorIdIso Y (unitObj B))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).mapId (Y, unitObj B))))
          ((tensorFun B).map (𝟙 (X', Y ⊗ unitObj B))) ≪≫
        postNat (tensorFun B) (Iso.prod (idNat f) (idNat (𝟙 (Y ⊗ unitObj B)))) :=
    whiskerNatLeft_idNat_unit ((tensorFun B).mapId (Y, unitObj B)) f
  rw [← e8] at h8
  have h9 := IsModif.rightUnitor (assocNat f (𝟙 Y) (𝟙 (unitObj B)) ≪≫
    whiskerLeftIso (assoc X Y (unitObj B)) (tensorIdRight f Y (unitObj B)))
  rw [compNat_conj_middle] at h9
  unfold Swallowtail.runitAssoc
  exact (h4.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp h9))))

/-- `runitInvTensor X Y` is natural in the rest strand `X`: along `f : X ⟶ X'` the axiom from
`whiskerNatLeft f (l ; r⁻¹ at R•_Y)` to `compNat (runitInvNaturality (f ⊗ U_Y)) (assocNat f (𝟙 Y) (𝟙 I) ; (𝟙 ◁
tensorIdRight))` (mirror of `lunitInvTensor_isModif`). -/
theorem runitInvTensor_isModif (Y : B) {X X' : B} (f : X ⟶ X') :
    IsModif (whiskerNatLeft f (λ_ (runitInv Y) ≪≫ (ρ_ (runitInv Y)).symm))
      (compNat (runitInvNaturality (f ⊗ₘ 𝟙 Y))
        (assocNat f (𝟙 Y) (𝟙 (unitObj B)) ≪≫ whiskerLeftIso (assoc X Y (unitObj B)) (tensorIdRight f Y (unitObj B))))
      (runitInvTensor X' Y).hom (runitInvTensor X Y).hom := by
  unfold runitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((runitCounit_isModif (f ⊗ₘ 𝟙 Y)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((runitAssoc_isModif Y f).whiskerLeft _)))

end RightUnitorMates

section Unnest

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `whiskerNatLeft (𝟙 X) (idNat g)` is `idNat (U_X ⊗ g)` conjugated by the unit constraint `⊗(U, U) ≅ U`
(`IsModif.mapId` of `X ⊗ −`; the generic form of `whiskerNatLeft_idNat`). -/
theorem whiskerNatLeft_idNat_isModif (X : B) {Y Y' : B} (g : Y ⟶ Y') :
    IsModif (whiskerNatLeft (𝟙 X) (idNat g)) (idNat (𝟙 X ⊗ₘ g))
      ((tensorFun B).mapId (X, Y')).hom ((tensorFun B).mapId (X, Y)).hom := by
  have h := IsModif.mapId (tensorLeft X) g
  rw [postNat_tensorLeft] at h
  simp only [tensorLeft_map, tensorLeft_mapId] at h
  exact h

/-- **The associator is compatible with the interchange of an event `g` on the middle strand and an event `S` on the last
strand**: `assocNat (𝟙 X) (𝟙 Y) S` (with the unit constraint) is a modification from `compNat (assocNat (𝟙 X) g (𝟙 Z))
(whiskerNatLeft (𝟙 X) (blockInterchange g S).symm)` to `compNat (blockInterchange (U_X ⊗ g) S).symm (assocNat (𝟙 X) g
(𝟙 W))` (`IsModif.interchange` for `a` at the product square `(idNat U_X, idNat g, (idNat S)⁻¹)`). -/
theorem assocNat_interchange_isModif (X : B) {Y Y' : B} (g : Y ⟶ Y') {Z W : B} (S : Z ⟶ W) :
    IsModif (compNat (assocNat (𝟙 X) g (𝟙 Z)) (whiskerNatLeft (𝟙 X) (blockInterchange g S).symm))
      (compNat (blockInterchange (𝟙 X ⊗ₘ g) S).symm (assocNat (𝟙 X) g (𝟙 W)))
      ((assocNat (𝟙 X) (𝟙 Y') S).symm ≪≫ whiskerRightIso (tensorIdLeft X Y' S) (assoc X Y' W)).hom
      ((assocNat (𝟙 X) (𝟙 Y) S).symm ≪≫ whiskerRightIso (tensorIdLeft X Y S) (assoc X Y W)).hom := by
  have hA := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (idNat (𝟙 X)) (Iso.prod (idNat g) (idNat S).symm) :
      (𝟙 X ×ₘ (g ×ₘ 𝟙 Z)) ≫ (𝟙 X ×ₘ (𝟙 Y' ×ₘ S)) ≅ (𝟙 X ×ₘ (𝟙 Y ×ₘ S)) ≫ (𝟙 X ×ₘ (g ×ₘ 𝟙 W)))
  rw [postNat_assocSource, postNat_assocTarget] at hA
  have eK : postNat (tensorFun B) (Iso.prod (idNat g) (idNat S).symm) = (blockInterchange g S).symm := by
    rw [blockInterchange_eq_postNat, postNat_symm']; rfl
  rw [eK] at hA
  have hH := IsModif.map₂ (tensorFun B) ((whiskerNatLeft_idNat_isModif X g).prod (IsModif.id (idNat S).symm))
  have eH : postNat (tensorFun B) (Iso.prod (idNat (𝟙 X ⊗ₘ g)) (idNat S).symm) =
      (blockInterchange (𝟙 X ⊗ₘ g) S).symm := by
    rw [blockInterchange_eq_postNat, postNat_symm']; rfl
  rw [eH] at hH
  exact IsModif.trans (A := (assocNat (𝟙 X) (𝟙 Y') S).symm) (A' := (assocNat (𝟙 X) (𝟙 Y) S).symm)
    (B := whiskerRightIso (tensorIdLeft X Y' S) (assoc X Y' W)) (B' := whiskerRightIso (tensorIdLeft X Y S) (assoc X Y W))
    (IsModif.symm (θ := assocNat (𝟙 X) (𝟙 Y') S) (θ' := assocNat (𝟙 X) (𝟙 Y) S) hA)
    (hH.whiskerRight (assocNat (𝟙 X) g (𝟙 W)))

/-- `topInsertUnnest X Y S` with its four constituents composed by `≪≫` (the left tensorator, the mate `runitInvTensor`,
the associator, the naturality of `a` at `(U, U, S)` with the unit constraint). -/
def topInsertUnnest' (X Y : B) {W : B} (S : unitObj B ⟶ W) :
    𝟙 X ⊗ₘ (runitInv Y ≫ (𝟙 Y ⊗ₘ S)) ≅ runitInv (X ⊗ Y) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ S) ≫ assoc X Y W) :=
  (tensorLeftComp X (runitInv Y) (𝟙 Y ⊗ₘ S)).symm ≪≫
    whiskerRightIso (runitInvTensor X Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ S)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (X ⊗ Y))
      ((assocNat (𝟙 X) (𝟙 Y) S).symm ≪≫ whiskerRightIso (tensorIdLeft X Y S) (assoc X Y W))

theorem topInsertUnnest_eq (X Y : B) {W : B} (S : unitObj B ⟶ W) :
    topInsertUnnest X Y S = topInsertUnnest' X Y S := by
  ext
  simp only [topInsertUnnest, topInsertUnnest', bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Category.comp_id, Category.assoc]
  bicategory

/-- **The un-nesting of a right insertion is a modification**: along an event `g : Y ⟶ Y'` on the nested strand, the carry
`srcBottomPastR S g` of the right insertion of `S` across `g`, under `U_X ⊗ −`, is carried by `topInsertUnnest' X Y S`
to the carry across `U_X ⊗ g` of the un-nested insertion followed by the naturality of the re-nesting `a`. -/
theorem topInsertUnnest_isModif (X : B) {Y Y' : B} (g : Y ⟶ Y') {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (whiskerNatLeft (𝟙 X) (srcBottomPastR S g))
      (compNat (runitInvNaturality (𝟙 X ⊗ₘ g))
        (compNat (blockInterchange (𝟙 X ⊗ₘ g) S).symm (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂)))))
      (topInsertUnnest' X Y' S).hom (topInsertUnnest' X Y S).hom := by
  unfold srcBottomPastR topInsertUnnest'
  exact ((tensorLeftComp_whiskerNatLeft_isModif (runitInvNaturality g) (blockInterchange g S).symm (𝟙 X)).symm).comp
    (((runitInvTensor_block_isModif' X g).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((assocNat_interchange_isModif X g S).whiskerLeft _)))

end Unnest

section RightInsertionInterchange

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

omit [MonoidalBicategory B] in
/-- A modification between two squares, read as an equation between the inverted squares conjugated by its cells. -/
theorem IsModif.symm_iso_eq {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    whiskerRightIso θ' y ≪≫ n'.symm = n.symm ≪≫ whiskerLeftIso x θ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [← cancel_mono n'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h.eq, Iso.inv_hom_id_assoc]

omit [MonoidalBicategory B] in
/-- A square written as the conjugate of another is a modification by the conjugating cells. -/
theorem IsModif.of_conj_eq {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} (A : s' ≅ s) (A' : t' ≅ t)
    (e : n = whiskerLeftIso x A.symm ≪≫ n' ≪≫ whiskerRightIso A' y) : IsModif n n' A.inv A'.inv := by
  unfold IsModif
  rw [e]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    hom_inv_whiskerRight, Category.comp_id]

/-- The inverse of the interchange is `whiskerNatLeft` of the unit square `l ; r⁻¹`. -/
theorem blockInterchange_symm_eq_whiskerNatLeft {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).symm = whiskerNatLeft f (λ_ g ≪≫ (ρ_ g).symm) := by
  rw [blockInterchange_eq_postNat, postNat_symm']; rfl

/-- `whiskerNatRight (idNat f) (𝟙 Y)` is `idNat (f ⊗ U_Y)` conjugated by the unit constraint (`IsModif.mapId` of `− ⊗ Y`). -/
theorem whiskerNatRight_idNat_isModif {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (whiskerNatRight (idNat f) (𝟙 Y)) (idNat (f ⊗ₘ 𝟙 Y))
      ((tensorFun B).mapId (X', Y)).hom ((tensorFun B).mapId (X, Y)).hom := by
  have h := IsModif.mapId (tensorRight Y) f
  rw [postNat_tensorRight] at h
  simp only [tensorRight_map, tensorRight_mapId] at h
  exact h

/-- **The associator is compatible with the interchange of an event `f` on the first strand and an event `S` on the last
strand** (the twin of `assocNat_interchange_isModif`, the unit constraints `tensorIdRight` on the `f`-side). -/
theorem assocNat_interchange_isModif' {X X' : B} (f : X ⟶ X') (Y : B) {Z W : B} (S : Z ⟶ W) :
    IsModif (compNat (assocNat f (𝟙 Y) (𝟙 Z) ≪≫ whiskerLeftIso (assoc X Y Z) (tensorIdRight f Y Z))
        (blockInterchange f (𝟙 Y ⊗ₘ S)).symm)
      (compNat (blockInterchange (f ⊗ₘ 𝟙 Y) S).symm
        (assocNat f (𝟙 Y) (𝟙 W) ≪≫ whiskerLeftIso (assoc X Y W) (tensorIdRight f Y W)))
      ((assocNat (𝟙 X') (𝟙 Y) S).symm ≪≫ whiskerRightIso (tensorIdLeft X' Y S) (assoc X' Y W)).hom
      ((assocNat (𝟙 X) (𝟙 Y) S).symm ≪≫ whiskerRightIso (tensorIdLeft X Y S) (assoc X Y W)).hom := by
  have eK : postNat (tensorFun B) (Iso.prod (idNat (𝟙 Y)) (idNat S).symm) =
      (whiskerNatLeft (𝟙 Y) (idNat S)).symm := by
    rw [whiskerNatLeft_eq_postNat, postNat_symm']
    congr 1
    ext <;> simp only [Iso.prod_hom, Iso.prod_inv, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Bicategory.unitors_equal, Bicategory.unitors_inv_equal]
  have hA : IsModif
      (compNat (postNat (tensorFun B)
          (Iso.prod (postNat (tensorFun B) (Iso.prod (idNat f) (idNat (𝟙 Y)))) (idNat S).symm))
        (assocNat f (𝟙 Y) (𝟙 W)))
      (compNat (assocNat f (𝟙 Y) (𝟙 Z))
        (postNat (tensorFun B) (Iso.prod (idNat f) (whiskerNatLeft (𝟙 Y) (idNat S)).symm)))
      (assocNat (𝟙 X') (𝟙 Y) S).hom (assocNat (𝟙 X) (𝟙 Y) S).hom := by
    have h := IsModif.interchange (assocEquiv B).hom
      (Iso.prod (idNat f) (Iso.prod (idNat (𝟙 Y)) (idNat S).symm) :
        (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) ≫ (𝟙 X' ×ₘ (𝟙 Y ×ₘ S)) ≅ (𝟙 X ×ₘ (𝟙 Y ×ₘ S)) ≫ (f ×ₘ (𝟙 Y ×ₘ 𝟙 W)))
    rw [postNat_assocSource, postNat_assocTarget, eK] at h
    exact h
  have eT := IsModif.symm_iso_eq (θ := tensorIdRight f Y W) (θ' := tensorIdRight f Y Z) (tensorIdRight_isModif f Y S)
  have eT' : whiskerRightIso (tensorIdRight f Y Z) (𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ S)) ≪≫ (blockInterchange f (𝟙 Y ⊗ₘ S)).symm =
      postNat (tensorFun B) (Iso.prod (idNat f) (whiskerNatLeft (𝟙 Y) (idNat S)).symm) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ S)) (tensorIdRight f Y W) := by
    rw [postNat_symm'] at eT
    exact eT
  have hH := IsModif.map₂ (tensorFun B) ((whiskerNatRight_idNat_isModif f Y).prod (IsModif.id (idNat S).symm))
  have eH : postNat (tensorFun B) (Iso.prod (idNat (f ⊗ₘ 𝟙 Y)) (idNat S).symm) =
      (blockInterchange (f ⊗ₘ 𝟙 Y) S).symm := by
    rw [blockInterchange_eq_postNat, postNat_symm']; rfl
  rw [eH] at hH
  have h2 := (IsModif.symm (θ := assocNat (𝟙 X') (𝟙 Y) S) (θ' := assocNat (𝟙 X) (𝟙 Y) S) hA).postWhisker
    (tensorIdRight f Y W)
  rw [← compNat_conj_last, ← compNat_conj_last, ← eT', ← compNat_conj_middle] at h2
  exact IsModif.trans (A := (assocNat (𝟙 X') (𝟙 Y) S).symm) (A' := (assocNat (𝟙 X) (𝟙 Y) S).symm)
    (B := whiskerRightIso (tensorIdLeft X' Y S) (assoc X' Y W)) (B' := whiskerRightIso (tensorIdLeft X Y S) (assoc X Y W))
    h2 (hH.whiskerRight (assocNat f (𝟙 Y) (𝟙 W) ≪≫ whiskerLeftIso (assoc X Y W) (tensorIdRight f Y W)))

/-- **The interchange of an event `f` with a nested right insertion is the right-insertion carry across `f ⊗ U_Y`,
un-nested**: `(blockInterchange f (R•_Y ⊙ (U_Y ⊗ S)))⁻¹` is carried by `topInsertUnnest'` to `compNat (runitInvNaturality
(f ⊗ U_Y)) (compNat (blockInterchange (f ⊗ U_Y) S)⁻¹ (assocNat f (𝟙 Y) (𝟙 _) ; tensorIdRight))` (the interchange split along
the two letters of the insertion, `runitInvTensor_isModif`, `assocNat_interchange_isModif'`). -/
theorem blockInterchange_rightIns_isModif {X X' : B} (f : X ⟶ X') (Y : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (blockInterchange f (runitInv Y ≫ (𝟙 Y ⊗ₘ S))).symm
      (compNat (runitInvNaturality (f ⊗ₘ 𝟙 Y))
        (compNat (blockInterchange (f ⊗ₘ 𝟙 Y) S).symm
          (assocNat f (𝟙 Y) (𝟙 (z₁ ⊗ z₂)) ≪≫ whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tensorIdRight f Y (z₁ ⊗ z₂)))))
      (topInsertUnnest' X' Y S).hom (topInsertUnnest' X Y S).hom := by
  have e1 : (blockInterchange f (runitInv Y ≫ (𝟙 Y ⊗ₘ S))).symm =
      whiskerLeftIso (f ⊗ₘ 𝟙 Y) (tensorLeftComp X' (runitInv Y) (𝟙 Y ⊗ₘ S)).symm ≪≫
        compNat (whiskerNatLeft f (λ_ (runitInv Y) ≪≫ (ρ_ (runitInv Y)).symm)) (blockInterchange f (𝟙 Y ⊗ₘ S)).symm ≪≫
        whiskerRightIso (tensorLeftComp X (runitInv Y) (𝟙 Y ⊗ₘ S)) (f ⊗ₘ 𝟙 (Y ⊗ (z₁ ⊗ z₂))) := by
    rw [← blockInterchange_symm_eq_whiskerNatLeft, blockInterchange_comp_right]
    ext
    simp only [compNat, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  unfold topInsertUnnest'
  exact (IsModif.of_conj_eq _ _ e1).comp
    (((runitInvTensor_isModif Y f).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((assocNat_interchange_isModif' f Y S).whiskerLeft _)))

end RightInsertionInterchange

section HexConj

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

omit [MonoidalBicategory B] in
/-- The converse of `IsModif.of_conj_eq`: a modification between squares writes the first as a conjugate of the second. -/
theorem IsModif.conj_eq {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    n = whiskerLeftIso x θ ≪≫ n' ≪≫ whiskerRightIso θ'.symm y := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← cancel_mono (θ'.hom ▷ y)]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id, h.eq]

omit [MonoidalBicategory B] in
/-- A conjugation by `ε` on the way out, undone. -/
theorem trans_whiskerLeftIso_symm {P Q R : B} {f : P ⟶ R} {g : P ⟶ Q} {a a' : Q ⟶ R} (X : f ≅ g ≫ a) (ε : a ≅ a') :
    (X ≪≫ whiskerLeftIso g ε) ≪≫ whiskerLeftIso g ε.symm = X := by
  ext; simp

omit [MonoidalBicategory B] in
/-- `IsModif.conj_eq` solved for the second square. -/
theorem IsModif.conj_eq' {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    whiskerLeftIso x θ.symm ≪≫ n ≪≫ whiskerRightIso θ' y = n' := by
  rw [IsModif.conj_eq h]
  ext
  simp

omit [MonoidalBicategory B] in
/-- A square conjugated on its two varying sides is a modification by the conjugating cells. -/
theorem IsModif.of_conj {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s₀ : Q ⟶ R} {t t₀ : P ⟶ S}
    (ε : s₀ ≅ s) (ε' : t₀ ≅ t) (n : x ≫ s ≅ t ≫ y) :
    IsModif (whiskerLeftIso x ε ≪≫ n ≪≫ whiskerRightIso ε'.symm y) n ε.hom ε'.hom := by
  unfold IsModif
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    inv_hom_whiskerRight, Category.comp_id]

omit [MonoidalBicategory B] in
/-- A letter hexagon with the carried event conjugated on the `g`-level only (`a₁'`, `a₂'` by `ε₁'`, `ε₂'`): the swaps
and the far square change, the near square does not. -/
theorem hex_conj_events_g {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' a₀₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' a₀₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'} (ε₁' : a₀₁' ≅ a₁') (ε₂' : a₀₂' ≅ a₂')
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso (I₁ ≪≫ whiskerLeftIso b₁ ε₁'.symm).symm wfg ≪≫ squarePaste σ τ' =
      squarePaste τ (whiskerRightIso ε₁' wfg ≪≫ σ' ≪≫ whiskerLeftIso wg ε₂'.symm) ≪≫
        whiskerLeftIso w (I₂ ≪≫ whiskerLeftIso b₂ ε₂'.symm).symm := by
  rw [squarePaste_whiskerRight_second, squarePaste_whiskerLeft_second]
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hh
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, hh]
  rw [← whiskerLeft_comp_assoc w (b₂ ◁ ε₂'.inv) (b₂ ◁ ε₂'.hom), whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]

/-- `whiskerNatRight` of a square conjugated on its `a`-edges by `ε`, `ε'`: the conjugations tensor with `U`. -/
theorem whiskerNatRight_conj_edges {X X' Y Y' : B} {x x₀ : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y y₀ : Y ⟶ Y'}
    (ε : x₀ ≅ x) (n : x ≫ s' ≅ s ≫ y) (ε' : y₀ ≅ y) {D D' : B} (k : D ⟶ D') :
    whiskerNatRight (whiskerRightIso ε s' ≪≫ n ≪≫ whiskerLeftIso s ε'.symm) k =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ε (Iso.refl k))) (s' ⊗ₘ 𝟙 D') ≪≫
        whiskerNatRight n k ≪≫
        whiskerLeftIso (s ⊗ₘ 𝟙 D) ((tensorFun B).map₂Iso (Iso.prod ε'.symm (Iso.refl k))) := by
  have e : Iso.prod (whiskerRightIso ε s' ≪≫ n ≪≫ whiskerLeftIso s ε'.symm) (ρ_ k ≪≫ (λ_ k).symm) =
      whiskerRightIso (Iso.prod ε (Iso.refl k)) (s' ×ₘ 𝟙 D') ≪≫
        (Iso.prod n (ρ_ k ≪≫ (λ_ k).symm) ≪≫ whiskerLeftIso (s ×ₘ 𝟙 D) (Iso.prod ε'.symm (Iso.refl k))) := by
    ext <;> simp
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, e, ← postNat_whiskerRight, ← postNat_whiskerLeft]

end HexConj

section BraidConj

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The pseudonaturality of the braiding is natural in the first 1-cell: along `ε : f ≅ f₁`. -/
theorem braidNat_conj_fst {X X' Y Y' : B} {f f₁ : X ⟶ X'} (ε : f ≅ f₁) (g : Y ⟶ Y') :
    BraidedMonoidalBicategory.braidNat f g =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ε (Iso.refl g))) (BraidedMonoidalBicategory.braid X' Y') ≪≫
        BraidedMonoidalBicategory.braidNat f₁ g ≪≫
        whiskerLeftIso (BraidedMonoidalBicategory.braid X Y) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) ε)).symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [reassoc_of% (BraidedMonoidalBicategory.braidNat_natural ε.hom (𝟙 g)), ← whiskerLeft_comp,
    ← PrelaxFunctor.map₂_comp]
  simp
  rw [show (𝟙 g ×ₘ 𝟙 f) = 𝟙 (g ×ₘ f) from rfl, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

end BraidConj

section AssocConj

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The naturality square of `a` is natural in its third 1-cell: along `ε : h ≅ h₁`. -/
theorem assocNat_conj_thd {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h₁ : Z ⟶ Z'} (ε : h ≅ h₁) :
    assocNat f g h =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ⊗ₘ g)) ε)) (assoc X' Y' Z') ≪≫
        assocNat f g h₁ ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) ε)))).symm := by
  have e := assocNat_natural (𝟙 f) (𝟙 g) ε.hom
  rw [show (𝟙 f ×ₘ 𝟙 g) = 𝟙 (f ×ₘ g) from rfl, PrelaxFunctor.map₂_id] at e
  have e' : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ⊗ₘ g)) ε)).hom ▷ assoc X' Y' Z' ≫ (assocNat f g h₁).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) ε)))).hom := e
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [reassoc_of% e', whiskerLeft_hom_inv, Category.comp_id]

end AssocConj

section HexExtend

variable {B : Type u} [Bicategory.{w, v} B]

/-- The trivial letter hexagon: the letter `𝟙` on the base words against letters `n`, `n'` on the `g`-side, the carried event's
square `ν` across them; its second swap is `compNat I₂ ν`. -/
theorem hex_id_letter {X₂ X₂f X₂g X₂fg X₃g X₃fg : B} {n : X₂g ⟶ X₃g} {n' : X₂fg ⟶ X₃fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg} {a₃' : X₃g ⟶ X₃fg}
    (I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂') (ν : a₂' ≫ n' ≅ n ≫ a₃') :
    whiskerRightIso I₂.symm n' ≪≫ squarePaste (idNat a₂) (λ_ (b₂' ≫ n')).symm =
      squarePaste (λ_ (b₂ ≫ n)).symm ν ≪≫ whiskerLeftIso (𝟙 X₂) (compNat I₂ ν).symm := by
  ext
  rw [← cancel_epi (squarePaste (λ_ (b₂ ≫ n)).symm ν).inv]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste, compNat, idNat, Category.assoc]
  bicategory

/-- A square pasted with the trivial square of `𝟙` and conjugated by the right unitors is itself. -/
theorem compNat_idNat_conj {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) :
    whiskerLeftIso x (ρ_ s).symm ≪≫
        ((α_ x s (𝟙 R)).symm ≪≫ whiskerRightIso n (𝟙 R) ≪≫ α_ t y (𝟙 R) ≪≫ whiskerLeftIso t (idNat y) ≪≫
          (α_ t (𝟙 S) y).symm) ≪≫ whiskerRightIso (ρ_ t) y = n := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, idNat, Category.assoc]
  bicategory

/-- A square pasted with the left-unitor square of a letter `m` is the square whiskered by `m`. -/
theorem compNat_lunitInv_conj {P Q R S T : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y)
    (m : R ⟶ T) :
    whiskerLeftIso x (Iso.refl (s ≫ m)).symm ≪≫
        ((α_ x s m).symm ≪≫ whiskerRightIso n m ≪≫ α_ t y m ≪≫ whiskerLeftIso t (λ_ (y ≫ m)).symm ≪≫
          (α_ t (𝟙 S) (y ≫ m)).symm) ≪≫ whiskerRightIso (ρ_ t) (y ≫ m) =
      (α_ x s m).symm ≪≫ whiskerRightIso n m ≪≫ α_ t y m := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_symm, Iso.refl_hom,
    Category.assoc]
  bicategory

/-- `compNat` conjugated by identities is itself. -/
theorem compNat_refl_conj {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    whiskerLeftIso x (Iso.refl (s₁ ≫ s₂)).symm ≪≫
        ((α_ x s₁ s₂).symm ≪≫ whiskerRightIso n₁ s₂ ≪≫ α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ n₂ ≪≫ (α_ t₁ t₂ y).symm) ≪≫
        whiskerRightIso (Iso.refl (t₁ ≫ t₂)) y = compNat n₁ n₂ := by
  ext
  simp [compNat]

/-- **A letter hexagon extended by letters on the `g`-side only**: letters `n`, `n'` appended to `wg`, `wfg` (none to `w`,
`wf`) with the carried event's square `ν` across them; the far square and the second swap absorb `ν`
(`squarePaste_hcomp_conj` with the trivial letter hexagon, the unitors removed). -/
theorem hex_extend_g {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg X₃g X₃fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg} {n : X₂g ⟶ X₃g} {n' : X₂fg ⟶ X₃fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg} {a₃' : X₃g ⟶ X₃fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'} (ν : a₂' ≫ n' ≅ n ≫ a₃')
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso I₁.symm (wfg ≫ n') ≪≫
        squarePaste σ ((α_ b₁' wfg n').symm ≪≫ whiskerRightIso τ' n' ≪≫ α_ wf b₂' n') =
      squarePaste ((α_ b₁ wg n).symm ≪≫ whiskerRightIso τ n ≪≫ α_ w b₂ n) (compNat σ' ν) ≪≫
        whiskerLeftIso w (compNat I₂ ν).symm := by
  have hp := squarePaste_hcomp_conj σ σ' τ τ' (idNat a₂) ν (λ_ (b₂ ≫ n)).symm (λ_ (b₂' ≫ n')).symm I₁ I₂
    (compNat I₂ ν) h (hex_id_letter I₂ ν)
  have hc := hex_conj_letters (ρ_ w) (ρ_ wf) (Iso.refl (wg ≫ n)) (Iso.refl (wfg ≫ n')) hp
  rw [compNat_idNat_conj, compNat_lunitInv_conj, compNat_lunitInv_conj, compNat_refl_conj] at hc
  exact hc

end HexExtend

section HexShift

variable {B : Type u} [Bicategory.{w, v} B]

/-- The first swap of a letter hexagon transported across letters `m`, `m'` prepended on the `g`-side: `I₀` at the earlier
position, pasted with the carried event's square `μ` across the letters and the factorizations `θ`, `θ'` of the b-edges. -/
abbrev swapTransport {X₁ X₁f Y₀g Y₀fg X₁g X₁fg : B} {a₁ : X₁ ⟶ X₁f} {b₀ : X₁ ⟶ Y₀g} {b₀' : X₁f ⟶ Y₀fg}
    {a₀' : Y₀g ⟶ Y₀fg} {m : Y₀g ⟶ X₁g} {m' : Y₀fg ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg} {a₁' : X₁g ⟶ X₁fg}
    (θ : b₀ ≫ m ≅ b₁) (θ' : b₀' ≫ m' ≅ b₁') (μ : a₀' ≫ m' ≅ m ≫ a₁') (I₀ : a₁ ≫ b₀' ≅ b₀ ≫ a₀') :
    a₁ ≫ b₁' ≅ b₁ ≫ a₁' :=
  whiskerLeftIso a₁ θ'.symm ≪≫ compNat I₀ μ ≪≫ whiskerRightIso θ a₁'

/-- The trivial letter hexagon for prepended letters: the letter `𝟙` on the base words against `m`, `m'` on the `g`-side,
with the b-edges factored by `θ`, `θ'`; its second swap is the transported first one. -/
theorem hex_id_letter' {X₁ X₁f Y₀g Y₀fg X₁g X₁fg : B} {a₁ : X₁ ⟶ X₁f} {b₀ : X₁ ⟶ Y₀g} {b₀' : X₁f ⟶ Y₀fg}
    {a₀' : Y₀g ⟶ Y₀fg} {m : Y₀g ⟶ X₁g} {m' : Y₀fg ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg} {a₁' : X₁g ⟶ X₁fg}
    (θ : b₀ ≫ m ≅ b₁) (θ' : b₀' ≫ m' ≅ b₁') (μ : a₀' ≫ m' ≅ m ≫ a₁') (I₀ : a₁ ≫ b₀' ≅ b₀ ≫ a₀') :
    whiskerRightIso I₀.symm m' ≪≫ squarePaste (idNat a₁) (θ' ≪≫ (λ_ b₁').symm) =
      squarePaste (θ ≪≫ (λ_ b₁).symm) μ ≪≫ whiskerLeftIso (𝟙 X₁) (swapTransport θ θ' μ I₀).symm := by
  ext
  rw [← cancel_epi (squarePaste (θ ≪≫ (λ_ b₁).symm) μ).inv]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste, compNat, idNat, Category.assoc]
  bicategory

/-- The trivial square of `𝟙` pasted before a square and conjugated by the left unitors is the square. -/
theorem compNat_idNat_conj' {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) :
    whiskerLeftIso x (λ_ s).symm ≪≫
        ((α_ x (𝟙 Q) s).symm ≪≫ whiskerRightIso (idNat x) s ≪≫ α_ (𝟙 P) x s ≪≫ whiskerLeftIso (𝟙 P) n ≪≫
          (α_ (𝟙 P) t y).symm) ≪≫ whiskerRightIso (λ_ t) y = n := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, idNat, Category.assoc]
  bicategory

/-- A factorization square `θ ; l⁻¹` pasted before a square, conjugated by the unitors, is the square with the
factorization whiskered in. -/
theorem compNat_factor_conj {P Q R S W : B} {u : P ⟶ W} {m : W ⟶ Q} {v : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R}
    (θ : u ≫ m ≅ v) (n : v ≫ s ≅ t ≫ y) :
    whiskerLeftIso u (Iso.refl (m ≫ s)).symm ≪≫
        ((α_ u m s).symm ≪≫ whiskerRightIso (θ ≪≫ (λ_ v).symm) s ≪≫ α_ (𝟙 P) v s ≪≫ whiskerLeftIso (𝟙 P) n ≪≫
          (α_ (𝟙 P) t y).symm) ≪≫ whiskerRightIso (λ_ t) y =
      (α_ u m s).symm ≪≫ whiskerRightIso θ s ≪≫ n := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_symm, Iso.refl_hom,
    Category.assoc]
  bicategory

/-- **A letter hexagon with letters prepended on the `g`-side**: letters `m`, `m'` before `wg`, `wfg` (none before `w`,
`wf`), the b-edges before them factored by `θ`, `θ'`, the carried event's square `μ` across them; the first swap is
replaced by `I₀`, of which the old one is the transport (`squarePaste_hcomp_conj` with `hex_id_letter'`). -/
theorem hex_shift_b {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg Y₀g Y₀fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg} {m : Y₀g ⟶ X₁g} {m' : Y₀fg ⟶ X₁fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg} {a₀' : Y₀g ⟶ Y₀fg}
    {b₀ : X₁ ⟶ Y₀g} {b₀' : X₁f ⟶ Y₀fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (θ : b₀ ≫ m ≅ b₁) (θ' : b₀' ≫ m' ≅ b₁') (μ : a₀' ≫ m' ≅ m ≫ a₁') (I₀ : a₁ ≫ b₀' ≅ b₀ ≫ a₀')
    (h : whiskerRightIso (swapTransport θ θ' μ I₀).symm wfg ≪≫ squarePaste σ τ' =
      squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso I₀.symm (m' ≫ wfg) ≪≫
        squarePaste σ ((α_ b₀' m' wfg).symm ≪≫ whiskerRightIso θ' wfg ≪≫ τ') =
      squarePaste ((α_ b₀ m wg).symm ≪≫ whiskerRightIso θ wg ≪≫ τ) (compNat μ σ') ≪≫
        whiskerLeftIso w I₂.symm := by
  have hp := squarePaste_hcomp_conj (idNat a₁) μ (θ ≪≫ (λ_ b₁).symm) (θ' ≪≫ (λ_ b₁').symm) σ σ' τ τ' I₀
    (swapTransport θ θ' μ I₀) I₂ (hex_id_letter' θ θ' μ I₀) h
  have hc := hex_conj_letters (λ_ w) (λ_ wf) (Iso.refl (m ≫ wg)) (Iso.refl (m' ≫ wfg)) hp
  rw [compNat_idNat_conj', compNat_factor_conj, compNat_factor_conj, compNat_refl_conj] at hc
  exact hc

/-- **The transport across an inverse letter undoes the pasting with the letter**: for a letter `n` with inverse `n⁻` and unit
`η : 𝟙 ≅ n ⊙ n⁻` whose carried squares `ν` (across `n`), `μ` (across `n⁻`) paste to the trivial square by the units
(`hη`, as `assocUnit_isModif`), the swap `compNat I ν` transported back across `n⁻` is `I`. -/
theorem swapTransport_compNat_unit {X₁ X₁f X₁g X₁fg Y₁g Y₁fg : B} {a₁ : X₁ ⟶ X₁f} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₁' : X₁g ⟶ X₁fg} {a₂' : Y₁g ⟶ Y₁fg} {n : X₁g ⟶ Y₁g} {nI : Y₁g ⟶ X₁g} {n' : X₁fg ⟶ Y₁fg} {nI' : Y₁fg ⟶ X₁fg}
    (η : 𝟙 X₁g ≅ n ≫ nI) (η' : 𝟙 X₁fg ≅ n' ≫ nI') (ν : a₁' ≫ n' ≅ n ≫ a₂') (μ : a₂' ≫ nI' ≅ nI ≫ a₁')
    (hη : IsModif (idNat a₁') (compNat ν μ) η'.hom η.hom) (I : a₁ ≫ b₁' ≅ b₁ ≫ a₁') :
    swapTransport (α_ b₁ n nI ≪≫ whiskerLeftIso b₁ η.symm ≪≫ ρ_ b₁)
      (α_ b₁' n' nI' ≪≫ whiskerLeftIso b₁' η'.symm ≪≫ ρ_ b₁') μ (compNat I ν) = I := by
  have h := ((IsModif.rightUnitor_inv I).comp (hη.whiskerLeft I)).comp (IsModif.associator_inv I ν μ)
  have e := IsModif.conj_eq (θ := (α_ b₁' n' nI' ≪≫ whiskerLeftIso b₁' η'.symm ≪≫ ρ_ b₁').symm)
    (θ' := (α_ b₁ n nI ≪≫ whiskerLeftIso b₁ η.symm ≪≫ ρ_ b₁).symm) h
  rw [Iso.symm_symm_eq] at e
  exact e.symm

end HexShift


/-! ### Modifications composed and passed through `compNat`; the regroup hexagon and the un-nesting levels -/

section ModifCompose

variable {B : Type u} [Bicategory.{w, v} B]

/-- The modification axiom read backwards: the inverse components are a modification from `n'` to `n`. -/
theorem IsModif.symm_iso {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    IsModif n' n θ.inv θ'.inv :=
  IsModif.of_conj_eq θ θ' (IsModif.conj_eq' h).symm

/-- Modifications compose. -/
theorem IsModif.trans' {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' s'' : Q ⟶ R} {t t' t'' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {n'' : x ≫ s'' ≅ t'' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    {φ : s' ⟶ s''} {φ' : t' ⟶ t''} (h₁ : IsModif n n' θ θ') (h₂ : IsModif n' n'' φ φ') :
    IsModif n n'' (θ ≫ φ) (θ' ≫ φ') := by
  unfold IsModif at *
  rw [whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, comp_whiskerRight]

/-- A modification of the first square of a `compNat` is a modification of the pasting. -/
theorem IsModif.compNat_left {P Q R S T U : B} {x : P ⟶ Q} {s₁ s₁' : Q ⟶ R} {s₂ : R ⟶ S} {t₁ t₁' : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₁' : x ≫ s₁' ≅ t₁' ≫ y₁}
    {θ : s₁ ⟶ s₁'} {θ' : t₁ ⟶ t₁'} (h : IsModif n₁ n₁' θ θ') (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    IsModif (compNat n₁ n₂) (compNat n₁' n₂) (θ ▷ s₂) (θ' ▷ t₂) := by
  unfold IsModif at *
  simp only [compNat_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- A modification of the second square of a `compNat` is a modification of the pasting. -/
theorem IsModif.compNat_right {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ s₂' : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ t₂' : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y}
    {n₂' : y₁ ≫ s₂' ≅ t₂' ≫ y} {θ : s₂ ⟶ s₂'} {θ' : t₂ ⟶ t₂'} (h : IsModif n₂ n₂' θ θ') :
    IsModif (compNat n₁ n₂) (compNat n₁ n₂') (s₁ ◁ θ) (t₁ ◁ θ') := by
  unfold IsModif at *
  simp only [compNat_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- Re-associating a triple pasting is a modification (`compNat_assoc'`). -/
theorem IsModif.compNat_reassoc_inv {P Q R S T U V W : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {s₃ : S ⟶ T}
    {t₁ : P ⟶ U} {y₁ : U ⟶ R} {t₂ : U ⟶ V} {y₂ : V ⟶ S} {t₃ : V ⟶ W} {y : W ⟶ T} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁)
    (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y) :
    IsModif (compNat n₁ (compNat n₂ n₃)) (compNat (compNat n₁ n₂) n₃) (α_ s₁ s₂ s₃).inv (α_ t₁ t₂ t₃).inv :=
  IsModif.of_conj_eq (α_ _ _ _) (α_ _ _ _) (compNat_assoc' n₁ n₂ n₃)

/-- Re-associating a triple pasting is a modification (`compNat_assoc`). -/
theorem IsModif.compNat_reassoc {P Q R S T U V W : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {s₃ : S ⟶ T}
    {t₁ : P ⟶ U} {y₁ : U ⟶ R} {t₂ : U ⟶ V} {y₂ : V ⟶ S} {t₃ : V ⟶ W} {y : W ⟶ T} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁)
    (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y) :
    IsModif (compNat (compNat n₁ n₂) n₃) (compNat n₁ (compNat n₂ n₃)) (α_ s₁ s₂ s₃).hom (α_ t₁ t₂ t₃).hom :=
  IsModif.of_conj_eq (α_ _ _ _).symm (α_ _ _ _).symm (by rw [Iso.symm_symm_eq]; exact compNat_assoc n₁ n₂ n₃)

end ModifCompose

section RegroupHex

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `srcRegroup_hex'` with the swap written as the interchange `blockInterchange (srcAt S r) t` and the slot event as
the naturality of the re-nesting (`slotKappa`), the identity fix absorbed (`IsModif.letter_hex'` on
`srcRegroup_isModif_rest`). -/
theorem srcRegroup_hex_bi {z₁ z₂ Y Y' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) (t : Y ⟶ Y') :
    whiskerRightIso (blockInterchange (srcAt S r) t) (srcNest z₁ z₂ r Y') ≪≫
        squarePaste ((srcRegroup S r Y).symm ≪≫ (λ_ _).symm)
          (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))) =
      squarePaste (idNat (𝟙 r ⊗ₘ t)) ((srcRegroup S r Y').symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (r ⊗ Y)) (srcBottomPast S (𝟙 r ⊗ₘ t)) := by
  have h := srcRegroup_isModif_rest S r t
  rw [← Iso.symm_symm_eq (blockInterchange (srcAt S r) t)] at h
  have h' := IsModif.letter_hex' (srcRegroup S r Y) (srcRegroup S r Y') h
  rwa [Iso.symm_symm_eq] at h'

/-- The interchange of `f` with a split event `g ≅ g₁ ⊙ g₂` is the transport of the pasting of the two interchanges
(`blockInterchange_split` in the `swapTransport` form of `hex_shift_b`). -/
theorem swapTransport_blockInterchange_split {X X' Y Y' Y'' : B} (f : X ⟶ X') {g : Y ⟶ Y''} {g₁ : Y ⟶ Y'}
    {g₂ : Y' ⟶ Y''} (h : g ≅ g₁ ≫ g₂) :
    swapTransport (tlComp₁₂ X h).symm (tlComp₁₂ X' h).symm (blockInterchange f g₂).symm
      (blockInterchange f g₁).symm = (blockInterchange f g).symm := by
  have hs := blockInterchange_split f h
  rw [swapTransport, show compNat (blockInterchange f g₁).symm (blockInterchange f g₂).symm =
      (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).symm by
    rw [squarePaste_eq_compNat_symm, Iso.symm_symm_eq]]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv]
  rw [← cancel_epi (blockInterchange f g).hom, Iso.hom_inv_id, ← Category.assoc, ← hs]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight]

/-- The interchange of `f` with the right insertion nested in `X ⊗ −`, conjugated by the un-nesting of the insertion
on both sides, is the carry of `f ⊗ U_Y` past the top-level right insertion followed by the naturality of the nest
letter (`blockInterchange_rightIns_isModif` in conjugation form). -/
theorem blockInterchange_rightIns_conj {X X' Y z₁ z₂ : B} (f : X ⟶ X') (S : unitObj B ⟶ z₁ ⊗ z₂) :
    whiskerLeftIso (f ⊗ₘ 𝟙 Y) (α_ _ _ _ ≪≫ (topInsertUnnest' X' Y S).symm) ≪≫
        (blockInterchange f (runitInv Y ≫ (𝟙 Y ⊗ₘ S))).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' X Y S).symm).symm (f ⊗ₘ 𝟙 (Y ⊗ (z₁ ⊗ z₂))) =
      compNat (srcBottomPastR S (f ⊗ₘ 𝟙 Y))
        (assocNat f (𝟙 Y) (𝟙 (z₁ ⊗ z₂)) ≪≫ whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tensorIdRight f Y (z₁ ⊗ z₂))) := by
  rw [IsModif.conj_eq (blockInterchange_rightIns_isModif f Y S), srcBottomPastR, compNat_assoc]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]

/-- The un-nesting of a right insertion followed by an event `s` on the inserted object: the nested edge
`U_X ⊗ (R•_Y ⊙ (U_Y ⊗ S) ⊙ s)` as the top-level edge `R•_{X⊗Y} ⊙ ((U ⊗ S) ⊙ a_{X,Y,Z} ⊙ (U_X ⊗ s))`. -/
abbrev unnestEdge (X Y : B) {z₁ z₂ Y₁ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (s : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁) :
    (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S)) ≫ (assoc X Y (z₁ ⊗ z₂) ≫ (𝟙 X ⊗ₘ s)) ≅
      𝟙 X ⊗ₘ ((runitInv Y ≫ (𝟙 Y ⊗ₘ S)) ≫ s) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' X Y S).symm) (𝟙 X ⊗ₘ s) ≪≫
    tensorLeftComp X (runitInv Y ≫ (𝟙 Y ⊗ₘ S)) s

/-- The lift to `X ⊗ −` of the swap `compNat (srcBottomPastR S g) m` (the carry of `g` past the top-level right
insertion on its source, then a square `m` after the nest letter) is modified by the un-nesting of the lifted edges
(`unnestEdge`) into the carry of `U_X ⊗ g` past the top-level insertion, the naturality of the nest letter `a_{X,−,−}`
at `g`, then the lift of `m` (`topInsertUnnest_isModif`, `tensorLeftComp_whiskerNatLeft_isModif`). -/
theorem tlComp₂₂_srcBottomPastR_isModif (X : B) {Y Y' Y₁ Y₁' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (g : Y ⟶ Y')
    {s : Y' ⊗ (z₁ ⊗ z₂) ⟶ Y₁'} {t : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁} {y : Y₁ ⟶ Y₁'}
    (m : (g ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s ≅ t ≫ y) :
    IsModif (compNat (srcBottomPastR S (𝟙 X ⊗ₘ g))
        (compNat (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂))) (whiskerNatLeft (𝟙 X) m)))
      (tlComp₂₂ X (compNat (srcBottomPastR S g) m)) (unnestEdge X Y' S s).hom (unnestEdge X Y S t).hom := by
  rw [tlComp₂₂_eq_whiskerNatLeft]
  have h₁ := IsModif.compNat_reassoc_inv (srcBottomPastR S (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂)))
    (whiskerNatLeft (𝟙 X) m)
  have h₂ : IsModif (compNat (srcBottomPastR S (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂))))
      (whiskerNatLeft (𝟙 X) (srcBottomPastR S g))
      ((α_ _ _ _).hom ≫ (topInsertUnnest' X Y' S).inv) ((α_ _ _ _).hom ≫ (topInsertUnnest' X Y S).inv) :=
    IsModif.trans' (IsModif.compNat_reassoc (runitInvNaturality (𝟙 X ⊗ₘ g)) (blockInterchange (𝟙 X ⊗ₘ g) S).symm
      (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂)))) (IsModif.symm_iso (topInsertUnnest_isModif X g S))
  have h₃ := tensorLeftComp_whiskerNatLeft_isModif (srcBottomPastR S g) m (𝟙 X)
  have h := IsModif.trans' (IsModif.trans' h₁ (IsModif.compNat_left h₂ (whiskerNatLeft (𝟙 X) m))) h₃
  simpa only [unnestEdge, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight,
    Category.assoc] using h

/-- `tlComp₂₂` commutes with conjugating the inner letters: the second source letter by `κ'`, the first target letter
by `κ` (the complement of `tlComp₂₂_conj`). -/
theorem tlComp₂₂_conj_letters (W : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b b₀ : Z ⟶ V} {a' a₀' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (κ' : b₀ ≅ b) (κ : a₀' ≅ a') (h : a ≫ b ≅ a' ≫ b') :
    tlComp₂₂ W (whiskerLeftIso a κ' ≪≫ h ≪≫ whiskerRightIso κ.symm b') =
      whiskerLeftIso (𝟙 W ⊗ₘ a) (tlWhisk W κ') ≪≫ tlComp₂₂ W h ≪≫
        whiskerRightIso (tlWhisk W κ).symm (𝟙 W ⊗ₘ b') := by
  have nat : 𝟙 a ▷ b₀ ≫ a ◁ κ'.hom ≫ h.hom =
      (whiskerLeftIso a κ' ≪≫ h ≪≫ whiskerRightIso κ.symm b').hom ≫ κ.hom ▷ b' ≫ a' ◁ 𝟙 b' := by
    simp
  have k := tlComp₂₂_natural W (𝟙 a) κ'.hom κ.hom (𝟙 b') _ h nat
  rw [show ((𝟙 (𝟙 W) ×ₘ 𝟙 a) : (𝟙 W ×ₘ a) ⟶ (𝟙 W ×ₘ a)) = 𝟙 _ from rfl,
    show ((𝟙 (𝟙 W) ×ₘ 𝟙 b') : (𝟙 W ×ₘ b') ⟶ (𝟙 W ×ₘ b')) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id,
    PrelaxFunctor.map₂_id, whiskerLeft_id, id_whiskerRight] at k
  simp only [Category.id_comp, Category.comp_id] at k
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_mono ((tlWhisk W κ).hom ▷ (𝟙 W ⊗ₘ b'))]
  simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  exact k.symm

/-- `tlComp₂₂` commutes with a conjugation of the second target letter. -/
theorem tlComp₂₂_whiskerLeft (W : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' b₁' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') (φ : b' ≅ b₁') :
    tlComp₂₂ W (h ≪≫ whiskerLeftIso a' φ) = tlComp₂₂ W h ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ a') (tlWhisk W φ) := by
  have e := tlComp₂₂_conj W (Iso.refl a) φ.symm h
  simp only [Iso.symm_symm_eq, whiskerRightIso_refl', Iso.refl_trans, tlWhisk_refl] at e
  rw [e, ← tlWhisk_symm, Iso.symm_symm_eq]

/-- `tlComp₂₂` commutes with a conjugation of the first source letter. -/
theorem tlComp₂₂_whiskerRight (W : B) {Y Z Z' V : B} {a a₀ : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (ψ : a₀ ≅ a) (h : a ≫ b ≅ a' ≫ b') :
    tlComp₂₂ W (whiskerRightIso ψ b ≪≫ h) = whiskerRightIso (tlWhisk W ψ) (𝟙 W ⊗ₘ b) ≪≫ tlComp₂₂ W h := by
  have e := tlComp₂₂_conj W ψ (Iso.refl b') h
  simp only [Iso.refl_symm, whiskerLeftIso_refl', Iso.trans_refl, tlWhisk_refl] at e
  exact e

/-- `tlComp₂₂` is functorial in the inner cell. -/
theorem tlComp₂₂_trans (W : B) {Y Z Z' Z'' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    {a'' : Y ⟶ Z''} {b'' : Z'' ⟶ V} (h₁ : a ≫ b ≅ a' ≫ b') (h₂ : a' ≫ b' ≅ a'' ≫ b'') :
    tlComp₂₂ W (h₁ ≪≫ h₂) = tlComp₂₂ W h₁ ≪≫ tlComp₂₂ W h₂ := by
  simp only [tlComp₂₂, tlWhisk_trans, Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The left unitor through `U_W ⊗ −`: `tlWhisk W (λ_ c)⁻¹`, the tensorator and the unit of the tensor is the left
unitor of `U_W ⊗ c` (`tensorLeftComp_inv_unit_left`). -/
theorem tlWhisk_lunitInv_tensorLeftComp (W : B) {Y Z : B} (c : Y ⟶ Z) :
    tlWhisk W (λ_ c).symm ≪≫ (tensorLeftComp W (𝟙 Y) c).symm ≪≫
        whiskerRightIso (tensorIdIso W Y) (𝟙 W ⊗ₘ c) = (λ_ (𝟙 W ⊗ₘ c)).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← Category.assoc]
  erw [tensorLeftComp_inv_unit_left W c]
  simp [tensorIdIso]

/-- `assocNat` conjugated in its middle argument (the twin of `assocNat_conj_thd`). -/
theorem assocNat_conj_snd {X X' Y Y' Z Z' : B} (f : X ⟶ X') {g g₁ : Y ⟶ Y'} (ε : g ≅ g₁) (h : Z ⟶ Z') :
    assocNat f g h =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ε))
          (Iso.refl h))) (assoc X' Y' Z') ≪≫
        assocNat f g₁ h ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod ε (Iso.refl h))))).symm := by
  have e := assocNat_natural (𝟙 f) ε.hom (𝟙 h)
  have e' : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ε))
        (Iso.refl h))).hom ▷ assoc X' Y' Z' ≫ (assocNat f g₁ h).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod ε (Iso.refl h))))).hom := e
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, e']
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- `assocNat_conj_snd` read as a transport of the middle argument. -/
theorem assocNat_conj_snd_symm {X X' Y Y' Z Z' : B} (f : X ⟶ X') {g g₁ : Y ⟶ Y'} (ε : g ≅ g₁) (h : Z ⟶ Z') :
    assocNat f g₁ h ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod ε (Iso.refl h))))).symm =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ε))
          (Iso.refl h))).symm (assoc X' Y' Z') ≪≫ assocNat f g h := by
  rw [assocNat_conj_snd f ε h]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, inv_hom_whiskerRight_assoc]

/-- `tlWhisk_trans` in the re-associated form. -/
theorem tlWhisk_trans_assoc (W : B) {X Y : B} {f g h : X ⟶ Y} (α : f ≅ g) (β : g ≅ h) {k : W ⊗ X ⟶ W ⊗ Y}
    (m : 𝟙 W ⊗ₘ h ≅ k) : tlWhisk W α ≪≫ (tlWhisk W β ≪≫ m) = tlWhisk W (α ≪≫ β) ≪≫ m := by
  rw [tlWhisk_trans, Iso.trans_assoc]

end RegroupHex

section IsoSquares

variable {C : Type*} [Category C]

/-- A commuting square of isomorphisms `U ≪≫ T = W ≪≫ U'`, solved for `T`. -/
theorem trans_symm_eq_symm_trans_of_eq {x y z w : C} {U : x ≅ y} {U' : z ≅ w} {T : y ≅ w} {W : x ≅ z}
    (e : U ≪≫ T = W ≪≫ U') : T ≪≫ U'.symm = U.symm ≪≫ W := by
  have e' := congrArg Iso.hom e
  simp only [Iso.trans_hom] at e'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, e', Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A commuting square of isomorphisms with two factors on each side, solved for the upper factors. -/
theorem trans_symm_eq_symm_trans_of_eq₂ {x y y' z z' w : C} {U : x ≅ y} {U' : z ≅ w} {T₁ : y ≅ y'} {T₂ : y' ≅ w}
    {W₁ : x ≅ z'} {W₂ : z' ≅ z} (e : U ≪≫ T₁ ≪≫ T₂ = W₁ ≪≫ W₂ ≪≫ U') :
    T₁ ≪≫ T₂ ≪≫ U'.symm = U.symm ≪≫ W₁ ≪≫ W₂ := by
  have e' := congrArg Iso.hom e
  simp only [Iso.trans_hom, Category.assoc] at e'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Category.assoc U.hom, e', Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end IsoSquares

section Hex25Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]


/-- The right insertion `R• ⊙ (U ⊗ S)` on `r`, nested in the strands `z₁ ⊗ (z₂ ⊗ −)`, as the top-level right insertion
on `z₁ ⊗ (z₂ ⊗ r)` followed by the re-nesting `Φ`: the naturality of `Φ` at `S` (`slotKappa`) and the unit triangles
`srcNestRunitInv` (the `(U)` form of the un-nesting; cf. `unnestEdge`). -/
def srcNestRightIns (z₁ z₂ r : B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (runitInv (z₁ ⊗ (z₂ ⊗ r)) ≫ (𝟙 (z₁ ⊗ (z₂ ⊗ r)) ⊗ₘ S)) ≫ srcNest z₁ z₂ r (z₁ ⊗ z₂) ≅
      𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (runitInv r ≫ (𝟙 r ⊗ₘ S))) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (z₁ ⊗ (z₂ ⊗ r)))
      (compNat (slotKappa z₁ (z₂ ⊗ r) S) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r S))) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcNestRunitInv z₁ z₂ r) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 r ⊗ₘ S))) ≪≫
    tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ runitInv r) (𝟙 z₂ ⊗ₘ (𝟙 r ⊗ₘ S)) ≪≫
    tlWhisk z₁ (tensorLeftComp z₂ (runitInv r) (𝟙 r ⊗ₘ S))

/-- Cancelling an isomorphism between the middle letters of a `squarePaste`. -/
theorem squarePaste_cancel_mid' {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w₀' w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {c : X' ⟶ Y''}
    (e : w₀' ≅ w') (σ : a ≫ w' ≅ w ≫ a') (τ₁ : b ≫ w'' ≅ c) (τ₂ : c ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a e ≪≫ σ) (τ₁ ≪≫ τ₂ ≪≫ whiskerRightIso e.symm b') = squarePaste σ (τ₁ ≪≫ τ₂) := by
  ext
  simp only [squarePaste, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_inv_hom, id_whiskerRight,
    Category.id_comp]

/-- A conjugation of the second square's source letter passes out of a `squarePaste`. -/
theorem squarePaste_whiskerLeft_letter {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' w₀'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (e : w'' ≅ w₀'')
    (τ : b ≫ w₀'' ≅ w' ≫ b') :
    squarePaste σ (whiskerLeftIso b e ≪≫ τ) = whiskerLeftIso (a ≫ b) e ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    Category.assoc]
  bicategory


/-- `compNat` with the left-unitor form of a cell as its second square. -/
theorem compNat_lunitInv_eq {P Q R S T : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {y : T ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ y) :
    compNat n (m ≪≫ (λ_ y).symm) =
      ((α_ x s₁ s₂).symm ≪≫ whiskerRightIso n s₂ ≪≫ α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ m) ≪≫
        whiskerRightIso (ρ_ t₁).symm y := by
  ext
  simp only [compNat, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- A conjugation of the `w`-leg passes out of a `squarePaste`. -/
theorem squarePaste_conj_w {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w w₁ : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (e : w ≅ w₁) (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (σ ≪≫ whiskerRightIso e a') τ = squarePaste σ τ ≪≫ whiskerRightIso e (a' ≫ b') := by
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc]
  bicategory

/-- The un-nesting `srcNestRightIns` with the left unitor, as the pasting of the unit triangles and the naturality of
`Φ` at `S`, the tensorators merged after. -/
theorem srcNestRightIns_eq_squarePaste (z₁ z₂ r : B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcNestRightIns z₁ z₂ r S ≪≫ (λ_ _).symm =
      squarePaste (srcNestRunitInv z₁ z₂ r ≪≫ (λ_ _).symm)
          (compNat (slotKappa z₁ (z₂ ⊗ r) S) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r S))) ≪≫
        whiskerLeftIso (𝟙 _) (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ runitInv r) (𝟙 z₂ ⊗ₘ (𝟙 r ⊗ₘ S)) ≪≫
          tlWhisk z₁ (tensorLeftComp z₂ (runitInv r) (𝟙 r ⊗ₘ S))) := by
  ext
  simp only [srcNestRightIns, squarePaste, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc, whiskerLeft_comp]
  bicategory

end Hex25Generic

section Hex25GenericBraided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The source carried past the right insertion on its own strand**: `srcBottomPast S (R•_r ⊙ (U_r ⊗ S))` is the
regroup `srcRegroup S r T`, the right-insertion carry of the source insertion `srcAt S r` (`srcBottomPastR`), and the
un-nesting `srcNestRightIns` — by `(U)` (`srcBottomPast_runitInv`) and `srcRegroup_isModif_rest` at `t = S`, the regroup
at the unit rest cancelling. -/
theorem srcBottomPast_rightIns_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    srcBottomPast S (runitInv r ≫ (𝟙 r ⊗ₘ S)) =
      whiskerLeftIso (runitInv r ≫ (𝟙 r ⊗ₘ S)) (srcRegroup S r (z₁ ⊗ z₂)) ≪≫
        compNat (srcBottomPastR S (srcAt S r)).symm (srcNestRightIns z₁ z₂ r S ≪≫ (λ_ _).symm) ≪≫
        whiskerRightIso (ρ_ (srcAt S r)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (runitInv r ≫ (𝟙 r ⊗ₘ S)))) := by
  rw [srcBottomPast_comp, srcBottomPast_runitInv, IsModif.conj_eq (srcRegroup_isModif_rest S r S),
    squarePaste_cancel_mid', squarePaste_whiskerLeft_letter, srcBottomPastR, compNat_symm_eq_squarePaste,
    Iso.symm_symm_eq, srcNestRightIns_eq_squarePaste, compNat_conj_last, compNat_squarePaste, compNat_lunitInv_eq,
    squarePaste_conj_w, tlComp₂₁]
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  bicategory

/-- `srcBottomPast_rightIns_eq` inverted: the carry of the right insertion past the source insertion on its strand. -/
theorem srcBottomPast_rightIns_symm_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    (srcBottomPast S (runitInv r ≫ (𝟙 r ⊗ₘ S))).symm =
      whiskerLeftIso (srcAt S r) (srcNestRightIns z₁ z₂ r S).symm ≪≫
        compNat (srcBottomPastR S (srcAt S r)) ((srcRegroup S r (z₁ ⊗ z₂)).symm ≪≫ (λ_ _).symm) ≪≫
        whiskerRightIso (ρ_ (runitInv r ≫ (𝟙 r ⊗ₘ S))) (srcAt S (r ⊗ (z₁ ⊗ z₂))) := by
  rw [srcBottomPast_rightIns_eq]
  ext
  simp only [compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

end Hex25GenericBraided

section Hex25Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The hexagon of a square with identity letters. -/
theorem hex_idNat {X₁ X₁f X₁g X₁fg : B} {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    (I : a₁ ≫ b₁' ≅ b₁ ≫ a₁') :
    whiskerRightIso I.symm (𝟙 X₁fg) ≪≫ squarePaste (idNat a₁) (idNat b₁') =
      squarePaste (idNat b₁) (idNat a₁') ≪≫ whiskerLeftIso (𝟙 X₁) I.symm := by
  ext
  simp only [squarePaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `tlComp₂₂ W` of a cell with the left unitor is the `tlComp₁₂` form with the left unitor of the lift, modulo the unit
of the tensor on the trivial letter (`tlWhisk_lunitInv_tensorLeftComp` as a modification). -/
theorem tlComp₂₂_lunitInv_isModif (W : B) {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) :
    IsModif (tlComp₂₂ W (h ≪≫ (λ_ c).symm)) ((tlComp₁₂ W h.symm).symm ≪≫ (λ_ (𝟙 W ⊗ₘ c)).symm)
      (𝟙 (𝟙 W ⊗ₘ b)) (tensorIdIso W Y).hom := by
  have e : tlComp₂₂ W (h ≪≫ (λ_ c).symm) =
      whiskerLeftIso (𝟙 W ⊗ₘ a) (Iso.refl _).symm ≪≫ ((tlComp₁₂ W h.symm).symm ≪≫ (λ_ (𝟙 W ⊗ₘ c)).symm) ≪≫
        whiskerRightIso (tensorIdIso W Y).symm (𝟙 W ⊗ₘ c) := by
    rw [Iso.refl_symm, whiskerLeftIso_refl', Iso.refl_trans, ← tlWhisk_lunitInv_tensorLeftComp W c]
    simp only [tlComp₂₂, tlComp₁₂, tlWhisk_trans, Iso.trans_symm, Iso.symm_symm_eq, ← tlWhisk_symm,
      Iso.trans_assoc]
    rw [← whiskerRightIso_trans', Iso.self_symm_id, whiskerRightIso_refl', Iso.trans_refl]
  exact IsModif.of_conj_eq (Iso.refl _) (tensorIdIso W Y).symm e

/-- `whiskerLeftIso f X ≪≫ whiskerLeftIso f X.symm` cancels. -/
theorem whiskerLeftIso_self_symm_assoc {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (X : g ≅ h) {k : a ⟶ c}
    (m : f ≫ g ≅ k) : whiskerLeftIso f X ≪≫ (whiskerLeftIso f X.symm ≪≫ m) = m := by
  ext; simp

/-- `whiskerLeftIso f X.symm ≪≫ whiskerLeftIso f X` cancels. -/
theorem whiskerLeftIso_symm_self_assoc {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (X : g ≅ h) {k : a ⟶ c}
    (m : f ≫ h ≅ k) : whiskerLeftIso f X.symm ≪≫ (whiskerLeftIso f X ≪≫ m) = m := by
  ext; simp

/-- `whiskerRightIso X.symm h ≪≫ whiskerRightIso X h` cancels. -/
theorem whiskerRightIso_symm_self_assoc {a b c : B} {f g : a ⟶ b} (X : f ≅ g) (h : b ⟶ c) {k : a ⟶ c}
    (m : g ≫ h ≅ k) : whiskerRightIso X.symm h ≪≫ (whiskerRightIso X h ≪≫ m) = m := by
  ext; simp

/-- `whiskerRightIso X h ≪≫ whiskerRightIso X.symm h` cancels. -/
theorem whiskerRightIso_self_symm_assoc {a b c : B} {f g : a ⟶ b} (X : f ≅ g) (h : b ⟶ c) {k : a ⟶ c}
    (m : f ≫ h ≅ k) : whiskerRightIso X h ≪≫ (whiskerRightIso X.symm h ≪≫ m) = m := by
  ext; simp

/-- The lift of a right-insertion carry conjugated by the un-nesting of both insertion edges is the top-level carry
followed by the nest letter's naturality (`topInsertUnnest_isModif` in conjugation form; cf.
`blockInterchange_rightIns_conj`). -/
theorem topInsertUnnest_conj (X : B) {Y Y' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (g : Y ⟶ Y') :
    whiskerLeftIso (𝟙 X ⊗ₘ g) (α_ _ _ _ ≪≫ (topInsertUnnest' X Y' S).symm) ≪≫
        tlComp₂₂ X (srcBottomPastR S g) ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' X Y S).symm).symm (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (z₁ ⊗ z₂))) =
      compNat (srcBottomPastR S (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂))) := by
  rw [tlComp₂₂_eq_whiskerNatLeft, IsModif.conj_eq (topInsertUnnest_isModif X g S), srcBottomPastR, compNat_assoc]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]

/-- `tlComp₂₂_srcBottomPastR_isModif` in conjugation form, the un-nested edges re-associated as `(R• ⊙ a) ⊙ (U_X ⊗ s)`. -/
theorem tlComp₂₂_srcBottomPastR_conj (X : B) {Y Y' Y₁ Y₁' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (g : Y ⟶ Y')
    {s : Y' ⊗ (z₁ ⊗ z₂) ⟶ Y₁'} {t : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁} {y : Y₁ ⟶ Y₁'}
    (m : (g ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s ≅ t ≫ y) :
    whiskerLeftIso (𝟙 X ⊗ₘ g) (α_ _ _ _ ≪≫ unnestEdge X Y' S s) ≪≫
        tlComp₂₂ X (compNat (srcBottomPastR S g) m) ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ unnestEdge X Y S t).symm (𝟙 X ⊗ₘ y) =
      compNat (compNat (srcBottomPastR S (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂)))) (whiskerNatLeft (𝟙 X) m) := by
  rw [← IsModif.conj_eq' (tlComp₂₂_srcBottomPastR_isModif X S g m), compNat_assoc]
  simp only [Iso.trans_assoc, whiskerLeftIso_trans', whiskerRightIso_trans', Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_self_symm_assoc, whiskerRightIso_self_symm_assoc, whiskerLeftIso_symm_self_assoc,
    whiskerRightIso_symm_self_assoc]

/-- `tlWhisk` of the right unitor through the tensorator and the unit of the tensor. -/
theorem tlWhisk_rightUnitor (X : B) {Y Z : B} (s : Y ⟶ Z) :
    tlWhisk X (ρ_ s) =
      (tensorLeftComp X s (𝟙 Z)).symm ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ s) (tensorIdIso X Z) ≪≫ ρ_ (𝟙 X ⊗ₘ s) := by
  have e' : tlWhisk X (ρ_ s).symm =
      (ρ_ (𝟙 X ⊗ₘ s)).symm ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ s) (tensorIdIso X Z).symm ≪≫ tensorLeftComp X s (𝟙 Z) := by
    ext
    have e := (Iso.comp_inv_eq _).mp (tensorLeftComp_inv_unit X s)
    simpa [tlWhisk, tensorIdIso, Category.assoc] using e
  rw [← Iso.symm_symm_eq (tlWhisk X (ρ_ s)), ← tlWhisk_symm, e']
  ext
  simp

/-- `tlWhisk` of the left unitor through the tensorator and the unit of the tensor. -/
theorem tlWhisk_leftUnitor_tensorIdIso (X : B) {Y Z : B} (s : Y ⟶ Z) :
    tlWhisk X (λ_ s) =
      (tensorLeftComp X (𝟙 Y) s).symm ≪≫ whiskerRightIso (tensorIdIso X Y) (𝟙 X ⊗ₘ s) ≪≫ λ_ (𝟙 X ⊗ₘ s) := by
  have e' : tlWhisk X (λ_ s).symm =
      (λ_ (𝟙 X ⊗ₘ s)).symm ≪≫ whiskerRightIso (tensorIdIso X Y).symm (𝟙 X ⊗ₘ s) ≪≫ tensorLeftComp X (𝟙 Y) s := by
    ext
    have e := (Iso.comp_inv_eq _).mp (tensorLeftComp_inv_unit_left X s)
    simpa [tlWhisk, tensorIdIso, Category.assoc] using e
  rw [← Iso.symm_symm_eq (tlWhisk X (λ_ s)), ← tlWhisk_symm, e']
  ext
  simp

/-- `whiskerLeftIso` commutes with `symm`. -/
theorem whiskerLeftIso_symm'' {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) :
    (whiskerLeftIso f e).symm = whiskerLeftIso f e.symm := Iso.ext rfl

/-- `whiskerRightIso` commutes with `symm`. -/
theorem whiskerRightIso_symm'' {a b c : B} {f g : a ⟶ b} (e : f ≅ g) (h : b ⟶ c) :
    (whiskerRightIso e h).symm = whiskerRightIso e.symm h := Iso.ext rfl

/-- A letter whiskered on the lower-right edge after the second square moves out of the paste. -/
theorem squarePaste_whiskerLeft_after {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b')
    (e : b' ≅ b₀') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' e) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' e) := by
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  bicategory

/-- An inverse letter whiskered on the left cancels against the letter after the exchange with a right whiskering. -/
theorem whiskerLeftIso_exchange_cancel {X Y Z : B} {x x' : X ⟶ Y} {s s' : Y ⟶ Z} (u : x ≅ x') (e : s ≅ s') :
    whiskerLeftIso x e.symm ≪≫ whiskerRightIso u s ≪≫ whiskerLeftIso x' e = whiskerRightIso u s' := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- `whiskerLeftIso_exchange_cancel` with a continuation. -/
theorem whiskerLeftIso_exchange_cancel_assoc {X Y Z : B} {x x' : X ⟶ Y} {s s' : Y ⟶ Z} (u : x ≅ x') (e : s ≅ s')
    {k : X ⟶ Z} (κ : x' ≫ s' ≅ k) :
    whiskerLeftIso x e.symm ≪≫ whiskerRightIso u s ≪≫ whiskerLeftIso x' e ≪≫ κ = whiskerRightIso u s' ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]

/-- `tlComp₂₂` of a slot event ending in `λ⁻¹`, followed by the unit iso of `⊗` on the trivial letter: the event
reversed under `tlComp₁₂`, then `λ⁻¹` (the equation form of `tlComp₂₂_lunitInv_isModif`). -/
theorem tlComp₂₂_lunitInv_eq (W : B) {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) :
    tlComp₂₂ W (h ≪≫ (λ_ c).symm) ≪≫ whiskerRightIso (tensorIdIso W Y) (𝟙 W ⊗ₘ c) =
      (tlComp₁₂ W h.symm).symm ≪≫ (λ_ (𝟙 W ⊗ₘ c)).symm := by
  calc tlComp₂₂ W (h ≪≫ (λ_ c).symm) ≪≫ whiskerRightIso (tensorIdIso W Y) (𝟙 W ⊗ₘ c)
      = tensorLeftComp W a b ≪≫ tlWhisk W h ≪≫ (tlWhisk W (λ_ c).symm ≪≫ (tensorLeftComp W (𝟙 Y) c).symm ≪≫
          whiskerRightIso (tensorIdIso W Y) (𝟙 W ⊗ₘ c)) := by
        simp only [tlComp₂₂, tlWhisk_trans, Iso.trans_assoc]
    _ = _ := by
        rw [tlWhisk_lunitInv_tensorLeftComp]
        simp only [tlComp₁₂, Iso.trans_symm, Iso.symm_symm_eq, tlWhisk_symm, Iso.trans_assoc]

/-- `whiskerLeftIso_whiskerRightIso_exchange` with a continuation. -/
theorem whiskerLeftIso_whiskerRightIso_exchange_assoc {X Y Z : B} {x x' : X ⟶ Y} {s s' : Y ⟶ Z} (φ : x ≅ x')
    (τ : s ≅ s') {k : X ⟶ Z} (κ : x' ≫ s' ≅ k) :
    whiskerLeftIso x τ ≪≫ whiskerRightIso φ s' ≪≫ κ = whiskerRightIso φ s ≪≫ whiskerLeftIso x' τ ≪≫ κ := by
  rw [← Iso.trans_assoc, whiskerLeftIso_whiskerRightIso_exchange, Iso.trans_assoc]

/-- A trivial letter `E ≅ 𝟙` inserted after the first letter (with unitors) and removed again after an
associator is the plain unitor bookkeeping. -/
theorem unit_letter_cancel {U V M : B} (u : U ⟶ V) {E : V ⟶ V} (e : E ≅ 𝟙 V) (m : V ⟶ M) :
    whiskerLeftIso (u ≫ 𝟙 V) (whiskerRightIso e (m ≫ 𝟙 M) ≪≫ λ_ (m ≫ 𝟙 M) ≪≫ ρ_ m).symm ≪≫
      (α_ (u ≫ 𝟙 V) E (m ≫ 𝟙 M)).symm ≪≫
      whiskerRightIso (α_ u (𝟙 V) E ≪≫ whiskerLeftIso u (e.symm ≪≫ (λ_ E).symm).symm ≪≫ ρ_ u) (m ≫ 𝟙 M) =
    whiskerRightIso (ρ_ u) m ≪≫ whiskerLeftIso u (ρ_ m).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  rw [associator_inv_naturality_middle_assoc]
  simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight]
  rw [associator_naturality_right_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, leftUnitor_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]
  bicategory

/-- `unit_letter_cancel` with a continuation. -/
theorem unit_letter_cancel_assoc {U V M : B} (u : U ⟶ V) {E : V ⟶ V} (e : E ≅ 𝟙 V) (m : V ⟶ M) {k : U ⟶ M}
    (κ : u ≫ (m ≫ 𝟙 M) ≅ k) :
    whiskerLeftIso (u ≫ 𝟙 V) (whiskerRightIso e (m ≫ 𝟙 M) ≪≫ λ_ (m ≫ 𝟙 M) ≪≫ ρ_ m).symm ≪≫
      (α_ (u ≫ 𝟙 V) E (m ≫ 𝟙 M)).symm ≪≫
      whiskerRightIso (α_ u (𝟙 V) E ≪≫ whiskerLeftIso u (e.symm ≪≫ (λ_ E).symm).symm ≪≫ ρ_ u) (m ≫ 𝟙 M) ≪≫ κ =
    whiskerRightIso (ρ_ u) m ≪≫ whiskerLeftIso u (ρ_ m).symm ≪≫ κ := by
  have e' := congrArg (· ≪≫ κ) (unit_letter_cancel u e m)
  simpa only [Iso.trans_assoc] using e'

/-- `tlComp₂₂_lunitInv_eq` solved for `tlComp₂₂`. -/
theorem tlComp₂₂_lunitInv_eq' (W : B) {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) :
    tlComp₂₂ W (h ≪≫ (λ_ c).symm) =
      ((tlComp₁₂ W h.symm).symm ≪≫ (λ_ (𝟙 W ⊗ₘ c)).symm) ≪≫
        whiskerRightIso (tensorIdIso W Y).symm (𝟙 W ⊗ₘ c) := by
  rw [← tlComp₂₂_lunitInv_eq]
  ext
  simp

/-- An inverse letter whiskered on the right cancels against the letter after the exchange with a left whiskering. -/
theorem whiskerRightIso_exchange_cancel {X Y Z : B} {x x' : X ⟶ Y} {s s' : Y ⟶ Z} (u : x ≅ x') (e : s ≅ s') :
    whiskerRightIso u.symm s ≪≫ whiskerLeftIso x e ≪≫ whiskerRightIso u s' = whiskerLeftIso x' e := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    whisker_exchange, inv_hom_whiskerRight_assoc]

/-- `whiskerRightIso_exchange_cancel` with a continuation. -/
theorem whiskerRightIso_exchange_cancel_assoc {X Y Z : B} {x x' : X ⟶ Y} {s s' : Y ⟶ Z} (u : x ≅ x') (e : s ≅ s')
    {k : X ⟶ Z} (κ : x' ≫ s' ≅ k) :
    whiskerRightIso u.symm s ≪≫ whiskerLeftIso x e ≪≫ whiskerRightIso u s' ≪≫ κ = whiskerLeftIso x' e ≪≫ κ := by
  have e' := congrArg (· ≪≫ κ) (whiskerRightIso_exchange_cancel u e)
  simpa only [Iso.trans_assoc] using e'

/-- The right unitor is natural, as an identity of isomorphisms. -/
theorem rightUnitor_iso_natural {X Y : B} {x x' : X ⟶ Y} (φ : x ≅ x') :
    ρ_ x ≪≫ φ = whiskerRightIso φ (𝟙 Y) ≪≫ ρ_ x' := by
  ext; simp [rightUnitor_naturality]

/-- `rightUnitor_iso_natural` with a continuation. -/
theorem rightUnitor_iso_natural_assoc {X Y : B} {x x' : X ⟶ Y} (φ : x ≅ x') {k : X ⟶ Y} (κ : x' ≅ k) :
    ρ_ x ≪≫ φ ≪≫ κ = whiskerRightIso φ (𝟙 Y) ≪≫ ρ_ x' ≪≫ κ := by
  rw [← Iso.trans_assoc, rightUnitor_iso_natural, Iso.trans_assoc]

/-- The generated level-`X` un-nesting of `ref25`'s shape is `unnestEdge` read backwards. -/
theorem unnestStep_eq_unnestEdge (X Y : B) {z₁ z₂ Y₁ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (s : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁) :
    tlComp₁₂ X (α_ (runitInv Y) (𝟙 Y ⊗ₘ S) s).symm ≪≫ whiskerRightIso (topInsertUnnest X Y S) (𝟙 X ⊗ₘ s) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (X ⊗ Y)) (α_ _ _ _) =
      tlWhisk X (α_ (runitInv Y) (𝟙 Y ⊗ₘ S) s).symm ≪≫ (unnestEdge X Y S s).symm ≪≫ α_ _ _ _ := by
  ext
  simp only [tlComp₁₂, unnestEdge, topInsertUnnest_eq, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `tlComp₁₂` of a reversed fusion, reversed: the tensorator then `tlWhisk` of the fusion. -/
theorem tlComp₁₂_symm_symm (W : B) {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) :
    (tlComp₁₂ W h.symm).symm = tensorLeftComp W a b ≪≫ tlWhisk W h := by
  simp only [tlComp₁₂, Iso.trans_symm, Iso.symm_symm_eq, tlWhisk_symm]

/-- The inverse left unitor is natural, as an identity of isomorphisms. -/
theorem leftUnitor_inv_iso_natural {X Y : B} {x x' : X ⟶ Y} (φ : x ≅ x') :
    (λ_ x).symm ≪≫ whiskerLeftIso (𝟙 X) φ = φ ≪≫ (λ_ x').symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- The inverse left unitor is natural, as an identity of isomorphisms (with a continuation). -/
theorem leftUnitor_inv_iso_natural_assoc {X Y : B} {x x' : X ⟶ Y} (φ : x ≅ x') {k : X ⟶ Y} (κ : 𝟙 X ≫ x' ≅ k) :
    (λ_ x).symm ≪≫ whiskerLeftIso (𝟙 X) φ ≪≫ κ = φ ≪≫ (λ_ x').symm ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  bicategory

end Hex25Generic

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section PentRevRebr

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The formal bookkeeping cell of the reversed pentagonator: `pentRev`'s definition (the associator, `fullMate` of the
pentagonator with the composite counit and unit) written with the cells of `Cell`. -/
def pentRevCell (s t r q : Obj B) :
    Cell
      ((Word.whiskerL s (Word.assocInv t r q)).comp
        ((Word.assocInv s (t.tensor r) q).comp
          (Word.whiskerR (Word.assocInv s t r) q)))
      ((Word.assocInv s t (r.tensor q)).comp
        (Word.assocInv (s.tensor t) r q)) :=
  open Word Cell in
  let F' : Word (s.tensor (t.tensor (r.tensor q))) (((s.tensor t).tensor r).tensor q) :=
    ((whiskerL s (assocInv t r q)).comp (assocInv s (t.tensor r) q)).comp (whiskerR (assocInv s t r) q)
  let F : Word (((s.tensor t).tensor r).tensor q) (s.tensor (t.tensor (r.tensor q))) :=
    (whiskerR (assoc s t r) q).comp ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q)))
  let G : Word (((s.tensor t).tensor r).tensor q) (s.tensor (t.tensor (r.tensor q))) :=
    (assoc (s.tensor t) r q).comp (assoc s t (r.tensor q))
  let G' : Word (s.tensor (t.tensor (r.tensor q))) (((s.tensor t).tensor r).tensor q) :=
    (assocInv s t (r.tensor q)).comp (assocInv (s.tensor t) r q)
  -- the composite unit of `G` (`compUnit₂`)
  let cη : Cell (id (((s.tensor t).tensor r).tensor q)) (G.comp G') :=
    trans (assocUnit (s.tensor t) r q)
      (trans (compL (assoc (s.tensor t) r q)
          (trans (symm (idComp (assocInv (s.tensor t) r q)))
            (trans (compR (assocUnit s t (r.tensor q)) (assocInv (s.tensor t) r q))
              (compAssoc (assoc s t (r.tensor q)) (assocInv s t (r.tensor q)) (assocInv (s.tensor t) r q)))))
        (symm (compAssoc (assoc (s.tensor t) r q) (assoc s t (r.tensor q))
          ((assocInv s t (r.tensor q)).comp (assocInv (s.tensor t) r q)))))
  -- the counit of `a ⊗ U_q` (`whiskerRightEquivCounit`)
  let cε₁ : Cell ((whiskerR (assocInv s t r) q).comp (whiskerR (assoc s t r) q)) (id ((s.tensor (t.tensor r)).tensor q)) :=
    trans (whiskerRComp (assocInv s t r) (assoc s t r) q)
      (trans (whiskerR (assocCounit s t r) q) (whiskerRId (s.tensor (t.tensor r)) q))
  -- the counit of `U_s ⊗ a` (`whiskerLeftEquivCounit`)
  let cε₃ : Cell ((whiskerL s (assocInv t r q)).comp (whiskerL s (assoc t r q))) (id (s.tensor (t.tensor (r.tensor q)))) :=
    trans (whiskerLComp s (assocInv t r q) (assoc t r q))
      (trans (whiskerL s (assocCounit t r q)) (whiskerLId s (t.tensor (r.tensor q))))
  -- the composite counit of `a ⊙ (U_s ⊗ a)` (`compCounit₂`)
  let cε₂ : Cell (((whiskerL s (assocInv t r q)).comp (assocInv s (t.tensor r) q)).comp
      ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q)))) (id (s.tensor (t.tensor (r.tensor q)))) :=
    trans (compAssoc (whiskerL s (assocInv t r q)) (assocInv s (t.tensor r) q)
        ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q))))
      (trans (compL (whiskerL s (assocInv t r q))
          (trans (symm (compAssoc (assocInv s (t.tensor r) q) (assoc s (t.tensor r) q) (whiskerL s (assoc t r q))))
            (trans (compR (assocCounit s (t.tensor r) q) (whiskerL s (assoc t r q))) (idComp (whiskerL s (assoc t r q))))))
        cε₃)
  -- the composite counit of `F` (`compCounit₂`)
  let cε : Cell (F'.comp F) (id (s.tensor (t.tensor (r.tensor q)))) :=
    trans (compAssoc ((whiskerL s (assocInv t r q)).comp (assocInv s (t.tensor r) q)) (whiskerR (assocInv s t r) q)
        ((whiskerR (assoc s t r) q).comp ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q)))))
      (trans (compL ((whiskerL s (assocInv t r q)).comp (assocInv s (t.tensor r) q))
          (trans (symm (compAssoc (whiskerR (assocInv s t r) q) (whiskerR (assoc s t r) q)
              ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q)))))
            (trans (compR cε₁ ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q))))
              (idComp ((assoc s (t.tensor r) q).comp (whiskerL s (assoc t r q)))))))
        cε₂)
  trans (symm (compAssoc (whiskerL s (assocInv t r q)) (assocInv s (t.tensor r) q) (whiskerR (assocInv s t r) q)))
    (trans (symm (compId F'))
      (trans (compL F' cη)
        (trans (symm (compAssoc F' G G'))
          (trans (compR (compL F' (symm (pentagon s t r q))) G')
            (trans (compR cε G') (idComp G'))))))

/-- The reversed pentagonator is the bookkeeping cell `rebr` of its words (`pentRevCell`). -/
theorem pentRev_eq_rebr (s t r q : Obj B) :
    MonoidalBicategory.pentRev s.eval t.eval r.eval q.eval =
      rebr
        ((Word.whiskerL s (Word.assocInv t r q)).comp
          ((Word.assocInv s (t.tensor r) q).comp
            (Word.whiskerR (Word.assocInv s t r) q)))
        ((Word.assocInv s t (r.tensor q)).comp
          (Word.assocInv (s.tensor t) r q)) := by
  exact (show MonoidalBicategory.pentRev s.eval t.eval r.eval q.eval = (pentRevCell s t r q).eval from rfl).trans
    (rebr_eq_cell (pentRevCell s t r q) _).symm

end PentRevRebr

section CellPaste

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The horizontal pasting of two formal cells (the formal `squarePaste`). -/
def Cell.sPaste {x x' x'' y y' y'' : Obj B} {a : Word x x'} {b : Word x' x''} {w : Word x y} {w' : Word x' y'}
    {w'' : Word x'' y''} {a' : Word y y'} {b' : Word y' y''} (σc : Cell (a.comp w') (w.comp a'))
    (τc : Cell (b.comp w'') (w'.comp b')) : Cell ((a.comp b).comp w'') (w.comp (a'.comp b')) :=
  .trans (.compAssoc a b w'') (.trans (.compL a τc) (.trans (.symm (.compAssoc a w' b'))
    (.trans (.compR σc b') (.compAssoc w a' b'))))

theorem Cell.sPaste_eval {x x' x'' y y' y'' : Obj B} {a : Word x x'} {b : Word x' x''} {w : Word x y} {w' : Word x' y'}
    {w'' : Word x'' y''} {a' : Word y y'} {b' : Word y' y''} (σc : Cell (a.comp w') (w.comp a'))
    (τc : Cell (b.comp w'') (w'.comp b')) :
    (Cell.sPaste σc τc).eval = MonoidalBicategory.squarePaste σc.eval τc.eval := rfl

/-- `tlIso` (the Words' `U ⊗ −` on 2-cells) is `tlWhisk`. -/
theorem tlIso_eq_tlWhisk (W : B) {X Y : B} {f g : X ⟶ Y} (h : f ≅ g) : tlIso W h = MonoidalBicategory.tlWhisk W h := rfl

end CellPaste

end Cattrace.BraidedMonoidalBicategory
