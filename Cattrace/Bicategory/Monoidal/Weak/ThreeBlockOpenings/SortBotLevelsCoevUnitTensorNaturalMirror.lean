import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorNatural

/-!
# MIRROR — Stay's `λ` is a modification in its second variable, weak form (G1, step (E), input (W1))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevUnitTensorNatural` (ed8cae28), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; Stay's `ρ` is a modification in its first variable, weak form (the mirror of (W1) for `λ`)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). One identity with fixed boundary cells, needed by the pass of the
front through a passive letter `U_Y ⊗ m` (`SortBotLevelsCoevPassive.passFront_tensorLeft`): the naturality of `L•` at `U_Y ⊗ m`
(`runitInvNaturalityWeak`) against the interchange of `L•_Y` with `m` (`blockInterchange`), read through `runitInvTensor Y − : L•_Y ⊗ U ≅
L•_{Y⊗−} ⊙ a_{I,Y,−}`, is `m` carried through `a_{I,Y,−}` (`assocNat (𝟙 I) (𝟙 Y) m` with the unit constraint `tensorIdRight`).
It is the weak twin of `SlotUnitForms/Modif.lean`'s `runitInvTensor_isModif Y m` (stated there over the quasistrict class), i.e. the
modification axiom of Stay's `λ_{Y,−}` in its second variable, as `MonoidalBicategoryWeak` states it.
Source: Campbell–Ponto, proof of Proposition 6.11; Stay, *Compact closed bicategories*, the modification `λ`.

Proof (G1 hand EE, 2026-11-15): the quasistrict route of `Modif.lean` l. 430/478/500/523/593 transcribed under `MonoidalBicategoryWeak`
as private helpers (`lunitInvNaturality_id`, `lunitUnit_unitSq_isModif`, `whiskerNatRight_idNat_unit`, `lunitAssocInv_isModif`,
`runitInvTensor_isModif`), on the weak-available bricks `rightTwoUnitor_isModif`, `assocUnit_isModif`, `runitUnit_isModif`,
`runitCounit_isModif` (ModificationAxioms) and `tensorLeftComp_whiskerNatLeft_isModif_weak` (SortBotLevelsCoevLambda); the
identity is the `IsModif` read in `hom` form. Imports added for the bricks: `SortBotLevelsCoevLambda` (landed, this chain) and
`SlotUnitForms.Modif` (`postNat_whiskerRight`, `idNat_prod`, `compNat_whiskerLeft`, `IsModif.preWhisker/postWhisker/prod`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `lunitInvNaturality_id_w` (`SortBotLevelsCoevUnitTensorNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The weak twin of `SlotUnitForms/Modif.lean`'s `lunitInvNaturality_id` (l. 430): `L•_{(U_X)}` is the unit swap of `U_X` past `L•_X`
into the box `U_I ⊗ U_X` through the unit constraint `ι_{I,X}` (Mathlib's `StrongTrans.naturality_id` of `(runitEquiv B).inv`). -/
private theorem lunitInvNaturalityMirror_id_w (X : B) :
    (runitEquiv B).inv.naturality (𝟙 X) =
      unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (X, unitObj B)) (runitInv X) := by
  have h := (runitEquiv B).inv.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectL B (unitObj B)).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, ← Category.assoc]
  erw [← h, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- Mirror of `lunitUnit_unitSq_isModif_w` (`SortBotLevelsCoevUnitTensorNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The weak twin of `Modif.lean`'s `lunitUnit_unitSq_isModif` (l. 478): `(η^L_X)⁻¹` satisfies the axiom from
`compNat (runitNat (𝟙 X)) (l ; r⁻¹ at L•_X)` to `idNat (U_I ⊗ U_X) ; (𝟙 ◁ ι_{I,X})` (`runitUnit_isModif` at `U_X`, `lunitInvNaturalityMirror_id_w`). -/
private theorem lunitUnitMirror_unitSq_isModif_w (X : B) :
    IsModif (compNat (runitNat (𝟙 X)) (λ_ (runitInv X) ≪≫ (ρ_ (runitInv X)).symm)) (idNat (𝟙 X ⊗ₘ 𝟙 (unitObj B)) ≪≫ whiskerLeftIso (𝟙 (X ⊗ unitObj B)) ((tensorFun B).mapId (X, unitObj B))) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).inv (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).inv := by
  have h := (runitUnit_isModif (𝟙 X)).symm
  rw [lunitInvNaturalityMirror_id_w] at h
  have h' := h.postWhisker ((tensorFun B).mapId (X, unitObj B))
  have e₂ : compNat (runitNat (𝟙 X)) (λ_ (runitInv X) ≪≫ (ρ_ (runitInv X)).symm) = compNat (runitNat (𝟙 X)) (unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (X, unitObj B)) (runitInv X)) ≪≫ whiskerLeftIso (runit X ≫ runitInv X) ((tensorFun B).mapId (X, unitObj B)) := by
    rw [compNat_whiskerLeft]
    congr 1
    ext
    simp [unitSwapIso]
  rw [e₂]
  exact h'

/-- Mirror of `whiskerNatRight_idNat_unit_w` (`SortBotLevelsCoevUnitTensorNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The weak twin of `Modif.lean`'s `whiskerNatRight_idNat_unit` (l. 500): `whiskerNatLeft` of a unit square `idNat a ; (𝟙 ◁ φ)`,
`φ : a ≅ U_Q`, with `G` on the right is `⊗(φ, 1_G)` on the upper-left side, then `(idNat U_Q, idNat G)` carried through `⊗`. -/
private theorem whiskerNatRightMirror_idNat_unit_w {Q : B} {a : Q ⟶ Q} (φ : a ≅ 𝟙 Q) {R R' : B} (G : R ⟶ R') :
    whiskerNatLeft G (idNat a ≪≫ whiskerLeftIso (𝟙 Q) φ) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl G) φ)) (𝟙 R' ⊗ₘ 𝟙 Q) ≪≫ postNat (tensorFun B) (Iso.prod (idNat G) (idNat (𝟙 Q))) := by
  rw [whiskerNatLeft_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  · show (ρ_ G).hom ≫ (λ_ G).inv = 𝟙 G ▷ 𝟙 R' ≫ (ρ_ G).hom ≫ (λ_ G).inv
    simp
  · show ((ρ_ a).hom ≫ (λ_ a).inv) ≫ 𝟙 Q ◁ φ.hom = φ.hom ▷ 𝟙 Q ≫ (ρ_ (𝟙 Q)).hom ≫ (λ_ (𝟙 Q)).inv
    bicategory

/-- Mirror of `lunitAssocInv_isModif_w` (`SortBotLevelsCoevUnitTensorNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The weak twin of `Modif.lean`'s `lunitAssocInv_isModif` (l. 523): Stay's `λ` for `L•` as a modification in the strands — along
`G : R ⟶ R'` the instances of `lunitAssocInv X R : L_{X⊗R} ⊙ (L•_X ⊗ U_R) ≅ a_{I,X,R}` satisfy the axiom from
`compNat (runitNat (U_X ⊗ G)) (whiskerNatLeft (l;r⁻¹ at L•_X) G)` to `assocNat (𝟙 I) (𝟙 X) G ; (a ◁ tensorIdRight I X G)` (the
quasistrict `slotKappaInv I X G`, written out). -/
private theorem lunitAssocInvMirror_isModif_w (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (runitNat (G ⊗ₘ 𝟙 X)) (whiskerNatLeft G (λ_ (runitInv X) ≪≫ (ρ_ (runitInv X)).symm))) (assocNat G (𝟙 X) (𝟙 (unitObj B)) ≪≫ whiskerLeftIso (assoc R X (unitObj B)) (tensorIdRight G X (unitObj B))) (Swallowtail.runitAssoc R' X).hom (Swallowtail.runitAssoc R X).hom := by
  have h4 := rightTwoUnitor_isModif G (𝟙 X)
  unfold rightTwoUnitorTgtNat rightTwoUnitorSrcNat at h4
  have h6 := tensorLeftComp_whiskerNatLeft_isModif_weak (runitNat (𝟙 X)) (λ_ (runitInv X) ≪≫ (ρ_ (runitInv X)).symm) G
  have h7 := IsModif.map₂ (tensorFun B) ((IsModif.id (ρ_ G ≪≫ (λ_ G).symm)).prod (lunitUnitMirror_unitSq_isModif_w X))
  have h8 := (IsModif.mapId (tensorFun B) (G ×ₘ 𝟙 (X ⊗ unitObj B))).preWhisker (tensorIdRight G X (unitObj B))
  rw [idNat_prod] at h8
  unfold tensorIdRight at h8
  have e8 : whiskerNatLeft G (idNat (𝟙 X ⊗ₘ 𝟙 (unitObj B)) ≪≫ whiskerLeftIso (𝟙 (X ⊗ unitObj B)) ((tensorFun B).mapId (X, unitObj B))) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl G) ((tensorFun B).mapId (X, unitObj B)))) ((tensorFun B).map (𝟙 (R', X ⊗ unitObj B))) ≪≫ postNat (tensorFun B) (Iso.prod (idNat G) (idNat (𝟙 (X ⊗ unitObj B)))) :=
      whiskerNatRightMirror_idNat_unit_w ((tensorFun B).mapId (X, unitObj B)) G
  rw [← e8] at h8
  have h9 :=
      IsModif.rightUnitor (assocNat G (𝟙 X) (𝟙 (unitObj B)) ≪≫ whiskerLeftIso (assoc R X (unitObj B)) (tensorIdRight G X (unitObj B)))
  rw [compNat_conj_middle] at h9
  unfold Swallowtail.runitAssoc
  exact (h4.whiskerRight _).comp ((IsModif.associator _ _ _).comp ((h6.whiskerLeft _).comp ((h7.whiskerLeft _).comp ((h8.whiskerLeft _).comp h9))))

/-- Mirror of `lunitInvTensor_isModif_w` (`SortBotLevelsCoevUnitTensorNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The weak twin of `Modif.lean`'s `runitInvTensor_isModif` (l. 593): along `G : R ⟶ R'`, `runitInvTensor X R : L•_X ⊗ U_R ≅
L•_{X⊗R} ⊙ a_{I,X,R}` satisfies the axiom from `blockInterchange (runitInv X) G` to `compNat (L•-nat (U_X ⊗ G))
(assocNat (𝟙 I) (𝟙 X) G ; (a ◁ tensorIdRight))` (the counit of `L` and `lunitAssocInvMirror_isModif_w`; `blockInterchange` read as
`whiskerNatLeft (l;r⁻¹ at L•_X) G` by its definition). -/
private theorem lunitInvTensorMirror_isModif_w (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (blockInterchange G (runitInv X)).symm (compNat ((runitEquiv B).inv.naturality (G ⊗ₘ 𝟙 X)) (assocNat G (𝟙 X) (𝟙 (unitObj B)) ≪≫ whiskerLeftIso (assoc R X (unitObj B)) (tensorIdRight G X (unitObj B)))) (runitInvTensor R' X).hom (runitInvTensor R X).hom := by
  have e : (blockInterchange G (runitInv X)).symm = whiskerNatLeft G (λ_ (runitInv X) ≪≫ (ρ_ (runitInv X)).symm) := by
    rw [whiskerNatLeft_eq_postNat]
    ext
    simp only [blockInterchange, blockUnitMerge, unitBlockMerge, postNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
  rw [e]
  unfold runitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((runitCounit_isModif (G ⊗ₘ 𝟙 X)).symm.whiskerRight _).comp ((IsModif.associator _ _ _).comp ((lunitAssocInvMirror_isModif_w X G).whiskerLeft _)))

/-- Mirror of `lunitInvTensor_natural_right` (`SortBotLevelsCoevUnitTensorNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(W1)** The naturality of `L•` at a passive letter `U_Y ⊗ m` against the interchange of `L•_Y` with `m` (the weak twin of
`SlotUnitForms/Modif.lean`'s `runitInvTensor_isModif Y m`): `runitInvTensor Y K'` under `U_Y ⊗ m` and the naturality of `L•` at `U_Y ⊗ m`
before `a` equal the interchange of `L•_Y` with `m`, `runitInvTensor Y K`, and `m` carried through `a_{I,Y,−}` (`assocNat (𝟙 I) (𝟙 Y) m`
with the unit constraint `tensorIdRight`).
PROOF (natural language): both sides are 2-cells `(U_Y ⊗ m) ⊙ (L•_Y ⊗ U_{K'}) ⟹ L•_{Y⊗K} ⊙ a_{I,Y,K} ⊙ (U_{I⊗Y} ⊗ m)`. Stay's `λ_{Y,−}`
(`runitInvTensor Y −`) is a modification between the pseudonatural transformations `L•_Y ⊗ −` and `L•_{Y⊗−} ⊙ a_{I,Y,−}` of the variable `K`;
its modification axiom at `m : K ⟶ K'` is exactly this equation once the pseudonaturality cells of the two transformations are written out:
the cell of `L•_Y ⊗ −` at `m` is the interchange `blockInterchange (L•_Y) m`, the cell of `L•_{Y⊗−} ⊙ a_{I,Y,−}` at `m` is the naturality of
`L•` at `U_Y ⊗ m` followed by the naturality of `a` at `(U_I, U_Y, m)` with the unit constraint `tensorIdRight I Y m` (the slot `U_I ⊗ (U_Y ⊗ m)`
read as `U_{I⊗Y} ⊗ m`). In the quasistrict class this is `runitInvTensor_isModif` (Modif.lean 593, from `lunitAssocInv_isModif` 523 and the
bricks 478/500/430); over `MonoidalBicategoryWeak` the same derivation goes through with the weak associator and unitor cells, the unit
constraints of `⊗` being `tensorIdRight`/`tensorIdLeft`. -/
theorem lunitInvTensorMirror_natural_right (Y : B) {K K' : B} (m : K ⟶ K') :
    (m ⊗ₘ 𝟙 Y) ◁ (runitInvTensor K' Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (m ⊗ₘ 𝟙 Y)).hom ▷ assoc K' Y (unitObj B) ≫ (α_ _ _ _).hom =
      (blockInterchange m (runitInv Y)).inv ≫ (runitInvTensor K Y).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ≫ (α_ _ _ _).hom ≫ runitInv (K ⊗ Y) ◁ (assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (unitObj B))).inv) := by
  -- the modification axiom of `runitInvTensor Y −` at `m` (`lunitInvTensorMirror_isModif_w`), its pasted square written out: `compNat_hom`,
  -- `Iso.trans_hom`, `whiskerLeftIso_hom` and `runitInvNaturalityWeak` are definitional, so the axiom has this type as it stands
  have h : (m ⊗ₘ 𝟙 Y) ◁ (runitInvTensor K' Y).hom ≫ (α_ (m ⊗ₘ 𝟙 Y) (runitInv (K' ⊗ Y)) (assoc K' Y (unitObj B))).inv ≫ (runitInvNaturalityWeak (m ⊗ₘ 𝟙 Y)).hom ▷ assoc K' Y (unitObj B) ≫ (α_ (runitInv (K ⊗ Y)) ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc K' Y (unitObj B))).hom ≫ runitInv (K ⊗ Y) ◁ ((assocNat m (𝟙 Y) (𝟙 (unitObj B))).hom ≫ assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).hom) ≫ (α_ (runitInv (K ⊗ Y)) (assoc K Y (unitObj B)) (m ⊗ₘ 𝟙 (Y ⊗ unitObj B))).inv = (blockInterchange m (runitInv Y)).inv ≫ (runitInvTensor K Y).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ unitObj B)) :=
      (lunitInvTensorMirror_isModif_w Y m).eq
  -- the carried square `N = assocNat ; (a• ◁ tensorIdRight)` and its inverse cancel under `L•_{Y⊗K}`
  have hN : runitInv (K ⊗ Y) ◁ (assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (unitObj B))).inv) ≫ runitInv (K ⊗ Y) ◁ ((assocNat m (𝟙 Y) (𝟙 (unitObj B))).hom ≫ assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).hom) ≫ (α_ (runitInv (K ⊗ Y)) (assoc K Y (unitObj B)) (m ⊗ₘ 𝟙 (Y ⊗ unitObj B))).inv = (α_ (runitInv (K ⊗ Y)) (assoc K Y (unitObj B)) (m ⊗ₘ 𝟙 (Y ⊗ unitObj B))).inv := by
    rw [← Category.assoc, ← whiskerLeft_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]
  rw [← cancel_mono (runitInv (K ⊗ Y) ◁ ((assocNat m (𝟙 Y) (𝟙 (unitObj B))).hom ≫ assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).hom) ≫ (α_ (runitInv (K ⊗ Y)) (assoc K Y (unitObj B)) (m ⊗ₘ 𝟙 (Y ⊗ unitObj B))).inv)]
  simp only [Category.assoc]
  rw [h, hN, Iso.hom_inv_id, Category.comp_id]

end Cattrace.MonoidalBicategory
