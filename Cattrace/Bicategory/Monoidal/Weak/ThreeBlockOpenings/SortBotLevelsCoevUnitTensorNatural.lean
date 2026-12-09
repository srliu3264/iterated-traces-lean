import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambda
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# Stay's `λ` is a modification in its second variable, weak form (G1, step (E), input (W1))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). One identity with fixed boundary cells, needed by the pass of the
front through a passive letter `U_Y ⊗ m` (`SortBotLevelsCoevPassive.passFront_tensorLeft`): the naturality of `L•` at `U_Y ⊗ m`
(`lunitInvNaturalityWeak`) against the interchange of `L•_Y` with `m` (`blockInterchange`), read through `lunitInvTensor Y − : L•_Y ⊗ U ≅
L•_{Y⊗−} ⊙ a•_{I,Y,−}`, is `m` carried through `a•_{I,Y,−}` (`assocInvNat (𝟙 I) (𝟙 Y) m` with the unit constraint `tensorIdLeft`).
It is the weak twin of `SlotUnitForms/Modif.lean`'s `lunitInvTensor_isModif Y m` (stated there over the quasistrict class), i.e. the
modification axiom of Stay's `λ_{Y,−}` in its second variable, as `MonoidalBicategoryWeak` states it.
Source: Campbell–Ponto, proof of Proposition 6.11; Stay, *Compact closed bicategories*, the modification `λ`.

Proof (G1 hand EE, 2026-11-15): the quasistrict route of `Modif.lean` l. 430/478/500/523/593 transcribed under `MonoidalBicategoryWeak`
as private helpers (`lunitInvNaturality_id`, `lunitUnit_unitSq_isModif`, `whiskerNatRight_idNat_unit`, `lunitAssocInv_isModif`,
`lunitInvTensor_isModif`), on the weak-available bricks `leftTwoUnitor_isModif`, `assocCounit_isModif`, `lunitUnit_isModif`,
`lunitCounit_isModif` (ModificationAxioms) and `tensorRightComp_whiskerNatRight_isModif_weak` (SortBotLevelsCoevLambda); the
identity is the `IsModif` read in `hom` form. Imports added for the bricks: `SortBotLevelsCoevLambda` (landed, this chain) and
`SlotUnitForms.Modif` (`postNat_whiskerRight`, `idNat_prod`, `compNat_whiskerLeft`, `IsModif.preWhisker/postWhisker/prod`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The weak twin of `SlotUnitForms/Modif.lean`'s `lunitInvNaturality_id` (l. 430): `L•_{(U_X)}` is the unit swap of `U_X` past `L•_X`
into the box `U_I ⊗ U_X` through the unit constraint `ι_{I,X}` (Mathlib's `StrongTrans.naturality_id` of `(lunitEquiv B).inv`). -/
private theorem lunitInvNaturality_id_w (X : B) :
    (lunitEquiv B).inv.naturality (𝟙 X) =
      unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (unitObj B, X)) (lunitInv X) := by
  have h := (lunitEquiv B).inv.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectR (unitObj B) B).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, ← Category.assoc]
  erw [← h, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- The weak twin of `Modif.lean`'s `lunitUnit_unitSq_isModif` (l. 478): `(η^L_X)⁻¹` satisfies the axiom from
`compNat (lunitNat (𝟙 X)) (l ; r⁻¹ at L•_X)` to `idNat (U_I ⊗ U_X) ; (𝟙 ◁ ι_{I,X})` (`lunitUnit_isModif` at `U_X`, `lunitInvNaturality_id_w`). -/
private theorem lunitUnit_unitSq_isModif_w (X : B) :
    IsModif (compNat (lunitNat (𝟙 X)) (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm))
      (idNat (𝟙 (unitObj B) ⊗ₘ 𝟙 X) ≪≫ whiskerLeftIso (𝟙 (unitObj B ⊗ X)) ((tensorFun B).mapId (unitObj B, X)))
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).inv (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).inv := by
  have h := (lunitUnit_isModif (𝟙 X)).symm
  rw [lunitInvNaturality_id_w] at h
  have h' := h.postWhisker ((tensorFun B).mapId (unitObj B, X))
  have e₂ : compNat (lunitNat (𝟙 X)) (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) =
      compNat (lunitNat (𝟙 X)) (unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (unitObj B, X)) (lunitInv X)) ≪≫
        whiskerLeftIso (lunit X ≫ lunitInv X) ((tensorFun B).mapId (unitObj B, X)) := by
    rw [compNat_whiskerLeft]
    congr 1
    ext
    simp [unitSwapIso]
  rw [e₂]
  exact h'

/-- The weak twin of `Modif.lean`'s `whiskerNatRight_idNat_unit` (l. 500): `whiskerNatRight` of a unit square `idNat a ; (𝟙 ◁ φ)`,
`φ : a ≅ U_Q`, with `G` on the right is `⊗(φ, 1_G)` on the upper-left side, then `(idNat U_Q, idNat G)` carried through `⊗`. -/
private theorem whiskerNatRight_idNat_unit_w {Q : B} {a : Q ⟶ Q} (φ : a ≅ 𝟙 Q) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (idNat a ≪≫ whiskerLeftIso (𝟙 Q) φ) G =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl G))) (𝟙 Q ⊗ₘ 𝟙 R') ≪≫
        postNat (tensorFun B) (Iso.prod (idNat (𝟙 Q)) (idNat G)) := by
  rw [whiskerNatRight_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  · show ((ρ_ a).hom ≫ (λ_ a).inv) ≫ 𝟙 Q ◁ φ.hom = φ.hom ▷ 𝟙 Q ≫ (ρ_ (𝟙 Q)).hom ≫ (λ_ (𝟙 Q)).inv
    bicategory
  · show (ρ_ G).hom ≫ (λ_ G).inv = 𝟙 G ▷ 𝟙 R' ≫ (ρ_ G).hom ≫ (λ_ G).inv
    simp

/-- The weak twin of `Modif.lean`'s `lunitAssocInv_isModif` (l. 523): Stay's `λ` for `L•` as a modification in the strands — along
`G : R ⟶ R'` the instances of `lunitAssocInv X R : L_{X⊗R} ⊙ (L•_X ⊗ U_R) ≅ a•_{I,X,R}` satisfy the axiom from
`compNat (lunitNat (U_X ⊗ G)) (whiskerNatRight (l;r⁻¹ at L•_X) G)` to `assocInvNat (𝟙 I) (𝟙 X) G ; (a• ◁ tensorIdLeft I X G)` (the
quasistrict `slotKappaInv I X G`, written out). -/
private theorem lunitAssocInv_isModif_w (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (lunitNat (𝟙 X ⊗ₘ G)) (whiskerNatRight (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) G))
      (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G ≪≫ whiskerLeftIso (assocInv (unitObj B) X R) (tensorIdLeft (unitObj B) X G))
      (Swallowtail.lunitAssocInv X R').hom (Swallowtail.lunitAssocInv X R).hom := by
  have h4 := (leftTwoUnitor_isModif (𝟙 X) G).symm
  unfold leftTwoUnitorTgtNat leftTwoUnitorSrcNat at h4
  have h6 := tensorRightComp_whiskerNatRight_isModif_weak (lunitNat (𝟙 X)) (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) G
  have h7 := IsModif.map₂ (tensorFun B) ((lunitUnit_unitSq_isModif_w X).prod (IsModif.id (ρ_ G ≪≫ (λ_ G).symm)))
  have h8 := (IsModif.mapId (tensorFun B) (𝟙 (unitObj B ⊗ X) ×ₘ G)).preWhisker (tensorIdLeft (unitObj B) X G)
  rw [idNat_prod] at h8
  unfold tensorIdLeft at h8
  have e8 : whiskerNatRight (idNat (𝟙 (unitObj B) ⊗ₘ 𝟙 X) ≪≫
        whiskerLeftIso (𝟙 (unitObj B ⊗ X)) ((tensorFun B).mapId (unitObj B, X))) G =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (unitObj B, X)) (Iso.refl G)))
          ((tensorFun B).map (𝟙 (unitObj B ⊗ X, R'))) ≪≫
        postNat (tensorFun B) (Iso.prod (idNat (𝟙 (unitObj B ⊗ X))) (idNat G)) :=
    whiskerNatRight_idNat_unit_w ((tensorFun B).mapId (unitObj B, X)) G
  rw [← e8] at h8
  have h9 := IsModif.rightUnitor
    (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G ≪≫ whiskerLeftIso (assocInv (unitObj B) X R) (tensorIdLeft (unitObj B) X G))
  rw [compNat_conj_middle] at h9
  unfold Swallowtail.lunitAssocInv
  exact ((IsModif.leftUnitor_inv (lunitNat (𝟙 X ⊗ₘ G))).whiskerRight _).comp
    ((((assocCounit_isModif (𝟙 (unitObj B)) (𝟙 X) G).symm.whiskerRight _).whiskerRight _).comp
    (((IsModif.associator _ _ _).whiskerRight _).comp
    (((h4.whiskerLeft _).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp h9)))))))

/-- The weak twin of `Modif.lean`'s `lunitInvTensor_isModif` (l. 593): along `G : R ⟶ R'`, `lunitInvTensor X R : L•_X ⊗ U_R ≅
L•_{X⊗R} ⊙ a•_{I,X,R}` satisfies the axiom from `blockInterchange (lunitInv X) G` to `compNat (L•-nat (U_X ⊗ G))
(assocInvNat (𝟙 I) (𝟙 X) G ; (a• ◁ tensorIdLeft))` (the counit of `L` and `lunitAssocInv_isModif_w`; `blockInterchange` read as
`whiskerNatRight (l;r⁻¹ at L•_X) G` by its definition). -/
private theorem lunitInvTensor_isModif_w (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (blockInterchange (lunitInv X) G)
      (compNat ((lunitEquiv B).inv.naturality (𝟙 X ⊗ₘ G))
        (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G ≪≫ whiskerLeftIso (assocInv (unitObj B) X R) (tensorIdLeft (unitObj B) X G)))
      (lunitInvTensor X R').hom (lunitInvTensor X R).hom := by
  have e : blockInterchange (lunitInv X) G = whiskerNatRight (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) G := by
    rw [whiskerNatRight_eq_postNat]
    ext
    simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
  rw [e]
  unfold lunitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((lunitCounit_isModif (𝟙 X ⊗ₘ G)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((lunitAssocInv_isModif_w X G).whiskerLeft _)))

/-- **(W1)** The naturality of `L•` at a passive letter `U_Y ⊗ m` against the interchange of `L•_Y` with `m` (the weak twin of
`SlotUnitForms/Modif.lean`'s `lunitInvTensor_isModif Y m`): `lunitInvTensor Y K'` under `U_Y ⊗ m` and the naturality of `L•` at `U_Y ⊗ m`
before `a•` equal the interchange of `L•_Y` with `m`, `lunitInvTensor Y K`, and `m` carried through `a•_{I,Y,−}` (`assocInvNat (𝟙 I) (𝟙 Y) m`
with the unit constraint `tensorIdLeft`).
PROOF (natural language): both sides are 2-cells `(U_Y ⊗ m) ⊙ (L•_Y ⊗ U_{K'}) ⟹ L•_{Y⊗K} ⊙ a•_{I,Y,K} ⊙ (U_{I⊗Y} ⊗ m)`. Stay's `λ_{Y,−}`
(`lunitInvTensor Y −`) is a modification between the pseudonatural transformations `L•_Y ⊗ −` and `L•_{Y⊗−} ⊙ a•_{I,Y,−}` of the variable `K`;
its modification axiom at `m : K ⟶ K'` is exactly this equation once the pseudonaturality cells of the two transformations are written out:
the cell of `L•_Y ⊗ −` at `m` is the interchange `blockInterchange (L•_Y) m`, the cell of `L•_{Y⊗−} ⊙ a•_{I,Y,−}` at `m` is the naturality of
`L•` at `U_Y ⊗ m` followed by the naturality of `a•` at `(U_I, U_Y, m)` with the unit constraint `tensorIdLeft I Y m` (the slot `U_I ⊗ (U_Y ⊗ m)`
read as `U_{I⊗Y} ⊗ m`). In the quasistrict class this is `lunitInvTensor_isModif` (Modif.lean 593, from `lunitAssocInv_isModif` 523 and the
bricks 478/500/430); over `MonoidalBicategoryWeak` the same derivation goes through with the weak associator and unitor cells, the unit
constraints of `⊗` being `tensorIdLeft`/`tensorIdRight`. -/
theorem lunitInvTensor_natural_right (Y : B) {K K' : B} (m : K ⟶ K') :
    (𝟙 Y ⊗ₘ m) ◁ (lunitInvTensor Y K').hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (unitObj B) Y K' ≫ (α_ _ _ _).hom =
      (blockInterchange (lunitInv Y) m).hom ≫ (lunitInvTensor Y K).hom ▷ (𝟙 (unitObj B ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        lunitInv (Y ⊗ K) ◁ (assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).inv ≫
          (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).inv) := by
  -- the modification axiom of `lunitInvTensor Y −` at `m` (`lunitInvTensor_isModif_w`), its pasted square written out: `compNat_hom`,
  -- `Iso.trans_hom`, `whiskerLeftIso_hom` and `lunitInvNaturalityWeak` are definitional, so the axiom has this type as it stands
  have h : (𝟙 Y ⊗ₘ m) ◁ (lunitInvTensor Y K').hom ≫
      (α_ (𝟙 Y ⊗ₘ m) (lunitInv (Y ⊗ K')) (assocInv (unitObj B) Y K')).inv ≫
      (lunitInvNaturalityWeak (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (unitObj B) Y K' ≫
      (α_ (lunitInv (Y ⊗ K)) (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m)) (assocInv (unitObj B) Y K')).hom ≫
      lunitInv (Y ⊗ K) ◁ ((assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).hom ≫
        assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).hom) ≫
      (α_ (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) (𝟙 (unitObj B ⊗ Y) ⊗ₘ m)).inv =
    (blockInterchange (lunitInv Y) m).hom ≫ (lunitInvTensor Y K).hom ▷ (𝟙 (unitObj B ⊗ Y) ⊗ₘ m) :=
    (lunitInvTensor_isModif_w Y m).eq
  -- the carried square `N = assocInvNat ; (a• ◁ tensorIdLeft)` and its inverse cancel under `L•_{Y⊗K}`
  have hN : lunitInv (Y ⊗ K) ◁ (assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).inv ≫
        (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).inv) ≫
      lunitInv (Y ⊗ K) ◁ ((assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).hom ≫
        assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).hom) ≫
      (α_ (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) (𝟙 (unitObj B ⊗ Y) ⊗ₘ m)).inv =
    (α_ (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) (𝟙 (unitObj B ⊗ Y) ⊗ₘ m)).inv := by
    rw [← Category.assoc, ← whiskerLeft_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]
  rw [← cancel_mono (lunitInv (Y ⊗ K) ◁ ((assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).hom ≫
    assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).hom) ≫
    (α_ (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) (𝟙 (unitObj B ⊗ Y) ⊗ₘ m)).inv)]
  simp only [Category.assoc]
  rw [h, hN, Iso.hom_inv_id, Category.comp_id]

end Cattrace.MonoidalBicategory
