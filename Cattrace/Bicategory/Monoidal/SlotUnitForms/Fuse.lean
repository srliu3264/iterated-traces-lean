import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The slot bricks at the closed slot, part `Fuse`: the fused sink `Z ⊙ (P ⊗ U) ⊙ C*_2` of the side-B tail

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the parts `Modif` and `SrcCarry`). The left
`gamma1Slot_eq`'s side B fuses the slot `Zs`, the box `P` and the sink `C*_2` into one sink `ZPC2` (`slotBoxSinkFuse`, step 19)
and then slides that sink (steps 20-39). G4's bridge unfuses first (`(slotBoxSinkFuse Z₁ P d.coevDual T).symm`), so each
slide of the fused sink must be the pasting of the slides of its three pieces:

* **(a)** `slotBoxSinkFuse_sinkBottomPast` (steps 23, 26, 29, 32): `sinkBottomPast (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) G` is the unfuse,
  `compNat (slotPast Z G) (compNat (blockInterchange P (𝟙 y₂ ⊗ₘ G)) (sinkBottomPast F G))` and the fuse; proved as the
  modification `slotBoxSinkFuse_isModif` (ad855's calculus): the fuse's stages are `sinkEventBox_isModif` (the box `P` into
  the slot content through `a`, the mirror of `srcEventBox_isModif`), `slotKappa_kappaInv_isModif` (the cancellation `a ⊙ a•`),
  two `tensorRightComp_isModif` (`tensorRightComp₃`), glued by `IsModif.bicategoricalIsoComp` with `bicategory`.
* the (B5) bricks for the pieces, `slotOverT Z z T` (the slot block passes the crossing `crossOverT y₁ y₂ z T = ⟦(y₁ y₂) ▷ z⟧`)
  and `boxOverT P z T` (the box, through `slotBoxLower`), for **(b)** `slotBoxSinkFuse_slideOverT` (steps 24, 28; stated in
  the G3 scratch `FuseLemmas.lean`, proof to come: `braidNat_comp`, `assocNat_comp`, `assocInvNat_comp` at the composite content).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section SinkEventBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The sink-event box is natural in the strands** (the mirror of `srcEventBox_isModif`): the brick
`a_{Z,Y,T} ⊙ (S ⊗ U_{Y⊗T}) ≅ ((S ⊗ U_Y) ⊗ U_T) ⊙ a_{W,Y,T}` (the unit constraint `tensorIdRight S Y T` and the naturality of
`a` at `(S, U, U)`; stages (1)-(2) of `slotBoxSinkFuse`) satisfies the modification axiom along `G : R ⟶ R'` from
`compNat (slotKappa Z Y G) (blockInterchange S (𝟙 Y ⊗ₘ G))` to `compNat (blockInterchange (S ⊗ₘ 𝟙 Y) G) (slotKappa W Y G)`:
the interchanger of `a` with the product square `(l;r⁻¹ at S, idNat U_Y, idNat G)` (`IsModif.interchange`,
`postNat_assocSource/Target`), `tensorIdRight_isModif`, the unit constraint `tensorIdLeft` moved to the front
(`tensorIdLeft_blockInterchange`). -/
theorem sinkEventBox_isModif {Z W : B} (S : Z ⟶ W) (Y : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (slotKappa Z Y G) (blockInterchange S (𝟙 Y ⊗ₘ G)))
      (compNat (blockInterchange (S ⊗ₘ 𝟙 Y) G) (slotKappa W Y G))
      (whiskerLeftIso (assoc Z Y R') (tensorIdRight S Y R').symm ≪≫ (assocNat S (𝟙 Y) (𝟙 R')).symm).hom
      (whiskerLeftIso (assoc Z Y R) (tensorIdRight S Y R).symm ≪≫ (assocNat S (𝟙 Y) (𝟙 R)).symm).hom := by
  have hA := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (Iso.prod (idNat (𝟙 Y)) (idNat G)) :
      (𝟙 Z ×ₘ (𝟙 Y ×ₘ G)) ≫ (S ×ₘ (𝟙 Y ×ₘ 𝟙 R')) ≅ (S ×ₘ (𝟙 Y ×ₘ 𝟙 R)) ≫ (𝟙 W ×ₘ (𝟙 Y ×ₘ G)))
  rw [postNat_assocSource, postNat_assocTarget] at hA
  have hAB := IsModif.trans (A := whiskerLeftIso (assoc Z Y R') (tensorIdRight S Y R').symm)
    (A' := whiskerLeftIso (assoc Z Y R) (tensorIdRight S Y R).symm)
    (B := (assocNat S (𝟙 Y) (𝟙 R')).symm) (B' := (assocNat S (𝟙 Y) (𝟙 R)).symm)
    ((IsModif.symm (θ := tensorIdRight S Y R') (θ' := tensorIdRight S Y R)
      (tensorIdRight_isModif S Y G)).whiskerLeft (assocNat (𝟙 Z) (𝟙 Y) G))
    (IsModif.symm (θ := assocNat S (𝟙 Y) (𝟙 R')) (θ' := assocNat S (𝟙 Y) (𝟙 R)) hA)
  have hC := hAB.preWhisker (tensorIdLeft Z Y G).symm
  have e : postNat (tensorFun B)
      (Iso.prod (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (idNat (𝟙 Y)))) (idNat G)) =
      whiskerNatRight (blockInterchange S (𝟙 Y)) G := by
    rw [blockInterchange_eq_postNat]; rfl
  have hT := congrArg Iso.hom (tensorIdLeft_blockInterchange S Y G)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hT
  have hbi : blockInterchange (S ⊗ₘ 𝟙 Y) G ≪≫ whiskerLeftIso ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) (tensorIdLeft W Y G).symm =
      whiskerRightIso (tensorIdLeft Z Y G).symm ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R') ≪≫ whiskerNatRight (blockInterchange S (𝟙 Y)) G := by
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [← cancel_epi ((tensorIdLeft Z Y G).hom ▷ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R')), ← Category.assoc, hT, Category.assoc,
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id, ← Category.assoc, hom_inv_whiskerRight,
      Category.id_comp]
  have e₁ : compNat (slotKappa Z Y G) (blockInterchange S (𝟙 Y ⊗ₘ G)) =
      whiskerRightIso (tensorIdLeft Z Y G).symm _ ≪≫
        compNat (assocNat (𝟙 Z) (𝟙 Y) G) (blockInterchange S (𝟙 Y ⊗ₘ G)) := by
    unfold slotKappa; rw [compNat_conj_first]
  have e₂ : compNat (blockInterchange (S ⊗ₘ 𝟙 Y) G) (slotKappa W Y G) =
      whiskerRightIso (tensorIdLeft Z Y G).symm _ ≪≫
        compNat (postNat (tensorFun B)
          (Iso.prod (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (idNat (𝟙 Y)))) (idNat G)))
          (assocNat (𝟙 W) (𝟙 Y) G) := by
    unfold slotKappa
    rw [← compNat_conj_middle, hbi, compNat_conj_first, e]
  rw [e₁, e₂]
  exact hC

end SinkEventBox

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section KappaCancel

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The cancellation `a ⊙ a• ≅ U` between the κ squares: `compNat κ κ⁻¹` against the identity square, through the
counit… the unit of `a` at `(U, U, G)` (`assocUnit_isModif`) with the unit constraint `tensorIdLeft` at both ends. -/
theorem slotKappa_kappaInv_isModif (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (slotKappa y₁ y₂ G) (slotKappaInv y₁ y₂ G)) (idNat (𝟙 (y₁ ⊗ y₂) ⊗ₘ G))
      (assocUnit y₁ y₂ R').inv (assocUnit y₁ y₂ R).inv := by
  have h := ((IsModif.symm (θ := assocUnit y₁ y₂ R') (θ' := assocUnit y₁ y₂ R)
    (assocUnit_isModif (𝟙 y₁) (𝟙 y₂) G)).preWhisker (tensorIdLeft y₁ y₂ G).symm).postWhisker (tensorIdLeft y₁ y₂ G)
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

end KappaCancel

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-- `slotBoxSinkFuse` with its stages (1)-(2) written as one factor (the `sinkEventBox` brick), for the modification proof. -/
def slotBoxSinkFuse' {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫
        (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≅
      assocInv y₁ y₂ T ≫ ((Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T))
      (whiskerRightIso (whiskerLeftIso (assoc y₁ y₂ T) (tensorIdRight P y₂ T).symm ≪≫ (assocNat P (𝟙 y₂) (𝟙 T)).symm)
        (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₁ y₂ T).symm ((F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T) (whiskerRightIso (tensorRightComp₃ Z (P ⊗ₘ 𝟙 y₂) F T) (lunit T)) ≪⊗≫
    Iso.refl _

theorem slotBoxSinkFuse_eq' {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    slotBoxSinkFuse Z P F T = slotBoxSinkFuse' Z P F T := by
  ext
  simp only [slotBoxSinkFuse, slotBoxSinkFuse', bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **The fused sink is a modification** (stage by stage): along `G : R ⟶ R'` the two instances of `slotBoxSinkFuse` satisfy
the axiom from the pasting of the three slides `slotPast Z G`, `blockInterchange P (U_{y₂} ⊗ G)`, `sinkBottomPast F G` to
`sinkBottomPast (Z ⊙ (P ⊗ U) ⊙ F) G`. The stages: `sinkEventBox_isModif` (the box `P` into the slot content through `a`),
`slotKappa_kappaInv_isModif` (the cancellation `a ⊙ a•`), two `tensorRightComp_isModif` (the fusion `tensorRightComp₃`);
the `≪⊗≫` glue is structural (`bicategory`). -/
theorem slotBoxSinkFuse_isModif {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁)
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ R') :
    IsModif (compNat (slotPast Z G) (compNat (blockInterchange P (𝟙 y₂ ⊗ₘ G)) (sinkBottomPast F G)))
      (sinkBottomPast (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) G)
      (slotBoxSinkFuse Z P F R').hom (slotBoxSinkFuse Z P F R).hom := by
  rw [slotPast_eq_compNat, sinkBottomPast_eq_compNat, sinkBottomPast_eq_compNat, slotBoxSinkFuse_eq',
    slotBoxSinkFuse_eq']
  unfold slotBoxSinkFuse'
  have h₁ := ((sinkEventBox_isModif P y₂ G).whiskerRight
    (compNat (slotKappaInv y₁ y₂ G) (compNat (blockInterchange F G) (lunitNat G)))).whiskerLeft
    (compNat (slotKappaInv y₁ y₂ G) (blockInterchange Z G))
  have h₂ := ((slotKappa_kappaInv_isModif y₁ y₂ G).whiskerRight (compNat (blockInterchange F G) (lunitNat G))).whiskerLeft
    (compNat (slotKappaInv y₁ y₂ G) (compNat (blockInterchange Z G) (blockInterchange (P ⊗ₘ 𝟙 y₂) G)))
  have h₃ := ((IsModif.trans (A := whiskerLeftIso (Z ⊗ₘ 𝟙 R') (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R'))
    (A' := whiskerLeftIso (Z ⊗ₘ 𝟙 R) (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R))
    (B := tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R') (B' := tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R)
    ((tensorRightComp_isModif (P ⊗ₘ 𝟙 y₂) F G).whiskerLeft (blockInterchange Z G))
    (tensorRightComp_isModif Z ((P ⊗ₘ 𝟙 y₂) ≫ F) G)).whiskerRight (lunitNat G)).whiskerLeft (slotKappaInv y₁ y₂ G)
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp h₁ ?_
    (IsModif.bicategoricalIsoComp h₂ ?_ (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **Fuse lemma (a)**: the fused sink `Z ⊙ (P ⊗ U) ⊙ F` of the pair slides past the event `G` below it
(`sinkBottomPast` at the composite content) as the unfuse, the three slides of its pieces (`slotPast Z G`, the box
interchange `blockInterchange P (U_{y₂} ⊗ G)`, `sinkBottomPast F G`) pasted horizontally, and the fuse. -/
theorem slotBoxSinkFuse_sinkBottomPast {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁)
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ R') :
    sinkBottomPast (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) G =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (slotBoxSinkFuse Z P F R').symm ≪≫
        compNat (slotPast Z G) (compNat (blockInterchange P (𝟙 y₂ ⊗ₘ G)) (sinkBottomPast F G)) ≪≫
        whiskerRightIso (slotBoxSinkFuse Z P F R) G := by
  have h := slotBoxSinkFuse_isModif Z P F G
  unfold IsModif at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← h, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The crossing `⟦(y₁ y₂) ▷ z⟧` of the pair over the strand `z` above it, rest `T`, as `slideOverT` writes it. -/
abbrev crossOverT (y₁ y₂ z T : B) : y₁ ⊗ (y₂ ⊗ (z ⊗ T)) ⟶ z ⊗ (y₁ ⊗ (y₂ ⊗ T)) :=
  (((assocInv y₁ y₂ (z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) z T)) ≫ ((braid (y₁ ⊗ y₂) z) ⊗ₘ 𝟙 T)) ≫
    ((assoc z (y₁ ⊗ y₂) T) ≫ (𝟙 z ⊗ₘ (assoc y₁ y₂ T)))

/-- (B5) for a slot: the slot block `Z` on the pair, standing just above the strand `z` (rest `T`), passes the
crossing `⟦(y₁ y₂) ▷ z⟧` (the pseudonaturality of `b` at `(Z, U_z)`, the naturality of the associators at `Z`). -/
def slotOverT {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (z T : B) :
    (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ≫ crossOverT y₁ y₂ z T ≅
      crossOverT y₁ y₂ z T ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)))
    (whiskerRightIso (assocUnit y₁ y₂ (z ⊗ T)).symm
      (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T)))) ≪⊗≫
  whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T))
    (whiskerRightIso (whiskerRightIso (tensorIdRight Z z T).symm (assocInv (y₁ ⊗ y₂) z T) ≪≫
        assocInvNat Z (𝟙 z) (𝟙 T))
      ((braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T)))) ≪⊗≫
  whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T)
    (whiskerRightIso (tensorRightComp (Z ⊗ₘ 𝟙 z) (braid (y₁ ⊗ y₂) z) T ≪≫ tensorRightIso₁₁ (braidNat Z (𝟙 z)) T ≪≫
        (tensorRightComp (braid (y₁ ⊗ y₂) z) (𝟙 z ⊗ₘ Z) T).symm)
      (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ≪⊗≫
  whiskerLeftIso ((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T))
    (whiskerRightIso (assocNat (𝟙 z) Z (𝟙 T)) (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ≪⊗≫
  whiskerLeftIso (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫
      assoc z (y₁ ⊗ y₂) T)
    (tlComp₂₂ z ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≪≫ α_ _ _ _)) ≪⊗≫
  Iso.refl _

/-- (B5) for a box: the box `P` on the strand `y₁` of the pair passes the crossing `⟦(y₁ y₂) ▷ z⟧`
(the pseudonaturality of `b` at `(P ⊗ U_{y₂}, U_z)`). -/
def boxOverT {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z T : B) :
    (P ⊗ₘ 𝟙 (y₂ ⊗ (z ⊗ T))) ≫ crossOverT y₁ y₂ z T ≅ crossOverT y₁ y₂ z T ≫ (𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) :=
  whiskerRightIso (slotBoxLower P (z ⊗ T)).symm (crossOverT y₁ y₂ z T) ≪≫ slotOverT (P ⊗ₘ 𝟙 y₂) z T ≪≫
    whiskerLeftIso (crossOverT y₁ y₂ z T) (tlWhisk z (slotBoxLower P T))

end

end BraidedMonoidalBicategory
end Cattrace
