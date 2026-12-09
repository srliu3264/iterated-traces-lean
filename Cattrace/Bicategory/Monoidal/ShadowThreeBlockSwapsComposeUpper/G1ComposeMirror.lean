import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1IntrinsicMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Core
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1TransportBotMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1TransportTopMirror

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# `T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2` (G1, lem_shadow_three_block_swaps_compose_upper, steps S3°, S5°-S8°)

The mirror of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Compose`, declaration for declaration. The
intrinsic mirrored swaps of `G1IntrinsicMirror` compose: `stbsm_intrinsic_compose`. Under the quasistrict ruling every
cell of the three intrinsic swaps other than the nine level cells (the naturality cells of the braiding words at the
coevaluations, the boxes and the evaluations) is a cast: the unit cells `unitSwapTopPreMirror/SufMirror`,
`unitSwapBotPreMirror/SufMirror` and the strand cells `swapTopBlockMirror`, `swapBotBlockMirror` of G2's
`Cattrace.Paper.ThreeBlockCyclicShiftCompatMirror` (their leaves are G2's `ThreeBlockCyclicShiftCompatMirrorCasts`:
`isCast_cyclicShiftMirrorBraid`, `isCast_braidUnitRunitInvIso`, `isCast_braidUnitRunitIso`, and through it G4's
`isCast_rebracketPreMirror`, `isCast_rebracketPostAMirror`, `isCast_rebracketPostBMirror`, `isCast_runitInvUnitSplit`,
`isCast_runitUnitMerge`), and `Ξ' ▷ a•` (`isCast_threeBlockXiIso'`). So each side erases (`simp`, the casts to
`eqToHom`) to the normal form `eqToHom ≫ atom ≫ eqToHom ≫ …` with three (left) and six (right) level atoms, and the
generic `stbs_core` of the lower hand's `G1Core` (a strict bicategory, no monoidal structure: reused as it is) sorts the
six into the three level pairs and replaces each pair by the level identity `stbsm_level`: the pasting of the two
bottom naturality cells of a level is the `Λ'`-naturality cell `threeBlockSrcNat'`, which the modification axiom of `Ξ'`
(`threeBlockXi'_naturality`, `G1IntrinsicMirror.stbsm_srcNat_hom`) turns into the `Ρ'`-naturality cell of the top swap.

This discharges the node's step S7° (the strand-level residue, G2's `threeBlockSwapsResidueMirror` with its prefix and
suffix) by the cast kit directly: the strand cells are casts, so no residue theorem is cited.

Method note (the lower hand's): on the erased goal every kabstract-based tactic (`rw`, `generalize`) runs past 200 s, so
all rewriting is done inside the generic `stbs_core` on variables, and the instance is one `refine`, whose unification
against the big goal is structural.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The mirrored bottom word at the unit is the identity (`b_{I⊗I,I}` and `a•_{I,I,I}` are casts). Mirror of
`stbs_botWord_unit`. -/
theorem stbsm_botWord_unit : stbsm_botWord (unitObj B) (unitObj B) (unitObj B) = 𝟙 _ := by
  simp only [stbsm_botWord, braid_unit_snd, assocInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `Ρ' ⊙ a• = Λ' ⊙ a•` as 1-cells (`Ξ' ▷ a•` is a cast), and `Λ' ⊙ a•` is the composite of the two mirrored bottom words.
Mirror of `stbs_tgtA_eq`. -/
theorem stbsm_tgtA_eq (X Y Z : B) : threeBlockTgtA' X Y Z = stbsm_botWord Y Z X ≫ stbsm_botWord X Y Z := by
  have h := (isCast_threeBlockXiIso' X Y Z).choose
  simp only [threeBlockSrc', threeBlockTgt'] at h
  simp only [threeBlockTgtA', threeBlockTgt', stbsm_botWord, ← h, Bicategory.Strict.assoc]

/-- Mirror of `stbs_tgtA_unit`. -/
theorem stbsm_tgtA_unit : threeBlockTgtA' (unitObj B) (unitObj B) (unitObj B) = 𝟙 _ := by
  rw [stbsm_tgtA_eq, stbsm_botWord_unit, Bicategory.Strict.comp_id]

/-- The level identity: the two mirrored bottom cells of a level, erased, paste to the mirrored top cell of that level.
Mirror of `stbs_level`. -/
theorem stbsm_level {X X' Y Y' Z Z' a z : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (u : a ⟶ (Z ⊗ X) ⊗ Y)
    {L₁ : a ⟶ (Y ⊗ Z) ⊗ X} (hL : L₁ = u ≫ stbsm_botWord Y Z X) (R : (X' ⊗ Y') ⊗ Z' ⟶ z)
    {R₂ : (Y' ⊗ Z') ⊗ X' ⟶ z} (hR₂ : R₂ = stbsm_botWord X' Y' Z' ≫ R)
    (h₁ : L₁ ≫ ((((g ⊗ₘ h) ⊗ₘ f) ≫ stbsm_botWord X' Y' Z') ≫ R) =
      u ≫ ((stbsm_botWord Y Z X ≫ ((g ⊗ₘ h) ⊗ₘ f)) ≫ R₂))
    (h₂ : L₁ ≫ ((stbsm_botWord X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ R) =
      u ≫ ((threeBlockTgtA' X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ R))
    (h₃ : u ≫ ((((h ⊗ₘ f) ⊗ₘ g) ≫ threeBlockTgtA' X' Y' Z') ≫ R) =
      u ≫ ((((h ⊗ₘ f) ⊗ₘ g) ≫ stbsm_botWord Y' Z' X') ≫ R₂))
    {T : a ⟶ z} (t : u ≫ ((((h ⊗ₘ f) ⊗ₘ g) ≫ stbsm_botWord Y' Z' X') ≫ R₂) ⟶ T) :
    L₁ ◁ ((stbsm_botNat f g h).inv ▷ R) ≫ eqToHom h₁ ≫ u ◁ ((stbsm_botNat g h f).inv ▷ R₂) ≫ t =
      eqToHom h₂ ≫ u ◁ ((stbsm_tgtNat h f g).inv ▷ R) ≫ eqToHom h₃ ≫ t := by
  subst hL hR₂
  rw [stbsm_tgtNat_inv]
  simp only [stbsm_srcNat, stbsm_botNat, threeBlockSrcNat', compNat, threeBlockXiIsoA', Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, whiskerRightIso_hom, stbsm_botWord,
    threeBlockTgtA', threeBlockTgt', threeBlockSrcA', threeBlockSrc', whiskerRight_comp,
    (isCast_threeBlockXiIso' _ _ _).eq_eqToHom, (isCast_threeBlockXiIso' _ _ _).inv.eq_eqToHom,
    (isCast_assocInvNat _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerLeft, whisker_assoc, whiskerLeft_comp,
    comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! The strand and unit cells of G2's mirrored three-block residue module are casts (private: G2 proves them inside its
residue theorems; these copies serve this module only). -/

/-- **(C°)** `T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2` (the node's steps S3°, S5°-S8° for the intrinsic mirrored swaps).
Mirror of `stbs_intrinsic_compose`. -/
theorem stbsm_intrinsic_compose :
    (stbsm_swapTopIntrinsic dR dS dP M N Q).hom =
      (stbsm_swapBotIntrinsic dR dS dP M N Q).hom ≫ (stbsm_swapBotIntrinsic dS dP dR N Q M).hom := by
  simp only [stbsm_swapTopIntrinsic, stbsm_swapBotIntrinsic, bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    id_whiskerRight,
    (stbsm_isCast_unitSwapTopPreMirror (B := B)).eq_eqToHom, (stbsm_isCast_unitSwapTopSufMirror (B := B)).eq_eqToHom,
    (stbsm_isCast_swapTopBlockMirror _ _ _ _ _ _).eq_eqToHom,
    (stbsm_isCast_unitSwapBotPreMirror (B := B)).eq_eqToHom, (stbsm_isCast_unitSwapBotSufMirror (B := B)).eq_eqToHom,
    (stbsm_isCast_swapBotBlockMirror _ _ _ _ _ _).eq_eqToHom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans, eqToHom_refl, eqToHom_trans_assoc]
  refine (stbs_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (stbsm_botNat dR.coev dS.coev dP.coev).inv (stbsm_botNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)).inv
    (stbsm_botNat dS.ev dP.ev dR.ev).inv (stbsm_botNat dS.coev dP.coev dR.coev).inv
    (stbsm_botNat (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M)).inv (stbsm_botNat dP.ev dR.ev dS.ev).inv
    (stbsm_tgtNat dP.coev dR.coev dS.coev).inv (stbsm_tgtNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).inv
    (stbsm_tgtNat dR.ev dS.ev dP.ev).inv
    stbsm_botWord_unit stbsm_botWord_unit
    ((Bicategory.Strict.assoc _ _ _).trans (stbsm_isCast_swapBotBlockMirror R dR.dual P dP.dual S dS.dual).choose)
    ((Bicategory.Strict.assoc _ _ _).trans (stbsm_isCast_swapBotBlockMirror S dS.dual R dR.dual P dP.dual).choose)
    stbsm_tgtA_unit stbsm_tgtA_unit (stbsm_tgtA_eq _ _ _) (stbsm_tgtA_eq _ _ _) (stbsm_tgtA_eq _ _ _)
    ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ _).symm
  · intro T k₁ k₂ k₃ t
    exact stbsm_level dR.coev dS.coev dP.coev (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      (by rw [stbsm_botWord_unit, Bicategory.Strict.comp_id]) _ rfl k₁ k₂ k₃ t
  · intro T k₁ k₂ k₃ t
    exact stbsm_level (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev))
      (by simp only [Bicategory.Strict.assoc]) _ rfl k₁ k₂ k₃ t
  · intro T k₁ k₂ k₃ t
    exact stbsm_level dS.ev dP.ev dR.ev
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫
        (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual)
      (by simp only [Bicategory.Strict.assoc]) _ (by rw [stbsm_botWord_unit, Bicategory.Strict.id_comp]) k₁ k₂ k₃ t
end Cattrace.ShadowDatum
