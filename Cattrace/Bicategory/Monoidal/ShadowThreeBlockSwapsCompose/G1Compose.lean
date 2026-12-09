import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Intrinsic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Core
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportA
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportB

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit closures of this module elaborate through the weak-class projections and exceed the default heartbeats
-- (`stbs_isCast_swapTopBlock`, l. 97: whnf timeout at 200000). Proof budget only; no statement changes.
set_option maxHeartbeats 1000000

/-!
# `T^{top}_1 = T^{bot}_1 ; T^{bot}_2` (G1, lem_shadow_three_block_swaps_compose_lower, steps S3, S5-S8)

The intrinsic swaps of `G1Intrinsic` compose: `stbs_intrinsic_compose`. Under the quasistrict ruling every cell of the
three intrinsic swaps other than the nine level cells (the naturality cells of the braiding words at the coevaluations,
the boxes and the evaluations) is a cast: the unit cells `unitSwapTopPre/Suf`, `unitSwapBotPre/Suf` and the strand cells
`swapTopBlock`, `swapBotBlock` of G2's `Cattrace.Paper.ThreeBlockCyclicShiftCompat` (their leaves are G2's
`ThreeBlockCyclicShiftCompatCasts`: `isCast_cyclicShiftBraid`, `isCast_rebracketPre/PostA/PostB`,
`isCast_braidUnitLunitInvIso`, `isCast_braidUnitLunitIso`, `isCast_lunitInvUnitSplit`, `isCast_lunitUnitMerge`), and
`Ξ ▷ a` (`isCast_threeBlockXiIso`). So each side erases (`simp`, the casts to `eqToHom`) to the normal form
`eqToHom ≫ atom ≫ eqToHom ≫ …` with three (left) and six (right) level atoms, and the generic `stbs_core` of `G1Core`
sorts the six into the three level pairs and replaces each pair by the level identity `stbs_level`: the pasting of the two
bottom naturality cells of a level is the Λ-naturality cell `threeBlockSrcNat`, which the modification axiom of `Ξ`
(`threeBlockXi_naturality`, `G1Intrinsic.stbs_srcNat_hom`) turns into the Ρ-naturality cell of the top swap.

This discharges the node's step S7 (the strand-level residue, G2's `threeBlockSwapsResidue` with its prefix and suffix)
by the cast kit directly: the strand cells are casts, so no residue theorem is cited.

Method note: on the erased goal every kabstract-based tactic (`rw`, `generalize`) runs past 200 s — the default-transparency
unfolding of the atoms' definitions on the failing candidate subterms — so all rewriting is done inside the generic
`stbs_core` on variables, and the instance is one `refine`, whose unification against the big goal is structural.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem stbs_botWord_unit : stbs_botWord (unitObj B) (unitObj B) (unitObj B) = 𝟙 _ := by
  simp only [stbs_botWord, braid_unit_fst, assoc_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `Ρ ⊙ a = Λ ⊙ a` as 1-cells (`Ξ ▷ a` is a cast), and `Λ ⊙ a` is the composite of the two bottom words. -/
theorem stbs_tgtA_eq (X Y Z : B) : threeBlockTgtA X Y Z = stbs_botWord Z X Y ≫ stbs_botWord X Y Z := by
  have h := (isCast_threeBlockXiIso X Y Z).choose
  simp only [threeBlockSrc, threeBlockTgt] at h
  simp only [threeBlockTgtA, threeBlockTgt, stbs_botWord, ← h, threeBlockSrc, Bicategory.Strict.assoc]

theorem stbs_tgtA_unit : threeBlockTgtA (unitObj B) (unitObj B) (unitObj B) = 𝟙 _ := by
  rw [stbs_tgtA_eq, stbs_botWord_unit, Bicategory.Strict.comp_id]

theorem stbs_level {X X' Y Y' Z Z' a z : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (u : a ⟶ Y ⊗ (Z ⊗ X))
    {L₁ : a ⟶ Z ⊗ (X ⊗ Y)} (hL : L₁ = u ≫ stbs_botWord Z X Y) (R : X' ⊗ (Y' ⊗ Z') ⟶ z)
    {R₂ : Z' ⊗ (X' ⊗ Y') ⟶ z} (hR₂ : R₂ = stbs_botWord X' Y' Z' ≫ R)
    (h₁ : L₁ ≫ (((h ⊗ₘ (f ⊗ₘ g)) ≫ stbs_botWord X' Y' Z') ≫ R) = u ≫ ((stbs_botWord Z X Y ≫ (h ⊗ₘ (f ⊗ₘ g))) ≫ R₂))
    (h₂ : L₁ ≫ ((stbs_botWord X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫ R) = u ≫ ((threeBlockTgtA X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫ R))
    (h₃ : u ≫ (((g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockTgtA X' Y' Z') ≫ R) = u ≫ (((g ⊗ₘ (h ⊗ₘ f)) ≫ stbs_botWord Z' X' Y') ≫ R₂))
    {T : a ⟶ z} (t : u ≫ (((g ⊗ₘ (h ⊗ₘ f)) ≫ stbs_botWord Z' X' Y') ≫ R₂) ⟶ T) :
    L₁ ◁ ((stbs_botNat f g h).inv ▷ R) ≫ eqToHom h₁ ≫ u ◁ ((stbs_botNat h f g).inv ▷ R₂) ≫ t =
      eqToHom h₂ ≫ u ◁ ((stbs_tgtNat g h f).inv ▷ R) ≫ eqToHom h₃ ≫ t := by
  subst hL hR₂
  rw [stbs_tgtNat_inv]
  simp only [stbs_srcNat, stbs_botNat, threeBlockSrcNat, compNat, threeBlockXiIsoA, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, stbs_botWord,
    threeBlockTgtA, threeBlockTgt, threeBlockSrcA, threeBlockSrc, whiskerRight_comp,
    (isCast_threeBlockXiIso _ _ _).eq_eqToHom, (isCast_threeBlockXiIso _ _ _).inv.eq_eqToHom, (isCast_assocNat _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerLeft, whisker_assoc, whiskerLeft_comp,
    comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! The strand and unit cells of G2's three-block residue module are casts (private: G2 states them for its residue
theorems; these copies serve this module only). -/

/-- **(C)** `T^{top}_1 = T^{bot}_1 ; T^{bot}_2` (the node's steps S3, S5-S8 for the intrinsic swaps). -/
theorem stbs_intrinsic_compose :
    (stbs_swapTopIntrinsic dR dS dP M N Q).hom =
      (stbs_swapBotIntrinsic dR dS dP M N Q).hom ≫ (stbs_swapBotIntrinsic dS dP dR N Q M).hom := by
  simp only [stbs_swapTopIntrinsic, stbs_swapBotIntrinsic, bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight,
    (stbs_isCast_unitSwapTopPre (B := B)).eq_eqToHom, (stbs_isCast_unitSwapTopSuf (B := B)).eq_eqToHom, (stbs_isCast_swapTopBlock _ _ _ _ _ _).eq_eqToHom,
    (stbs_isCast_unitSwapBotPre (B := B)).eq_eqToHom, (stbs_isCast_unitSwapBotSuf (B := B)).eq_eqToHom, (stbs_isCast_swapBotBlock _ _ _ _ _ _).eq_eqToHom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans, eqToHom_refl, eqToHom_trans_assoc]
  refine (stbs_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (stbs_botNat dP.coev dS.coev dR.coev).inv (stbs_botNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv
    (stbs_botNat dR.ev dP.ev dS.ev).inv (stbs_botNat dR.coev dP.coev dS.coev).inv
    (stbs_botNat (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)).inv (stbs_botNat dS.ev dR.ev dP.ev).inv
    (stbs_tgtNat dS.coev dR.coev dP.coev).inv (stbs_tgtNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv
    (stbs_tgtNat dP.ev dS.ev dR.ev).inv
    stbs_botWord_unit stbs_botWord_unit ((Bicategory.Strict.assoc _ _ _).trans (stbs_isCast_swapBotBlock R dR.dual P dP.dual S dS.dual).choose)
    ((Bicategory.Strict.assoc _ _ _).trans (stbs_isCast_swapBotBlock S dS.dual R dR.dual P dP.dual).choose)
    stbs_tgtA_unit stbs_tgtA_unit (stbs_tgtA_eq _ _ _) (stbs_tgtA_eq _ _ _) (stbs_tgtA_eq _ _ _)
    ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ _).symm
  · intro T k₁ k₂ k₃ t
    exact stbs_level dP.coev dS.coev dR.coev (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)))
      (by rw [stbs_botWord_unit, Bicategory.Strict.comp_id]) _ rfl k₁ k₂ k₃ t
  · intro T k₁ k₂ k₃ t
    exact stbs_level (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)))
      (by simp only [Bicategory.Strict.assoc]) _ rfl k₁ k₂ k₃ t
  · intro T k₁ k₂ k₃ t
    exact stbs_level dR.ev dP.ev dS.ev
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
        ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ≫ cyclicShiftThree P dP.dual S dS.dual R dR.dual)
      (by simp only [Bicategory.Strict.assoc]) _ (by rw [stbs_botWord_unit, Bicategory.Strict.id_comp]) k₁ k₂ k₃ t
end Cattrace.ShadowDatum
