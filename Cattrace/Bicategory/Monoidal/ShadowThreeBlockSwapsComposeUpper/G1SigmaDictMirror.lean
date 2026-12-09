import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1IntrinsicMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1SigmaDict
import Cattrace.Bicategory.Monoidal.Quasistrict

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The Σ-dictionary of the mirrored swaps (G1, lem_shadow_three_block_swaps_compose_upper)

The mirror of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1SigmaDict`, declaration for declaration.
Under the quasistrict ruling the only non-cast cells of the mirrored swaps `σ°` (`sigmaMirror`: (s1°), (s2°), (s4°)) and
of the intrinsic mirrored swaps `T°` (`stbsm_botNat`, `stbsm_tgtNat`) are the pseudonaturality cells of the braiding at
two letters, `braidNat f g`; the generic rows writing `braidNat f g` as the interchanger under the braiding
(`stbs_braidNat_hom_eq`, `stbs_braidNat_inv_eq`) are side-free and come from the lower module, imported here for the
mirror transport modules, not restated.
This module states the erased spelling (`eqToHom ≫ atom ≫ eqToHom`, convention C1 of `NecklaceSigma.Tensorator`) of
the inverses of the level cells `stbsm_botNat`, `stbsm_tgtNat`: their associator cells (`assocNat`, `assocInvNat`) are
casts, so each is one `braidNat` whiskered, between casts.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Levels

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- The 1-cell equations of the erased level cells. Mirror of `stbs_botNat_src_eq`. -/
theorem stbsm_botNat_src_eq :
    stbsm_botWord X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) = (braid (Y ⊗ Z) X ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫ assocInv X' Y' Z' := by
  simp only [stbsm_botWord, Bicategory.Strict.assoc, tensorHom_assoc_comp_assocInv]
/-- Mirror of `stbs_botNat_tgt_eq`. -/
theorem stbsm_botNat_tgt_eq :
    (((g ⊗ₘ h) ⊗ₘ f) ≫ braid (Y' ⊗ Z') X') ≫ assocInv X' Y' Z' = ((g ⊗ₘ h) ⊗ₘ f) ≫ stbsm_botWord X' Y' Z' := by
  simp only [stbsm_botWord, Bicategory.Strict.assoc]

/-- `(stbsm_botNat f g h).inv` erased: one braidNat (at the compound letter `g ⊗ h` and the letter `f`) whiskered by
the inverse associator, between casts. Mirror of `stbs_botNat_inv_eq`. -/
theorem stbsm_botNat_inv_eq :
    (stbsm_botNat f g h).inv =
      eqToHom (stbsm_botNat_src_eq f g h) ≫ (braidNat (g ⊗ₘ h) f).inv ▷ assocInv X' Y' Z' ≫
        eqToHom (stbsm_botNat_tgt_eq f g h) := by
  simp only [stbsm_botNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    (isCast_assocInvNat _ _ _).inv.eq_eqToHom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- Mirror of `stbs_tgtNat_src_eq`. -/
theorem stbsm_tgtNat_src_eq :
    threeBlockTgtA' X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) =
      (assoc Z X Y ≫ ((braid Z (X ⊗ Y) ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ assoc X' Y' Z')) ≫ assocInv X' Y' Z' := by
  simp only [threeBlockTgtA', threeBlockTgt', Bicategory.Strict.assoc, reassoc_of% (assoc_comp_assocInv X Y Z),
    reassoc_of% (assoc_comp_assocInv X' Y' Z'), Bicategory.Strict.id_comp, assoc_comp_assocInv, Bicategory.Strict.comp_id]
/-- Mirror of `stbs_tgtNat_tgt_eq`. -/
theorem stbsm_tgtNat_tgt_eq :
    (assoc Z X Y ≫ (((h ⊗ₘ (f ⊗ₘ g)) ≫ braid Z' (X' ⊗ Y')) ≫ assoc X' Y' Z')) ≫ assocInv X' Y' Z' =
      ((h ⊗ₘ f) ⊗ₘ g) ≫ threeBlockTgtA' X' Y' Z' := by
  simp only [threeBlockTgtA', threeBlockTgt', Bicategory.Strict.assoc, reassoc_of% (assoc_comp_assocInv X' Y' Z'),
    Bicategory.Strict.id_comp, assoc_comp_assocInv, Bicategory.Strict.comp_id, reassoc_of% (tensorHom_assoc_comp_assoc h f g)]

/-- `(stbsm_tgtNat h f g).inv` erased: one braidNat (at the letter `h` and the compound letter `f ⊗ g`) under `a` and
whiskered by `a` and `a•`, between casts. Mirror of `stbs_tgtNat_inv_eq`. -/
theorem stbsm_tgtNat_inv_eq :
    (stbsm_tgtNat h f g).inv =
      eqToHom (stbsm_tgtNat_src_eq f g h) ≫
        (assoc Z X Y ◁ ((braidNat h (f ⊗ₘ g)).inv ▷ assoc X' Y' Z')) ▷ assocInv X' Y' Z' ≫
        eqToHom (stbsm_tgtNat_tgt_eq f g h) := by
  simp only [stbsm_tgtNat, threeBlockTgtNat', compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    (isCast_assocNat _ _ _).inv.eq_eqToHom, (isCast_assocInvNat _ _ _).inv.eq_eqToHom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end Levels

end Cattrace.BraidedMonoidalBicategory
