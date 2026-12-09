import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Intrinsic
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator

/-!
# The Σ-dictionary of the swaps (G1, lem_shadow_three_block_swaps_compose_lower)

Under the quasistrict ruling the only non-cast cells of the swaps `σ` (`sigmaLower`: (s1), (s2), (s4)) and of the intrinsic
swaps `T` (`stbs_botNat`, `stbs_tgtNat`) are the pseudonaturality cells of the braiding at two letters, `braidNat f g`, and
Schommer-Pries's Lemma 2.29 (`braidNat_eq_interchanger`) writes each as the interchanger `Σ_{g,f}` under the braiding,
between casts; with T1 (`blockInterchange_symm_eq_interchanger`) the interchanger is the landed `blockInterchange g f`
read backwards. This module states those normal forms in the erased spelling the transport proofs use (`eqToHom ≫ atom ≫
eqToHom`, convention C1 of `NecklaceSigma.Tensorator`): the hom and inv of `braidNat f g`, and the inv of the level cells
`stbs_botNat`, `stbs_tgtNat` (their associator cells are casts), each as one braidNat whiskered.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section BraidNat

variable {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')

/--- `b_{(f,g)}` is the interchanger `blockInterchange g f` (the inverse of Gray.lean's `Σ_{g,f}`) under `b_{X,Y}`, between casts
(Schommer-Pries's Lemma 2.29 and T1). -/
theorem stbs_braidNat_hom_eq :
    (braidNat f g).hom =
      eqToHom (tensorHom_comp_braid_split f g) ≫ braid X Y ◁ (blockInterchange g f).hom ≫
        eqToHom (braid_comp_split_tensorHom f g) := by
  rw [braidNat_hom_eq_interchanger, ← blockInterchange_symm_eq_interchanger]; rfl

/-- `b_{(f,g)}⁻¹` is `blockInterchange g f` read backwards, under `b_{X,Y}`, between casts. -/
theorem stbs_braidNat_inv_eq :
    (braidNat f g).inv =
      eqToHom (braid_comp_split_tensorHom f g).symm ≫ braid X Y ◁ (blockInterchange g f).inv ≫
        eqToHom (tensorHom_comp_braid_split f g).symm := by
  have h : braidNat f g = eqToIso (tensorHom_comp_braid_split f g) ≪≫ whiskerLeftIso (braid X Y) (blockInterchange g f) ≪≫
      eqToIso (braid_comp_split_tensorHom f g) := Iso.ext (by simpa using stbs_braidNat_hom_eq f g)
  rw [h]; simp

end BraidNat

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Levels

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- The 1-cell equations of the erased level cells. -/
theorem stbs_botNat_src_eq :
    stbs_botWord X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) = (braid Z (X ⊗ Y) ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ assoc X' Y' Z' := by
  simp only [stbs_botWord, Bicategory.Strict.assoc, tensorHom_assoc_comp_assoc]
theorem stbs_botNat_tgt_eq :
    ((h ⊗ₘ (f ⊗ₘ g)) ≫ braid Z' (X' ⊗ Y')) ≫ assoc X' Y' Z' = (h ⊗ₘ (f ⊗ₘ g)) ≫ stbs_botWord X' Y' Z' := by
  simp only [stbs_botWord, Bicategory.Strict.assoc]

/-- `(stbs_botNat f g h).inv` erased: one braidNat (at the letter `h` and the compound letter `f ⊗ g`) whiskered by the
associator, between casts. -/
theorem stbs_botNat_inv_eq :
    (stbs_botNat f g h).inv =
      eqToHom (stbs_botNat_src_eq f g h) ≫ (braidNat h (f ⊗ₘ g)).inv ▷ assoc X' Y' Z' ≫
        eqToHom (stbs_botNat_tgt_eq f g h) := by
  simp only [stbs_botNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    (isCast_assocNat _ _ _).inv.eq_eqToHom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans]

theorem stbs_tgtNat_src_eq :
    threeBlockTgtA X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) =
      (assocInv Y Z X ≫ ((braid (Y ⊗ Z) X ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫ assocInv X' Y' Z')) ≫ assoc X' Y' Z' := by
  simp only [threeBlockTgtA, threeBlockTgt, Bicategory.Strict.assoc, assocInv_comp_assoc, Bicategory.Strict.comp_id]
theorem stbs_tgtNat_tgt_eq :
    (assocInv Y Z X ≫ ((((g ⊗ₘ h) ⊗ₘ f) ≫ braid (Y' ⊗ Z') X') ≫ assocInv X' Y' Z')) ≫ assoc X' Y' Z' =
      (g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockTgtA X' Y' Z' := by
  simp only [threeBlockTgtA, threeBlockTgt, Bicategory.Strict.assoc, assocInv_comp_assoc, Bicategory.Strict.comp_id,
    reassoc_of% (tensorHom_assoc_comp_assocInv g h f)]

/-- `(stbs_tgtNat g h f).inv` erased: one braidNat (at the compound letter `g ⊗ h` and the letter `f`) under `a•` and
whiskered by `a•` and `a`, between casts. -/
theorem stbs_tgtNat_inv_eq :
    (stbs_tgtNat g h f).inv =
      eqToHom (stbs_tgtNat_src_eq f g h) ≫
        (assocInv Y Z X ◁ ((braidNat (g ⊗ₘ h) f).inv ▷ assocInv X' Y' Z')) ▷ assoc X' Y' Z' ≫
        eqToHom (stbs_tgtNat_tgt_eq f g h) := by
  simp only [stbs_tgtNat, threeBlockTgtNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    (isCast_assocNat _ _ _).inv.eq_eqToHom, (isCast_assocInvNat _ _ _).inv.eq_eqToHom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Levels

end Cattrace.BraidedMonoidalBicategory
