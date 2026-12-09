import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.VerticalMate

/-! # `a•`'s naturality cell as the vertical mate of `a`'s — the `_weak` twin of `assocInvNat_symm_eq_vmate`

Toolkit brick (G3 hand DC, for G2; no DAG node). `assocInvNat_symm_eq_vmate_weak` is the twin, under `[MonoidalBicategoryWeak B]`,
of `Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.TransportTopJunction.assocInvNat_symm_eq_vmate`, whose
section is bound `[SymmetricMonoidalBicategoryWeak B]`: the same statement text and the same proof (`eq_vmate_of_whiskerRight`
from `assocCounit_isModif` and the right triangle of the component equivalence `a ⊣ a•`), which use nothing of the braiding.

**Why a twin and not the original.** The weak chains (UE's `pentRev_associahedron` plan: MF's L3 and the L4/L5 bricks) are
bound `[MonoidalBicategoryWeak B]` and cannot import a Symmetric-bound statement; the fact was so far re-proved privately in
every module that needed it (`EvalGenMirrorShiftAssoc.assocInvNat_symm_eq_vmate_dc`, `SortBotLevelsCoevUnitTensorPentMirrorAxiom`
l. 106). This module makes one public copy. The suffix `_weak` keeps it from clashing with the Symmetric-bound original when both
are imported (the UnitLoop `_weak` twins' convention); the two merge when TransportTopJunction's section is re-bound.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `a•`'s naturality cell is the vertical mate of `a`'s, along the counit at the source and the unit at the target
(`eq_vmate_of_whiskerRight` from `assocCounit_isModif` and the right triangle of the component equivalence). The `_weak` twin
(binder `[MonoidalBicategoryWeak B]`) of TransportTopJunction's `assocInvNat_symm_eq_vmate` (`[SymmetricMonoidalBicategoryWeak B]`);
statement and proof verbatim. -/
theorem assocInvNat_symm_eq_vmate_weak {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).symm =
      vmate (assocCounit X Y Z) (assocUnit X' Y' Z') (assocNat f g h).symm := by
  apply eq_vmate_of_whiskerRight (assocCounit X Y Z) (assocUnit X' Y' Z') (assocCounit X' Y' Z')
  · exact (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X', Y', Z')).right_triangle_hom
  · have e := (assocCounit_isModif f g h).eq
    rw [idNat_hom, compNat_hom] at e
    have e' : (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom =
        (α_ _ _ _).inv ≫ (assocInvNat f g h).hom ▷ assoc X' Y' Z' ≫ (α_ _ _ _).hom ≫
          assocInv X Y Z ◁ (assocNat f g h).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
          (λ_ _).hom ≫ (ρ_ _).inv := by
      rw [← cancel_mono ((ρ_ _).hom ≫ (λ_ _).inv)]
      simp only [Category.assoc] at e ⊢
      rw [e]
      simp
    simp only [Iso.symm_hom, Iso.symm_inv]
    rw [e']
    simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

end Cattrace.MonoidalBicategory
