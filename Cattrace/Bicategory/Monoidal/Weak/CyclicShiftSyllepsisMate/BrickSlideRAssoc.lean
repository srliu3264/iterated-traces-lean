import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# BRK-A′ᵐ: the slide of a RIGHT strand across `a` is the mate of its slide across `a•`

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the
unrenamed twin at LA's argument list, beside BrickSlideRightStrand). LA's BRK-A′ (`braid_slide_assocInv_eq_mate S Y Z W`, BrickSlideAssocInv, md5
91e923c9) writes the first-slot slide across `a•_{Y,Z,W}` as the mate of the slide across `a_{Y,Z,W}`. The mirror node's strands slide from the right, and
its axiom instance BRK-Aᵐ (`braid_slideR_assocInv_eq_blocks`, Stay's (3,1)) is about `a•`; so the slide across `a` is the mate: the naturality 2-cell of
the braiding at `(a_{W,Z,Y}, U_S)` is the naturality at `(a•_{W,Z,Y}, U_S)` inverted and dressed by the adjoint equivalence `a• ⊣ a`
(`assocInvAdj W Z Y`: unit `(assocCounit W Z Y)⁻¹`, counit `(assocUnit W Z Y)⁻¹`) under the two whiskers. The statement is the letterwise mirror of LA's
(`assoc ↔ assocInv`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerRightEquivUnit η S ↦ whiskerLeftEquivUnit S ηᵐ`, `whiskerLeftEquivCounit S ε ↦
whiskerRightEquivCounit εᵐ S`, `assocUnit Y Z W ↦ (assocCounit W Z Y).symm`, `assocCounit Y Z W ↦ (assocUnit W Z Y).symm`; BB's `cs/s3/gm.py`).

Proof: the landed second-slot mate lemma `braidNat_inv_eq_vmate_snd_weak` (CyclicShiftMirrorSyllepsisMate/Region5t, the twin of CR's
`braidNat_inv_eq_vmate_weak`) at `e = a•_{W,Z,Y}`, `e' = a_{W,Z,Y}`, `ηe = (assocCounit W Z Y).symm`, `εe = (assocUnit W Z Y).symm`, whose left triangle is
`(assocInvAdj W Z Y).left_triangle_explicit` (definitionally: `assocInvAdj_unit`, `assocInvAdj_counit` are `rfl`); then `vmate_hom` and `bicategory`, as LA's.
Binder `[BraidedMonoidalBicategoryStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **BRK-A′ᵐ.** `braidNat a_{W,Z,Y} (𝟙 S)` — the slide of the RIGHT strand `S` across `a_{W,Z,Y}` — is `(braidNat a•_{W,Z,Y} (𝟙 S))⁻¹` dressed by the
unit of `U_S ⊗ a• ⊣ U_S ⊗ a` behind (`whiskerLeftEquivUnit S (assocCounit W Z Y).symm`) and the counit of `a• ⊗ U_S ⊣ a ⊗ U_S` in front
(`whiskerRightEquivCounit (assocUnit W Z Y).symm S`). The letterwise mirror of LA's `braid_slide_assocInv_eq_mate S Y Z W` at the same arguments. -/
theorem braid_slideR_assoc_eq_mate (S Y Z W : B) :
    (braidNat (assoc W Z Y) (𝟙 S)).hom = (𝟙 _ ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 S) ≫ braid (W ⊗ (Z ⊗ Y)) S) ◁ (whiskerLeftEquivUnit S ((assocCounit W Z Y).symm)).hom ⊗≫
      (assoc W Z Y ⊗ₘ 𝟙 S) ◁ ((braidNat (assocInv W Z Y) (𝟙 S)).inv ▷ (𝟙 S ⊗ₘ assoc W Z Y)) ⊗≫
      (whiskerRightEquivCounit ((assocUnit W Z Y).symm) S).hom ▷ (braid ((W ⊗ Z) ⊗ Y) S ≫ (𝟙 S ⊗ₘ assoc W Z Y)) ⊗≫
      𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 S) ≫ braid (W ⊗ (Z ⊗ Y)) S ⟶
      braid ((W ⊗ Z) ⊗ Y) S ≫ (𝟙 S ⊗ₘ assoc W Z Y)) := by
  rw [braidNat_inv_eq_vmate_snd_weak S (assocCounit W Z Y).symm (assocUnit W Z Y).symm
      (assocInvAdj W Z Y).left_triangle_explicit, vmate_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
