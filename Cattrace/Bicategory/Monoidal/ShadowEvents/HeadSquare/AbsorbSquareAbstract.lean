import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The absorption square of the head square, as a pasting in any bicategory

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02), over an ARBITRARY bicategory, with Mathlib only. The
absorption square — marked (LC) in the declaration docstring — is the proposition `ShadowEventsUpper.HeadAbsorbSquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`.

`absorb_abs`. The letters: 1-cells `r : o ⟶ p`, `βb : p ⟶ p`, `cc : p ⟶ q`, `cc' : p ⟶ q'`, `b1 : q ⟶ q'`, `X : q ⟶ s`, `X' : q' ⟶ s'`,
`β : s ⟶ s'`, `U : p ⟶ s`, `U' : p ⟶ s'`; 2-cells `βi : r ⊙ βb ⟶ r`, `nC : cc ⊙ b1 ⟶ βb ⊙ cc'`, `nX : X ⊙ β ⟶ b1 ⊙ X'`,
`nU : U ⊙ β ⟶ βb ⊙ U'`, `ρ : (r ⊙ cc ⊙ X) ⊙ β ⟶ r ⊙ cc' ⊙ X'`, `ab : (r ⊙ U) ⊙ β ⟶ r ⊙ U'`; isomorphisms `A : U ≅ cc ⊙ X`,
`A' : U' ≅ cc' ⊙ X'`. From the three hypotheses

* `hcomp : nU = A ; nX ; nC ; A'⁻¹` (the square at the composites is the pasting of the two squares between `A` and `A'⁻¹`),
* `hρ : ρ = nX ; nC ; βi`,
* `hab : ab = nU ; βi`,

each cell whiskered at its place, the theorem concludes `ρ = A⁻¹ ; ab ; A'`.

In the application (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.AbsorbSquare`) `r` is `R•_I`, the adjoint inverse of the
right unitor at the unit 0-cell, `βb` the braiding `b_{I,I}`, `βi` the unit cell `braidUnitRunitInvIso`, `cc`, `cc'` the two sources
in the two orders, `X`, `X'` the boxes in the two orders, `b1`, `β` the block crossings behind the sources and behind the boxes,
`U`, `U'` the sources with the boxes read in, `nC`, `nX`, `nU` pseudonaturality cells of the braiding, `A`, `A'` tensorators.

**The class.** Any bicategory; no monoidal structure.

**Proof.** Rewriting by the three hypotheses; two cancellations (`A⁻¹ ; A`, `A'⁻¹ ; A'`) and one rewriting by the interchange law
`whisker_exchange` (`βi` against `A'⁻¹`); the tactic `bicategory`.

**Source.** No document states it; it is the abstract form of a pasting of this formalization.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.KappaHeadAbsorbAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **(LC), abstractly.** -/
theorem absorb_abs {o p q q' s s' : C} {r : o ⟶ p} {βb : p ⟶ p} {cc : p ⟶ q} {cc' : p ⟶ q'} {b1 : q ⟶ q'}
    {X : q ⟶ s} {X' : q' ⟶ s'} {β : s ⟶ s'} {U : p ⟶ s} {U' : p ⟶ s'}
    (βi : r ≫ βb ⟶ r) (nC : cc ≫ b1 ⟶ βb ≫ cc') (nX : X ≫ β ⟶ b1 ≫ X') (nU : U ≫ β ⟶ βb ≫ U')
    (A : U ≅ cc ≫ X) (A' : U' ≅ cc' ≫ X') (ρ : (r ≫ cc ≫ X) ≫ β ⟶ r ≫ cc' ≫ X') (ab : (r ≫ U) ≫ β ⟶ r ≫ U')
    (hcomp : nU = 𝟙 _ ⊗≫ A.hom ▷ β ⊗≫ cc ◁ nX ⊗≫ nC ▷ X' ⊗≫ βb ◁ A'.inv ⊗≫ 𝟙 _)
    (hρ : ρ = 𝟙 _ ⊗≫ (r ≫ cc) ◁ nX ⊗≫ r ◁ nC ▷ X' ⊗≫ βi ▷ (cc' ≫ X') ⊗≫ 𝟙 _)
    (hab : ab = 𝟙 _ ⊗≫ r ◁ nU ⊗≫ βi ▷ U' ⊗≫ 𝟙 _) :
    ρ = 𝟙 _ ⊗≫ (r ◁ A.inv) ▷ β ⊗≫ ab ⊗≫ r ◁ A'.hom ⊗≫ 𝟙 _ := by
  rw [hρ, hab, hcomp]
  calc _ = 𝟙 _ ⊗≫ r ◁ (A.inv ≫ A.hom) ▷ β ⊗≫ (r ≫ cc) ◁ nX ⊗≫ r ◁ nC ▷ X' ⊗≫ βi ▷ (cc' ≫ X') ⊗≫
          r ◁ (A'.inv ≫ A'.hom) ⊗≫ 𝟙 (r ≫ cc' ≫ X') := by
        rw [A.inv_hom_id, A'.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ r ◁ (A.inv ≫ A.hom) ▷ β ⊗≫ (r ≫ cc) ◁ nX ⊗≫ r ◁ nC ▷ X' ⊗≫ ((r ≫ βb) ◁ A'.inv ≫ βi ▷ U') ⊗≫
          r ◁ A'.hom ⊗≫ 𝟙 (r ≫ cc' ≫ X') := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        bicategory

end Cattrace.KappaHeadAbsorbAbstract
