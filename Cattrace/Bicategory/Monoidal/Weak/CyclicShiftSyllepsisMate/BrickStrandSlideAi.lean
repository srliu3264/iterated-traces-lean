import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocFree
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideA
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAiMate

/-!
# The slide identity of type A′: a strand with open block passes `a•_{P,Q,T}` (statement)

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md` §3
and ruling "cut by slide type"; proof: a G3 hand on loan), generic in `X P Q T`. The letter slide `braidNat (𝟙 X) (assocInv P Q T)` moves the
CLOSED block crossing of `X` across the inverse associator; between the two generic openings of the block (`strandBlockOpenL` before,
`strandBlockOpenR` after; BrickStrandSlideCells) it is the slide cell `strandSlideAssocInv X P Q T` (eleven frame cells on the open words).

**Proof (words).** By BRK-A′ (`braidNat_assocInv_eq_free`, BrickSlideAssocFree; `braid_slide_assocInv_eq_mate`) the slide across `a•` is the mate of
the slide across `a`: `braidNat (𝟙 X) (assocInv P Q T) = slideAssocInvFree X P Q T` = the unit `whiskerRightEquivUnit (assocUnit P Q T) X` (inserting
`(a ⊗ X) ⊙ (a• ⊗ X)` behind), then `slideAssocFree X P Q T = (braidNat (𝟙 X) (assoc P Q T)).symm` in the middle, then the counit
`whiskerLeftEquivCounit X (assocCounit P Q T)` (removing `(X ⊗ a•) ⊙ (X ⊗ a)` in front). Insert the opening `strandBlockOpenR X P Q T` and its
inverse around the middle slide (`Iso.symm_self_id`); by the type-A identity `strandSlideAssoc_eq X P Q T` (BrickStrandSlideA — only its STATEMENT
is needed) the middle is then `(strandSlideAssoc X P Q T).symm` between the open words. So the right side is

    (X ⊗ a•) ⊙ L  ──unit──▶  (X ⊗ a•) ⊙ L ⊙ (a ⊗ X) ⊙ (a• ⊗ X)  ──(strandSlideAssoc)⁻¹──▶  (X ⊗ a•) ⊙ (X ⊗ a) ⊙ R ⊙ (a• ⊗ X)  ──counit──▶  R ⊙ (a• ⊗ X)

with `L = L(X; P, Q, T)`, `R = R(X; P, Q, T)` (the unit and the counit act on letters outside the nine block letters and pass the openings by
`whisker_exchange`). It remains to compare this mate of the fourteen cells of `strandSlideAssoc` with the eleven cells of `strandSlideAssocInv`: a
pure frame identity on the ten-letter window, by the triangle identities of `a ⊣ a•` (`assocUnit_assocCounit_left/right`,
`whiskerLeftEquiv…`/`whiskerRightEquiv…` twins) and the definitions of the pentagon variations — cell by cell: the unit of `a ⊗ X` with the last
cells `pentVar₂ P Q T X`, `(assocUnit P (Q ⊗ T) X)⁻¹` of `strandSlideAssoc` inverted gives `(pentRev P Q T X)⁻¹` (both are mates of
`pentagonator P Q T X`); the three `a`-squares at `b_{X,T}`, `b_{X,Q}`, `b_{X,P}` inverted between the unit/counit pairs are the three `a•`-squares
(`assocInvNat_symm_eq_vmate_weak`, the mates M1/M1′ of Region6f4b5k and BrickSlideBoundaryRAiK); `(pentVar₁ P Q X T)⁻¹` with its counit inverted is
`pentVar₁ P Q X T` with `assocCounit P (Q ⊗ X) T`; `pentVar₂ P X Q T` with its unit inverted is `(pentVar₂ P X Q T)⁻¹` after `assocUnit P (X ⊗ Q) T`;
the head `(assocCounit (X ⊗ P) Q T)⁻¹`, `(pentRev X P Q T)⁻¹`, `(whiskerLeftEquivUnit X (assocUnit P Q T))⁻¹` inverted with the counit of `X ⊗ a`
is `pentRev X P Q T`. If the comparison leaves another unit/counit placement than the one written in `strandSlideAssocInv`, the cell list is
corrected (re-land of BrickStrandSlideCells with BrickTetrahedronWordF/G) — say so to the lead; do not prove a different statement.
Binder `[BraidedMonoidalBicategoryWeak B]`. Mirror (BB): the mirror identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **Type A′.** The slide cell across `a•_{P,Q,T}` is the letter slide `braidNat (𝟙 X) (assocInv P Q T)` between the openings of `b_{X,(P⊗Q)⊗T}`
and `b_{X,P⊗(Q⊗T)}`. Proof in the module docstring. -/
theorem strandSlideAssocInv_eq (X P Q T : B) :
    strandSlideAssocInv X P Q T =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ assocInv P Q T) (strandBlockOpenL X P Q T).symm ≪⊗≫ braidNat (𝟙 X) (assocInv P Q T) ≪⊗≫
        whiskerRightIso (strandBlockOpenR X P Q T) (assocInv P Q T ⊗ₘ 𝟙 X) ≪⊗≫ Iso.refl _ := by
  -- (1) the type-A identity (`strandSlideAssoc_eq`: its statement), bracketed as a square `(X ⊗ a) ⊙ R ≅ L ⊙ (a ⊗ X)`
  have hA : (strandSlideAssoc X P Q T ≪⊗≫ Iso.refl _ :
        (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
          (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) =
      whiskerLeftIso (𝟙 X ⊗ₘ assoc P Q T) (strandBlockOpenR X P Q T).symm ≪≫ braidNat (𝟙 X) (assoc P Q T) ≪≫
        whiskerRightIso (strandBlockOpenL X P Q T) (assoc P Q T ⊗ₘ 𝟙 X) := by
    rw [strandSlideAssoc_eq X P Q T]
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  -- (2) type A′ is the vertical mate of type A (BrickStrandSlideAiMate); the mate passes the two openings;
  -- (3) the mate of the slide across `a` is the slide across `a•` (BRK-A′, `braidNat_inv_eq_vmate_weak`)
  rw [strandSlideAssocInv_eq_vmate, hA, vmate_whiskerLeftIso_trans, vmate_trans_whiskerRightIso,
    ← braidNat_inv_eq_vmate_weak X (assocUnit P Q T) (assocCounit P Q T) (assocUnit_assocCounit_left P Q T)]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
