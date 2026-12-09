import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideRF
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b

/-!
# The slide identity of type R: a strand with open block passes `b_{P,Q} ⊗ T`

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md` §3
and ruling "cut by slide type"), generic in `X P Q T`. The letter slide `braidNat (𝟙 X) (braid P Q ⊗ₘ 𝟙 T)` moves the CLOSED block crossing of `X`
across the letter; between the two generic openings of the block (`strandBlockOpenL`, BrickStrandSlideCells) it is the slide cell
`strandSlideWhiskerRight X P Q T` (seven cells on single crossings).

**Proof (words; modules `BrickStrandSlideRM1–M4`, `BrickStrandSlideRF`, then here).** `braidNat (𝟙 X) (braid P Q ⊗ₘ 𝟙 T)` is the frame-free Breen
slide `slideWhiskerRightFreeBreen X P Q T` (`braidNat_whiskerRight_eq_free`, `slideWhiskerRightFree_breen`: Region6fT20a/b): the counit
`assocCounit X (P ⊗ Q) T` inverted and the unit `assocUnit (Q ⊗ P) T X` (the frame), `assocNat (𝟙 X) (b_{P,Q}) (𝟙 T)` inverted, the opening
`hexR X (Q ⊗ P) T`, the Yang–Baxter `whiskerNatRight (braidNatSndViaBreen X P Q) (𝟙 T)` — by YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`) the
opening `hexRVar₁TensorRight X Q P T`, the cell `tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T`, the closing
`(hexRVar₁TensorRight X P Q T)⁻¹` —, `assocNat (b_{P,Q}) (𝟙 X) (𝟙 T)`, the far move `whiskerNatLeft (b_{P,Q}) (braidNat (𝟙 X) (𝟙 T))`, the closing
`(hexR X (P ⊗ Q) T)⁻¹`, `assocNat (b_{P,Q}) (𝟙 T) (𝟙 X)` inverted, the frame removed: seventeen flat cells (SU2's `ENGINE_CELLS.md`, type R).
`hexRVar₁ X (Q ⊗ P) T` is by definition `hexR X (Q ⊗ P) T` between `assocCounit X (Q ⊗ P) T` in front and `assocUnit (Q ⊗ P) T X` behind, and
`hexRVar₁TensorRight` likewise (`varSrcFirst`, `varSrcLast`): six flat cells per opening. On the ten-letter window the twenty-nine cells reduce in
twenty-four moves (the plan `os_R.py`, validated on the letters): the unit pair of `a_{Q⊗P,T,X}` cancels; the counit removing
`a•_{X,Q⊗P,T} a_{X,Q⊗P,T}` behind the letter, the counit inserting `a•_{X,P⊗Q,T} a_{X,P⊗Q,T}` in front of it and the `a`-square of the letter are the
`a•`-square `assocInvNat (𝟙 X) (b_{P,Q}) (𝟙 T)` (M1, `assocInvNat_eq_counit_counitInv_assocNat`, Region6f4b5k); the hexagon pair `hexR X (Q ⊗ P) T`
cancels, then the three pairs of `hexRVar₁TensorRight X Q P T` against YB-R's opening; symmetrically behind the Yang–Baxter: the counit pair of
`a_{X,P⊗Q,T}` cancels, the `a`-square of `b_{P,Q}` and the removal of the unit pair of `a_{Q⊗P,T,X}` are the `a•`-square
`assocInvNat (b_{P,Q}) (𝟙 T) (𝟙 X)` and the removal of the unit pair of `a_{P⊗Q,T,X}` (M1′, `assocNat_inv_unitInv_eq_assocInvNat`,
BrickSlideBoundaryRAiK), which cancels the opening's unit; the hexagon pair `hexR X (P ⊗ Q) T` and the three pairs of `hexRVar₁TensorRight X P Q T`
cancel; the far move is `braidInterchange P X Q T` between `tensorIdRight` cells (FM-L, `farMoveLeft_eq`, Region6fT20c). What remains is the seven
cells of `strandSlideWhiskerRight`. Binder `[SymmetricMonoidalBicategoryWeak B]` (that of the Breen slides). Mirror (BB): the mirror identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Type R.** The slide cell across `b_{P,Q} ⊗ T` is the letter slide `braidNat (𝟙 X) (braid P Q ⊗ₘ 𝟙 T)` between the openings of
`b_{X,(Q⊗P)⊗T}` and `b_{X,(P⊗Q)⊗T}`. Proof in the module docstring. -/
theorem strandSlideWhiskerRight_eq (X P Q T : B) :
    strandSlideWhiskerRight X P Q T =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) (strandBlockOpenL X Q P T).symm ≪⊗≫ braidNat (𝟙 X) (braid P Q ⊗ₘ 𝟙 T) ≪⊗≫
        whiskerRightIso (strandBlockOpenL X P Q T) ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≪⊗≫ Iso.refl _ := by
  rw [← strandSlideRFlat_eq, braidNat_whiskerRight_eq_free, slideWhiskerRightFree_breen]
  unfold strandSlideRFlat strandBlockOpenL slideWhiskerRightFreeBreen slideWhiskerRightHexRBreen
  rw [whiskerNatRight_braidNatSndViaBreen_eq]
  unfold hexRVar₁ hexRVar₁TensorRight varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
