import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideLF
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b

/-!
# The slide identity of type L: a strand with open block passes `T ⊗ b_{P,Q}`

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md` §3
and ruling "cut by slide type"), generic in `X T P Q`. The letter slide `braidNat (𝟙 X) (𝟙 T ⊗ₘ braid P Q)` moves the CLOSED block crossing of `X`
across the letter; between the two generic openings of the block (`strandBlockOpenR`, BrickStrandSlideCells) it is the slide cell
`strandSlideWhiskerLeft X T P Q` (seven cells on single crossings).

**Proof (words; modules `BrickStrandSlideLM1–M4`, `BrickStrandSlideLF`, then here).** The twin of type R (`BrickStrandSlideR`).
`braidNat (𝟙 X) (𝟙 T ⊗ₘ braid P Q)` is the frame-free Breen slide `slideWhiskerLeftFreeBreen X T P Q` (`braidNat_whiskerLeft_eq_free`,
`slideWhiskerLeftFree_breen`: Region6fT20a/b): the counit `assocCounit X T (P ⊗ Q)` inverted and the unit `assocUnit T (Q ⊗ P) X` (the frame),
`assocNat (𝟙 X) (𝟙 T) (b_{P,Q})` inverted, the opening `hexR X T (Q ⊗ P)`, the far move `whiskerNatRight (braidNat (𝟙 X) (𝟙 T)) (b_{P,Q})`,
`assocNat (𝟙 T) (𝟙 X) (b_{P,Q})`, the Yang–Baxter `whiskerNatLeft (𝟙 T) (braidNatSndViaBreen X P Q)` — by YB-L
(`whiskerNatLeft_braidNatSndViaBreen_eq`) the opening `hexRVar₁TensorLeft T X Q P`, the cell `tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q).symm`,
the closing `(hexRVar₁TensorLeft T X P Q)⁻¹` —, the closing `(hexR X T (P ⊗ Q))⁻¹`, `assocNat (𝟙 T) (b_{P,Q}) (𝟙 X)` inverted, the frame removed:
seventeen flat cells (SU2's `ENGINE_CELLS.md`, type L). Between the six cells of the closing `(strandBlockOpenR X T Q P)⁻¹` and the six of the
opening `strandBlockOpenR X T P Q` they reduce on the ten-letter window (the plan `os_L.py`): the unit pair of `a_{T,Q⊗P,X}` cancels; M1 turns the
counit pair of `a_{X,T,Q⊗P}`, the counit of `a_{X,T,P⊗Q}` and the `a`-square of the letter into the `a•`-square
`assocInvNat (𝟙 X) (𝟙 T) (b_{P,Q})`; the hexagon pair `hexR X T (Q ⊗ P)` cancels; the three pairs of `hexRVar₁TensorLeft T X Q P` cancel against
YB-L's opening; behind the Yang–Baxter the three pairs of `hexRVar₁TensorLeft T X P Q`, the hexagon pair `hexR X T (P ⊗ Q)` and the counit pair of
`a_{X,T,P⊗Q}` cancel, and M1′ turns the last `a`-square and the unit removals into the `a•`-square `assocInvNat (𝟙 T) (b_{P,Q}) (𝟙 X)`; the far
move is `(braidInterchange X P T Q).symm` between `tensorIdLeft` cells (FM-R, `farMoveRight_eq`, Region6fT20c). What remains is the seven cells of
`strandSlideWhiskerLeft`. Binder `[SymmetricMonoidalBicategoryWeak B]`. Mirror (BB): the mirror identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Type L.** The slide cell across `T ⊗ b_{P,Q}` is the letter slide `braidNat (𝟙 X) (𝟙 T ⊗ₘ braid P Q)` between the openings of
`b_{X,T⊗(Q⊗P)}` and `b_{X,T⊗(P⊗Q)}`. Proof in the module docstring. -/
theorem strandSlideWhiskerLeft_eq (X T P Q : B) :
    strandSlideWhiskerLeft X T P Q =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) (strandBlockOpenR X T Q P).symm ≪⊗≫ braidNat (𝟙 X) (𝟙 T ⊗ₘ braid P Q) ≪⊗≫
        whiskerRightIso (strandBlockOpenR X T P Q) ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X) ≪⊗≫ Iso.refl _ := by
  rw [← strandSlideLFlat_eq, braidNat_whiskerLeft_eq_free, slideWhiskerLeftFree_breen]
  unfold strandSlideLFlat strandBlockOpenR slideWhiskerLeftFreeBreen slideWhiskerLeftHexRBreen
  rw [whiskerNatLeft_braidNatSndViaBreen_eq]
  unfold hexRVar₁ hexRVar₁TensorLeft varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
