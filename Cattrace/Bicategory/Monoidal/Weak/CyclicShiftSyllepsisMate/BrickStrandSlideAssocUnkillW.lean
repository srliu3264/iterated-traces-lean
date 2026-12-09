import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAM4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5cSL

/-!
# The un-kill through the type-A strand slide — the head of the slide and the window lemmas

Part module of the brick `strandSlideAssocUnkill_eq_Block` (BrickStrandSlideAssocUnkill; G1 hand RB2, 2026-12-02, with SU2's move
engine; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD block, the normal form of the `P'`-side, Region6f5a: the
designer's condition that the un-kill of `S×R` stand in block form), generic in a symmetric monoidal bicategory and in the letters
`X P Q T`. A strand `X` crosses `P` and `Q`, in the bracketing `R(X; P, Q, T)` up to the letter `P ⊗ a_{Q,X,T}`; its crossing with `T` is created by
an un-kill of the pair `b_{X,T} b_{T,X}` behind that letter, and `X` then slides across `a_{P,Q,T}` (LA's type-A cell `strandSlideAssoc X P Q T`,
after the inverse counits of `P ⊗ a_{Q,T,X}` and `a_{P,Q⊗T,X}` have inserted the last two letters of `R(X; P, Q, T)` with their partners). The
un-kill comes in the nested form `(whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T)))⁻¹` (a strand of
`syllepsisHexRStrandsW`); the slide carries the first letter of the pair back across `a_{P,Q,X⊗T}`. By SL-La in block form the same 2-cell is:
the head of the slide `strandSlideAssocHead X P Q T` (its first ten cells: they do not touch the third crossing), the un-kill in BLOCK form
`(whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T))⁻¹` in front of `a_{P,Q,X⊗T}` — the form in which BRK-N
(`braid_kill_through_interchange_right_eq`) states a kill — the second letter of the pair carried across `a_{P,Q,X⊗T}`
(`(tensorIdLeft P Q (braid T X))⁻¹`, `assocNat (𝟙 P) (𝟙 Q) (braid T X)`), and one pentagon cell, the first variation
`varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm` of `π⁻¹_{P,Q,T,X}` (what remains of the two inserted pairs, `pentVar₂ P Q T X`
and the last unit removal of the slide after two zigzags).
This module: the definition of the head and the two window lemmas of the move chain, each an equation of `⊗≫` blocks on the letters
its cells act on —
* `strandSlideAssocHead X P Q T`: the first ten cells of LA's `strandSlideAssoc X P Q T` (BrickStrandSlideCells), on the seven letters
  `(X ⊗ a_{P,Q,T}) ⊙ R(X; P, Q, T)` without the third crossing and the two letters behind it: a counit inverted, `pentRev X P Q T`
  inverted, the pair `(X ⊗ a) (X ⊗ a•)` removed; `a` passes `b_{X,P}`; `pentVar₂ P X Q T` and a unit inverted; `a` passes `b_{X,Q}`; a
  counit inverted and `pentVar₁ P Q X T` inverted. It ends at the first seven letters of `L(X; P, Q, T)` followed by `a_{P,Q,X⊗T}`:
  the slide of `X` across `a_{P,Q,T}` as far as its crossings with `P` and `Q` are concerned;
* `strandSlideAssocUnkill_open`: LA's type-A cell is the head followed by its last four cells (definitions and coherence);
* `strandSlideAssocUnkill_block`: SL-La in block form, inverted.
The other windows of the chain are landed lemmas (`strandSlideAssoc_open₄`, the two zigzags of BrickStrandSlideAK).

Names of the cells in the docstrings: `sA` is `strandSlideAssoc X P Q T` (fourteen cells), `sAh` its head `strandSlideAssocHead X P Q T`
(the first ten cells), and `c1f3b⁻¹ c1f3a⁻¹ p2b c1u3⁻¹` its last four cells (`c1f3a c1f3b` the `a`-square at the crossing with `T`, `p2b`
`pentVar₂ P Q T X`, `c1u3` the unit of `a_{P,Q⊗T,X}`); `kN` is the nested kill `whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T))`,
`kB` the block kill `whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)`; `tIs` is `(tensorIdLeft P Q (braid T X))⁻¹`, `aNs` is
`assocNat (𝟙 P) (𝟙 Q) (braid T X)`; `eT`, `eB` are the counits of `P ⊗ a_{Q,T,X}` and of `a_{P,Q⊗T,X}`, `c1u4` the unit of `P ⊗ a_{Q,T,X}`; `F0p` is
`varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The head of the type-A strand slide**: the first ten cells of `strandSlideAssoc X P Q T`, on the seven letters
`(X ⊗ a_{P,Q,T}) ⊙ R(X; P, Q, T)` up to `P ⊗ a_{Q,X,T}` — the slide of `X` across `a_{P,Q,T}` as far as the crossings with `P` and `Q`
are concerned; the third crossing passes `a_{P,Q,X⊗T}`, the last letter of the target, afterwards. -/
def strandSlideAssocHead (X P Q T : B) :
    (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≅
    assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ assoc P Q (X ⊗ T) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) (whiskerRightIso ((assocCounit (X ⊗ P) Q T).symm) ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T)) (whiskerRightIso ((pentRev X P Q T).symm) (assoc (X ⊗ P) Q T ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit X (assocUnit P Q T)).symm) (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) (whiskerRightIso ((tensorIdRight (braid X P) Q T).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ X) Q T) (whiskerRightIso (pentVar₂ P X Q T) ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocUnit (P ⊗ X) Q T).symm) ((assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).symm) ((𝟙 P ⊗ₘ assoc Q X T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T)) ((assocCounit P Q (X ⊗ T)).symm) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T)) (whiskerRightIso ((pentVar₁ P Q X T).symm) (assoc P Q (X ⊗ T))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The type-A slide `strandSlideAssoc X P Q T` is its head `strandSlideAssocHead X P Q T` (its first ten cells) followed by its last four cells: the first letter of the third crossing carried back across `a_{P,Q,X⊗T}` (`(assocNat (𝟙 P) (𝟙 Q) (braid X T))⁻¹`, `tensorIdLeft P Q (braid X T)`), `pentVar₂ P Q T X`, the unit removal of `a_{P,Q⊗T,X}` (definitions and coherence). -/
theorem strandSlideAssocUnkill_open (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (strandSlideAssoc X P Q T).hom ⊗≫
            𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (strandSlideAssocHead X P Q T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((pentVar₂ P Q T X).hom ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
            𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
  simp only [strandSlideAssoc, strandSlideAssocHead, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- SL-La in block form, inverted, on the window `a_{P,Q,X⊗T}`: the nested un-kill behind the letter with its first letter carried back across it is the block un-kill in front of the letter with its second letter carried across (`whiskerLeftEquivCounit_block_assoc_eq P Q (syllepsis X T)`, Region6f5cSL). -/
theorem strandSlideAssocUnkill_block (X P Q T : B) :
    𝟙 (assoc P Q (X ⊗ T)) ⊗≫
            (assoc P Q (X ⊗ T)) ◁ ((whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T))).inv) ⊗≫
            (assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) ⊗≫
            (tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) ⊗≫
            𝟙 ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) =
    𝟙 (assoc P Q (X ⊗ T)) ⊗≫
            (whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T)) ⊗≫
            ((𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
            ((𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
            𝟙 ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := by
  have h := congrArg Iso.inv (whiskerLeftEquivCounit_block_assoc_eq P Q (syllepsis X T))
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at h
  refine Eq.trans ?_ (h.symm.trans ?_) <;> bicategory

end BraidedMonoidalBicategory
end Cattrace
