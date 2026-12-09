import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarCloseRebracketSwap
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6e, brick (B2) of the MIRROR mate identity: the closing of `g'ᵐ` behind KitRᵐ¹ is node F's left-first opening — CR's brick (B4) at the letters `(S', S, R', R)`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's brick B2
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB2`, md5 4829ac88). Letters `Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`, `g'ᵐ = b_{Vᵐ,Wᵐ}`;
`g'ᵐ` is node F's block braiding at `(S, S', R, R')`.

**The mirror EXCHANGES CR's bricks.** `Mᵐ` opens `g'ᵐ` by F's LEFT-first opening (`blockBraidFramedToHalfL S S' R R'`: the hexagon `S_{S,S',Wᵐ}` alone,
no pentagon cell), where the lower `M` opens `g'` right-first (CR's B2, with the frame cells as mates of `pentVar₁`/`pentVar₂`). KitRᵐ¹ CLOSES `g'ᵐ`
(the mirror Region6a, `cyclicShiftMirrorBraidRTailSlide`): `S⁻¹_{S,S',Wᵐ}` forming `a•_{S,S',Wᵐ} ⊙ g'ᵐ ⊙ a•_{Wᵐ,S,S'}` from `hexSTgt S S' Wᵐ`, then
`ε_{Wᵐ,S,S'}` against the `a_{Wᵐ,S,S'}` that follows. Read backwards this is an opening,

* `cyclicShiftMirrorOpenG R R' S S' : a•_{S,S',Wᵐ} ⊙ g'ᵐ ≅ hexSTgt S S' Wᵐ ⊙ a_{Wᵐ,S,S'}` (`ε⁻¹_{Wᵐ,S,S'}` inserted after `g'ᵐ`, then `S_{S,S',Wᵐ}`),
  the mirror of CR's `cyclicShiftOpenG`; `cyclicShiftMirrorOpenG_symm` gives the chain's closing form back (the interface for the mirror of 6e₃);

and it is, up to the (V1)/(V2) variation along `a•_{S,S',Wᵐ} ⊣ a_{S,S',Wᵐ}`, the lower chain's own R4' cell at the letters `(R', R, S', S)`:
`cyclicShiftHexR4 R' R S' S : g'ᵐ ≅ a_{S,S',Wᵐ} ⊙ hexSTgt S S' Wᵐ ⊙ a_{Wᵐ,S,S'}` (`cyclicShiftMirrorOpenG_eq_varTgtFirst_hexR4`). So the mirror of B2 is
CR's brick B4 at `(S', S, R', R)` — `cyclicShiftHexR4_eq_blockBraidFramedToHalfL S' S R' R`, CITED, not transcribed: units only — read back through the variation:

* `varTgtFirst_varSrcFirst` (generic): the (V1)/(V2) round trip `varTgtFirst ε₁ (varSrcFirst ε₀ θ) = θ` as an equation of isomorphisms (the library's
  hom-level `varTgtFirst_varSrcFirst_cancel`, PentVarCloseRebracketSwap); the commutation of the variations at the two ends is the library's
  `varTgtFirst_varSrcLast` (FullMateVarCommute);
* `cyclicShiftMirrorOpenG_eq_varTgtFirst_hexR4` (with the triangle `assocUnit_assocCounit_right S S' Wᵐ`);
* `cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units S' S R' R` (the GENERIC lemma of the mirror Region6eB1: CR's B4 solved for the chain cell) at the letters
  `(S', S, R', R)`: `cyclicShiftHexR4 R' R S' S = F ≪⊗≫ U₄⁻¹ ≪⊗≫ U₃⁻¹ ≪⊗≫ U₂⁻¹ ≪⊗≫ U₁⁻¹ ≪⊗≫ 𝟙` (`F = blockBraidFramedIso S S' R R' ≪≫ Front ◁
  blockBraidFramedToHalfL S S' R R' ▷ Back`, `U₁–U₄` CR's four unit insertions at these letters);
* **(B2ᵐ)** `cyclicShiftMirrorOpenG_eq_blockBraidFramedToHalfL : cyclicShiftMirrorOpenG R R' S S' = varTgtFirst (assocCounit S S' Wᵐ) (F ≪⊗≫ U₄⁻¹ ≪⊗≫ U₃⁻¹
  ≪⊗≫ U₂⁻¹ ≪⊗≫ U₁⁻¹ ≪⊗≫ 𝟙)` — the in-place form for the mirror of 6e₃ (`g'ᵐ` in F's HalfL form at the END of `Mᵐ`): the chain's two closing cells are
  `(cyclicShiftMirrorOpenG R R' S S').symm` (`cyclicShiftMirrorOpenG_symm`), and B2ᵐ rewrites `cyclicShiftMirrorOpenG` in place.

NOT a transcription of CR's B2 (pentagon mates, three interchanges): the mirror brick is units only and cites CR's B4 at the permuted letters; no
`pentVar₂` and no bridge occurs here. Generator: `lean/.sandbox/G1/direct_plans/BB/cs/gen_region6eB2_mirror.py` (the U's read off the frozen B4 with
R ↦ S', R' ↦ S, S ↦ R', S' ↦ R).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C] {X Y W : C}

/-- The (V1)/(V2) round trip: for an adjoint equivalence with counits `ε₀ : e' ≫ e ≅ 𝟙` and `ε₁ : e ≫ e' ≅ 𝟙` satisfying the right triangle identity,
reversing the first source factor and then reversing it back is the identity on 2-cells — the library's `varTgtFirst_varSrcFirst_cancel`
(PentVarCloseRebracketSwap) as an equation of isomorphisms. -/
theorem varTgtFirst_varSrcFirst {e : X ⟶ Y} {e' : Y ⟶ X} (ε₀ : e' ≫ e ≅ 𝟙 Y) (ε₁ : e ≫ e' ≅ 𝟙 X)
    (hRT : e ◁ ε₀.inv ≫ (α_ e e' e).inv ≫ ε₁.hom ▷ e = (ρ_ e).hom ≫ (λ_ e).inv) {F' : Y ⟶ W} {G : X ⟶ W} (θ : e ≫ F' ≅ G) :
    varTgtFirst ε₁ (varSrcFirst ε₀ θ) = θ := by
  ext
  simpa only [varTgtFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] using
    varTgtFirst_varSrcFirst_cancel ε₁.symm ε₀ hRT θ.hom

end MonoidalBicategory

namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- KitRᵐ¹'s closing of `g'ᵐ` (the mirror Region6a `cyclicShiftMirrorBraidRTailSlide`: `S⁻¹_{S,S',Wᵐ}` then `ε_{Wᵐ,S,S'}`) read backwards:
`a•_{S,S',Wᵐ} ⊙ g'ᵐ ≅ hexSTgt S S' Wᵐ ⊙ a_{Wᵐ,S,S'}` — `ε⁻¹_{Wᵐ,S,S'}` inserted after `g'ᵐ`, then `S_{S,S',Wᵐ}` on `a•_{S,S',Wᵐ} ⊙ g'ᵐ ⊙ a•_{Wᵐ,S,S'}`
(`Wᵐ = R ⊗ R'`). The mirror of CR's `cyclicShiftOpenG`. -/
def cyclicShiftMirrorOpenG (R R' S S' : B) :
    assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R') ≅ hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerRightIso (hexS S S' (R ⊗ R')) (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorOpenG⁻¹` is the closing as the mirror chain writes it: `S⁻¹_{S,S',Wᵐ} ▷ a_{Wᵐ,S,S'}` then `(a•_{S,S',Wᵐ} ⊙ g'ᵐ) ◁ ε_{Wᵐ,S,S'}`. -/
theorem cyclicShiftMirrorOpenG_symm (R R' S S' : B) :
    (cyclicShiftMirrorOpenG R R' S S').symm =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (hexS S S' (R ⊗ R')).symm (assoc (R ⊗ R') S S') ≪⊗≫
        whiskerLeftIso (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) (assocCounit (R ⊗ R') S S') ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorOpenG, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The lower chain's R4' cell at the letters `(R', R, S', S)`, `cyclicShiftHexR4 R' R S' S : g'ᵐ ≅ a_{S,S',Wᵐ} ⊙ hexSTgt S S' Wᵐ ⊙ a_{Wᵐ,S,S'}`
(rebracketed), is the mirror opening of `g'ᵐ` varied by (V1)/(V2) along `a•_{S,S',Wᵐ} ⊣ a_{S,S',Wᵐ}`: the (V3) variation commutes past the (V2) one,
then the round trip with the right triangle `assocUnit_assocCounit_right S S' Wᵐ`, and coherence. -/
theorem cyclicShiftMirrorOpenG_eq_varTgtFirst_hexR4 (R R' S S' : B) :
    cyclicShiftMirrorOpenG R R' S S' =
      varTgtFirst (assocCounit S S' (R ⊗ R')) (cyclicShiftHexR4 R' R S' S ≪≫ α_ _ _ _) := by
  rw [show cyclicShiftHexR4 R' R S' S =
      varSrcLast (assocCounit (R ⊗ R') S S').symm
        (varSrcFirst (assocUnit S S' (R ⊗ R')).symm (hexS S S' (R ⊗ R'))) from rfl,
    varTgtFirst_varSrcLast,
    varTgtFirst_varSrcFirst (assocUnit S S' (R ⊗ R')).symm (assocCounit S S' (R ⊗ R'))
      (assocUnit_assocCounit_right S S' (R ⊗ R'))]
  ext
  simp only [cyclicShiftMirrorOpenG, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **(B2ᵐ)** The mirror opening `cyclicShiftMirrorOpenG R R' S S'` of `g'ᵐ` is node F's `blockBraidFramedIso S S' R R' ≪≫ Front ◁ blockBraidFramedToHalfL S S' R R' ▷ Back`
followed by the four unit cancellations, all read through the (V1)/(V2) variation along `a•_{S,S',Wᵐ} ⊣ a_{S,S',Wᵐ}` (`varTgtFirst (assocCounit S S' Wᵐ)`):
`g'ᵐ` in F's HalfL form. CR's B4 at `(S', S, R', R)` + the round trip; units only. -/
theorem cyclicShiftMirrorOpenG_eq_blockBraidFramedToHalfL (R R' S S' : B) :
    cyclicShiftMirrorOpenG R R' S S' =
      varTgtFirst (assocCounit S S' (R ⊗ R'))
        (((blockBraidFramedIso S S' R R' ≪≫
        whiskerLeftIso (blockBraidFront S S' R R')
          (whiskerRightIso (blockBraidFramedToHalfL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
        (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit R (R' ⊗ S) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))).symm ≪⊗≫
        (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S'))).symm ≪⊗≫
        (whiskerLeftIso (assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) (whiskerRightIso (assocCounit S (S' ⊗ R) R').symm ((𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))).symm ≪⊗≫
        (whiskerLeftIso (assoc S S' (R ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit S' R R')).symm (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))).symm ≪⊗≫
        Iso.refl _) ≪≫ α_ _ _ _) := by
  rw [cyclicShiftMirrorOpenG_eq_varTgtFirst_hexR4, cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units S' S R' R]

end BraidedMonoidalBicategory
end Cattrace
