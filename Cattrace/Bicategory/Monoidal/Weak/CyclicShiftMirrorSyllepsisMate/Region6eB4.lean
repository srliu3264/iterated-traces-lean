import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1

/-!
# Region 6e, brick (B4) of the MIRROR mate identity: the Θᵐ-side opening of `g'ᵐ` is node F's right-first opening — CR's brick (B1) at the letters `(S, R', R, S')`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's brick B4
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB4`, md5 b22ac656). Letters `Vᵐ = S ⊗ S'`, `Wᵐ = R ⊗ R'`,
`g'ᵐ = b_{Vᵐ,Wᵐ}`; `g'ᵐ` is node F's block braiding at `(S, S', R, R')`.

**The mirror EXCHANGES CR's two bricks.** `Θ'ᵐ` opens `g'ᵐ` by F's RIGHT-first opening (`blockBraidFramedToHalfR S S' R R'`, which carries Stay's
`pentVar₂ R R' S S'`, `pentVar₁ S S' R R'`), where the lower `Θ'` opens `g'` left-first (CR's B4, units only). The Θᵐ-side opening is R4'ᵐ =
`cyclicShiftMirrorHexR4 S S' R R' : g'ᵐ ≅ a•_{Vᵐ,R,R'} ⊙ hexRTgt Vᵐ R R' ⊙ a•_{R,R',Vᵐ}` (the hexagon `R_{Vᵐ,R,R'}` varied by (V1) along `a_{Vᵐ,R,R'}` and
(V3) along `a_{R,R',Vᵐ}`, `CyclicShiftBraidingMirror`); its (V1) part is the lower chain's own KitL opening at the exchanged letters,
`cyclicShiftOpenF S R' R S' : g'ᵐ ⊙ a_{R,R',Vᵐ} ≅ a•_{Vᵐ,R,R'} ⊙ hexRTgt Vᵐ R R'` (`ε⁻¹_{Vᵐ,R,R'}` then `R_{Vᵐ,R,R'}`). So the mirror of B4 is CR's brick B1
at `(S, R', R, S')` — `cyclicShiftOpenF_eq_blockBraidFramedToHalfR S R' R S'`, CITED, not transcribed — inside the (V3) variation:

* `cyclicShiftMirrorHexR4_eq_varSrcLast_openF : cyclicShiftMirrorHexR4 S S' R R' = varSrcLast (assocUnit R R' Vᵐ) (cyclicShiftOpenF S R' R S')` (coherence);
* **(B4ᵐ)** `cyclicShiftMirrorHexR4_eq_blockBraidFramedToHalfR`: `cyclicShiftMirrorHexR4 S S' R R'` is `varSrcLast (assocUnit R R' Vᵐ)` of node F's
  `(blockBraidFramedIso S S' R R' ≪≫ Front ◁ blockBraidFramedToHalfR S S' R R' ▷ Back) ▷ a_{R,R',Vᵐ}`, followed by CR's head frame cell
  `blockBraidFrontHalfRHead S R' R S' : Front ⊙ (a•_{S,S',R} ⊗ R') ≅ a•_{Vᵐ,R,R'}` (the (V3) mate of `pentVar₁ S S' R R'`) and tail frame cell
  `blockBraidHalfRBackTail S R' R S' : (R ⊗ a•_{R',S,S'}) ⊙ Back ⊙ a_{R,R',Vᵐ} ≅ 𝟙` (the (V1) mate of `pentVar₂ R R' S S'`) — F's OWN Stay cells as mates;
  the in-place form for the mirror's Θᵐ-side step (one `rw`).

NOT a transcription of CR's B4 (units only, three pinned interchanges): the mirror brick carries F's two pentagon variations through CR's B1 at the
exchanged letters. No bridge between `pentVar₂` and `pentVar₂Mirror` occurs here: the chain's pentRev-built `cyclicShiftMirrorPentR3` does not appear
in this brick (BB's bridge `pentVar₂_eq_pentVar₂Mirror_bridge`, `Weak/PentVarMirrorBridge`, is for the step that spells it as F's cell).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- R4'ᵐ is the lower chain's KitL opening at the exchanged letters, varied along `a_{R,R',Vᵐ} ⊣ a•_{R,R',Vᵐ}` (coherence: both are `ε⁻¹_{Vᵐ,R,R'} ▷ _`
then `a•_{Vᵐ,R,R'} ◁ R_{Vᵐ,R,R'}`, the (V3) variation around them). -/
theorem cyclicShiftMirrorHexR4_eq_varSrcLast_openF (R R' S S' : B) :
    cyclicShiftMirrorHexR4 S S' R R' =
      varSrcLast (assocUnit R R' (S ⊗ S')) (cyclicShiftOpenF S R' R S') := by
  ext
  simp only [cyclicShiftMirrorHexR4, cyclicShiftOpenF, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **(B4ᵐ)** The Θᵐ-side opening `cyclicShiftMirrorHexR4 S S' R R'` of `g'ᵐ` is, inside the (V3) variation along `a_{R,R',Vᵐ}`, node F's
`blockBraidFramedIso S S' R R' ≪≫ Front ◁ blockBraidFramedToHalfR S S' R R' ▷ Back` whiskered by `a_{R,R',Vᵐ}`, followed by CR's head frame cell on
`Front ⊙ (a•_{S,S',R} ⊗ R')` and tail frame cell on `(R ⊗ a•_{R',S,S'}) ⊙ Back ⊙ a_{R,R',Vᵐ}` — CR's brick B1 at `(S, R', R, S')`. -/
theorem cyclicShiftMirrorHexR4_eq_blockBraidFramedToHalfR (R R' S S' : B) :
    cyclicShiftMirrorHexR4 S S' R R' =
      varSrcLast (assocUnit R R' (S ⊗ S'))
        (whiskerRightIso (blockBraidFramedIso S S' R R' ≪≫
            whiskerLeftIso (blockBraidFront S S' R R')
              (whiskerRightIso (blockBraidFramedToHalfR S S' R R') (blockBraidBack S S' R R')))
          (assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfRHead S R' R S')
          (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') (blockBraidHalfRBackTail S R' R S') ≪⊗≫
        Iso.refl _) := by
  rw [cyclicShiftMirrorHexR4_eq_varSrcLast_openF, cyclicShiftOpenF_eq_blockBraidFramedToHalfR]

end BraidedMonoidalBicategory
end Cattrace
