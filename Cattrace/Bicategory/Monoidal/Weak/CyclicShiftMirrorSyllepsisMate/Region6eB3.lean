import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1

/-!
# Region 6e, brick (B3) of the MIRROR mate identity: the Θᵐ-side opening of `f'ᵐ` is node F's right-first opening — CR's brick (B1) at the letters `(R', R, S', S)`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's brick B3
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB3`, md5 49039b74). Letters `Qᵐ = R' ⊗ S`, `Zᵐ = S' ⊗ R`, `f'ᵐ = b_{Qᵐ,Zᵐ}`;
`f'ᵐ` is node F's block braiding at `(R', S, S', R)`.

**The mirror EXCHANGES CR's bricks.** `Θ'ᵐ` opens `f'ᵐ` by F's RIGHT-first opening (`blockBraidFramedToHalfR R' S S' R`, carrying Stay's
`pentVar₁ R' S S' R`, `pentVar₂ S' R R' S`), where the lower `Θ'` opens `f'` left-first (CR's B3, units only). `Θᵐ₃`'s first cell on `f'ᵐ`
(`cyclicShiftMirrorThetaLStrand`'s L1ᵐ, the mirror Region6d) is `varSrcFirst (assocCounit Qᵐ S' R) (hexR Qᵐ S' R) : f'ᵐ ⊙ a_{S',R,Qᵐ} ≅ a•_{Qᵐ,S',R} ⊙
hexRTgt Qᵐ S' R` — `ε⁻¹_{Qᵐ,S',R}` inserted in front of `f'ᵐ`, then `R_{Qᵐ,S',R}`: this is the lower chain's own KitL opening at the letters
`(R', R, S', S)`, `cyclicShiftOpenF R' R S' S` (coherence). So the mirror of B3 is CR's brick B1 at `(R', R, S', S)` —
`cyclicShiftOpenF_eq_blockBraidFramedToHalfR R' R S' S`, CITED, not transcribed:

* `cyclicShiftMirrorThetaOpenF_eq_openF : varSrcFirst (assocCounit Qᵐ S' R) (hexR Qᵐ S' R) = cyclicShiftOpenF R' R S' S` (coherence);
* **(B3ᵐ)** `cyclicShiftMirrorThetaOpenF_eq_blockBraidFramedToHalfR`: the L1ᵐ cell is node F's `blockBraidFramedIso R' S S' R ≪≫ Front ◁
  blockBraidFramedToHalfR R' S S' R ▷ Back` whiskered by `a_{S',R,Qᵐ}`, followed by CR's frame cells `blockBraidFrontHalfRHead R' R S' S`
  (the (V3) mate of `pentVar₁ R' S S' R`) and `blockBraidHalfRBackTail R' R S' S` (the (V1) mate of `pentVar₂ S' R R' S`) — F's OWN Stay cells as mates;
  the in-place form for the mirror's Θᵐ-side step (one `rw`).

NOT a transcription of CR's B3 (units only): the mirror brick carries F's two pentagon variations through CR's B1 at the exchanged letters. The
tail frame cell's `pentVar₂ S' R R' S` is Stay's cell at the letters of the mirror chain's `cyclicShiftMirrorPentR3 R R' S S'` (built from `pentRev`;
`pentVar₂Mirror S' R R' S = (cyclicShiftMirrorPentR3 R R' S S').symm`, the mirror Region5r): the step that identifies the two uses BB's bridge
`pentVar₂_eq_pentVar₂Mirror_bridge S' R R' S` (`Weak/PentVarMirrorBridge`); this brick itself needs no bridge.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ₃`'s L1ᵐ cell on `f'ᵐ` is the lower chain's KitL opening at the letters `(R', R, S', S)` (coherence: both are `ε⁻¹_{Qᵐ,S',R} ▷ _` then
`a•_{Qᵐ,S',R} ◁ R_{Qᵐ,S',R}`). -/
theorem cyclicShiftMirrorThetaOpenF_eq_openF (R R' S S' : B) :
    varSrcFirst (assocCounit (R' ⊗ S) S' R) (hexR (R' ⊗ S) S' R) = cyclicShiftOpenF R' R S' S := by
  ext
  simp only [cyclicShiftOpenF, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **(B3ᵐ)** The Θᵐ-side opening of `f'ᵐ`, `Θᵐ₃`'s L1ᵐ `varSrcFirst (assocCounit Qᵐ S' R) (hexR Qᵐ S' R)` on `f'ᵐ ⊙ a_{S',R,Qᵐ}`, is node F's
`blockBraidFramedIso R' S S' R ≪≫ Front ◁ blockBraidFramedToHalfR R' S S' R ▷ Back`, whiskered by `a_{S',R,Qᵐ}`, followed by CR's head frame cell on
`Front ⊙ (a•_{R',S,S'} ⊗ R)` and tail frame cell on `(S' ⊗ a•_{R,R',S}) ⊙ Back ⊙ a_{S',R,Qᵐ}` — CR's brick B1 at `(R', R, S', S)`. -/
theorem cyclicShiftMirrorThetaOpenF_eq_blockBraidFramedToHalfR (R R' S S' : B) :
    varSrcFirst (assocCounit (R' ⊗ S) S' R) (hexR (R' ⊗ S) S' R) =
      whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
          whiskerLeftIso (blockBraidFront R' S S' R)
            (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R)))
        (assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
        (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
      Iso.refl _ := by
  rw [cyclicShiftMirrorThetaOpenF_eq_openF, cyclicShiftOpenF_eq_blockBraidFramedToHalfR]

end BraidedMonoidalBicategory
end Cattrace
