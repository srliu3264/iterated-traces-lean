import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB1

/-!
# Region 6f₂c of the MIRROR mate identity: the Mᵐ-half, Stage 1, move S1.2ᵐ — the f'ᵐ-openings cancel

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2c` (md5 731662b4; generator `gen_region6f2c_mirror.py`). In `cyclicShiftMirrorMiddleHead₁`
the f'ᵐ-re-closing `(blockBraidFramedIso ≪≫ Front ◁ blockBraidOpenL ▷ Back)⁻¹` (from `O₀ᵐ⁻¹`) is followed by `cyclicShiftMirrorOpenF`, which by BB's brick B1ᵐ is
`blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfL ▷ Back` whiskered, then the units remainder. Since `blockBraidOpenL = blockBraidFramedToHalfL ≪≫
blockBraidHalfLToWordL`, the `FramedIso` pair and the `FramedToHalfL` pair cancel; what remains of `O₀ᵐ`'s f'ᵐ-part is the second stage inverted,
`Front ◁ blockBraidHalfLToWordL⁻¹ ▷ Back`.

NOT a transcription (SU2's Finding 2; the lead's decision (a), 08:0xZ): CS's S1.2 uses B1's Head/Tail form (`blockBraidFrontHalfRHead`, `blockBraidHalfRBackTail`);
BB's B1ᵐ is the UNITS form inside `varTgtLast (assocUnit (S' ⊗ R) R' S)` (the exchange B1 ↔ B4 of the mirror), and the mirror has no Head/Tail twins at these letters.
So B1ᵐ is PACKAGED here:

* `cyclicShiftMirrorHalfLToHex : (Front ≫ HalfL ≫ Back) R' S S' R ≫ a•_{Zᵐ,R',S} ≅ a_{R',S,Zᵐ} ≫ hexSTgt R' S Zᵐ` — the four unit cells⁻¹ of B1ᵐ and the triangle;
* `cyclicShiftMirrorOpenF_eq_halfLToHex : cyclicShiftMirrorOpenF = (FramedIso ≪≫ Front ◁ FramedToHalfL ▷ Back) ▷ a• ≪≫ HalfLToHex` — PROVED (B1ᵐ, `varTgtLast` unfolded, coherence);
* `cyclicShiftMirrorMiddleHead₂ : Word₀ᵐ ≅ Pᵐ ⊙ g'ᵐ` — the head after S1.2ᵐ, with the ONE packaged cell where CS has the two frame cells;
* `middleMMirror_head₂ : cyclicShiftMirrorMiddleHead₁ = cyclicShiftMirrorMiddleHead₂` — PROVED (`rw [cyclicShiftMirrorOpenF_eq_halfLToHex]`, the two cancellations
  `inv_hom_whiskerRight`, coherence — CS's proof with the package in place of Head/Tail);
* `cyclicShiftMirrorMiddleM₂ := cyclicShiftMirrorMiddleHead₂ ≪≫ O₅ᵐ`, `middleMMirror_eq₂ : cyclicShiftMirrorMiddleM₁ = cyclicShiftMirrorMiddleM₂`.

Dictionary of this module: the Region-6a–6c atoms at `(R, R', S, S')` and the F/G atoms (node F at the mirror letters, L ↔ R exchanged, `blockBraidHalfR R S' S R' ↦
blockBraidHalfL R' S S' R`; G′ `blockStrandFramed S R' R S' ↦ strandBlockFramed S' R R' S`); the pair `Head ▷ _ ≪⊗≫ _ ◁ Tail ▷ _` ↦ `HalfLToHex ▷ (strandBlockFramed S' R R' S ≫
a•_{R,R',Vᵐ})` in the definition and in both calc terms. S1.3ᵐ (the mirror Region6f2d) then needs two pinned interchanges where CS has three.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The units remainder of B1ᵐ as ONE cell: from node F's HalfL word in its frame, followed by `a•_{Zᵐ,R',S}` (`Zᵐ = S' ⊗ R`), to `a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ` —
the four unit cells of `cyclicShiftMirrorOpenF_eq_blockBraidFramedToHalfL` inverted (`η⁻¹_{S',Wᵐ,S}`, `(whiskerRightEquivCounit ε•_{S',R,R'} S)`, `ε_{R',Vᵐ,R}`,
`whiskerLeftEquivCounit R' ε_{S,S',R}`), then the triangle `η⁻¹_{Zᵐ,R',S}` of `a_{Zᵐ,R',S} ⊙ a•_{Zᵐ,R',S}`. The mirror has no Head/Tail twins of CR's B1 at these
letters (BB's exchange: B1ᵐ is the units form); this cell packages what S1.2 and S1.3 need of it. -/
def cyclicShiftMirrorHalfLToHex (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidHalfL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≅
      assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      ((whiskerLeftIso (blockBraidFront R' S S' R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit S' (R ⊗ R') S) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S))).symm ≪⊗≫
        (whiskerLeftIso (blockBraidFront R' S S' R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ hexSTgt R' S (S' ⊗ R)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' R R').symm S).symm (assoc (S' ⊗ R) R' S))).symm ≪⊗≫
        (whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (assocCounit R' (S ⊗ S') R).symm ((𝟙 R' ⊗ₘ assoc S S' R) ≫ hexSTgt R' S (S' ⊗ R) ≫ assoc (S' ⊗ R) R' S))).symm ≪⊗≫
        (whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm (hexSTgt R' S (S' ⊗ R) ≫ assoc (S' ⊗ R) R' S))).symm ≪⊗≫
        Iso.refl ((assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ≫ assoc (S' ⊗ R) R' S))
      (assocInv (S' ⊗ R) R' S) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (assocUnit (S' ⊗ R) R' S).symm ≪⊗≫
    Iso.refl _

/-- B1ᵐ repackaged: `cyclicShiftMirrorOpenF` is node F's opening to HalfL (`blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfL ▷ Back`), whiskered by
`a•_{Zᵐ,R',S}`, followed by `cyclicShiftMirrorHalfLToHex` — `cyclicShiftMirrorOpenF_eq_blockBraidFramedToHalfL` with `varTgtLast` unfolded (coherence). -/
theorem cyclicShiftMirrorOpenF_eq_halfLToHex (R R' S S' : B) :
    cyclicShiftMirrorOpenF R R' S S' =
      whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
          whiskerLeftIso (blockBraidFront R' S S' R)
            (whiskerRightIso (blockBraidFramedToHalfL R' S S' R) (blockBraidBack R' S S' R)))
        (assocInv (S' ⊗ R) R' S) ≪≫ cyclicShiftMirrorHalfLToHex R R' S S' := by
  rw [cyclicShiftMirrorOpenF_eq_blockBraidFramedToHalfL]
  ext
  simp only [varTgtLast, cyclicShiftMirrorHalfLToHex, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head after S1.2ᵐ: of O₀ᵐ's f'ᵐ-part only the second stage inverted (`Front ◁ HalfLToWordL⁻¹ ▷ Back`) remains, then the packaged cell `cyclicShiftMirrorHalfLToHex`. -/
def cyclicShiftMirrorMiddleHead₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockOpenNested S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R))) (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorHalfLToHex R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore₃ R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.2ᵐ: `cyclicShiftMirrorOpenF` in the packaged form of B1ᵐ; `blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and `blockBraidFramedToHalfL⁻¹ ; blockBraidFramedToHalfL` cancel. -/
theorem middleMMirror_head₂ (R R' S S' : B) : cyclicShiftMirrorMiddleHead₁ R R' S S' = cyclicShiftMirrorMiddleHead₂ R R' S S' := by
  have hFI : ((blockBraidFramedIso R' S S' R).inv ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫ (blockBraidFramedIso R' S S' R).hom ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S'))) = 𝟙 _ := inv_hom_whiskerRight _ _
  have hFT : (blockBraidFront R' S S' R ◁ (blockBraidFramedToHalfL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫ (blockBraidFront R' S S' R ◁ (blockBraidFramedToHalfL R' S S' R).hom ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id, id_whiskerRight]
  unfold cyclicShiftMirrorMiddleHead₁ cyclicShiftMirrorMiddleHead₂
  rw [cyclicShiftMirrorOpenF_eq_halfLToHex]
  ext
  simp only [blockBraidOpenL, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ (strandBlockOpenNested S' R R' S).inv ▷ assocInv R R' (S ⊗ S')) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((blockBraidFront R' S S' R ◁ (blockBraidFramedToHalfL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫ ((blockBraidFramedIso R' S S' R).inv ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫ (blockBraidFramedIso R' S S' R).hom ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S'))) ≫ (blockBraidFront R' S S' R ◁ (blockBraidFramedToHalfL R' S S' R).hom ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄ R R' S S').hom ⊗≫
        (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ (strandBlockOpenNested S' R R' S).inv ▷ assocInv R R' (S ⊗ S')) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫
        𝟙 ((blockBraidFront R' S S' R ≫ blockBraidHalfL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄ R R' S S').hom ⊗≫
        (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by rw [hFI, Category.id_comp, hFT]
    _ = _ := by bicategory


/-- `Xᵐ_M` after S1.2. -/
def cyclicShiftMirrorMiddleM₂ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  cyclicShiftMirrorMiddleHead₂ R R' S S' ≪≫ cyclicShiftMirrorOpen₅ R R' S S'

/-- `Xᵐ_M¹ = Xᵐ_M²`. -/
theorem middleMMirror_eq₂ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁ R R' S S' = cyclicShiftMirrorMiddleM₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₁ cyclicShiftMirrorMiddleM₂
  rw [middleMMirror_head₂]

end BraidedMonoidalBicategory
end Cattrace
