import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e6z
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB5

/-!
# Region 6e₄ of the MIRROR mate identity: `Mᵐ₁₀ = Mᵐ₁₁ = Mᵐ₁₂` — `Pᵐ` in node G's framing (brick B5ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e4` (md5 94501f10) through the dictionary (generator `gen_region6e4_mirror.py`).
The last three cells of `Λᵐ_L`'s core (`cyclicShiftMirrorLambdaLCore₁`, the mirror Region6e6z) are L2ᵐ⁻¹ = `(varSrcFirst (assocCounit R' S Zᵐ) (hexR R' S Zᵐ)).symm`
(on `a•_{R',S,Zᵐ} ⊙ hexRTgt R' S Zᵐ`, the letters 6–7 of the word; `Zᵐ = S' ⊗ R`), `ε_{R',Zᵐ,S}` (letters 3–4) and `cyclicShiftMirrorKillLStrand` (letters 2 and 5).
Two pinned interchanges move L2ᵐ⁻¹ last, where its whiskers are `a_{R',S,Zᵐ}` and `Pᵐ`'s tail `(S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`: it is then SU2's
`(cyclicShiftMirrorOpenP R R' S S').symm` (the mirror `Region6eB5`), and brick B5ᵐ (`cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex`) writes
`cyclicShiftMirrorOpenP` as node G's `cyclicShiftMirrorFramedLast R R' S S' ≪≫ a•_{Qᵐ,S',R} ◁ strandBlockFramedToHex R' S S' R ▷ a•_{S,S',Wᵐ}` followed by the
two unit cells `ε_{Qᵐ,S',R} ▷ _`, `η_{R',S,Zᵐ} ▷ _`.

* `cyclicShiftMirrorLambdaLTail` — the three cells, verbatim (a suffix of `cyclicShiftMirrorLambdaLCore₁`, so the core is `prefix ≪⊗≫ tail` by `rfl`);
* `cyclicShiftMirrorLambdaLTail₁` — `ε`, the kill (re-whiskered), then `(cyclicShiftMirrorOpenP R R' S S').symm`; `lambdaLMirrorTail_eq₁` — PROVED
  (`whisker_exchange (assocCounit R' (S' ⊗ R) S).hom _`, `whisker_exchange (cyclicShiftMirrorKillLStrand R R' S S').hom _`, coherence);
* `cyclicShiftMirrorLambdaLTail₂` — with `(B5ᵐ's right-hand side).symm`; `lambdaLMirrorTail_eq₂` — PROVED (`rw [B5ᵐ]`);
* `cyclicShiftMirrorLambdaLCore₂`, `cyclicShiftMirrorLambdaLCore₃`, `lambdaLMirrorCore_eq₂/₃` (suffix `rw` + `rfl`); `cyclicShiftMirrorMateStrand₈` (= `Mᵐ₁₁`),
  `cyclicShiftMirrorMateStrand₉` (= `Mᵐ₁₂`: `Pᵐ` in G's framing at the END of `Λᵐ_L`'s core), `mateStrandMirror_eq₈/₉` — PROVED.

Dictionary of this module: the Region-6a–6c atoms at `(R, R', S, S')`; L2⁻¹ ↦ L2ᵐ⁻¹ (6b's dictionary), `(assocUnit S Z R').symm ↦ assocCounit R' Zᵐ S`
(`η⁻¹ ↦ ε`), `cyclicShiftKillLStrand ↦ cyclicShiftMirrorKillLStrand` (6c), `cyclicShiftOpenP ↦ cyclicShiftMirrorOpenP` (SU2's B5ᵐ, BB's plan), B5's
right-hand side `cyclicShiftFramedLast ≪≫ a_{R,S',Q} ◁ blockStrandFramedToHex R S' S R' ▷ a_{W,S',S} ≪⊗≫ η⁻¹_{R,S',Q} ▷ _ ≪⊗≫ ε⁻¹_{Z,S,R'} ▷ _ ↦ cyclicShiftMirrorFramedLast ≪≫
a•_{Qᵐ,S',R} ◁ strandBlockFramedToHex R' S S' R ▷ a•_{S,S',Wᵐ} ≪⊗≫ ε_{Qᵐ,S',R} ▷ _ ≪⊗≫ η_{R',S,Zᵐ} ▷ _` (checked by the generator against SU2's statement); the two
interchanges are self-mirror (read from the other side: the pinned cells are `(assocCounit R' Zᵐ S).hom` for `(assocUnit S Z R').inv` and the kill's `.hom`).
Whiskering sides and composition order unchanged; the `rfl`s and `bicategory` steps transcribe. Not a transcription: nothing beyond the dictionary.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of `cyclicShiftMirrorLambdaLCore₁` (its last three cells, verbatim): L2ᵐ⁻¹, `ε_{R',Zᵐ,S}`, `cyclicShiftMirrorKillLStrand`. -/
def cyclicShiftMirrorLambdaLTail (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≅ cyclicShiftMirror R R' S S' :=
  whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))
      (whiskerRightIso ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)) :
        braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≅ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- The same tail with L2ᵐ⁻¹ moved last: `ε_{R',Zᵐ,S}`, the kill, then `(cyclicShiftMirrorOpenP R R' S S').symm`. -/
def cyclicShiftMirrorLambdaLTail₁ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    (cyclicShiftMirrorOpenP R R' S S').symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- Two pinned interchanges: L2ᵐ⁻¹ (on `a•_{R',S,Zᵐ} ⊙ hexRTgt R' S Zᵐ`) past `ε_{R',Zᵐ,S}` and past the kill (on the letters to its left). -/
theorem lambdaLMirrorTail_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLTail R R' S S' = cyclicShiftMirrorLambdaLTail₁ R R' S S' := by
  ext
  simp only [cyclicShiftMirrorLambdaLTail, cyclicShiftMirrorLambdaLTail₁, cyclicShiftMirrorOpenP, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 ((assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) ◁ ((assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) ◁ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ◁ ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R))).inv ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≫ (assocCounit R' (S' ⊗ R) S).hom ▷ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R') ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((cyclicShiftMirrorKillLStrand R R' S S').hom ▷ ((braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R') ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ 𝟙 (cyclicShiftMirror R R' S S') := by bicategory
    _ = 𝟙 ((assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) ◁ ((assocCounit R' (S' ⊗ R) S).hom ▷ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≫ 𝟙 (R' ⊗ ((S' ⊗ R) ⊗ S)) ◁ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ◁ ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R))).inv ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((cyclicShiftMirrorKillLStrand R R' S S').hom ▷ ((braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R') ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ 𝟙 (cyclicShiftMirror R R' S S') := by rw [whisker_exchange (assocCounit R' (S' ⊗ R) S).hom]
    _ = 𝟙 ((assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) ◁ ((assocCounit R' (S' ⊗ R) S).hom ▷ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ (((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ◁ ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R))).inv ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ (cyclicShiftMirrorKillLStrand R R' S S').hom ▷ ((braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R') ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ 𝟙 (cyclicShiftMirror R R' S S') := by bicategory
    _ = 𝟙 ((assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) ◁ ((assocCounit R' (S' ⊗ R) S).hom ▷ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((cyclicShiftMirrorKillLStrand R R' S S').hom ▷ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ 𝟙 (R' ⊗ (S ⊗ (S' ⊗ R))) ◁ ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R))).inv ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ 𝟙 (cyclicShiftMirror R R' S S') := by rw [whisker_exchange (cyclicShiftMirrorKillLStrand R R' S S').hom]
    _ = _ := by bicategory

/-- `Λᵐ_L`'s core with its tail reordered (`cyclicShiftMirrorLambdaLTail₁`): it ends with `(cyclicShiftMirrorOpenP R R' S S').symm`. -/
def cyclicShiftMirrorLambdaLCore₂ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZHex R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    cyclicShiftMirrorLambdaLTail₁ R R' S S'

/-- `cyclicShiftMirrorLambdaLCore₁ = cyclicShiftMirrorLambdaLCore₂` up to the tail. -/
theorem lambdaLMirrorCore_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore₁ R R' S S' = cyclicShiftMirrorLambdaLCore₂ R R' S S' := by
  rw [cyclicShiftMirrorLambdaLCore₂, ← lambdaLMirrorTail_eq₁]
  rfl

/-- The tail with `cyclicShiftMirrorOpenP` in G's form (brick B5ᵐ: `cyclicShiftMirrorFramedLast`, `strandBlockFramedToHex R' S S' R`, two unit cells), inverted. -/
def cyclicShiftMirrorLambdaLTail₂ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    ((cyclicShiftMirrorFramedLast R R' S S' ≪≫
          whiskerLeftIso (assocInv (R' ⊗ S) S' R)
            (whiskerRightIso (strandBlockFramedToHex R' S S' R) (assocInv S S' (R ⊗ R')))) ≪⊗≫
        whiskerRightIso (assocCounit (R' ⊗ S) S' R)
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        whiskerRightIso (assocUnit R' S (S' ⊗ R))
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        Iso.refl (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))).symm ≪⊗≫
    Iso.refl _

/-- Brick B5ᵐ inside the tail. -/
theorem lambdaLMirrorTail_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLTail₁ R R' S S' = cyclicShiftMirrorLambdaLTail₂ R R' S S' := by
  unfold cyclicShiftMirrorLambdaLTail₁ cyclicShiftMirrorLambdaLTail₂
  rw [cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex]

/-- `Λᵐ_L`'s core ending with `Pᵐ`'s G-framing (B5ᵐ). -/
def cyclicShiftMirrorLambdaLCore₃ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZHex R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    cyclicShiftMirrorLambdaLTail₂ R R' S S'

/-- `cyclicShiftMirrorLambdaLCore₂ = cyclicShiftMirrorLambdaLCore₃` up to the tail. -/
theorem lambdaLMirrorCore_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore₂ R R' S S' = cyclicShiftMirrorLambdaLCore₃ R R' S S' := by
  rw [cyclicShiftMirrorLambdaLCore₃, ← lambdaLMirrorTail_eq₂]
  rfl

/-- `Mᵐ₁₁`: `Mᵐ₁₀` with `Λᵐ_L`'s core ending with `(cyclicShiftMirrorOpenP).symm`. -/
def cyclicShiftMirrorMateStrand₈ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore₂ R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₁₀ = Mᵐ₁₁`. -/
theorem mateStrandMirror_eq₈ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₇ R R' S S' = cyclicShiftMirrorMateStrand₈ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₇ cyclicShiftMirrorMateStrand₈
  rw [lambdaLMirrorCore_eq₂]

/-- `Mᵐ₁₂`: `Mᵐ₁₁` with `Pᵐ` in G's framing (brick B5ᵐ) — `Pᵐ` in G's form at the END of `Λᵐ_L`'s core. -/
def cyclicShiftMirrorMateStrand₉ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore₃ R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₁₁ = Mᵐ₁₂`. -/
theorem mateStrandMirror_eq₉ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₈ R R' S S' = cyclicShiftMirrorMateStrand₉ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₈ cyclicShiftMirrorMateStrand₉
  rw [lambdaLMirrorCore_eq₃]

end BraidedMonoidalBicategory
end Cattrace
