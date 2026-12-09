import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms

/-!
# Region 4b of the MIRROR mate identity: the half-mate `Λᵐ_R` in opened form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate`; G1 hand BB, 2026-11-17): the TRANSCRIPTION of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region4b` (landing 20261117T215757-G1-1394630, md5 bbab3e9e) through the mirror
dictionary of `def_shadow_functor_either_side` (CS's docstring; `lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`), by the same atom map as Region4a.
Letters `Zᵐ = S' ⊗ R`, `Qᵐ = R' ⊗ S`, `Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`; `gᵐ = b_{Wᵐ,Vᵐ}`, `g'ᵐ = b_{Vᵐ,Wᵐ}`; `P'ᵐ = cyclicShiftMirror S S' R R'`;
`Θᵐ_R = cyclicShiftMirrorBraidR R R' S S' : P'ᵐ ⊙ gᵐ ≅ Midᵐ`, whose steps R0–R3 act on `P'ᵐ` alone, R4 (`cyclicShiftMirrorHexR4`) opens `gᵐ` by
`R_{Wᵐ,S,S'}` varied along `a_{Wᵐ,S,S'}`, `a_{S,S',Wᵐ}`, and R5–R8 act on the opened word. `prefix₄ᵐ := a•_{Zᵐ,R',S} ⊙ (a_{S',R,R'} ⊗ S) ⊙
(b_{S',Wᵐ} ⊗ S) ⊙ a_{Wᵐ,S',S} ⊙ (Wᵐ ⊗ b_{S',S})` is the word R0–R3 produce from `P'ᵐ` (the left whisker of R4).

The dictionary, cell by cell (lower → mirror): `W, V ↦ Wᵐ, Vᵐ`; `g, g' ↦ gᵐ, g'ᵐ`; `ν_{V,W} ↦ ν_{Wᵐ,Vᵐ}`; `prefix₄ ↦ prefix₄ᵐ` factor by factor;
`a_{S',S,W} ↦ a•_{Wᵐ,S,S'}`, `a•_{S',S,W} ↦ a_{Wᵐ,S,S'}`, `a_{W,S',S} ↦ a•_{S,S',Wᵐ}`, `a•_{W,S',S} ↦ a_{S,S',Wᵐ}`; `hexS S' S W ↦ hexR Wᵐ S S'`,
`hexR W S' S ↦ hexS S S' Wᵐ` (and `Src/Tgt` alike); the kit `syllepsis_hexS_counit_form S' S W ↦ syllepsis_hexR_counit_form Wᵐ S S'` with
`syllepsisHexSStrands/Bundle ↦ syllepsisHexRStrands/Bundle`; the inserted pair `assocUnit S' S W ↦ (assocCounit Wᵐ S S').symm` and the final
cancellation `(assocUnit S' S W).symm ↦ assocCounit Wᵐ S S'`; the Bundle's `(assocCounit S' S W)⁻¹, (assocCounit W S' S)⁻¹ ↦ (assocUnit Wᵐ S S').hom,
(assocUnit S S' Wᵐ).hom`; THE TRIANGLE `assocEquiv_right_triangle_inv S' S W ↦ assoc_left_triangle Wᵐ S S'` (`η^a ▷ a ; a° ; a ◁ ε^a = l° ; r°⁻¹` on
`a_{Wᵐ,S,S'}`: the mirror's frame atoms are `(ε^a)⁻¹` (inserted pair), `η^a` (from `Bundleᵐ⁻¹`), `ε^a` (final cancel)). Whiskering sides and the
composition order are unchanged.

* `cyclicShiftMirrorBraidRTail`: the factors R5–R8 of `Θᵐ_R` (`CyclicShiftBraidingMirror.lean` l. 197-223, copied verbatim) as the `≪⊗≫`-chain
  they form inside it; `cyclicShiftMirrorBraidR_eq_tail : Θᵐ_R = Iso.refl _ ≪⊗≫ R0 ≪⊗≫ R1 ≪⊗≫ R2 ≪⊗≫ R3 ≪⊗≫ R4 ≪⊗≫ Tail` is `rfl`.
* `cyclicShiftMirrorBraidRHead : P'ᵐ ≅ prefix₄ᵐ`: the cells R0–R3 (l. 178-192) without the trailing `gᵐ` whisker.
* `cyclicShiftMirrorKitR : prefix₄ᵐ ≅ (prefix₄ᵐ ⊙ a•_{Wᵐ,S,S'} ⊙ hexRTgt Wᵐ S S' ⊙ a•_{S,S',Wᵐ}) ⊙ g'ᵐ`: the KIT-opened syllepsis — insert
  `a•_{Wᵐ,S,S'} ⊙ a_{Wᵐ,S,S'}` (`(assocCounit Wᵐ S S')⁻¹`), insert the strands `hexRTgt Wᵐ S S' ⊙ hexSTgt S S' Wᵐ` by the inverse strand syllepses
  `syllepsisHexRStrands Wᵐ S S'`, close `hexSTgt S S' Wᵐ` to `hexSSrc S S' Wᵐ = a•_{S,S',Wᵐ} ⊙ g'ᵐ ⊙ a•_{Wᵐ,S,S'}` by `S_{S,S',Wᵐ}⁻¹`, cancel the
  trailing `a•_{Wᵐ,S,S'} ⊙ a_{Wᵐ,S,S'}` (`assocCounit Wᵐ S S'`).
* `cyclicShiftMirrorKitR_eq` (the core): `r°⁻¹ ; (prefix₄ᵐ ◁ ν_{Wᵐ,Vᵐ}⁻¹) ; a°⁻¹ ; ((prefix₄ᵐ ◁ R4ᵐ) ▷ g'ᵐ) = cyclicShiftMirrorKitR.hom`.
* `lambdaRMirror_eq` (REGION 4b, mirror): `Λᵐ_R := (varTgtLast ν_{Wᵐ,Vᵐ}⁻¹ (Θᵐ_R).symm).symm = Head ≪⊗≫ cyclicShiftMirrorKitR ≪⊗≫ (Tail ▷ g'ᵐ)`.

**Proof.** CS's two proofs read through the dictionary step for step (`cyclicShiftKitR_eq`: the kit identity solved for `Strands⁻¹`, the
Bundle as a `⊗≫`-word, the eight-step calc with the three insertions passed by `whisker_exchange`, the left triangle of `a` at `(Wᵐ, S, S')`, the
`hexR` hom/inv pair cancelled, coherence; `lambdaR_eq`: `varTgtLast` unfolded, the insertion passed `Head` by `whisker_exchange`, the bracket
rewritten by `cyclicShiftMirrorKitR_eq`, coherence). NOT a transcription: the triangle identity's form (the left triangle of `a_{Wᵐ,S,S'}`, as
CS's corrected dictionary says), the Tail/R0–R4 texts (the landed mirror's, not the image of CS's), and the removal of simp arguments that become
unused under the map (noted in the lemmas); every other step is the atom-by-atom image of CS's text.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The factors R5–R8 of `Θᵐ_R = cyclicShiftMirrorBraidR R R' S S'` as the `≪⊗≫`-chain they form inside it (`CyclicShiftBraidingMirror.lean`
l. 197-223, copied): from the R4-opened word to `Midᵐ`. -/
def cyclicShiftMirrorBraidRTail (R R' S S' : B) :=
    -- R5: `S⁻¹`
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
        assoc (R ⊗ R') S' S)
      (whiskerRightIso (hexS (R ⊗ R') S' S).symm
        (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ braid (R ⊗ R') S') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm
        (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫
          (𝟙 S ⊗ₘ braid (R ⊗ R') S') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
        braid ((R ⊗ R') ⊗ S') S)
      (whiskerRightIso (assocCounit S (R ⊗ R') S')
        ((𝟙 S ⊗ₘ braid (R ⊗ R') S') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R6
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (braidNat (braid (R ⊗ R') S') (𝟙 S)).symm (assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R7
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' (R ⊗ R')) S)
        (braid (S' ⊗ (R ⊗ R')) S ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R8
    whiskerLeftIso (assocInv (S' ⊗ R) R' S)
      (whiskerRightIso (braidNat (assoc S' R R') (𝟙 S)) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl (cyclicShiftMirrorMid R R' S S')

/-- `Θᵐ_R` is R0–R4 followed by `cyclicShiftMirrorBraidRTail` (by `rfl`: `≪⊗≫` is right-associative). -/
theorem cyclicShiftMirrorBraidR_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorBraidR R R' S S' = Iso.refl _ ≪⊗≫
    -- R0
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)))
      (whiskerRightIso (cyclicShiftMirrorPentR0 R R' S S').symm (braid (R ⊗ R') (S ⊗ S'))) ≪⊗≫
    -- R1
    whiskerLeftIso (assoc S' R (R' ⊗ S))
      (whiskerRightIso (braidNat (𝟙 S') (assocInv R R' S)).symm
        (assoc (R ⊗ R') S S' ≫ braid (R ⊗ R') (S ⊗ S'))) ≪⊗≫
    -- R2
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))
      (whiskerRightIso (varSrcFirst (assocCounit S' (R ⊗ R') S) (hexR S' (R ⊗ R') S))
        (braid (R ⊗ R') (S ⊗ S'))) ≪⊗≫
    -- R3
    whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
      ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫
        braid (R ⊗ R') (S ⊗ S')) ≪⊗≫
    -- R4
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
        assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
      (cyclicShiftMirrorHexR4 R R' S S') ≪⊗≫
      cyclicShiftMirrorBraidRTail R R' S S' := rfl

/-- The cells R0–R3 of `Θᵐ_R` without the trailing `gᵐ = b_{Wᵐ,Vᵐ}`: `P'ᵐ ≅ prefix₄ᵐ` (`Θᵐ_R`'s R0–R3 are this cell whiskered by `gᵐ`). -/
def cyclicShiftMirrorBraidRHead (R R' S S' : B) :
    cyclicShiftMirror S S' R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    -- R0
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S))) (cyclicShiftMirrorPentR0 R R' S S').symm ≪⊗≫
    -- R1
    whiskerLeftIso (assoc S' R (R' ⊗ S))
      (whiskerRightIso (braidNat (𝟙 S') (assocInv R R' S)).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    -- R2
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))
      (varSrcFirst (assocCounit S' (R ⊗ R') S) (hexR S' (R ⊗ R') S)) ≪⊗≫
    -- R3
    whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
      ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- The KIT-opened syllepsis at the end of `prefix₄ᵐ`: insert `a•_{Wᵐ,S,S'} ⊙ a_{Wᵐ,S,S'}`, insert `hexRTgt Wᵐ S S' ⊙ hexSTgt S S' Wᵐ` by the
inverse strand syllepses, close `hexSTgt S S' Wᵐ` to `a•_{S,S',Wᵐ} ⊙ g'ᵐ ⊙ a•_{Wᵐ,S,S'}` by `S_{S,S',Wᵐ}⁻¹`, cancel the trailing
`a•_{Wᵐ,S,S'} ⊙ a_{Wᵐ,S,S'}`. The mirror of `cyclicShiftKitR`. -/
def cyclicShiftMirrorKitR (R R' S S' : B) :
    (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≅ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S')
      (whiskerRightIso (syllepsisHexRStrands (R ⊗ R') S S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S')
      (whiskerRightIso (hexS S S' (R ⊗ R')).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S' ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) (assocCounit (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- REGION 4b (mirror), core: the insertion of `gᵐ ⊙ g'ᵐ` by `ν_{Wᵐ,Vᵐ}⁻¹` followed by R4's opening of `gᵐ` is the kit-opened syllepsis
(CS's `cyclicShiftKitR_eq` through the dictionary; the left triangle `assoc_left_triangle Wᵐ S S'`). -/
theorem cyclicShiftMirrorKitR_eq (R R' S S' : B) :
    (ρ_ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))).inv ≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (syllepsis (R ⊗ R') (S ⊗ S')).inv ≫ (α_ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (braid (R ⊗ R') (S ⊗ S')) (braid (S ⊗ S') (R ⊗ R'))).inv ≫
        ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (cyclicShiftMirrorHexR4 R R' S S').hom) ▷ braid (S ⊗ S') (R ⊗ R') =
      (cyclicShiftMirrorKitR R R' S S').hom := by
  have hk := syllepsis_hexR_counit_form (R ⊗ R') S S'
  have hS : (syllepsisHexRStrands (R ⊗ R') S S').inv =
      (syllepsisHexRBundle (R ⊗ R') S S').inv ≫ (hexR (R ⊗ R') S S').hom ▷ hexSSrc S S' (R ⊗ R') ≫ hexRTgt (R ⊗ R') S S' ◁ (hexS S S' (R ⊗ R')).hom := by
    rw [Iso.eq_inv_comp, ← hk]; simp
  have hBundle : (syllepsisHexRBundle (R ⊗ R') S S').inv = 𝟙 (𝟙 (((R ⊗ R') ⊗ S) ⊗ S')) ⊗≫ (assocUnit (R ⊗ R') S S').hom ⊗≫ assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ▷ assocInv (R ⊗ R') S S') ⊗≫ (assoc (R ⊗ R') S S' ≫ braid (R ⊗ R') (S ⊗ S')) ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ (braid (S ⊗ S') (R ⊗ R') ≫ assocInv (R ⊗ R') S S')) ⊗≫ 𝟙 (hexRSrc (R ⊗ R') S S' ≫ hexSSrc S S' (R ⊗ R')) := by
    simp only [syllepsisHexRBundle, compCounit₂, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
    bicategory
  have htri := assoc_left_triangle (R ⊗ R') S S'
  calc _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ≫ (assocCounit (R ⊗ R') S S').inv ▷ (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocInv (R ⊗ R') S S' ◁ ((hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')))) ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        simp only [cyclicShiftMirrorHexR4, varSrcLast, varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((assocCounit (R ⊗ R') S S').inv ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≫ (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S') ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')))) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocInv (R ⊗ R') S S' ◁ ((hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')))) ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        rw [whisker_exchange (assocCounit (R ⊗ R') S S').inv ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')))]
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ (𝟙 (assoc (R ⊗ R') S S') ⊗≫ assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ (hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        bicategory
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assocUnit (R ⊗ R') S S').hom ▷ assoc (R ⊗ R') S S' ≫ (α_ (assoc (R ⊗ R') S S') (assocInv (R ⊗ R') S S') (assoc (R ⊗ R') S S')).hom ≫ assoc (R ⊗ R') S S' ◁ (assocCounit (R ⊗ R') S S').hom) ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ (𝟙 (assoc (R ⊗ R') S S') ⊗≫ assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ (hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        rw [htri]; bicategory
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assocUnit (R ⊗ R') S S').hom ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ (assoc (R ⊗ R') S S' ◁ (assocCounit (R ⊗ R') S S').hom ≫ (𝟙 (assoc (R ⊗ R') S S') ⊗≫ assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ (hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))) ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        bicategory
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assocUnit (R ⊗ R') S S').hom ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((𝟙 (assoc (R ⊗ R') S S') ⊗≫ assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ (hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ▷ (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S') ≫ (hexRTgt (R ⊗ R') S S' ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) ◁ (assocCounit (R ⊗ R') S S').hom) ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        rw [whisker_exchange (𝟙 (assoc (R ⊗ R') S S') ⊗≫ assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ⊗≫ braid (R ⊗ R') (S ⊗ S') ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ 𝟙 (braid (R ⊗ R') (S ⊗ S') ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ (hexR (R ⊗ R') S S').hom ▷ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) (assocCounit (R ⊗ R') S S').hom]
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assocUnit (R ⊗ R') S S').hom ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ▷ assocInv (R ⊗ R') S S')) ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ (((assoc (R ⊗ R') S S' ≫ braid (R ⊗ R') (S ⊗ S')) ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ (braid (S ⊗ S') (R ⊗ R') ≫ assocInv (R ⊗ R') S S'))) ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ (((hexR (R ⊗ R') S S').hom ▷ hexSSrc S S' (R ⊗ R')) ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S' ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) ◁ (assocCounit (R ⊗ R') S S').hom ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        bicategory
    _ = 𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ⊗≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assocUnit (R ⊗ R') S S').hom ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((assoc (R ⊗ R') S S' ◁ ((syllepsis (R ⊗ R') (S ⊗ S')).inv ▷ assocInv (R ⊗ R') S S')) ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ (((assoc (R ⊗ R') S S' ≫ braid (R ⊗ R') (S ⊗ S')) ◁ ((assocUnit S S' (R ⊗ R')).hom ▷ (braid (S ⊗ S') (R ⊗ R') ≫ assocInv (R ⊗ R') S S'))) ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((((hexR (R ⊗ R') S S').hom ▷ hexSSrc S S' (R ⊗ R') ≫ hexRTgt (R ⊗ R') S S' ◁ (hexS S S' (R ⊗ R')).hom) ≫ hexRTgt (R ⊗ R') S S' ◁ (hexS S S' (R ⊗ R')).inv) ▷ assoc (R ⊗ R') S S') ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S' ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) ◁ (assocCounit (R ⊗ R') S S').hom ⊗≫ 𝟙 (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ (assocInv (R ⊗ R') S S' ≫ hexRTgt (R ⊗ R') S S') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) := by
        simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
    _ = _ := by
        simp only [cyclicShiftMirrorKitR, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
          bicategoricalIsoComp, hS, hBundle]
        bicategory

set_option maxHeartbeats 1000000 in
/-- REGION 4b (mirror): the half-mate `Λᵐ_R = (varTgtLast ν_{Wᵐ,Vᵐ}⁻¹ (Θᵐ_R).symm).symm : P'ᵐ ≅ Midᵐ ⊙ g'ᵐ` of `Θᵐ_R` along `gᵐ` is R0–R3
(`cyclicShiftMirrorBraidRHead`), the kit-opened syllepsis (`cyclicShiftMirrorKitR`) and R5–R8 whiskered by `g'ᵐ`. -/
theorem lambdaRMirror_eq (R R' S S' : B) :
    (varTgtLast (syllepsis (R ⊗ R') (S ⊗ S')).symm (cyclicShiftMirrorBraidR R R' S S').symm).symm =
      cyclicShiftMirrorBraidRHead R R' S S' ≪⊗≫ cyclicShiftMirrorKitR R R' S S' ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorBraidRTail R R' S S') (braid (S ⊗ S') (R ⊗ R')) := by
  ext
  rw [cyclicShiftMirrorBraidR_eq_tail]
  simp only [varTgtLast, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq, whiskerRightIso_inv, whiskerLeftIso_inv,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 (cyclicShiftMirror S S' R R') ⊗≫ ((cyclicShiftMirror S S' R R') ◁ (syllepsis (R ⊗ R') (S ⊗ S')).inv ≫ (cyclicShiftMirrorBraidRHead R R' S S').hom ▷ (braid (R ⊗ R') (S ⊗ S') ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (cyclicShiftMirrorHexR4 R R' S S').hom) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (cyclicShiftMirrorBraidRTail R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirrorMid R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by
        simp only [cyclicShiftMirrorBraidRHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Iso.symm_hom]
        bicategory
    _ = 𝟙 (cyclicShiftMirror S S' R R') ⊗≫ ((cyclicShiftMirrorBraidRHead R R' S S').hom ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (syllepsis (R ⊗ R') (S ⊗ S')).inv) ⊗≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (cyclicShiftMirrorHexR4 R R' S S').hom) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (cyclicShiftMirrorBraidRTail R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirrorMid R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by
        rw [whisker_exchange (cyclicShiftMirrorBraidRHead R R' S S').hom (syllepsis (R ⊗ R') (S ⊗ S')).inv]
    _ = 𝟙 (cyclicShiftMirror S S' R R') ⊗≫ (cyclicShiftMirrorBraidRHead R R' S S').hom ⊗≫ ((ρ_ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))).inv ≫ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (syllepsis (R ⊗ R') (S ⊗ S')).inv ≫ (α_ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (braid (R ⊗ R') (S ⊗ S')) (braid (S ⊗ S') (R ⊗ R'))).inv ≫ ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (cyclicShiftMirrorHexR4 R R' S S').hom) ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫ (cyclicShiftMirrorBraidRTail R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirrorMid R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by
        bicategory
    _ = 𝟙 (cyclicShiftMirror S S' R R') ⊗≫ (cyclicShiftMirrorBraidRHead R R' S S').hom ⊗≫ (cyclicShiftMirrorKitR R R' S S').hom ⊗≫ (cyclicShiftMirrorBraidRTail R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirrorMid R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by
        rw [cyclicShiftMirrorKitR_eq]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory

end Cattrace
