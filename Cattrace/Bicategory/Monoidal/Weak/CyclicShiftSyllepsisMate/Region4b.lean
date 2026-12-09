import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms

/-!
# Region 4b of the lower mate identity: the half-mate `Λ_R` in opened form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; G1 hand CS, 2026-11-17, `lean/.sandbox/G1/direct_plans/CS/DESIGN45.md` §4b).
Letters `Z = R ⊗ S'`, `Q = S ⊗ R'`, `W = R' ⊗ R`, `V = S' ⊗ S`; `g = b_{V,W}`, `g' = b_{W,V}`; `P' = cyclicShift S S' R R'`;
`Θ_R = cyclicShiftBraidR R R' S S' : P' ⊙ g ≅ Mid`, whose steps R0–R3 act on `P'` alone, R4 (`cyclicShiftHexR4`) opens `g` by `S_{S',S,W}`
varied along `a•_{S',S,W}`, `a•_{W,S',S}`, and R5–R8 act on the opened word. `prefix₄ := a_{S,R',Z} ⊙ (S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ b_{W,S'}) ⊙
a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W)` is the word R0–R3 produce from `P'` (the left whisker of R4).

* `cyclicShiftBraidRTail`: the factors R5–R8 of `Θ_R` (`CyclicShiftBraiding.lean` l. 185-216) as the `≪⊗≫`-chain they form inside it;
  `cyclicShiftBraidR_eq_tail : Θ_R = Iso.refl _ ≪⊗≫ R0 ≪⊗≫ R1 ≪⊗≫ R2 ≪⊗≫ R3 ≪⊗≫ R4 ≪⊗≫ Tail` is `rfl` (`≪⊗≫` is right-associative).
* `cyclicShiftBraidRHead : P' ≅ prefix₄`: the cells R0–R3 without the trailing `g` (`Θ_R`'s R0–R3 are `Head ▷ g` up to the coherence of `B`).
* `cyclicShiftKitR : prefix₄ ≅ (prefix₄ ⊙ a_{S',S,W} ⊙ hexSTgt S' S W ⊙ a_{W,S',S}) ⊙ g'`: the KIT-opened syllepsis — insert
  `a_{S',S,W} ⊙ a•_{S',S,W}` (`assocUnit S' S W`), insert the strands `hexSTgt S' S W ⊙ hexRTgt W S' S` by the inverse of the strand
  syllepses `syllepsisHexSStrands S' S W` (`(ν_{S',W} ⊗ S)⁻¹`, `ε_a`, `(S' ⊗ ν_{S,W})⁻¹`; G4's `Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`),
  close `hexRTgt W S' S` to `hexRSrc W S' S = a_{W,S',S} ⊙ g' ⊙ a_{S',S,W}` by `R_{W,S',S}⁻¹`, cancel the trailing `a_{S',S,W} ⊙ a•_{S',S,W}`.
* `cyclicShiftKitR_eq` (the core of REGION 4b): `r°⁻¹ ; (prefix₄ ◁ ν_{V,W}⁻¹) ; a°⁻¹ ; ((prefix₄ ◁ R4) ▷ g') = cyclicShiftKitR.hom` — the insertion
  of `g ⊙ g'` followed by R4's opening of `g` IS the kit-opened syllepsis.
* `lambdaR_eq` (REGION 4b): `Λ_R := (varTgtLast ν_{V,W}⁻¹ Θ_R.symm).symm = Head ≪⊗≫ cyclicShiftKitR ≪⊗≫ (Tail ▷ g')` — the half-mate of
  `Θ_R` along `g` is R0–R3, then the kit-opened syllepsis, then R5–R8 whiskered by `g'`.

**Proof (region 4b).** `Λ_R.hom = r°⁻¹ ; (P' ◁ ν⁻¹) ; a°⁻¹ ; (Θ_R.hom ▷ g')` (`varTgtLast` unfolded); `Θ_R`'s R0–R3 are `Head.hom ▷ g`, so by
the interchange law the insertion `P' ◁ ν⁻¹` passes `Head.hom` (`whisker_exchange`), leaving `Head.hom ; [r°⁻¹ ; (prefix₄ ◁ ν⁻¹) ; a°⁻¹ ;
((prefix₄ ◁ R4) ▷ g')] ; (Tail ▷ g')`, and the bracket is `cyclicShiftKitR.hom` by `cyclicShiftKitR_eq`. For that: `R4 = varSrcLast (ε_W)⁻¹
(varSrcFirst (η_{S'SW})⁻¹ (hexS S' S W))` unfolded is `g ◁ ε_W⁻¹` (insert `a•_W ⊙ a_W`), `η.hom ▷ _` (insert `a ⊙ a•` in front of `g`),
`a ◁ hexS.hom ▷ a_W`; the three insertions `ν⁻¹`, `ε_W⁻¹`, `η.hom` act on disjoint factors, so `η.hom` passes the other two
(`whisker_exchange`), which gives `η.hom ; a ◁ Ψ` with `Ψ = a• ◁ (ν⁻¹ ; g ◁ ε_W⁻¹ ▷ g') ; hexS.hom ▷ (a_W ⊙ g')`. On the kit side, the kit identity
`syllepsis_hexS_counit_form S' S W : (hexS.hom ▷ hexRSrc) ; (hexSTgt ◁ hexR.hom) ; Strands.hom = Bundle.hom` solved for `Strands⁻¹` gives
`Strands⁻¹ = Bundle⁻¹ ; (hexS.hom ▷ hexRSrc) ; (hexSTgt ◁ hexR.hom)`; substituted into `cyclicShiftKitR`, the `hexR.hom`/`hexR.inv` pair cancels,
`Bundle⁻¹ = ε⁻¹ ; a• ◁ ν⁻¹ ▷ a ; (a• ⊙ g) ◁ ε_W⁻¹ ▷ (g' ⊙ a)` (its definition), so the kit side is `η.hom ; a ◁ (ε⁻¹ ▷ a•) ; a ◁ (Ψ ▷ a) ▷ a• ;
(… ⊙ g') ◁ η⁻¹`; moving `η⁻¹` (on the trailing `a ⊙ a•`) before `Ψ` by the interchange law leaves `a ◁ (ε⁻¹ ▷ a• ; a° ; a• ◁ η⁻¹) = a ◁ (l° ; r°⁻¹)`,
the triangle identity of the adjoint equivalence `a` at `(S', S, W)` (`assocEquiv_right_triangle_inv`); the rest is the coherence of `B` (`bicategory`).

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region4b.lean`; a transcription by atom map, as Region4a).** `Z ↦ Z^m = S' ⊗ R`,
`Q ↦ Q^m = R' ⊗ S`, `W ↦ W^m = R ⊗ R'`, `V ↦ V^m = S ⊗ S'`; `g = braid V W ↦ g^m = braid (R ⊗ R') (S ⊗ S')`, `g' = braid W V ↦ g'^m = braid (S ⊗ S') (R ⊗ R')`;
`P' = cyclicShift S S' R R' ↦ cyclicShiftMirror S S' R R'`, `Mid ↦ cyclicShiftMirrorMid R R' S S'`; `Θ_R ↦ cyclicShiftMirrorBraidR R R' S S'`
(`CyclicShiftBraidingMirror.lean` l. 175-224). `cyclicShiftBraidRTail ↦ cyclicShiftMirrorBraidRTail` = the mirror's R5–R8 text (l. 197-223) COPIED
VERBATIM, ending in `Iso.refl (cyclicShiftMirrorMid R R' S S')`, so that `cyclicShiftMirrorBraidR_eq_tail` is `rfl`; `cyclicShiftBraidRHead ↦` the
mirror's R0–R3 (l. 178-192: `cyclicShiftMirrorPentR0⁻¹`, `(braidNat (𝟙 S') (assocInv R R' S))⁻¹`, `varSrcFirst (assocCounit S' W^m S) (hexR S' W^m S)`,
`cyclicShiftMirrorPentR3`) with the trailing `g^m` whisker removed; `prefix₄ ↦ prefix₄^m = a•_{S'⊗R,R',S} ⊙ (a_{S',R,R'} ⊗ S) ⊙ (b_{S',W^m} ⊗ S) ⊙
a_{W^m,S',S} ⊙ (W^m ⊗ b_{S',S})` (the left whisker of the mirror's R4, l. 194-195; it ends at `W^m ⊗ (S ⊗ S')`). `R4 = cyclicShiftHexR4 ↦
cyclicShiftMirrorHexR4 = varSrcLast (assocUnit S S' W^m) (varSrcFirst (assocCounit W^m S S') (hexR W^m S S'))` (l. 161-168), whose target is
`(a•_{W^m,S,S'} ⊙ hexRTgt W^m S S') ⊙ a•_{S,S',W^m}`; so `a_{S',S,W} ↦ a•_{W^m,S,S'}`, `a•_{S',S,W} ↦ a_{W^m,S,S'}`, `a_{W,S',S} ↦ a•_{S,S',W^m}`,
`a•_{W,S',S} ↦ a_{S,S',W^m}`. Hexagons: `hexS S' S W ↦ hexR W^m S S'`, `hexR W S' S ↦ hexS S S' W^m`, `hexSTgt S' S W ↦ hexRTgt W^m S S'`,
`hexRTgt W S' S ↦ hexSTgt S S' W^m`, `hexRSrc W S' S (= a_W ⊙ g' ⊙ a) ↦ hexSSrc S S' W^m (= a•_{S,S',W^m} ⊙ g'^m ⊙ a•_{W^m,S,S'})`. Kit:
`syllepsisHexSStrands S' S W ↦ syllepsisHexRStrands W^m S S'`, `syllepsisHexSBundle S' S W ↦ syllepsisHexRBundle W^m S S'`,
`syllepsis_hexS_counit_form S' S W ↦ syllepsis_hexR_counit_form W^m S S'`. The inserted pair: `whiskerLeftIso prefix₄ (assocUnit S' S W)` (inserting
`a ⊙ a•`) `↦ whiskerLeftIso prefix₄^m (assocCounit W^m S S').symm` (inserting `a• ⊙ a`), and the final cancellation `(assocUnit S' S W).symm ↦
assocCounit W^m S S'`. Units in the Bundle: `assocCounit S' S W ↦ (assocUnit W^m S S').symm`, `assocCounit W S' S ↦ (assocUnit S S' W^m).symm`, so the
mirror's `hBundle` has `(assocUnit W^m S S').hom`, `(assocUnit S S' W^m).hom` where the lower has `(assocCounit …).inv`. THE TRIANGLE:
`assocEquiv_right_triangle_inv S' S W` (on `a•_{S',S,W}`, cells `ε⁻¹`, `η⁻¹`: `ε⁻¹ ▷ a• ≫ α ≫ a• ◁ η⁻¹ = λ ≫ ρ⁻¹`) `↦ assoc_left_triangle W^m S S'`
(on `a_{W^m,S,S'}`, cells `η`, `ε`: `η ▷ a ≫ α ≫ a ◁ ε = λ ≫ ρ⁻¹`; `Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis` l. 245, namespace
`Cattrace.BraidedMonoidalBicategory`) — the mirror's three frame atoms are `ε⁻¹` (inserted pair), `η` (from `Bundle^m⁻¹`), `ε` (final cancel).
`varTgtLast (syllepsis V W).symm ↦ varTgtLast (syllepsis (R ⊗ R') (S ⊗ S')).symm`; `whisker_exchange` arguments map atom by atom.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The factors R5–R8 of `Θ_R = cyclicShiftBraidR R R' S S'` as the `≪⊗≫`-chain they form inside it (`CyclicShiftBraiding.lean`
l. 185-216, copied): from the R4-opened word to `Mid`. -/
def cyclicShiftBraidRTail (R R' S S' : B) :=
    -- R5: `R⁻¹`
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
        assocInv S S' (R' ⊗ R))
      (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ (braid S' (R' ⊗ R) ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫
          (braid S' (R' ⊗ R) ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
        braid S (S' ⊗ (R' ⊗ R)))
      (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm
        ((braid S' (R' ⊗ R) ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R6
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (braidNat (𝟙 S) (braid S' (R' ⊗ R))).symm (assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S'))
      (whiskerRightIso (whiskerLeftEquivCounit S (syllepsis (R' ⊗ R) S'))
        (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc S R' (R ⊗ S'))
      (whiskerRightIso (braidNat (𝟙 S) (assocInv R' R S')) (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl (cyclicShiftMid R R' S S')

/-- `Θ_R` is R0–R4 followed by `cyclicShiftBraidRTail` (by `rfl`: `≪⊗≫` is right-associative). -/
theorem cyclicShiftBraidR_eq_tail (R R' S S' : B) :
    cyclicShiftBraidR R R' S S' = Iso.refl _ ≪⊗≫
      -- R0
      whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S')
        (whiskerRightIso (cyclicShiftPentR0 R R' S S').symm (braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
      -- R1
      whiskerLeftIso (assocInv (S ⊗ R') R S')
        (whiskerRightIso (braidNat (assoc S R' R) (𝟙 S')).symm
          (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
      -- R2
      whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
        (whiskerRightIso (varSrcFirst (assocUnit S (R' ⊗ R) S').symm (hexS S (R' ⊗ R) S'))
          (braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
      -- R3
      whiskerRightIso (cyclicShiftPentR3 R R' S S')
        ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫
          braid (S' ⊗ S) (R' ⊗ R)) ≪⊗≫
      -- R4
      whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
        (cyclicShiftHexR4 R R' S S') ≪⊗≫
      cyclicShiftBraidRTail R R' S S' := rfl

/-- The cells R0–R3 of `Θ_R` without the trailing `g = b_{V,W}`: `P' ≅ prefix₄` (`Θ_R`'s R0–R3 are this cell whiskered by `g`). -/
def cyclicShiftBraidRHead (R R' S S' : B) :
    cyclicShift S S' R R' ≅
      assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫
        (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    -- R0
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S') (cyclicShiftPentR0 R R' S S').symm ≪⊗≫
    -- R1
    whiskerLeftIso (assocInv (S ⊗ R') R S')
      (whiskerRightIso (braidNat (assoc S R' R) (𝟙 S')).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    -- R2
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
      (varSrcFirst (assocUnit S (R' ⊗ R) S').symm (hexS S (R' ⊗ R) S')) ≪⊗≫
    -- R3
    whiskerRightIso (cyclicShiftPentR3 R R' S S')
      ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    Iso.refl _

/-- The KIT-opened syllepsis at the end of `prefix₄`: insert `a_{S',S,W} ⊙ a•_{S',S,W}`, insert `hexSTgt S' S W ⊙ hexRTgt W S' S` by the
inverse strand syllepses, close `hexRTgt W S' S` to `a_{W,S',S} ⊙ g' ⊙ a_{S',S,W}` by `R_{W,S',S}⁻¹`, cancel the trailing `a_{S',S,W} ⊙ a•_{S',S,W}`. -/
def cyclicShiftKitR (R R' S S' : B) :
    (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≅ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R))
      (whiskerRightIso (syllepsisHexSStrands S' S (R' ⊗ R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R))
      (whiskerRightIso (hexR (R' ⊗ R) S' S).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R) ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- REGION 4b, core: the insertion of `g ⊙ g'` by `ν_{V,W}⁻¹` followed by R4's opening of `g` is the kit-opened syllepsis. -/
theorem cyclicShiftKitR_eq (R R' S S' : B) :
    (ρ_ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))).inv ≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (syllepsis (S' ⊗ S) (R' ⊗ R)).inv ≫ (α_ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (braid (S' ⊗ S) (R' ⊗ R)) (braid (R' ⊗ R) (S' ⊗ S))).inv ≫
        ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (cyclicShiftHexR4 R R' S S').hom) ▷ braid (R' ⊗ R) (S' ⊗ S) =
      (cyclicShiftKitR R R' S S').hom := by
  have hk := syllepsis_hexS_counit_form S' S (R' ⊗ R)
  have hS : (syllepsisHexSStrands S' S (R' ⊗ R)).inv =
      (syllepsisHexSBundle S' S (R' ⊗ R)).inv ≫ (hexS S' S (R' ⊗ R)).hom ▷ hexRSrc (R' ⊗ R) S' S ≫ hexSTgt S' S (R' ⊗ R) ◁ (hexR (R' ⊗ R) S' S).hom := by
    rw [Iso.eq_inv_comp, ← hk]; simp
  have hBundle : (syllepsisHexSBundle S' S (R' ⊗ R)).inv = 𝟙 (𝟙 (S' ⊗ (S ⊗ (R' ⊗ R)))) ⊗≫ (assocCounit S' S (R' ⊗ R)).inv ⊗≫ assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ▷ assoc S' S (R' ⊗ R)) ⊗≫ (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R)) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ (braid (R' ⊗ R) (S' ⊗ S) ≫ assoc S' S (R' ⊗ R))) ⊗≫ 𝟙 (hexSSrc S' S (R' ⊗ R) ≫ hexRSrc (R' ⊗ R) S' S) := by
    simp only [syllepsisHexSBundle, compCounit₂, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
    bicategory
  have htri := assocEquiv_right_triangle_inv S' S (R' ⊗ R)
  calc _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ≫ (assocUnit S' S (R' ⊗ R)).hom ▷ (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assoc S' S (R' ⊗ R) ◁ ((hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)))) ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        simp only [cyclicShiftHexR4, varSrcLast, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_symm_eq, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((assocUnit S' S (R' ⊗ R)).hom ▷ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≫ (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R)) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assoc S' S (R' ⊗ R) ◁ ((hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)))) ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        rw [whisker_exchange (assocUnit S' S (R' ⊗ R)).hom ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)))]
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ (𝟙 (assocInv S' S (R' ⊗ R)) ⊗≫ assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ (hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocCounit S' S (R' ⊗ R)).inv ▷ assocInv S' S (R' ⊗ R) ≫ (α_ (assocInv S' S (R' ⊗ R)) (assoc S' S (R' ⊗ R)) (assocInv S' S (R' ⊗ R))).hom ≫ assocInv S' S (R' ⊗ R) ◁ (assocUnit S' S (R' ⊗ R)).inv) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ (𝟙 (assocInv S' S (R' ⊗ R)) ⊗≫ assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ (hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        rw [htri]; bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocCounit S' S (R' ⊗ R)).inv ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ (assocInv S' S (R' ⊗ R) ◁ (assocUnit S' S (R' ⊗ R)).inv ≫ (𝟙 (assocInv S' S (R' ⊗ R)) ⊗≫ assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ (hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ▷ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R))) ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocCounit S' S (R' ⊗ R)).inv ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((𝟙 (assocInv S' S (R' ⊗ R)) ⊗≫ assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ (hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ▷ (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R)) ≫ (hexSTgt S' S (R' ⊗ R) ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocUnit S' S (R' ⊗ R)).inv) ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        rw [whisker_exchange (𝟙 (assocInv S' S (R' ⊗ R)) ⊗≫ assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ⊗≫ braid (S' ⊗ S) (R' ⊗ R) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ 𝟙 (braid (S' ⊗ S) (R' ⊗ R) ≫ assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ (hexS S' S (R' ⊗ R)).hom ▷ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) (assocUnit S' S (R' ⊗ R)).inv]
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocCounit S' S (R' ⊗ R)).inv ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ▷ assoc S' S (R' ⊗ R))) ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ (((assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R)) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ (braid (R' ⊗ R) (S' ⊗ S) ≫ assoc S' S (R' ⊗ R)))) ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ (((hexS S' S (R' ⊗ R)).hom ▷ hexRSrc (R' ⊗ R) S' S) ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R) ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocUnit S' S (R' ⊗ R)).inv ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ⊗≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocCounit S' S (R' ⊗ R)).inv ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((assocInv S' S (R' ⊗ R) ◁ ((syllepsis (S' ⊗ S) (R' ⊗ R)).inv ▷ assoc S' S (R' ⊗ R))) ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ (((assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R)) ◁ ((assocCounit (R' ⊗ R) S' S).inv ▷ (braid (R' ⊗ R) (S' ⊗ S) ≫ assoc S' S (R' ⊗ R)))) ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((((hexS S' S (R' ⊗ R)).hom ▷ hexRSrc (R' ⊗ R) S' S ≫ hexSTgt S' S (R' ⊗ R) ◁ (hexR (R' ⊗ R) S' S).hom) ≫ hexSTgt S' S (R' ⊗ R) ◁ (hexR (R' ⊗ R) S' S).inv) ▷ assocInv S' S (R' ⊗ R)) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R) ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocUnit S' S (R' ⊗ R)).inv ⊗≫ 𝟙 (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ (assoc S' S (R' ⊗ R) ≫ hexSTgt S' S (R' ⊗ R)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
    _ = _ := by
        simp only [cyclicShiftKitR, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
          bicategoricalIsoComp, hS, hBundle]
        bicategory

set_option maxHeartbeats 1000000 in
/-- REGION 4b: the half-mate `Λ_R = (varTgtLast ν_{V,W}⁻¹ Θ_R.symm).symm : P' ≅ Mid ⊙ g'` of `Θ_R` along `g` is R0–R3 (`cyclicShiftBraidRHead`),
the kit-opened syllepsis (`cyclicShiftKitR`) and R5–R8 whiskered by `g'`. -/
theorem lambdaR_eq (R R' S S' : B) :
    (varTgtLast (syllepsis (S' ⊗ S) (R' ⊗ R)).symm (cyclicShiftBraidR R R' S S').symm).symm =
      cyclicShiftBraidRHead R R' S S' ≪⊗≫ cyclicShiftKitR R R' S S' ≪⊗≫
        whiskerRightIso (cyclicShiftBraidRTail R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) := by
  ext
  rw [cyclicShiftBraidR_eq_tail]
  simp only [varTgtLast, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq, whiskerRightIso_inv, whiskerLeftIso_inv,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 (cyclicShift S S' R R') ⊗≫ ((cyclicShift S S' R R') ◁ (syllepsis (S' ⊗ S) (R' ⊗ R)).inv ≫ (cyclicShiftBraidRHead R R' S S').hom ▷ (braid (S' ⊗ S) (R' ⊗ R) ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (cyclicShiftHexR4 R R' S S').hom) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ (cyclicShiftBraidRTail R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShiftMid R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        simp only [cyclicShiftBraidRHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Iso.symm_hom]
        bicategory
    _ = 𝟙 (cyclicShift S S' R R') ⊗≫ ((cyclicShiftBraidRHead R R' S S').hom ▷ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (syllepsis (S' ⊗ S) (R' ⊗ R)).inv) ⊗≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (cyclicShiftHexR4 R R' S S').hom) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ (cyclicShiftBraidRTail R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShiftMid R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        rw [whisker_exchange (cyclicShiftBraidRHead R R' S S').hom (syllepsis (S' ⊗ S) (R' ⊗ R)).inv]
    _ = 𝟙 (cyclicShift S S' R R') ⊗≫ (cyclicShiftBraidRHead R R' S S').hom ⊗≫ ((ρ_ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))).inv ≫ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (syllepsis (S' ⊗ S) (R' ⊗ R)).inv ≫ (α_ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (braid (S' ⊗ S) (R' ⊗ R)) (braid (R' ⊗ R) (S' ⊗ S))).inv ≫ ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (cyclicShiftHexR4 R R' S S').hom) ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫ (cyclicShiftBraidRTail R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShiftMid R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        bicategory
    _ = 𝟙 (cyclicShift S S' R R') ⊗≫ (cyclicShiftBraidRHead R R' S S').hom ⊗≫ (cyclicShiftKitR R R' S S').hom ⊗≫ (cyclicShiftBraidRTail R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShiftMid R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        rw [cyclicShiftKitR_eq]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory

end Cattrace
