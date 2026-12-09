import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.SinkChiSquareDefect
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.UnitCoreDefect
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeOfCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The junction square up to the unit defect, from its event-free core and three sink squares

Ten theorems about a pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no
triangle 2-cell) in a weak symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the class they bind;
proved, no `sorry` (proved by SHEAF G4 hand UV, 2026-12-02; the statement is hand UN's). Write `R' = dR.dual`, `S' = dS.dual`,
`e_R = dR.ev`, `e_S = dS.ev`; `L_R` is the left unitor at `R`, `U_X` the identity 1-cell.

The main theorem:

`tailJunctionPrime_defect dR dS : JPrimeCore R R' S S' → SinkPentagonSquare dR dS → SlideThetaSquare dR dS → SinkBackSquare dR dS →
TailJunctionPrimeDefect dR dS`

The conclusion (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells`) says that the slide chain
`tailSlidePrime dR dS` of the junction square is the unit defect of the junction, `tailJunctionDefect dR dS`, followed by the frames
chain `tailFramesPrime dR dS`; the unit defect is the cell `sinkChiUnitDefect R R'` at the letter `L_R ⊗ U_{R'}` in front of the sink
`e_R`, conjugated by the first step of the slide chain. The hypotheses are those of `tailJunctionPrime_of_squares`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`) — the event-free core of the junction
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) and the sink squares — except the sink square at `χ`: in its place
stands the theorem `sinkChiSquare_defect` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.SinkChiSquareDefect`), which
holds with no hypothesis and up to the defect cell. So `BraidNatRunitTensorWeak R R'`
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`; the theorem names call it "the leaf") is not needed.

## The theorems

For an automorphism `δ` of the letter `L_R ⊗ U_{R'}`:

* `slideChiRhs_upTo dR dS δ : SinkChiSquareUpTo δ⁻¹ e_S e_R → slideChiRhs dR dS = slideDefectOf dR dS δ ≪≫ slideGamma dR dS ≪≫ (step 2 of
  the slide core, whiskered by the sinks)` — the sink square at `χ` up to `δ⁻¹`, behind the head of the slide words. From
  `sinkChiRhs_eq_of_upTo` and `slideCoreStep₂_eq_chiStep`; coherence.
* `slideSinkSquare_upTo dR dS δ : SinkPentagonSquare dR dS → SinkChiSquareUpTo δ⁻¹ e_S e_R → SlideThetaSquare dR dS →
  SinkBackSquare dR dS → tailSlidePrime dR dS = tailJunctionDefectOf dR dS δ ≪≫ tailFramesSlide dR dS` — the sink square of the junction
  up to `δ`. Algebra of isomorphisms on the cut chains `tailFramesSlide_eq`, `tailSlidePrime_eq` with `delta4_exchange`, as in
  `slideSinkSquare_of_squares`.
* `tailFramesSlide_eq_prime_of_core dR dS : JPrimeCore R R' S S' → tailFramesSlide dR dS = tailFramesPrime dR dS` — the frames chain
  with the slide core is the frames chain of the junction square (the core rewritten, then coherence).
* `tailJunctionPrime_upTo dR dS δ` — from the core and the four squares, the one at `χ` up to `δ⁻¹`:
  `TailJunctionPrimeUpTo dR dS δ`. The main theorem is its instance at `δ = sinkChiUnitDefect R R'` with `sinkChiSquare_defect e_S e_R`.

The statement with the hypothesis is the special case:

* `slideDefectOf_refl`, `tailJunctionDefectOf_refl` — the identity of the letter gives the identity of the slide word and of the
  common source;
* `tailJunctionDefect_eq_refl_of_runitTensor dR dS : BraidNatRunitTensorWeak R R' → tailJunctionDefect dR dS = Iso.refl _`, by
  `sinkChiUnitDefect_eq_refl_of_runitTensor` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.UnitCoreDefect`);
* `tailJunctionPrimeUpTo_refl_iff dR dS : TailJunctionPrimeUpTo dR dS (Iso.refl _) ↔ TailJunctionPrime dR dS`;
* `tailJunctionPrimeDefect_iff_of_runitTensor dR dS : BraidNatRunitTensorWeak R R' → (TailJunctionPrimeDefect dR dS ↔ TailJunctionPrime dR dS)`.

No axiom of the monoidal structure is used in this module itself: its proofs are coherence of the composition of 1-cells and algebra
of isomorphisms on the cited facts.

**Source.** No document states it. The junction square is a step of the direct route for the weak big square
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`); this form needs no hypothesis about the braiding at the unit object.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- **The sink square at `χ` up to `δ⁻¹` behind the head of the slide words**: the slide side of that square behind `slideHead` is `δ` at
the letter `L_R ⊗ U_{R'}` of `tailSlideWord₁`, then the sink over the block, then step 2 of the slide core. -/
theorem slideChiRhs_upTo (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual)
    (hχ : SinkChiSquareUpTo δ.symm dS.ev dR.ev) :
    slideChiRhs dR dS =
      slideDefectOf dR dS δ ≪≫ slideGamma dR dS ≪≫
        whiskerRightIso (slideCoreStep₂ R dR.dual S dS.dual) (slideSinks dR dS) := by
  have h := congrArg Iso.hom (sinkChiRhs_eq_of_upTo δ dS.ev dR.ev hχ)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [slideCoreStep₂_eq_chiStep]
  apply Iso.ext
  simp only [slideDefectOf, slideGamma, slideChiRhs, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 (tailSlideWord₁ dR dS) ⊗≫
          slideHead R dR.dual S dS.dual ◁ (sinkChiRhs dS.ev dR.ev).hom ⊗≫
          𝟙 ((slideHead R dR.dual S dS.dual ≫ (braid (S ⊗ dS.dual) R ⊗ₘ 𝟙 dR.dual) ≫ slideRest R dR.dual S dS.dual) ≫
            slideSinks dR dS) := by
        bicategory
    _ = 𝟙 (tailSlideWord₁ dR dS) ⊗≫
          slideHead R dR.dual S dS.dual ◁
            (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (δ.hom ▷ dR.ev) ≫ (sinkOverTensor dS.ev dR.ev).hom ≫
              (chiStep (S ⊗ dS.dual) R dR.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          𝟙 ((slideHead R dR.dual S dS.dual ≫ (braid (S ⊗ dS.dual) R ⊗ₘ 𝟙 dR.dual) ≫ slideRest R dR.dual S dS.dual) ≫
            slideSinks dR dS) := by
        rw [h]
    _ = _ := by bicategory

/-- **The sink square of the junction up to `δ`, from the four squares with the one at `χ` up to `δ⁻¹`**: `slideSinkSquare_of_squares`
with one automorphism — the slide chain is `δ` read on the common source, followed by the frames chain with the slide core. Algebra
of isomorphisms. -/
theorem slideSinkSquare_upTo (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual) (h6 : SinkPentagonSquare dR dS)
    (hχ : SinkChiSquareUpTo δ.symm dS.ev dR.ev) (hθ : SlideThetaSquare dR dS) (hρ : SinkBackSquare dR dS) :
    tailSlidePrime dR dS = tailJunctionDefectOf dR dS δ ≪≫ tailFramesSlide dR dS := by
  unfold SinkPentagonSquare at h6
  unfold SlideThetaSquare at hθ
  unfold SinkBackSquare at hρ
  have e1 := slideChiRhs_upTo dR dS δ hχ
  have e3 := delta4_exchange dR dS
  rw [tailFramesSlide_eq, h6, tailSlidePrime_eq, ← hρ]
  unfold tailJunctionDefectOf
  calc tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ slideLast dR dS ≪≫
          rhoMid dR dS ≪≫ topTail dR dS
      = tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫
          (slideLast dR dS ≪≫ rhoMid dR dS) ≪≫ topTail dR dS := by
        simp only [Iso.trans_assoc]
    _ = tailSlideStep₁ dR dS ≪≫ (tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ rhoSrc dR dS) ≪≫
          whiskerRightIso (slideCoreStep₄ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫ topTail dR dS := by
        rw [e3]
        simp only [Iso.trans_assoc]
    _ = tailSlideStep₁ dR dS ≪≫
          ((slideDefectOf dR dS δ ≪≫ slideGamma dR dS ≪≫
              whiskerRightIso (slideCoreStep₂ R dR.dual S dS.dual) (slideSinks dR dS)) ≪≫
            whiskerRightIso (slideCoreStep₃ R dR.dual S dS.dual) (slideSinks dR dS)) ≪≫
          whiskerRightIso (slideCoreStep₄ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫ topTail dR dS := by
        rw [hθ, e1]
    _ = _ := by
        simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The frames chain with the slide core is the frames chain of the junction square, given the event-free core. -/
theorem tailFramesSlide_eq_prime_of_core (hC : JPrimeCore R dR.dual S dS.dual) :
    tailFramesSlide dR dS = tailFramesPrime dR dS := by
  unfold JPrimeCore at hC
  unfold tailFramesSlide
  rw [← hC]
  apply Iso.ext
  simp only [tailFramesPrime, jPrimeFrames, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **The junction square up to `δ`, from the event-free core and the four squares with the one at `χ` up to `δ⁻¹`.** -/
theorem tailJunctionPrime_upTo (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual) (hC : JPrimeCore R dR.dual S dS.dual)
    (h6 : SinkPentagonSquare dR dS) (hχ : SinkChiSquareUpTo δ.symm dS.ev dR.ev) (hθ : SlideThetaSquare dR dS)
    (hρ : SinkBackSquare dR dS) : TailJunctionPrimeUpTo dR dS δ := by
  unfold TailJunctionPrimeUpTo
  rw [slideSinkSquare_upTo dR dS δ h6 hχ hθ hρ, tailFramesSlide_eq_prime_of_core dR dS hC]

/-- **The junction square up to the unit defect — `BraidNatRunitTensorWeak R R'` is not needed.** From the hypotheses of
`tailJunctionPrime_of_squares` except the sink square at `χ`: the event-free core, `SinkPentagonSquare`, `SlideThetaSquare`,
`SinkBackSquare`. The slide chain of the junction is the unit defect of the junction (the cell `sinkChiUnitDefect R R'` at the letter
`L_R ⊗ U_{R'}` in front of the sink `e_R`, conjugated by the first step of the slide chain) followed by the frames chain. -/
theorem tailJunctionPrime_defect (hC : JPrimeCore R dR.dual S dS.dual) (h6 : SinkPentagonSquare dR dS)
    (hθ : SlideThetaSquare dR dS) (hρ : SinkBackSquare dR dS) : TailJunctionPrimeDefect dR dS :=
  tailJunctionPrime_upTo dR dS (sinkChiUnitDefect R dR.dual) hC h6 (sinkChiSquare_defect dS.ev dR.ev) hθ hρ

/-! ### The statement with the hypothesis `BraidNatRunitTensorWeak R R'` is the special case -/

/-- The identity at the letter `L_R ⊗ U_{R'}` of the slide word is the identity. -/
theorem slideDefectOf_refl :
    slideDefectOf dR dS (Iso.refl (lunit R ⊗ₘ 𝟙 dR.dual)) = Iso.refl (tailSlideWord₁ dR dS) := by
  apply Iso.ext
  simp only [slideDefectOf, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight, Bicategory.whiskerLeft_id]
  bicategory

/-- The identity read on the common source of the junction square is the identity. -/
theorem tailJunctionDefectOf_refl :
    tailJunctionDefectOf dR dS (Iso.refl (lunit R ⊗ₘ 𝟙 dR.dual)) = Iso.refl (halfOpenTailMirror dR dS) := by
  unfold tailJunctionDefectOf
  rw [slideDefectOf_refl, Iso.refl_trans, Iso.self_symm_id]

/-- With `BraidNatRunitTensorWeak R R'` the unit defect of the junction is the identity. -/
theorem tailJunctionDefect_eq_refl_of_runitTensor (hleaf : BraidNatRunitTensorWeak R dR.dual) :
    tailJunctionDefect dR dS = Iso.refl (halfOpenTailMirror dR dS) := by
  unfold tailJunctionDefect
  rw [sinkChiUnitDefect_eq_refl_of_runitTensor R dR.dual hleaf]
  exact tailJunctionDefectOf_refl dR dS

/-- At the identity, the junction square up to `δ` is `TailJunctionPrime dR dS`. -/
theorem tailJunctionPrimeUpTo_refl_iff :
    TailJunctionPrimeUpTo dR dS (Iso.refl (lunit R ⊗ₘ 𝟙 dR.dual)) ↔ TailJunctionPrime dR dS := by
  unfold TailJunctionPrimeUpTo TailJunctionPrime
  rw [tailJunctionDefectOf_refl, Iso.refl_trans]

/-- With `BraidNatRunitTensorWeak R R'`, the junction square up to the unit defect is `TailJunctionPrime dR dS`: the statement with the
hypothesis is the special case. -/
theorem tailJunctionPrimeDefect_iff_of_runitTensor (hleaf : BraidNatRunitTensorWeak R dR.dual) :
    TailJunctionPrimeDefect dR dS ↔ TailJunctionPrime dR dS := by
  unfold TailJunctionPrimeDefect TailJunctionPrime
  rw [tailJunctionDefect_eq_refl_of_runitTensor dR dS hleaf, Iso.refl_trans]

end ShadowEventsUpper

end Cattrace
