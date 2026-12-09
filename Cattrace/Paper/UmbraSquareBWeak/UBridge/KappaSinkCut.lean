import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen

/-!
# The cut of the openings at the half-open words: the sink phase factors out, and the head swap passes it

Two words, two 2-isomorphisms and five theorems, proved, no `sorry` (typed by SHEAF G4 hand UC, 2026-12-02). Everything is on raw
events: no datum, no triangle 2-cell.

## In words

`I` is the unit 0-cell, `b` the braiding, `L` the left unitor, `L•` its adjoint inverse. For lower events `dR = (c_R, e_R)`,
`dS = (c_S, e_S)` (`ShadowEvents`; `R' = dR.dual`, `S' = dS.dual`) and boxes `M : R ⟶ S`, `N : S ⟶ R`, the lower opening
`ShadowEvents.kappaLower dR dS M N` is a chain of twenty cells k1–k20 and the lower swap `ShadowEvents.sigmaLower dR dS M N` a chain of
four, `ŝ1`, `ŝ2`, `Θ_{R,S} = cyclicShiftBraid R R' S S'`, `ŝ4` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`); `kappaTail₁₄ dR dS M N`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`) is the chain of the cells k14–k20 under their head whiskerings, and
`ShadowEventsUpper.kappaMirrorTail_14 dR dS M N` (`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`) the chain of the cells
k14°–k20° of the mirror opening. `P_{R,S} = cyclicShift R R' S S'`.

* `halfOpenHead dR dS M N = L•_I ⊙ (c_S ⊗ c_R) ⊙ ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})) : I ⟶ (R ⊗ S') ⊗ (S ⊗ R')` — the head of the half-open lower word;
* `halfOpenHeadSwapped dR dS M N = L•_I ⊙ (c_R ⊗ c_S) ⊙ ((M ⊗ U_{R'}) ⊗ (N ⊗ U_{S'})) : I ⟶ (S ⊗ R') ⊗ (R ⊗ S')` — the head after the swap
  cells `ŝ1`, `ŝ2`;
* `headSwap dR dS M N : halfOpenHead dR dS M N ≅ halfOpenHeadSwapped dR dS M N ⊙ b_{S⊗R',R⊗S'}` — the cells `ŝ1`, `ŝ2` on the head alone
  (`ShadowEvents.s1 dR dS`, `ShadowEvents.s2 dR dS M N`, whiskered);
* `sigmaTailLower dR dS : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⊙ (e_R ⊗ e_S) ⊙ L_I ≅ P_{S,R} ⊙ (e_S ⊗ e_R) ⊙ L_I` — the cells `Θ_{R,S}`, `ŝ4` on the tail alone
  (`cyclicShiftBraid R R' S S'`, `ShadowEvents.s4 dR dS`, whiskered).

The theorems (`sinkPhase`, `sinkPhaseMirror` are the sink phases of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase`,
`halfOpenTail`, `halfOpenHeadMirror` the words of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`):

* `kappaTail₁₄_eq_head_sinkPhase`: `kappaTail₁₄ dR dS M N` is `sinkPhase dR dS` behind `halfOpenHead dR dS M N` (coherence only);
* `ShadowEventsUpper.kappaMirrorTail_14_eq_head_sinkPhaseMirror`: for upper events, `kappaMirrorTail_14 dR dS M N` is
  `sinkPhaseMirror dR dS` behind `halfOpenHeadMirror dR dS M N` (coherence only);
* `sigmaLower_eq_headSwap_sigmaTailLower`: `sigmaLower dR dS M N` is `headSwap dR dS M N` before the frame and the sinks, followed by
  `sigmaTailLower dR dS` behind `halfOpenHeadSwapped dR dS M N` (coherence only);
* **(I)** `headSwap_sinkPhase_exchange`: the sink phase behind the head, followed by the head swap before the target of the sink
  phase, is the head swap before `halfOpenTail dR dS` followed by the sink phase behind the swapped head and the block braiding —
  the interchange law `whisker_exchange`, nothing else;
* `kappaTail₁₄_trans_sigmaLower`: `kappaTail₁₄ dR dS M N ≪≫ sigmaLower dR dS M N` is the head swap before `halfOpenTail dR dS`, then
  the sink phase behind the swapped head and the block braiding, then `sigmaTailLower dR dS` behind the swapped head — from (I) and
  the two factorizations.

## The class and the landed facts

Everything is typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it; their proofs use the definitions, the
interchange law and coherence of the bicategory only. Landed cells: `kappaTail₁₄` and the tails after it
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); `kappaMirrorTail_14` and the tails after it
(`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`); `sigmaLower`, `s1`, `s2`, `s4`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`); `cyclicShiftBraid` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`).

## Where it stands

In the bridge (U) of G4's direct route for the weak big square, the square (A-κ) — the proposition
`ShadowEventsUpper.KappaSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace` — compares the mirror opening with the lower
opening at the braided events followed by a lower swap. By the last theorem the tail of the opening followed by the whole swap
splits into cells on the head and cells on the tail, so that the square can be cut at the half-open words into a head square and a
tail square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (M : R ⟶ S) (N : S ⟶ R)

/-- The head of the half-open lower word (after k13, before the swap): `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1))`. -/
abbrev halfOpenHead : unitObj B ⟶ (R ⊗ dS.dual) ⊗ (S ⊗ dR.dual) :=
  lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))

/-- The head of the half-open lower word after the swap cells `ŝ1`, `ŝ2`: `L•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((M ⊗ 1) ⊗ (N ⊗ 1'))`. -/
abbrev halfOpenHeadSwapped : unitObj B ⟶ (S ⊗ dR.dual) ⊗ (R ⊗ dS.dual) :=
  lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))

/-- The swap cells `ŝ1`, `ŝ2` on the head alone: `head ≅ head' ⊙ b_{S⊗R',R⊗S'}` (`s1 dR dS`, `s2 dR dS M N`, whiskered). -/
def headSwap :
    halfOpenHead dR dS M N ≅ halfOpenHeadSwapped dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (s1 dR dS) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (s2 dR dS M N)) ≪⊗≫
    Iso.refl _

/-- The swap cells `Θ_{R,S}`, `ŝ4` on the tail alone:
`b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I ≅ P_{S,R} ⊙ (E'_S ⊗ E'_R) ⊙ L_I` (`cyclicShiftBraid R R' S S'`, `s4 dR dS`, whiskered). -/
def sigmaTailLower :
    braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftBraid R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (s4 dR dS) ≪⊗≫
    Iso.refl _

/-- **The lower sink phase factors out of the tail of `κ`**: the tail `kappaTail₁₄ dR dS M N` (the cells k14–k20 of `kappaLower` under
their three head whiskerings) is the head whiskered with `sinkPhase dR dS`. Coherence of `⊙` only. -/
theorem kappaTail₁₄_eq_head_sinkPhase :
    kappaTail₁₄ dR dS M N =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (halfOpenHead dR dS M N) (sinkPhase dR dS) ≪⊗≫ Iso.refl _ := by
  apply Iso.ext
  unfold kappaTail₁₄ kappaTail₁₅ kappaTail₁₆ kappaTail₁₇ kappaTail₁₈ kappaTail₁₉ kappaTail₂₀ sinkPhase
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **The swap factors into its head part and its tail part**: `sigmaLower dR dS M N = (headSwap ▷ frame and sinks) ;
(head' ◁ sigmaTailLower)`. Coherence of `⊙` only. -/
theorem sigmaLower_eq_headSwap_sigmaTailLower :
    sigmaLower dR dS M N =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (headSwap dR dS M N)
          (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
        whiskerLeftIso (halfOpenHeadSwapped dR dS M N) (sigmaTailLower dR dS) ≪⊗≫ Iso.refl _ := by
  apply Iso.ext
  unfold sigmaLower headSwap sigmaTailLower
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **(I)**: the swap cells `ŝ1`, `ŝ2` (on the head) commute with the sink phase k14–k20 (on the tail) — the interchange law. -/
theorem headSwap_sinkPhase_exchange :
    whiskerLeftIso (halfOpenHead dR dS M N) (sinkPhase dR dS) ≪≫
        whiskerRightIso (headSwap dR dS M N)
          (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) =
      whiskerRightIso (headSwap dR dS M N) (halfOpenTail dR dS) ≪≫
        whiskerLeftIso (halfOpenHeadSwapped dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (sinkPhase dR dS) := by
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact whisker_exchange (headSwap dR dS M N).hom (sinkPhase dR dS).hom

/-- **The cut of `κ̂ ; σ̂` at the half-open word**: the tail of the opening followed by the whole swap is the swap cells `ŝ1`, `ŝ2` on the
head, then the sink phase behind the block braiding, then `Θ_{R,S}`, `ŝ4` on the tail. From (I) and the two factorizations. -/
theorem kappaTail₁₄_trans_sigmaLower :
    kappaTail₁₄ dR dS M N ≪≫ sigmaLower dR dS M N =
      Iso.refl _ ≪⊗≫ whiskerRightIso (headSwap dR dS M N) (halfOpenTail dR dS) ≪⊗≫
        whiskerLeftIso (halfOpenHeadSwapped dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (sinkPhase dR dS) ≪⊗≫
        whiskerLeftIso (halfOpenHeadSwapped dR dS M N) (sigmaTailLower dR dS) ≪⊗≫ Iso.refl _ := by
  rw [kappaTail₁₄_eq_head_sinkPhase, sigmaLower_eq_headSwap_sigmaTailLower]
  apply Iso.ext
  have h := whisker_exchange (headSwap dR dS M N).hom (sinkPhase dR dS).hom
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (halfOpenHead dR dS M N ◁ (sinkPhase dR dS).hom ≫
            (headSwap dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          halfOpenHeadSwapped dR dS M N ◁ (sigmaTailLower dR dS).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((headSwap dR dS M N).hom ▷ halfOpenTail dR dS ≫
            (halfOpenHeadSwapped dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ◁ (sinkPhase dR dS).hom) ⊗≫
          halfOpenHeadSwapped dR dS M N ◁ (sigmaTailLower dR dS).hom ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by bicategory

end ShadowEvents

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The mirror sink phase factors out of the tail of `κ°`**: the tail `kappaMirrorTail_14 dR dS M N` (the cells k14°–k20° of
`kappaMirror` under their three head whiskerings) is the head whiskered with `sinkPhaseMirror dR dS`. Coherence of `⊙` only. -/
theorem kappaMirrorTail_14_eq_head_sinkPhaseMirror :
    kappaMirrorTail_14 dR dS M N =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (halfOpenHeadMirror dR dS M N) (sinkPhaseMirror dR dS) ≪⊗≫ Iso.refl _ := by
  apply Iso.ext
  unfold kappaMirrorTail_14 kappaMirrorTail_15 kappaMirrorTail_16 kappaMirrorTail_17 kappaMirrorTail_18 kappaMirrorTail_19
    kappaMirrorTail_20 sinkPhaseMirror
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end ShadowEventsUpper

end Cattrace
