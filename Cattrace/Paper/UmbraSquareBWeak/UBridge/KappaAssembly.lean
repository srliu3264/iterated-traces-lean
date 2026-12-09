import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The opening square (A-κ) from the head square of the half-open words and the tail junction

Two lemmas over an arbitrary bicategory (namespace `Cattrace.KappaAssemblyAbstract`) and, in the namespace `Cattrace.ShadowEventsUpper` over a
symmetric weak monoidal bicategory, one proposition and four theorems; proved, no `sorry` (typed and proved by SHEAF G4 hand UE, 2026-12-02).
Throughout, `dR : ShadowEventsUpper R` and `dS : ShadowEventsUpper S` are RAW upper shadow events (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`;
no triangle 2-cell is assumed): `R' = dR.dual`, `c_R = dR.coev : I ⟶ R' ⊗ R` the source, `e_R = dR.ev : R ⊗ R' ⟶ I` the sink, and the same for `S`;
`M : R ⟶ S` and `N : S ⟶ R` are boxes (arbitrary 1-cells); `b` is the braiding, `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the
syllepsis, `I` the unit 0-cell, `U_X` the identity 1-cell, `⊙` composition in diagrammatic order.

**The letters.** (A-κ) is the proposition `KappaSquare dR dS M N` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`, the opening square: the
mirror opening `kappaMirror dR dS M N`, carried to the lower necklace by the necklace bridge `neckBridge dR dS M N`, is the lower opening at the
braided events followed by a whole lower swap. (HEAD) is `KappaHeadSquare dR dS M N τ`, the proposition of this module, for a tail cell
`τ : TailBridge dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`). (J) is `TailJunction dR dS`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`), the equation `tailBridgeSlidesB dR dS = tailBridgeFrames dR dS` of two tail cells. The
declaration docstrings use these names.

* `KappaAssemblyAbstract.interleave H1 H2 T1 T2` — two head 2-cells and two tail 2-cells applied alternately are the two tail cells on the tail
  followed by the two head cells on the head: `(H1 ▷ g) ; (f₁ ◁ T1) ; (H2 ▷ g₁) ; (f₂ ◁ T2) = (f ◁ (T1 ; T2)) ; ((H1 ; H2) ▷ g₂)`. The interchange law
  twice.
* `KappaAssemblyAbstract.assembly` — the assembly on free letters: from a tail square `hT : sPM ; nT = τ ; (bb ◁ (blk ◁ sP)) ; (bb ◁ σT)` and a head
  square `hH : A ; (hd ◁ τ) ; (nBH ▷ (blk ⊙ tb)) = A' ; (hSw ▷ tb)` it gives
  `A ; (hd ◁ sPM) ; (hd ◁ nT) ; (nBH ▷ qt) = A' ; (hSw ▷ tb) ; ((hl ⊙ blk) ◁ sP) ; (hl ◁ σT)`. One interchange.
* `neckBridge_eq_tail_head` — the necklace bridge splits into a tail part and a head part: `neckBridge dR dS M N` is `neckTail dR dS`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) behind `halfOpenHeadMirror dR dS M N`, followed by `neckBridgeHead dR dS M N` (both
  of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`) in front of the lower tail. By `interleave` and coherence.
* `sigmaTail_eq` — `sigmaTail dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) is
  `ShadowEvents.sigmaTailLower dR.braided dS.braided` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut`) behind `b_{R',S} ⊗ b_{S',R}`; `rfl`.
* **(HEAD)** `KappaHeadSquare dR dS M N τ` — the proposition that the cells of the two openings before their sink phases agree across the bridge of
  the half-open words: `(dR.transport _)⁻¹ ≪≫ kappaMirror dR dS M N ≪≫ (kappaMirrorTail_14 dR dS M N)⁻¹`, followed by `halfOpenBridge dR dS M N τ`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`), equals
  `kappaHead dR dS M N ≪≫ ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫ (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N)⁻¹`, followed by
  `ShadowEvents.headSwap dR.braided dS.braided M N` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut`) in front of the lower half-open tail. No
  proof here. (`kappaMirrorTail_14` of `Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`, `kappaTail₁₄` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`, `kappaHead` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`.)
* `kappaSquare_of_headSquare h : KappaSquare dR dS M N`, for `h : KappaHeadSquare dR dS M N (tailBridgeFrames dR dS)` — (A-κ) from (HEAD) at the tail
  cell `tailBridgeFrames dR dS`. Proof: the two openings are cut at their half-open words by `kappaMirrorTail_14_eq_head_sinkPhaseMirror` and
  `ShadowEvents.kappaTail₁₄_trans_sigmaLower` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut`); the bridge is split by
  `neckBridge_eq_tail_head`; the tail square is `tailSquare_frames dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`); then the
  abstract `assembly` and coherence.
* `kappaSquare_of_headSquare_junction hJ h : KappaSquare dR dS M N`, for `hJ : TailJunction dR dS` and
  `h : KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS)` — (A-κ) from (HEAD) at the slide chain and (J): `hJ` rewrites the tail cell, then the
  previous theorem.

**The class.** The two abstract lemmas are stated for any bicategory. The proposition and the four theorems bind `SymmetricMonoidalBicategoryWeak B`;
their proofs use the facts named above and no axiom of the classes directly.

**Source.** No document states them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace KappaAssemblyAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- Two head cells and two tail cells applied alternately are the two tail cells on the tail followed by the two head cells on the
head (the interchange law twice). -/
theorem interleave {a b c : C} {f f₁ f₂ : a ⟶ b} {g g₁ g₂ : b ⟶ c} (H1 : f ⟶ f₁) (H2 : f₁ ⟶ f₂) (T1 : g ⟶ g₁)
    (T2 : g₁ ⟶ g₂) :
    H1 ▷ g ≫ f₁ ◁ T1 ≫ H2 ▷ g₁ ≫ f₂ ◁ T2 = f ◁ (T1 ≫ T2) ≫ (H1 ≫ H2) ▷ g₂ := by
  calc H1 ▷ g ≫ f₁ ◁ T1 ≫ H2 ▷ g₁ ≫ f₂ ◁ T2
      = H1 ▷ g ≫ (f₁ ◁ T1 ≫ H2 ▷ g₁) ≫ f₂ ◁ T2 := by simp only [Category.assoc]
    _ = H1 ▷ g ≫ (H2 ▷ g ≫ f₂ ◁ T1) ≫ f₂ ◁ T2 := by rw [whisker_exchange]
    _ = (H1 ≫ H2) ▷ g ≫ f₂ ◁ (T1 ≫ T2) := by simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = f ◁ (T1 ≫ T2) ≫ (H1 ≫ H2) ▷ g₂ := by rw [whisker_exchange]

/-- **The assembly of (A-κ), abstract**: letters `hd`, `tl` (the half-open mirror word), `tm` (the mirror frame with its sinks), `bb`
(the pair braidings), `blk` (the block braiding), `tb` (the half-open lower tail), `pt`, `qt` (the lower frames with their sinks),
`hl`, `hs` (the lower heads). From the tail square `hT` and the head square `hH`. One interchange. -/
theorem assembly {a b b₁ b₂ c : C} {s : a ⟶ c} {hd : a ⟶ b} {tl tm : b ⟶ c} {bb : b ⟶ b₁} {hl : a ⟶ b₁} {blk : b₁ ⟶ b₂}
    {tb pt : b₂ ⟶ c} {qt : b₁ ⟶ c} {hs : a ⟶ b₂}
    (A : s ⟶ hd ≫ tl) (sPM : tl ⟶ tm) (nT : tm ⟶ bb ≫ qt) (nBH : hd ≫ bb ⟶ hl) (τ : tl ⟶ bb ≫ blk ≫ tb) (sP : tb ⟶ pt)
    (σT : blk ≫ pt ⟶ qt) (A' : s ⟶ hs ≫ tb) (hSw : hs ⟶ hl ≫ blk)
    (hT : sPM ≫ nT = τ ≫ bb ◁ (blk ◁ sP) ≫ bb ◁ σT)
    (hH : A ≫ hd ◁ τ ⊗≫ nBH ▷ (blk ≫ tb) ⊗≫ 𝟙 (hl ≫ blk ≫ tb) = A' ≫ hSw ▷ tb ⊗≫ 𝟙 (hl ≫ blk ≫ tb)) :
    A ≫ hd ◁ sPM ≫ hd ◁ nT ⊗≫ nBH ▷ qt ⊗≫ 𝟙 (hl ≫ qt) =
      A' ≫ hSw ▷ tb ⊗≫ (hl ≫ blk) ◁ sP ⊗≫ hl ◁ σT ⊗≫ 𝟙 (hl ≫ qt) := by
  calc A ≫ hd ◁ sPM ≫ hd ◁ nT ⊗≫ nBH ▷ qt ⊗≫ 𝟙 (hl ≫ qt)
      = A ≫ hd ◁ (sPM ≫ nT) ⊗≫ nBH ▷ qt ⊗≫ 𝟙 (hl ≫ qt) := by bicategory
    _ = A ≫ hd ◁ (τ ≫ bb ◁ (blk ◁ sP) ≫ bb ◁ σT) ⊗≫ nBH ▷ qt ⊗≫ 𝟙 (hl ≫ qt) := by rw [hT]
    _ = A ≫ hd ◁ τ ⊗≫ ((hd ≫ bb) ◁ (blk ◁ sP ≫ σT) ≫ nBH ▷ qt) ⊗≫ 𝟙 (hl ≫ qt) := by bicategory
    _ = A ≫ hd ◁ τ ⊗≫ (nBH ▷ (blk ≫ tb) ≫ hl ◁ (blk ◁ sP ≫ σT)) ⊗≫ 𝟙 (hl ≫ qt) := by rw [whisker_exchange]
    _ = (A ≫ hd ◁ τ ⊗≫ nBH ▷ (blk ≫ tb) ⊗≫ 𝟙 (hl ≫ blk ≫ tb)) ⊗≫ hl ◁ (blk ◁ sP ≫ σT) ⊗≫ 𝟙 (hl ≫ qt) := by bicategory
    _ = (A' ≫ hSw ▷ tb ⊗≫ 𝟙 (hl ≫ blk ≫ tb)) ⊗≫ hl ◁ (blk ◁ sP ≫ σT) ⊗≫ 𝟙 (hl ≫ qt) := by rw [hH]
    _ = _ := by bicategory

end KappaAssemblyAbstract

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The necklace bridge splits into its tail part and its head part**: `neckBridge = (head° ◁ neckTail) ; (neckBridgeHead ▷ tail)`.
The definition applies the cells in the order `π`, boxes, sources, sinks, unit (head), unit (tail); two interchanges. -/
theorem neckBridge_eq_tail_head :
    neckBridge dR dS M N =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (halfOpenHeadMirror dR dS M N) (neckTail dR dS) ≪⊗≫
        whiskerRightIso (neckBridgeHead dR dS M N)
          (cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫ lunit (unitObj B)) ≪⊗≫
        Iso.refl _ := by
  apply Iso.ext
  have key := KappaAssemblyAbstract.interleave
    (f := halfOpenHeadMirror dR dS M N ≫ (braid dR.dual S ⊗ₘ braid dS.dual R))
    (f₁ := runitInv (unitObj B) ≫ (dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)))
    (f₂ := halfOpenHeadLower dR dS M N)
    (g := cyclicShift S dS.dual R dR.dual ≫ (braid dS.dual S ⊗ₘ braid dR.dual R) ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (g₁ := cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫ runit (unitObj B))
    (g₂ := cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫ lunit (unitObj B))
    (𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (neckBoxes dR.dual dS.dual M N).hom) ⊗≫
      runitInv (unitObj B) ◁ ((neckSrc dR dS).hom ▷ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ⊗≫ 𝟙 _)
    ((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷
      ((dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))))
    (𝟙 _ ⊗≫ cyclicShift S dS.dual R dR.dual ◁ ((neckSnk dR dS).hom ▷ runit (unitObj B)) ⊗≫ 𝟙 _)
    (cyclicShift S dS.dual R dR.dual ◁ ((dS.braided.ev ⊗ₘ dR.braided.ev) ◁ (unitorsAgreeIso (B := B)).inv))
  have key' := congrArg (fun t =>
    𝟙 (necklaceMirror dR dS M N) ⊗≫ halfOpenHeadMirror dR dS M N ◁
        ((cyclicShiftMirrorAsBraided R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ t ⊗≫
      𝟙 (ShadowEvents.necklaceLower dS.braided dR.braided N M)) key
  beta_reduce at key'
  simp only [neckBridge, neckStep₁, neckStep₂, neckStep₃, neckStep₄, neckTail, neckBridgeHead, bicategoricalIsoComp,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- The tail of the lower swap behind the pair braidings is `sigmaTailLower` at the braided events (the same two cells). -/
theorem sigmaTail_eq :
    sigmaTail dR dS =
      whiskerLeftIso (braid dR.dual S ⊗ₘ braid dS.dual R) (ShadowEvents.sigmaTailLower dR.braided dS.braided) :=
  rfl

/-- **(HEAD)** (a proposition; no proof here): the head square of (A-κ) for a tail cell `τ` — the cells before the sink phases agree
across the bridge `halfOpenBridge dR dS M N τ` of the half-open words. Raw events; no triangle 2-cell. -/
def KappaHeadSquare (τ : TailBridge dR dS) : Prop :=
  ((dR.transport (M ≫ (dS.T ≫ N))).symm ≪≫ kappaMirror dR dS M N ≪≫ (kappaMirrorTail_14 dR dS M N).symm) ≪⊗≫
      halfOpenBridge dR dS M N τ =
    (kappaHead dR dS M N ≪≫ ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫
        (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N).symm) ≪⊗≫
      whiskerRightIso (ShadowEvents.headSwap dR.braided dS.braided M N)
        (ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫
      Iso.refl (halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided)

/-- **(A-κ) from the head square at `τ` through the frames.** -/
theorem kappaSquare_of_headSquare (h : KappaHeadSquare dR dS M N (tailBridgeFrames dR dS)) : KappaSquare dR dS M N := by
  unfold KappaSquare
  unfold KappaHeadSquare at h
  have e1 : kappaMirror dR dS M N =
      (kappaMirror dR dS M N ≪≫ (kappaMirrorTail_14 dR dS M N).symm) ≪≫
        (Iso.refl _ ≪⊗≫ whiskerLeftIso (halfOpenHeadMirror dR dS M N) (sinkPhaseMirror dR dS) ≪⊗≫ Iso.refl _) := by
    rw [← kappaMirrorTail_14_eq_head_sinkPhaseMirror, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have e2 : ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫ ShadowEvents.sigmaLower dR.braided dS.braided M N =
      (ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫ (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N).symm) ≪≫
        (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N ≪≫ ShadowEvents.sigmaLower dR.braided dS.braided M N) := by
    rw [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [e1, e2, ShadowEvents.kappaTail₁₄_trans_sigmaLower, neckBridge_eq_tail_head]
  apply Iso.ext
  have hT : (sinkPhaseMirror dR dS).hom ≫ (neckTail dR dS).hom =
      (tailBridgeFrames dR dS).hom ≫
        (braid dR.dual S ⊗ₘ braid dS.dual R) ◁ (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ◁
          (ShadowEvents.sinkPhase dR.braided dS.braided).hom) ≫
        (braid dR.dual S ⊗ₘ braid dS.dual R) ◁ (ShadowEvents.sigmaTailLower dR.braided dS.braided).hom :=
    congrArg Iso.hom (tailSquare_frames dR dS)
  have h0 := congrArg Iso.hom h
  simp only [halfOpenBridge, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h0
  have key := KappaAssemblyAbstract.assembly
    (((dR.transport (M ≫ (dS.T ≫ N))).inv ≫ (kappaMirror dR dS M N).hom ≫ (kappaMirrorTail_14 dR dS M N).inv) ⊗≫
      𝟙 (halfOpenHeadMirror dR dS M N ≫ halfOpenTailMirror dR dS))
    (sinkPhaseMirror dR dS).hom (neckTail dR dS).hom (neckBridgeHead dR dS M N).hom (tailBridgeFrames dR dS).hom
    (ShadowEvents.sinkPhase dR.braided dS.braided).hom (ShadowEvents.sigmaTailLower dR.braided dS.braided).hom
    (((kappaHead dR dS M N).hom ≫ (ShadowEvents.kappaLower dR.braided dS.braided M N).hom ≫
        (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N).inv) ⊗≫
      𝟙 (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided))
    (ShadowEvents.headSwap dR.braided dS.braided M N).hom hT
    (by refine Eq.trans ?_ (h0.trans ?_) <;> bicategory)
  have key' := congrArg
    (fun t : dR.sh (M ≫ (dS.T ≫ N)) ⟶ halfOpenHeadLower dR dS M N ≫ cyclicShift S dS.dual R dR.dual ≫
        (dS.braided.ev ⊗ₘ dR.braided.ev) ≫ lunit (unitObj B) =>
      t ⊗≫ 𝟙 (ShadowEvents.necklaceLower dS.braided dR.braided N M)) key
  beta_reduce at key'
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **(A-κ) from the head square at the slide chain and the junction (J).** -/
theorem kappaSquare_of_headSquare_junction (hJ : TailJunction dR dS)
    (h : KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS)) : KappaSquare dR dS M N := by
  unfold TailJunction at hJ
  rw [hJ] at h
  exact kappaSquare_of_headSquare dR dS M N h

end ShadowEventsUpper

end Cattrace
