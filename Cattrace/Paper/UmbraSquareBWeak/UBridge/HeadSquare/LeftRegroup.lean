import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.KappaLowerRegroupAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.LeftRegroupAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The regrouping of the left side of the head square into its blocks: proved

Three theorems, proved, no `sorry`, with one word and one isomorphism (typed and proved by SHEAF G4 hand UM, 2026-12-02). The main
one:

`ShadowEventsUpper.headLeftRegroup dR dS M N : HeadLeftRegroup dR dS M N`,

for raw upper events `dR`, `dS` (duals `R'`, `S'`) and boxes `M : R ⟶ S`, `N : S ⟶ R`. The proposition — marked (L0) in the declaration
docstring — is stated in `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`; it is one of the seven block squares of the head
square `KappaHeadSquarePrime dR dS M N`, marked (HEAD′). It says: the left side `kappaHeadPrimeLeft dR dS M N` of the head square — the
transport `dR.transport` inverted (written `β_R⁻¹`), the mirror opening `kappaMirror dR dS M N` cut at its last tail
`kappaMirrorTail_14` (its cells k1°, …, k13°, written `κ°₁…₁₃`), the slide chain `tailSlidePrime dR dS`, the inverse mirror head swap
`headSwapMirror dS dR N M` and `neckBridgeHead dS dR N M` — is the pasting of the blocks of the cut: `headTransportChain`,
`headSourceChain`, `sinkHalfSnkUnder`, `headNu`, `sourcePassHex`, `headFrameB`, the head swap and the bridge.

* `headMirrorSink dR dS` — the sink half of the mirror box word with the crossing behind it; `headTransportChain₀ dR dS M N` — the
  transport chain before its last cell: the pseudonaturality cell `braidNat (𝟙 R') (M ⊙ (dS.T ⊙ N))` inverted (written `β⁻¹`), then
  `k1Mirror`, `k9Mirror`, `k10Mirror`, `k11Mirror` (k1°, k9°, k10°, k11°).
* `headTransportChain_eq` — `headTransportChain` is `headTransportChain₀` followed by `k14Mirror dR dS` (k14°).
* `kappaMirror13_regroup` — the transport inverted and the mirror opening cut at `kappaMirrorTail_14` are `headTransportChain₀`
  followed by `headSourceChain`, each whiskered at its place.
* `headLeftRegroup` — the regrouping.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it. The events are raw: no relation between source
and sink is used.

**Proof.** Interchange and coherence of the composition of 1-cells only. For `kappaMirror13_regroup`: `kappaMirror_eq_tail` and the
tails `kappaMirrorTail_1`, …, `kappaMirrorTail_13` (`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`) unfold the
mirror opening into its thirteen whiskered cells; it has the shape of the lower opening, so the abstract pasting
`Cattrace.KappaHeadRegroupAbstract.lowerRegroup_abs` (`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.KappaLowerRegroupAbstract`)
applies, at `k1Mirror`, `k2Mirror`, `k3Mirror`, `runitInvTensor`, `k5Mirror`, `k6Mirror`, `blockUnitMerge`, `k8Mirror`, `k9Mirror`,
`k10Mirror`, `k11Mirror`, `k12Mirror`, `blockUnitMerge`: one interchange. For `headLeftRegroup`: the cell `k14Mirror` commutes with
the source cells, the second interchange, `Cattrace.KappaHeadRegroupAbstract.leftRegroup_exch_abs`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.LeftRegroupAbstract`); the slide chain `tailSlidePrime` with its three steps
and `delta4BHead` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) is unfolded, and the slides, the cells of
`delta4BHead`, the head swap and the bridge are the same cells on both sides. The tactic `bicategory` closes the goals.

**Source.** No document states it; the regrouping is a block of the cut of the head square made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The sink half of the mirror box word with the crossing behind it, before k14°:
`(U_{R'} ⊗ a•_{S,S',R}) ⊙ (U_{R'} ⊗ (e_S ⊗ U_R)) ⊙ (U_{R'} ⊗ L_R) ⊙ b_{R',R}`. -/
abbrev headMirrorSink : dR.dual ⊗ (S ⊗ (dS.dual ⊗ R)) ⟶ R ⊗ dR.dual :=
  (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R

/-- The transport cells of the mirror chain before k14°: `β⁻¹`, k1°, k9°, k10°, k11°. -/
def headTransportChain₀ :
    braid dR.dual R ≫ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≅ headMirrorFactors dR dS M N ≫ headMirrorSink dR dS :=
  (braidNat (𝟙 dR.dual) (M ≫ (dS.T ≫ N))).symm ≪≫
    (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R) ≪⊗≫
      whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)))
        (whiskerRightIso (k9Mirror dR N) (braid dR.dual R)) ≪⊗≫
      whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S))
        (whiskerRightIso (k10Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R)) ≪⊗≫
      whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))
        (whiskerRightIso (k11Mirror dR dS N)
          ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R)) ≪⊗≫
      Iso.refl (headMirrorFactors dR dS M N ≫ headMirrorSink dR dS))

/-- `headTransportChain` is `headTransportChain₀` followed by k14° (coherence of `⊙`). -/
theorem headTransportChain_eq :
    headTransportChain dR dS M N =
      headTransportChain₀ dR dS M N ≪⊗≫ whiskerLeftIso (headMirrorFactors dR dS M N) (k14Mirror dR dS) ≪⊗≫
        Iso.refl (headMirrorFactors dR dS M N ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS) := by
  apply Iso.ext
  unfold headTransportChain headTransportChain₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `β_R⁻¹ ; κ°₁…₁₃` regrouped: the transport cells before k14°, then the source cells. One interchange. -/
theorem kappaMirror13_regroup :
    (dR.transport (M ≫ (dS.T ≫ N))).symm ≪≫ kappaMirror dR dS M N ≪≫ (kappaMirrorTail_14 dR dS M N).symm =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso dR.coev (whiskerRightIso (headTransportChain₀ dR dS M N) dR.ev) ≪⊗≫
        whiskerRightIso (headSourceChain dR dS M N) (headMirrorSink dR dS ≫ dR.ev) ≪⊗≫
        Iso.refl _ := by
  have key := Cattrace.KappaHeadRegroupAbstract.lowerRegroup_abs (c := dR.coev) (be := braid dR.dual R ≫ dR.ev)
    (k1Mirror dR dS M N).hom (k2Mirror dR M).hom (k3Mirror dR dS M).hom (runitInvTensor dR.dual R).hom (k5Mirror dR).hom
    (k6Mirror dR dS).hom (blockUnitMerge dR.coev dS.coev).hom (k8Mirror dR dS M).hom (k9Mirror dR N).hom
    (k10Mirror dR dS N).hom (k11Mirror dR dS N).hom (k12Mirror dR dS N).hom
    (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).hom
  have key' := congrArg
    (fun t : dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≫ braid dR.dual R ≫ dR.ev ⟶
        runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
          assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
          (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev =>
      𝟙 (dR.sh (M ≫ (dS.T ≫ N))) ⊗≫ dR.coev ◁ (braidNat (𝟙 dR.dual) (M ≫ (dS.T ≫ N))).inv ▷ dR.ev ⊗≫ t ⊗≫
        (kappaMirrorTail_14 dR dS M N).hom) key
  beta_reduce at key'
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  rw [kappaMirror_eq_tail]
  unfold kappaMirrorTail_1 kappaMirrorTail_2 kappaMirrorTail_3 kappaMirrorTail_4 kappaMirrorTail_5 kappaMirrorTail_6
    kappaMirrorTail_7 kappaMirrorTail_8 kappaMirrorTail_9 kappaMirrorTail_10 kappaMirrorTail_11 kappaMirrorTail_12
    kappaMirrorTail_13 headTransportChain₀ headSourceChain transport
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, eqToIso_refl]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **(L0), the regrouping of the left side of (HEAD′)** (PROVED). Interchange and coherence only. -/
theorem headLeftRegroup : HeadLeftRegroup dR dS M N := by
  unfold HeadLeftRegroup kappaHeadPrimeLeft
  rw [kappaMirror13_regroup, headTransportChain_eq]
  have key := Cattrace.KappaHeadRegroupAbstract.leftRegroup_exch_abs (c := dR.coev) (e := dR.ev)
    (headTransportChain₀ dR dS M N).hom (headSourceChain dR dS M N).hom (k14Mirror dR dS).hom
  have key' := congrArg
    (fun t : dR.sh (M ≫ (dS.T ≫ N)) ⟶
        halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫
          headSinkUp dR dS ≫ dR.ev =>
      t ⊗≫
        (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R))) ◁
          (sinkHalfSnkUnder dR dS).hom ▷ dR.ev ⊗≫
        (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫
            (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS) ◁
          (headNu dR).hom ⊗≫
        halfOpenHeadMirror dR dS M N ◁ (sourcePassHex dR.dual S (dS.dual ⊗ R)).hom ▷
          (((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ⊗≫
        (halfOpenHeadMirror dR dS M N ≫ braid (dR.dual ⊗ S) (dS.dual ⊗ R)) ◁ (headFrameB dR dS).hom ▷
          (headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ⊗≫
        (headSwapMirror dS dR N M).inv ▷
          ((braid dS.dual R ⊗ₘ braid dR.dual S) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ headSinkLow dR dS ≫
            braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ⊗≫
        (neckBridgeHead dS dR N M).hom ▷
          (assocInv (R ⊗ dS.dual) S dR.dual ≫ headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ⊗≫
        𝟙 (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided)) key
  beta_reduce at key'
  apply Iso.ext
  simp only [tailSlidePrime, tailSlideStep₁, tailSlideStep₂, tailSlideStep₃, delta4BHead, sinkHalfSnkUnder, headNu,
    sourcePassHex, headFrameB, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    at key' ⊢
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
