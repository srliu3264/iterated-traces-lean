import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma1
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma2
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma4
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaLadderAbstract
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# (A-σ) assembled: the mirror swap is the lower swap at the braided events, between the necklace bridges — and (U) from (A-κ) alone

Three theorems, proved here from the facts named below (proved by SHEAF G4 hand UD, 2026-12-02). Raw events (`dR`, `dS :
ShadowEventsUpper`, arbitrary 1-cells; boxes `M : R ⟶ S`, `N : S ⟶ R`): no datum, no triangle 2-cell.

## In words

The propositions are those of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace` and
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`, unchanged. `neckBridge dR dS M N` is the necklace bridge from the mirror
necklace of `(dR, dS; M, N)` to the lower necklace at the braided events with the data exchanged; `sigmaMirror dR dS M N` is the
mirror swap `σ°_{R,S}(M, N)` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) and
`ShadowEvents.sigmaLower dS.braided dR.braided N M` the lower swap `σ̂_{S,R}(N, M)` at the braided events
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`). `R' = dR.dual`, `S' = dS.dual`.

* `sigmaMirror_trans_neckBridge`:
  `sigmaMirror dR dS M N ≪≫ neckBridge dS dR N M = neckBridge dR dS M N ≪≫ ShadowEvents.sigmaLower dS.braided dR.braided N M`.
* **(A-σ)** `sigmaSquare : SigmaSquare dR dS M N` — the mirror swap is the bridge, the lower swap at the braided events and the
  inverse of the bridge with the data exchanged: `σ°_{R,S}(M, N) = neck_{R,S}(M, N) ; σ̂_{S,R}(N, M) ; neck_{S,R}(N, M)⁻¹`. From the first
  theorem by algebra of isomorphisms.
* **(U) from (A-κ) alone** `uSquare_of_kappa`: `KappaSquare dR dS M N` and `KappaSquare dS dR N M` give `USquare dR dS M N` — by
  `USquare_of_sigma_kappa` of the necklace module with `sigmaSquare`. (U) says that the upper rearrangement is the lower
  rearrangement at the braided events; (A-κ), the proposition `KappaSquare`, compares the mirror opening with the lower opening at
  the braided events.

## The proof of the first theorem

The ladder `Cattrace.USigmaAbstract.sigma_ladder_units` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaLadderAbstract`: any
bicategory) of four squares along the slide of the block crossing. The upper slide is the four cells of the mirror swap,
`s1Mirror dR dS`, `s2Mirror dR dS M N`, `Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S'`, `s4Mirror dR dS`; the lower slide the four
cells of the lower swap, `ShadowEvents.s1`, `ShadowEvents.s2`, `Θ_{S,R} = cyclicShiftBraid S S' R R'`, `ShadowEvents.s4` at
`dS.braided`, `dR.braided`; the bridge cells are those of `neckBridge`: the merges `neckSrc`, the box transports `neckBoxes`,
`π_{R,S} = cyclicShiftMirrorAsBraided R R' S S'`, the merges `neckSnk`, and the unit cells `R•_I ≅ L•_I`, `R_I ≅ L_I`; the crossing
passes the connecting 1-cells by the pseudonaturality squares of the braiding at two pair braidings. The four squares:

* (σ1) `sigma1Square dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma1`) — the head: sources, `R•_I ≅ L•_I`;
* (σ2) `sigma2Square dR dS M N` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma2`) — the two box transports;
* (σ3) the landed `cyclicShiftMirrorBraid_eq_viaLower R R' S S'` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`),
  with `thetaMirrorViaLower` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`) unfolded: `Θ^{mir}_{R,S}` is `π_{R,S}`,
  a connecting slide, `Θ_{S,R}`, a connecting slide and `π_{S,R}⁻¹`; the last factor cancels against the `π_{S,R}` of the bridge
  `neckBridge dS dR N M` (`Cattrace.USigmaAbstract.sq2_of_viaLower`);
* (σ4) `sigma4Square dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma4`) — the tail: sinks, `R_I ≅ L_I`.

## The class

The three theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the propositions are typed. Landed cells:
`sigmaMirror`, `s1Mirror`, `s2Mirror`, `s4Mirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`); `sigmaLower`, `s1`, `s2`, `s4`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`); `cyclicShiftMirrorBraid` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`);
`cyclicShiftBraid` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`); `cyclicShiftMirrorAsBraided`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`).

## Where it stands

The swap half of the bridge (U) of G4's direct route for the weak big square: after this module (U) needs the two instances of
(A-κ) only.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The mirror swap followed by the bridge `neck_{S,R}(N, M)` is the bridge `neck_{R,S}(M, N)` followed by the lower swap at the
braided events (the ladder of the four squares (σ1)–(σ4)). -/
theorem sigmaMirror_trans_neckBridge :
    sigmaMirror dR dS M N ≪≫ neckBridge dS dR N M =
      neckBridge dR dS M N ≪≫ ShadowEvents.sigmaLower dS.braided dR.braided N M := by
  have key := Cattrace.USigmaAbstract.sigma_ladder_units
    (s1Mirror dR dS ≪≫ (α_ _ _ _).symm) (s2Mirror dR dS M N) (cyclicShiftMirrorBraid R dR.dual S dS.dual)
    (s4Mirror dR dS)
    (ShadowEvents.s1 dS.braided dR.braided ≪≫ (α_ _ _ _).symm) (ShadowEvents.s2 dS.braided dR.braided N M)
    (cyclicShiftBraid S dS.dual R dR.dual) (ShadowEvents.s4 dS.braided dR.braided)
    (braidNat (braid dS.dual S) (braid dR.dual R)) (braidNat (braid dS.dual R) (braid dR.dual S))
    (braidNat (braid dR.dual R) (braid dS.dual S))
    ((α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ (neckSrc dR dS).hom)
    ((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (dR.braided.coev ⊗ₘ dS.braided.coev))
    (neckBoxes dR.dual dS.dual M N).hom (cyclicShiftMirrorAsBraided R dR.dual S dS.dual).hom
    ((α_ _ _ _).inv ≫ (neckSnk dR dS).hom ▷ runit (unitObj B))
    ((dS.braided.ev ⊗ₘ dR.braided.ev) ◁ (unitorsAgreeIso (B := B)).inv)
    ((α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ (neckSrc dS dR).hom)
    ((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (dS.braided.coev ⊗ₘ dR.braided.coev))
    (neckBoxes dS.dual dR.dual N M).hom (cyclicShiftMirrorAsBraided S dS.dual R dR.dual).hom
    ((α_ _ _ _).inv ≫ (neckSnk dS dR).hom ▷ runit (unitObj B))
    ((dR.braided.ev ⊗ₘ dS.braided.ev) ◁ (unitorsAgreeIso (B := B)).inv)
    (by
      have h := congrArg Iso.hom (sigma1Square dR dS)
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h ⊢
      have h' := congrArg (fun t => (α_ _ _ _).hom ≫ t ≫ (α_ _ _ _).inv) h
      beta_reduce at h'
      refine Eq.trans ?_ (h'.trans ?_) <;> bicategory)
    (by
      have h := congrArg Iso.hom (sigma2Square dR dS M N)
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h
      refine Eq.trans ?_ (h.trans ?_) <;> bicategory)
    (Cattrace.USigmaAbstract.sq2_of_viaLower (cyclicShiftMirrorBraid R dR.dual S dS.dual)
      (cyclicShiftBraid S dS.dual R dR.dual) (braidNat (braid dS.dual R) (braid dR.dual S))
      (braidNat (braid dR.dual R) (braid dS.dual S)) (cyclicShiftMirrorAsBraided R dR.dual S dS.dual).hom
      (cyclicShiftMirrorAsBraided S dS.dual R dR.dual)
      (by
        rw [cyclicShiftMirrorBraid_eq_viaLower]
        simp only [thetaMirrorViaLower, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory))
    (by
      have h := congrArg Iso.hom (sigma4Square dR dS)
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h
      refine Eq.trans ?_ (h.trans ?_) <;> bicategory)
  simp only [Iso.trans_hom, Iso.symm_hom] at key
  have key' := congrArg (fun t => (α_ _ _ _).inv ≫ t ≫ (α_ _ _ _).hom) key
  beta_reduce at key'
  apply Iso.ext
  simp only [sigmaMirror, neckBridge, neckStep₁, neckStep₂, neckStep₃, neckStep₄, ShadowEvents.sigmaLower,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **(A-σ)**: `σ°_{R,S}(M, N) = neck_{R,S}(M, N) ; σ̂_{S,R}(N, M) ; neck_{S,R}(N, M)⁻¹`. Raw events, no triangle 2-cell; the square (σ3) is the landed
`cyclicShiftMirrorBraid_eq_viaLower`. -/
theorem sigmaSquare : SigmaSquare dR dS M N := by
  unfold SigmaSquare
  calc sigmaMirror dR dS M N =
        (sigmaMirror dR dS M N ≪≫ neckBridge dS dR N M) ≪≫ (neckBridge dS dR N M).symm := by
        simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    _ = _ := by
        rw [sigmaMirror_trans_neckBridge, Iso.trans_assoc]

/-- **(U) from (A-κ) alone**: `USquare dR dS M N` from the two instances of `KappaSquare`; the swap half is `sigmaSquare`. -/
theorem uSquare_of_kappa (hκ : KappaSquare dR dS M N) (hκ' : KappaSquare dS dR N M) : USquare dR dS M N :=
  USquare_of_sigma_kappa dR dS M N (sigmaSquare dR dS M N) hκ hκ'

end ShadowEventsUpper

end Cattrace
