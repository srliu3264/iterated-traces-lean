import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger

/-!
# A passenger in a sink of the raw lower rotation: four squares, and the two statements from them

Definitions, five propositions and two theorems (typed and proved by SHEAF G4 hand CCL, 2026-12-02), binding
`SymmetricMonoidalBicategoryWeak`. The data are raw events `dR`, `dS` on `R`, `S` (`ShadowEvents`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`; no triangle 2-cell) and 1-cells `M : R ⟶ S`, `N : S ⟶ R`. The raw lower rotation
is `gammaLower dR dS M N = κ_{R,S}(M, N) ≪≫ σ ≪≫ κ_{S,R}(N, M)⁻¹` with `κ = kappaLower` (from the closed word to the necklace
`necklaceLower`) and `σ = sigmaLower`, all of `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`. A PASSENGER is a box `z` read
inside a sink event, `(U ⊗ z) ≫ E'` (`withSink`, `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`).

**The necklace passenger isomorphisms** (definitions).
* `neckPassSnkIn z M N : necklaceLower dR (dS.withSink ((U_{S'} ⊗ z) ≫ E'_S)) M N ≅ necklaceLower dR dS (M ≫ z) N` — the passenger in
  the sink of the SECOND datum leaves the sink factor, crosses the cyclic shift in one strand
  (`ShadowDatum.strandShiftSecond`, `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`) and joins the box `M`.
* `neckPassSnkOut z M N : necklaceLower (dR.withSink ((U_{R'} ⊗ z) ≫ E'_R)) dS M N ≅ necklaceLower dR dS M (N ≫ z)` — the passenger
  in the sink of the FIRST datum (`ShadowDatum.strandShiftFirst`, the same module) joins the box `N`.

**The four squares** (propositions; no proof here).
* `KappaPassInnerSnk z` — `κ` with the passenger in the sink of its second datum, followed by `neckPassSnkIn`, is `shMapIso` of the
  inverse of the zigzag-level passenger isomorphism `Cattrace.ZigzagBraided.passLoSnk` in the box
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`; (LS) in the declaration docstrings), followed by `κ` at `M ≫ z`.
* `KappaPassOuterSnk z` — `κ` with the passenger in the sink of its first datum, followed by `neckPassSnkOut`, is `shPassSnk`, a
  re-bracketing under `sh`, and `κ` at `N ≫ z`.
* `SigmaPassSnkInOut z`, `SigmaPassSnkOutIn z` — `σ` carries one necklace passenger isomorphism to the other.

`shMapIso`, `shPassSnk` are the closure-level cells of `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`.

**The two statements.**
* `gammaPassSnkSnd_of hA hB hC : GammaPassSnkSnd dR dS z M N` — the passenger in the sink of the SECOND datum (the proposition of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`; (P″) in the declaration docstrings), from `KappaPassInnerSnk dR dS M N z`,
  `SigmaPassSnkInOut dR dS M N z` and `KappaPassOuterSnk dS dR N M z`.
* `GammaPassSnkFst z : Prop` — the passenger in the sink of the FIRST datum: `gammaLower (dR.withSink ((U_{R'} ⊗ z) ≫ E'_R)) dS M N`
  equals `shPassSnk`, a re-bracketing under `sh`, the rotation `gammaLower dR dS M (N ≫ z)` with the passenger after `N`, and the
  inverse of `shMapIso` of the inverse of `Cattrace.ZigzagBraided.passLoSnk` in the box of the target; `gammaPassSnkFst_of hA hB hC` proves it from
  `KappaPassOuterSnk dR dS M N z`, `SigmaPassSnkOutIn dR dS M N z` and `KappaPassInnerSnk dS dR N M z`.

The two `κ` squares serve both statements, with the two data exchanged. No triangle 2-cell occurs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

/-- **The necklace passenger iso, inner sink**: the passenger `z` in the sink of the SECOND datum leaves the factor
`(E'_R ⊗ ((U ⊗ z) ⊙ E'_S))`, crosses the cyclic shift in the strand `S` and joins the box `M`. -/
def neckPassSnkIn (z : S ⟶ S) (M : R ⟶ S) (N : S ⟶ R) :
    necklaceLower dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N ≅ necklaceLower dR dS (M ≫ z) N :=
  show lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ≫ z) ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) from
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual)
        (whiskerRightIso (tensorIdCompLeft dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).symm (lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerRightIso (ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm
          ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso
        (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual)))
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))

/-- **The necklace passenger iso, outer sink**: the passenger `z` in the sink of the FIRST datum leaves the factor
`(((U ⊗ z) ⊙ E'_R) ⊗ E'_S)`, crosses the cyclic shift in the strand `R` and joins the box `N`. -/
def neckPassSnkOut (z : R ⟶ R) (M : R ⟶ S) (N : S ⟶ R) :
    necklaceLower (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N ≅ necklaceLower dR dS M (N ≫ z) :=
  show lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev) ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) from
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual)
        (whiskerRightIso (tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ z) dR.ev).symm (lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerRightIso (ShadowDatum.strandShiftFirst R dR.dual S dS.dual R z).symm
          ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso
        (compTensorRightId (M ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dS.dual) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (tensorRightComp N z dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual))))
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))

section Squares

variable (M : R ⟶ S) (N : S ⟶ R)

/-- **`κ` with the passenger in its INNER sink** (a proposition; no proof in this module). -/
def KappaPassInnerSnk (z : S ⟶ S) : Prop :=
  kappaLower dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N ≪≫ neckPassSnkIn dR dS z M N =
    dR.shMapIso
        (whiskerLeftIso M (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk z dS.coev dS.ev).symm N ≪≫ α_ z dS.T N) ≪≫
          (α_ M z (dS.T ≫ N)).symm) ≪≫
      kappaLower dR dS (M ≫ z) N

/-- **`κ` with the passenger in its OUTER sink** (a proposition; no proof in this module). -/
def KappaPassOuterSnk (z : R ⟶ R) : Prop :=
  kappaLower (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N ≪≫ neckPassSnkOut dR dS z M N =
    dR.shPassSnk z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) ≪≫
      kappaLower dR dS M (N ≫ z)

/-- **`σ` carries the inner necklace passenger iso to the outer one** (a proposition; no proof in this module). -/
def SigmaPassSnkInOut (z : S ⟶ S) : Prop :=
  sigmaLower dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N ≪≫ neckPassSnkOut dS dR z N M =
    neckPassSnkIn dR dS z M N ≪≫ sigmaLower dR dS (M ≫ z) N

/-- **`σ` carries the outer necklace passenger iso to the inner one** (a proposition; no proof in this module). -/
def SigmaPassSnkOutIn (z : R ⟶ R) : Prop :=
  sigmaLower (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N ≪≫ neckPassSnkIn dS dR z N M =
    neckPassSnkOut dR dS z M N ≪≫ sigmaLower dR dS M (N ≫ z)

/-- **The passenger in the sink of the FIRST datum** (a proposition; triangle count 0, raw
events): the raw rotation with `z` in the sink of `dR` is the rotation with `z` after `N`:
`Γ((C'_R, (U ⊗ z) ⊙ E'_R); dS; M, N) = shPassSnk ; sh_R(a) ; Γ(dR; dS; M, N ⊙ z) ; sh_S(N ◁ ((LS) ▷ M))`. -/
def GammaPassSnkFst (z : R ⟶ R) : Prop :=
  gammaLower (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N =
    dR.shPassSnk z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) ≪≫
      gammaLower dR dS M (N ≫ z) ≪≫
      (dS.shMapIso
        (whiskerLeftIso N (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk z dR.coev dR.ev).symm M ≪≫ α_ z dR.T M) ≪≫
          (α_ N z (dR.T ≫ M)).symm)).symm

/-- **(P″), sink of the second datum, from its three squares.** -/
theorem gammaPassSnkSnd_of (z : S ⟶ S) (hA : KappaPassInnerSnk dR dS M N z) (hB : SigmaPassSnkInOut dR dS M N z)
    (hC : KappaPassOuterSnk dS dR N M z) : GammaPassSnkSnd dR dS z M N := by
  have a := congrArg Iso.hom hA
  have b := congrArg Iso.hom hB
  have c := congrArg Iso.hom hC
  simp only [Iso.trans_hom] at a b c
  have c' : (kappaLower (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) dR N M).inv =
      (neckPassSnkOut dS dR z N M).hom ≫ (kappaLower dS dR N (M ≫ z)).inv ≫
        (dS.shMapIso (α_ N (dR.T ≫ M) z ≪≫ whiskerLeftIso N (α_ dR.T M z))).inv ≫
        (dS.shPassSnk z (N ≫ (dR.T ≫ M))).inv := by
    rw [← cancel_epi (kappaLower (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) dR N M).hom, Iso.hom_inv_id,
      reassoc_of% c, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  have hβ : (dS.shMapIso (whiskerLeftIso N (α_ dR.T M z).symm ≪≫ (α_ N (dR.T ≫ M) z).symm)).hom =
      (dS.shMapIso (α_ N (dR.T ≫ M) z ≪≫ whiskerLeftIso N (α_ dR.T M z))).inv := rfl
  unfold GammaPassSnkSnd
  apply Iso.ext
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [c', reassoc_of% b, reassoc_of% a, hβ]

/-- **The passenger in the sink of the first datum, from its three squares.** -/
theorem gammaPassSnkFst_of (z : R ⟶ R) (hA : KappaPassOuterSnk dR dS M N z) (hB : SigmaPassSnkOutIn dR dS M N z)
    (hC : KappaPassInnerSnk dS dR N M z) : GammaPassSnkFst dR dS M N z := by
  have a := congrArg Iso.hom hA
  have b := congrArg Iso.hom hB
  have c := congrArg Iso.hom hC
  simp only [Iso.trans_hom] at a b c
  have c' : (kappaLower dS (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) N M).inv =
      (neckPassSnkIn dS dR z N M).hom ≫ (kappaLower dS dR (N ≫ z) M).inv ≫
        (dS.shMapIso
          (whiskerLeftIso N (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk z dR.coev dR.ev).symm M ≪≫ α_ z dR.T M) ≪≫
            (α_ N z (dR.T ≫ M)).symm)).inv := by
    rw [← cancel_epi (kappaLower dS (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) N M).hom, Iso.hom_inv_id,
      reassoc_of% c, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  unfold GammaPassSnkFst
  apply Iso.ext
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [c', reassoc_of% b, reassoc_of% a]

end Squares

end Cattrace.ShadowEvents
