import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The bridge (U) through the necklaces: the necklace bridge, the swap and the opening squares, and (U) from them

Twelve definitions (three local cells, three words, four steps, the bridge, a head cell), two propositions and one theorem, proved, no `sorry` (typed
and proved by SHEAF G4 hand UB, 2026-12-02), over a symmetric weak monoidal bicategory. Throughout, `dR : ShadowEventsUpper R` and
`dS : ShadowEventsUpper S` are RAW upper shadow events (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; no triangle 2-cell is assumed):
`R' = dR.dual`, `c_R = dR.coev : I ⟶ R' ⊗ R` the source, `e_R = dR.ev : R ⊗ R' ⟶ I` the sink, and the same for `S`; `M : R ⟶ S` and `N : S ⟶ R` are
boxes (arbitrary 1-cells); `b` is the braiding, `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `I` the unit 0-cell, `U_X`
the identity 1-cell, `⊙` composition in diagrammatic order. `dR.braided` are the braided lower events `(c_R ⊙ b_{R',R}, b_{R',R} ⊙ e_R)` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`.

**The letters.** (U) is the proposition `USquare dR dS M N` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`: the raw upper rearrangement
`gammaUpper dR dS M N` is the raw lower rearrangement `ShadowEvents.gammaLower` at the braided events `dR.braided`, `dS.braided`, between the zigzag
comparisons and the two openings by the syllepsis. (n1)–(n4) are the four steps of the necklace bridge. (A-σ) is `SigmaSquare dR dS M N`, the swap
square, and (A-κ) is `KappaSquare dR dS M N`, the opening square — the two propositions of this module ("form (A)", in the docstring of the bridge:
the order of the two pairs is kept and the boxes `M`, `N` are exchanged). The declaration docstrings use these names.

* the local cells:
  `neckBoxes R' S' M N : ((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) ⊙ (b_{R',S} ⊗ b_{S',R}) ≅ (b_{R',R} ⊗ b_{S',S}) ⊙ ((M ⊗ U_{R'}) ⊗ (N ⊗ U_{S'}))` — a
  tensorator, `b_{(U_{R'}, M)} ⊗ b_{(U_{S'}, N)}`, a tensorator;
  `neckSrc dR dS : (c_R ⊗ c_S) ⊙ (b_{R',R} ⊗ b_{S',S}) ≅ dR.braided.coev ⊗ dS.braided.coev` and
  `neckSnk dR dS : (b_{S',S} ⊗ b_{R',R}) ⊙ (e_S ⊗ e_R) ≅ dS.braided.ev ⊗ dR.braided.ev` — tensorators.
* `neckBridge dR dS M N : necklaceMirror dR dS M N ≅ ShadowEvents.necklaceLower dS.braided dR.braided N M` — THE NECKLACE BRIDGE, from the mirror
  necklace (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) to the lower necklace at the braided events with the boxes exchanged
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`): the composite of four steps through the words `neckWord₁`, `neckWord₂`, `neckWord₃`. (n1)
  `neckStep₁`: the landed cell `cyclicShiftMirrorAsBraided R R' S S'` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`) in place;
  (n2) `neckStep₂`: `neckBoxes`; (n3) `neckStep₃`: `neckSrc`, then `neckSnk`; (n4) `neckStep₄`: the inverse of `Swallowtail.lunitInvIsoRunitInv`
  (`Cattrace.Bicategory.Monoidal.CoherentDualPair`) at the head and the inverse of `unitorsAgreeIso` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`) at
  the tail.
* **(A-σ)** `SigmaSquare dR dS M N` — the proposition
  `sigmaMirror dR dS M N = neckBridge dR dS M N ≪≫ ShadowEvents.sigmaLower dS.braided dR.braided N M ≪≫ (neckBridge dS dR N M)⁻¹`: the mirror swap is
  the lower swap at the braided events with the boxes exchanged, between the two bridges. No proof here.
* `kappaHead dR dS M N` — the head of `USquare`: `dR.shMapIso (M ◁ ζ_S ▷ N)` followed by the opening `dR.nuOpen`.
* **(A-κ)** `KappaSquare dR dS M N` — the proposition that `(dR.transport _)⁻¹ ≪≫ kappaMirror dR dS M N ≪≫ neckBridge dR dS M N` equals
  `kappaHead dR dS M N ≪≫ ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫ ShadowEvents.sigmaLower dR.braided dS.braided M N`: the mirror opening,
  carried to the lower necklace by the bridge, is the lower opening at the braided events followed by a whole lower swap. No proof here.
* `USquare_of_sigma_kappa hσ hκ hκ' : USquare dR dS M N`, for `hσ : SigmaSquare dR dS M N`, `hκ : KappaSquare dR dS M N`,
  `hκ' : KappaSquare dS dR N M` — (U) from (A-σ) and (A-κ) twice. Proof: `gammaUpper`, `gammaMirror` and `ShadowEvents.gammaLower` are unfolded; the
  rest is algebra of isomorphisms, in which the two copies of the lower swap `ShadowEvents.sigmaLower dS.braided dR.braided N M` cancel. No fact of
  the classes is used.

**The class.** Everything is typed over and binds `SymmetricMonoidalBicategoryWeak B`.

**Source.** No document states it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-! ### The local cells of the bridge -/

/-- (n2) The two boxes through the pair braidings:
`((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) ⊙ (b_{R',S} ⊗ b_{S',R}) ≅ (b_{R',R} ⊗ b_{S',S}) ⊙ ((M ⊗ U_{R'}) ⊗ (N ⊗ U_{S'}))` — the tensorator of `⊗`, the
pseudonaturality 2-cells `b_{(U_{R'}, M)} ⊗ b_{(U_{S'}, N)}` of the braiding, the tensorator. -/
def neckBoxes (R' S' : B) (M : R ⟶ S) (N : S ⟶ R) :
    ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ≫ (braid R' S ⊗ₘ braid S' R) ≅
      (braid R' R ⊗ₘ braid S' S) ≫ ((M ⊗ₘ 𝟙 R') ⊗ₘ (N ⊗ₘ 𝟙 S')) :=
  ((tensorFun B).mapComp ((𝟙 R' ⊗ₘ M) ×ₘ (𝟙 S' ⊗ₘ N)) (braid R' S ×ₘ braid S' R)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (braidNat (𝟙 R') M) (braidNat (𝟙 S') N)) ≪≫
    (tensorFun B).mapComp (braid R' R ×ₘ braid S' S) ((M ⊗ₘ 𝟙 R') ×ₘ (N ⊗ₘ 𝟙 S'))

/-- (n3), sources: the tensorator merging the two pair braidings into the two source events,
`(c_R ⊗ c_S) ⊙ (b_{R',R} ⊗ b_{S',S}) ≅ (c_R ⊙ b_{R',R}) ⊗ (c_S ⊙ b_{S',S})`. -/
def neckSrc (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) :
    (dR.coev ⊗ₘ dS.coev) ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≅ dR.braided.coev ⊗ₘ dS.braided.coev :=
  ((tensorFun B).mapComp (dR.coev ×ₘ dS.coev) (braid dR.dual R ×ₘ braid dS.dual S)).symm

/-- (n3), sinks: the tensorator merging the two pair braidings into the two sink events,
`(b_{S',S} ⊗ b_{R',R}) ⊙ (e_S ⊗ e_R) ≅ (b_{S',S} ⊙ e_S) ⊗ (b_{R',R} ⊙ e_R)`. -/
def neckSnk (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) :
    (braid dS.dual S ⊗ₘ braid dR.dual R) ≫ (dS.ev ⊗ₘ dR.ev) ≅ dS.braided.ev ⊗ₘ dR.braided.ev :=
  ((tensorFun B).mapComp (braid dS.dual S ×ₘ braid dR.dual R) (dS.ev ×ₘ dR.ev)).symm

variable (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-! ### The words of the bridge -/

/-- After (n1): the mirror necklace with `P^mir_{R,S}` replaced by `(b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R} ⊙ (b_{S',S} ⊗ b_{R',R})`. -/
abbrev neckWord₁ : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
    (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid dS.dual S ⊗ₘ braid dR.dual R) ≫
    (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)

/-- After (n2): the boxes act on the lower factors, the pair braidings stand next to the events. -/
abbrev neckWord₂ : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≫
    ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid dS.dual S ⊗ₘ braid dR.dual R) ≫
    (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)

/-- After (n3): the lower necklace at the braided events with the data exchanged, still between `R•_I` and `R_I`. -/
abbrev neckWord₃ : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
    cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫ runit (unitObj B)

/-! ### The steps of the bridge -/

/-- (n1): `π_{R,S}` in place. -/
def neckStep₁ : necklaceMirror dR dS M N ≅ neckWord₁ dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
    (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
      (whiskerRightIso (cyclicShiftMirrorAsBraided R dR.dual S dS.dual)
        ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫
    Iso.refl _

/-- (n2): the two boxes through the pair braidings (`neckBoxes`). -/
def neckStep₂ : neckWord₁ dR dS M N ≅ neckWord₂ dR dS M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (neckBoxes dR.dual dS.dual M N)
        (cyclicShift S dS.dual R dR.dual ≫ (braid dS.dual S ⊗ₘ braid dR.dual R) ≫ (dS.ev ⊗ₘ dR.ev) ≫
          runit (unitObj B)))) ≪⊗≫
    Iso.refl _

/-- (n3): the pair braidings merged into the events (`neckSrc`, then `neckSnk`). -/
def neckStep₃ : neckWord₂ dR dS M N ≅ neckWord₃ dR dS M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso (neckSrc dR dS)
        (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫
          (braid dS.dual S ⊗ₘ braid dR.dual R) ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.braided.coev ⊗ₘ dS.braided.coev)
      (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))
        (whiskerLeftIso (cyclicShift S dS.dual R dR.dual)
          (whiskerRightIso (neckSnk dR dS) (runit (unitObj B)))))) ≪⊗≫
    Iso.refl _

/-- (n4): `R•_I ≅ L•_I` at the head and `R_I ≅ L_I` at the tail (`υ_I` transported to the adjoint inverses, and `υ_I⁻¹`). -/
def neckStep₄ : neckWord₃ dR dS M N ≅ ShadowEvents.necklaceLower dS.braided dR.braided N M :=
  whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm
      ((dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
        cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫ runit (unitObj B)) ≪≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.braided.coev ⊗ₘ dS.braided.coev)
      (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))
        (whiskerLeftIso (cyclicShift S dS.dual R dR.dual)
          (whiskerLeftIso (dS.braided.ev ⊗ₘ dR.braided.ev) (unitorsAgreeIso (B := B)).symm))))

/-- **The necklace bridge of form (A)** (order of the pairs preserved, data exchanged): the mirror necklace `Φ^mir_{R,S}(M, N)` is the
lower necklace `Φ̂_{S,R}(N, M)` at the braided events — (n1) `π_{R,S}` in place, (n2) the boxes through the pair braidings, (n3) the pair
braidings merged into the events, (n4) the unit cells. -/
def neckBridge : necklaceMirror dR dS M N ≅ ShadowEvents.necklaceLower dS.braided dR.braided N M :=
  neckStep₁ dR dS M N ≪≫ neckStep₂ dR dS M N ≪≫ neckStep₃ dR dS M N ≪≫ neckStep₄ dR dS M N

/-! ### The two squares, as propositions -/

/-- **(A-σ)** (a proposition; no proof here): the mirror swap is the lower swap at the braided events with the data
exchanged, between the necklace bridges: `σ°_{R,S}(M, N) = neck_{R,S}(M, N) ; σ̂_{S,R}(N, M) ; neck_{S,R}(N, M)⁻¹`. -/
def SigmaSquare : Prop :=
  sigmaMirror dR dS M N =
    neckBridge dR dS M N ≪≫ ShadowEvents.sigmaLower dS.braided dR.braided N M ≪≫ (neckBridge dS dR N M).symm

/-- The head of `USquare`: `h_{R,S}(M, N) = ⟨M ◁ ζ_S ▷ N⟩ ; open_R : sh°_R(M ⊙ Z°_S ⊙ N) ≅ ŝh_R(M ⊙ Ẑ_S ⊙ N)`. -/
def kappaHead : dR.sh (M ≫ (dS.T ≫ N)) ≅ dR.braided.sh (M ≫ (dS.braided.T ≫ N)) :=
  dR.shMapIso (whiskerLeftIso M (whiskerRightIso dS.zigzagIso N)) ≪≫ dR.nuOpen (M ≫ (dS.braided.T ≫ N))

/-- **(A-κ)** (a proposition; no proof here): the mirror opening, carried to the lower necklace by the bridge, is the lower
opening at the braided events followed by a whole lower swap:
`β_R⁻¹ ; κ°_{R,S}(M, N) ; neck_{R,S}(M, N) = h_{R,S}(M, N) ; κ̂_{R,S}(M, N) ; σ̂_{R,S}(M, N)`. -/
def KappaSquare : Prop :=
  (dR.transport (M ≫ (dS.T ≫ N))).symm ≪≫ kappaMirror dR dS M N ≪≫ neckBridge dR dS M N =
    kappaHead dR dS M N ≪≫ ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫
      ShadowEvents.sigmaLower dR.braided dS.braided M N

/-! ### (U) from the two squares -/

/-- **(U) from (A-σ) and (A-κ)**: algebra of isomorphisms. With `β`, `κ°`, `σ°` the cells of `Γ°` and `κ̂`, `σ̂` those of `Γ̂`:
`Γ° = [β_R⁻¹ κ°_{R,S} neck_{R,S}] ; σ̂_{S,R}(N, M) ; [β_S⁻¹ κ°_{S,R}(N, M) neck_{S,R}(N, M)]⁻¹` by (A-σ),
`= (h κ̂_{R,S} σ̂_{R,S}) ; σ̂_{S,R}(N, M) ; (h′ κ̂_{S,R}(N, M) σ̂_{S,R}(N, M))⁻¹` by (A-κ) twice, `= h ; Γ̂ ; h′⁻¹` — the two `σ̂_{S,R}(N, M)` cancel;
the involutivity of `σ̂` is not used. -/
theorem USquare_of_sigma_kappa (hσ : SigmaSquare dR dS M N) (hκ : KappaSquare dR dS M N)
    (hκ' : KappaSquare dS dR N M) : USquare dR dS M N := by
  unfold SigmaSquare at hσ
  unfold KappaSquare at hκ hκ'
  unfold USquare
  have e₁ : kappaMirror dR dS M N ≪≫ neckBridge dR dS M N =
      dR.transport (M ≫ (dS.T ≫ N)) ≪≫ kappaHead dR dS M N ≪≫
        ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫ ShadowEvents.sigmaLower dR.braided dS.braided M N := by
    rw [← hκ, Iso.self_symm_id_assoc]
  have e₂ : (neckBridge dS dR N M).symm ≪≫ (kappaMirror dS dR N M).symm =
      (ShadowEvents.sigmaLower dS.braided dR.braided N M).symm ≪≫
        (ShadowEvents.kappaLower dS.braided dR.braided N M).symm ≪≫ (kappaHead dS dR N M).symm ≪≫
        (dS.transport (N ≫ (dR.T ≫ M))).symm := by
    have h := congrArg Iso.symm hκ'
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc] at h
    calc (neckBridge dS dR N M).symm ≪≫ (kappaMirror dS dR N M).symm
        = ((neckBridge dS dR N M).symm ≪≫ (kappaMirror dS dR N M).symm ≪≫ dS.transport (N ≫ (dR.T ≫ M))) ≪≫
            (dS.transport (N ≫ (dR.T ≫ M))).symm := by
          simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      _ = _ := by
          rw [h]
          simp only [Iso.trans_assoc]
  have e₃ : gammaUpper dR dS M N =
      (dR.transport (M ≫ (dS.T ≫ N))).symm ≪≫ (kappaMirror dR dS M N ≪≫ neckBridge dR dS M N) ≪≫
        ShadowEvents.sigmaLower dS.braided dR.braided N M ≪≫
        ((neckBridge dS dR N M).symm ≪≫ (kappaMirror dS dR N M).symm) ≪≫ dS.transport (N ≫ (dR.T ≫ M)) := by
    unfold gammaUpper gammaMirror
    rw [hσ]
    simp only [Iso.trans_assoc]
  rw [e₃, e₁, e₂]
  unfold kappaHead ShadowEvents.gammaLower
  simp only [Iso.trans_assoc, Iso.trans_symm, Iso.symm_self_id, Iso.symm_self_id_assoc,
    Iso.self_symm_id_assoc, Iso.trans_refl]
  rfl

end ShadowEventsUpper

end Cattrace
