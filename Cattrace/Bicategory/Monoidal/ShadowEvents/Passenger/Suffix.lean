import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.BraidPass
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells

/-!
# The passenger of the outer sink through the SUFFIX of `κ`: the cells (k14)–(k20) as one cell, natural for the passenger

Proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02); typed over and bound to `SymmetricMonoidalBicategoryWeak`. `κ` is
`kappaLower` of the raw lower rearrangement of the shadow, and (k1)–(k20) are its cells in the order of its tails `kappaTail_j`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`). The cells (k14)–(k20) act on the suffix of the word after the box letter:
`kappaSuffixHom u g : a•_{R⊗S',S,R'} ⊙ (a ⊗ U) ⊙ ((U_R ⊗ g) ⊗ U) ⊙ (R_R ⊗ U) ⊙ b_{R,R'} ⊙ u ⟶ P_{R,S} ⊙ (u ⊗ g) ⊙ L_I` for ARBITRARY sinks
`u : R' ⊗ R ⟶ I`, `g : S' ⊗ S ⟶ I` — the braid pass (k14) (`braidPassCell`), the pentagon (k15) (`pentagonInvPair`), the evaluation
(k16)–(k19) (the landed `evalGen u g`), the unitors (k20). The passenger `z : R ⟶ R` in the sink `(U_{R'} ⊗ z) ⊙ u` reaches the letter
`(z ⊗ U_{S'}) ⊗ U_{S⊗R'}` in front of the suffix by a ROUTE through the letters of each word (`Passenger.passCross`): `sufRoute₁₄`,
`sufRoute₁₅A` / `sufRoute₁₅B`, `sufRoute₁₆B` / `sufRoute₁₆C`, `sufRoute₂₀`, `sufRoute₂₁`, built from the landed generic cells `k9Gen`–
`k12Gen`, `assocNat`, `strandShiftFirst`, `pentTgt₂Iso`, `tensorIdCompRight` and the cells of the braiding.

**`suffix_pass`**: `sufTail₁₄ ; ((z ⊗ U) ⊗ U) ◁ kappaSuffixHom u g = kappaSuffixHom ((U ⊗ z) ⊙ u) g ; sufRoute₂₁`. Its four squares:
`sufSq₁₄` (the braid pass: `braidPass_paste_natural_pass` of `….Passenger.BraidPass`), `sufSq₁₅` (the landed
`pentagonInvPair_natural₂`), `sufSq₁₆` (the landed `evalGen_comp_evaluator`), `sufSq₂₀` (an interchange); the routes of one word agree
by `strandShiftFirst_symm_eq_paste` (the five cells of `strandShiftFirst` named) and `pentTgt₂Iso_symm_eq_paste`.

**Source.** No document states it; it is the agents' (the naturality of the rearrangement of the shadow in a box that enters a sink,
for G4's direct route for the weak big square). No datum, no triangle 2-cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.Passenger

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.ShadowEvents Cattrace.ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R R' S S' : B}
  (z : R ⟶ R) (u : R' ⊗ R ⟶ unitObj B) (g : S' ⊗ S ⟶ unitObj B)

set_option quotPrecheck false

local notation "𝖠₁" => assocInv (R ⊗ S') S R'
local notation "𝖡" => braid ((R ⊗ S') ⊗ S) R'
local notation "𝖺" => assoc R S' S
local notation "𝗀" => (𝟙 R ⊗ₘ g)
local notation "𝗋" => runit R
local notation "𝖯" => cyclicShift R R' S S'
local notation "𝖠₅" => assoc R' R (S' ⊗ S)
local notation "𝗓₀" => (𝟙 R' ⊗ₘ z)
local notation "𝗓₃" => ((z ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)
local notation "𝖡𝗓" => ((z ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))
local notation "𝖤𝗓" => ((𝟙 R' ⊗ₘ z) ⊗ₘ 𝟙 (S' ⊗ S))
local notation "Ψ𝗋" => (runitNat z).symm
local notation "Ψ𝗀" => blockInterchange z g
local notation "Ψ𝖺" => (whiskerLeftIso (assoc R S' S) (tensorIdRight z S' S).symm ≪≫ (assocNat z (𝟙 S') (𝟙 S)).symm)
local notation "β₃" => squarePaste (braidNat 𝖺 (𝟙 R')) (squarePaste (braidNat 𝗀 (𝟙 R')) (braidNat 𝗋 (𝟙 R')))
local notation "𝖪₃" => squarePaste (k11Gen S' S z R') (squarePaste (k10Gen g z R') (k9Gen z R'))
local notation "𝖢₃" => squarePaste (tensorLeftSq R' Ψ𝖺) (squarePaste (tensorLeftSq R' Ψ𝗀) (tensorLeftSq R' Ψ𝗋))
local notation "𝗑₃" => k8Gen R' (z ⊗ₘ 𝟙 S') S
local notation "𝗑₄" => (k8GenRight R' z S' S).symm
local notation "𝗑₅" => (assocNatFirst (𝟙 R' ⊗ₘ z) S' S).symm
local notation "𝖼₃" => (assocNat (𝟙 R') z (𝟙 (S' ⊗ S))).symm
local notation "σ₃" => braidNat 𝗓₃ (𝟙 R')
local notation "𝗄₁₂" => k12Gen S' S z R'

/-! ### The suffix cell -/

/-- The cells (k14)–(k20) of `κ` on the suffix of the word after the box letter, for arbitrary sinks `u`, `g`. -/
def kappaSuffixHom :
    𝖠₁ ≫ (((𝖺 ⊗ₘ 𝟙 R') ≫ (𝗀 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R') ≫ braid R R') ≫ u) ⟶ 𝖯 ≫ (u ⊗ₘ g) ≫ lunit (unitObj B) :=
  𝟙 _ ⊗≫ 𝖠₁ ◁ ((braidPassCell 𝖺 𝗀 𝗋 R').hom ▷ u) ⊗≫
    𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) ⊗≫
    𝖯 ◁ evalGen u g ⊗≫ 𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv) ⊗≫ 𝟙 _

/-! ### The routes -/

/-- The route of the passenger in the word of (k14): through `b`, the three letters under `− ⊗ U_{R'}`, and `a•`. -/
def sufRoute₁₄ :
    𝖠₁ ≫ ((((𝖺 ⊗ₘ 𝟙 R') ≫ ((𝗀 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R'))) ≫ braid R R') ≫ (𝗓₀ ≫ u)) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ ((((𝖺 ⊗ₘ 𝟙 R') ≫ ((𝗀 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R'))) ≫ braid R R') ≫ u)) :=
  passCross 𝖠₁ 𝗄₁₂ (passCross _ (cubeSrc (braidNat z (𝟙 R')) 𝖪₃) (Iso.refl (𝗓₀ ≫ u)))

/-- The same route in the bracketing of the tail word of (k14). -/
def sufTail₁₄ :
    𝖠₁ ≫ (((𝖺 ⊗ₘ 𝟙 R') ≫ (𝗀 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R') ≫ braid R R') ≫ (𝗓₀ ≫ u)) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ (((𝖺 ⊗ₘ 𝟙 R') ≫ (𝗀 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R') ≫ braid R R') ≫ u)) :=
  Iso.refl _ ≪⊗≫ sufRoute₁₄ z u g ≪⊗≫ Iso.refl _

/-- The route in the word of (k15), the three letters under `U_{R'} ⊗ −` crossed at once. -/
def sufRoute₁₅A :
    𝖠₁ ≫ ((𝖡 ≫ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ (𝟙 R' ⊗ₘ 𝗋)))) ≫ (𝗓₀ ≫ u)) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ ((𝖡 ≫ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ (𝟙 R' ⊗ₘ 𝗋)))) ≫ u)) :=
  passCross 𝖠₁ 𝗄₁₂ (passCross _ (cubeTgt σ₃ 𝖢₃) (Iso.refl (𝗓₀ ≫ u)))

/-- The passenger through `(U ⊗ R_R)` and `(U ⊗ (U ⊗ g))`: the part of the route common to the words of (k15) and (k16). -/
def sufRho₂ :
    (𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u)) ≅ (𝟙 R' ⊗ₘ (z ⊗ₘ 𝟙 (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)) :=
  passCross (𝟙 R' ⊗ₘ 𝗀) (tensorLeftSq R' Ψ𝗀) (passCross (𝟙 R' ⊗ₘ 𝗋) (tensorLeftSq R' Ψ𝗋) (Iso.refl (𝗓₀ ≫ u)))

/-- The route in the word of (k15), letter by letter. -/
def sufRoute₁₅B :
    𝖠₁ ≫ (𝖡 ≫ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u))))) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ (𝖡 ≫ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) :=
  passCross 𝖠₁ 𝗄₁₂ (passCross 𝖡 (σ₃).symm (passCross (𝟙 R' ⊗ₘ 𝖺) (tensorLeftSq R' Ψ𝖺) (sufRho₂ z u g)))

/-- The route in the word of (k16), the four letters of the pentagon's target crossed by `pentTgt₂Iso`. -/
def sufRoute₁₆B :
    𝖠₁ ≫ (𝖡 ≫ ((assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ 𝖠₅) ≫
        ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u))))) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ (𝖡 ≫ ((assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ 𝖠₅) ≫
        ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) :=
  passCross 𝖠₁ 𝗄₁₂ (passCross 𝖡 (σ₃).symm (passCross _ (pentTgt₂Iso R' z S' S).symm (sufRho₂ z u g)))

/-- The passenger through the three letters of the evaluation word: the crossing of `evalGen_comp_evaluator`. -/
def sufRho₃ :
    𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u))) ≅ 𝖤𝗓 ≫ (𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))) :=
  passCross 𝖠₅ 𝖼₃ (sufRho₂ z u g)

/-- The route in the word of (k16), the cyclic shift crossed by `strandShiftFirst`. -/
def sufRoute₁₆C :
    𝖯 ≫ (𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u)))) ≅ 𝖡𝗓 ≫ (𝖯 ≫ (𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) :=
  passCross 𝖯 (strandShiftFirst R R' S S' R z).symm (sufRho₃ z u g)

/-- The passenger leaves the pair of sinks `((U ⊗ z) ⊙ u) ⊗ g` (before the right unitor). -/
def sufChi₂₀ : ((𝗓₀ ≫ u) ⊗ₘ g) ≫ runit (unitObj B) ≅ 𝖤𝗓 ≫ ((u ⊗ₘ g) ≫ runit (unitObj B)) :=
  whiskerRightIso (tensorIdCompRight g 𝗓₀ u).symm (runit (unitObj B)) ≪≫ α_ _ _ _

/-- The passenger leaves the pair of sinks `((U ⊗ z) ⊙ u) ⊗ g` (before the left unitor: the necklace). -/
def sufChi₂₁ : ((𝗓₀ ≫ u) ⊗ₘ g) ≫ lunit (unitObj B) ≅ 𝖤𝗓 ≫ ((u ⊗ₘ g) ≫ lunit (unitObj B)) :=
  whiskerRightIso (tensorIdCompRight g 𝗓₀ u).symm (lunit (unitObj B)) ≪≫ α_ _ _ _

/-- The route in the word of (k20). -/
def sufRoute₂₀ : 𝖯 ≫ (((𝗓₀ ≫ u) ⊗ₘ g) ≫ runit (unitObj B)) ≅ 𝖡𝗓 ≫ (𝖯 ≫ ((u ⊗ₘ g) ≫ runit (unitObj B))) :=
  passCross 𝖯 (strandShiftFirst R R' S S' R z).symm (sufChi₂₀ z u g)

/-- The route in the necklace: the first two factors of `neckPassSnkOut`. -/
def sufRoute₂₁ : 𝖯 ≫ (((𝗓₀ ≫ u) ⊗ₘ g) ≫ lunit (unitObj B)) ≅ 𝖡𝗓 ≫ (𝖯 ≫ ((u ⊗ₘ g) ≫ lunit (unitObj B))) :=
  passCross 𝖯 (strandShiftFirst R R' S S' R z).symm (sufChi₂₁ z u g)

/-! ### The four squares -/

/-- The three-letter braid-pass cell is natural for the passenger (`braidPass_paste_natural_pass` at the cells `k9Gen`, `k10Gen`,
`k11Gen`, which are `tensorRightSq` of the naturality of `R`, the interchange, the naturality of `a`). -/
theorem sufNat₁₄ :
    (cubeSrc (braidNat z (𝟙 R')) 𝖪₃).hom ≫ (𝗓₃ ⊗ₘ 𝟙 R') ◁ (β₃).hom =
      (β₃).hom ▷ 𝗓₀ ≫ (cubeTgt σ₃ 𝖢₃).hom :=
  braidPass_paste_natural_pass R' Ψ𝖺 Ψ𝗀 Ψ𝗋

/-- **(k14) with the passenger.** -/
theorem sufSq₁₄ :
    (sufRoute₁₄ z u g).hom ≫ 𝖡𝗓 ◁ (𝖠₁ ◁ ((β₃).hom ▷ u)) = 𝖠₁ ◁ ((β₃).hom ▷ (𝗓₀ ≫ u)) ≫ (sufRoute₁₅A z u g).hom :=
  passCross_whisker 𝖠₁ 𝗄₁₂ _ _ _ _ (passCross_cell (β₃) _ _ (sufNat₁₄ z g) (Iso.refl (𝗓₀ ≫ u)))

/-- The two routes in the word of (k15) agree. -/
theorem sufRoute₁₅A_hom : (sufRoute₁₅A z u g).hom = 𝟙 _ ⊗≫ (sufRoute₁₅B z u g).hom ⊗≫ 𝟙 _ := by
  simp only [sufRoute₁₅A, sufRoute₁₅B, sufRho₂, passCross, cubeTgt, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The pentagon cell is natural for the passenger: the landed `pentagonInvPair_natural₂`. -/
theorem sufNat₁₅ :
    (tensorLeftSq R' Ψ𝖺).hom ≫ (𝟙 R' ⊗ₘ 𝗓₃) ◁ (pentagonInvPair R' R S' S).hom =
      (pentagonInvPair R' R S' S).hom ▷ (𝟙 R' ⊗ₘ (z ⊗ₘ 𝟙 (S' ⊗ S))) ≫ (pentTgt₂Iso R' z S' S).symm.hom := by
  have h := pentagonInvPair_natural₂ R' z S' S
  have e : pentSrc₂ R' z S' S = (tensorLeftSq R' Ψ𝖺).inv := by
    simp only [pentSrc₂, tensorLeftSq, assocNatFirst, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  rw [e] at h
  rw [Iso.symm_hom, ← cancel_mono (pentTgt₂Iso R' z S' S).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ ≫ _ ≫ pentTgt₂ R' z S' S = _
  rw [h, Iso.hom_inv_id_assoc]

/-- **(k15) with the passenger.** -/
theorem sufSq₁₅ :
    (sufRoute₁₅B z u g).hom ≫
        𝖡𝗓 ◁ (𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) =
      𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u))))) ≫
        (sufRoute₁₆B z u g).hom :=
  passCross_whisker 𝖠₁ 𝗄₁₂ _ _ _ _
    (passCross_whisker 𝖡 (σ₃).symm _ _ _ _
      (passCross_cell (pentagonInvPair R' R S' S) _ _ (sufNat₁₅ z) (sufRho₂ z u g)))

/-- The five cells of `strandShiftFirst`, named: the crossing of the cyclic shift by the passenger is the pasting of `k12Gen`, the
braiding's cell, `k8Gen`, `k8GenRight`, `assocNatFirst`. -/
theorem strandShiftFirst_symm_eq_paste :
    (strandShiftFirst R R' S S' R z).symm =
      squarePaste 𝗄₁₂ (squarePaste (σ₃).symm (squarePaste 𝗑₃ (squarePaste 𝗑₄ 𝗑₅))) := by
  have h : strandShiftFirst R R' S S' R z =
      (squarePaste 𝗄₁₂ (squarePaste (σ₃).symm (squarePaste 𝗑₃ (squarePaste 𝗑₄ 𝗑₅)))).symm := by
    apply Iso.ext
    simp only [strandShiftFirst, squarePaste, k12Gen, k8Gen, k8GenRight, assocNatFirst, bicategoricalIsoComp, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  rw [h, Iso.symm_symm_eq]

/-- The four cells of `pentTgt₂Iso`, as a pasting. -/
theorem pentTgt₂Iso_symm_eq_paste :
    (pentTgt₂Iso R' z S' S).symm = squarePaste 𝗑₃ (squarePaste 𝗑₄ (squarePaste 𝗑₅ 𝖼₃)) := by
  apply Iso.ext
  simp only [pentTgt₂Iso, compNat, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- The two routes in the word of (k16) agree. -/
theorem sufRoute₁₆B_hom : (sufRoute₁₆B z u g).hom = 𝟙 _ ⊗≫ (sufRoute₁₆C z u g).hom ⊗≫ 𝟙 _ := by
  simp only [sufRoute₁₆B, sufRoute₁₆C, sufRho₃]
  rw [strandShiftFirst_symm_eq_paste, pentTgt₂Iso_symm_eq_paste]
  simp only [passCross, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The evaluation cell is natural for the passenger: the landed `evalGen_comp_evaluator`, the merge moved to the other side. -/
theorem sufNat₁₆ :
    (sufRho₃ z u g).hom ≫ 𝖤𝗓 ◁ evalGen u g = evalGen (𝗓₀ ≫ u) g ≫ (sufChi₂₀ z u g).hom := by
  have h : (sufRho₃ z u g).hom ≫ 𝖤𝗓 ◁ evalGen u g ≫ (α_ _ _ _).inv ≫ (tensorIdCompRight g 𝗓₀ u).hom ▷ runit (unitObj B) =
      evalGen (𝗓₀ ≫ u) g := by
    rw [evalGen_comp_evaluator]
    simp only [sufRho₃, sufRho₂, passCross, tensorLeftSq, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  rw [← h]
  simp only [sufChi₂₀, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **(k16)–(k19) with the passenger.** -/
theorem sufSq₁₆ :
    (sufRoute₁₆C z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ evalGen u g) = 𝖯 ◁ evalGen (𝗓₀ ≫ u) g ≫ (sufRoute₂₀ z u g).hom :=
  passCross_whisker 𝖯 (strandShiftFirst R R' S S' R z).symm _ _ _ _ (sufNat₁₆ z u g)

/-- The unitors (k20) pass the split of the pair of sinks: an interchange. -/
theorem sufNat₂₀ :
    (sufChi₂₀ z u g).hom ≫ 𝖤𝗓 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv) =
      ((𝗓₀ ≫ u) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (sufChi₂₁ z u g).hom := by
  simp only [sufChi₂₀, sufChi₂₁, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((tensorIdCompRight g 𝗓₀ u).inv ▷ runit (unitObj B) ≫ (𝖤𝗓 ≫ (u ⊗ₘ g)) ◁ unitorsAgreeIso.inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((𝗓₀ ≫ u) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (tensorIdCompRight g 𝗓₀ u).inv ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **(k20) with the passenger.** -/
theorem sufSq₂₀ :
    (sufRoute₂₀ z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) =
      𝖯 ◁ (((𝗓₀ ≫ u) ⊗ₘ g) ◁ unitorsAgreeIso.inv) ≫ (sufRoute₂₁ z u g).hom :=
  passCross_whisker 𝖯 (strandShiftFirst R R' S S' R z).symm _ _ _ _ (sufNat₂₀ z u g)

/-! ### The suffix cell is natural for the passenger -/

/-- **The suffix of `κ` with the passenger in the outer sink.** -/
theorem suffix_pass :
    (sufTail₁₄ z u g).hom ≫ 𝖡𝗓 ◁ kappaSuffixHom u g = kappaSuffixHom (𝗓₀ ≫ u) g ≫ (sufRoute₂₁ z u g).hom := by
  simp only [kappaSuffixHom, sufTail₁₄, braidPassCell_hom_paste, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  calc _ = 𝟙 _ ⊗≫ ((sufRoute₁₄ z u g).hom ≫ 𝖡𝗓 ◁ (𝖠₁ ◁ ((β₃).hom ▷ u))) ⊗≫
          𝖡𝗓 ◁ (𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) ⊗≫
          𝖡𝗓 ◁ (𝖯 ◁ evalGen u g) ⊗≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ 𝖠₁ ◁ ((β₃).hom ▷ (𝗓₀ ≫ u)) ⊗≫
          ((sufRoute₁₅B z u g).hom ≫
            𝖡𝗓 ◁ (𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))))) ⊗≫
          𝖡𝗓 ◁ (𝖯 ◁ evalGen u g) ⊗≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        rw [sufSq₁₄, sufRoute₁₅A_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ 𝖠₁ ◁ ((β₃).hom ▷ (𝗓₀ ≫ u)) ⊗≫
          𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u))))) ⊗≫
          ((sufRoute₁₆C z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ evalGen u g)) ⊗≫
          𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        rw [sufSq₁₅, sufRoute₁₆B_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ 𝖠₁ ◁ ((β₃).hom ▷ (𝗓₀ ≫ u)) ⊗≫
          𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗀) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ (𝗓₀ ≫ u))))) ⊗≫
          𝖯 ◁ evalGen (𝗓₀ ≫ u) g ⊗≫
          ((sufRoute₂₀ z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv))) ⊗≫ 𝟙 _ := by
        rw [sufSq₁₆]
        bicategory
    _ = _ := by
        rw [sufSq₂₀]
        bicategory

end Cattrace.Passenger
