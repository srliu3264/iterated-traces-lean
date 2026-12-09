import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.Suffix
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassSplit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.BraidPass
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# The passenger of the INNER sink through the suffix of `κ`

Proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02); typed over and bound to `SymmetricMonoidalBicategoryWeak`. The suffix
cell `Passenger.kappaSuffixHom u g` (the cells (k14)–(k20) of `kappaLower`; `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.Suffix`)
with the passenger `z : S ⟶ S` in the sink of the SECOND pair, `g_z = (U_{S'} ⊗ z) ⊙ g`: the passenger reaches the letter
`U_{R⊗S'} ⊗ (z ⊗ U_{R'})` in front of the suffix.

* (k14), the sink is the MIDDLE letter `U_R ⊗ g_z` of the braid pass: it splits (`sufSplitR`, `sufSplitL`: the tensorator
  `tensorLeftComp R (U ⊗ z) g` under `− ⊗ U_{R'}`, `U_{R'} ⊗ −`), the passenger letter crosses `a_{R,S',S}` by the landed `k16Gen R S' z`
  and, on the far side, `b` by `b_{(U_{R⊗S'} ⊗ z, U)}⁻¹`: `sufInNat₁₄`, from `Passenger.passCube_split` with `braidNat_split_paste`
  (`braidNat_natural` at the tensorator, the landed `braidNat_tensorRightComp_split`) and `braidNat_passCube_paste`.
* (k15): the landed `pentagonInvPair_natural₄`; (k16)–(k19): the landed `evalGen_comp_slot`; (k20): an interchange.
* The landed `strandShiftSecond` is the pasting of its five named cells (`strandShiftSecond_symm_eq_paste`: `k8Gen`, the braiding's
  cell, `assocInvNatLast`, `blockInterchange`, `k16Gen`); `pentTgt₄Iso` likewise (`pentTgt₄Iso_symm_eq_paste`).

**`suffix_pass_in`**: `sufInTail₁₄ ; (U ⊗ (z ⊗ U)) ◁ kappaSuffixHom u g = kappaSuffixHom u ((U ⊗ z) ⊙ g) ; sufInRoute₂₁`.

**Source.** No document states it; it is the agents' (see `….Passenger.Suffix`). No datum, no triangle 2-cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.Passenger

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.ShadowEvents Cattrace.ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R R' S S' : B}
  (z : S ⟶ S) (u : R' ⊗ R ⟶ unitObj B) (g : S' ⊗ S ⟶ unitObj B)

set_option quotPrecheck false

local notation "𝖠₁" => assocInv (R ⊗ S') S R'
local notation "𝖡" => braid ((R ⊗ S') ⊗ S) R'
local notation "𝖺" => assoc R S' S
local notation "𝗋" => runit R
local notation "𝖯" => cyclicShift R R' S S'
local notation "𝖠₅" => assoc R' R (S' ⊗ S)
local notation "ζ" => (𝟙 S' ⊗ₘ z)
local notation "𝗒" => (𝟙 R ⊗ₘ g)
local notation "𝗒𝗓" => (𝟙 R ⊗ₘ ((𝟙 S' ⊗ₘ z) ≫ g))
local notation "𝗐" => (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ z))
local notation "𝗏" => (𝟙 (R ⊗ S') ⊗ₘ z)
local notation "𝖡𝗓" => (𝟙 (R ⊗ S') ⊗ₘ (z ⊗ₘ 𝟙 R'))
local notation "𝖤𝗓" => (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ z))
local notation "Ψ𝖺" => k16Gen R S' z
local notation "𝗒₁" => k8Gen (R ⊗ S') z R'
local notation "σ𝗏" => braidNat 𝗏 (𝟙 R')
local notation "𝗑₃" => (assocInvNatLast R' (R ⊗ S') z).symm
local notation "𝗑₄" => (blockInterchange (assocInv R' R S') z).symm
local notation "𝗑₅" => k16Gen (R' ⊗ R) S' z
local notation "𝖼₃" => k16Gen R' R (𝟙 S' ⊗ₘ z)
local notation "βin" y => squarePaste (braidNat 𝖺 (𝟙 R')) (squarePaste (braidNat y (𝟙 R')) (braidNat 𝗋 (𝟙 R')))
local notation "𝖥" y => (𝖺 ⊗ₘ 𝟙 R') ≫ ((y ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R'))
local notation "𝖦" y => (𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ y) ≫ (𝟙 R' ⊗ₘ 𝗋))

/-! ### The split of the sink letter -/

/-- The sink letter `(U_R ⊗ g_z) ⊗ U_{R'}` gives up the passenger letter. -/
def sufSplitR : (𝗒𝗓 ⊗ₘ 𝟙 R') ≅ (𝗐 ⊗ₘ 𝟙 R') ≫ (𝗒 ⊗ₘ 𝟙 R') :=
  (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp R ζ g).symm (Iso.refl (𝟙 R'))) ≪≫ (tensorRightComp 𝗐 𝗒 R').symm

/-- The sink letter `U_{R'} ⊗ (U_R ⊗ g_z)` gives up the passenger letter. -/
def sufSplitL : (𝟙 R' ⊗ₘ 𝗒𝗓) ≅ (𝟙 R' ⊗ₘ 𝗐) ≫ (𝟙 R' ⊗ₘ 𝗒) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (tensorLeftComp R ζ g).symm) ≪≫ (tensorLeftComp R' 𝗐 𝗒).symm

/-- The cell of `b` at the sink letter, split: `braidNat_natural` at the tensorator and `braidNat_tensorRightComp_split`. -/
theorem braidNat_split_paste :
    (braidNat 𝗒𝗓 (𝟙 R')).hom ≫ braid (R ⊗ (S' ⊗ S)) R' ◁ (sufSplitL z g).hom =
      (sufSplitR z g).hom ▷ braid (R ⊗ unitObj B) R' ≫ (squarePaste (braidNat 𝗐 (𝟙 R')) (braidNat 𝗒 (𝟙 R'))).hom := by
  have n := braidNat_natural (tensorLeftComp R ζ g).inv (𝟙 (𝟙 R'))
  simp only [sufSplitL, sufSplitR, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% n, braidNat_tensorRightComp_split]

/-! ### (k14): the braid pass with the sink in its middle letter -/

/-- The route of the passenger in `(a ⊗ U) ⊙ ((U_R ⊗ g_z) ⊗ U) ⊙ (R_R ⊗ U) ⊙ b`: the split, then through `(a ⊗ U)`. -/
def sufInChiP : (𝖥 𝗒𝗓) ≫ braid R R' ≅ (𝗏 ⊗ₘ 𝟙 R') ≫ ((𝖥 𝗒) ≫ braid R R') :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (𝖺 ⊗ₘ 𝟙 R') (whiskerRightIso (sufSplitR z g) (𝗋 ⊗ₘ 𝟙 R'))) (braid R R') ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorRightSq Ψ𝖺 R') ((𝗒 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R'))) (braid R R') ≪⊗≫ Iso.refl _

/-- The route in `b ⊙ (U ⊗ a) ⊙ (U ⊗ (U_R ⊗ g_z)) ⊙ (U ⊗ R_R)` up to the letter before `b`. -/
def sufInChiQ₀ : 𝖡 ≫ (𝖦 𝗒𝗓) ≅ 𝖡 ≫ ((𝟙 R' ⊗ₘ 𝗏) ≫ (𝖦 𝗒)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso 𝖡 (whiskerLeftIso (𝟙 R' ⊗ₘ 𝖺) (whiskerRightIso (sufSplitL z g) (𝟙 R' ⊗ₘ 𝗋))) ≪⊗≫
    whiskerLeftIso 𝖡 (whiskerRightIso (tensorLeftSq R' Ψ𝖺) ((𝟙 R' ⊗ₘ 𝗒) ≫ (𝟙 R' ⊗ₘ 𝗋))) ≪⊗≫ Iso.refl _

/-- The route in `b ⊙ (U ⊗ a) ⊙ (U ⊗ (U_R ⊗ g_z)) ⊙ (U ⊗ R_R)`: then through `b`. -/
def sufInChiQ : 𝖡 ≫ (𝖦 𝗒𝗓) ≅ (𝗏 ⊗ₘ 𝟙 R') ≫ (𝖡 ≫ (𝖦 𝗒)) :=
  sufInChiQ₀ z g ≪≫ (α_ 𝖡 (𝟙 R' ⊗ₘ 𝗏) (𝖦 𝗒)).symm ≪≫ whiskerRightIso (σ𝗏).symm (𝖦 𝗒) ≪≫ α_ (𝗏 ⊗ₘ 𝟙 R') 𝖡 (𝖦 𝗒)

/-- The three-letter braid-pass cell with the passenger in its middle letter. -/
theorem sufInNat₁₄ :
    (sufInChiP z g).hom ≫ (𝗏 ⊗ₘ 𝟙 R') ◁ (βin 𝗒).hom = (βin 𝗒𝗓).hom ≫ (sufInChiQ z g).hom := by
  have C := passCube_split (braidNat 𝖺 (𝟙 R')) (braidNat 𝗒𝗓 (𝟙 R')) (braidNat 𝗐 (𝟙 R')) (braidNat 𝗒 (𝟙 R'))
    (braidNat 𝗋 (𝟙 R')) (σ𝗏) (sufSplitR z g) (sufSplitL z g) (tensorRightSq Ψ𝖺 R') (tensorLeftSq R' Ψ𝖺)
    (braidNat_split_paste z g) (braidNat_passCube_paste Ψ𝖺 R')
  have key : (sufInChiP z g).hom ≫ (𝗏 ⊗ₘ 𝟙 R') ◁ (βin 𝗒).hom ≫ (α_ (𝗏 ⊗ₘ 𝟙 R') 𝖡 (𝖦 𝗒)).inv ≫ (σ𝗏).hom ▷ (𝖦 𝗒) ≫
      (α_ 𝖡 (𝟙 R' ⊗ₘ 𝗏) (𝖦 𝗒)).hom = (βin 𝗒𝗓).hom ≫ (sufInChiQ₀ z g).hom := by
    calc _ = 𝟙 _ ⊗≫ (((𝖺 ⊗ₘ 𝟙 R') ◁ ((sufSplitR z g).hom ▷ (𝗋 ⊗ₘ 𝟙 R'))) ▷ braid R R') ⊗≫
            (((tensorRightSq Ψ𝖺 R').hom ▷ ((𝗒 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R'))) ▷ braid R R') ⊗≫
            (𝗏 ⊗ₘ 𝟙 R') ◁ (βin 𝗒).hom ⊗≫ (σ𝗏).hom ▷ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗒) ≫ (𝟙 R' ⊗ₘ 𝗋))) ⊗≫ 𝟙 _ := by
          simp only [sufInChiP, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (βin 𝗒𝗓).hom ⊗≫ 𝖡 ◁ ((𝟙 R' ⊗ₘ 𝖺) ◁ ((sufSplitL z g).hom ▷ (𝟙 R' ⊗ₘ 𝗋))) ⊗≫
            𝖡 ◁ ((tensorLeftSq R' Ψ𝖺).hom ▷ ((𝟙 R' ⊗ₘ 𝗒) ≫ (𝟙 R' ⊗ₘ 𝗋))) ⊗≫ 𝟙 _ := C
      _ = _ := by
          simp only [sufInChiQ₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
  have e : (sufInChiQ z g).hom = (sufInChiQ₀ z g).hom ≫ (α_ 𝖡 (𝟙 R' ⊗ₘ 𝗏) (𝖦 𝗒)).inv ≫ (σ𝗏).inv ▷ (𝖦 𝗒) ≫
      (α_ (𝗏 ⊗ₘ 𝟙 R') 𝖡 (𝖦 𝗒)).hom := by
    simp only [sufInChiQ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [e, ← Category.assoc, ← key]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The route of the passenger in the word of (k14). -/
def sufInRoute₁₄ : 𝖠₁ ≫ (((𝖥 𝗒𝗓) ≫ braid R R') ≫ u) ≅ 𝖡𝗓 ≫ (𝖠₁ ≫ (((𝖥 𝗒) ≫ braid R R') ≫ u)) :=
  passCross 𝖠₁ 𝗒₁ (whiskerRightIso (sufInChiP z g) u ≪≫ α_ _ _ _)

/-- The same route in the bracketing of the tail word of (k14). -/
def sufInTail₁₄ :
    𝖠₁ ≫ (((𝖺 ⊗ₘ 𝟙 R') ≫ (𝗒𝗓 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R') ≫ braid R R') ≫ u) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ (((𝖺 ⊗ₘ 𝟙 R') ≫ (𝗒 ⊗ₘ 𝟙 R') ≫ (𝗋 ⊗ₘ 𝟙 R') ≫ braid R R') ≫ u)) :=
  Iso.refl _ ≪⊗≫ sufInRoute₁₄ z u g ≪⊗≫ Iso.refl _

/-- The route in the word of (k15), from the cell's own crossing. -/
def sufInRoute₁₅A : 𝖠₁ ≫ ((𝖡 ≫ (𝖦 𝗒𝗓)) ≫ u) ≅ 𝖡𝗓 ≫ (𝖠₁ ≫ ((𝖡 ≫ (𝖦 𝗒)) ≫ u)) :=
  passCross 𝖠₁ 𝗒₁ (whiskerRightIso (sufInChiQ z g) u ≪≫ α_ _ _ _)

/-- **(k14) with the passenger of the inner sink.** -/
theorem sufInSq₁₄ :
    (sufInRoute₁₄ z u g).hom ≫ 𝖡𝗓 ◁ (𝖠₁ ◁ ((βin 𝗒).hom ▷ u)) = 𝖠₁ ◁ ((βin 𝗒𝗓).hom ▷ u) ≫ (sufInRoute₁₅A z u g).hom :=
  passCross_whisker 𝖠₁ 𝗒₁ _ _ _ _ (routeWhisker_cell (sufInChiP z g) (sufInChiQ z g) _ _ (sufInNat₁₄ z g) u)

/-! ### (k15): the pentagon -/

/-- The passenger leaves the sink letter `U ⊗ (U_R ⊗ g_z)`: the part of the route common to the words of (k15) and (k16). -/
def sufInRho₂ :
    (𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u) ≅ (𝟙 R' ⊗ₘ 𝗐) ≫ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)) :=
  whiskerRightIso (sufSplitL z g) ((𝟙 R' ⊗ₘ 𝗋) ≫ u) ≪≫ α_ _ _ _

/-- The route in the word of (k15), letter by letter. -/
def sufInRoute₁₅B :
    𝖠₁ ≫ (𝖡 ≫ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ (𝖡 ≫ ((𝟙 R' ⊗ₘ 𝖺) ≫ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) :=
  passCross 𝖠₁ 𝗒₁ (passCross 𝖡 (σ𝗏).symm (passCross (𝟙 R' ⊗ₘ 𝖺) (tensorLeftSq R' Ψ𝖺) (sufInRho₂ z u g)))

/-- The two routes in the word of (k15) agree. -/
theorem sufInRoute₁₅A_hom : (sufInRoute₁₅A z u g).hom = 𝟙 _ ⊗≫ (sufInRoute₁₅B z u g).hom ⊗≫ 𝟙 _ := by
  simp only [sufInRoute₁₅A, sufInRoute₁₅B, sufInRho₂, sufInChiQ, sufInChiQ₀, passCross, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The route in the word of (k16), the four letters of the pentagon's target crossed by `pentTgt₄Iso`. -/
def sufInRoute₁₆B :
    𝖠₁ ≫ (𝖡 ≫ ((assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ 𝖠₅) ≫
        ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) ≅
      𝖡𝗓 ≫ (𝖠₁ ≫ (𝖡 ≫ ((assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ 𝖠₅) ≫
        ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) :=
  passCross 𝖠₁ 𝗒₁ (passCross 𝖡 (σ𝗏).symm (passCross _ (pentTgt₄Iso R' R S' z).symm (sufInRho₂ z u g)))

/-- The pentagon cell is natural for the passenger of the inner sink: the landed `pentagonInvPair_natural₄`. -/
theorem sufInNat₁₅ :
    (tensorLeftSq R' Ψ𝖺).hom ≫ (𝟙 R' ⊗ₘ 𝗏) ◁ (pentagonInvPair R' R S' S).hom =
      (pentagonInvPair R' R S' S).hom ▷ (𝟙 R' ⊗ₘ 𝗐) ≫ (pentTgt₄Iso R' R S' z).symm.hom := by
  have h := pentagonInvPair_natural₄ R' R S' z
  have e : pentSrc₄ R' R S' z = (tensorLeftSq R' Ψ𝖺).inv := by
    simp only [pentSrc₄, tensorLeftSq, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  rw [e] at h
  rw [Iso.symm_hom, ← cancel_mono (pentTgt₄Iso R' R S' z).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ ≫ _ ≫ pentTgt₄ R' R S' z = _
  rw [h, Iso.hom_inv_id_assoc]

/-- **(k15) with the passenger of the inner sink.** -/
theorem sufInSq₁₅ :
    (sufInRoute₁₅B z u g).hom ≫
        𝖡𝗓 ◁ (𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) =
      𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) ≫
        (sufInRoute₁₆B z u g).hom :=
  passCross_whisker 𝖠₁ 𝗒₁ _ _ _ _
    (passCross_whisker 𝖡 (σ𝗏).symm _ _ _ _
      (passCross_cell (pentagonInvPair R' R S' S) _ _ (sufInNat₁₅ z) (sufInRho₂ z u g)))

/-! ### (k16)–(k20): the evaluation and the unitors -/

/-- The five cells of `strandShiftSecond`, named. -/
theorem strandShiftSecond_symm_eq_paste :
    (strandShiftSecond R R' S S' S z).symm =
      squarePaste 𝗒₁ (squarePaste (σ𝗏).symm (squarePaste 𝗑₃ (squarePaste 𝗑₄ 𝗑₅))) := by
  have h : strandShiftSecond R R' S S' S z =
      (squarePaste 𝗒₁ (squarePaste (σ𝗏).symm (squarePaste 𝗑₃ (squarePaste 𝗑₄ 𝗑₅)))).symm := by
    apply Iso.ext
    simp only [strandShiftSecond, squarePaste, k8Gen, assocInvNatLast, k16Gen, bicategoricalIsoComp, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory
  rw [h, Iso.symm_symm_eq]

/-- The four cells of `pentTgt₄Iso`, as a pasting. -/
theorem pentTgt₄Iso_symm_eq_paste :
    (pentTgt₄Iso R' R S' z).symm = squarePaste 𝗑₃ (squarePaste 𝗑₄ (squarePaste 𝗑₅ 𝖼₃)) := by
  apply Iso.ext
  simp only [pentTgt₄Iso, ← blockInterchange_symm_eq_interchanger_weak, compNat, squarePaste, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- The passenger through the three letters of the evaluation word: the crossing of `evalGen_comp_slot`. -/
def sufInRho₃ :
    𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)) ≅ 𝖤𝗓 ≫ (𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))) :=
  passCross 𝖠₅ 𝖼₃ (sufInRho₂ z u g)

/-- The route in the word of (k16), the cyclic shift crossed by `strandShiftSecond`. -/
def sufInRoute₁₆C :
    𝖯 ≫ (𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))) ≅ 𝖡𝗓 ≫ (𝖯 ≫ (𝖠₅ ≫ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) :=
  passCross 𝖯 (strandShiftSecond R R' S S' S z).symm (sufInRho₃ z u g)

/-- The two routes in the word of (k16) agree. -/
theorem sufInRoute₁₆B_hom : (sufInRoute₁₆B z u g).hom = 𝟙 _ ⊗≫ (sufInRoute₁₆C z u g).hom ⊗≫ 𝟙 _ := by
  simp only [sufInRoute₁₆B, sufInRoute₁₆C, sufInRho₃]
  rw [strandShiftSecond_symm_eq_paste, pentTgt₄Iso_symm_eq_paste]
  simp only [passCross, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The passenger leaves the pair of sinks `u ⊗ g_z` (before the right unitor). -/
def sufInChi₂₀ : (u ⊗ₘ (ζ ≫ g)) ≫ runit (unitObj B) ≅ 𝖤𝗓 ≫ ((u ⊗ₘ g) ≫ runit (unitObj B)) :=
  whiskerRightIso (tensorIdCompLeft u ζ g).symm (runit (unitObj B)) ≪≫ α_ _ _ _

/-- The passenger leaves the pair of sinks `u ⊗ g_z` (before the left unitor: the necklace). -/
def sufInChi₂₁ : (u ⊗ₘ (ζ ≫ g)) ≫ lunit (unitObj B) ≅ 𝖤𝗓 ≫ ((u ⊗ₘ g) ≫ lunit (unitObj B)) :=
  whiskerRightIso (tensorIdCompLeft u ζ g).symm (lunit (unitObj B)) ≪≫ α_ _ _ _

/-- The route in the word of (k20). -/
def sufInRoute₂₀ : 𝖯 ≫ ((u ⊗ₘ (ζ ≫ g)) ≫ runit (unitObj B)) ≅ 𝖡𝗓 ≫ (𝖯 ≫ ((u ⊗ₘ g) ≫ runit (unitObj B))) :=
  passCross 𝖯 (strandShiftSecond R R' S S' S z).symm (sufInChi₂₀ z u g)

/-- The route in the necklace: the first two factors of `neckPassSnkIn`. -/
def sufInRoute₂₁ : 𝖯 ≫ ((u ⊗ₘ (ζ ≫ g)) ≫ lunit (unitObj B)) ≅ 𝖡𝗓 ≫ (𝖯 ≫ ((u ⊗ₘ g) ≫ lunit (unitObj B))) :=
  passCross 𝖯 (strandShiftSecond R R' S S' S z).symm (sufInChi₂₁ z u g)

/-- The evaluation cell is natural for the passenger in its slot: the landed `evalGen_comp_slot`, the merge moved to the other side. -/
theorem sufInNat₁₆ :
    (sufInRho₃ z u g).hom ≫ 𝖤𝗓 ◁ evalGen u g = evalGen u (ζ ≫ g) ≫ (sufInChi₂₀ z u g).hom := by
  have h : (sufInRho₃ z u g).hom ≫ 𝖤𝗓 ◁ evalGen u g ≫ (α_ _ _ _).inv ≫ (tensorIdCompLeft u ζ g).hom ▷ runit (unitObj B) =
      evalGen u (ζ ≫ g) := by
    rw [evalGen_comp_slot]
    simp only [sufInRho₃, sufInRho₂, sufSplitL, passCross, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  rw [← h]
  simp only [sufInChi₂₀, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **(k16)–(k19) with the passenger of the inner sink.** -/
theorem sufInSq₁₆ :
    (sufInRoute₁₆C z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ evalGen u g) = 𝖯 ◁ evalGen u (ζ ≫ g) ≫ (sufInRoute₂₀ z u g).hom :=
  passCross_whisker 𝖯 (strandShiftSecond R R' S S' S z).symm _ _ _ _ (sufInNat₁₆ z u g)

/-- The unitors (k20) pass the split of the pair of sinks: an interchange. -/
theorem sufInNat₂₀ :
    (sufInChi₂₀ z u g).hom ≫ 𝖤𝗓 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv) =
      (u ⊗ₘ (ζ ≫ g)) ◁ unitorsAgreeIso.inv ≫ (sufInChi₂₁ z u g).hom := by
  simp only [sufInChi₂₀, sufInChi₂₁, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((tensorIdCompLeft u ζ g).inv ▷ runit (unitObj B) ≫ (𝖤𝗓 ≫ (u ⊗ₘ g)) ◁ unitorsAgreeIso.inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((u ⊗ₘ (ζ ≫ g)) ◁ unitorsAgreeIso.inv ≫ (tensorIdCompLeft u ζ g).inv ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **(k20) with the passenger of the inner sink.** -/
theorem sufInSq₂₀ :
    (sufInRoute₂₀ z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) =
      𝖯 ◁ ((u ⊗ₘ (ζ ≫ g)) ◁ unitorsAgreeIso.inv) ≫ (sufInRoute₂₁ z u g).hom :=
  passCross_whisker 𝖯 (strandShiftSecond R R' S S' S z).symm _ _ _ _ (sufInNat₂₀ z u g)

/-! ### The suffix cell is natural for the passenger of the inner sink -/

/-- **The suffix of `κ` with the passenger in the inner sink.** -/
theorem suffix_pass_in :
    (sufInTail₁₄ z u g).hom ≫ 𝖡𝗓 ◁ kappaSuffixHom u g = kappaSuffixHom u (ζ ≫ g) ≫ (sufInRoute₂₁ z u g).hom := by
  simp only [kappaSuffixHom, sufInTail₁₄, braidPassCell_hom_paste, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  calc _ = 𝟙 _ ⊗≫ ((sufInRoute₁₄ z u g).hom ≫ 𝖡𝗓 ◁ (𝖠₁ ◁ ((βin 𝗒).hom ▷ u))) ⊗≫
          𝖡𝗓 ◁ (𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u))))) ⊗≫
          𝖡𝗓 ◁ (𝖯 ◁ evalGen u g) ⊗≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ 𝖠₁ ◁ ((βin 𝗒𝗓).hom ▷ u) ⊗≫
          ((sufInRoute₁₅B z u g).hom ≫
            𝖡𝗓 ◁ (𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗒) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))))) ⊗≫
          𝖡𝗓 ◁ (𝖯 ◁ evalGen u g) ⊗≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        rw [sufInSq₁₄, sufInRoute₁₅A_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ 𝖠₁ ◁ ((βin 𝗒𝗓).hom ▷ u) ⊗≫
          𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) ⊗≫
          ((sufInRoute₁₆C z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ evalGen u g)) ⊗≫
          𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        rw [sufInSq₁₅, sufInRoute₁₆B_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ 𝖠₁ ◁ ((βin 𝗒𝗓).hom ▷ u) ⊗≫
          𝖠₁ ◁ (𝖡 ◁ ((pentagonInvPair R' R S' S).hom ▷ ((𝟙 R' ⊗ₘ 𝗒𝗓) ≫ ((𝟙 R' ⊗ₘ 𝗋) ≫ u)))) ⊗≫
          𝖯 ◁ evalGen u (ζ ≫ g) ⊗≫
          ((sufInRoute₂₀ z u g).hom ≫ 𝖡𝗓 ◁ (𝖯 ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv))) ⊗≫ 𝟙 _ := by
        rw [sufInSq₁₆]
        bicategory
    _ = _ := by
        rw [sufInSq₂₀]
        bicategory

end Cattrace.Passenger
