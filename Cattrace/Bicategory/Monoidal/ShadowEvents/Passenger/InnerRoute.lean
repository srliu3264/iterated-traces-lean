import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SuffixIn
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompRightInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.BraidPass
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells

/-!
# The route of the inner sink passenger through the steps (k2)–(k13) of `κ`

Eight theorems and fourteen cells, proved, no `sorry` (typed and proved by SHEAF G4 hand PK, 2026-12-02). `κ` is
`kappaLower dR dS M N`, the first factor of the raw lower rearrangement `Γ = κ ; σ ; κ⁻¹` of the shadow (`gammaLower`; raw event
data `dR : ShadowEvents R`, `dS : ShadowEvents S`, boxes `M : R ⟶ S`, `N : S ⟶ R`), and (k1)–(k20) are its twenty cells in the
order of its tails `kappaTail_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); `kappaStep_j` is
the j-th of them as a step (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`). The INNER SINK PASSENGER is a 1-cell
`z : S ⟶ S` in the sink `(U_{S'} ⊗ z) ⊙ E'_S` of the second datum (`dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)`); it travels through
the word to the box `M`, which it joins (`M ≫ z`). The box `M` is on the LEFT of the sink letter `(U_S ⊗ g_z) ⊗ U_{R'}`,
`g_z = (U_{S'} ⊗ z) ⊙ E'_S`.

* THE ROUTE. The passenger leaves the sink letter (`kpiSink`: `Passenger.sufSplitR` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SuffixIn`; `kpiSink_whisker`: a cell of the rest passes the split) and
  crosses, towards `M`: `a_{X,S',S} ⊗ U` by `kpiXa` (`tensorRightSq` of the landed `k16Gen X S' z`), `(C'_S ⊗ U_S) ⊗ U` by the
  landed `k3Gen C'_S z` inverted, `L•_S ⊗ U` by the landed `k2Gen z` inverted (`kpiRhoA`, `kpiRhoC`, `kpiRhoL`: the letters of the
  head of the zigzag `T_S`); after (k8) the letter `a•_{S⊗S',S,R'}` by the landed `k8Gen` (`kpiRho8`); after (k10) the box `N`,
  which then lies on the route, by the landed `k10Gen` inverted (`kpiXn`, `kpiXn'`) and by `blockInterchange` inverted
  (`kpiXn''`).
* THE MERGES `kpiMerge₂`, `kpiMerge₃`, `kpiMerge₄`, `kpiMerge₉`, `kpiMerge₁₄` join the passenger letter to the box letter
  (tensorators).
* THE COMPOSITION LEMMAS of the cells, in the shapes of the abstract squares: `k2_absorb_comp`, `k3_absorb_comp` (the landed
  `k2Gen_comp_hom`, `k3Gen_comp_hom` of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp`, in the shape of
  `Passenger.passTail_absorb`: the box moves towards the passenger); `k8_move_comp` (the landed `k8Gen_comp_hom`, same module, in
  the shape of `Passenger.passCore_move`); `k13_inner_comp` (the merge of the boxes with `N` on the route: from the landed
  `blockInterchange_comp_right`, `unitBlockMerge_natural_right`, `blockUnitMerge_tensorLeftComp_compTensorLeftId`).
* (k10) AT THE COMPOSITE SINK BLOCK: `k10Gen_inv_comp_block` (the cell at a composite block `u ⊙ v` is the pasting of the cells at
  `u` and at `v`: the landed `blockInterchange_comp_right_inv`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompRightInv`, carried into the slot by the landed
  `tensorRight_slot_pasting`, `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`), `k10_inner_comp`,
  `k10_route`.

**The class.** Typed over and bound to `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (z : S ⟶ S)

/-! ### The route -/

/-- The passenger leaves the sink letter `(U_X ⊗ g_z) ⊗ U_{R'}` (`X = S` before (k10), `X = R` after), in front of a rest. -/
def kpiSink (X : B) {Y : B} (rest : (X ⊗ unitObj B) ⊗ dR.dual ⟶ Y) :
    ((𝟙 X ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ rest ≅
      ((𝟙 X ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 X ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ rest) :=
  whiskerRightIso (Passenger.sufSplitR (R := X) (R' := dR.dual) z dS.ev) rest ≪≫ α_ _ _ _

/-- A cell of the rest passes the split of the sink letter: an interchange. -/
theorem kpiSink_whisker (X : B) {Y : B} {rest rest' : (X ⊗ unitObj B) ⊗ dR.dual ⟶ Y} (ω : rest ⟶ rest') :
    (kpiSink dR dS z X rest).hom ≫
        ((𝟙 X ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 X ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ω) =
      ((𝟙 X ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ◁ ω ≫ (kpiSink dR dS z X rest').hom := by
  simp only [kpiSink, Iso.trans_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.sufSplitR (R := X) (R' := dR.dual) z dS.ev).hom ▷ rest ≫
          (((𝟙 X ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 X ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁ ω) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((𝟙 X ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ◁ ω ≫
          (Passenger.sufSplitR (R := X) (R' := dR.dual) z dS.ev).hom ▷ rest') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- The passenger crosses `(a_{X,S',S} ⊗ U_{R'})`: `k16Gen X S' z` under `− ⊗ U_{R'}`. -/
def kpiXa (X : B) :
    (assoc X dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 X ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ≅
      ((𝟙 (X ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫ (assoc X dS.dual S ⊗ₘ 𝟙 dR.dual) :=
  Passenger.tensorRightSq (k16Gen X dS.dual z) dR.dual

/-- The route from the sink letter through `(a_{X,S',S} ⊗ U)`. -/
def kpiRhoA (X : B) {Y : B} (rest : (X ⊗ unitObj B) ⊗ dR.dual ⟶ Y) :
    (assoc X dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 X ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ rest) ≅
      ((𝟙 (X ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫
        ((assoc X dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 X ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ rest)) :=
  Passenger.passCross _ (kpiXa dR dS z X) (kpiSink dR dS z X rest)

/-- … and through `((C'_S ⊗ U_S) ⊗ U)`, by `k3Gen C'_S z` inverted. -/
def kpiRhoC {Y : B} (rest : (S ⊗ unitObj B) ⊗ dR.dual ⟶ Y) :
    ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ rest)) ≅
      ((𝟙 (unitObj B) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫
        (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ rest))) :=
  Passenger.passCross _ (k3Gen dS.coev z dR.dual).symm (kpiRhoA dR dS z S rest)

/-- … and through `(L•_S ⊗ U)`, by `k2Gen z` inverted: the passenger at the front of the zigzag. -/
def kpiRhoL {Y : B} (rest : (S ⊗ unitObj B) ⊗ dR.dual ⟶ Y) :
    (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ rest))) ≅
      (z ⊗ₘ 𝟙 dR.dual) ≫
        ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ rest)))) :=
  Passenger.passCross _ (k2Gen dR.dual z).symm (kpiRhoC dR dS z rest)

/-- After (k8): the route from the sink letter through `(a ⊗ U)` and `a•_{S⊗S',S,R'}` (`k8Gen`). -/
def kpiRho8 {Y : B} (rest : (S ⊗ unitObj B) ⊗ dR.dual ⟶ Y) :
    assocInv (S ⊗ dS.dual) S dR.dual ≫
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ rest)) ≅
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (S ⊗ dS.dual) S dR.dual ≫
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ rest))) :=
  Passenger.passCross _ (k8Gen (S ⊗ dS.dual) z dR.dual) (kpiRhoA dR dS z S rest)

variable (M : R ⟶ S) (N : S ⟶ R)

/-- After (k10) the box `N` lies on the route: the passenger crosses `((N ⊗ U_{S'⊗S}) ⊗ U)` by `k10Gen (U ⊗ z) N` inverted. -/
def kpiXn :
    ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ≅
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) :=
  (k10Gen (𝟙 dS.dual ⊗ₘ z) N dR.dual).symm

/-- After (k11): the passenger crosses `(((N ⊗ U_{S'}) ⊗ U_S) ⊗ U)` by `k10Gen z (N ⊗ U_{S'})` inverted. -/
def kpiXn' :
    (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≅
      ((𝟙 (S ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) :=
  (k10Gen z (N ⊗ₘ 𝟙 dS.dual) dR.dual).symm

/-- After (k12): the passenger crosses `((N ⊗ U_{S'}) ⊗ U_{S⊗R'})` by the interchange, inverted. -/
def kpiXn'' :
    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≅
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) :=
  (blockInterchange (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual)).symm

/-! ### The merges -/

/-- The passenger letter joins the box letter `(M ⊗ U_{R'})` (the word of (k2)). -/
def kpiMerge₂ : (M ⊗ₘ 𝟙 dR.dual) ≫ (z ⊗ₘ 𝟙 dR.dual) ≅ (M ≫ z) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp M z dR.dual

/-- The passenger letter joins the box letter `((U_I ⊗ M) ⊗ U_{R'})` (the word of (k3)). -/
def kpiMerge₃ :
    ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≅
      (𝟙 (unitObj B) ⊗ₘ (M ≫ z)) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp (𝟙 (unitObj B) ⊗ₘ M) (𝟙 (unitObj B) ⊗ₘ z) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp (unitObj B) M z) (Iso.refl (𝟙 dR.dual)))

/-- The passenger letter joins the box letter `((U_{S⊗S'} ⊗ M) ⊗ U_{R'})` (the words of (k4)–(k8)). -/
def kpiMerge₄ :
    ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≅
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ≫ z)) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp (𝟙 (S ⊗ dS.dual) ⊗ₘ M) (𝟙 (S ⊗ dS.dual) ⊗ₘ z) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp (S ⊗ dS.dual) M z) (Iso.refl (𝟙 dR.dual)))

/-- The passenger letter joins the box letter `(U_{S⊗S'} ⊗ (M ⊗ U_{R'}))` (the words of (k9)–(k13)). -/
def kpiMerge₉ :
    (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≅
      𝟙 (S ⊗ dS.dual) ⊗ₘ ((M ≫ z) ⊗ₘ 𝟙 dR.dual) :=
  tensorLeftComp (S ⊗ dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (S ⊗ dS.dual))) (tensorRightComp M z dR.dual))

/-- The passenger letter joins the box letter `((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'}))` of the necklace: the box merge of `neckPassSnkIn`. -/
def kpiMerge₁₄ :
    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≅
      (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ≫ z) ⊗ₘ 𝟙 dR.dual) :=
  compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))

/-! ### The landed composition lemmas, in the shapes of the abstract squares -/

/-- (k2) at the box with its passenger: `k2Gen_comp_hom`. -/
theorem k2_absorb_comp :
    (k2 dR (M ≫ z)).hom =
      (kpiMerge₂ dR z M).inv ▷ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ (k2Gen dR.dual z).hom ≫
        (α_ _ _ _).inv ≫ (k2 dR M).hom ▷ ((𝟙 (unitObj B) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (kpiMerge₃ dR z M).hom := by
  have h := k2Gen_comp_hom dR.dual M z
  simp only [kpiMerge₂, kpiMerge₃, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

/-- (k3) at the box with its passenger: `k3Gen_comp_hom`. -/
theorem k3_absorb_comp :
    (k3 dR dS (M ≫ z)).hom =
      (kpiMerge₃ dR z M).inv ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ (k3Gen dS.coev z dR.dual).hom ≫ (α_ _ _ _).inv ≫
        (k3 dR dS M).hom ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (kpiMerge₄ dR dS z M).hom := by
  have h := k3Gen_comp_hom dS.coev M z dR.dual
  simp only [kpiMerge₃, kpiMerge₄, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  exact h

/-- (k8) at the box with its passenger: `k8Gen_comp_hom`. -/
theorem k8_move_comp :
    (k8 dR dS (M ≫ z)).hom =
      assocInv (S ⊗ dS.dual) R dR.dual ◁ (kpiMerge₄ dR dS z M).inv ≫ (α_ _ _ _).inv ≫
        (k8 dR dS M).hom ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (k8Gen (S ⊗ dS.dual) z dR.dual).hom ≫ (α_ _ _ _).inv ≫
        (kpiMerge₉ dR dS z M).hom ▷ assocInv (S ⊗ dS.dual) S dR.dual := by
  have h := k8Gen_comp_hom (S ⊗ dS.dual) M z dR.dual
  simp only [kpiMerge₄, kpiMerge₉, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  exact h

/-- (k13) at the box with its passenger, the box `N` on the route: `unitBlockMerge (N ⊗ U) ((M ⊙ z) ⊗ U)` after the passenger has crossed
`(N ⊗ U) ⊗ U` (the interchange) and joined `M`, is `unitBlockMerge (N ⊗ U) (M ⊗ U)` followed by the box merge of the necklace. From the landed
`blockInterchange_comp_right`, `unitBlockMerge_natural_right`, `blockUnitMerge_tensorLeftComp_compTensorLeftId` and `blockInterchange = unitBlockMerge ; blockUnitMerge⁻¹`. -/
theorem k13_inner_comp :
    (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (kpiXn'' dR dS z N).hom ≫ (α_ _ _ _).inv ≫
        (kpiMerge₉ dR dS z M).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) ((M ≫ z) ⊗ₘ 𝟙 dR.dual)).hom =
      (α_ _ _ _).inv ≫ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≫
        (kpiMerge₁₄ dR dS z M N).hom := by
  have hbI : ∀ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y'),
      (unitBlockMerge f g).hom = (blockInterchange f g).hom ≫ (blockUnitMerge f g).hom := by
    intro X X' Y Y' f g
    simp [blockInterchange]
  have hc := Cattrace.MonoidalBicategory.blockInterchange_comp_right (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual)
  have hn := unitBlockMerge_natural_right (N ⊗ₘ 𝟙 dS.dual) (tensorRightComp M z dR.dual).hom
  have hl := blockUnitMerge_tensorLeftComp_compTensorLeftId (f := N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual)
  simp only [kpiXn'', kpiMerge₉, kpiMerge₁₄, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn, hbI (N ⊗ₘ 𝟙 dS.dual) ((M ⊗ₘ 𝟙 dR.dual) ≫ (z ⊗ₘ 𝟙 dR.dual)), hc, ← hl, hbI (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)]
  simp only [Category.assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- **`k10Gen` at a composite BLOCK** (the interchange of a box `f` with the block `u ⊙ v`, under `− ⊗ U_W`), inverse form: the pasting of the cells at
`u` and at `v` between the split of `(U_Y ⊗ (u ⊙ v)) ⊗ U_W` and the merge of `(U_X ⊗ (u ⊙ v)) ⊗ U_W`. The landed
`blockInterchange_comp_right_inv` carried into the slot by `tensorRight_slot_pasting`. -/
theorem k10Gen_inv_comp_block {V V₁ V' X Y : B} (u : V ⟶ V₁) (v : V₁ ⟶ V') (f : X ⟶ Y) (W : B) :
    (k10Gen (u ≫ v) f W).inv =
      ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁
          ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp Y u v).symm (Iso.refl (𝟙 W))) ≪≫
            (tensorRightComp (𝟙 Y ⊗ₘ u) (𝟙 Y ⊗ₘ v) W).symm).hom ≫ (α_ _ _ _).inv ≫
        (k10Gen u f W).inv ▷ ((𝟙 Y ⊗ₘ v) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ u) ⊗ₘ 𝟙 W) ◁ (k10Gen v f W).inv ≫ (α_ _ _ _).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp X u v).symm (Iso.refl (𝟙 W))) ≪≫
            (tensorRightComp (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) W).symm).inv ▷ ((f ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W) := by
  have P := tensorRight_slot_pasting (f ⊗ₘ 𝟙 V) (f ⊗ₘ 𝟙 V₁) (f ⊗ₘ 𝟙 V') (𝟙 Y ⊗ₘ u) (𝟙 Y ⊗ₘ v) (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v)
    (tensorLeftComp Y u v).inv (tensorLeftComp X u v).hom (blockInterchange f u).inv (blockInterchange f v).inv W
  rw [← Cattrace.MonoidalBicategory.blockInterchange_comp_right_inv] at P
  simp only [k10Gen, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  simpa only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] using P

/-- **(k10) at the sink block with its passenger**: the split of the sink letter before the cell, then (k10) at `E'_S`, is (k10) at
`g_z`, the split of the sink letter after the cell, and the passenger through the box `N` (`kpiXn`). From `k10Gen_inv_comp_block`. -/
theorem k10_inner_comp :
    (Passenger.sufSplitR (R := S) (R' := dR.dual) z dS.ev).hom ▷ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ◁ (k10 dR dS N).hom =
      (k10 dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) N).hom ≫
        ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.sufSplitR (R := R) (R' := dR.dual) z dS.ev).hom ≫ (α_ _ _ _).inv ≫
        (kpiXn dR dS z N).hom ▷ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom := by
  have K : (k10Gen ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) N dR.dual).inv =
      ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.sufSplitR (R := R) (R' := dR.dual) z dS.ev).hom ≫ (α_ _ _ _).inv ≫
        (k10Gen (𝟙 dS.dual ⊗ₘ z) N dR.dual).inv ▷ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ◁ (k10Gen dS.ev N dR.dual).inv ≫ (α_ _ _ _).inv ≫
        (Passenger.sufSplitR (R := S) (R' := dR.dual) z dS.ev).inv ▷ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) :=
    k10Gen_inv_comp_block (𝟙 dS.dual ⊗ₘ z) dS.ev N dR.dual
  show (Passenger.sufSplitR (R := S) (R' := dR.dual) z dS.ev).hom ▷ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom ≫
        ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ◁ (k10Gen dS.ev N dR.dual).hom =
      (k10Gen ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) N dR.dual).hom ≫
        ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.sufSplitR (R := R) (R' := dR.dual) z dS.ev).hom ≫ (α_ _ _ _).inv ≫
        (k10Gen (𝟙 dS.dual ⊗ₘ z) N dR.dual).inv ▷ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom
  rw [← cancel_epi (k10Gen ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) N dR.dual).inv, Iso.inv_hom_id_assoc, K]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- (k10) with the passenger, whiskered by the rest: the route before the cell (split of the sink letter) against the route after it
(split, then through the box `N`). -/
theorem k10_route {Y : B} (rest : (R ⊗ unitObj B) ⊗ dR.dual ⟶ Y) :
    (kpiSink dR dS z S (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ rest)).hom ≫
        ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ◁ ((α_ _ _ _).inv ≫ (k10 dR dS N).hom ▷ rest ≫ (α_ _ _ _).hom) =
      ((α_ _ _ _).inv ≫ (k10 dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) N).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (Passenger.passCross ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (kpiXn dR dS z N) (kpiSink dR dS z R rest)).hom := by
  have h := k10_inner_comp dR dS z N
  simp only [kpiSink, Passenger.passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.sufSplitR (R := S) (R' := dR.dual) z dS.ev).hom ▷ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫
            (α_ _ _ _).hom ≫ ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ◁ (k10 dR dS N).hom) ▷ rest ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [h]
        bicategory

end Cattrace.ShadowEvents
