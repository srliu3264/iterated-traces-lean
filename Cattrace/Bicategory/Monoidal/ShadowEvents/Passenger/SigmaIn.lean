import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The swap `σ` with the passenger in the sink of the SECOND datum: `SigmaPassSnkInOut`, proved

Two cells and three theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PS,
successor of hand PK, 2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_sigma.py`). Two
data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : S ⟶ S`.

`sigmaPassSnkInOut : SigmaPassSnkInOut dR dS M N z`, the proposition stated in
`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`:
`sigmaLower dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N ≪≫ neckPassSnkOut dS dR z N M =
  neckPassSnkIn dR dS z M N ≪≫ sigmaLower dR dS (M ≫ z) N`.
In words: the swap `σ` of the two data (`sigmaLower`) carries one necklace passenger isomorphism to the other. The passenger `z` sits in
the sink of the SECOND datum (`withSink`) and joins the box `M`.

The four cells of `σ`, each against the passenger:
* (s1) acts before the boxes: an exchange;
* (s2), `b⁻¹` at the pair of boxes, moves the boxes to the left of the braiding, which becomes a letter of the passenger's route, and
  exchanges the merges: `sgi_s2_comp` (`b⁻¹` at the composite box `M ≫ z` is the pasting of `b⁻¹` at the boxes and at the passenger
  letter, the merges exchanged: `braidNat_inv_comp_first`), then `Passenger.passCore_move`;
* (s3), the cyclic-shift braid `Θ` (`cyclicShiftBraid`), acts on two letters of the route (`b ⊙ P_{R,S}` becomes `P_{S,R} ⊙ b`):
  `Passenger.passCross_cell` under `Passenger.passTail_cell`, at the naturality of `Θ` for the passenger (`cyclicShiftBraid_passNat_second`);
* (s4), `b⁻¹` at the pair of sinks, at the composite sink: `sgi_s4_pass` (its composition, `braidNat_inv_tensorIdCompRight`, and one exchange
  with the unit–braiding cell); the cells `sgiSinkIn`, `sgiSinkOut` take the passenger out of the sink factor in front of `L_I`,
  before and after `σ`.

The three generic facts `braidNat_inv_comp_first`, `cyclicShiftBraid_passNat_second`, `braidNat_inv_tensorIdCompRight` are in
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaCells`;
`Passenger.passCore_move` is in `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore`, `Passenger.passCross_cell` and `Passenger.passTail_cell` in
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross`. The only syllepsis is `Θ`'s, the same component on both sides.

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

variable (z : S ⟶ S)

/-- The sink factor of the necklace gives up the passenger, in front of `L_I` (before `σ`). -/
def sgiSinkIn : (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B) ≅ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) :=
  whiskerRightIso (tensorIdCompLeft dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).symm (lunit (unitObj B)) ≪≫ α_ _ _ _

/-- The sink factor of the swapped necklace gives up the passenger, in front of `L_I` (after `σ`). -/
def sgiSinkOut : (((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) ⊗ₘ dR.ev) ≫ lunit (unitObj B) ≅ ((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ ((dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B)) :=
  whiskerRightIso (tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).symm (lunit (unitObj B)) ≪≫ α_ _ _ _

/-- **(s4) with the passenger**: the passenger out of the sink factor and through the braiding, then (s4), is (s4) at the sink with
the passenger, then the passenger out of the swapped sink factor. -/
theorem sgi_s4_pass :
    (Passenger.passCross (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (sgiSinkIn dR dS z)).hom ≫ ((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ◁ (s4 dR dS).hom =
      (s4 dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev))).hom ≫ (sgiSinkOut dR dS z).hom := by
  have hc := braidNat_inv_tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev
  show (Passenger.passCross (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (sgiSinkIn dR dS z)).hom ≫ ((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ◁ ((α_ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (dR.ev ⊗ₘ dS.ev) (lunit (unitObj B))).symm ≪≫ whiskerRightIso (braidNat dS.ev dR.ev).symm (lunit (unitObj B)) ≪≫ α_ (dS.ev ⊗ₘ dR.ev) (braid (unitObj B) (unitObj B)) (lunit (unitObj B)) ≪≫ whiskerLeftIso (dS.ev ⊗ₘ dR.ev) braidUnitLunitIso).hom =
      ((α_ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) (lunit (unitObj B))).symm ≪≫ whiskerRightIso (braidNat ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) dR.ev).symm (lunit (unitObj B)) ≪≫ α_ (((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) ⊗ₘ dR.ev) (braid (unitObj B) (unitObj B)) (lunit (unitObj B)) ≪≫ whiskerLeftIso (((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) ⊗ₘ dR.ev) braidUnitLunitIso).hom ≫ (sgiSinkOut dR dS z).hom
  simp only [sgiSinkIn, sgiSinkOut, Passenger.passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hc]
  calc _ = 𝟙 _ ⊗≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).inv ▷ (lunit (unitObj B))) ⊗≫ (braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).inv ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ ((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ◁ ((braidNat dS.ev dR.ev).inv ▷ (lunit (unitObj B))) ⊗≫ ((((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ (dS.ev ⊗ₘ dR.ev)) ◁ braidUnitLunitIso.hom ≫ ((tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).hom ≫ (tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).inv) ▷ (lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).inv ▷ (lunit (unitObj B))) ⊗≫ (braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).inv ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ ((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ◁ ((braidNat dS.ev dR.ev).inv ▷ (lunit (unitObj B))) ⊗≫ ((((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ (dS.ev ⊗ₘ dR.ev)) ◁ braidUnitLunitIso.hom ≫ (tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).hom ▷ (lunit (unitObj B))) ⊗≫ (tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).inv ▷ (lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).inv ▷ (lunit (unitObj B))) ⊗≫ (braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).inv ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ ((𝟙 dS.dual ⊗ₘ z) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ◁ ((braidNat dS.ev dR.ev).inv ▷ (lunit (unitObj B))) ⊗≫ ((tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).hom ▷ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≫ (((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) ⊗ₘ dR.ev) ◁ braidUnitLunitIso.hom) ⊗≫ (tensorIdCompRight dR.ev (𝟙 dS.dual ⊗ₘ z) dS.ev).inv ▷ (lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

variable (M : R ⟶ S) (N : S ⟶ R)

/-- **(s2) at the box with its passenger**: `b⁻¹` at the composite box is the pasting of `b⁻¹` at the boxes and at the passenger letter,
the merges exchanged. -/
theorem sgi_s2_comp :
    (s2 dR dS (M ≫ z) N).hom =
      (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ◁ (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))).inv ≫ (α_ _ _ _).inv ≫ (s2 dR dS M N).hom ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ≫ (α_ _ _ _).hom ≫
        ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm).hom ≫ (α_ _ _ _).inv ≫ (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))).hom ▷ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) :=
  braidNat_inv_comp_first (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) (tensorRightComp M z dR.dual)

set_option linter.unusedSimpArgs false

/-- **`σ` carries one necklace passenger iso to the other** (`SigmaPassSnkInOut` of the frame). -/
theorem sigmaPassSnkInOut : SigmaPassSnkInOut dR dS M N z := by
  unfold SigmaPassSnkInOut
  apply Iso.ext
  have h₂ : (dR.coev ⊗ₘ dS.coev) ◁ (Passenger.passCore (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))) (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z))).hom ≫ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS (M ≫ z) N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ 𝟙 (((dR.coev ⊗ₘ dS.coev) ≫ (((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) =
      (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ⊗≫ (Passenger.passCore (dR.coev ⊗ₘ dS.coev) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ((braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm) (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z)))).hom :=
    Passenger.passCore_move (dR.coev ⊗ₘ dS.coev) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (s2 dR dS M N) ((braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm) (s2 dR dS (M ≫ z) N) (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual))))
      (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z)) (sgi_s2_comp dR dS z M N)
  have h₃ : (Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) (squarePaste (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm (ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z))).hom ≫ (((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) =
      ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B))) ≫ (Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (squarePaste (ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm (braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (sgiSinkIn dR dS z))).hom :=
    Passenger.passTail_cell ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) _ _ _ _
      (Passenger.passCross_cell (cyclicShiftBraid R dR.dual S dS.dual) (squarePaste (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm (ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (squarePaste (ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm (braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (cyclicShiftBraid_passNat_second R dR.dual S dS.dual z) (sgiSinkIn dR dS z))
  have h₄ : (Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (cyclicShift S dS.dual R dR.dual) ((ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm) (Passenger.passCross (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (sgiSinkIn dR dS z)))).hom ≫ (((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom) =
      ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev))).hom) ≫ (Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (cyclicShift S dS.dual R dR.dual) ((ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm) (sgiSinkOut dR dS z))).hom :=
    Passenger.passTail_cell ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) _ _ _ _
      (Passenger.passCross_whisker (cyclicShift S dS.dual R dR.dual) ((ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm) _ _ _ _ (sgi_s4_pass dR dS z))
  show (Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ≪⊗≫
      whiskerRightIso (s1 dR dS) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (s2 dR dS M N) (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerRightIso (cyclicShiftBraid R dR.dual S dS.dual) ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (s4 dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)))))) ≪⊗≫
      Iso.refl (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) ⊗ₘ dR.ev) ≫ lunit (unitObj B))).hom ≫ (neckPassSnkOut dS dR z N M).hom =
    (neckPassSnkIn dR dS z M N).hom ≫ (sigmaLower dR dS (M ≫ z) N).hom
  simp only [neckPassSnkIn, neckPassSnkOut, sigmaLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  symm
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ◁ (Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))) (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z))).hom ≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ≫ z) ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS (M ≫ z) N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passTail, Passenger.passCore, Passenger.passCross, sgiSinkIn, sgiSinkOut, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ◁ (Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))) (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z))).hom) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS (M ≫ z) N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (Passenger.passCore (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (compTensorLeftId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp M z dR.dual))) (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z))).hom ≫ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS (M ≫ z) N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ 𝟙 (((dR.coev ⊗ₘ dS.coev) ≫ (((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passTail, Passenger.passCore, Passenger.passCross, sgiSinkIn, sgiSinkOut, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ⊗≫ (Passenger.passCore (dR.coev ⊗ₘ dS.coev) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ((braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm) (Passenger.passCross (cyclicShift R dR.dual S dS.dual) ((ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z)))).hom) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        rw [h₂]
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) (squarePaste (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dS.dual))).symm (ShadowDatum.strandShiftSecond R dR.dual S dS.dual S z).symm) (sgiSinkIn dR dS z))).hom ≫ (((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passTail, Passenger.passCore, Passenger.passCross, sgiSinkIn, sgiSinkOut, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B))) ≫ (Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (squarePaste (ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm (braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (sgiSinkIn dR dS z))).hom)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        rw [h₃]
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (cyclicShift S dS.dual R dR.dual) ((ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm) (Passenger.passCross (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((braidNat (𝟙 dS.dual ⊗ₘ z) (𝟙 (dR.dual ⊗ R))).symm) (sgiSinkIn dR dS z)))).hom ≫ (((M ≫ z) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passTail, Passenger.passCore, Passenger.passCross, sgiSinkIn, sgiSinkOut, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev))).hom) ≫ (Passenger.passTail ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (compTensorRightId (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp M z dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.passCross (cyclicShift S dS.dual R dR.dual) ((ShadowDatum.strandShiftFirst S dS.dual R dR.dual S z).symm) (sgiSinkOut dR dS z))).hom)) ⊗≫ 𝟙 _ := by
        rw [h₄]
    _ = _ := by
        simp only [Passenger.passTail, Passenger.passCore, Passenger.passCross, sgiSinkIn, sgiSinkOut, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom]
        bicategory

end Cattrace.ShadowEvents
