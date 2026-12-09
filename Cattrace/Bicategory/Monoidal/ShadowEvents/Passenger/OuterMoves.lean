import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# The OUTER sink passenger through the box-moving steps of `κ`

Six cells and five theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PK,
2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_moves.py`). Two data `dR : ShadowEvents R`,
`dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger
`z : R ⟶ R`.

(k9)–(k14) are the cells 9 to 14 of `κ` (`kappaLower`); `kappaStep_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`) is the
j-th cell whiskered,
followed by the re-bracketing to the source word of the next tail. `kpoPass_j dR dS z M N` (j = 9, …, 14) is the passenger
isomorphism on the source word of the tail that begins with (k_j): the word with `z` in the sink `(U_{R'} ⊗ z) ⊙ E'_R` of the first
datum is the word with `z` joined to the box `N` — `Passenger.passCore` of the crossing `kpoCross_j` and the merge `kpoMerge_j`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute`), whiskered into the word; for j = 14 the crossing is the route `kpoTail₁₄`.

The passenger squares of the steps (k9)–(k13):
`kpo_sq_j : (kpoPass_j dR dS z M N).hom ≫ (kappaStep_j dR dS M (N ≫ z)).hom =
  (kappaStep_j (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass_{j+1} dR dS z M N).hom`
(`kpo_sq₉`, …, `kpo_sq₁₃`) — each is `Passenger.passCore_move` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore`) at the composition
lemma of its cell,
`k9_pass_comp`, …, `k13_pass_comp` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute`).

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

variable (z : R ⟶ R) (M : R ⟶ S) (N : S ⟶ R)

/-- The passenger iso of the outer sink on the source word of the tail (k9). -/
def kpoPass₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ z) ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (Passenger.passCore (runit S ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual) (kpoMerge₉ dR z N) (kpoCross₉ dR z)))))))

/-- The passenger iso of the outer sink on the source word of the tail (k10). -/
def kpoPass₁₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (Passenger.passCore ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₀ dR z N) (kpoCross₁₀ dR z))))))

/-- The passenger iso of the outer sink on the source word of the tail (k11). -/
def kpoPass₁₁ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (Passenger.passCore (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₁ dR dS z N) (kpoCross₁₁ dR dS z)))))

/-- The passenger iso of the outer sink on the source word of the tail (k12). -/
def kpoPass₁₂ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ ((((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Passenger.passCore (assocInv (S ⊗ dS.dual) S dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₂ dR dS z N) (kpoCross₁₂ dR dS z))))

/-- The passenger iso of the outer sink on the source word of the tail (k13). -/
def kpoPass₁₃ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (Passenger.passCore (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (kpoMerge₁₃ dR dS z N) (kpoCross₁₃ dR dS z)))

/-- **The passenger square of the step (k9)**, outer sink: `Passenger.passCore_move` at `k9_pass_comp`. -/
theorem kpo_sq₉ :
    (kpoPass₉ dR dS z M N).hom ≫ (kappaStep₉ dR dS M (N ≫ z)).hom =
      (kappaStep₉ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₁₀ dR dS z M N).hom := by
  have h : ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.passCore (runit S ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual) (kpoMerge₉ dR z N) (kpoCross₉ dR z)).hom ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR (N ≫ z)).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) =
      ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ⊗≫ (Passenger.passCore ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₀ dR z N) (kpoCross₁₀ dR z)).hom :=
    Passenger.passCore_move ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (runit R ⊗ₘ 𝟙 dR.dual) (k9 dR N) (k9Gen z dR.dual)
      (k9 dR (N ≫ z)) (kpoMerge₉ dR z N) (kpoMerge₁₀ dR z N) (kpoCross₉ dR z) (k9_pass_comp dR z N)
  show (kpoPass₉ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k9 dR (N ≫ z)) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))).hom ≫
      (kpoPass₁₀ dR dS z M N).hom
  simp only [kpoPass₉, kpoPass₁₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.comp_id]
  calc _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.passCore (runit S ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual) (kpoMerge₉ dR z N) (kpoCross₉ dR z)).hom ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR (N ≫ z)).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))))) := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ⊗≫ (Passenger.passCore ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₀ dR z N) (kpoCross₁₀ dR z)).hom))))) := by
        rw [h]
    _ = _ := by
        bicategory

/-- **The passenger square of the step (k10)**, outer sink: `Passenger.passCore_move` at `k10_pass_comp`. -/
theorem kpo_sq₁₀ :
    (kpoPass₁₀ dR dS z M N).hom ≫ (kappaStep₁₀ dR dS M (N ≫ z)).hom =
      (kappaStep₁₀ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₁₁ dR dS z M N).hom := by
  have h : (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.passCore ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₀ dR z N) (kpoCross₁₀ dR z)).hom ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS (N ≫ z)).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) =
      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ⊗≫ (Passenger.passCore (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₁ dR dS z N) (kpoCross₁₁ dR dS z)).hom :=
    Passenger.passCore_move (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10 dR dS N) (k10Gen dS.ev z dR.dual)
      (k10 dR dS (N ≫ z)) (kpoMerge₁₀ dR z N) (kpoMerge₁₁ dR dS z N) (kpoCross₁₀ dR z) (k10_pass_comp dR dS z N)
  show (kpoPass₁₀ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k10 dR dS (N ≫ z)) ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k10 dR dS N) ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))).hom ≫
      (kpoPass₁₁ dR dS z M N).hom
  simp only [kpoPass₁₀, kpoPass₁₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.comp_id]
  calc _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (Passenger.passCore ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₀ dR z N) (kpoCross₁₀ dR z)).hom ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS (N ≫ z)).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ≫ z) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))))) := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ⊗≫ (Passenger.passCore (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₁ dR dS z N) (kpoCross₁₁ dR dS z)).hom)))) := by
        rw [h]
    _ = _ := by
        bicategory

/-- **The passenger square of the step (k11)**, outer sink: `Passenger.passCore_move` at `k11_pass_comp`. -/
theorem kpo_sq₁₁ :
    (kpoPass₁₁ dR dS z M N).hom ≫ (kappaStep₁₁ dR dS M (N ≫ z)).hom =
      (kappaStep₁₁ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₁₂ dR dS z M N).hom := by
  have h : (assocInv (S ⊗ dS.dual) S dR.dual) ◁ (Passenger.passCore (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₁ dR dS z N) (kpoCross₁₁ dR dS z)).hom ≫ (assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS (N ≫ z)).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 ((assocInv (S ⊗ dS.dual) S dR.dual ≫ ((((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) =
      (assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ⊗≫ (Passenger.passCore (assocInv (S ⊗ dS.dual) S dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₂ dR dS z N) (kpoCross₁₂ dR dS z)).hom :=
    Passenger.passCore_move (assocInv (S ⊗ dS.dual) S dR.dual) (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) (k11 dR dS N) (k11Gen dS.dual S z dR.dual)
      (k11 dR dS (N ≫ z)) (kpoMerge₁₁ dR dS z N) (kpoMerge₁₂ dR dS z N) (kpoCross₁₁ dR dS z) (k11_pass_comp dR dS z N)
  show (kpoPass₁₁ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerRightIso (k11 dR dS (N ≫ z)) (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ ((((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerRightIso (k11 dR dS N) (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))).hom ≫
      (kpoPass₁₂ dR dS z M N).hom
  simp only [kpoPass₁₁, kpoPass₁₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.comp_id]
  calc _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (Passenger.passCore (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₁ dR dS z N) (kpoCross₁₁ dR dS z)).hom ≫ (assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS (N ≫ z)).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 ((assocInv (S ⊗ dS.dual) S dR.dual ≫ ((((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ⊗≫ (Passenger.passCore (assocInv (S ⊗ dS.dual) S dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₂ dR dS z N) (kpoCross₁₂ dR dS z)).hom))) := by
        rw [h]
    _ = _ := by
        bicategory

/-- **The passenger square of the step (k12)**, outer sink: `Passenger.passCore_move` at `k12_pass_comp`. -/
theorem kpo_sq₁₂ :
    (kpoPass₁₂ dR dS z M N).hom ≫ (kappaStep₁₂ dR dS M (N ≫ z)).hom =
      (kappaStep₁₂ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₁₃ dR dS z M N).hom := by
  have h : (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (Passenger.passCore (assocInv (S ⊗ dS.dual) S dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₂ dR dS z N) (kpoCross₁₂ dR dS z)).hom ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS (N ≫ z)).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) =
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ⊗≫ (Passenger.passCore (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (kpoMerge₁₃ dR dS z N) (kpoCross₁₃ dR dS z)).hom :=
    Passenger.passCore_move (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (S ⊗ dS.dual) S dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual) (k12 dR dS N) (k12Gen dS.dual S z dR.dual)
      (k12 dR dS (N ≫ z)) (kpoMerge₁₂ dR dS z N) (kpoMerge₁₃ dR dS z N) (kpoCross₁₂ dR dS z) (k12_pass_comp dR dS z N)
  show (kpoPass₁₂ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k12 dR dS (N ≫ z)) ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k12 dR dS N) ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))).hom ≫
      (kpoPass₁₃ dR dS z M N).hom
  simp only [kpoPass₁₂, kpoPass₁₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.comp_id]
  calc _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (Passenger.passCore (assocInv (S ⊗ dS.dual) S dR.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (kpoMerge₁₂ dR dS z N) (kpoCross₁₂ dR dS z)).hom ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS (N ≫ z)).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ⊗≫ (Passenger.passCore (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (kpoMerge₁₃ dR dS z N) (kpoCross₁₃ dR dS z)).hom)) := by
        rw [h]
    _ = _ := by
        bicategory

/-- The passenger iso of the outer sink on the source word of the tail (k14): the route `kpoTail₁₄` and the box merge. -/
def kpoPass₁₄ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpoMerge₁₄ dR dS z M N) (kpoTail₁₄ dR dS z)))

/-- **The passenger square of the step (k13)**, outer sink: `Passenger.passCore_merge` at `k13_pass_comp`
(`unitBlockMerge_comp_left`). -/
theorem kpo_sq₁₃ :
    (kpoPass₁₃ dR dS z M N).hom ≫ (kappaStep₁₃ dR dS M (N ≫ z)).hom =
      (kappaStep₁₃ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₁₄ dR dS z M N).hom := by
  have h : (Passenger.passCore (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (kpoMerge₁₃ dR dS z N) (kpoCross₁₃ dR dS z)).hom ≫ (unitBlockMerge ((N ≫ z) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) =
      (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (kpoCross₁₃ dR dS z).hom ≫ (α_ _ _ _).inv ≫ (kpoMerge₁₄ dR dS z M N).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
    Passenger.passCore_merge (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (unitBlockMerge ((N ≫ z) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
      (kpoMerge₁₃ dR dS z N) (kpoMerge₁₄ dR dS z M N) (kpoCross₁₃ dR dS z) (k13_pass_comp dR dS z M N)
  show (kpoPass₁₃ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (unitBlockMerge ((N ≫ z) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))).hom ≫
      (kpoPass₁₄ dR dS z M N).hom
  simp only [kpoPass₁₃, kpoPass₁₄, kpoTail₁₄, Passenger.passTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((Passenger.passCore (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (kpoMerge₁₃ dR dS z N) (kpoCross₁₃ dR dS z)).hom ≫ (unitBlockMerge ((N ≫ z) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (kpoCross₁₃ dR dS z).hom ≫ (α_ _ _ _).inv ≫ (kpoMerge₁₄ dR dS z M N).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        bicategory

end Cattrace.ShadowEvents
