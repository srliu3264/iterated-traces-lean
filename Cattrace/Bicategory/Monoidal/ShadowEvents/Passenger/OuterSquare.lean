import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHead
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterTail
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterExch
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterMoves
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `κ` with the passenger in its OUTER sink: `KappaPassOuterSnk`, proved

Fourteen theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PK,
2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_moves.py`). Two data `dR : ShadowEvents R`,
`dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger
`z : R ⟶ R`.

(k1)–(k20) are the twenty cells of `κ` (`kappaLower`); `kappaTail_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`)
is the composite of the cells from (k_j) on, and
`(kappaTail_j).hom = (kappaStep_j).hom ≫ (kappaTail_{j+1}).hom` (`kappaTail_j_hom_step`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`).

* `kpo_tail_j` for j = 13, …, 1 (`kpo_tail₁₃`, …, `kpo_tail₁`), the passenger square of the tail from (k_j) on:
  `(kpoPass_j dR dS z M N).hom ≫ (kappaTail_j dR dS M (N ≫ z)).hom =
    (kappaTail_j (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom`
  — each from the passenger square `kpo_sq_j` of the step (k_j) (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHead` for j = 1,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterExch` for
  j = 2, …, 8, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterMoves` for j = 9, …, 13) and the square of the tail after it, starting
  from `kpo_tail₁₄`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterTail`).
* `kappaPassOuterSnk : KappaPassOuterSnk dR dS M N z`, the proposition stated in `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`:
  `kappaLower (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N ≪≫ neckPassSnkOut dR dS z M N =
    dR.shPassSnk z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) ≪≫ kappaLower dR dS M (N ≫ z)`
  — `κ` at the sink with the passenger, then the necklace passenger isomorphism, is the passenger leaving the shadow of the first
  datum, a re-bracketing, and `κ` at the box `N ≫ z`. From `kpo_tail₁`, `kappaLower_hom_tail`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`) and `kpoPass₁_eq_frame`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells`: `kpoPass₁` is the left end of the proposition).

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

/-- The passenger square of the tail from (k13) on, outer sink. -/
theorem kpo_tail₁₃ :
    (kpoPass₁₃ dR dS z M N).hom ≫ (kappaTail₁₃ dR dS M (N ≫ z)).hom =
      (kappaTail₁₃ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₁₃_hom_step, kappaTail₁₃_hom_step, reassoc_of% (kpo_sq₁₃ dR dS z M N),
    kpo_tail₁₄, Category.assoc]

/-- The passenger square of the tail from (k12) on, outer sink. -/
theorem kpo_tail₁₂ :
    (kpoPass₁₂ dR dS z M N).hom ≫ (kappaTail₁₂ dR dS M (N ≫ z)).hom =
      (kappaTail₁₂ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₁₂_hom_step, kappaTail₁₂_hom_step, reassoc_of% (kpo_sq₁₂ dR dS z M N),
    kpo_tail₁₃, Category.assoc]

/-- The passenger square of the tail from (k11) on, outer sink. -/
theorem kpo_tail₁₁ :
    (kpoPass₁₁ dR dS z M N).hom ≫ (kappaTail₁₁ dR dS M (N ≫ z)).hom =
      (kappaTail₁₁ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₁₁_hom_step, kappaTail₁₁_hom_step, reassoc_of% (kpo_sq₁₁ dR dS z M N),
    kpo_tail₁₂, Category.assoc]

/-- The passenger square of the tail from (k10) on, outer sink. -/
theorem kpo_tail₁₀ :
    (kpoPass₁₀ dR dS z M N).hom ≫ (kappaTail₁₀ dR dS M (N ≫ z)).hom =
      (kappaTail₁₀ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₁₀_hom_step, kappaTail₁₀_hom_step, reassoc_of% (kpo_sq₁₀ dR dS z M N),
    kpo_tail₁₁, Category.assoc]

/-- The passenger square of the tail from (k9) on, outer sink. -/
theorem kpo_tail₉ :
    (kpoPass₉ dR dS z M N).hom ≫ (kappaTail₉ dR dS M (N ≫ z)).hom =
      (kappaTail₉ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₉_hom_step, kappaTail₉_hom_step, reassoc_of% (kpo_sq₉ dR dS z M N),
    kpo_tail₁₀, Category.assoc]

/-- The passenger square of the tail from (k8) on, outer sink. -/
theorem kpo_tail₈ :
    (kpoPass₈ dR dS z M N).hom ≫ (kappaTail₈ dR dS M (N ≫ z)).hom =
      (kappaTail₈ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₈_hom_step, kappaTail₈_hom_step, reassoc_of% (kpo_sq₈ dR dS z M N),
    kpo_tail₉, Category.assoc]

/-- The passenger square of the tail from (k7) on, outer sink. -/
theorem kpo_tail₇ :
    (kpoPass₇ dR dS z M N).hom ≫ (kappaTail₇ dR dS M (N ≫ z)).hom =
      (kappaTail₇ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₇_hom_step, kappaTail₇_hom_step, reassoc_of% (kpo_sq₇ dR dS z M N),
    kpo_tail₈, Category.assoc]

/-- The passenger square of the tail from (k6) on, outer sink. -/
theorem kpo_tail₆ :
    (kpoPass₆ dR dS z M N).hom ≫ (kappaTail₆ dR dS M (N ≫ z)).hom =
      (kappaTail₆ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₆_hom_step, kappaTail₆_hom_step, reassoc_of% (kpo_sq₆ dR dS z M N),
    kpo_tail₇, Category.assoc]

/-- The passenger square of the tail from (k5) on, outer sink. -/
theorem kpo_tail₅ :
    (kpoPass₅ dR dS z M N).hom ≫ (kappaTail₅ dR dS M (N ≫ z)).hom =
      (kappaTail₅ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₅_hom_step, kappaTail₅_hom_step, reassoc_of% (kpo_sq₅ dR dS z M N),
    kpo_tail₆, Category.assoc]

/-- The passenger square of the tail from (k4) on, outer sink. -/
theorem kpo_tail₄ :
    (kpoPass₄ dR dS z M N).hom ≫ (kappaTail₄ dR dS M (N ≫ z)).hom =
      (kappaTail₄ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₄_hom_step, kappaTail₄_hom_step, reassoc_of% (kpo_sq₄ dR dS z M N),
    kpo_tail₅, Category.assoc]

/-- The passenger square of the tail from (k3) on, outer sink. -/
theorem kpo_tail₃ :
    (kpoPass₃ dR dS z M N).hom ≫ (kappaTail₃ dR dS M (N ≫ z)).hom =
      (kappaTail₃ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₃_hom_step, kappaTail₃_hom_step, reassoc_of% (kpo_sq₃ dR dS z M N),
    kpo_tail₄, Category.assoc]

/-- The passenger square of the tail from (k2) on, outer sink. -/
theorem kpo_tail₂ :
    (kpoPass₂ dR dS z M N).hom ≫ (kappaTail₂ dR dS M (N ≫ z)).hom =
      (kappaTail₂ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₂_hom_step, kappaTail₂_hom_step, reassoc_of% (kpo_sq₂ dR dS z M N),
    kpo_tail₃, Category.assoc]

/-- The passenger square of the tail from (k1) on, outer sink. -/
theorem kpo_tail₁ :
    (kpoPass₁ dR dS z M N).hom ≫ (kappaTail₁ dR dS M (N ≫ z)).hom =
      (kappaTail₁ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  rw [kappaTail₁_hom_step, kappaTail₁_hom_step, reassoc_of% (kpo_sq₁ dR dS z M N),
    kpo_tail₂, Category.assoc]

/-- **`κ` with the passenger in its OUTER sink**: `KappaPassOuterSnk`, proved. -/
theorem kappaPassOuterSnk : KappaPassOuterSnk dR dS M N z := by
  unfold KappaPassOuterSnk
  rw [← Iso.trans_assoc, ← kpoPass₁_eq_frame]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, kappaLower_hom_tail, kappaLower_hom_tail]
  exact (kpo_tail₁ dR dS z M N).symm

end Cattrace.ShadowEvents
