import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcMoves
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcExch
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `κ` with the passenger in its OUTER source: `KappaPassOuterSrc`, proved

Twenty-one theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PS2, successor of
hands PK and PS, 2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_src.py`). Two data
`dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

The passenger `z` sits in the source `C'_R ⊙ (z ⊗ U)` of the first datum (`withSource`; `C'_R` its source `dR.coev`) and joins the box `M` from
the left. (k1)–(k20) are the twenty cells of `κ` (`kappaLower`); `kappaTail_j`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`) is the composite of the cells from (k_j) on, and
`(kappaTail_j).hom = (kappaStep_j).hom ≫ (kappaTail_{j+1}).hom` (`kappaTail_j_hom_step`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`).

* `kso_tail_j` for j = 20, …, 1 (`kso_tail₂₀`, …, `kso_tail₁`), the passenger square of the tail from (k_j) on: the passenger
  isomorphism on its source word (`ksoPass_j`, for j ≤ 4 `ksoPassG_j`; `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute`), then
  the tail at the box
  `z ≫ M`, is the tail at the source with the passenger, then the necklace passenger isomorphism `neckPassSrcOut` — each from the
  passenger square `kso_sq_j` of the step (k_j) (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcMoves` for j = 1, …, 8 and 13,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcExch` for
  the others) and the square of the tail after it; `ksoPassG₅_eq` joins the two families of passenger isomorphisms at j = 5.
* `kappaPassOuterSrc : KappaPassOuterSrc dR dS M N z`, the proposition stated in `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame`:
  `kappaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N ≪≫ neckPassSrcOut dR dS z M N =
    dR.shPassSrc z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ z M (dS.T ≫ N)).symm ≪≫ kappaLower dR dS (z ≫ M) N`
  — `κ` at the source with the passenger, then the necklace passenger isomorphism, is the passenger leaving the shadow of the first
  datum, a re-bracketing, and `κ` at the box `z ≫ M`. From `kso_tail₁`, `kappaLower_hom_tail`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`) and `ksoPassG₁_eq_frame`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute`).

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

/-- The passenger square of the tail (k20), outer source. -/
theorem kso_tail₂₀ :
    (ksoPass₂₀ dR dS z M N).hom ≫ (kappaTail₂₀ dR dS (z ≫ M) N).hom =
      (kappaTail₂₀ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₂₀_hom_step, kappaTail₂₀_hom_step, kso_sq₂₀, ksoPass₂₁_eq_neck]

/-- The passenger square of the tail from (k19) on, outer source. -/
theorem kso_tail₁₉ :
    (ksoPass₁₉ dR dS z M N).hom ≫ (kappaTail₁₉ dR dS (z ≫ M) N).hom =
      (kappaTail₁₉ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₉_hom_step, kappaTail₁₉_hom_step, reassoc_of% (kso_sq₁₉ dR dS z M N),
    kso_tail₂₀, Category.assoc]

/-- The passenger square of the tail from (k18) on, outer source. -/
theorem kso_tail₁₈ :
    (ksoPass₁₈ dR dS z M N).hom ≫ (kappaTail₁₈ dR dS (z ≫ M) N).hom =
      (kappaTail₁₈ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₈_hom_step, kappaTail₁₈_hom_step, reassoc_of% (kso_sq₁₈ dR dS z M N),
    kso_tail₁₉, Category.assoc]

/-- The passenger square of the tail from (k17) on, outer source. -/
theorem kso_tail₁₇ :
    (ksoPass₁₇ dR dS z M N).hom ≫ (kappaTail₁₇ dR dS (z ≫ M) N).hom =
      (kappaTail₁₇ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₇_hom_step, kappaTail₁₇_hom_step, reassoc_of% (kso_sq₁₇ dR dS z M N),
    kso_tail₁₈, Category.assoc]

/-- The passenger square of the tail from (k16) on, outer source. -/
theorem kso_tail₁₆ :
    (ksoPass₁₆ dR dS z M N).hom ≫ (kappaTail₁₆ dR dS (z ≫ M) N).hom =
      (kappaTail₁₆ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₆_hom_step, kappaTail₁₆_hom_step, reassoc_of% (kso_sq₁₆ dR dS z M N),
    kso_tail₁₇, Category.assoc]

/-- The passenger square of the tail from (k15) on, outer source. -/
theorem kso_tail₁₅ :
    (ksoPass₁₅ dR dS z M N).hom ≫ (kappaTail₁₅ dR dS (z ≫ M) N).hom =
      (kappaTail₁₅ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₅_hom_step, kappaTail₁₅_hom_step, reassoc_of% (kso_sq₁₅ dR dS z M N),
    kso_tail₁₆, Category.assoc]

/-- The passenger square of the tail from (k14) on, outer source. -/
theorem kso_tail₁₄ :
    (ksoPass₁₄ dR dS z M N).hom ≫ (kappaTail₁₄ dR dS (z ≫ M) N).hom =
      (kappaTail₁₄ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₄_hom_step, kappaTail₁₄_hom_step, reassoc_of% (kso_sq₁₄ dR dS z M N),
    kso_tail₁₅, Category.assoc]

/-- The passenger square of the tail from (k13) on, outer source. -/
theorem kso_tail₁₃ :
    (ksoPass₁₃ dR dS z M N).hom ≫ (kappaTail₁₃ dR dS (z ≫ M) N).hom =
      (kappaTail₁₃ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₃_hom_step, kappaTail₁₃_hom_step, reassoc_of% (kso_sq₁₃ dR dS z M N),
    kso_tail₁₄, Category.assoc]

/-- The passenger square of the tail from (k12) on, outer source. -/
theorem kso_tail₁₂ :
    (ksoPass₁₂ dR dS z M N).hom ≫ (kappaTail₁₂ dR dS (z ≫ M) N).hom =
      (kappaTail₁₂ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₂_hom_step, kappaTail₁₂_hom_step, reassoc_of% (kso_sq₁₂ dR dS z M N),
    kso_tail₁₃, Category.assoc]

/-- The passenger square of the tail from (k11) on, outer source. -/
theorem kso_tail₁₁ :
    (ksoPass₁₁ dR dS z M N).hom ≫ (kappaTail₁₁ dR dS (z ≫ M) N).hom =
      (kappaTail₁₁ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₁_hom_step, kappaTail₁₁_hom_step, reassoc_of% (kso_sq₁₁ dR dS z M N),
    kso_tail₁₂, Category.assoc]

/-- The passenger square of the tail from (k10) on, outer source. -/
theorem kso_tail₁₀ :
    (ksoPass₁₀ dR dS z M N).hom ≫ (kappaTail₁₀ dR dS (z ≫ M) N).hom =
      (kappaTail₁₀ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁₀_hom_step, kappaTail₁₀_hom_step, reassoc_of% (kso_sq₁₀ dR dS z M N),
    kso_tail₁₁, Category.assoc]

/-- The passenger square of the tail from (k9) on, outer source. -/
theorem kso_tail₉ :
    (ksoPass₉ dR dS z M N).hom ≫ (kappaTail₉ dR dS (z ≫ M) N).hom =
      (kappaTail₉ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₉_hom_step, kappaTail₉_hom_step, reassoc_of% (kso_sq₉ dR dS z M N),
    kso_tail₁₀, Category.assoc]

/-- The passenger square of the tail from (k8) on, outer source. -/
theorem kso_tail₈ :
    (ksoPass₈ dR dS z M N).hom ≫ (kappaTail₈ dR dS (z ≫ M) N).hom =
      (kappaTail₈ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₈_hom_step, kappaTail₈_hom_step, reassoc_of% (kso_sq₈ dR dS z M N),
    kso_tail₉, Category.assoc]

/-- The passenger square of the tail from (k7) on, outer source. -/
theorem kso_tail₇ :
    (ksoPass₇ dR dS z M N).hom ≫ (kappaTail₇ dR dS (z ≫ M) N).hom =
      (kappaTail₇ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₇_hom_step, kappaTail₇_hom_step, reassoc_of% (kso_sq₇ dR dS z M N),
    kso_tail₈, Category.assoc]

/-- The passenger square of the tail from (k6) on, outer source. -/
theorem kso_tail₆ :
    (ksoPass₆ dR dS z M N).hom ≫ (kappaTail₆ dR dS (z ≫ M) N).hom =
      (kappaTail₆ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₆_hom_step, kappaTail₆_hom_step, reassoc_of% (kso_sq₆ dR dS z M N),
    kso_tail₇, Category.assoc]

/-- The passenger square of the tail from (k5) on, outer source. -/
theorem kso_tail₅ :
    (ksoPass₅ dR dS z M N).hom ≫ (kappaTail₅ dR dS (z ≫ M) N).hom =
      (kappaTail₅ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₅_hom_step, kappaTail₅_hom_step, reassoc_of% (kso_sq₅ dR dS z M N),
    kso_tail₆, Category.assoc]

/-- The passenger square of the tail from (k4) on, outer source. -/
theorem kso_tail₄ :
    (ksoPassG₄ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))).hom ≫ (kappaTail₄ dR dS (z ≫ M) N).hom =
      (kappaTail₄ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₄_hom_step, kappaTail₄_hom_step,
    reassoc_of% (kso_sq₄ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))),
    ksoPassG₅_eq, kso_tail₅, Category.assoc]

/-- The passenger square of the tail from (k3) on, outer source. -/
theorem kso_tail₃ :
    (ksoPassG₃ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))).hom ≫ (kappaTail₃ dR dS (z ≫ M) N).hom =
      (kappaTail₃ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₃_hom_step, kappaTail₃_hom_step,
    reassoc_of% (kso_sq₃ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))),
    kso_tail₄, Category.assoc]

/-- The passenger square of the tail from (k2) on, outer source. -/
theorem kso_tail₂ :
    (ksoPassG₂ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))).hom ≫ (kappaTail₂ dR dS (z ≫ M) N).hom =
      (kappaTail₂ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₂_hom_step, kappaTail₂_hom_step,
    reassoc_of% (kso_sq₂ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))),
    kso_tail₃, Category.assoc]

/-- The passenger square of the tail from (k1) on, outer source. -/
theorem kso_tail₁ :
    (ksoPassG₁ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))).hom ≫ (kappaTail₁ dR dS (z ≫ M) N).hom =
      (kappaTail₁ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (neckPassSrcOut dR dS z M N).hom := by
  rw [kappaTail₁_hom_step, kappaTail₁_hom_step,
    reassoc_of% (kso_sq₁ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))),
    kso_tail₂, Category.assoc]

/-- **`κ` with the passenger in its OUTER source**: `KappaPassOuterSrc`, proved. -/
theorem kappaPassOuterSrc : KappaPassOuterSrc dR dS M N z := by
  unfold KappaPassOuterSrc
  rw [← Iso.trans_assoc, ← ksoPassG₁_eq_frame]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, kappaLower_hom_tail, kappaLower_hom_tail]
  exact (kso_tail₁ dR dS z M N).symm

end Cattrace.ShadowEvents
