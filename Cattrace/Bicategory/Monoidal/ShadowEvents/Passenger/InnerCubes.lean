import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerRoute
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCube
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.BraidPass
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The cubes of the associator on the route of the inner sink passenger: the cells (k11), (k12) of `κ` are natural for the passenger

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand PS, 2026-12-02). `κ` is `kappaLower dR dS M N`, the first factor of
the raw lower rearrangement `Γ = κ ; σ ; κ⁻¹` of the shadow (`gammaLower`; raw event data `dR : ShadowEvents R`,
`dS : ShadowEvents S`, boxes `M : R ⟶ S`, `N : S ⟶ R`), and (k1)–(k20) are its twenty cells in the order of its tails
`kappaTail_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); `kappaStep_j` is the j-th of them as
a step (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`). The INNER SINK PASSENGER is a 1-cell `z : S ⟶ S` in the
sink `(U_{S'} ⊗ z) ⊙ E'_S` of the second datum (`dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)`); it travels through the word to the box
`M`, which it joins (`M ≫ z`). After the step (k10) the box `N` lies ON the passenger's route
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerRoute`). The cells (k11) (`a ⊗ U` past the box) and (k12) (`a•` past the
box) therefore act on two letters of the route, and the passenger square of each follows from the NATURALITY of the cell for the
passenger, in the form that `Passenger.passCross_cell` takes:

* `k12_passNat`: the cube of `a•` at `(N ⊗ U_{S'}, U_S, U_{R'})` against `(U, z, U_{R'})` — the landed
  `Cattrace.MonoidalBicategory.k8Gen_cube` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes`),
  read by `Passenger.passNat_of_cube_front` (`….Passenger.PassCube`);
* `k11_passNat`: the cube of `a` at `(N, U_{S'}, U_S)` against `(U, U_{S'}, z)` under `− ⊗ U_{R'}` — `k16Gen_lift_cube` below with
  the landed `k11Gen_eq_lift_first` (the module of `k8Gen_cube`), read by `Passenger.passNat_of_cube_mid`;
* `Cattrace.MonoidalBicategory.k16Gen_lift_cube u P E W`: the landed cube `k16LiftCell_cube`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes`) with the block `E : V ⟶ V'` free (there it
  is an evaluation `S' ⊗ S ⟶ I`) — the naturality of `a` at `(U, U_P, E)`, lifted through `− ⊗ U_W`, is natural in its first
  strand along `u : Bx ⟶ Bx'`. From the landed modification fact `k16Gen_isModif_first u P E` of that module, carried through the
  pseudofunctor `− ⊗ U_W` (`IsModif.map₂`, `IsModif.mapComp` of `Cattrace.Bicategory.ComponentModification`; `IsModif.inv_eq`,
  `rightStrandLift_inv`). No datum enters it.

**The class.** `k16Gen_lift_cube` is typed over and binds `MonoidalBicategoryWeak`; the two statements on the passenger are typed
over and bound to `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The `k16Gen` cube under `− ⊗ U_W`, the block free**: the naturality of `a` at `(U, U_P, E)` (`k16Gen − P E`, lifted) is natural in
its first strand along `u : Bx ⟶ Bx'` — the cell at `Bx`, then `u` passing its target letters, is `u` passing its source letters, then
the cell at `Bx'`. The passes: `blockInterchange` (lifted) for the block letters, `assocNatFirst u P −` inverted (lifted) for `a`.
Generalizes `Cattrace.MonoidalBicategory.k16LiftCell_cube`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes`): the block `E : V ⟶ V'` is free (there it is an
evaluation `S' ⊗ S ⟶ I`); the in-place record `weak_class_twins_inplace` makes this the landed statement and removes this copy. -/
theorem k16Gen_lift_cube {Bx Bx' : B} (u : Bx ⟶ Bx') (P : B) {V V' : B} (E : V ⟶ V') (W : B) :
    𝟙 ((assoc Bx P V ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 (P ⊗ V')) ⊗ₘ 𝟙 W)) ⊗≫
      (rightStrandLift (k16Gen Bx P E) W).hom ▷ ((u ⊗ₘ 𝟙 (P ⊗ V')) ⊗ₘ 𝟙 W) ⊗≫
      ((𝟙 (Bx ⊗ P) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (assocNatFirst u P V').symm W).hom ⊗≫
      (rightStrandLift (blockInterchange (u ⊗ₘ 𝟙 P) E) W).hom ▷ (assoc Bx' P V' ⊗ₘ 𝟙 W) ⊗≫
      𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc Bx' P V' ⊗ₘ 𝟙 W)) =
    𝟙 ((assoc Bx P V ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 (P ⊗ V')) ⊗ₘ 𝟙 W)) ⊗≫
      (assoc Bx P V ⊗ₘ 𝟙 W) ◁ (rightStrandLift (blockInterchange u (𝟙 P ⊗ₘ E)) W).hom ⊗≫
      (rightStrandLift (assocNatFirst u P V).symm W).hom ▷ ((𝟙 Bx' ⊗ₘ (𝟙 P ⊗ₘ E)) ⊗ₘ 𝟙 W) ⊗≫
      (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k16Gen Bx' P E) W).hom ⊗≫
      𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc Bx' P V' ⊗ₘ 𝟙 W)) := by
  have hL := (IsModif.symm (θ := (tensorRight W).mapComp (assoc Bx' P V) (𝟙 Bx' ⊗ₘ (𝟙 P ⊗ₘ E)))
      (θ' := (tensorRight W).mapComp (assoc Bx P V) (𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ E)))
      (IsModif.mapComp (tensorRight W) (assocNatFirst u P V) (blockInterchange u (𝟙 P ⊗ₘ E)).symm)).comp
    ((IsModif.map₂ (tensorRight W) (k16Gen_isModif_first u P E)).comp
      (IsModif.mapComp (tensorRight W) (blockInterchange (u ⊗ₘ 𝟙 P) E).symm (assocNatFirst u P V')))
  have hE : (rightStrandLift (k16Gen Bx P E) W).hom ▷ ((u ⊗ₘ 𝟙 (P ⊗ V')) ⊗ₘ 𝟙 W) ≫
        (compNat (rightStrandLift (blockInterchange (u ⊗ₘ 𝟙 P) E).symm W)
          (rightStrandLift (assocNatFirst u P V') W)).inv =
      (compNat (rightStrandLift (assocNatFirst u P V) W)
        (rightStrandLift (blockInterchange u (𝟙 P ⊗ₘ E)).symm W)).inv ≫
        (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k16Gen Bx' P E) W).hom := IsModif.inv_eq hL
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    rightStrandLift_inv, Iso.symm_symm_eq] at hE
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : ((assoc Bx P V ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ E)) ⊗ₘ 𝟙 W)) ≫
      ((u ⊗ₘ 𝟙 (P ⊗ V')) ⊗ₘ 𝟙 W) ⟶
      (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc Bx' P V' ⊗ₘ 𝟙 W)) =>
      𝟙 ((assoc Bx P V ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 (P ⊗ V')) ⊗ₘ 𝟙 W)) ⊗≫ t ⊗≫
        𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc Bx' P V' ⊗ₘ 𝟙 W))) hE) ?_)
  · bicategory
  · bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (z : S ⟶ S) (N : S ⟶ R)

/-- **(k12) is natural for the inner sink passenger**: the passenger crosses `a•_{S⊗S',S,R'} ⊙ (((N ⊗ U) ⊗ U) ⊗ U)` (by `k8Gen` and the
interchange `kpiXn'`), then (k12), is (k12), then the passenger crosses `((N ⊗ U) ⊗ U_{S⊗R'}) ⊙ a•_{R⊗S',S,R'}` (by `kpiXn''` and
`k8Gen`). The landed cube `k8Gen_cube` at `u = N ⊗ U_{S'}`, `s = z`. -/
theorem k12_passNat :
    (squarePaste (k8Gen (S ⊗ dS.dual) z dR.dual) (kpiXn' dR dS z N)).hom ≫
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ◁ (k12 dR dS N).hom =
      (k12 dR dS N).hom ▷ ((𝟙 (R ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ≫
        (squarePaste (kpiXn'' dR dS z N) (k8Gen (R ⊗ dS.dual) z dR.dual)).hom :=
  Passenger.passNat_of_cube_front (k12 dR dS N) (k8Gen (S ⊗ dS.dual) z dR.dual) (kpiXn' dR dS z N) (kpiXn'' dR dS z N)
    (k8Gen (R ⊗ dS.dual) z dR.dual) (k8Gen_cube (N ⊗ₘ 𝟙 dS.dual) z dR.dual)

/-- **(k11) is natural for the inner sink passenger**: the passenger crosses `(a_{S,S',S} ⊗ U) ⊙ ((N ⊗ U_{S'⊗S}) ⊗ U)` (by `kpiXa S` and
the interchange `kpiXn`), then (k11), is (k11), then the passenger crosses `(((N ⊗ U) ⊗ U) ⊗ U) ⊙ (a_{R,S',S} ⊗ U)` (by `kpiXn'` and
`kpiXa R`). The cube `k16Gen_lift_cube` at `u = N`, `P = S'`, `E = z`. -/
theorem k11_passNat :
    (squarePaste (kpiXa dR dS z S) (kpiXn dR dS z N)).hom ≫
        ((𝟙 (S ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) ◁ (k11 dR dS N).hom =
      (k11 dR dS N).hom ▷ ((𝟙 R ⊗ₘ (𝟙 dS.dual ⊗ₘ z)) ⊗ₘ 𝟙 dR.dual) ≫
        (squarePaste (kpiXn' dR dS z N) (kpiXa dR dS z R)).hom := by
  have hκ : (k11 dR dS N).hom = (rightStrandLift (assocNatFirst N dS.dual S).symm dR.dual).hom :=
    congrArg Iso.hom (k11Gen_eq_lift_first dS.dual S N dR.dual)
  refine Passenger.passNat_of_cube_mid (k11 dR dS N) (kpiXa dR dS z S) (kpiXn dR dS z N) (kpiXn' dR dS z N)
    (kpiXa dR dS z R) ?_
  rw [hκ]
  exact k16Gen_lift_cube N dS.dual z dR.dual

end Cattrace.ShadowEvents
