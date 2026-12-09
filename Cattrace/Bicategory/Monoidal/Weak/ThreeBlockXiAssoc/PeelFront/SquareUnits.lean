import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.HalfSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.UnitsFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.UnitsCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.UnitsCores
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.UnitsSideL
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.UnitsSideR
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# Junction PEEL-FRONT of brick TΞ, part `SquareUnits`: the square of the unit and the counit of `a`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront` (DAG node `lem_three_block_xi_peel_front`; statement by G2 hand tx, 2026-12-02, after G2 hand pb's
PEEL-BACK; the letter-level words, vertex isomorphisms and letter cells are those of `…PeelFront.Cells`).
Closing input: the triangle identities of the associator's adjoint equivalence (and of its whiskerings), through the definitions of the
pentagon variations `pentVar₁`, `pentVar₂`, `pentVar₃`, `pentRev`, `pentagonCell` and of `hexRVar₁`. No axiom of the braiding.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (units) of the junction PEEL-FRONT.** The unit `η⁻¹_{a,(Z,Y,D⊗X)}` and the counit `ε_{a,(D⊗X,Z,Y)}` followed by the letter-level opening of
`xiHalf₂Word₂ (D ⊗ X) Y Z` are the letter-level opening of `xiHalf₂Word₁ (D ⊗ X) Y Z` followed by `D ⊗ η⁻¹_{a,(Z,Y,X)}` and `D ⊗ ε_{a,(X,Z,Y)}`.

Proof (in words; the statement is the agent's; no axiom of the braiding, no pentagon axiom — every pentagon cell occurs with a mate). Both sides carry
the same crossing cells on the same letters: `R_{Z⊗Y,D,X}` (inside `blockBraidFramedToHalfR Z Y D X` in `xiFrontVert₁`, inside `R_1 = hexRVar₁ (Z ⊗ Y)
D X` in `xiFrontVert₂`; `hexRVar₁_hom_eq_counit_unit`), the naturality of `a•` at `(b_{Y,Z},U_D,U_X)`, `b_{(b_{Y,Z},U_D)} ⊗ X`, `π•⁻¹_{Y,Z,D,X}`, the
naturality of `a` at `(U_D,b_{Y,Z},U_X)`, `D ⊗ η_{a,(Y,Z,X)}`, the naturality of `a•` at `(U_D,U_X,b_{Z,Y})`, `π•⁻¹_{D,X,Y,Z}`; they commute with the
associator cells around them (`whisker_exchange`). What remains are three identities between associator cells, each on a trimmed window (the round
trips of the pentagon variations; in PEEL-BACK: `…PeelBack.UnitsCore`, `xiPeel_units_frame`): (F) in front, on `a_{Z,Y,D⊗X} ⊙ a•_{Z,Y,D⊗X}`: the
insertions `(Z ⊗ ε_{a,(Y,D,X)})⁻¹`, `ε⁻¹_{a,(Z,Y⊗D,X)}`, then `π₁⁻¹(Z,Y,D,X)` (in `blockBraidFramedToHalfR`), `π•_{Z,Y,D,X}`, `η⁻¹_{a,(Z,Y,D⊗X)}` (in
`xiFrontVert₁`) equal `η⁻¹_{a,(Z,Y,D⊗X)}` (the step) followed by `ε⁻¹_{a,(Z⊗Y,D,X)}` (the counit that `R_1` inserts); (M) in the middle, on
`a_{D,Z⊗Y,X}`: `π₃(D,Z,Y,X)`, `π₁(D,Z,Y,X)`, `ε_{a,(D,Z,Y⊗X)}` and `D ⊗ η⁻¹_{a,(Z,Y,X)}` compose to the identity; (B) behind, on `a•_{D⊗X,Z,Y} ⊙
a_{D⊗X,Z,Y}`: the insertions `η_{a,(D,X,Z)} ⊗ Y`, `η_{a,(D,X⊗Z,Y)}`, then `π₂⁻¹(D,X,Z,Y)` (in `blockBraidFramedToHalfR`), the pentagon cell at
`(D,X,Z,Y)` and `D ⊗ ε_{a,(X,Z,Y)}` equal `ε_{a,(D⊗X,Z,Y)}` (the step) followed by `η_{a,(D,X,Z⊗Y)}` (the unit that `R_1` inserts). Each: unfold the
variations (mates of `π`) and apply the triangle identities of `a`, `Z ⊗ a`, `a ⊗ Y`, `D ⊗ a`, `a ⊗ X`. -/
theorem xiFront_square_units (X Y Z D : B) :
    xiHalf₂Units (D ⊗ X) Y Z ≪≫ xiFrontVert₂ X Y Z D = xiFrontVert₁ X Y Z D ≪≫ xiFrontLetUnits X Y Z D := by
  have key := xiPeel_units_square_frame_front
      (P₀ := assocInv Y Z (D ⊗ X))
      (P₁ := (braid Y Z ⊗ₘ 𝟙 (D ⊗ X)))
      (c₃ := assoc Z Y (D ⊗ X))
      (c₃' := assocInv Z Y (D ⊗ X))
      (r := braid (Z ⊗ Y) (D ⊗ X))
      (d₇' := assocInv (D ⊗ X) Z Y)
      (d₇ := assoc (D ⊗ X) Z Y)
      (T₀ := (𝟙 (D ⊗ X) ⊗ₘ braid Z Y))
      (T₁ := assocInv (D ⊗ X) Y Z)
      (x₀ := (𝟙 Z ⊗ₘ assocInv Y D X))
      (x₁ := assocInv Z (Y ⊗ D) X)
      (x₀' := assoc Z (Y ⊗ D) X)
      (x₁' := (𝟙 Z ⊗ₘ assoc Y D X))
      (t₁ := (assocInv Z Y D ⊗ₘ 𝟙 X))
      (i₀ := assoc (Z ⊗ Y) D X)
      (i := assocInv (Z ⊗ Y) D X)
      (y₀ := (assoc D X Z ⊗ₘ 𝟙 Y))
      (y₁ := assoc D (X ⊗ Z) Y)
      (y₀' := assocInv D (X ⊗ Z) Y)
      (y₁' := (assocInv D X Z ⊗ₘ 𝟙 Y))
      (j₀ := assoc D X (Z ⊗ Y))
      (e₂ := (𝟙 D ⊗ₘ assocInv X Z Y))
      (e₂' := (𝟙 D ⊗ₘ assoc X Z Y))
      (j₁ := assocInv D X (Z ⊗ Y))
      (g := (braid (Z ⊗ Y) D ⊗ₘ 𝟙 X))
      (aM := assoc D (Z ⊗ Y) X)
      (w := (𝟙 D ⊗ₘ braid (Z ⊗ Y) X))
      (t₃ := (assocInv D Z Y ⊗ₘ 𝟙 X))
      (c₁ := assoc (D ⊗ Z) Y X)
      (c₂ := assoc D Z (Y ⊗ X))
      (dd := (𝟙 D ⊗ₘ assocInv Z Y X))
      (dd' := (𝟙 D ⊗ₘ assoc Z Y X))
      (c₂' := assocInv D Z (Y ⊗ X))
      (Pf := (𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X))
      (v₁ := ((𝟙 D ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X))
      (M := assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X) ≫ (𝟙 D ⊗ₘ assocInv Y Z X))
      (v := (𝟙 D ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)))
      (Gt := (𝟙 D ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 D ⊗ₘ assocInv X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))
      (assocUnit Z Y (D ⊗ X)) (assocCounit (Z ⊗ Y) D X) (whiskerLeftEquivCounit Z (assocCounit Y D X)).symm
      (assocCounit Z (Y ⊗ D) X).symm (pentVar₁ Z Y D X).symm (pentRev Z Y D X) (assocCounit (D ⊗ X) Z Y) (assocUnit D X (Z ⊗ Y))
      (whiskerRightEquivUnit (assocUnit D X Z) Y) (assocUnit D (X ⊗ Z) Y) (pentVar₂ D X Z Y).symm (pentagonCell D X Z Y)
      (whiskerLeftEquivCounit D (assocCounit X Z Y)) (hexR (Z ⊗ Y) D X) (pentVar₃ D Z Y X) (pentVar₁ D Z Y X) (assocCounit D Z (Y ⊗ X))
      (whiskerLeftEquivUnit D (assocUnit Z Y X)).symm (xiFrontUnitsPassA X Y Z D) (xiFrontUnitsPassB X Y Z D) (xiFrontUnitsTail X Y Z D)
      (pentVar₁_pentRev_unitsTrip Z Y D X) (pentVar₂_pentagonCell_unitsTrip D X Z Y) (pentVar₃_pentVar₁_unitsTrip D Z Y X)
  ext
  rw [xiFront_square_units_left, xiFront_square_units_right, key]

end BraidedMonoidalBicategory

end Cattrace
