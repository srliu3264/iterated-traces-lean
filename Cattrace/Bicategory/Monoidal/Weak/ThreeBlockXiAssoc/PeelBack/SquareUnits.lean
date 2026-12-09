import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.SquareUnitsL
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.SquareUnitsR
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.UnitsCores

/-!
# Junction PEEL-BACK of brick TΞ, part `SquareUnits`: the square of the unit and the counit of `a`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
Closing input: the three round trips of the pentagonator mates of `…PeelBack.UnitsCore` (triangle identities of the associator's adjoint equivalence and of its whiskerings), in the format of the abstract frame `xiPeel_units_frame` (`…PeelBack.UnitsCores`); here the frame and the two framing steps are put together.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (units) of the junction PEEL-BACK.** The unit `η⁻¹_{a,(Z,Y,X⊗D)}` and the counit `ε_{a,(X⊗D,Z,Y)}` followed by the letter-level opening of `xiHalf₂Word₂ (X ⊗ D) Y Z` are the letter-level opening of `xiHalf₂Word₁ (X ⊗ D) Y Z` followed by `η⁻¹_{a,(Z,Y,X)} ⊗ D` and `ε_{a,(X,Z,Y)} ⊗ D`.

Proof (the statement is the agent's; no axiom of the braiding, no pentagon axiom). The two sides are the two routes of the abstract frame `xiPeel_units_frame` (`…PeelBack.UnitsFrame`) at the letters of the junction: `xiBack_square_units_left`, where `R_1 = hexRVar₁ (Z⊗Y) X D` is read as a counit, a unit and `R_{Z⊗Y,X,D}` (`hexRVar₁_hom_eq_counit_unit`), and `xiBack_square_units_right`, where `blockBraidFramedToHalfR Z Y X D` is `π₂⁻¹(X,D,Z,Y)`, `π₁⁻¹(Z,Y,X,D)`, `R_{Z⊗Y,X,D}` (one framing coherence step each). Both routes carry the same crossing cells on the same letters; the frame interchanges them with the associator cells and has three round trips of the pentagonator mates as hypotheses (`…PeelBack.UnitsCores`, from the landed `…PeelBack.UnitsCore`): `pentVar₁_pentVar₂_roundTrip Z Y X D` on `a_{Z,Y,X⊗D} ⊙ a•_{Z,Y,X⊗D}` (the frame of the brick in front against the counit that `R_1` inserts), `pentVar₂_pentRev_roundTrip X D Z Y` on `a•_{X⊗D,Z,Y} ⊙ a_{X⊗D,Z,Y}` (behind, against the unit that `R_1` inserts), `pentVar₃_pentagonator_roundTrip X Z Y D` on `a_{X,Z⊗Y,D}` (`π₃`, `π⁻¹`, `(X ⊗ η_a)⁻¹`, `ε_a ⊗ D`). -/
theorem xiBack_square_units (X Y Z D : B) :
    xiHalf₂Units (X ⊗ D) Y Z ≪≫ xiBackVert₂ X Y Z D = xiBackVert₁ X Y Z D ≪≫ xiBackLetUnits X Y Z D := by
  have key := xiPeel_units_frame
      (P₀ := assocInv Y Z (X ⊗ D))
      (P₁ := (braid Y Z ⊗ₘ 𝟙 (X ⊗ D)))
      (c₃ := assoc Z Y (X ⊗ D))
      (c₃' := assocInv Z Y (X ⊗ D))
      (r := braid (Z ⊗ Y) (X ⊗ D))
      (d₇' := assocInv (X ⊗ D) Z Y)
      (d₇ := assoc (X ⊗ D) Z Y)
      (T₀ := (𝟙 (X ⊗ D) ⊗ₘ braid Z Y))
      (T₁ := assocInv (X ⊗ D) Y Z)
      (x₀ := (𝟙 Z ⊗ₘ assocInv Y X D))
      (x₁ := assocInv Z (Y ⊗ X) D)
      (x₀' := assoc Z (Y ⊗ X) D)
      (x₁' := (𝟙 Z ⊗ₘ assoc Y X D))
      (i := assocInv (Z ⊗ Y) X D)
      (i₀ := assoc (Z ⊗ Y) X D)
      (t₁ := (assocInv Z Y X ⊗ₘ 𝟙 D))
      (a₃ := (assoc Z Y X ⊗ₘ 𝟙 D))
      (y₀ := (assoc X D Z ⊗ₘ 𝟙 Y))
      (y₁ := assoc X (D ⊗ Z) Y)
      (y₀' := assocInv X (D ⊗ Z) Y)
      (y₁' := (assocInv X D Z ⊗ₘ 𝟙 Y))
      (j₀ := assoc X D (Z ⊗ Y))
      (j₁ := assocInv X D (Z ⊗ Y))
      (e₂ := (𝟙 X ⊗ₘ assocInv D Z Y))
      (w := (braid (Z ⊗ Y) X ⊗ₘ 𝟙 D))
      (aM := assoc X (Z ⊗ Y) D)
      (e₁ := (𝟙 X ⊗ₘ braid (Z ⊗ Y) D))
      (t₃ := (assocInv X Z Y ⊗ₘ 𝟙 D))
      (c₁ := assoc (X ⊗ Z) Y D)
      (c₂ := assoc X Z (Y ⊗ D))
      (dd := (𝟙 X ⊗ₘ assocInv Z Y D))
      (a₇ := (assoc X Z Y ⊗ₘ 𝟙 D))
      (q₁ := (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 D)))
      (q₂ := (𝟙 X ⊗ₘ braid (Y ⊗ Z) D))
      (q₃ := assocInv X D (Y ⊗ Z))
      (Pf := (𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 D))
      (Gt := ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 D) ≫ (assocInv X Y Z ⊗ₘ 𝟙 D) ≫ (assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫
          assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)
      (xiBackUnitsFront X Y Z D) (pentVar₁ Z Y X D).symm (xiBackFrontPent X Y Z D) (whiskerRightEquivUnit (assocUnit Z Y X) D).symm
      (assocUnit Z Y (X ⊗ D)).symm (assocCounit (Z ⊗ Y) X D).symm (xiBackUnitsBack X Y Z D) (pentVar₂ X D Z Y).symm
      (xiBackBackPent X Y Z D) (assocCounit (X ⊗ D) Z Y) (assocUnit X D (Z ⊗ Y)) (hexR (Z ⊗ Y) X D) (pentVar₃ X Z Y D)
      (xiBackMidPent X Y Z D) (whiskerRightEquivCounit (assocCounit X Z Y) D) (xiBackFrontPass X Y Z D) (xiBackTailA X Y Z D)
      (xiBackTailB X Y Z D)
      (xiBack_units_front X Y Z D) (xiBack_units_back X Y Z D) (xiBack_units_mid X Y Z D)
  ext
  rw [xiBack_square_units_left, xiBack_square_units_right, key]

end BraidedMonoidalBicategory

end Cattrace
