import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.PassCore

/-!
# Junction PEEL-BACK of brick TΞ, part `SquarePass`: the square of the step (x4), the modification axiom of `R_1`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
Closing input: `hexRVar₁_isModif (braid Y Z) (𝟙 X) (𝟙 D)` (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`), one instance.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (x4) of the junction PEEL-BACK.** `b_{(b_{Y,Z},U_{X⊗D})}` followed by the letter-level opening of `xiHalf₂Word₃ (X ⊗ D) Y Z` is the letter-level opening of `xiHalf₂Word₂ (X ⊗ D) Y Z` followed by `b_{(b_{Y,Z},U_X)} ⊗ D`.

Proof. Source: Stay, `ccb.tex`, the modification axiom of `R` l. 1142-1160, cited once, as `hexRVar₁_isModif (braid Y Z) (𝟙 X) (𝟙 D)`, in `xiBack_pass_core` (`…PeelBack.PassCore`; with `braidNat_natural` at the unit constraint `U_X ⊗ U_D ≅ U_{X⊗D}` and `whiskerNatLeft_id_eq_tlWhisk`): on the window `(b_{Y,Z} ⊗ (X ⊗ D)) ⊙ b_{Z⊗Y,X⊗D}` the pass of the unopened letter followed by `R_1(Y⊗Z,X,D)` is `R_1(Z⊗Y,X,D)`, the naturality of `a•` at `(b_{Y,Z},U_X,U_D)`, `b_{(b_{Y,Z},U_X)} ⊗ D` and the crossing `YZ` carried behind `D`. This is the hypothesis of the abstract frame `xiPeel_pass_frame` (`…PeelBack.PassFrame`: `π•⁻¹_{Y,Z,X,D}` in front and the cells of the crossing `ZY` behind act on other letters; three interchanges). The two sides of the square are the two routes of the frame at the letters of the junction (two framing coherence steps). -/
theorem xiBack_square_pass (X Y Z D : B) :
    xiHalf₂Pass (X ⊗ D) Y Z ≪≫ xiBackVert₃ X Y Z D = xiBackVert₂ X Y Z D ≪≫ xiBackLetPass X Y Z D := by
  have key := xiPeel_pass_frame (A := assocInv Y Z (X ⊗ D))
      (t := (𝟙 (X ⊗ D) ⊗ₘ braid Z Y) ≫ assocInv (X ⊗ D) Y Z)
      (pre' := (𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D))
      (Gt := ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 D) ≫ (assocInv X Y Z ⊗ₘ 𝟙 D) ≫ (assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫
          assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)
      (braidNat (braid Y Z) (𝟙 (X ⊗ D))).hom (hexRVar₁ (Z ⊗ Y) X D).hom (hexRVar₁ (Y ⊗ Z) X D).hom (xiBackFrontNat X Y Z D).hom
      (pentRev Y Z X D).inv (xiBackPass X D Y Z) (xiBackTail X Y Z D).hom (whiskerNatRight (braidNat (braid Y Z) (𝟙 X)) (𝟙 D)).hom
      (xiBack_pass_core X Y Z D)
  have key' := congrArg (fun t => (𝟙 (xiHalf₂Word₂ (X ⊗ D) Y Z) ⊗≫ t ⊗≫ 𝟙 (xiBackWord₃ X Y Z D) :
      xiHalf₂Word₂ (X ⊗ D) Y Z ⟶ xiBackWord₃ X Y Z D)) key
  ext
  refine Eq.trans ?_ (key'.trans ?_)
  · simp only [xiHalf₂Pass, xiBackVert₃, xiBackPass, xiBackTail, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · simp only [xiBackVert₂, xiBackLetPass, xiBackFrontNat, xiBackTail, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
