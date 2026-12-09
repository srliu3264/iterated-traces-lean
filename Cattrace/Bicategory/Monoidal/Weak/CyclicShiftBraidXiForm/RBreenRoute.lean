import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# Breen's equation: the second-slot route against the first-slot slide

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part R = brick G″ of the
residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`; G3 hand GR for G2 under the text protocol, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3). Source: Stay's Breen axiom (`literature/stay-compact-closed-bicategories/src/ccb.tex`
l. 1793-1940; the field `BraidedMonoidalBicategoryWeak.breen`, `Cattrace.Bicategory.Monoidal.Weak.Braided`).

The half `Θ_R` of `cyclicShiftBraid` turns the crossings `(b_{X,Y} ⊗ Z) ⊙ b_{Y⊗X,Z}` (three strands fully reversed) into `(X ⊗ b_{Y,Z}) ⊙ b_{X,Z⊗Y}` by
opening the block braiding with `S_1(Y,X,Z)` (`hexSVar₁`, its step R4), closing the first five letters with `R_1(X,Y,Z)⁻¹` (`hexRVar₁`, its step R5 with
the two cancellations) and sliding by the second-slot naturality `b_{(U_X, b_{Y,Z})}⁻¹` (R6). The three-block cell `Ξ` does it through the first-slot
naturality `b_{(b_{X,Y}, U_Z)}`, `S''_1(X,Y,Z)` (`hexSVarLast`) and `R_1(X,Z,Y)⁻¹`. Breen's axiom says the two agree:

* `breen_sndRoute_eq_fstSlide X Y Z`: as 2-cells `a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ b_{Y⊗X,Z} ⟶ (X ⊗ b_{Y,Z}) ⊙ b_{X,Z⊗Y} ⊙ a_{Z,Y,X}`,
  `S_1(Y,X,Z) ; R_1(X,Y,Z)⁻¹ ; b_{(U_X,b_{Y,Z})}⁻¹  =  ε_{a,(Z,Y,X)}⁻¹ ; b_{(b_{X,Y},U_Z)} ; S''_1(X,Y,Z) ; R_1(X,Z,Y)⁻¹`.

**Proof.** `S_1(Y,X,Z)` is the insertion `ε_{a,(Z,Y,X)}⁻¹` followed by `S'_1(Y,X,Z)` (`hexSVarFirst`), by definition. Insert `R_1(X,Z,Y) ; R_1(X,Z,Y)⁻¹` at the
end: the cells `R_1(X,Y,Z)⁻¹`, `b_{(U_X,b_{Y,Z})}⁻¹`, `R_1(X,Z,Y)` are the left side of the field `breen X Y Z`; its right side is `S'_1(Y,X,Z)⁻¹`,
`b_{(b_{X,Y},U_Z)}`, `S''_1(X,Y,Z)`, and `S'_1 ; S'_1⁻¹` cancels. No triangle identity; the glue is `bicategory`. Binder `[BraidedMonoidalBicategoryWeak B]`.
Edge check: `X = Y = Z` is a non-trivial instance over weak `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **Breen's equation, the second-slot route against the first-slot slide** (helper of `cyclicShiftBraidR_eq_xi_syllepsis`): on
`a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ b_{Y⊗X,Z}`, the route `S_1(Y,X,Z)`, `R_1(X,Y,Z)⁻¹`, `b_{(U_X,b_{Y,Z})}⁻¹` equals the route `ε_{a,(Z,Y,X)}⁻¹`, `b_{(b_{X,Y},U_Z)}`,
`S''_1(X,Y,Z)`, `R_1(X,Z,Y)⁻¹`, both ending at `(X ⊗ b_{Y,Z}) ⊙ b_{X,Z⊗Y} ⊙ a_{Z,Y,X}`. The field `breen X Y Z` with two cancellations; the proof is in the
module docstring. -/
theorem breen_sndRoute_eq_fstSlide (X Y Z : B) :
    𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
      (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (hexSVar₁ Y X Z).hom ⊗≫
      (hexRVar₁ X Y Z).inv ▷ ((braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
      (braidNat (𝟙 X) (braid Y Z)).inv ▷ assoc Z Y X ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) =
    𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
      (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ (assocCounit Z Y X).inv ⊗≫
      assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ (assocInv Z Y X ≫ assoc Z Y X)) ⊗≫
      (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ assoc Z Y X) ⊗≫
      (𝟙 X ⊗ₘ braid Y Z) ◁ ((hexRVar₁ X Z Y).inv ▷ assoc Z Y X) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) := by
  have hb := BraidedMonoidalBicategoryWeak.breen X Y Z
  calc _ = 𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ (assocCounit Z Y X).inv ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((hexSVarFirst Y X Z).hom ▷ assoc Z Y X) ⊗≫
          (hexRVar₁ X Y Z).inv ▷ ((braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
          (braidNat (𝟙 X) (braid Y Z)).inv ▷ assoc Z Y X ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) := by
          simp only [hexSVar₁, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ (assocCounit Z Y X).inv ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((hexSVarFirst Y X Z).hom ▷ assoc Z Y X) ⊗≫
          (hexRVar₁ X Y Z).inv ▷ ((braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
          (braidNat (𝟙 X) (braid Y Z)).inv ▷ assoc Z Y X ⊗≫
          (𝟙 X ⊗ₘ braid Y Z) ◁ (((hexRVar₁ X Z Y).hom ≫ (hexRVar₁ X Z Y).inv) ▷ assoc Z Y X) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) := by
          rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ (assocCounit Z Y X).inv ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((hexSVarFirst Y X Z).hom ▷ assoc Z Y X) ⊗≫
          (𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
          (hexRVar₁ X Y Z).inv ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
          (braidNat (𝟙 X) (braid Y Z)).inv ⊗≫
          (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).hom ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ▷ assoc Z Y X ⊗≫
          (𝟙 X ⊗ₘ braid Y Z) ◁ ((hexRVar₁ X Z Y).inv ▷ assoc Z Y X) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) := by
          bicategory
    _ = 𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ (assocCounit Z Y X).inv ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((hexSVarFirst Y X Z).hom ▷ assoc Z Y X) ⊗≫
          (𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
          assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst Y X Z).inv ⊗≫
          assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ assocInv Z Y X) ⊗≫
          (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ▷ assoc Z Y X ⊗≫
          (𝟙 X ⊗ₘ braid Y Z) ◁ ((hexRVar₁ X Z Y).inv ▷ assoc Z Y X) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) := by
          rw [hb]
    _ = 𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ (assocCounit Z Y X).inv ⊗≫
          (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (((hexSVarFirst Y X Z).hom ≫ (hexSVarFirst Y X Z).inv) ▷ assoc Z Y X) ⊗≫
          assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ (assocInv Z Y X ≫ assoc Z Y X)) ⊗≫
          (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ assoc Z Y X) ⊗≫
          (𝟙 X ⊗ₘ braid Y Z) ◁ ((hexRVar₁ X Z Y).inv ▷ assoc Z Y X) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≫ assoc Z Y X) := by
          bicategory
    _ = _ := by
          rw [Iso.hom_inv_id]; bicategory

end BraidedMonoidalBicategory

end Cattrace
