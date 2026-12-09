import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Brick G of the lower swaps residue (Σ), part `LHexFrames`: two frame identities of the hexagon variations

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part L; G2's plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3–§4, brick G; proved by G3 hand BN under the text protocol, 2026-12-02). Generic in three objects
of a monoidal bicategory with the braiding and its hexagon modifications (`[BraidedMonoidalBicategoryHexStructWeak B]`); no axiom of the braiding is used,
only the triangle identities of the associator's adjoint equivalence and the interchange law.

* `hexRVar₁_hom_eq_counit_unit X Y Z`: Stay's `R_1(X,Y,Z)` (`hexRVar₁`, `Weak/Braided.lean`) with its two insertions in the other order — the inverse
  counit of `a` at `(X,Y,Z)` first, then the unit at `(Y,Z,X)`, then `R_{X|Y,Z}` between the two `a•`. The form in which `R_1⁻¹` (the factor (x2)⁻¹ of
  `Ξ⁻¹`) meets the `R`-hexagon of the sylleptic axiom in counit form.
* `hexS_hexSVarFirst_eq_hexS_hexSVarLast X Y Z`: two consecutive `S`-hexagons on the word `a•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a•_{Z,X,Y} ⊙ b_{Z⊗X,Y} ⊙ a•_{Y,Z,X}`:
  `S_{X,Y|Z}` followed by the opening `S'_1(Z,X,Y)` (`hexSVarFirst`) of the second braiding equals `S_{Z,X|Y}` followed by the opening `S''_1(X,Y,Z)`
  (`hexSVarLast`) of the first — the two orders in which `Θ_L`'s steps L1, L2 and Breen's right route open the two block braidings. One right triangle
  of `a` at `(Z,X,Y)` (`assocUnit_assocCounit_right`), two interchanges.

Conventions as in `Weak/Braided.lean`: composition diagrammatic, `a = assoc`, `a• = assocInv`, `η^a = assocUnit`, `ε^a = assocCounit`, `b = braid`;
`⊗≫` inserts the associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section HexFrames

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- F2. `R_1(X,Y,Z)` with its two insertions in the other order: the counit of `a` at `(X,Y,Z)` first, then the unit at `(Y,Z,X)`, then `R`. -/
theorem hexRVar₁_hom_eq_counit_unit (X Y Z : B) :
    (hexRVar₁ X Y Z).hom =
      𝟙 _ ⊗≫ (assocCounit X Y Z).inv ▷ braid X (Y ⊗ Z) ⊗≫
        (assocInv X Y Z ≫ assoc X Y Z ≫ braid X (Y ⊗ Z)) ◁ (assocUnit Y Z X).hom ⊗≫
        assocInv X Y Z ◁ (hexR X Y Z).hom ▷ assocInv Y Z X ⊗≫ 𝟙 _ := by
  have ex := whisker_exchange (assocCounit X Y Z).inv (braid X (Y ⊗ Z) ◁ (assocUnit Y Z X).hom)
  simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  trans (𝟙 _ ⊗≫ (𝟙 _ ◁ (braid X (Y ⊗ Z) ◁ (assocUnit Y Z X).hom) ≫
      (assocCounit X Y Z).inv ▷ (braid X (Y ⊗ Z) ≫ assoc Y Z X ≫ assocInv Y Z X)) ⊗≫
      assocInv X Y Z ◁ (hexR X Y Z).hom ▷ assocInv Y Z X ⊗≫ 𝟙 _)
  · bicategory
  rw [ex]
  bicategory

/-- F1. Two consecutive `S`-hexagons: `S_{X,Y|Z}` then the opening `S'_1(Z,X,Y)` of the next braiding equals `S_{Z,X|Y}` first, then the opening
`S''_1(X,Y,Z)` (one right triangle of `a` at `(Z,X,Y)`, two interchanges). -/
theorem hexS_hexSVarFirst_eq_hexS_hexSVarLast (X Y Z : B) :
    (𝟙 _ ⊗≫ (hexS X Y Z).hom ▷ (braid (Z ⊗ X) Y ≫ assocInv Y Z X) ⊗≫
        hexSTgt X Y Z ◁ (hexSVarFirst Z X Y).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ braid (Z ⊗ X) Y ≫ assocInv Y Z X ⟶
          hexSTgt X Y Z ≫ assoc Z X Y ≫ hexSTgt Z X Y) =
      𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ (hexS Z X Y).hom ⊗≫
        (hexSVarLast X Y Z).hom ▷ hexSTgt Z X Y ⊗≫ 𝟙 _ := by
  have tri := assocUnit_assocCounit_right Z X Y
  have hTri : (assocCounit Z X Y).inv ▷ assocInv Z X Y =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ assocInv Z X Y ◁ (assocUnit Z X Y).hom ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono ((assocCounit Z X Y).hom ▷ assocInv Z X Y)]
    simp only [Category.assoc, inv_hom_whiskerRight, tri, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have ex1 := whisker_exchange (assocCounit Z X Y).inv (hexS Z X Y).hom
  have ex2 := whisker_exchange (hexS X Y Z).hom (hexSVarFirst Z X Y).hom
  have hSF : (hexSVarFirst Z X Y).hom =
      𝟙 _ ⊗≫ (assocUnit Z X Y).hom ▷ (braid (Z ⊗ X) Y ≫ assocInv Y Z X) ⊗≫ assoc Z X Y ◁ (hexS Z X Y).hom ⊗≫ 𝟙 _ := by
    simp only [hexSVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  symm
  trans (𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁
      (𝟙 _ ◁ (hexS Z X Y).hom ≫ (assocCounit Z X Y).inv ▷ hexSTgt Z X Y) ⊗≫
      (hexS X Y Z).hom ▷ (assoc Z X Y ≫ hexSTgt Z X Y) ⊗≫ 𝟙 _)
  · bicategory
  rw [ex1]
  trans (𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁
      (((assocCounit Z X Y).inv ▷ assocInv Z X Y) ▷ (braid (Z ⊗ X) Y ≫ assocInv Y Z X)) ⊗≫
      (assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ assoc Z X Y) ◁ (hexS Z X Y).hom ⊗≫
      (hexS X Y Z).hom ▷ (assoc Z X Y ≫ hexSTgt Z X Y) ⊗≫ 𝟙 _)
  · bicategory
  rw [hTri]
  trans (𝟙 _ ⊗≫ (hexSSrc X Y Z ◁ (hexSVarFirst Z X Y).hom ≫
      (hexS X Y Z).hom ▷ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X))) ⊗≫ 𝟙 _)
  · rw [hSF]; bicategory
  rw [ex2]
  bicategory

end HexFrames

end BraidedMonoidalBicategory

end Cattrace
