import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# The splitting cell (k1)/(w1) with a free strand

Toolkit for the level isomorphisms and the sorting lemmas of the three-block canonical forms (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`
v3.3 §2.1; registry `residue_design/BRICKS.md`): `Cattrace.ShadowDatum.k1` (`ShadowRearrangement`) and `Cattrace.ShadowDatum.w1`
(`ShadowThreeBlockOpeningCells`) split `(M ⊙ T_Y ⊙ N) ⊗ 𝟙 W` into its seven whiskered factors by six `tensorRightComp⁻¹`, with the strand `W` tied
to a shadow datum (`dR.dual`, `dX.dual`). The canonical openings and their sorting (S1 of `lem_three_block_openings_sort_top/bot`) split boxes
over strands that are no datum's dual, so the same cell is stated here with `W` FREE; `k1` and `w1` are its instances by `rfl`
(`k1_eq_w1Gen`, `w1_eq_w1Gen`). Namespace `Cattrace.ShadowDatum` (the cell takes a shadow datum), binder `[MonoidalBicategoryStruct B]`, the data class the
`ShadowDatum` structure lives in (six `tensorRightComp⁻¹` need nothing more). Source: Campbell–Ponto, proof of Proposition 6.11 (the splitting of the closed form).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory

section Free

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The splitting cell with a free strand `W`: `(M ⊙ T_Y ⊙ N) ⊗ 𝟙 W ≅ (M ⊗ 𝟙 W) ⊙ (L•_Y ⊗ 𝟙 W) ⊙ ((C'_Y ⊗ U_Y) ⊗ 𝟙 W) ⊙ (a_{Y,Y',Y} ⊗ 𝟙 W) ⊙
((U_Y ⊗ E'_Y) ⊗ 𝟙 W) ⊙ (R_Y ⊗ 𝟙 W) ⊙ (N ⊗ 𝟙 W)`, six `tensorRightComp⁻¹` (`k1 dR dS M N = w1Gen dR.dual dS M N`, `w1 dX dY M N = w1Gen dX.dual dY M N`). -/
def w1Gen (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (M ≫ (dY.T ≫ N)) ⊗ₘ 𝟙 W ≅
      (M ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫
        (assoc Y dY.dual Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫
        (runit Y ⊗ₘ 𝟙 W) ≫ (N ⊗ₘ 𝟙 W) :=
  ((tensorRightComp M (dY.T ≫ N) W).symm ≪≫
    whiskerLeftIso (M ⊗ₘ 𝟙 W)
      ((tensorRightComp dY.T N W).symm ≪≫
        whiskerRightIso
          ((tensorRightComp (lunitInv Y)
              ((dY.coev ⊗ₘ 𝟙 Y) ≫ (assoc Y dY.dual Y ≫ ((𝟙 Y ⊗ₘ dY.ev) ≫ runit Y))) W).symm ≪≫
            whiskerLeftIso (lunitInv Y ⊗ₘ 𝟙 W)
              ((tensorRightComp (dY.coev ⊗ₘ 𝟙 Y) (assoc Y dY.dual Y ≫ ((𝟙 Y ⊗ₘ dY.ev) ≫ runit Y)) W).symm ≪≫
                whiskerLeftIso ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)
                  ((tensorRightComp (assoc Y dY.dual Y) ((𝟙 Y ⊗ₘ dY.ev) ≫ runit Y) W).symm ≪≫
                    whiskerLeftIso (assoc Y dY.dual Y ⊗ₘ 𝟙 W)
                      (tensorRightComp (𝟙 Y ⊗ₘ dY.ev) (runit Y) W).symm)))
          (N ⊗ₘ 𝟙 W))) ≪⊗≫
    Iso.refl _

end Free

section Bridges

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `kappaLower`'s (k1) is the splitting cell at the strand `R'`. -/
theorem k1_eq_w1Gen {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R) :
    k1 dR dS M N = w1Gen dR.dual dS M N := rfl

/-- `innerOpen`'s (w1) is the splitting cell at the strand `X'`. -/
theorem w1_eq_w1Gen {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    w1 dX dY M N = w1Gen dX.dual dY M N := rfl

end Bridges

end Cattrace.ShadowDatum
