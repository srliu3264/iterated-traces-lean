import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBShapes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafShapes
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafLadder

/-!
# Shapes for the conjugation ladders with a nested slot (RESIDUES, SCOPE_CONJ.md §5: `rcL_conjG1sB`)

Generic over a bicategory `C` (the whisker-exchange shapes) or a category `D` (the chain tools): the regrouping of six letters
(`xlc_reg6`, `xlc_shQ6`), shape P for one letter against six (`xlc_sqP_1_6f`: the slot event before the step's window, opened into six
events), the chain tool of the far-commutation reorderings (`xlc_chain_pre`; the swap is the landed `xlc_swap_in`) and the glue of a slotted step
against a segment of 0, 3, 4 or 6 opened steps (`xlc_glueR1`, `xlc_glueR3`, `xlc_glueR4`, `xlc_glueR6`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

section Shapes
variable {C : Type u} [Bicategory.{w, v} C]

/-- Six letters regrouped before the rest (as `xlc_reg4`). -/
abbrev xlc_reg6 {x0 x1 x2 x3 x4 x5 x6 y : C} (b1 : x0 ⟶ x1) (b2 : x1 ⟶ x2) (b3 : x2 ⟶ x3) (b4 : x3 ⟶ x4) (b5 : x4 ⟶ x5) (b6 : x5 ⟶ x6) (R : x6 ⟶ y) :
    b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ R))))) ≅ (b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ b6))))) ≫ R :=
  whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (α_ b5 b6 R).symm ≪≫ (α_ b4 (b5 ≫ b6) R).symm) ≪≫
    (α_ b3 (b4 ≫ (b5 ≫ b6)) R).symm) ≪≫ (α_ b2 (b3 ≫ (b4 ≫ (b5 ≫ b6))) R).symm) ≪≫ (α_ b1 (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ b6)))) R).symm

/-- Shape Q for six letters: a cell on the rest commutes with the regrouping. -/
theorem xlc_shQ6 {x0 x1 x2 x3 x4 x5 x6 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {b5 : x4 ⟶ x5} {b6 : x5 ⟶ x6} {R R' : x6 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (D)))))) ≪≫ xlc_reg6 b1 b2 b3 b4 b5 b6 R' =
      xlc_reg6 b1 b2 b3 b4 b5 b6 R ≪≫ whiskerLeftIso (b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ b6))))) D :=
  xlc_regStep b1 (xlc_regStep b2 (xlc_regStep b3 (xlc_regStep b4 (xlc_assocNat_wl b5 b6 D))))

/-- **Shape P (1 vs 6)**: the slot event `b1` opened into six events (`Z`), followed by the flattening; a cell `D` on the rest commutes. -/
theorem xlc_sqP_1_6f {x0 x6 y : C} {b1 : x0 ⟶ x6} {z1 z2 z3 z4 z5 : C} {c1 : x0 ⟶ z1} {c2 : z1 ⟶ z2} {c3 : z2 ⟶ z3} {c4 : z3 ⟶ z4} {c5 : z4 ⟶ z5} {c6 : z5 ⟶ x6}
    (Z : b1 ≅ c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ c6))))) {R R' : x6 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 D ≪≫ (whiskerRightIso Z R' ≪≫ (xlc_reg6 c1 c2 c3 c4 c5 c6 R').symm) =
      (whiskerRightIso Z R ≪≫ (xlc_reg6 c1 c2 c3 c4 c5 c6 R).symm) ≪≫
        whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (D)))))) := by
  have hc : whiskerLeftIso (c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ c6))))) D ≪≫ (xlc_reg6 c1 c2 c3 c4 c5 c6 R').symm =
      (xlc_reg6 c1 c2 c3 c4 c5 c6 R).symm ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (D)))))) :=
    xlc_flip (xlc_shQ6 D)
  have hx := xlc_wl_wr_exchange Z D
  have hc' := congrArg Iso.hom hc; have hx' := congrArg Iso.hom hx
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hc' hx'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% hx', hc']

end Shapes

section Chains
variable {D : Type*} [Category D]

/-- An equation of chains under one more leading cell. -/
theorem xlc_chain_pre {W X Y : D} {a : W ≅ X} {c c' : X ≅ Y} (h : c = c') : a ≪≫ c = a ≪≫ c' := by rw [h]

/-- Glue: a slotted step against NO opened step (a cast step of the slotted route). -/
theorem xlc_glueR1 {X Y Y' W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {Tail : Y' ≅ W} {ρ₁ : Y ≅ Y'}
    (h : L ≪≫ ρ₁ = ρ₀) (ih : Rest = ρ₁ ≪≫ Tail) : L ≪≫ Rest = ρ₀ ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc, h]

/-- Glue: a slotted step against three opened steps. -/
theorem xlc_glueR3 {X Y Y' Z₁ Z₂ Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z₂} {R₃ : Z₂ ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L ≪≫ ρ₁ = ρ₀ ≪≫ (R₁ ≪≫ (R₂ ≪≫ R₃))) (ih : Rest = ρ₁ ≪≫ Tail) : L ≪≫ Rest = ρ₀ ≪≫ (R₁ ≪≫ (R₂ ≪≫ (R₃ ≪≫ Tail))) := by
  rw [ih, ← Iso.trans_assoc, h]; simp only [Iso.trans_assoc]

/-- Glue: a slotted step against four opened steps. -/
theorem xlc_glueR4 {X Y Y' Z₁ Z₂ Z₃ Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z₂} {R₃ : Z₂ ≅ Z₃} {R₄ : Z₃ ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L ≪≫ ρ₁ = ρ₀ ≪≫ (R₁ ≪≫ (R₂ ≪≫ (R₃ ≪≫ R₄)))) (ih : Rest = ρ₁ ≪≫ Tail) : L ≪≫ Rest = ρ₀ ≪≫ (R₁ ≪≫ (R₂ ≪≫ (R₃ ≪≫ (R₄ ≪≫ Tail)))) := by
  rw [ih, ← Iso.trans_assoc, h]; simp only [Iso.trans_assoc]

/-- Glue: a slotted step against six opened steps. -/
theorem xlc_glueR6 {X Y Y' Z₁ Z₂ Z₃ Z₄ Z₅ Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z₂} {R₃ : Z₂ ≅ Z₃} {R₄ : Z₃ ≅ Z₄} {R₅ : Z₄ ≅ Z₅} {R₆ : Z₅ ≅ Z}
    {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L ≪≫ ρ₁ = ρ₀ ≪≫ (R₁ ≪≫ (R₂ ≪≫ (R₃ ≪≫ (R₄ ≪≫ (R₅ ≪≫ R₆)))))) (ih : Rest = ρ₁ ≪≫ Tail) :
    L ≪≫ Rest = ρ₀ ≪≫ (R₁ ≪≫ (R₂ ≪≫ (R₃ ≪≫ (R₄ ≪≫ (R₅ ≪≫ (R₆ ≪≫ Tail)))))) := by
  rw [ih, ← Iso.trans_assoc, h]; simp only [Iso.trans_assoc]

end Chains

end TwoDualizableData
end Cattrace
