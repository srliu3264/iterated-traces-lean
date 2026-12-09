import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAShapes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBTools

/-! # `XiLAssemblyCoreSegBShapes`: the ten-letter regrouping shapes and the ladder glue of SEG-B (bicategory-generic)

G2 hand (hand-off from the G3 left holder), 2026-10-31; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBShapes`
(prefix `xlc_`; no `sorry`). SEG-A's `XiLAssemblyCoreSegAShapes` for a block of TEN letters `b₁ ≫ (b₂ ≫ … (b₁₀ ≫ R))` (the braid block
`G1 G2a G2b s2 … s8` of `g1eBOpen39`, `xcLS1_Word39b` and the reordered chain) against the frames whose block is one factor `blk ≫ R`
(`xlc_frameT`, `xlc_frameEPc`, `xra_frameOf`): `xlc_reg10` is the nine inverse associators of `xlc_openT_B`/`xlc_regroup39`, `xlc_regZ10 Z R`
the regrouping followed by the identification `Z` of the block, shape Q (`xlc_shQ10`, `xlc_shQ10Z`) a cell on the rest after the block, shape P is
G2's `xlc_passBefore`, `xlc_rho0_gen10` is `xlc_openT_B ≪≫ xlc_whiskT r` as one regrouping; the glue `xlc_glue` (SEG-A), `xlc_glue10` (ten left
steps against one right cell), `xlc_glue2x2` (two against two), `xlc_glueEnd3` (the three end steps against the frozen end regrouping); `xlc_shQ10_3`, `xlc_end5`, `xlc_wl_eq5`, `xlc_end_of` for the end square. -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- The nine inverse associators regrouping a ten-letter block nested in the rest `R` (the inner cell of `xlc_openT_B` and `xlc_regroup39`). -/
abbrev xlc_reg10 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : C} (b₁ : x₀ ⟶ x₁) (b₂ : x₁ ⟶ x₂) (b₃ : x₂ ⟶ x₃) (b₄ : x₃ ⟶ x₄) (b₅ : x₄ ⟶ x₅) (b₆ : x₅ ⟶ x₆) (b₇ : x₆ ⟶ x₇) (b₈ : x₇ ⟶ x₈) (b₉ : x₈ ⟶ x₉) (b₁₀ : x₉ ⟶ x₁₀) (R : x₁₀ ⟶ y) :
    b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀ ≫ R))))))))) ≅ (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) ≫ R :=
  whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ ((α_ b₉ b₁₀ R).symm) ≪≫ (α_ b₈ (b₉ ≫ (b₁₀)) R).symm) ≪≫ (α_ b₇ (b₈ ≫ (b₉ ≫ (b₁₀))) R).symm) ≪≫ (α_ b₆ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))) R).symm) ≪≫ (α_ b₅ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))) R).symm) ≪≫ (α_ b₄ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))) R).symm) ≪≫ (α_ b₃ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))))) R).symm) ≪≫ (α_ b₂ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))) R).symm) ≪≫ (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))))))) R).symm

/-- The regrouping of the ten letters followed by their identification `Z` with one 1-cell `blk`. -/
abbrev xlc_regZ10 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {blk : x₀ ⟶ x₁₀}
    (Z : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))))))) ≅ blk) (R : x₁₀ ⟶ y) : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀ ≫ R))))))))) ≅ blk ≫ R :=
  xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R ≪≫ whiskerRightIso Z R

/-- The naturality of the inverse associator in its last argument, as isos (Mathlib's `associator_inv_naturality_right`). -/
theorem xlc_assocNat_wl {a x y z : C} (b : a ⟶ x) (c : x ⟶ y) {R R' : y ⟶ z} (D : R ≅ R') :
    whiskerLeftIso b (whiskerLeftIso c D) ≪≫ (α_ b c R').symm = (α_ b c R).symm ≪≫ whiskerLeftIso (b ≫ c) D := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]; exact associator_inv_naturality_right b c D.hom

/-- One letter of the regrouping: if a cell `W` on the rest commutes with the regrouping `ρ` of the later letters, its whisker by one
more letter `b` commutes with `whiskerLeftIso b ρ ≪≫ (α_ b blk R).symm`. -/
theorem xlc_regStep {a x y z : C} (b : a ⟶ x) {u u' : x ⟶ z} {blk : x ⟶ y} {R R' : y ⟶ z} {D : R ≅ R'}
    {W : u ≅ u'} {ρ : u ≅ blk ≫ R} {ρ' : u' ≅ blk ≫ R'} (ih : W ≪≫ ρ' = ρ ≪≫ whiskerLeftIso blk D) :
    whiskerLeftIso b W ≪≫ (whiskerLeftIso b ρ' ≪≫ (α_ b blk R').symm) =
      (whiskerLeftIso b ρ ≪≫ (α_ b blk R).symm) ≪≫ whiskerLeftIso (b ≫ blk) D := by
  rw [← Iso.trans_assoc, xra_wL_trans, ih, ← xra_wL_trans, Iso.trans_assoc, xlc_assocNat_wl]
  simp only [Iso.trans_assoc]

/-- The whisker exchange, as isos: a cell on the rest and a cell on the block commute. -/
theorem xlc_wl_wr_exchange {a x z : C} {blk blk' : a ⟶ x} (Z : blk ≅ blk') {R R' : x ⟶ z} (D : R ≅ R') :
    whiskerLeftIso blk D ≪≫ whiskerRightIso Z R' = whiskerRightIso Z R ≪≫ whiskerLeftIso blk' D := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]; exact whisker_exchange Z.hom D.hom

/-- **Shape Q**: a cell `D` on the rest after the block commutes with the regrouping (pure form). -/
theorem xlc_shQ10 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {R R' : x₁₀ ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (D)))))))))) ≪≫ xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R' =
      xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) D :=
  xlc_regStep b₁ (xlc_regStep b₂ (xlc_regStep b₃ (xlc_regStep b₄ (xlc_regStep b₅ (xlc_regStep b₆ (xlc_regStep b₇ (xlc_regStep b₈ (xlc_assocNat_wl b₉ b₁₀ D))))))))

/-- **Shape Q** with the identification of the block. -/
theorem xlc_shQ10Z {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {blk : x₀ ⟶ x₁₀} (Z : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))))))) ≅ blk)
    {R R' : x₁₀ ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (D)))))))))) ≪≫ xlc_regZ10 Z R' = xlc_regZ10 Z R ≪≫ whiskerLeftIso blk D := by
  rw [xlc_regZ10, xlc_regZ10, ← Iso.trans_assoc, xlc_shQ10, Iso.trans_assoc, xlc_wl_wr_exchange]
  simp only [xlc_reg10, Iso.trans_assoc]

/-- The opening regrouping followed by a whiskered identification of the block is one regrouping (`xlc_openT_B ≪≫ xlc_whiskT r`), at depth six. -/
theorem xlc_rho0_gen10 {c₀ c₁ c₂ c₃ c₄ c₅ x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : C} (f₁ : c₀ ⟶ c₁) (f₂ : c₁ ⟶ c₂) (f₃ : c₂ ⟶ c₃) (f₄ : c₃ ⟶ c₄) (f₅ : c₄ ⟶ c₅)
    (f₆ : c₅ ⟶ x₀) {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {g g' : x₀ ⟶ x₁₀}
    (e : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))))))) ≅ g) (r : g ≅ g') (R : x₁₀ ⟶ y) :
    whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ (xlc_regZ10 e R)))))) ≪≫
      whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ (whiskerRightIso r R)))))) =
    whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ (xlc_regZ10 (e ≪≫ r) R)))))) := by
  simp only [xra_wL_trans, xlc_regZ10, xlc_reg10, Iso.trans_assoc, xra_wR_trans]

/-- **Shape Q** for three consecutive cells on the rest (`xlc_shQ10` split by the whisker algebra). -/
theorem xlc_shQ10_3 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {R₀ R₁ R₂ R₃ : x₁₀ ⟶ y} (D₁ : R₀ ≅ R₁) (D₂ : R₁ ≅ R₂) (D₃ : R₂ ≅ R₃) :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (D₁)))))))))) ≪≫ whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (D₂)))))))))) ≪≫ whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (D₃)))))))))) ≪≫ xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R₃ =
      xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R₀ ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) D₁ ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) D₂ ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) D₃ := by
  have h := xlc_shQ10 (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) (b₅ := b₅) (b₆ := b₆) (b₇ := b₇) (b₈ := b₈) (b₉ := b₉) (b₁₀ := b₁₀) (D₁ ≪≫ D₂ ≪≫ D₃)
  simpa only [← xra_wL_trans, Iso.trans_assoc] using h

/-- **The end of the chain**: the three passes `d₁, d₂, d₃` on the rest (at depths 2, 1, 0 after the block), the regrouping, and the nested
inverse passes (`xlc_c7ToEnd`'s shape `E₁ ≪≫ whiskerLeftIso u (E₂ ≪≫ whiskerLeftIso v E₃)` on the grouped frame) compose to the regrouping of
the start. -/
theorem xlc_end5 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ p q y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {u : x₁₀ ⟶ p} {v : p ⟶ q} {r₀ r₁ : q ⟶ y} {r₂ : p ⟶ y} {R₃ : x₁₀ ⟶ y}
    (d₁ : r₀ ≅ r₁) (d₂ : v ≫ r₁ ≅ r₂) (d₃ : u ≫ r₂ ≅ R₃) {E₁ : R₃ ≅ u ≫ r₂} {E₂ : r₂ ≅ v ≫ r₁} {E₃ : r₁ ≅ r₀}
    (h₁ : E₁ = d₃.symm) (h₂ : E₂ = d₂.symm) (h₃ : E₃ = d₁.symm) :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (whiskerLeftIso u (whiskerLeftIso v d₁))))))))))) ≪≫ whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (whiskerLeftIso u d₂)))))))))) ≪≫ whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆ (whiskerLeftIso b₇ (whiskerLeftIso b₈ (whiskerLeftIso b₉ (whiskerLeftIso b₁₀ (d₃)))))))))) ≪≫
        xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R₃ ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) (E₁ ≪≫ whiskerLeftIso u (E₂ ≪≫ whiskerLeftIso v E₃)) =
      xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ (u ≫ (v ≫ r₀)) := by
  subst h₁ h₂ h₃
  have h := xlc_shQ10_3 (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) (b₅ := b₅) (b₆ := b₆) (b₇ := b₇) (b₈ := b₈) (b₉ := b₉) (b₁₀ := b₁₀) (whiskerLeftIso u (whiskerLeftIso v d₁)) (whiskerLeftIso u d₂) d₃
  have e : whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) (d₃.symm ≪≫ whiskerLeftIso u (d₂.symm ≪≫ whiskerLeftIso v d₁.symm)) =
      (whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) (whiskerLeftIso u (whiskerLeftIso v d₁)) ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) (whiskerLeftIso u d₂) ≪≫
        whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) d₃).symm := by
    simp only [Iso.trans_symm, xra_wL_symm, xra_wL_trans, Iso.trans_assoc]
  rw [e]
  have h' := congrArg (fun z => z ≪≫ (whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) (whiskerLeftIso u (whiskerLeftIso v d₁)) ≪≫
    whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) (whiskerLeftIso u d₂) ≪≫ whiskerLeftIso (b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀)))))))))) d₃).symm) h
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h'

/-- A five-against-one equation under a left whisker. -/
theorem xlc_wl_eq5 {a b c : C} (u : a ⟶ b) {f₀ f₁ f₂ f₃ f₄ f₅ : b ⟶ c} {A : f₀ ≅ f₁} {B : f₁ ≅ f₂} {Cc : f₂ ≅ f₃} {Dd : f₃ ≅ f₄} {E : f₄ ≅ f₅}
    {F : f₀ ≅ f₅} (h : A ≪≫ B ≪≫ Cc ≪≫ Dd ≪≫ E = F) :
    whiskerLeftIso u A ≪≫ whiskerLeftIso u B ≪≫ whiskerLeftIso u Cc ≪≫ whiskerLeftIso u Dd ≪≫ whiskerLeftIso u E = whiskerLeftIso u F := by
  simp only [xra_wL_trans]; rw [h]


end Generic

section Ladder
variable {D : Type u} [Category.{v} D]

/-- The ladder: ten left steps against one right cell. -/
theorem xlc_glue10 {X Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y Y' Z W : D} {L₁ : X ≅ Y₁} {L₂ : Y₁ ≅ Y₂} {L₃ : Y₂ ≅ Y₃} {L₄ : Y₃ ≅ Y₄} {L₅ : Y₄ ≅ Y₅}
    {L₆ : Y₅ ≅ Y₆} {L₇ : Y₆ ≅ Y₇} {L₈ : Y₇ ≅ Y₈} {L₉ : Y₈ ≅ Y₉} {L₁₀ : Y₉ ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R : Y' ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ L₄ ≪≫ L₅ ≪≫ L₆ ≪≫ L₇ ≪≫ L₈ ≪≫ L₉ ≪≫ L₁₀ ≪≫ ρ₁ = ρ₀ ≪≫ R) (ih : Rest = ρ₁ ≪≫ Tail) :
    L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ L₄ ≪≫ L₅ ≪≫ L₆ ≪≫ L₇ ≪≫ L₈ ≪≫ L₉ ≪≫ L₁₀ ≪≫ Rest = ρ₀ ≪≫ R ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc ρ₀ R Tail, ← h]; simp only [Iso.trans_assoc]

/-- The ladder: two left steps against two right cells. -/
theorem xlc_glue2x2 {X Y₁ Y Y' Z₁ Z W : D} {L₁ : X ≅ Y₁} {L₂ : Y₁ ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z}
    {Tail : Z ≅ W} {ρ₁ : Y ≅ Z} (h : L₁ ≪≫ L₂ ≪≫ ρ₁ = ρ₀ ≪≫ R₁ ≪≫ R₂) (ih : Rest = ρ₁ ≪≫ Tail) :
    L₁ ≪≫ L₂ ≪≫ Rest = ρ₀ ≪≫ R₁ ≪≫ R₂ ≪≫ Tail := by
  rw [ih]
  have e : L₁ ≪≫ L₂ ≪≫ ρ₁ ≪≫ Tail = (ρ₀ ≪≫ R₁ ≪≫ R₂) ≪≫ Tail := by rw [← h]; simp only [Iso.trans_assoc]
  rw [e]; simp only [Iso.trans_assoc]

/-- The ladder's end: the three last steps against the end cell, with the frozen end regrouping `ρ₁` moved to the right. -/
theorem xlc_glueEnd3 {X Y₁ Y₂ Y Y' Z : D} {L₁ : X ≅ Y₁} {L₂ : Y₁ ≅ Y₂} {L₃ : Y₂ ≅ Y} {ρ₀ : X ≅ Y'} {R : Y' ≅ Z} {ρ₁ : Y ≅ Z}
    (h : L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ ρ₁ = ρ₀ ≪≫ R) : L₁ ≪≫ L₂ ≪≫ L₃ = ρ₀ ≪≫ R ≪≫ ρ₁.symm := by
  rw [← Iso.trans_assoc ρ₀ R, ← h]; simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The end square from the five-chain identity: `A ≪≫ B ≪≫ C ≪≫ D ≪≫ E = F` gives `A ≪≫ B ≪≫ C ≪≫ D = F ≪≫ E⁻¹`. -/
theorem xlc_end_of {X₀ X₁ X₂ X₃ X₄ X₅ : D} {A : X₀ ≅ X₁} {B : X₁ ≅ X₂} {Cc : X₂ ≅ X₃} {Dd : X₃ ≅ X₄} {E : X₄ ≅ X₅} {F : X₀ ≅ X₅}
    (h : A ≪≫ B ≪≫ Cc ≪≫ Dd ≪≫ E = F) : A ≪≫ B ≪≫ Cc ≪≫ Dd = F ≪≫ E.symm := by
  rw [← h]; simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end Ladder

end TwoDualizableData
end Cattrace
