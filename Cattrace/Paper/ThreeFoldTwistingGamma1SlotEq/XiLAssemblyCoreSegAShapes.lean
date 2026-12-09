import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame

/-! # `XiLAssemblyCoreSegAShapes`: the two regrouping-naturality shapes and the ladder glue (bicategory-generic)

G3 left holder of `gamma1Slot_xi`, 2026-10-30 (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAShapes`; prefix `xlc_`;
no `sorry`). The lemmas SEG-A (and SEG-L, SEG-B's right side) need to compare an event pass written on a word whose braid block is FOUR factors
`b₁ ≫ (b₂ ≫ (b₄ ≫ (b₃ ≫ R)))` (G4's engine words) with the same pass written on the word whose block is ONE factor `blk ≫ R` (the frames
`xlc_frameT`, `xiRWordA`): the regrouping `xlc_regZ Z R` (the three inverse associators of `xlc_openT_A`, then the identification `Z` of the block)
commutes with every cell on factors disjoint from the block. Everything here holds in any bicategory; the imports bring the shared generic lemmas of G2 and the right tree.

* shape Q (`xlc_shQ`): a cell `D` on the rest `R` AFTER the block — `whisker_exchange` + the naturality of the three associators in their last argument;
* shape P is G2's `xlc_passBefore` (XiLAssemblyCoreSegLTools), whiskering of a square G2's `xlc_wl_sq`, the whisker algebra `xra_wL_trans`/`xra_wR_trans`
  (XiRAssemblyFrame): imported, not restated;
* the ladder: `xlc_glue` (one square and the rest of the ladder), `xlc_glue4` (a block of four left steps against one right cell), `xlc_assoc16`
  (`g1eACarry35`'s sixteen factors re-associated into the chain), `xlc_ladder` (the whole SEG-A ladder over abstract isos, one `exact`),
  `xlc_rho0_gen` (`xlc_openT_A ≪≫ xlc_whiskT r` is one regrouping). -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- The three inverse associators regrouping a four-letter block nested in the rest `R` (the inner cell of `xlc_openT_A`). -/
abbrev xlc_reg4 {x₀ x₁ x₂ x₃ x₄ y : C} (b₁ : x₀ ⟶ x₁) (b₂ : x₁ ⟶ x₂) (b₄ : x₂ ⟶ x₃) (b₃ : x₃ ⟶ x₄) (R : x₄ ⟶ y) :
    b₁ ≫ (b₂ ≫ (b₄ ≫ (b₃ ≫ R))) ≅ (b₁ ≫ (b₂ ≫ (b₄ ≫ b₃))) ≫ R :=
  whiskerLeftIso b₁ (whiskerLeftIso b₂ (α_ b₄ b₃ R).symm ≪≫ (α_ b₂ (b₄ ≫ b₃) R).symm) ≪≫ (α_ b₁ (b₂ ≫ (b₄ ≫ b₃)) R).symm

/-- The regrouping of the block followed by its identification `Z` with one 1-cell `blk` (the association of `xlc_openT_A`'s body:
`(whiskerLeftIso b₁ (…) ≪≫ (α_ …).symm) ≪≫ whiskerRightIso Z R`). -/
abbrev xlc_regZ {x₀ x₁ x₂ x₃ x₄ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₄ : x₂ ⟶ x₃} {b₃ : x₃ ⟶ x₄} {blk : x₀ ⟶ x₄}
    (Z : b₁ ≫ (b₂ ≫ (b₄ ≫ b₃)) ≅ blk) (R : x₄ ⟶ y) : b₁ ≫ (b₂ ≫ (b₄ ≫ (b₃ ≫ R))) ≅ blk ≫ R :=
  xlc_reg4 b₁ b₂ b₄ b₃ R ≪≫ whiskerRightIso Z R

/-- **Shape Q**: a cell `D` on the rest after the block commutes with the regrouping. -/
theorem xlc_shQ {x₀ x₁ x₂ x₃ x₄ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₄ : x₂ ⟶ x₃} {b₃ : x₃ ⟶ x₄} {blk : x₀ ⟶ x₄}
    (Z : b₁ ≫ (b₂ ≫ (b₄ ≫ b₃)) ≅ blk) {R R' : x₄ ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₄ (whiskerLeftIso b₃ D))) ≪≫ xlc_regZ Z R' =
      xlc_regZ Z R ≪≫ whiskerLeftIso blk D := by
  ext
  simp only [xlc_regZ, xlc_reg4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc b₁ (α_ b₂ (b₄ ≫ b₃) R).inv ((b₂ ≫ b₄ ≫ b₃) ◁ D.hom), ← associator_inv_naturality_right, whiskerLeft_comp,
    Category.assoc, ← whiskerLeft_comp_assoc b₁ (b₂ ◁ (α_ b₄ b₃ R).inv) (b₂ ◁ (b₄ ≫ b₃) ◁ D.hom), ← whiskerLeft_comp b₂,
    ← associator_inv_naturality_right, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]

end Generic

section Ladder
variable {D : Type u} [Category.{v} D]   -- the hom-category `unitObj B ⟶ unitObj B` in the application

/-- The ladder: one square `L ≪≫ ρ₁ = ρ₀ ≪≫ R` glued to the rest `Rest = ρ₁ ≪≫ Tail`. -/
theorem xlc_glue {X Y Y' Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R : Y' ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L ≪≫ ρ₁ = ρ₀ ≪≫ R) (ih : Rest = ρ₁ ≪≫ Tail) : L ≪≫ Rest = ρ₀ ≪≫ R ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc, h, Iso.trans_assoc]

/-- The ladder's first rung, with the start regrouping given as two factors (`xlc_openT_A ≪≫ xlc_whiskT r`). -/
theorem xlc_glue0 {X Y Y₀ Y' Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {o : X ≅ Y₀} {w : Y₀ ≅ Y'} {R : Y' ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L ≪≫ ρ₁ = (o ≪≫ w) ≪≫ R) (ih : Rest = ρ₁ ≪≫ Tail) : L ≪≫ Rest = o ≪≫ w ≪≫ R ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc, h]; simp only [Iso.trans_assoc]

/-- The ladder: four left steps against one right cell. -/
theorem xlc_glue4 {X Y₁ Y₂ Y₃ Y Y' Z W : D} {L₁ : X ≅ Y₁} {L₂ : Y₁ ≅ Y₂} {L₃ : Y₂ ≅ Y₃} {L₄ : Y₃ ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'}
    {R : Y' ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z}
    (h : L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ L₄ ≪≫ ρ₁ = ρ₀ ≪≫ R) (ih : Rest = ρ₁ ≪≫ Tail) : L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ L₄ ≪≫ Rest = ρ₀ ≪≫ R ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc ρ₀ R Tail, ← h]; simp only [Iso.trans_assoc]

/-- Sixteen factors grouped as one iso, re-associated into the chain. -/
theorem xlc_assoc16 {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ X₁₁ X₁₂ X₁₃ X₁₄ X₁₅ X₁₆ Y : D}
    (a₁ : X₀ ≅ X₁) (a₂ : X₁ ≅ X₂) (a₃ : X₂ ≅ X₃) (a₄ : X₃ ≅ X₄) (a₅ : X₄ ≅ X₅) (a₆ : X₅ ≅ X₆) (a₇ : X₆ ≅ X₇) (a₈ : X₇ ≅ X₈)
    (a₉ : X₈ ≅ X₉) (a₁₀ : X₉ ≅ X₁₀) (a₁₁ : X₁₀ ≅ X₁₁) (a₁₂ : X₁₁ ≅ X₁₂) (a₁₃ : X₁₂ ≅ X₁₃) (a₁₄ : X₁₃ ≅ X₁₄) (a₁₅ : X₁₄ ≅ X₁₅)
    (a₁₆ : X₁₅ ≅ X₁₆) (x : X₁₆ ≅ Y) :
    (a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄ ≪≫ a₅ ≪≫ a₆ ≪≫ a₇ ≪≫ a₈ ≪≫ a₉ ≪≫ a₁₀ ≪≫ a₁₁ ≪≫ a₁₂ ≪≫ a₁₃ ≪≫ a₁₄ ≪≫ a₁₅ ≪≫ a₁₆) ≪≫ x =
      a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄ ≪≫ a₅ ≪≫ a₆ ≪≫ a₇ ≪≫ a₈ ≪≫ a₉ ≪≫ a₁₀ ≪≫ a₁₁ ≪≫ a₁₂ ≪≫ a₁₃ ≪≫ a₁₄ ≪≫ a₁₅ ≪≫ a₁₆ ≪≫ x := by
  simp only [Iso.trans_assoc]

/-- **The whole ladder of SEG-A in one lemma** (abstract isos; the hypotheses are the start identification, the twelve pass squares and the
two block squares): instantiated by one `exact` in `xlc_segA`, so that the big concrete terms are traversed once. -/
theorem xlc_ladder {X₀ A₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ X₄ X₅ X₆ X₇ Y₇ X₈ Y₈ X₉ Y₉ X₁₀ Y₁₀ X₁₁ Y₁₁ X₁₂ Y₁₂ X₁₃ Y₁₃ X₁₄ Y₁₄ X₁₅ Y₁₅ X₁₆ Y₁₆ Z₁ Z₂ Z₃ Z₄ Z₅ W : D}
    (o : X₀ ≅ A₀) (w : A₀ ≅ Y₀) {ρ₀ : X₀ ≅ Y₀} (h₀ : o ≪≫ w = ρ₀)
    {L₁ : X₀ ≅ X₁} {ρ₁ : X₁ ≅ Y₁} {R₁ : Y₀ ≅ Y₁} (h₁ : L₁ ≪≫ ρ₁ = ρ₀ ≪≫ R₁)
    {L₂ : X₁ ≅ X₂} {ρ₂ : X₂ ≅ Y₂} {R₂ : Y₁ ≅ Y₂} (h₂ : L₂ ≪≫ ρ₂ = ρ₁ ≪≫ R₂)
    {L₃ : X₂ ≅ X₃} {ρ₃ : X₃ ≅ Y₃} {R₃ : Y₂ ≅ Y₃} (h₃ : L₃ ≪≫ ρ₃ = ρ₂ ≪≫ R₃)
    {L₄ : X₃ ≅ X₄} {L₅ : X₄ ≅ X₅} {L₆ : X₅ ≅ X₆} {L₇ : X₆ ≅ X₇} {ρ₇ : X₇ ≅ Y₇} {R₄ : Y₃ ≅ Y₇}
    (h₄₇ : L₄ ≪≫ L₅ ≪≫ L₆ ≪≫ L₇ ≪≫ ρ₇ = ρ₃ ≪≫ R₄)
    {L₈ : X₇ ≅ X₈} {ρ₈ : X₈ ≅ Y₈} {R₅ : Y₇ ≅ Y₈} (h₈ : L₈ ≪≫ ρ₈ = ρ₇ ≪≫ R₅)
    {L₉ : X₈ ≅ X₉} {ρ₉ : X₉ ≅ Y₉} {R₆ : Y₈ ≅ Y₉} (h₉ : L₉ ≪≫ ρ₉ = ρ₈ ≪≫ R₆)
    {L₁₀ : X₉ ≅ X₁₀} {ρ₁₀ : X₁₀ ≅ Y₁₀} {R₇ : Y₉ ≅ Y₁₀} (h₁₀ : L₁₀ ≪≫ ρ₁₀ = ρ₉ ≪≫ R₇)
    {L₁₁ : X₁₀ ≅ X₁₁} {ρ₁₁ : X₁₁ ≅ Y₁₁} {R₈ : Y₁₀ ≅ Y₁₁} (h₁₁ : L₁₁ ≪≫ ρ₁₁ = ρ₁₀ ≪≫ R₈)
    {L₁₂ : X₁₁ ≅ X₁₂} {ρ₁₂ : X₁₂ ≅ Y₁₂} {R₉ : Y₁₁ ≅ Y₁₂} (h₁₂ : L₁₂ ≪≫ ρ₁₂ = ρ₁₁ ≪≫ R₉)
    {L₁₃ : X₁₂ ≅ X₁₃} {ρ₁₃ : X₁₃ ≅ Y₁₃} {R₁₀ : Y₁₂ ≅ Y₁₃} (h₁₃ : L₁₃ ≪≫ ρ₁₃ = ρ₁₂ ≪≫ R₁₀)
    {L₁₄ : X₁₃ ≅ X₁₄} {ρ₁₄ : X₁₄ ≅ Y₁₄} {R₁₁ : Y₁₃ ≅ Y₁₄} (h₁₄ : L₁₄ ≪≫ ρ₁₄ = ρ₁₃ ≪≫ R₁₁)
    {L₁₅ : X₁₄ ≅ X₁₅} {ρ₁₅ : X₁₅ ≅ Y₁₅} {R₁₂ : Y₁₄ ≅ Y₁₅} (h₁₅ : L₁₅ ≪≫ ρ₁₅ = ρ₁₄ ≪≫ R₁₂)
    {L₁₆ : X₁₅ ≅ X₁₆} {ρ₁₆ : X₁₆ ≅ Y₁₆} {R₁₃ : Y₁₅ ≅ Y₁₆} (h₁₆ : L₁₆ ≪≫ ρ₁₆ = ρ₁₅ ≪≫ R₁₃)
    {J₁ : X₁₆ ≅ Z₁} {J₂ : Z₁ ≅ Z₂} {J₃ : Z₂ ≅ Z₃} {J₄ : Z₃ ≅ Z₄} {σ : Z₄ ≅ Z₅} {sJ : Z₅ ≅ W} {R₁₄ : Y₁₆ ≅ W}
    (hJ : J₁ ≪≫ J₂ ≪≫ J₃ ≪≫ J₄ ≪≫ σ ≪≫ sJ = ρ₁₆ ≪≫ R₁₄) :
    (L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ L₄ ≪≫ L₅ ≪≫ L₆ ≪≫ L₇ ≪≫ L₈ ≪≫ L₉ ≪≫ L₁₀ ≪≫ L₁₁ ≪≫ L₁₂ ≪≫ L₁₃ ≪≫ L₁₄ ≪≫ L₁₅ ≪≫ L₁₆) ≪≫
        J₁ ≪≫ J₂ ≪≫ J₃ ≪≫ J₄ ≪≫ σ ≪≫ sJ =
      o ≪≫ w ≪≫ R₁ ≪≫ R₂ ≪≫ R₃ ≪≫ R₄ ≪≫ R₅ ≪≫ R₆ ≪≫ R₇ ≪≫ R₈ ≪≫ R₉ ≪≫ R₁₀ ≪≫ R₁₁ ≪≫ R₁₂ ≪≫ R₁₃ ≪≫ R₁₄ := by
  rw [xlc_assoc16, ← Iso.trans_assoc o w, h₀]
  exact xlc_glue h₁ (xlc_glue h₂ (xlc_glue h₃ (xlc_glue4 h₄₇ (xlc_glue h₈ (xlc_glue h₉ (xlc_glue h₁₀ (xlc_glue h₁₁ (xlc_glue h₁₂
    (xlc_glue h₁₃ (xlc_glue h₁₄ (xlc_glue h₁₅ (xlc_glue h₁₆ hJ))))))))))))

end Ladder

section Generic2
variable {C : Type u} [Bicategory.{w, v} C]

/-- The opening regrouping followed by a whiskered identification of the block is one regrouping (`xlc_openT_A ≪≫ xlc_whiskT r`), at depth six. -/
theorem xlc_rho0_gen {c₀ c₁ c₂ c₃ c₄ c₅ x₀ x₁ x₂ x₃ x₄ y : C} (f₁ : c₀ ⟶ c₁) (f₂ : c₁ ⟶ c₂) (f₃ : c₂ ⟶ c₃) (f₄ : c₃ ⟶ c₄) (f₅ : c₄ ⟶ c₅)
    (f₆ : c₅ ⟶ x₀) {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₄ : x₂ ⟶ x₃} {b₃ : x₃ ⟶ x₄} {g g' : x₀ ⟶ x₄}
    (e : b₁ ≫ (b₂ ≫ (b₄ ≫ b₃)) ≅ g) (r : g ≅ g') (R : x₄ ⟶ y) :
    whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ (xlc_regZ e R)))))) ≪≫
      whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ (whiskerRightIso r R)))))) =
    whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ (xlc_regZ (e ≪≫ r) R)))))) := by
  simp only [xra_wL_trans, xlc_regZ, xlc_reg4, Iso.trans_assoc, xra_wR_trans]

end Generic2

end TwoDualizableData
end Cattrace
