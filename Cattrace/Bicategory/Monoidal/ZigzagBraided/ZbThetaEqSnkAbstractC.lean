import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Step (c) of the middle region of ζ, abstractly: the cell `Λ₂` in brick form (any bicategory)

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD, 2026-12-02), in the
namespace `Cattrace.ZbThetaEqSnkAbstract`. The letters are free 1-cells and free 2-isomorphisms (and a few free 2-cells); every hypothesis is an equation
between composites of them. Their only application is `Cattrace.ZigzagBraided.zbLambdaEq` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEqProof`); the cells named
"applied at" below are the arguments it passes. There `a` is the associator with counit `assocCounit`, `b` the braiding, `ν` the syllepsis. The module
is the mirror of step (b), `Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractB`.

**The letters (ZC), (ζ-snk) and the steps.** (ZC) is the name of the proposition `ZbThetaEqSnk Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`, the middle region of the comparison of ζ built through the source with ζ built
through the sink: `ν_{Y,A⊗X}⁻¹` followed by `zbTheta A X Y` equals `ν_{Y⊗A,X}⁻¹` followed by `zbThetaSnk Y A X`, on three 0-cells (`zbTheta` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`, `zbThetaSnk` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`); (ζ-snk) is
that comparison. The proof of (ZC) has four steps: (a) (ZC) from an equation `Λ₁ = Λ₂` of two cells (`zcLambda₁ Y A X`, `zcLambda₂ Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq`), (b) `Λ₁` in a brick form `N₁`, (c) `Λ₂` in a brick form `N₂`, (d) `N₁ = N₂`. The declaration
docstrings below use these names.

* `hexS_counit_form_without_inserted_counit ε5 R3 ZS ν3 F3 SS τ ε3 lam1 lam2 W X hW hX hZS hSform hSS hsym2` — `(b3 ◁ W) ; (ν3 ▷ (a5 ⊙ t')) = X`, where `W` is `lam1⁻¹` followed by `ZS`
  (`hW`) and `X` is `F3` followed by `τ` and `ε3` (`hX`). Further hypotheses: `ZS` is `ε5⁻¹` followed by `R3⁻¹` (`hZS`); `ε5⁻¹`, `R3⁻¹`, `ν3` in this
  order equal `F3` followed by `SS` (`hSform`); `SS` is `τ`, `ε3`, `lam2` (`hSS`); the zigzag equation of `lam2`, `lam1` (`hsym2`). One interchange.
  Applied at `ε5`, `ε3` the counits of `a_{X,A,Y}`, `a_{X,Y,A}`, `R3 = hexRVar₁ Y X A`, `ZS = zbHexRSnk Y X A`, `lam1 = zbSyllepsisLeft X Y A` (both
  of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), `ν3 = ν_{X⊗A,Y}`, `F3 = hexSVarFirst X A Y`
  (`Cattrace.Bicategory.Monoidal.Weak.Braided`), `SS = syllepsisHexSStrands X A Y` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`),
  `τ = whiskerRightEquivCounit ν_{X,Y} A`, `lam2 = whiskerLeftEquivCounit X ν_{A,Y}`, with `hSform` the landed
  `syllepsis_hexS_counit_form_varFirst X A Y` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RNuSplit`) and `hsym2` the landed
  `syllepsis_symmetry_counit_form X A Y` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`).
* `lambda₂_eq_brickForm L2 lam1 ZS m0 n2 ν1 ν3 W X hW hc1 hnat2` — the composite of `L2`, `lam1⁻¹`, `ZS`, `m0` whiskered by `b1` on the left, followed by `ν1`, has
  the 2-cell `(b1 ◁ L2) ; (n2⁻¹ ▷ (a4 ⊙ v ⊙ a3)) ; (u' ◁ X)`. `hc1` is the conclusion of `hexS_counit_form_without_inserted_counit`; `hnat2` says that `u' ◁ ν3` is the pasting of `n2`
  and `m0` followed by `ν1 ▷ u'`. Applied at `L2 = hexSVarLast Y A X`, `m0 = braidNat (𝟙 Y) (braid A X)`, `n2 = braidNat (braid A X) (𝟙 Y)`,
  `ν1 = ν_{A⊗X,Y}`, with `hnat2` the modification axiom `syllepsis_naturality (braid A X) (𝟙 Y)` of the syllepsis; there the left side is the 2-cell
  of `zcLambda₂ Y A X` and the right side is the brick form `N₂`.

**Proof.** Interchanges (`whisker_exchange`, two in the module), the hypotheses, and coherence.

**The class.** Any bicategory; nothing of a monoidal structure enters the statements or the proofs.

**Source.** No document states these lemmas; they are the abstract shapes of the steps of the proof of (ZC).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ZbThetaEqSnkAbstract

/-- The landed S-form of the syllepsis on the variations (`hSform`) with the inserted `λ1⁻¹` removed by the symmetry zigzag. -/
theorem hexS_counit_form_without_inserted_counit {C : Type u} [Bicategory.{w, v} C] {o₄ o₈ o₉ o₁₀ o₁₁ o₁₂ : C}
    {b3 : o₈ ⟶ o₁₀} {b3' : o₁₀ ⟶ o₈} {a4 : o₁₀ ⟶ o₁₁} {v : o₁₁ ⟶ o₁₂} {v' : o₁₂ ⟶ o₁₁} {a3 : o₁₂ ⟶ o₄}
    {a3' : o₄ ⟶ o₁₂} {tb : o₄ ⟶ o₉} {t' : o₉ ⟶ o₄} {a5 : o₈ ⟶ o₉} {a5' : o₉ ⟶ o₈}
    (ε5 : a5' ≫ a5 ≅ 𝟙 o₉) (R3 : b3' ≅ a4 ≫ v ≫ a3 ≫ tb ≫ a5') (ZS : a4 ≫ v ≫ a3 ≫ tb ≅ b3' ≫ a5)
    (ν3 : b3 ≫ b3' ≅ 𝟙 o₈) (F3 : b3 ≫ a4 ≅ a5 ≫ t' ≫ a3' ≫ v')
    (SS : (t' ≫ a3' ≫ v') ≫ (v ≫ a3 ≫ tb) ≅ 𝟙 o₉)
    (τ : v' ≫ v ≅ 𝟙 o₁₂) (ε3 : a3' ≫ a3 ≅ 𝟙 o₄) (lam1 : tb ≫ t' ≅ 𝟙 o₄) (lam2 : t' ≫ tb ≅ 𝟙 o₉)
    (W : a4 ≫ v ≫ a3 ⟶ b3' ≫ a5 ≫ t') (X : b3 ≫ a4 ≫ v ≫ a3 ⟶ a5 ≫ t')
    (hW : W = 𝟙 _ ⊗≫ (a4 ≫ v ≫ a3) ◁ lam1.inv ⊗≫ ZS.hom ▷ t' ⊗≫ 𝟙 (b3' ≫ a5 ≫ t'))
    (hX : X = 𝟙 _ ⊗≫ F3.hom ▷ (v ≫ a3) ⊗≫ (a5 ≫ t' ≫ a3') ◁ (τ.hom ▷ a3) ⊗≫ (a5 ≫ t') ◁ ε3.hom ⊗≫ 𝟙 (a5 ≫ t'))
    (hZS : ZS.hom = 𝟙 _ ⊗≫ (a4 ≫ v ≫ a3 ≫ tb) ◁ ε5.inv ⊗≫ R3.inv ▷ a5 ⊗≫ 𝟙 (b3' ≫ a5))
    (hSform : 𝟙 (b3 ≫ a4 ≫ v ≫ a3 ≫ tb) ⊗≫ (b3 ≫ a4 ≫ v ≫ a3 ≫ tb) ◁ ε5.inv ⊗≫ b3 ◁ (R3.inv ▷ a5) ⊗≫
        ν3.hom ▷ a5 ⊗≫ 𝟙 a5 =
      𝟙 (b3 ≫ a4 ≫ v ≫ a3 ≫ tb) ⊗≫ F3.hom ▷ (v ≫ a3 ≫ tb) ⊗≫ a5 ◁ SS.hom ⊗≫ 𝟙 a5)
    (hSS : SS.hom = 𝟙 _ ⊗≫ (t' ≫ a3') ◁ (τ.hom ▷ (a3 ≫ tb)) ⊗≫ t' ◁ (ε3.hom ▷ tb) ⊗≫ lam2.hom)
    (hsym2 : lam2.hom ▷ t' ≫ (λ_ t').hom = (α_ t' tb t').hom ≫ t' ◁ lam1.hom ≫ (ρ_ t').hom) :
    𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ b3 ◁ W ⊗≫ ν3.hom ▷ (a5 ≫ t') ⊗≫ 𝟙 (a5 ≫ t') = X := by
  have zig2 : (ρ_ t').inv ≫ t' ◁ lam1.inv ≫ (α_ t' tb t').inv ≫ lam2.hom ▷ t' ≫ (λ_ t').hom = 𝟙 t' := by
    rw [hsym2]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  calc _ = 𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ (b3 ≫ a4 ≫ v ≫ a3) ◁ lam1.inv ⊗≫
        (𝟙 (b3 ≫ a4 ≫ v ≫ a3 ≫ tb) ⊗≫ (b3 ≫ a4 ≫ v ≫ a3 ≫ tb) ◁ ε5.inv ⊗≫ b3 ◁ (R3.inv ▷ a5) ⊗≫
          ν3.hom ▷ a5 ⊗≫ 𝟙 a5) ▷ t' ⊗≫ 𝟙 (a5 ≫ t') := by
        rw [hW, hZS]
        bicategory
    _ = 𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ ((b3 ≫ a4 ≫ v ≫ a3) ◁ lam1.inv ≫ X ▷ (tb ≫ t')) ⊗≫ a5 ◁ (lam2.hom ▷ t') ⊗≫
        𝟙 (a5 ≫ t') := by
        rw [hSform, hSS, hX]
        bicategory
    _ = 𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ (X ▷ 𝟙 o₄ ≫ (a5 ≫ t') ◁ lam1.inv) ⊗≫ a5 ◁ (lam2.hom ▷ t') ⊗≫
        𝟙 (a5 ≫ t') := by
        rw [whisker_exchange]
    _ = 𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ X ⊗≫
        a5 ◁ ((ρ_ t').inv ≫ t' ◁ lam1.inv ≫ (α_ t' tb t').inv ≫ lam2.hom ▷ t' ≫ (λ_ t').hom) ⊗≫
        𝟙 (a5 ≫ t') := by
        bicategory
    _ = _ := by
        rw [zig2]
        bicategory

/-- **Step (c) of (ZC), abstractly**: `Λ₂` (the text of `zcLambda₂` with `zbThetaSnk` unfolded) is `(b1 ◁ L2) ; n2⁻¹ ; (u' ◁ X)`,
`X` the opening `F3` followed by the kills `τ`, `ε3`. -/
theorem lambda₂_eq_brickForm {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₈ o₉ o₁₀ o₁₁ o₁₂ : C}
    {b1 : o₁ ⟶ o₂} {b1' : o₂ ⟶ o₁} {a0 : o₂ ⟶ o₃} {b2 : o₃ ⟶ o₄} {u : o₂ ⟶ o₁₀} {a4 : o₁₀ ⟶ o₁₁} {v : o₁₁ ⟶ o₁₂}
    {a3 : o₁₂ ⟶ o₄} {tb : o₄ ⟶ o₉} {t' : o₉ ⟶ o₄} {u' : o₁ ⟶ o₈} {a5 : o₈ ⟶ o₉} {b3 : o₈ ⟶ o₁₀} {b3' : o₁₀ ⟶ o₈}
    (L2 : a0 ≫ b2 ≅ u ≫ a4 ≫ v ≫ a3) (lam1 : tb ≫ t' ≅ 𝟙 o₄) (ZS : a4 ≫ v ≫ a3 ≫ tb ≅ b3' ≫ a5)
    (m0 : u ≫ b3' ≅ b1' ≫ u') (n2 : u' ≫ b3 ≅ b1 ≫ u) (ν1 : b1 ≫ b1' ≅ 𝟙 o₁) (ν3 : b3 ≫ b3' ≅ 𝟙 o₈)
    (W : a4 ≫ v ≫ a3 ⟶ b3' ≫ a5 ≫ t') (X : b3 ≫ a4 ≫ v ≫ a3 ⟶ a5 ≫ t')
    (hW : W = 𝟙 _ ⊗≫ (a4 ≫ v ≫ a3) ◁ lam1.inv ⊗≫ ZS.hom ▷ t' ⊗≫ 𝟙 (b3' ≫ a5 ≫ t'))
    (hc1 : 𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ b3 ◁ W ⊗≫ ν3.hom ▷ (a5 ≫ t') ⊗≫ 𝟙 (a5 ≫ t') = X)
    (hnat2 : u' ◁ ν3.hom ≫ (ρ_ u').hom ≫ (λ_ u').inv =
      ((α_ u' b3 b3').symm ≪≫ whiskerRightIso n2 b3' ≪≫ α_ b1 u b3' ≪≫ whiskerLeftIso b1 m0 ≪≫
        (α_ b1 b1' u').symm).hom ≫ ν1.hom ▷ u') :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso b1
          (L2 ≪⊗≫ whiskerLeftIso (u ≫ a4 ≫ v ≫ a3) lam1.symm ≪⊗≫ whiskerLeftIso u (whiskerRightIso ZS t') ≪⊗≫
            whiskerRightIso m0 (a5 ≫ t') ≪⊗≫ Iso.refl (b1' ≫ u' ≫ a5 ≫ t')) ≪⊗≫
        whiskerRightIso ν1 (u' ≫ a5 ≫ t') ≪⊗≫ Iso.refl _ : b1 ≫ a0 ≫ b2 ≅ u' ≫ a5 ≫ t').hom =
      𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ b1 ◁ L2.hom ⊗≫ n2.inv ▷ (a4 ≫ v ≫ a3) ⊗≫ u' ◁ X ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
  have hnat2' : b1 ◁ m0.hom ≫ (α_ b1 b1' u').inv ≫ ν1.hom ▷ u' =
      (α_ b1 u b3').inv ≫ n2.inv ▷ b3' ≫ (α_ u' b3 b3').hom ≫ u' ◁ ν3.hom ≫ (ρ_ u').hom ≫ (λ_ u').inv := by
    rw [hnat2]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ b1 ◁ L2.hom ⊗≫ (b1 ≫ u) ◁ W ⊗≫
        (b1 ◁ m0.hom ≫ (α_ b1 b1' u').inv ≫ ν1.hom ▷ u') ▷ (a5 ≫ t') ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
        rw [hW]
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ b1 ◁ L2.hom ⊗≫ ((b1 ≫ u) ◁ W ≫ n2.inv ▷ (b3' ≫ a5 ≫ t')) ⊗≫
        u' ◁ (ν3.hom ▷ (a5 ≫ t')) ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
        rw [hnat2']
        simp only [comp_whiskerRight]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ b1 ◁ L2.hom ⊗≫ (n2.inv ▷ (a4 ≫ v ≫ a3) ≫ (u' ≫ b3) ◁ W) ⊗≫
        u' ◁ (ν3.hom ▷ (a5 ≫ t')) ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
        rw [whisker_exchange]
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ b1 ◁ L2.hom ⊗≫ n2.inv ▷ (a4 ≫ v ≫ a3) ⊗≫
        u' ◁ (𝟙 (b3 ≫ a4 ≫ v ≫ a3) ⊗≫ b3 ◁ W ⊗≫ ν3.hom ▷ (a5 ≫ t') ⊗≫ 𝟙 (a5 ≫ t')) ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        bicategory
    _ = _ := by
        rw [hc1]

end Cattrace.ZbThetaEqSnkAbstract
