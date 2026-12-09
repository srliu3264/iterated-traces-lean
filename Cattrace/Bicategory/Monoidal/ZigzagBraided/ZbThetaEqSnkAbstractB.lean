import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Step (b) of the middle region of ζ, abstractly: the cell `Λ₁` in brick form (any bicategory)

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD, 2026-12-02), in the
namespace `Cattrace.ZbThetaEqSnkAbstract`. The letters are free 1-cells and free 2-isomorphisms (and a few free 2-cells); every hypothesis is an equation
between composites of them. Their only application is `Cattrace.ZigzagBraided.zbLambdaEq` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEqProof`); the cells named
"applied at" below are the arguments it passes. There `a` is the associator with unit `assocUnit` and counit `assocCounit`, `b` the braiding, `ν` the
syllepsis.

**The letters (ZC), (ζ-snk) and the steps.** (ZC) is the name of the proposition `ZbThetaEqSnk Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`, the middle region of the comparison of ζ built through the source with ζ built
through the sink: `ν_{Y,A⊗X}⁻¹` followed by `zbTheta A X Y` equals `ν_{Y⊗A,X}⁻¹` followed by `zbThetaSnk Y A X`, on three 0-cells (`zbTheta` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`, `zbThetaSnk` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`); (ζ-snk) is
that comparison. The proof of (ZC) has four steps: (a) (ZC) from an equation `Λ₁ = Λ₂` of two cells (`zcLambda₁ Y A X`, `zcLambda₂ Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq`), (b) `Λ₁` in a brick form `N₁`, (c) `Λ₂` in a brick form `N₂`, (d) `N₁ = N₂`. The declaration
docstrings below use these names.

* `hexRLastSolved_inv_eq_unit_hexRVar₁_inv hR η2 η5 ε5 ZR R1 hZRi hR1i tri5` — for a cell `hR : a5 ⊙ b4' ⊙ a2' ≅ ub ⊙ a1 ⊙ s`, a unit `η2 : 𝟙 ≅ a2' ⊙ a2` and a pair
  `η5 : 𝟙 ≅ a5 ⊙ a5'`, `ε5 : a5' ⊙ a5 ≅ 𝟙` with its left triangle identity (`tri5`): if `ZR⁻¹` is `hR⁻¹` followed by `η2⁻¹` (`hZRi`) and `R1⁻¹` is
  `hR⁻¹`, `ε5`, `η2⁻¹` (`hR1i`), then `ZR⁻¹ = (η5 ▷ (ub ⊙ a1 ⊙ s ⊙ a2)) ; (a5 ◁ R1⁻¹)`. Applied at `hR = hexR X A Y`, `ZR = zbHexR X A Y`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`), `R1 = hexRVar₁ X A Y` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), the unit of
  `a_{A,Y,X}`, the unit and the counit of `a_{X,A,Y}`, and the landed triangle identity `assocUnit_assocCounit_left X A Y`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`).
* `hexR_counit_form_without_frame η5 ε5 ZR R1 L3 σ η1 ρ2 ν4 Y' hY' hRform hZR tri5` — `(ZR⁻¹ ▷ b4) ; (a5 ◁ ν4) = (ub ◁ Y') ; (ρ2 ▷ a5)`, where `Y'` is `L3` followed by `σ` and
  `η1⁻¹` (`hY'`); `hZR` is the conclusion of `hexRLastSolved_inv_eq_unit_hexRVar₁_inv`, and `hRform` says that `L3`, `σ`, `η1⁻¹`, `ρ2`, `ε5` in this order (each whiskered) equal
  `R1⁻¹ ▷ b4` followed by `ν4`. One interchange and the triangle identity. Applied at `L3 = hexSVarLast A Y X`,
  `σ = whiskerLeftEquivCounit A ν_{X,Y}`, `η1` the unit of `a_{A,X,Y}`, `ρ2 = whiskerRightEquivCounit ν_{X,A} Y`, `ν4 = ν_{X,A⊗Y}`, with `hRform` the
  landed `syllepsis_hexR_counit_form_var₁ X Y A` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.NuRVar`).
* `lambda₁_eq_brickForm F1 ρ1 ρ2 ZR n0 n1 ν5 ν4 Y' hb1 hnat hsym` — the composite of `F1`, `ρ1⁻¹`, `ZR⁻¹`, `n0⁻¹` whiskered by `b2`, followed by `ν5`, has the 2-cell
  `(F1 ▷ b2) ; ((a1 ⊙ s ⊙ a2) ◁ n1) ; (Y' ▷ t')`. `hb1` is the conclusion of `hexR_counit_form_without_frame`; `hnat` says that `t' ◁ ν5` is the pasting of `n0` and `n1`
  followed by `ν4 ▷ t'`; `hsym` is the zigzag equation of `ρ1`, `ρ2`. Applied at `F1 = hexSVarFirst A X Y`, `ρ1 = zbSyllepsisRight A X Y`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`), `n0 = braidNat (𝟙 X) (braid A Y)`, `n1 = braidNat (braid A Y) (𝟙 X)`, `ν5 = ν_{X,Y⊗A}`,
  with `hnat` the modification axiom `syllepsis_naturality (𝟙 X) (braid A Y)` of the syllepsis and `hsym` the landed
  `syllepsis_symmetry_counit_form_right A X Y` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`); there the left side is the 2-cell of
  `zcLambda₁ Y A X` and the right side is the brick form `N₁`.

**Proof.** Interchanges (`whisker_exchange`, five in the module), the hypotheses, and coherence.

**The class.** Any bicategory; nothing of a monoidal structure enters the statements or the proofs.

**Source.** No document states these lemmas; they are the abstract shapes of the steps of the proof of (ZC).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ZbThetaEqSnkAbstract

/-- The hexagon `R` solved along its last associator (`ZR`) against the variation `R_1` (`R1`): `ZR⁻¹ = (η5 ▷ …) ; (a5 ◁ R1⁻¹)`. -/
theorem hexRLastSolved_inv_eq_unit_hexRVar₁_inv {C : Type u} [Bicategory.{w, v} C] {o₁ o₅ o₆ o₇ o₈ o₉ : C}
    {ub : o₈ ⟶ o₁} {a5 : o₈ ⟶ o₉} {a5' : o₉ ⟶ o₈} {a1 : o₁ ⟶ o₅} {s : o₅ ⟶ o₆} {a2 : o₆ ⟶ o₇} {a2' : o₇ ⟶ o₆}
    {b4' : o₉ ⟶ o₇}
    (hR : a5 ≫ b4' ≫ a2' ≅ ub ≫ a1 ≫ s) (η2 : 𝟙 o₇ ≅ a2' ≫ a2) (η5 : 𝟙 o₈ ≅ a5 ≫ a5') (ε5 : a5' ≫ a5 ≅ 𝟙 o₉)
    (ZR : a5 ≫ b4' ≅ (ub ≫ a1 ≫ s) ≫ a2) (R1 : b4' ≅ a5' ≫ ub ≫ a1 ≫ s ≫ a2)
    (hZRi : ZR.inv = 𝟙 _ ⊗≫ hR.inv ▷ a2 ⊗≫ (a5 ≫ b4') ◁ η2.inv ⊗≫ 𝟙 (a5 ≫ b4'))
    (hR1i : R1.inv = 𝟙 _ ⊗≫ a5' ◁ (hR.inv ▷ a2) ⊗≫ ε5.hom ▷ (b4' ≫ a2' ≫ a2) ⊗≫ b4' ◁ η2.inv ⊗≫ 𝟙 b4')
    (tri5 : η5.hom ▷ a5 ≫ (α_ a5 a5' a5).hom ≫ a5 ◁ ε5.hom = (λ_ a5).hom ≫ (ρ_ a5).inv) :
    ZR.inv = 𝟙 _ ⊗≫ η5.hom ▷ (ub ≫ a1 ≫ s ≫ a2) ⊗≫ a5 ◁ R1.inv ⊗≫ 𝟙 (a5 ≫ b4') := by
  calc ZR.inv = 𝟙 _ ⊗≫ hR.inv ▷ a2 ⊗≫
        (η5.hom ▷ a5 ≫ (α_ a5 a5' a5).hom ≫ a5 ◁ ε5.hom) ▷ (b4' ≫ a2' ≫ a2) ⊗≫ (a5 ≫ b4') ◁ η2.inv ⊗≫
        𝟙 (a5 ≫ b4') := by
        rw [tri5, hZRi]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 o₈ ◁ (hR.inv ▷ a2) ≫ η5.hom ▷ ((a5 ≫ b4' ≫ a2') ≫ a2)) ⊗≫
        a5 ◁ (ε5.hom ▷ (b4' ≫ a2' ≫ a2)) ⊗≫ (a5 ≫ b4') ◁ η2.inv ⊗≫ 𝟙 (a5 ≫ b4') := by
        simp only [comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (η5.hom ▷ ((ub ≫ a1 ≫ s) ≫ a2) ≫ (a5 ≫ a5') ◁ (hR.inv ▷ a2)) ⊗≫
        a5 ◁ (ε5.hom ▷ (b4' ≫ a2' ≫ a2)) ⊗≫ (a5 ≫ b4') ◁ η2.inv ⊗≫ 𝟙 (a5 ≫ b4') := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hR1i]
        bicategory

/-- The landed R-form of the syllepsis on the variations (`hRform`), without its outer frame: `(ZR⁻¹ ▷ b4) ; (a5 ◁ ν4)` is
`ub ◁ Y'` followed by `ρ2 ▷ a5`, where `Y'` is the opening `L3` and the kills `σ`, `η1⁻¹`. One interchange, the left triangle of `a5`. -/
theorem hexR_counit_form_without_frame {C : Type u} [Bicategory.{w, v} C] {o₁ o₅ o₆ o₇ o₈ o₉ : C}
    {u' : o₁ ⟶ o₈} {ub : o₈ ⟶ o₁} {a5 : o₈ ⟶ o₉} {a5' : o₉ ⟶ o₈} {a1 : o₁ ⟶ o₅} {a1' : o₅ ⟶ o₁} {s : o₅ ⟶ o₆}
    {s' : o₆ ⟶ o₅} {a2 : o₆ ⟶ o₇} {b4 : o₇ ⟶ o₉} {b4' : o₉ ⟶ o₇}
    (η5 : 𝟙 o₈ ≅ a5 ≫ a5') (ε5 : a5' ≫ a5 ≅ 𝟙 o₉)
    (ZR : a5 ≫ b4' ≅ (ub ≫ a1 ≫ s) ≫ a2) (R1 : b4' ≅ a5' ≫ ub ≫ a1 ≫ s ≫ a2)
    (L3 : a2 ≫ b4 ≅ s' ≫ a1' ≫ u' ≫ a5) (σ : s ≫ s' ≅ 𝟙 o₅) (η1 : 𝟙 o₁ ≅ a1 ≫ a1') (ρ2 : ub ≫ u' ≅ 𝟙 o₈)
    (ν4 : b4' ≫ b4 ≅ 𝟙 o₉)
    (Y' : a1 ≫ s ≫ a2 ≫ b4 ⟶ u' ≫ a5)
    (hY' : Y' = 𝟙 _ ⊗≫ (a1 ≫ s) ◁ L3.hom ⊗≫ a1 ◁ (σ.hom ▷ (a1' ≫ u' ≫ a5)) ⊗≫ η1.inv ▷ (u' ≫ a5) ⊗≫ 𝟙 (u' ≫ a5))
    (hRform : 𝟙 (a5' ≫ ub ≫ a1 ≫ s ≫ a2 ≫ b4) ⊗≫ (a5' ≫ ub ≫ a1 ≫ s) ◁ L3.hom ⊗≫
        (a5' ≫ ub ≫ a1) ◁ (σ.hom ▷ (a1' ≫ u' ≫ a5)) ⊗≫ (a5' ≫ ub) ◁ (η1.inv ▷ (u' ≫ a5)) ⊗≫
        a5' ◁ (ρ2.hom ▷ a5) ⊗≫ ε5.hom ⊗≫ 𝟙 (𝟙 o₉) =
      𝟙 (a5' ≫ ub ≫ a1 ≫ s ≫ a2 ≫ b4) ⊗≫ R1.inv ▷ b4 ⊗≫ ν4.hom ⊗≫ 𝟙 (𝟙 o₉))
    (hZR : ZR.inv = 𝟙 _ ⊗≫ η5.hom ▷ (ub ≫ a1 ≫ s ≫ a2) ⊗≫ a5 ◁ R1.inv ⊗≫ 𝟙 (a5 ≫ b4'))
    (tri5 : η5.hom ▷ a5 ≫ (α_ a5 a5' a5).hom ≫ a5 ◁ ε5.hom = (λ_ a5).hom ≫ (ρ_ a5).inv) :
    𝟙 (((ub ≫ a1 ≫ s) ≫ a2) ≫ b4) ⊗≫ ZR.inv ▷ b4 ⊗≫ a5 ◁ ν4.hom ⊗≫ 𝟙 a5 =
      𝟙 (((ub ≫ a1 ≫ s) ≫ a2) ≫ b4) ⊗≫ ub ◁ Y' ⊗≫ ρ2.hom ▷ a5 ⊗≫ 𝟙 a5 := by
  obtain ⟨K', hK'⟩ : ∃ K' : ub ≫ a1 ≫ s ≫ a2 ≫ b4 ⟶ a5, K' = 𝟙 _ ⊗≫ ub ◁ Y' ⊗≫ ρ2.hom ▷ a5 ⊗≫ 𝟙 a5 := ⟨_, rfl⟩
  have hK : 𝟙 (a5' ≫ ub ≫ a1 ≫ s ≫ a2 ≫ b4) ⊗≫ a5' ◁ K' ⊗≫ ε5.hom ⊗≫ 𝟙 (𝟙 o₉) =
      𝟙 (a5' ≫ ub ≫ a1 ≫ s ≫ a2 ≫ b4) ⊗≫ R1.inv ▷ b4 ⊗≫ ν4.hom ⊗≫ 𝟙 (𝟙 o₉) := by
    rw [← hRform, hK', hY']
    bicategory
  calc _ = 𝟙 _ ⊗≫ η5.hom ▷ (ub ≫ a1 ≫ s ≫ a2 ≫ b4) ⊗≫
        a5 ◁ (𝟙 (a5' ≫ ub ≫ a1 ≫ s ≫ a2 ≫ b4) ⊗≫ R1.inv ▷ b4 ⊗≫ ν4.hom ⊗≫ 𝟙 (𝟙 o₉)) ⊗≫ 𝟙 a5 := by
        rw [hZR]
        bicategory
    _ = 𝟙 _ ⊗≫ (η5.hom ▷ (ub ≫ a1 ≫ s ≫ a2 ≫ b4) ≫ (a5 ≫ a5') ◁ K') ⊗≫ a5 ◁ ε5.hom ⊗≫ 𝟙 a5 := by
        rw [← hK]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 o₈ ◁ K' ≫ η5.hom ▷ a5) ⊗≫ a5 ◁ ε5.hom ⊗≫ 𝟙 a5 := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ K' ⊗≫ (η5.hom ▷ a5 ≫ (α_ a5 a5' a5).hom ≫ a5 ◁ ε5.hom) ⊗≫ 𝟙 a5 := by
        bicategory
    _ = _ := by
        rw [tri5, hK']
        bicategory

/-- **Step (b) of (ZC), abstractly**: `Λ₁` (the text of `zcLambda₁` with `zbTheta` unfolded) is `(F1 ▷ b2) ; n1 ; Y'`, `Y'` the
opening `L3` followed by the kills `σ`, `η1⁻¹`. -/
theorem lambda₁_eq_brickForm {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ : C}
    {b1 : o₁ ⟶ o₂} {a0 : o₂ ⟶ o₃} {b2 : o₃ ⟶ o₄} {b2' : o₄ ⟶ o₃}
    {u' : o₁ ⟶ o₈} {ub : o₈ ⟶ o₁} {a5 : o₈ ⟶ o₉} {t' : o₉ ⟶ o₄}
    {a1 : o₁ ⟶ o₅} {s : o₅ ⟶ o₆} {a2 : o₆ ⟶ o₇} {t : o₇ ⟶ o₃} {b4 : o₇ ⟶ o₉} {b4' : o₉ ⟶ o₇}
    (F1 : b1 ≫ a0 ≅ a1 ≫ s ≫ a2 ≫ t) (ρ1 : u' ≫ ub ≅ 𝟙 o₁) (ρ2 : ub ≫ u' ≅ 𝟙 o₈)
    (ZR : a5 ≫ b4' ≅ (ub ≫ a1 ≫ s) ≫ a2)
    (n0 : t' ≫ b2' ≅ b4' ≫ t) (n1 : t ≫ b2 ≅ b4 ≫ t') (ν5 : b2' ≫ b2 ≅ 𝟙 o₄) (ν4 : b4' ≫ b4 ≅ 𝟙 o₉)
    (Y' : a1 ≫ s ≫ a2 ≫ b4 ⟶ u' ≫ a5)
    (hb1 : 𝟙 (((ub ≫ a1 ≫ s) ≫ a2) ≫ b4) ⊗≫ ZR.inv ▷ b4 ⊗≫ a5 ◁ ν4.hom ⊗≫ 𝟙 a5 =
      𝟙 (((ub ≫ a1 ≫ s) ≫ a2) ≫ b4) ⊗≫ ub ◁ Y' ⊗≫ ρ2.hom ▷ a5 ⊗≫ 𝟙 a5)
    (hnat : t' ◁ ν5.hom ≫ (ρ_ t').hom ≫ (λ_ t').inv =
      ((α_ t' b2' b2).symm ≪≫ whiskerRightIso n0 b2 ≪≫ α_ b4' t b2 ≪≫ whiskerLeftIso b4' n1 ≪≫
        (α_ b4' b4 t').symm).hom ≫ ν4.hom ▷ t')
    (hsym : ρ1.hom ▷ u' ≫ (λ_ u').hom = (α_ u' ub u').hom ≫ u' ◁ ρ2.hom ≫ (ρ_ u').hom) :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso
          (F1 ≪⊗≫ whiskerRightIso ρ1.symm (a1 ≫ s ≫ a2 ≫ t) ≪⊗≫ whiskerLeftIso u' (whiskerRightIso ZR.symm t) ≪⊗≫
            whiskerLeftIso (u' ≫ a5) n0.symm ≪⊗≫ Iso.refl (u' ≫ a5 ≫ t' ≫ b2')) b2 ≪⊗≫
        whiskerLeftIso (u' ≫ a5 ≫ t') ν5 ≪⊗≫ Iso.refl _ : b1 ≫ a0 ≫ b2 ≅ u' ≫ a5 ≫ t').hom =
      𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ (a1 ≫ s ≫ a2) ◁ n1.hom ⊗≫ Y' ▷ t' ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
  have hnat' : n0.inv ▷ b2 ≫ (α_ t' b2' b2).hom ≫ t' ◁ ν5.hom ≫ (ρ_ t').hom ≫ (λ_ t').inv =
      (α_ b4' t b2).hom ≫ b4' ◁ n1.hom ≫ (α_ b4' b4 t').inv ≫ ν4.hom ▷ t' := by
    rw [hnat]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  have zig1 : (λ_ u').inv ≫ ρ1.inv ▷ u' ≫ (α_ u' ub u').hom ≫ u' ◁ ρ2.hom ≫ (ρ_ u').hom = 𝟙 u' := by
    rw [← hsym]
    simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ ρ1.inv ▷ (a1 ≫ s ≫ a2 ≫ t ≫ b2) ⊗≫ u' ◁ (ZR.inv ▷ (t ≫ b2)) ⊗≫
        (u' ≫ a5) ◁ (n0.inv ▷ b2 ≫ (α_ t' b2' b2).hom ≫ t' ◁ ν5.hom ≫ (ρ_ t').hom ≫ (λ_ t').inv) ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ ρ1.inv ▷ (a1 ≫ s ≫ a2 ≫ t ≫ b2) ⊗≫
        u' ◁ (ZR.inv ▷ (t ≫ b2) ≫ (a5 ≫ b4') ◁ n1.hom) ⊗≫ (u' ≫ a5) ◁ (ν4.hom ▷ t') ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
        rw [hnat']
        simp only [whiskerLeft_comp]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ ρ1.inv ▷ (a1 ≫ s ≫ a2 ≫ t ≫ b2) ⊗≫
        u' ◁ (((ub ≫ a1 ≫ s) ≫ a2) ◁ n1.hom ≫ ZR.inv ▷ (b4 ≫ t')) ⊗≫ (u' ≫ a5) ◁ (ν4.hom ▷ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        rw [← whisker_exchange]
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫
        (ρ1.inv ▷ ((a1 ≫ s ≫ a2) ≫ t ≫ b2) ≫ (u' ≫ ub) ◁ ((a1 ≫ s ≫ a2) ◁ n1.hom)) ⊗≫
        u' ◁ ((𝟙 (((ub ≫ a1 ≫ s) ≫ a2) ≫ b4) ⊗≫ ZR.inv ▷ b4 ⊗≫ a5 ◁ ν4.hom ⊗≫ 𝟙 a5) ▷ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫
        (𝟙 o₁ ◁ ((a1 ≫ s ≫ a2) ◁ n1.hom) ≫ ρ1.inv ▷ ((a1 ≫ s ≫ a2) ≫ b4 ≫ t')) ⊗≫
        u' ◁ ((𝟙 (((ub ≫ a1 ≫ s) ≫ a2) ≫ b4) ⊗≫ ub ◁ Y' ⊗≫ ρ2.hom ▷ a5 ⊗≫ 𝟙 a5) ▷ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        rw [← whisker_exchange, hb1]
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ (a1 ≫ s ≫ a2) ◁ n1.hom ⊗≫
        (ρ1.inv ▷ ((a1 ≫ s ≫ a2 ≫ b4) ≫ t') ≫ (u' ≫ ub) ◁ (Y' ▷ t')) ⊗≫ u' ◁ (ρ2.hom ▷ (a5 ≫ t')) ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ (a1 ≫ s ≫ a2) ◁ n1.hom ⊗≫
        (𝟙 o₁ ◁ (Y' ▷ t') ≫ ρ1.inv ▷ ((u' ≫ a5) ≫ t')) ⊗≫ u' ◁ (ρ2.hom ▷ (a5 ≫ t')) ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        rw [← whisker_exchange]
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ (a1 ≫ s ≫ a2) ◁ n1.hom ⊗≫ Y' ▷ t' ⊗≫
        ((λ_ u').inv ≫ ρ1.inv ▷ u' ≫ (α_ u' ub u').hom ≫ u' ◁ ρ2.hom ≫ (ρ_ u').hom) ▷ (a5 ≫ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        simp only [comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [zig1]
        bicategory

end Cattrace.ZbThetaEqSnkAbstract
