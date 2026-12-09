import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Step (d) of the middle region of ζ, abstractly: the two brick forms agree (any bicategory)

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD, 2026-12-02), in the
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

* `brick_between_hexS_frames hS1 hS2 η0 ε0 L1 F2 Q₁ Q₂ hL1i hF2 tri0 hB` — the brick between two hexagon-shaped cells `hS1 : a1' ⊙ b1 ⊙ a0 ≅ s ⊙ a2 ⊙ t`,
  `hS2 : a0 ⊙ b2 ⊙ a3' ≅ u ⊙ a4 ⊙ v`, for free 2-cells `Q₁`, `Q₂`: `(hS1 ▷ (b2 ⊙ a3')) ; (Q₁ ▷ a3') = ((a1' ⊙ b1) ◁ hS2) ; (a1' ◁ Q₂)`. Hypotheses:
  `L1⁻¹` is `hS1⁻¹` followed by `ε0` (`hL1i`), `F2` is `η0` followed by `hS2` (`hF2`), the right triangle identity of `η0 : 𝟙 ≅ a0' ⊙ a0`,
  `ε0 : a0 ⊙ a0' ≅ 𝟙` (`tri0`), and the brick in the frame of `L1`, `F2` (`hB`): `F2⁻¹` followed by `Q₁ ▷ a3'` equals `L1⁻¹` followed by `a1' ◁ Q₂`.
  Two interchanges. Applied at `hS1 = hexS A X Y`, `hS2 = hexS Y A X`, the unit and the counit of `a_{Y,A,X}`, `L1 = hexSVarLast A X Y`,
  `F2 = hexSVarFirst Y A X` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), with `tri0` the landed `assocEquiv_right_triangle Y A X`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`) and `hB` read off the landed `braid_kill_through_yangBaxter_second_eq A Y X`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterSecond`) with `breenFramedIsoMirror`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror`) unfolded.
* `brickForm₁_eq_brickForm₂ hS1 hS2 η1 ε3 F1 L2 n1 L3 σ n2 F3 τ Y' X Q₁ Q₂ hF1 hL2 hY' hX hQ₁ hQ₂ hG` — the two brick forms agree:
  `(F1 ▷ b2) ; ((a1 ⊙ s ⊙ a2) ◁ n1) ; (Y' ▷ t') = (b1 ◁ L2) ; (n2⁻¹ ▷ (a4 ⊙ v ⊙ a3)) ; (u' ◁ X)`. `hG` is the conclusion of `brick_between_hexS_frames`; the other
  hypotheses give the cells in terms of the hexagons: `F1` is `η1` followed by `hS1`, `L2` is `ε3⁻¹` followed by `hS2`, `Y'` is `L3`, `σ`, `η1⁻¹`, `X`
  is `F3`, `τ`, `ε3`, `Q₁` is `n1`, `L3`, `σ`, `Q₂` is `n2⁻¹`, `F3`, `τ`. The unit `η1` and the counit `ε3` pass the other cells by interchanges and
  cancel. Applied at `η1` the unit of `a_{A,X,Y}`, `ε3` the counit of `a_{X,Y,A}`, `F1 = hexSVarFirst A X Y`, `L2 = hexSVarLast Y A X`,
  `n1 = braidNat (braid A Y) (𝟙 X)`, `L3 = hexSVarLast A Y X`, `σ = whiskerLeftEquivCounit A ν_{X,Y}`, `n2 = braidNat (braid A X) (𝟙 Y)`,
  `F3 = hexSVarFirst X A Y`, `τ = whiskerRightEquivCounit ν_{X,Y} A`; there the two sides are the brick forms `N₁`, `N₂` of steps (b) and (c).

**Proof.** Interchanges (`whisker_exchange`, four in the module), the hypotheses, and coherence.

**The class.** Any bicategory; nothing of a monoidal structure enters the statements or the proofs.

**Source.** No document states these lemmas; they are the abstract shapes of the steps of the proof of (ZC).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ZbThetaEqSnkAbstract

/-- The brick between the two hexagons `S`: from the brick in its landed frame (`hB`) to the frame of `Λ`. -/
theorem brick_between_hexS_frames {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ : C}
    {a1' : o₅ ⟶ o₁} {b1 : o₁ ⟶ o₂} {a0 : o₂ ⟶ o₃} {a0' : o₃ ⟶ o₂} {b2 : o₃ ⟶ o₄} {a3' : o₄ ⟶ o₁₂}
    {s : o₅ ⟶ o₆} {a2 : o₆ ⟶ o₇} {t : o₇ ⟶ o₃} {u : o₂ ⟶ o₁₀} {a4 : o₁₀ ⟶ o₁₁} {v : o₁₁ ⟶ o₁₂}
    {u' : o₁ ⟶ o₈} {a5 : o₈ ⟶ o₉} {t' : o₉ ⟶ o₄}
    (hS1 : a1' ≫ b1 ≫ a0 ≅ s ≫ a2 ≫ t) (hS2 : a0 ≫ b2 ≫ a3' ≅ u ≫ a4 ≫ v)
    (η0 : 𝟙 o₃ ≅ a0' ≫ a0) (ε0 : a0 ≫ a0' ≅ 𝟙 o₂)
    (L1 : a1' ≫ b1 ≅ s ≫ a2 ≫ t ≫ a0') (F2 : b2 ≫ a3' ≅ a0' ≫ u ≫ a4 ≫ v)
    (Q₁ : s ≫ a2 ≫ t ≫ b2 ⟶ a1' ≫ u' ≫ a5 ≫ t') (Q₂ : b1 ≫ u ≫ a4 ≫ v ⟶ u' ≫ a5 ≫ t' ≫ a3')
    (hL1i : L1.inv = 𝟙 _ ⊗≫ hS1.inv ▷ a0' ⊗≫ (a1' ≫ b1) ◁ ε0.hom ⊗≫ 𝟙 (a1' ≫ b1))
    (hF2 : F2.hom = 𝟙 _ ⊗≫ η0.hom ▷ (b2 ≫ a3') ⊗≫ a0' ◁ hS2.hom ⊗≫ 𝟙 (a0' ≫ u ≫ a4 ≫ v))
    (tri0 : a0 ◁ η0.hom ≫ (α_ a0 a0' a0).inv ≫ ε0.hom ▷ a0 = (ρ_ a0).hom ≫ (λ_ a0).inv)
    (hB : 𝟙 (s ≫ a2 ≫ t ≫ a0' ≫ u ≫ a4 ≫ v) ⊗≫ (s ≫ a2 ≫ t) ◁ F2.inv ⊗≫ Q₁ ▷ a3' ⊗≫
        𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') =
      𝟙 (s ≫ a2 ≫ t ≫ a0' ≫ u ≫ a4 ≫ v) ⊗≫ L1.inv ▷ (u ≫ a4 ≫ v) ⊗≫ a1' ◁ Q₂ ⊗≫
        𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3')) :
    𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ hS1.hom ▷ (b2 ≫ a3') ⊗≫ Q₁ ▷ a3' ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') =
      𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ (a1' ≫ b1) ◁ hS2.hom ⊗≫ a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
  calc _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ hS1.hom ▷ (b2 ≫ a3') ⊗≫ (s ≫ a2 ≫ t) ◁ (F2.hom ≫ F2.inv) ⊗≫
        Q₁ ▷ a3' ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ hS1.hom ▷ (b2 ≫ a3') ⊗≫ (s ≫ a2 ≫ t) ◁ F2.hom ⊗≫
        (𝟙 (s ≫ a2 ≫ t ≫ a0' ≫ u ≫ a4 ≫ v) ⊗≫ (s ≫ a2 ≫ t) ◁ F2.inv ⊗≫ Q₁ ▷ a3' ⊗≫
          𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3')) := by
        simp only [whiskerLeft_comp]
        bicategory
    _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ hS1.hom ▷ (b2 ≫ a3') ⊗≫
        ((s ≫ a2 ≫ t) ◁ F2.hom ≫ hS1.inv ▷ (a0' ≫ u ≫ a4 ≫ v)) ⊗≫ (a1' ≫ b1) ◁ (ε0.hom ▷ (u ≫ a4 ≫ v)) ⊗≫
        a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
        rw [hB, hL1i]
        bicategory
    _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ hS1.hom ▷ (b2 ≫ a3') ⊗≫
        (hS1.inv ▷ (b2 ≫ a3') ≫ (a1' ≫ b1 ≫ a0) ◁ F2.hom) ⊗≫ (a1' ≫ b1) ◁ (ε0.hom ▷ (u ≫ a4 ≫ v)) ⊗≫
        a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
        rw [whisker_exchange]
    _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ (hS1.hom ≫ hS1.inv) ▷ (b2 ≫ a3') ⊗≫
        (a1' ≫ b1 ≫ a0) ◁ (η0.hom ▷ (b2 ≫ a3')) ⊗≫
        (a1' ≫ b1) ◁ ((a0 ≫ a0') ◁ hS2.hom ≫ ε0.hom ▷ (u ≫ a4 ≫ v)) ⊗≫
        a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
        rw [hF2]
        simp only [comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ (a1' ≫ b1 ≫ a0) ◁ (η0.hom ▷ (b2 ≫ a3')) ⊗≫
        (a1' ≫ b1) ◁ (ε0.hom ▷ (a0 ≫ b2 ≫ a3') ≫ 𝟙 o₂ ◁ hS2.hom) ⊗≫
        a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
        rw [whisker_exchange, Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫
        (a1' ≫ b1) ◁ ((a0 ◁ η0.hom ≫ (α_ a0 a0' a0).inv ≫ ε0.hom ▷ a0) ▷ (b2 ≫ a3')) ⊗≫
        (a1' ≫ b1) ◁ hS2.hom ⊗≫ a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
        simp only [comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = _ := by
        rw [tri0]
        bicategory

/-- **Step (d) of (ZC), abstractly**: `N₁ = N₂`, given the brick between the two hexagons `S` (`hG`, from `brick_between_hexS_frames`). -/
theorem brickForm₁_eq_brickForm₂ {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ : C}
    {a1 : o₁ ⟶ o₅} {a1' : o₅ ⟶ o₁} {b1 : o₁ ⟶ o₂} {a0 : o₂ ⟶ o₃} {b2 : o₃ ⟶ o₄} {a3 : o₁₂ ⟶ o₄} {a3' : o₄ ⟶ o₁₂}
    {s : o₅ ⟶ o₆} {s' : o₆ ⟶ o₅} {a2 : o₆ ⟶ o₇} {t : o₇ ⟶ o₃} {u : o₂ ⟶ o₁₀} {a4 : o₁₀ ⟶ o₁₁} {v : o₁₁ ⟶ o₁₂}
    {v' : o₁₂ ⟶ o₁₁} {u' : o₁ ⟶ o₈} {a5 : o₈ ⟶ o₉} {t' : o₉ ⟶ o₄} {b4 : o₇ ⟶ o₉} {b3 : o₈ ⟶ o₁₀}
    (hS1 : a1' ≫ b1 ≫ a0 ≅ s ≫ a2 ≫ t) (hS2 : a0 ≫ b2 ≫ a3' ≅ u ≫ a4 ≫ v)
    (η1 : 𝟙 o₁ ≅ a1 ≫ a1') (ε3 : a3' ≫ a3 ≅ 𝟙 o₄)
    (F1 : b1 ≫ a0 ≅ a1 ≫ s ≫ a2 ≫ t) (L2 : a0 ≫ b2 ≅ u ≫ a4 ≫ v ≫ a3)
    (n1 : t ≫ b2 ≅ b4 ≫ t') (L3 : a2 ≫ b4 ≅ s' ≫ a1' ≫ u' ≫ a5) (σ : s ≫ s' ≅ 𝟙 o₅)
    (n2 : u' ≫ b3 ≅ b1 ≫ u) (F3 : b3 ≫ a4 ≅ a5 ≫ t' ≫ a3' ≫ v') (τ : v' ≫ v ≅ 𝟙 o₁₂)
    (Y' : a1 ≫ s ≫ a2 ≫ b4 ⟶ u' ≫ a5) (X : b3 ≫ a4 ≫ v ≫ a3 ⟶ a5 ≫ t')
    (Q₁ : s ≫ a2 ≫ t ≫ b2 ⟶ a1' ≫ u' ≫ a5 ≫ t') (Q₂ : b1 ≫ u ≫ a4 ≫ v ⟶ u' ≫ a5 ≫ t' ≫ a3')
    (hF1 : F1.hom = 𝟙 _ ⊗≫ η1.hom ▷ (b1 ≫ a0) ⊗≫ a1 ◁ hS1.hom ⊗≫ 𝟙 (a1 ≫ s ≫ a2 ≫ t))
    (hL2 : L2.hom = 𝟙 _ ⊗≫ (a0 ≫ b2) ◁ ε3.inv ⊗≫ hS2.hom ▷ a3 ⊗≫ 𝟙 (u ≫ a4 ≫ v ≫ a3))
    (hY' : Y' = 𝟙 _ ⊗≫ (a1 ≫ s) ◁ L3.hom ⊗≫ a1 ◁ (σ.hom ▷ (a1' ≫ u' ≫ a5)) ⊗≫ η1.inv ▷ (u' ≫ a5) ⊗≫ 𝟙 (u' ≫ a5))
    (hX : X = 𝟙 _ ⊗≫ F3.hom ▷ (v ≫ a3) ⊗≫ (a5 ≫ t' ≫ a3') ◁ (τ.hom ▷ a3) ⊗≫ (a5 ≫ t') ◁ ε3.hom ⊗≫ 𝟙 (a5 ≫ t'))
    (hQ₁ : Q₁ = 𝟙 _ ⊗≫ (s ≫ a2) ◁ n1.hom ⊗≫ s ◁ (L3.hom ▷ t') ⊗≫ σ.hom ▷ (a1' ≫ u' ≫ a5 ≫ t') ⊗≫
      𝟙 (a1' ≫ u' ≫ a5 ≫ t'))
    (hQ₂ : Q₂ = 𝟙 _ ⊗≫ n2.inv ▷ (a4 ≫ v) ⊗≫ u' ◁ (F3.hom ▷ v) ⊗≫ (u' ≫ a5 ≫ t' ≫ a3') ◁ τ.hom ⊗≫
      𝟙 (u' ≫ a5 ≫ t' ≫ a3'))
    (hG : 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ hS1.hom ▷ (b2 ≫ a3') ⊗≫ Q₁ ▷ a3' ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') =
      𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ (a1' ≫ b1) ◁ hS2.hom ⊗≫ a1' ◁ Q₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3')) :
    𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ F1.hom ▷ b2 ⊗≫ (a1 ≫ s ≫ a2) ◁ n1.hom ⊗≫ Y' ▷ t' ⊗≫ 𝟙 (u' ≫ a5 ≫ t') =
      𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ b1 ◁ L2.hom ⊗≫ n2.inv ▷ (a4 ≫ v ≫ a3) ⊗≫ u' ◁ X ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : a1' ≫ b1 ≫ a0 ≫ b2 ⟶ a1' ≫ u' ≫ a5 ≫ t', G₁ = 𝟙 _ ⊗≫ hS1.hom ▷ b2 ⊗≫ Q₁ := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G₂ : b1 ≫ a0 ≫ b2 ≫ a3' ⟶ u' ≫ a5 ≫ t' ≫ a3', G₂ = 𝟙 _ ⊗≫ b1 ◁ hS2.hom ⊗≫ Q₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : b1 ≫ a0 ≫ b2 ⟶ u' ≫ a5 ≫ t',
      N = 𝟙 _ ⊗≫ (b1 ≫ a0 ≫ b2) ◁ ε3.inv ⊗≫ G₂ ▷ a3 ⊗≫ (u' ≫ a5 ≫ t') ◁ ε3.hom ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := ⟨_, rfl⟩
  have hGG : 𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ G₁ ▷ a3' ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') =
      𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ a1' ◁ G₂ ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3') := by
    rw [hG₁, hG₂]
    refine Eq.trans ?_ (hG.trans ?_) <;> bicategory
  have hG₁N : G₁ = 𝟙 _ ⊗≫ a1' ◁ N ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t') := by
    calc G₁ = 𝟙 _ ⊗≫ G₁ ⊗≫ (a1' ≫ u' ≫ a5 ≫ t') ◁ (ε3.inv ≫ ε3.hom) ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t') := by
          rw [Iso.inv_hom_id]
          bicategory
      _ = 𝟙 _ ⊗≫ (G₁ ▷ 𝟙 o₄ ≫ (a1' ≫ u' ≫ a5 ≫ t') ◁ ε3.inv) ⊗≫ (a1' ≫ u' ≫ a5 ≫ t') ◁ ε3.hom ⊗≫
          𝟙 (a1' ≫ u' ≫ a5 ≫ t') := by
          simp only [whiskerLeft_comp]
          bicategory
      _ = 𝟙 _ ⊗≫ ((a1' ≫ b1 ≫ a0 ≫ b2) ◁ ε3.inv ≫ G₁ ▷ (a3' ≫ a3)) ⊗≫ (a1' ≫ u' ≫ a5 ≫ t') ◁ ε3.hom ⊗≫
          𝟙 (a1' ≫ u' ≫ a5 ≫ t') := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (a1' ≫ b1 ≫ a0 ≫ b2) ◁ ε3.inv ⊗≫
          (𝟙 (a1' ≫ b1 ≫ a0 ≫ b2 ≫ a3') ⊗≫ G₁ ▷ a3' ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t' ≫ a3')) ▷ a3 ⊗≫
          (a1' ≫ u' ≫ a5 ≫ t') ◁ ε3.hom ⊗≫ 𝟙 (a1' ≫ u' ≫ a5 ≫ t') := by
          bicategory
      _ = _ := by
          rw [hGG, hN]
          bicategory
  calc _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ η1.hom ▷ (b1 ≫ a0 ≫ b2) ⊗≫ a1 ◁ G₁ ⊗≫ η1.inv ▷ (u' ≫ a5 ≫ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        rw [hF1, hY', hG₁, hQ₁]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ (η1.hom ▷ (b1 ≫ a0 ≫ b2) ≫ (a1 ≫ a1') ◁ N) ⊗≫ η1.inv ▷ (u' ≫ a5 ≫ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        rw [hG₁N]
        bicategory
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ (𝟙 o₁ ◁ N ≫ η1.hom ▷ (u' ≫ a5 ≫ t')) ⊗≫ η1.inv ▷ (u' ≫ a5 ≫ t') ⊗≫
        𝟙 (u' ≫ a5 ≫ t') := by
        rw [← whisker_exchange]
    _ = 𝟙 (b1 ≫ a0 ≫ b2) ⊗≫ N ⊗≫ (η1.hom ≫ η1.inv) ▷ (u' ≫ a5 ≫ t') ⊗≫ 𝟙 (u' ≫ a5 ≫ t') := by
        simp only [comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id, hN, hG₂, hQ₂, hL2, hX]
        bicategory

end Cattrace.ZbThetaEqSnkAbstract
