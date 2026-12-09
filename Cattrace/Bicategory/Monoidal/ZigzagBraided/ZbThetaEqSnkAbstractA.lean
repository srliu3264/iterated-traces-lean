import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Step (a) of the middle region of ζ, abstractly: the region from an equation `Λ₁ = Λ₂` of two cells (any bicategory)

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD, 2026-12-02), in the
namespace `Cattrace.ZbThetaEqSnkAbstract`. The letters are free 1-cells and free 2-isomorphisms (and a few free 2-cells); every hypothesis is an equation
between composites of them. Here: 1-cells `p`, `p'`, `a`, `q`, `q'`, `m₁`, `m₂`, `m₃`, with `m = m₁ ⊙ m₂ ⊙ m₃`, and 2-isomorphisms `νp : p ⊙ p' ≅ 𝟙`,
`νp' : p' ⊙ p ≅ 𝟙`, `νq : q ⊙ q' ≅ 𝟙`, `νq' : q' ⊙ q ≅ 𝟙`, `Θ : p' ⊙ a ≅ m ⊙ q'`, `Θs : a ⊙ q ≅ p ⊙ m` (`⊙` is composition in diagrammatic order).

**The letters (ZC), (ζ-snk) and the steps.** (ZC) is the name of the proposition `ZbThetaEqSnk Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`, the middle region of the comparison of ζ built through the source with ζ built
through the sink: `ν_{Y,A⊗X}⁻¹` followed by `zbTheta A X Y` equals `ν_{Y⊗A,X}⁻¹` followed by `zbThetaSnk Y A X`, on three 0-cells (`zbTheta` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`, `zbThetaSnk` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`); (ζ-snk) is
that comparison. The proof of (ZC) has four steps: (a) (ZC) from an equation `Λ₁ = Λ₂` of two cells (`zcLambda₁ Y A X`, `zcLambda₂ Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq`), (b) `Λ₁` in a brick form `N₁`, (c) `Λ₂` in a brick form `N₂`, (d) `N₁ = N₂`. The declaration
docstrings below use these names.

* `thetaEqSnk_of_lambdaEq νp νp' νq νq' Θ Θs symp symq hΛ` — if `(Θ ▷ q) ; (m ◁ νq')` equals `(p' ◁ Θs) ; (νp' ▷ m)` (the hypothesis `hΛ`, an equation of 2-isomorphisms
  `p' ⊙ a ⊙ q ≅ m`), then `(νp⁻¹ ▷ a) ; (p ◁ Θ) = (a ◁ νq⁻¹) ; (Θs ▷ q')`, an equation of 2-isomorphisms `a ≅ p ⊙ m ⊙ q'`. The hypotheses `symp`,
  `symq` are zigzag equations: `(νp ▷ p) ; λ_p = α ; (p ◁ νp') ; ρ_p`, and the same for `νq'`, `νq` at `q'`.

**Proof.** With `Λ` the common value of the two sides of `hΛ`: `Θ = ((p' ⊙ a) ◁ νq⁻¹) ; (Λ ▷ q')` by one interchange and the zigzag `symq`;
`Θs = (νp⁻¹ ▷ (a ⊙ q)) ; (p ◁ Λ)` by one interchange and the zigzag `symp`; then one more interchange (`whisker_exchange`, three in all) and
coherence.

**The application.** `Cattrace.ZigzagBraided.zbThetaEqSnk_of_lambdaEq` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq`) takes the theorem at `νp = ν_{Y,A⊗X}`,
`νp' = ν_{A⊗X,Y}`, `νq = ν_{Y⊗A,X}`, `νq' = ν_{X,Y⊗A}` (`ν` the syllepsis), `Θ = zbTheta A X Y`, `Θs = zbThetaSnk Y A X`, with the symmetry axiom
`syllepsis_symmetry` of `SymmetricMonoidalBicategoryWeak` at `(Y, A ⊗ X)` and at `(X, Y ⊗ A)` for `symp`, `symq`; there `hΛ` is `ZbLambdaEq Y A X` and
the conclusion is (ZC).

**The class.** Any bicategory; nothing of a monoidal structure enters the statements or the proofs.

**Source.** No document states these lemmas; they are the abstract shapes of the steps of the proof of (ZC).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ZbThetaEqSnkAbstract

/-- **Step (a) of (ZC), abstractly.** From `Λ₁ = Λ₂` to the middle region of (ζ-snk): `Θ = (p' a ◁ νq⁻¹) ; (Λ ▷ q')` by one interchange
and the zigzag `symq`; `Θs = (νp⁻¹ ▷ a q) ; (p ◁ Λ)` by one interchange and the zigzag `symp`; then one interchange. -/
theorem thetaEqSnk_of_lambdaEq {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ x y : C}
    {p : o₁ ⟶ o₂} {p' : o₂ ⟶ o₁} {a : o₁ ⟶ o₃} {q : o₃ ⟶ o₄} {q' : o₄ ⟶ o₃}
    {m₁ : o₂ ⟶ x} {m₂ : x ⟶ y} {m₃ : y ⟶ o₄}
    (νp : p ≫ p' ≅ 𝟙 o₁) (νp' : p' ≫ p ≅ 𝟙 o₂) (νq : q ≫ q' ≅ 𝟙 o₃) (νq' : q' ≫ q ≅ 𝟙 o₄)
    (Θ : p' ≫ a ≅ m₁ ≫ m₂ ≫ m₃ ≫ q') (Θs : a ≫ q ≅ p ≫ m₁ ≫ m₂ ≫ m₃)
    (symp : νp.hom ▷ p ≫ (λ_ p).hom = (α_ p p' p).hom ≫ p ◁ νp'.hom ≫ (ρ_ p).hom)
    (symq : νq'.hom ▷ q' ≫ (λ_ q').hom = (α_ q' q q').hom ≫ q' ◁ νq.hom ≫ (ρ_ q').hom)
    (hΛ : (Iso.refl _ ≪⊗≫ whiskerRightIso Θ q ≪⊗≫ whiskerLeftIso (m₁ ≫ m₂ ≫ m₃) νq' ≪⊗≫ Iso.refl _ :
        p' ≫ a ≫ q ≅ m₁ ≫ m₂ ≫ m₃) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso p' Θs ≪⊗≫ whiskerRightIso νp' (m₁ ≫ m₂ ≫ m₃) ≪⊗≫ Iso.refl _) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso νp.symm a ≪⊗≫ whiskerLeftIso p Θ : a ≅ p ≫ m₁ ≫ m₂ ≫ m₃ ≫ q') =
      Iso.refl _ ≪⊗≫ whiskerLeftIso a νq.symm ≪⊗≫ whiskerRightIso Θs q' ≪⊗≫ Iso.refl _ := by
  obtain ⟨L, hL₁⟩ : ∃ L : p' ≫ a ≫ q ≅ m₁ ≫ m₂ ≫ m₃,
      L = Iso.refl _ ≪⊗≫ whiskerRightIso Θ q ≪⊗≫ whiskerLeftIso (m₁ ≫ m₂ ≫ m₃) νq' ≪⊗≫ Iso.refl _ := ⟨_, rfl⟩
  have hL₂ : L = Iso.refl _ ≪⊗≫ whiskerLeftIso p' Θs ≪⊗≫ whiskerRightIso νp' (m₁ ≫ m₂ ≫ m₃) ≪⊗≫ Iso.refl _ :=
    hL₁.trans hΛ
  have zigq : (ρ_ q').inv ≫ q' ◁ νq.inv ≫ (α_ q' q q').inv ≫ νq'.hom ▷ q' ≫ (λ_ q').hom = 𝟙 q' := by
    rw [symq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  have zigp : (λ_ p).inv ≫ νp.inv ▷ p ≫ (α_ p p' p).hom ≫ p ◁ νp'.hom ≫ (ρ_ p).hom = 𝟙 p := by
    rw [← symp]
    simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
  have hΘ : Θ.hom = 𝟙 _ ⊗≫ (p' ≫ a) ◁ νq.inv ⊗≫ L.hom ▷ q' ⊗≫ 𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ q') := by
    calc Θ.hom = 𝟙 _ ⊗≫ Θ.hom ⊗≫
          (m₁ ≫ m₂ ≫ m₃) ◁ ((ρ_ q').inv ≫ q' ◁ νq.inv ≫ (α_ q' q q').inv ≫ νq'.hom ▷ q' ≫ (λ_ q').hom) ⊗≫
          𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ q') := by
          rw [zigq]
          bicategory
      _ = 𝟙 _ ⊗≫ (Θ.hom ▷ 𝟙 o₃ ≫ (m₁ ≫ m₂ ≫ m₃ ≫ q') ◁ νq.inv) ⊗≫ (m₁ ≫ m₂ ≫ m₃) ◁ (νq'.hom ▷ q') ⊗≫
          𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ q') := by
          simp only [whiskerLeft_comp]
          bicategory
      _ = 𝟙 _ ⊗≫ ((p' ≫ a) ◁ νq.inv ≫ Θ.hom ▷ (q ≫ q')) ⊗≫ (m₁ ≫ m₂ ≫ m₃) ◁ (νq'.hom ▷ q') ⊗≫
          𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ q') := by
          rw [← whisker_exchange]
      _ = _ := by
          rw [hL₁]
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
            BicategoricalCoherence.iso, comp_whiskerRight, Category.assoc]
          bicategory
  have hΘs : Θs.hom = 𝟙 _ ⊗≫ νp.inv ▷ (a ≫ q) ⊗≫ p ◁ L.hom ⊗≫ 𝟙 (p ≫ m₁ ≫ m₂ ≫ m₃) := by
    calc Θs.hom = 𝟙 _ ⊗≫ Θs.hom ⊗≫
          ((λ_ p).inv ≫ νp.inv ▷ p ≫ (α_ p p' p).hom ≫ p ◁ νp'.hom ≫ (ρ_ p).hom) ▷ (m₁ ≫ m₂ ≫ m₃) ⊗≫
          𝟙 (p ≫ m₁ ≫ m₂ ≫ m₃) := by
          rw [zigp]
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 o₁ ◁ Θs.hom ≫ νp.inv ▷ (p ≫ m₁ ≫ m₂ ≫ m₃)) ⊗≫ p ◁ (νp'.hom ▷ (m₁ ≫ m₂ ≫ m₃)) ⊗≫
          𝟙 (p ≫ m₁ ≫ m₂ ≫ m₃) := by
          simp only [comp_whiskerRight]
          bicategory
      _ = 𝟙 _ ⊗≫ (νp.inv ▷ (a ≫ q) ≫ (p ≫ p') ◁ Θs.hom) ⊗≫ p ◁ (νp'.hom ▷ (m₁ ≫ m₂ ≫ m₃)) ⊗≫
          𝟙 (p ≫ m₁ ≫ m₂ ≫ m₃) := by
          rw [whisker_exchange]
      _ = _ := by
          rw [hL₂]
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
            BicategoricalCoherence.iso, whiskerLeft_comp, Category.assoc]
          bicategory
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 a ⊗≫ (νp.inv ▷ (a ≫ 𝟙 o₃) ≫ (p ≫ p') ◁ (a ◁ νq.inv)) ⊗≫ p ◁ (L.hom ▷ q') ⊗≫
        𝟙 (p ≫ m₁ ≫ m₂ ≫ m₃ ≫ q') := by
        rw [hΘ]
        simp only [Category.assoc]
        bicategory
    _ = 𝟙 a ⊗≫ (𝟙 o₁ ◁ (a ◁ νq.inv) ≫ νp.inv ▷ (a ≫ q ≫ q')) ⊗≫ p ◁ (L.hom ▷ q') ⊗≫
        𝟙 (p ≫ m₁ ≫ m₂ ≫ m₃ ≫ q') := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [hΘs]
        simp only [Category.assoc]
        bicategory

end Cattrace.ZbThetaEqSnkAbstract
