import Cattrace.Paper.ThreeBlockOpeningsS7.PhaseAPrime

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.Generic1`: the `.hom` GM1 pass under two frame whiskers, reassoc form (generic layer of the S7 sorting)

`s7_nstep_second_hom_framed₂ u₁ u₂ f β rest h κ`: the `.hom` twin of the landed `s7_nat_second_inv_framed` (`…S7.PhaseAPrime`) under TWO frame whiskers
`u₁ ◁ (u₂ ◁ −)`, in OQ6/reassoc form with a quantified tail `κ` (PLAN.md §8.17) — a 2-cell `β : k ⟶ k'` on the second argument passes `Σ_{f,k}.hom`
(`interchanger_naturality_right`); `…₂'` the same without the tail. Found, stated and proved by G1's hand G for the mirror instance (`…S7M.Generic`,
`s7m_nstep_second_hom_framed₂`: the GM1 pull of R4/R5 through R3 with `u₁ = R^•_I`, `u₂ = C'_R ⊗ C'_S`, `f = U_{R'} ⊗ M`); stated here once for both instances. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace MonoidalBicategory
section GM1
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **GM1, second argument, `.hom`, framed (OQ6 form), two frame whiskers.** -/
theorem s7_nstep_second_hom_framed₂' {A A' T X X' Y Y' : B} (u₁ : A ⟶ A') (u₂ : A' ⟶ X ⊗ Y) (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k')
    (rest : X' ⊗ Y' ⟶ T)
    (h : u₁ ≫ (u₂ ≫ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) = u₁ ≫ (u₂ ≫ ((𝟙 X ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)))) :
    u₁ ◁ (u₂ ◁ ((interchanger f k).hom ▷ rest)) ≫ eqToHom h ≫
        u₁ ◁ (u₂ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest))) =
      eqToHom (show u₁ ≫ (u₂ ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest)) = u₁ ≫ (u₂ ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest))) by
        simp only [Category.assoc]) ≫
      u₁ ◁ (u₂ ◁ ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ▷ rest))) ≫
      eqToHom (show u₁ ≫ (u₂ ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k') ≫ rest))) = u₁ ≫ (u₂ ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k')) ≫ rest)) by
        simp only [Category.assoc]) ≫
      u₁ ◁ (u₂ ◁ ((interchanger f k').hom ▷ rest)) ≫
      eqToHom (show u₁ ≫ (u₂ ≫ (((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) = u₁ ≫ (u₂ ≫ ((𝟙 X ⊗ₘ k') ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest))) by
        simp only [Category.assoc]) := by
  have h0 := congrArg (fun η => u₁ ◁ (u₂ ◁ (η ▷ rest))) (interchanger_naturality_right f β)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    whiskerRight_whiskerRight_eq, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h0
  rw [← cancel_mono (eqToHom (show u₁ ≫ (u₂ ≫ ((𝟙 X ⊗ₘ k') ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest))) =
    u₁ ≫ (u₂ ≫ (((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) by simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact h0.symm

/-- The same with a continuation `κ` (the `simp only` form of the assembly). -/
theorem s7_nstep_second_hom_framed₂ {A A' T X X' Y Y' : B} (u₁ : A ⟶ A') (u₂ : A' ⟶ X ⊗ Y) (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k')
    (rest : X' ⊗ Y' ⟶ T)
    (h : u₁ ≫ (u₂ ≫ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) = u₁ ≫ (u₂ ≫ ((𝟙 X ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest))))
    {Z : A ⟶ T} (κ : u₁ ≫ (u₂ ≫ ((𝟙 X ⊗ₘ k') ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest))) ⟶ Z) :
    u₁ ◁ (u₂ ◁ ((interchanger f k).hom ▷ rest)) ≫ eqToHom h ≫
        u₁ ◁ (u₂ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest))) ≫ κ =
      eqToHom (show u₁ ≫ (u₂ ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest)) = u₁ ≫ (u₂ ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest))) by
        simp only [Category.assoc]) ≫
      u₁ ◁ (u₂ ◁ ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ▷ rest))) ≫
      eqToHom (show u₁ ≫ (u₂ ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k') ≫ rest))) = u₁ ≫ (u₂ ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k')) ≫ rest)) by
        simp only [Category.assoc]) ≫
      u₁ ◁ (u₂ ◁ ((interchanger f k').hom ▷ rest)) ≫
      eqToHom (show u₁ ≫ (u₂ ≫ (((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) = u₁ ≫ (u₂ ≫ ((𝟙 X ⊗ₘ k') ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest))) by
        simp only [Category.assoc]) ≫ κ := by
  have e := congrArg (fun z => z ≫ κ) (s7_nstep_second_hom_framed₂' u₁ u₂ f β rest h)
  simp only [Category.assoc] at e
  exact e

end GM1
end MonoidalBicategory
end Cattrace
