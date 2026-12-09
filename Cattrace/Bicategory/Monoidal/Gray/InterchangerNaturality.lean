import Cattrace.Bicategory.Monoidal.Gray

/-!
# The interchanger of a Gray monoid is natural (GM1)

DAG node `lem_gray_interchanger_naturality`, in its own module (one module per node); the theorems are stated with `sorry`
(stage 2, G2, 2026-10-25), in the namespace `Cattrace.MonoidalBicategory` with the names of the node's
`lean.declarations`, and each docstring carries the proof. Source: Pstrągowski, *On dualizable objects
in monoidal bicategories*, `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
Conventions, lines 207-209 (the interchange isomorphism Σ_{f,g} and the right to suppress it, which presupposes its naturality); the derivation from the pseudofunctor axioms of `⊗` and the fields of
`Cattrace.IsGrayMonoid` is the node's (agent-written, `proof_source.by = agent`).

## Statement

Setting: B is a Gray monoid (def_gray_monoid: a monoidal bicategory def_monoidal_bicategory whose
underlying bicategory is a 2-category, with ⊗ cubical and a, L, R, π, λ, μ, ρ identities; in Lean
[MonoidalBicategory B] [IsGrayMonoid B]). Composition is diagrammatic (f ⊙ g = 'f then g', Mathlib f
≫ g); X ⊗ k := U_X ⊗ k and f ⊗ Y := f ⊗ U_Y; χ_{(f,g),(f',g')} : (f ⊙ f') ⊗ (g ⊙ g') ≅ (f ⊗ g) ⊙ (f'
⊗ g') is the tensorator (Mathlib ⊗.mapComp). The interchanger Σ_{f,k} : (f ⊗ Y) ⊙ (X' ⊗ k) ≅ (X ⊗ k)
⊙ (f ⊗ Y') (Pstrągowski line 208, his Σ_{f,g} : (1 ⊗ g)(f ⊗ 1) ⇒ (f ⊗ 1)(1 ⊗ g) in function order)
is, in any monoidal bicategory, the composite χ⁻¹_{(f,U_Y),(U_{X'},k)} ; ⊗(r_f ; l_f⁻¹, l_k ; r_k⁻¹)
; χ_{(U_X,k),(f,U_{Y'})} (Lean: Cattrace.MonoidalBicategory.interchanger f k). Claim (GM1): Σ_{f,k}
is natural in f and in k. (i) For every 2-cell α : f ⇒ f' (f, f' : X → X') and 1-cell k : Y → Y',
((α ⊗ 1_{U_Y}) ▷ (U_{X'} ⊗ k)) ; Σ_{f',k} = Σ_{f,k} ; ((U_X ⊗ k) ◁ (α ⊗ 1_{U_{Y'}})) as 2-cells (f ⊗
Y) ⊙ (X' ⊗ k) ⇒ (X ⊗ k) ⊙ (f' ⊗ Y'). (ii) For every 2-cell β : k ⇒ k' (k, k' : Y → Y') and 1-cell f
: X → X', ((f ⊗ Y) ◁ (1_{U_{X'}} ⊗ β)) ; Σ_{f,k'} = Σ_{f,k} ; ((1_{U_X} ⊗ β) ▷ (f ⊗ Y')). (Σ is
invertible by construction.)

## Proof (the node's steps)

1. Unfold Σ_{f,k} = χ⁻¹_{(f,U_Y),(U_{X'},k)} ; ⊗(r_f ; l_f⁻¹, l_k ; r_k⁻¹) ; χ_{(U_X,k),(f,U_{Y'})}
   on both sides of (i). [uses: def_gray_monoid, def_monoidal_bicategory]
2. The pseudofunctor axiom map₂_whisker_right of ⊗ (⊗(η ▷ h) = χ ; (⊗η ▷ ⊗h) ; χ⁻¹) gives (α ⊗ 1) ▷
   (U_{X'} ⊗ k) ; χ⁻¹_{(f',U_Y),(U_{X'},k)} = χ⁻¹_{(f,U_Y),(U_{X'},k)} ; ⊗((α, 1_{U_Y}) ▷ (U_{X'},
   k)), moving the whiskered 2-cell across the inverse tensorator. [uses: mathlib_pseudofunctor]
3. In the product bicategory B × B, ((α, 1) ▷ (U_{X'}, k)) ; (r_{f'} ; l_{f'}⁻¹, l_k ; r_k⁻¹) = (r_f
   ; l_f⁻¹, l_k ; r_k⁻¹) ; ((U_X, k) ◁ (α, 1)) componentwise: in the first component by the
   naturality of the unitors of B (rightUnitor_naturality, leftUnitor_inv_naturality), in the second
   both sides are l_k ; r_k⁻¹ whiskered by identities. Apply ⊗ (map₂_comp). [uses:
   mathlib_bicategory, mathlib_product_bicategory, mathlib_pseudofunctor]
4. The pseudofunctor axiom map₂_whisker_left of ⊗ gives ⊗((U_X, k) ◁ (α, 1)) ;
   χ_{(U_X,k),(f',U_{Y'})} = χ_{(U_X,k),(f,U_{Y'})} ; ((U_X ⊗ k) ◁ (α ⊗ 1)). Composing the three
   steps gives (i). [uses: mathlib_pseudofunctor]
5. (ii) is the mirror: map₂_whisker_left first (moving (f ⊗ Y) ◁ (1 ⊗ β) across χ⁻¹), the unitor
   naturality in the second component of B × B, then map₂_whisker_right. [uses:
   mathlib_pseudofunctor, mathlib_bicategory]
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]

/-- (GM1) `Σ_{f,k}` is natural in `f`: for `α : f ⇒ f'`,
`((α ⊗ U_Y) ▷ (U_{X'} ⊗ k)) ; Σ_{f',k} = Σ_{f,k} ; ((U_X ⊗ k) ◁ (α ⊗ U_{Y'}))`. Proof: unfold
`interchanger`; move `α ⊗ U_Y` whiskered by `U_{X'} ⊗ k` across the inverse tensorator by
`map₂_whisker_right` (`⊗.map₂ (η ▷ h) = χ ≫ ⊗.map₂ η ▷ ⊗.map h ≫ χ⁻¹`), so that it becomes
`⊗.map₂ ((α ×ₘ 𝟙) ▷ (𝟙 ×ₘ k))`; in the product bicategory `B × B` this 2-cell commutes with the pair of
unitor isomorphisms `(ρ_ ≪≫ λ_.symm, λ_ ≪≫ ρ_.symm)` by the naturality of the unitors of `B`
(`rightUnitor_naturality`, `leftUnitor_inv_naturality`, componentwise, `Prod.ext`); then
`map₂_whisker_left` moves the resulting `⊗.map₂ ((𝟙 ×ₘ k) ◁ (α ×ₘ 𝟙))` across the tensorator to
`(U_X ⊗ k) ◁ (α ⊗ U_{Y'})`. The invertibility of `Σ` is `interchanger` being an `Iso`. -/
theorem interchanger_naturality_left {X X' Y Y' : B} {f f' : X ⟶ X'} (α : f ⟶ f') (k : Y ⟶ Y') :
    (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) ≫ (interchanger f' k).hom =
      (interchanger f k).hom ≫ (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) := by
  have h₁ : (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) ≫
        ((tensorFun B).mapComp (f' ×ₘ 𝟙 Y) (𝟙 X' ×ₘ k)).inv =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ k)).inv ≫
        (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ×ₘ k)) := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have h₂ : ((tensorFun B).mapComp (𝟙 X ×ₘ k) (f ×ₘ 𝟙 Y')).hom ≫
        (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) =
      (tensorFun B).map₂ ((𝟙 X ×ₘ k) ◁ (α ×ₘ 𝟙 (𝟙 Y'))) ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ k) (f' ×ₘ 𝟙 Y')).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  have h₃ : ((α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ×ₘ k) :
          (f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ k) ⟶ (f' ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ k)) ≫
        ((ρ_ f' ≪≫ (λ_ f').symm).hom ×ₘ (λ_ k ≪≫ (ρ_ k).symm).hom) =
      ((ρ_ f ≪≫ (λ_ f).symm).hom ×ₘ (λ_ k ≪≫ (ρ_ k).symm).hom) ≫
        ((𝟙 X ×ₘ k) ◁ (α ×ₘ 𝟙 (𝟙 Y')) :
          (𝟙 X ×ₘ k) ≫ (f ×ₘ 𝟙 Y') ⟶ (𝟙 X ×ₘ k) ≫ (f' ×ₘ 𝟙 Y')) := by
    refine Prod.ext ?_ ?_ <;> simp
  simp only [interchanger, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  dsimp only [PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Iso.prod]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc, h₃]

/-- (GM1) `Σ_{f,k}` is natural in `k`: for `β : k ⇒ k'`,
`((f ⊗ U_Y) ◁ (U_{X'} ⊗ β)) ; Σ_{f,k'} = Σ_{f,k} ; ((U_X ⊗ β) ▷ (f ⊗ U_{Y'}))`. Proof: the mirror of
`interchanger_naturality_left`, with `map₂_whisker_left` first and `map₂_whisker_right` last. -/
theorem interchanger_naturality_right {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k') :
    (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ≫ (interchanger f k').hom =
      (interchanger f k).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ (f ⊗ₘ 𝟙 Y') := by
  have h₁ : (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ k')).inv =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ k)).inv ≫
        (tensorFun B).map₂ ((f ×ₘ 𝟙 Y) ◁ (𝟙 (𝟙 X') ×ₘ β)) := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  have h₂ : ((tensorFun B).mapComp (𝟙 X ×ₘ k) (f ×ₘ 𝟙 Y')).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ (f ⊗ₘ 𝟙 Y') =
      (tensorFun B).map₂ ((𝟙 (𝟙 X) ×ₘ β) ▷ (f ×ₘ 𝟙 Y')) ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ k') (f ×ₘ 𝟙 Y')).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have h₃ : ((f ×ₘ 𝟙 Y) ◁ (𝟙 (𝟙 X') ×ₘ β) :
          (f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ k) ⟶ (f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ k')) ≫
        ((ρ_ f ≪≫ (λ_ f).symm).hom ×ₘ (λ_ k' ≪≫ (ρ_ k').symm).hom) =
      ((ρ_ f ≪≫ (λ_ f).symm).hom ×ₘ (λ_ k ≪≫ (ρ_ k).symm).hom) ≫
        ((𝟙 (𝟙 X) ×ₘ β) ▷ (f ×ₘ 𝟙 Y') :
          (𝟙 X ×ₘ k) ≫ (f ×ₘ 𝟙 Y') ⟶ (𝟙 X ×ₘ k') ≫ (f ×ₘ 𝟙 Y')) := by
    refine Prod.ext ?_ ?_ <;> simp
  simp only [interchanger, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  dsimp only [PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Iso.prod]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc, h₃]

end Cattrace.MonoidalBicategory
