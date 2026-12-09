import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Whiskering a modification with pseudofunctors

DAG node `lem_modification_whisker_pseudofunctor`. Let `K : A → B`, `G, G' : B → C` and `H : C → D` be
pseudofunctors, `σ, τ : G ⇒ G'` strong (pseudonatural) transformations and `Γ : σ ⇛ τ` a
modification. The *pre-whiskering* `Γ ∘ K : σ ∘ K ⇛ τ ∘ K`, with components `Γ_{K X}`, and the
*post-whiskering* `H ∘ Γ : H ∘ σ ⇛ H ∘ τ`, with components `H(Γ_X)`, are modifications between the
whiskered transformations of `Cattrace.Bicategory.StrongTransWhisker` (DAG node
`def_pseudonatural_transformation_whisker`), and they are invertible when `Γ` is, with inverses
`Γ⁻¹ ∘ K` and `H ∘ Γ⁻¹`.

Source: Johnson–Yau, *2-Dimensional Categories*,
`literature/johnson-yau-2-dimensional-categories/src/tricat.tex`, Definition
`def:transformation-tensor` (3), lines 1583-1656 (the composite `Σ ⊗ Γ` of modifications, whose
component is the horizontal composite of `Σ_{F X}` and `G'(Γ_X)`), and Lemma `tensor-modification`,
lines 1776-1797 (`Σ ⊗ Γ` is a modification, invertible if `Σ` and `Γ` are). The two whiskerings are
its special cases `Γ = 1` (pre-whiskering by `F = K`) and `Σ = 1` (post-whiskering by `G' = H`), up to
the unitors of the identity transformations; the steps of its proof that do not become trivial are
the naturality of the composition constraint of `H` in both arguments, the modification axiom of `Γ`
and the functoriality of `H` on 2-cells.

Mathlib has modifications (`CategoryTheory.Pseudofunctor.StrongTrans.Modification`, with the axiom
`F.map f ◁ Γ.app b ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ Γ.app a ▷ G.map f`), their
vertical composition, and the category `homCategory` of strong transformations whose isomorphisms
`σ ≅ τ` are the invertible modifications (DAG nodes `mathlib_modification`,
`mathlib_invertible_modification`); it has no whiskering of transformations or modifications with
pseudofunctors.

## Main declarations

* `Cattrace.Pseudofunctor.StrongTrans.Modification.precomp Γ K`, the modification `Γ ∘ K` between
  `StrongTrans.precomp σ K` and `StrongTrans.precomp τ K`.
* `Cattrace.Pseudofunctor.StrongTrans.Modification.postcomp Γ H`, the modification `H ∘ Γ` between
  `StrongTrans.postcomp σ H` and `StrongTrans.postcomp τ H`.
* `Cattrace.Pseudofunctor.StrongTrans.precompIso e K` and `postcompIso e H`: for an invertible
  modification `e : σ ≅ τ`, the whiskered modifications are invertible, with inverses the
  whiskerings of `e.inv`.

## Conventions

As in `Cattrace.Bicategory.StrongTransWhisker`: composition is diagrammatic (`f ≫ g` = "`f` then
`g`"); Mathlib's `K.comp G` ("`K` then `G`") is the paper's `G ∘ K`; the naturality 2-cell of a strong
transformation points from `G.map f ≫ σ.app Y` to `σ.app X ≫ G'.map f` and the composition
constraint `H.mapComp f g` from `H.map (f ≫ g)` to `H.map f ≫ H.map g`, the inverses of
Johnson–Yau's. The statements are written with the constraints of the composite pseudofunctors
unfolded (`G.map (K.map f)` for `(K.comp G).map f`, and so on), as that file does.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor.StrongTrans

open CategoryTheory.Pseudofunctor Cattrace.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]
  {G G' : B ⥤ᵖ C} {σ τ : G ⟶ G'}

section Precomp

variable (Γ : StrongTrans.Modification σ τ) (K : A ⥤ᵖ B)

/-- The modification axiom of the pre-whiskering `Γ ∘ K` at `f : X ⟶ Y` in `A` (node
`lem_modification_whisker_pseudofunctor`, step 1): with `(σ ∘ K)_X = σ_{K X}`, `(σ ∘ K)_f = σ_{K f}`
and `(G ∘ K)(f) = G(K f)`, the axiom `((G ∘ K) f ◁ Γ_{K Y}) ; (τ ∘ K)_f = (σ ∘ K)_f ; (Γ_{K X} ▷ (G' ∘ K) f)`
is the modification axiom of `Γ` at the 1-cell `K f : K X ⟶ K Y` of `B`. Stated with the composite
pseudofunctors unfolded. -/
theorem Modification.precomp_naturality {X Y : A} (f : X ⟶ Y) :
    G.map (K.map f) ◁ Γ.app (K.obj Y) ≫ (τ.naturality (K.map f)).hom =
      (σ.naturality (K.map f)).hom ≫ Γ.app (K.obj X) ▷ G'.map (K.map f) :=
  Γ.naturality (K.map f)

/-- The pre-whiskering `Γ ∘ K : σ ∘ K ⇛ τ ∘ K` of the modification `Γ : σ ⇛ τ` with the pseudofunctor
`K : A → B` (node `lem_modification_whisker_pseudofunctor` (i); Johnson–Yau Definition
`def:transformation-tensor` (3) with `Γ = 1`, `tricat.tex` lines 1583-1656): components
`(Γ ∘ K)_X = Γ_{K X}`, between the pre-whiskered transformations
`Cattrace.Pseudofunctor.StrongTrans.precomp`. -/
@[simps]
def Modification.precomp :
    StrongTrans.Modification (StrongTrans.precomp σ K) (StrongTrans.precomp τ K) where
  app X := Γ.app (K.obj X)
  naturality f := Modification.precomp_naturality Γ K f

end Precomp

section Postcomp

variable (Γ : StrongTrans.Modification σ τ) (H : C ⥤ᵖ D)

/-- The modification axiom of the post-whiskering `H ∘ Γ` at `f : X ⟶ Y` in `B` (node
`lem_modification_whisker_pseudofunctor`, steps 2-4), with `(H ∘ σ)_f = H⁻¹_{G f, σ_Y} ; H(σ_f) ; H_{σ_X, G' f}`
written out (`Cattrace.Pseudofunctor.StrongTrans.postcompNaturality`). Proof: three identities,
(a) `(H G f ◁ H(Γ_Y)) ; H⁻¹_{G f, τ_Y} = H⁻¹_{G f, σ_Y} ; H(G f ◁ Γ_Y)`, the naturality of the
composition constraint of `H` in its second argument (`Pseudofunctor.map₂_whisker_left`,
`H(g ◁ η) = H_{g,h} ; (H g ◁ H η) ; H⁻¹_{g,h'}`);
(b) `H(G f ◁ Γ_Y) ; H(τ_f) = H((G f ◁ Γ_Y) ; τ_f) = H(σ_f ; (Γ_X ▷ G' f)) = H(σ_f) ; H(Γ_X ▷ G' f)`,
by the functoriality of `H` on 2-cells (`map₂_comp`) and the modification axiom of `Γ` at `f`;
(c) `H(Γ_X ▷ G' f) ; H_{τ_X, G' f} = H_{σ_X, G' f} ; (H(Γ_X) ▷ H G' f)`, the naturality of the
composition constraint in its first argument (`map₂_whisker_right`).
Assembly (step 4): `(H G f ◁ H Γ_Y) ; H⁻¹_{G f,τ_Y} ; H(τ_f) ; H_{τ_X,G' f}
= H⁻¹_{G f,σ_Y} ; H(G f ◁ Γ_Y) ; H(τ_f) ; H_{τ_X,G' f}` (a)
`= H⁻¹_{G f,σ_Y} ; H(σ_f) ; H(Γ_X ▷ G' f) ; H_{τ_X,G' f}` (b)
`= H⁻¹_{G f,σ_Y} ; H(σ_f) ; H_{σ_X,G' f} ; (H(Γ_X) ▷ H G' f)` (c). In the Lean proof the equation is
first composed with the isomorphism `H_{G f, σ_Y}` on the left (`cancel_epi`), so that (a) is used in
the form `H_{G f,σ_Y} ; (H G f ◁ H Γ_Y) ; H⁻¹_{G f,τ_Y} = H(G f ◁ Γ_Y)`. -/
theorem Modification.postcomp_naturality {X Y : B} (f : X ⟶ Y) :
    H.map (G.map f) ◁ H.map₂ (Γ.app Y) ≫
        ((H.mapComp (G.map f) (τ.app Y)).inv ≫ H.map₂ (τ.naturality f).hom ≫
          (H.mapComp (τ.app X) (G'.map f)).hom) =
      ((H.mapComp (G.map f) (σ.app Y)).inv ≫ H.map₂ (σ.naturality f).hom ≫
          (H.mapComp (σ.app X) (G'.map f)).hom) ≫
        H.map₂ (Γ.app X) ▷ H.map (G'.map f) := by
  rw [← cancel_epi (H.mapComp (G.map f) (σ.app Y)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← H.map₂_whisker_left_assoc, ← H.map₂_comp_assoc, Γ.naturality, H.map₂_comp_assoc,
    H.map₂_whisker_right]
  simp

/-- The post-whiskering `H ∘ Γ : H ∘ σ ⇛ H ∘ τ` of the modification `Γ : σ ⇛ τ` with the pseudofunctor
`H : C → D` (node `lem_modification_whisker_pseudofunctor` (ii); Johnson–Yau Definition
`def:transformation-tensor` (3) with `Σ = 1`, `tricat.tex` lines 1583-1656, and Lemma
`tensor-modification`, lines 1776-1797): components `(H ∘ Γ)_X = H(Γ_X)`, between the post-whiskered
transformations `Cattrace.Pseudofunctor.StrongTrans.postcomp`; the modification axiom is
`Modification.postcomp_naturality`. -/
@[simps]
def Modification.postcomp :
    StrongTrans.Modification (StrongTrans.postcomp σ H) (StrongTrans.postcomp τ H) where
  app X := H.map₂ (Γ.app X)
  naturality f := Modification.postcomp_naturality Γ H f

end Postcomp

section Invertible

/-- An invertible modification `e : σ ≅ τ` (an isomorphism of the category `homCategory` of strong
transformations, DAG node `mathlib_invertible_modification`) pre-whiskered with `K` is invertible,
with inverse the pre-whiskering of `e⁻¹` (node `lem_modification_whisker_pseudofunctor`, step 5, part
(i)): the components of `(Γ ∘ K) ; (Γ⁻¹ ∘ K)` are `Γ_{K X} ; Γ⁻¹_{K X} = id`, the components of
`Γ ; Γ⁻¹` at `K X`. -/
def precompIso (e : σ ≅ τ) (K : A ⥤ᵖ B) :
    @Iso (K.comp G ⟶ K.comp G') _ (StrongTrans.precomp σ K) (StrongTrans.precomp τ K) where
  hom := ⟨Modification.precomp e.hom.as K⟩
  inv := ⟨Modification.precomp e.inv.as K⟩
  hom_inv_id := by
    ext X
    exact congrArg (fun m : σ ⟶ σ => m.as.app (K.obj X)) e.hom_inv_id
  inv_hom_id := by
    ext X
    exact congrArg (fun m : τ ⟶ τ => m.as.app (K.obj X)) e.inv_hom_id

/-- An invertible modification `e : σ ≅ τ` post-whiskered with `H` is invertible, with inverse the
post-whiskering of `e⁻¹` (node `lem_modification_whisker_pseudofunctor`, step 5, part (ii)): the
components of `(H ∘ Γ) ; (H ∘ Γ⁻¹)` are `H(Γ_X) ; H(Γ⁻¹_X) = H(Γ_X ; Γ⁻¹_X) = H(id) = id`, because `H`
is a functor on hom-categories (`map₂_comp`, `map₂_id`). -/
def postcompIso (e : σ ≅ τ) (H : C ⥤ᵖ D) :
    @Iso (G.comp H ⟶ G'.comp H) _ (StrongTrans.postcomp σ H) (StrongTrans.postcomp τ H) where
  hom := ⟨Modification.postcomp e.hom.as H⟩
  inv := ⟨Modification.postcomp e.inv.as H⟩
  hom_inv_id := by
    ext X
    have h : e.hom.as.app X ≫ e.inv.as.app X = 𝟙 (σ.app X) :=
      congrArg (fun m : σ ⟶ σ => m.as.app X) e.hom_inv_id
    change H.map₂ (e.hom.as.app X) ≫ H.map₂ (e.inv.as.app X) = 𝟙 (H.map (σ.app X))
    rw [← H.map₂_comp, h, H.map₂_id]
  inv_hom_id := by
    ext X
    have h : e.inv.as.app X ≫ e.hom.as.app X = 𝟙 (τ.app X) :=
      congrArg (fun m : τ ⟶ τ => m.as.app X) e.inv_hom_id
    change H.map₂ (e.inv.as.app X) ≫ H.map₂ (e.hom.as.app X) = 𝟙 (H.map (τ.app X))
    rw [← H.map₂_comp, h, H.map₂_id]

end Invertible

end Cattrace.Pseudofunctor.StrongTrans
