import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# The naturality 2-cells of a strong transformation at the components of another one form a
modification (the interchanger)

Let `F, G : A → B` and `H, K : B → C` be pseudofunctors, `σ : F ⇒ G` and `θ : H ⇒ K` strong
(pseudonatural) transformations. There are two ways to compose `σ` and `θ` to a transformation
`H ∘ F ⇒ K ∘ G` with the whiskerings of `Cattrace.Bicategory.StrongTransWhisker` (DAG node
`def_pseudonatural_transformation_whisker`): `(H ∘ σ) ⊙ (θ ∘ G)`, with components
`H(σ_X) ⊙ θ_{G X}`, and `(θ ∘ F) ⊙ (K ∘ σ)`, with components `θ_{F X} ⊙ K(σ_X)`. The naturality
2-cell of `θ` at the 1-cell `σ_X : F X → G X`, `θ_{σ_X} : H(σ_X) ⊙ θ_{G X} ⇒ θ_{F X} ⊙ K(σ_X)`
(Mathlib `(θ.naturality (σ.app X)).hom`), goes from the first component to the second, and this
module proves that the family `(θ_{σ_X})_X` is an invertible modification between the two
composites: the *interchanger*.

This is DAG node `lem_pseudonaturality_interchanger_modification`. Source: not stated as such in
Johnson–Yau, Stay, Gurski or Campbell–Ponto; it is the interchanger inside Johnson–Yau's lax
functoriality constraint `⊗²` of the composition of `Bicat_ps` (*2-Dimensional Categories*,
Definition `def:tensortwo`, `literature/johnson-yau-2-dimensional-categories/src/tricat.tex` lines
1847-1919, and Lemma `tensortwo-modification`, lines 1980-1996, whose component is "the vertical
composite of four invertible 2-cells", among them the naturality 2-cell of `β'` at the component of
`α`); Leinster, *Basic bicategories*, Section 1.3 (horizontal composition of transformations). The
proof is the direct verification from the axioms `StrongTrans.naturality_comp` and
`StrongTrans.naturality_naturality` of `θ`, written by the agent (DAG node, steps 1-4). It is
needed wherever a pseudonaturality 2-cell of the associator, the braiding or a unitor of a monoidal
bicategory at the component of another transformation has to be recognized as a modification
(DAG node `lem_braiding_unit`, step 7).

## Main declarations

* `Cattrace.Pseudofunctor.StrongTrans.interchanger_naturality σ θ f`: the modification axiom for
  the family `(θ.naturality (σ.app X)).hom` between `postcomp σ H ≫ precomp θ G` and
  `precomp θ F ≫ postcomp σ K` (the statement of the node), proved. It is stated with the
  naturality 2-cells of the two composites written out (`α⁻¹ ≫ … ▷ … ≫ α ≫ … ◁ … ≫ α⁻¹`, the
  vertical composite of the whiskered transformations), the form to which they unfold
  definitionally, so that it can be used as the `naturality` field of the modification below;
* `Cattrace.Pseudofunctor.StrongTrans.interchanger σ θ`: the modification itself;
* `Cattrace.Pseudofunctor.StrongTrans.interchangerIso σ θ`: the invertible modification, an
  isomorphism in the hom-category `Pseudofunctor.StrongTrans.homCategory` (DAG node
  `mathlib_invertible_modification`), built with `isoMk` from the isomorphisms
  `θ.naturality (σ.app X)`.

## Conventions

Composition is diagrammatic: `f ≫ g` is "`f` then `g`" (the node's `f ⊙ g`), `≫` on 2-cells is
"then" (the node's `;`), `◁` and `▷` are the whiskerings, `α_` the associator. The composite
pseudofunctor `H ∘ F` is Mathlib's `F.comp H`; the post-whiskering `H ∘ σ` is `postcomp σ H`, the
pre-whiskering `θ ∘ G` is `precomp θ G`, and the vertical composite `⊙` of transformations is the
`≫` of the scoped `Pseudofunctor.StrongTrans.categoryStruct` (Mathlib `StrongTrans.vcomp`), so
that `(H ∘ σ) ⊙ (θ ∘ G)` is `postcomp σ H ≫ precomp θ G`. A naturality 2-cell `σ_f` is Mathlib's
`(σ.naturality f).hom : F.map f ≫ σ.app Y ⟶ σ.app X ≫ G.map f`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor.StrongTrans

open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {F G : A ⥤ᵖ B} {H K : B ⥤ᵖ C} (σ : StrongTrans F G) (θ : StrongTrans H K)

/-- The modification axiom for the interchanger: for every 1-cell `f : X ⟶ Y` of `A`,
`H F f ◁ θ_{σ_Y} ≫ N_f = M_f ≫ θ_{σ_X} ▷ K G f`, where `M = (H ∘ σ) ⊙ (θ ∘ G)` is
`postcomp σ H ≫ precomp θ G`, `N = (θ ∘ F) ⊙ (K ∘ σ)` is `precomp θ F ≫ postcomp σ K`, and
`θ_{σ_X} = (θ.naturality (σ.app X)).hom`. DAG node `lem_pseudonaturality_interchanger_modification`
(Johnson–Yau, Lemma `tensortwo-modification`, the interchanger part; the proof is the agent's).

**Proof** (the node's steps 1-4). *Step 1 (typing).* `M_X = H(σ_X) ⊙ θ_{G X}` and
`N_X = θ_{F X} ⊙ K(σ_X)`, and `θ_{σ_X} : H(σ_X) ⊙ θ_{G X} ⇒ θ_{F X} ⊙ K(σ_X)` is the naturality
2-cell of `θ` at the 1-cell `σ_X : F X → G X`, so the equation is well typed. *Step 2 (unfolding).*
By the vertical composition of transformations (`categoryStruct_comp_naturality_hom`) and the
definitions of the whiskerings (`postcomp_naturality_hom`, `precomp_naturality`),
`M_f = α⁻¹ ≫ ((H_{F f, σ_Y})⁻¹ ≫ H(σ_f) ≫ H_{σ_X, G f}) ▷ θ_{G Y} ≫ α ≫ H(σ_X) ◁ θ_{G f} ≫ α⁻¹`
and `N_f = α⁻¹ ≫ θ_{F f} ▷ K(σ_Y) ≫ α ≫ θ_{F X} ◁ ((K_{F f, σ_Y})⁻¹ ≫ K(σ_f) ≫ K_{σ_X, G f}) ≫ α⁻¹`,
where `H_{g,h} = (H.mapComp g h).hom`. *Step 3 (three axioms of `θ`).* (1) The composition axiom
at the pair `F f, σ_Y` and (2) at the pair `σ_X, G f` (`naturality_comp_hom`):
`θ_{F f ⊙ σ_Y} = H_{F f,σ_Y} ▷ θ_{G Y} ≫ α ≫ H F f ◁ θ_{σ_Y} ≫ α⁻¹ ≫ θ_{F f} ▷ K σ_Y ≫ α ≫ θ_{F X} ◁ (K_{F f,σ_Y})⁻¹`
and likewise for `σ_X ⊙ G f`; (3) the naturality of the naturality 2-cells at the 2-cell
`σ_f : F f ⊙ σ_Y ⇒ σ_X ⊙ G f` (`naturality_naturality`):
`H(σ_f) ▷ θ_{G Y} ≫ θ_{σ_X ⊙ G f} = θ_{F f ⊙ σ_Y} ≫ θ_{F X} ◁ K(σ_f)`. *Step 4 (derivation).*
Both sides of the claim are composed on the right with the invertible 2-cell
`α ≫ θ_{F X} ◁ (K_{σ_X,G f})⁻¹` (`cancel_mono`). On the left side the tail
`θ_{F X} ◁ K_{σ_X,G f} ≫ α⁻¹` cancels against it, leaving
`H F f ◁ θ_{σ_Y} ≫ α⁻¹ ≫ θ_{F f} ▷ K σ_Y ≫ α ≫ θ_{F X} ◁ (K_{F f,σ_Y})⁻¹ ≫ θ_{F X} ◁ K(σ_f)`.
On the right side, after `(H_{F f,σ_Y})⁻¹ ▷ θ_{G Y}`, the composite is exactly the left side of (3)
with (1) and (2) substituted, so (3) replaces it by `H_{F f,σ_Y} ▷ θ_{G Y} ≫ α ≫ H F f ◁ θ_{σ_Y} ≫
α⁻¹ ≫ θ_{F f} ▷ K σ_Y ≫ α ≫ θ_{F X} ◁ (K_{F f,σ_Y})⁻¹ ≫ θ_{F X} ◁ K(σ_f)`; the constraint
`H_{F f,σ_Y}` cancels against its inverse and `α⁻¹ ≫ α` disappears, and the two sides agree. ∎ -/
theorem interchanger_naturality {X Y : A} (f : X ⟶ Y) :
    H.map (F.map f) ◁ (θ.naturality (σ.app Y)).hom ≫
        ((α_ _ _ _).inv ≫ (θ.naturality (F.map f)).hom ▷ K.map (σ.app Y) ≫ (α_ _ _ _).hom ≫
          θ.app (F.obj X) ◁ ((K.mapComp (F.map f) (σ.app Y)).inv ≫ K.map₂ (σ.naturality f).hom ≫
            (K.mapComp (σ.app X) (G.map f)).hom) ≫ (α_ _ _ _).inv) =
      ((α_ _ _ _).inv ≫ ((H.mapComp (F.map f) (σ.app Y)).inv ≫ H.map₂ (σ.naturality f).hom ≫
          (H.mapComp (σ.app X) (G.map f)).hom) ▷ θ.app (G.obj Y) ≫ (α_ _ _ _).hom ≫
          H.map (σ.app X) ◁ (θ.naturality (G.map f)).hom ≫ (α_ _ _ _).inv) ≫
        (θ.naturality (σ.app X)).hom ▷ K.map (G.map f) := by
  have E := θ.naturality_naturality (σ.naturality f).hom
  rw [θ.naturality_comp_hom (σ.app X) (G.map f), θ.naturality_comp_hom (F.map f) (σ.app Y)] at E
  simp only [Category.assoc] at E
  apply (cancel_mono ((α_ (θ.app (F.obj X)) (K.map (σ.app X)) (K.map (G.map f))).hom ≫
    θ.app (F.obj X) ◁ (K.mapComp (σ.app X) (G.map f)).inv)).mp
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [E]
  simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The interchanger of `σ : F ⇒ G` and `θ : H ⇒ K`: the modification
`(H ∘ σ) ⊙ (θ ∘ G) ⇛ (θ ∘ F) ⊙ (K ∘ σ)` between transformations `H ∘ F ⇒ K ∘ G` whose component at
`X` is the naturality 2-cell `θ_{σ_X} = (θ.naturality (σ.app X)).hom` of `θ` at the component `σ_X`
(DAG node `lem_pseudonaturality_interchanger_modification`; Johnson–Yau, Definition `def:tensortwo`,
the interchanger inside `⊗²`). Its modification axiom is `interchanger_naturality`. -/
@[simps]
def interchanger :
    Modification
      (@CategoryStruct.comp (A ⥤ᵖ C) _ (F.comp H) (G.comp H) (G.comp K)
        (StrongTrans.postcomp σ H) (StrongTrans.precomp θ G))
      (@CategoryStruct.comp (A ⥤ᵖ C) _ (F.comp H) (F.comp K) (G.comp K)
        (StrongTrans.precomp θ F) (StrongTrans.postcomp σ K)) where
  app X := (θ.naturality (σ.app X)).hom
  naturality f := interchanger_naturality σ θ f

/-- The interchanger as an invertible modification: the isomorphism
`postcomp σ H ≫ precomp θ G ≅ precomp θ F ≫ postcomp σ K` in the hom-category of strong
transformations `F.comp H ⟶ G.comp K` (`Pseudofunctor.StrongTrans.homCategory`; DAG node
`mathlib_invertible_modification`), with `hom` the modification `interchanger σ θ` and `inv` the
modification with components `(θ.naturality (σ.app X)).inv` (DAG node
`lem_pseudonaturality_interchanger_modification`, step 1: the components are invertible, so the
modification is). -/
def interchangerIso :
    @Iso (F.comp H ⟶ G.comp K) _
      (@CategoryStruct.comp (A ⥤ᵖ C) _ (F.comp H) (G.comp H) (G.comp K)
        (StrongTrans.postcomp σ H) (StrongTrans.precomp θ G))
      (@CategoryStruct.comp (A ⥤ᵖ C) _ (F.comp H) (F.comp K) (G.comp K)
        (StrongTrans.precomp θ F) (StrongTrans.postcomp σ K)) :=
  isoMk (fun X => θ.naturality (σ.app X)) (fun f => interchanger_naturality σ θ f)

@[simp]
theorem interchangerIso_hom_as : (interchangerIso σ θ).hom.as = interchanger σ θ := rfl

end Cattrace.Pseudofunctor.StrongTrans
