import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# The constraints of a pseudofunctor at the components of transformations are modifications

Let `F, G, G' : A → B` and `H : B → C` be pseudofunctors, `σ : F ⇒ G` and `τ : G ⇒ G'`
pseudonatural (strong) transformations. Post-whiskering with `H` (`H ∘ σ`,
`Cattrace.Pseudofunctor.StrongTrans.postcomp σ H`, DAG node `def_pseudonatural_transformation_whisker`)
is functorial up to the constraints of `H`:

* (i) the composition constraints `H_{σ_X, τ_X} : H(σ_X ⊙ τ_X) ⇒ H(σ_X) ⊙ H(τ_X)` are the components
  of an invertible modification `H ∘ (σ ⊙ τ) ⇛ (H ∘ σ) ⊙ (H ∘ τ)` between pseudonatural
  transformations `H ∘ F ⇒ H ∘ G'`;
* (ii) the unit constraints `H_{F X} : H(U_{F X}) ⇒ U_{H F X}` are the components of an invertible
  modification `H ∘ 1_F ⇛ 1_{H ∘ F}`.

DAG node `lem_post_whisker_compositor_modification` (created by the splitter of `lem_braiding_unit`,
which uses it for `H = I ⊗ −`: the 2-cells `χ^{I,left}_{f,g} : I ⊗ (f ⊙ g) ⇒ (I ⊗ f) ⊙ (I ⊗ g)` and
`ι_{I,X} : U_I ⊗ U_X ⇒ U_{I ⊗ X}`, which the paper's circuit diagrams suppress when a strand is
split, are modifications). Source: not stated as such in Johnson–Yau, Stay, Gurski or the paper;
it is the part of Johnson–Yau's lax functoriality constraint `⊗²` of the horizontal composition of
transformations (*2-Dimensional Categories*, Definition `def:tensortwo`,
`literature/johnson-yau-2-dimensional-categories/src/tricat.tex` lines 1847-1919, and Lemma
`tensortwo-modification`, lines 1980-1996, "an invertible modification") that is carried by the
composition constraint `G''²` of the outer pseudofunctor. In Mathlib's terms these are the
functoriality constraints of the post-whiskering functor `H ∘ − : Bicat_ps(A, B) → Bicat_ps(A, C)`.

## Conventions

As in `Cattrace.Bicategory.StrongTransWhisker`: composition is diagrammatic (`f ≫ g` = "`f` then
`g`", the paper's `f ⊙ g`); the composite pseudofunctor `H ∘ F` is Mathlib's `F.comp H`; the
constraints of `H` are `(H.mapComp g h).hom : H.map (g ≫ h) ⟶ H.map g ≫ H.map h` and
`(H.mapId X).hom : H.map (𝟙 X) ⟶ 𝟙 (H.obj X)` (Mathlib's directions, the paper's `H_{g,h}`, `H_X`);
a strong transformation has naturality isomorphisms `σ.naturality f : F.map f ≫ σ.app Y ≅ σ.app X ≫
G.map f`. Under `open scoped CategoryTheory.Pseudofunctor.StrongTrans`, `F ⟶ G` is
`StrongTrans F G`, `σ ≫ τ` is the vertical composite `StrongTrans.vcomp σ τ` (components
`σ.app X ≫ τ.app X`, the node's `σ ⊙ τ`), `𝟙 F` is `StrongTrans.id F` (components `𝟙 (F.obj X)`,
the node's `1_F`), and an invertible modification `η ⇛ θ` is an isomorphism `η ≅ θ` in the
category `StrongTrans.homCategory` of transformations and modifications, built by
`StrongTrans.isoMk` from its components (DAG nodes `mathlib_modification`,
`mathlib_invertible_modification`, `mathlib_pseudonatural_transformation`).

## Main declarations

* `Cattrace.Pseudofunctor.StrongTrans.postcompCompIso σ τ H :
  postcomp (σ ≫ τ) H ≅ postcomp σ H ≫ postcomp τ H`, claim (i), with components
  `H.mapComp (σ.app X) (τ.app X)` (`postcompCompIso_hom_as_app`, `postcompCompIso_inv_as_app`);
  its modification axiom is `postcompComp_modification`.
* `Cattrace.Pseudofunctor.StrongTrans.postcompIdIso F H : postcomp (𝟙 F) H ≅ 𝟙 (F.comp H)`,
  claim (ii), with components `H.mapId (F.obj X)` (`postcompIdIso_hom_as_app`,
  `postcompIdIso_inv_as_app`); its modification axiom is `postcompId_modification`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor.StrongTrans

open CategoryTheory.Pseudofunctor Cattrace.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

section Comp

variable {F G G' : A ⥤ᵖ B} (σ : F ⟶ G) (τ : G ⟶ G') (H : B ⥤ᵖ C)

/-- The modification axiom of claim (i) of DAG node `lem_post_whisker_compositor_modification` for
the family `H_{σ_X, τ_X} = (H.mapComp (σ.app X) (τ.app X)).hom`, at `f : X ⟶ Y`:
`(H F f ◁ H_{σ_Y,τ_Y}) ; ((H ∘ σ) ⊙ (H ∘ τ))_f = (H ∘ (σ ⊙ τ))_f ; (H_{σ_X,τ_X} ▷ H G' f)`, where
`(H ∘ (σ ⊙ τ))_f = H⁻¹_{F f, σ_Y ⊙ τ_Y} ; H((σ ⊙ τ)_f) ; H_{σ_X ⊙ τ_X, G' f}` with
`(σ ⊙ τ)_f = a°⁻¹ ; (σ_f ▷ τ_Y) ; a° ; (σ_X ◁ τ_f) ; a°⁻¹`, and
`((H ∘ σ) ⊙ (H ∘ τ))_f = a°⁻¹ ; ((H ∘ σ)_f ▷ H τ_Y) ; a° ; (H σ_X ◁ (H ∘ τ)_f) ; a°⁻¹` with
`(H ∘ σ)_f = H⁻¹_{F f, σ_Y} ; H(σ_f) ; H_{σ_X, G f}` and `(H ∘ τ)_f = H⁻¹_{G f, τ_Y} ; H(τ_f) ;
H_{τ_X, G' f}` (steps 1-3 of the node). Stated with the composite pseudofunctors `F.comp H`, `G.comp H`, `G'.comp H` and the naturality isomorphisms of `postcomp` and of the vertical composite unfolded, as `Cattrace.Bicategory.StrongTransWhisker` states its axioms, so that it is the field `naturality` of `StrongTrans.isoMk` by definitional unfolding.

**Proof** (steps 2-3 of the node). Expand `H((σ ⊙ τ)_f)` by the functoriality of `H.map₂`
(`map₂_comp`) and write `H` of the associators and whiskerings through the constraints of `H`:
the associativity axiom `map₂_associator` and its inverse form `map₂_associator_inv` (A1, A3, A5:
`H(a°) = H_{g ⊙ h, k} ; (H_{g,h} ▷ H k) ; a° ; (H g ◁ H⁻¹_{h,k}) ; H⁻¹_{g, h ⊙ k}`), and the
naturality of the composition constraint `map₂_whisker_right`, `map₂_whisker_left` (A2:
`H(σ_f ▷ τ_Y) = H_{F f ⊙ σ_Y, τ_Y} ; (H(σ_f) ▷ H τ_Y) ; H⁻¹_{σ_X ⊙ G f, τ_Y}`; A4:
`H(σ_X ◁ τ_f) = H_{σ_X, G f ⊙ τ_Y} ; (H σ_X ◁ H(τ_f)) ; H⁻¹_{σ_X, τ_X ⊙ G' f}`). The constraints
then cancel in adjacent pairs (`Iso.hom_inv_id`, `Iso.inv_hom_id`, whiskered), and what remains of
the right side is the left side: `a°⁻¹ ; ((H⁻¹_{F f,σ_Y} ; H(σ_f) ; H_{σ_X,G f}) ▷ H τ_Y) ; a° ;
(H σ_X ◁ (H⁻¹_{G f,τ_Y} ; H(τ_f) ; H_{τ_X,G' f})) ; a°⁻¹`, preceded by `H F f ◁ H_{σ_Y,τ_Y}` and
followed by `H_{σ_X,τ_X} ▷ H G' f`, the associators of `C` agreeing by coherence
(`mathlib_bicategory_coherence`). ∎ -/
theorem postcompComp_modification {X Y : A} (f : X ⟶ Y) :
    H.map (F.map f) ◁ (H.mapComp (σ.app Y) (τ.app Y)).hom ≫
        ((α_ (H.map (F.map f)) (H.map (σ.app Y)) (H.map (τ.app Y))).inv ≫
          ((H.mapComp (F.map f) (σ.app Y)).inv ≫ H.map₂ (σ.naturality f).hom ≫
            (H.mapComp (σ.app X) (G.map f)).hom) ▷ H.map (τ.app Y) ≫
          (α_ (H.map (σ.app X)) (H.map (G.map f)) (H.map (τ.app Y))).hom ≫
          H.map (σ.app X) ◁ ((H.mapComp (G.map f) (τ.app Y)).inv ≫ H.map₂ (τ.naturality f).hom ≫
            (H.mapComp (τ.app X) (G'.map f)).hom) ≫
          (α_ (H.map (σ.app X)) (H.map (τ.app X)) (H.map (G'.map f))).inv) =
      ((H.mapComp (F.map f) (σ.app Y ≫ τ.app Y)).inv ≫
          H.map₂ ((α_ (F.map f) (σ.app Y) (τ.app Y)).inv ≫ (σ.naturality f).hom ▷ τ.app Y ≫
            (α_ (σ.app X) (G.map f) (τ.app Y)).hom ≫ σ.app X ◁ (τ.naturality f).hom ≫
            (α_ (σ.app X) (τ.app X) (G'.map f)).inv) ≫
          (H.mapComp (σ.app X ≫ τ.app X) (G'.map f)).hom) ≫
        (H.mapComp (σ.app X) (τ.app X)).hom ▷ H.map (G'.map f) := by
  simp [map₂_associator_inv]

/-- Claim (i) of DAG node `lem_post_whisker_compositor_modification`: the composition constraints
`H_{σ_X, τ_X} : H(σ_X ⊙ τ_X) ⇒ H(σ_X) ⊙ H(τ_X)` of the pseudofunctor `H` at the components of the
transformations `σ : F ⇒ G`, `τ : G ⇒ G'` are the components of an invertible modification
`H ∘ (σ ⊙ τ) ⇛ (H ∘ σ) ⊙ (H ∘ τ)` between the pseudonatural transformations `H ∘ F ⇒ H ∘ G'`
(the post-whiskerings `postcomp` of `Cattrace.Bicategory.StrongTransWhisker`, DAG node
`def_pseudonatural_transformation_whisker`; `σ ≫ τ` and the right-hand `≫` are the vertical
composites `StrongTrans.vcomp`). It is the functoriality constraint of post-whiskering
`H ∘ − : Bicat_ps(A, B) → Bicat_ps(A, C)` for composition, and the part of Johnson–Yau's `⊗²`
(Lemma `tensortwo-modification`) carried by the constraint of the outer pseudofunctor.

**Proof** (steps 1-3 of the node). Step 1, typing: `(H ∘ (σ ⊙ τ))_X = H(σ_X ⊙ τ_X)` and
`((H ∘ σ) ⊙ (H ∘ τ))_X = H(σ_X) ⊙ H(τ_X)` (both by definition, `rfl`), so `H.mapComp (σ.app X)
(τ.app X)` has the right source and target, and it is an isomorphism, so the modification is
invertible with inverse the family `H⁻¹_{σ_X,τ_X}` (`StrongTrans.isoMk` checks the modification
axiom in one direction and inverts componentwise, `mathlib_invertible_modification`). Steps 2-3,
the modification axiom: `postcompComp_modification`. ∎ -/
def postcompCompIso :
    @Iso (F.comp H ⟶ G'.comp H) _ (postcomp (σ ≫ τ) H) (postcomp σ H ≫ postcomp τ H) :=
  StrongTrans.isoMk (fun X => H.mapComp (σ.app X) (τ.app X))
    (fun f => postcompComp_modification σ τ H f)

/-- The component of the modification `postcompCompIso σ τ H` at `X` is the composition
constraint `H_{σ_X, τ_X}`. -/
@[simp]
theorem postcompCompIso_hom_as_app (X : A) :
    (postcompCompIso σ τ H).hom.as.app X = (H.mapComp (σ.app X) (τ.app X)).hom :=
  rfl

/-- The component of the inverse modification of `postcompCompIso σ τ H` at `X` is the inverse
composition constraint `H⁻¹_{σ_X, τ_X}`. -/
@[simp]
theorem postcompCompIso_inv_as_app (X : A) :
    (postcompCompIso σ τ H).inv.as.app X = (H.mapComp (σ.app X) (τ.app X)).inv :=
  rfl

end Comp

section Id

variable (F : A ⥤ᵖ B) (H : B ⥤ᵖ C)

/-- The modification axiom of claim (ii) of DAG node `lem_post_whisker_compositor_modification`
for the family `H_{F X} = (H.mapId (F.obj X)).hom`, at `f : X ⟶ Y`:
`(H F f ◁ H_{F Y}) ; (1_{H ∘ F})_f = (H ∘ 1_F)_f ; (H_{F X} ▷ H F f)`, where
`(1_{H ∘ F})_f = r°_{H F f} ; l°⁻¹_{H F f}` and
`(H ∘ 1_F)_f = H⁻¹_{F f, U_{F Y}} ; H(r°_{F f} ; l°⁻¹_{F f}) ; H_{U_{F X}, F f}` (step 4 of the node). Stated with `F.comp H`, the naturality isomorphism of `postcomp` and that of the identity transformation (`(ρ_ _).hom ≫ (λ_ _).inv`) unfolded.

**Proof** (step 4 of the node). By the unit axioms of `H` (`map₂_right_unitor`:
`H(r°_g) = H_{g,U} ; (H g ◁ H_Y) ; r°_{H g}`, and the inverse form `map₂_left_unitor_inv` of
`map₂_left_unitor`: `H(l°⁻¹_g) = l°⁻¹_{H g} ; (H⁻¹_X ▷ H g) ; H⁻¹_{U,g}`), the right side is
`H⁻¹_{F f,U} ; H_{F f,U} ; (H F f ◁ H_{F Y}) ; r° ; l°⁻¹ ; (H⁻¹_{F X} ▷ H F f) ; H⁻¹_{U,F f} ;
H_{U,F f} ; (H_{F X} ▷ H F f) = (H F f ◁ H_{F Y}) ; r° ; l°⁻¹`, the left side. ∎ -/
theorem postcompId_modification {X Y : A} (f : X ⟶ Y) :
    H.map (F.map f) ◁ (H.mapId (F.obj Y)).hom ≫
        ((ρ_ (H.map (F.map f))).hom ≫ (λ_ (H.map (F.map f))).inv) =
      ((H.mapComp (F.map f) (𝟙 (F.obj Y))).inv ≫
          H.map₂ ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
          (H.mapComp (𝟙 (F.obj X)) (F.map f)).hom) ≫
        (H.mapId (F.obj X)).hom ▷ H.map (F.map f) := by
  simp [map₂_left_unitor_inv]

/-- Claim (ii) of DAG node `lem_post_whisker_compositor_modification`: the unit constraints
`H_{F X} : H(U_{F X}) ⇒ U_{H F X}` of the pseudofunctor `H` at the objects `F X` are the components
of an invertible modification `H ∘ 1_F ⇛ 1_{H ∘ F}` between the pseudonatural transformations
`H ∘ F ⇒ H ∘ F` (`1_F = 𝟙 F` is `StrongTrans.id F`, components `𝟙 (F.obj X)`; `H ∘ 1_F` its
post-whiskering `postcomp`). It is the functoriality constraint of post-whiskering
`H ∘ − : Bicat_ps(A, B) → Bicat_ps(A, C)` for identities.

**Proof** (step 4 of the node). Typing: `(H ∘ 1_F)_X = H(U_{F X})` and `(1_{H ∘ F})_X = U_{H F X}`
(`rfl`), so `H.mapId (F.obj X)` has the right source and target and is an isomorphism; the
modification axiom is `postcompId_modification`; `StrongTrans.isoMk` inverts componentwise. ∎ -/
def postcompIdIso : @Iso (F.comp H ⟶ F.comp H) _ (postcomp (𝟙 F) H) (𝟙 (F.comp H)) :=
  StrongTrans.isoMk (fun X => H.mapId (F.obj X)) (fun f => postcompId_modification F H f)

/-- The component of the modification `postcompIdIso F H` at `X` is the unit constraint
`H_{F X}`. -/
@[simp]
theorem postcompIdIso_hom_as_app (X : A) :
    (postcompIdIso F H).hom.as.app X = (H.mapId (F.obj X)).hom :=
  rfl

/-- The component of the inverse modification of `postcompIdIso F H` at `X` is the inverse unit
constraint `H⁻¹_{F X}`. -/
@[simp]
theorem postcompIdIso_inv_as_app (X : A) :
    (postcompIdIso F H).inv.as.app X = (H.mapId (F.obj X)).inv :=
  rfl

end Id

end Cattrace.Pseudofunctor.StrongTrans
