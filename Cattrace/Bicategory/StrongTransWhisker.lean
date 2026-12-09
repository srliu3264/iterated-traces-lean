import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Whiskering a strong transformation with pseudofunctors

The *pre-whiskering* `σ ∘ K` and the *post-whiskering* `H ∘ σ` of a pseudonatural (strong)
transformation `σ : G ⇒ G'` between pseudofunctors `G, G' : B → C` with pseudofunctors `K : A → B`
and `H : C → D` (Johnson–Yau, *2-Dimensional Categories*, Definition `def:whiskering-transformation`,
`literature/johnson-yau-2-dimensional-categories/src/tricat.tex` lines 23-125, written there
`α ⋆ F` and `H ⋆ α`; they are strong transformations by Lemmas `pre-whiskering-transformation`
(line 136) and `post-whiskering-transformation` (line 227)). Campbell–Ponto's Definition 6.3 of a
monoidal bicategory (DAG node `def_monoidal_bicategory`) uses them for the sources and targets of
the pentagonator and the 2-unitors: `a ∘ (1 × ⊗ × 1)`, `⊗ ∘ (a × 1)`, `L ∘ ⊗`, `⊗ ∘ (1 × L)`, and so on.

Mathlib has the composite pseudofunctor `K.comp G` ("`K` then `G`", the paper's `G ∘ K`) with
`(K.comp G).obj X = G.obj (K.obj X)`, `(K.comp G).map f = G.map (K.map f)`,
`(K.comp G).mapId X = G.map₂Iso (K.mapId X) ≪≫ G.mapId (K.obj X)` and
`(K.comp G).mapComp f g = G.map₂Iso (K.mapComp f g) ≪≫ G.mapComp (K.map f) (K.map g)`, and the
strong transformations `Pseudofunctor.StrongTrans G G'` with components `σ.app X` and naturality
2-isomorphisms `σ.naturality f : G.map f ≫ σ.app Y ≅ σ.app X ≫ G'.map f`; it has no whiskering of a
strong transformation with a pseudofunctor (DAG node `mathlib_pseudonatural_transformation`).

## Main definitions

* `Cattrace.Pseudofunctor.StrongTrans.precomp σ K : StrongTrans (K.comp G) (K.comp G')`, the
  pre-whiskering `σ ∘ K`: components `σ.app (K.obj X)`, naturality `σ.naturality (K.map f)`.
* `Cattrace.Pseudofunctor.StrongTrans.postcomp σ H : StrongTrans (G.comp H) (G'.comp H)`, the
  post-whiskering `H ∘ σ`: components `H.map (σ.app X)`, naturality
  `(H.mapComp (G.map f) (σ.app Y)).symm ≪≫ H.map₂Iso (σ.naturality f) ≪≫ H.mapComp (σ.app X) (G'.map f)`.

The three axioms of a strong transformation are proved for both (`precomp_naturality_*`,
`postcomp_naturality_*`), following Johnson–Yau's proofs; the general lemmas on pseudofunctors they
need (`Cattrace.Pseudofunctor.map₂_associator_inv`, `map₂_left_unitor_inv`, `map₂_right_unitor_inv`,
and the whiskered cancellations `whiskerLeft_map₂_hom_inv`, ...) are stated first.

## Conventions

Composition of 1-cells is diagrammatic, `f ≫ g` = "`f` then `g`". Johnson–Yau write composition in
function order: their component 2-cell `α_f : (G'f)(α_X) ⇒ (α_Y)(Gf)` is `(σ.naturality f).inv`
here, and their lax functoriality constraint `H² : (Hg)(Hf) ⇒ H(gf)` is `(H.mapComp f g).inv`; so
their post-whiskering 2-cell `(H²)⁻¹ (Hα_f) (H²)` is the inverse of the naturality isomorphism
of `postcomp` above, and the two definitions agree. The names avoid Mathlib's
`Pseudofunctor.StrongTrans.whiskerLeft`/`whiskerRight`, which whisker a *modification* with a
strong transformation.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor

open CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C)

/-- `F.map₂` of the inverse associator, in terms of the composition constraints of `F`: the inverse
of `CategoryTheory.Pseudofunctor.map₂_associator`. -/
theorem map₂_associator_inv {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv = (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫
      (F.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (F.map₂ (α_ f g h).hom), F.map₂_hom_inv, F.map₂_associator]
  simp

/-- `F.map₂` of the inverse left unitor, in terms of the constraints of `F`: the inverse of
`CategoryTheory.Pseudofunctor.map₂_left_unitor`. -/
theorem map₂_left_unitor_inv {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv = (λ_ (F.map f)).inv ≫ (F.mapId a).inv ▷ F.map f ≫
      (F.mapComp (𝟙 a) f).inv := by
  rw [← cancel_epi (F.map₂ (λ_ f).hom), F.map₂_hom_inv, F.map₂_left_unitor]
  simp

/-- `F.map₂` of the inverse right unitor, in terms of the constraints of `F`: the inverse of
`CategoryTheory.Pseudofunctor.map₂_right_unitor`. -/
theorem map₂_right_unitor_inv {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv = (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv ≫
      (F.mapComp f (𝟙 b)).inv := by
  rw [← cancel_epi (F.map₂ (ρ_ f).hom), F.map₂_hom_inv, F.map₂_right_unitor]
  simp

section Cancellation

variable {a b c : B} {a' : C}

/-- Whiskered cancellation `k ◁ F.map₂ η.hom ≫ k ◁ F.map₂ η.inv = 𝟙`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_map₂_hom_inv (k : a' ⟶ F.obj a) {f g : a ⟶ b} (η : f ≅ g) :
    k ◁ F.map₂ η.hom ≫ k ◁ F.map₂ η.inv = 𝟙 (k ≫ F.map f) := by
  rw [← whiskerLeft_comp, F.map₂_hom_inv, whiskerLeft_id]

/-- Whiskered cancellation `k ◁ F.map₂ η.inv ≫ k ◁ F.map₂ η.hom = 𝟙`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_map₂_inv_hom (k : a' ⟶ F.obj a) {f g : a ⟶ b} (η : f ≅ g) :
    k ◁ F.map₂ η.inv ≫ k ◁ F.map₂ η.hom = 𝟙 (k ≫ F.map g) := by
  rw [← whiskerLeft_comp, F.map₂_inv_hom, whiskerLeft_id]

/-- Whiskered cancellation `F.map₂ η.hom ▷ k ≫ F.map₂ η.inv ▷ k = 𝟙`. -/
@[reassoc (attr := simp)]
theorem map₂_hom_inv_whiskerRight {f g : a ⟶ b} (η : f ≅ g) (k : F.obj b ⟶ a') :
    F.map₂ η.hom ▷ k ≫ F.map₂ η.inv ▷ k = 𝟙 (F.map f ≫ k) := by
  rw [← comp_whiskerRight, F.map₂_hom_inv, id_whiskerRight]

/-- Whiskered cancellation `F.map₂ η.inv ▷ k ≫ F.map₂ η.hom ▷ k = 𝟙`. -/
@[reassoc (attr := simp)]
theorem map₂_inv_hom_whiskerRight {f g : a ⟶ b} (η : f ≅ g) (k : F.obj b ⟶ a') :
    F.map₂ η.inv ▷ k ≫ F.map₂ η.hom ▷ k = 𝟙 (F.map g ≫ k) := by
  rw [← comp_whiskerRight, F.map₂_inv_hom, id_whiskerRight]

end Cancellation

end Cattrace.Pseudofunctor

namespace Cattrace.Pseudofunctor.StrongTrans

open CategoryTheory.Pseudofunctor Cattrace.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]
  {G G' : B ⥤ᵖ C}

section Precomp

variable (σ : StrongTrans G G') (K : A ⥤ᵖ B)

/-- Naturality in 2-cells of the pre-whiskering `σ ∘ K` (Johnson–Yau, Lemma
`pre-whiskering-transformation`, first paragraph): it is the naturality of `σ` at the 2-cell
`K.map₂ η`. Stated with `(K.comp G).map₂ η` unfolded to `G.map₂ (K.map₂ η)`. -/
theorem precomp_naturality_naturality {X Y : A} {f g : X ⟶ Y} (η : f ⟶ g) :
    G.map₂ (K.map₂ η) ▷ σ.app (K.obj Y) ≫ (σ.naturality (K.map g)).hom =
      (σ.naturality (K.map f)).hom ≫ σ.app (K.obj X) ◁ G'.map₂ (K.map₂ η) :=
  σ.naturality_naturality (K.map₂ η)

/-- The unit axiom of the pre-whiskering `σ ∘ K` (Johnson–Yau, Lemma
`pre-whiskering-transformation`, the diagram for the lax unity): the unit constraint of `K.comp G'`
is `G'.map₂ (K.mapId X).hom ≫ (G'.mapId (K.obj X)).hom`; the first factor is moved across
`σ.naturality` by the naturality of `σ` at the 2-cell `(K.mapId X).hom`, and the unit axiom of `σ`
at `K.obj X` finishes. Stated with the constraints of `K.comp G` and `K.comp G'` unfolded. -/
theorem precomp_naturality_id (X : A) :
    (σ.naturality (K.map (𝟙 X))).hom ≫
        σ.app (K.obj X) ◁ (G'.map₂ (K.mapId X).hom ≫ (G'.mapId (K.obj X)).hom) =
      (G.map₂ (K.mapId X).hom ≫ (G.mapId (K.obj X)).hom) ▷ σ.app (K.obj X) ≫
        (λ_ (σ.app (K.obj X))).hom ≫ (ρ_ (σ.app (K.obj X))).inv := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc, ← σ.naturality_naturality (K.mapId X).hom, Category.assoc,
    σ.naturality_id]

/-- The composition axiom of the pre-whiskering `σ ∘ K` (Johnson–Yau, Lemma
`pre-whiskering-transformation`, the diagram for the lax naturality): the composition constraint of
`K.comp G'` is `G'.map₂ (K.mapComp f g).hom ≫ (G'.mapComp (K.map f) (K.map g)).hom`; the first
factor is moved across `σ.naturality` by the naturality of `σ` at the 2-cell `(K.mapComp f g).hom`,
and the composition axiom of `σ` at `K.map f`, `K.map g` finishes. Stated with the constraints of
`K.comp G` and `K.comp G'` unfolded. -/
theorem precomp_naturality_comp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (σ.naturality (K.map (f ≫ g))).hom ≫
        σ.app (K.obj X) ◁ (G'.map₂ (K.mapComp f g).hom ≫ (G'.mapComp (K.map f) (K.map g)).hom) =
      (G.map₂ (K.mapComp f g).hom ≫ (G.mapComp (K.map f) (K.map g)).hom) ▷ σ.app (K.obj Z) ≫
        (α_ _ _ _).hom ≫ G.map (K.map f) ◁ (σ.naturality (K.map g)).hom ≫ (α_ _ _ _).inv ≫
        (σ.naturality (K.map f)).hom ▷ G'.map (K.map g) ≫ (α_ _ _ _).hom := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc, ← σ.naturality_naturality (K.mapComp f g).hom, Category.assoc,
    σ.naturality_comp]

/-- The pre-whiskering `σ ∘ K : G ∘ K ⇒ G' ∘ K` of the strong transformation `σ : G ⇒ G'` with the
pseudofunctor `K : A → B` (Johnson–Yau, Definition `def:whiskering-transformation` (1), `α ⋆ F`;
`tricat.tex` lines 23-75): components `(σ ∘ K)_X = σ_{K X}` and naturality 2-cells
`(σ ∘ K)_f = σ_{K f}`. The composite pseudofunctor `G ∘ K` is Mathlib's `K.comp G`. -/
@[simps]
def precomp : StrongTrans (K.comp G) (K.comp G') where
  app X := σ.app (K.obj X)
  naturality f := σ.naturality (K.map f)
  naturality_naturality := precomp_naturality_naturality σ K
  naturality_id := precomp_naturality_id σ K
  naturality_comp := precomp_naturality_comp σ K

end Precomp

section Postcomp

variable (σ : StrongTrans G G') (H : C ⥤ᵖ D)

/-- The naturality 2-isomorphism of the post-whiskering `H ∘ σ` at `f : X ⟶ Y`: the composite
`H(G f) ⊙ H(σ_Y) ≅ H(G f ⊙ σ_Y) ≅ H(σ_X ⊙ G' f) ≅ H(σ_X) ⊙ H(G' f)` of the inverse composition
constraint of `H`, `H` applied to `σ_f`, and the composition constraint of `H` (Johnson–Yau,
`post-whis-iicell`; see the module docstring for the direction conventions). -/
abbrev postcompNaturality {X Y : B} (f : X ⟶ Y) :
    (G.comp H).map f ≫ H.map (σ.app Y) ≅ H.map (σ.app X) ≫ (G'.comp H).map f :=
  (H.mapComp (G.map f) (σ.app Y)).symm ≪≫ H.map₂Iso (σ.naturality f) ≪≫
    H.mapComp (σ.app X) (G'.map f)

/-- Naturality in 2-cells of the post-whiskering `H ∘ σ` (Johnson–Yau, Lemma
`post-whiskering-transformation`, first paragraph): the two outer squares commute by the naturality
of the composition constraint of `H` (`map₂_whisker_right`, `map₂_whisker_left`), the middle square
by the naturality of `σ` and the functoriality of `H.map₂`. Stated with `(G.comp H).map₂ η`
unfolded to `H.map₂ (G.map₂ η)` and the naturality isomorphisms written out. -/
theorem postcomp_naturality_naturality {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    H.map₂ (G.map₂ η) ▷ H.map (σ.app Y) ≫ (H.mapComp (G.map g) (σ.app Y)).inv ≫
        H.map₂ (σ.naturality g).hom ≫ (H.mapComp (σ.app X) (G'.map g)).hom =
      ((H.mapComp (G.map f) (σ.app Y)).inv ≫ H.map₂ (σ.naturality f).hom ≫
        (H.mapComp (σ.app X) (G'.map f)).hom) ≫ H.map (σ.app X) ◁ H.map₂ (G'.map₂ η) := by
  rw [← cancel_epi (H.mapComp (G.map f) (σ.app Y)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← H.map₂_whisker_right_assoc, ← H.map₂_comp_assoc, σ.naturality_naturality,
    H.map₂_comp_assoc, H.map₂_whisker_left]
  simp

/-- The unit axiom of the post-whiskering `H ∘ σ` (Johnson–Yau, Lemma
`post-whiskering-transformation`, the diagram for the lax unity): `σ.naturality (𝟙 X)` is rewritten
by the unit axiom of `σ` (`naturality_id_hom`); then `H.map₂` of the unitors and whiskerings is
expanded by the unit axioms of `H` (`map₂_left_unitor`, `map₂_right_unitor_inv`) and the naturality
of its composition constraint (`map₂_whisker_left`, `map₂_whisker_right`), and the constraints
cancel in pairs. Stated with the constraints of `G.comp H` and `G'.comp H` unfolded. -/
theorem postcomp_naturality_id (X : B) :
    ((H.mapComp (G.map (𝟙 X)) (σ.app X)).inv ≫ H.map₂ (σ.naturality (𝟙 X)).hom ≫
        (H.mapComp (σ.app X) (G'.map (𝟙 X))).hom) ≫
        H.map (σ.app X) ◁ (H.map₂ (G'.mapId X).hom ≫ (H.mapId (G'.obj X)).hom) =
      (H.map₂ (G.mapId X).hom ≫ (H.mapId (G.obj X)).hom) ▷ H.map (σ.app X) ≫
        (λ_ (H.map (σ.app X))).hom ≫ (ρ_ (H.map (σ.app X))).inv := by
  rw [σ.naturality_id_hom]
  simp [map₂_right_unitor_inv]

/-- The composition axiom of the post-whiskering `H ∘ σ` (Johnson–Yau, Lemma
`post-whiskering-transformation`, the diagram for the lax naturality): `σ.naturality (f ≫ g)` is
rewritten by the composition axiom of `σ` (`naturality_comp_hom`); then `H.map₂` of the associators
and whiskerings is expanded by the associativity axiom of `H` (`map₂_associator`,
`map₂_associator_inv`) and the naturality of its composition constraint (`map₂_whisker_left`,
`map₂_whisker_right`), and the constraints cancel in pairs. Stated with the constraints of
`G.comp H` and `G'.comp H` unfolded. -/
theorem postcomp_naturality_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((H.mapComp (G.map (f ≫ g)) (σ.app Z)).inv ≫ H.map₂ (σ.naturality (f ≫ g)).hom ≫
        (H.mapComp (σ.app X) (G'.map (f ≫ g))).hom) ≫
        H.map (σ.app X) ◁ (H.map₂ (G'.mapComp f g).hom ≫ (H.mapComp (G'.map f) (G'.map g)).hom) =
      (H.map₂ (G.mapComp f g).hom ≫ (H.mapComp (G.map f) (G.map g)).hom) ▷ H.map (σ.app Z) ≫
        (α_ _ _ _).hom ≫
        H.map (G.map f) ◁ ((H.mapComp (G.map g) (σ.app Z)).inv ≫ H.map₂ (σ.naturality g).hom ≫
          (H.mapComp (σ.app Y) (G'.map g)).hom) ≫
        (α_ _ _ _).inv ≫
        ((H.mapComp (G.map f) (σ.app Y)).inv ≫ H.map₂ (σ.naturality f).hom ≫
          (H.mapComp (σ.app X) (G'.map f)).hom) ▷ H.map (G'.map g) ≫
        (α_ _ _ _).hom := by
  rw [σ.naturality_comp_hom]
  simp [map₂_associator_inv]

/-- The post-whiskering `H ∘ σ : H ∘ G ⇒ H ∘ G'` of the strong transformation `σ : G ⇒ G'` with the
pseudofunctor `H : C → D` (Johnson–Yau, Definition `def:whiskering-transformation` (2), `H ⋆ α`;
`tricat.tex` lines 76-125): components `(H ∘ σ)_X = H(σ_X)` and naturality 2-cells
`(H ∘ σ)_f : H(G f) ⊙ H(σ_Y) ≅ H(σ_X) ⊙ H(G' f)` the composite of the inverse composition
constraint of `H`, `H` applied to `σ_f`, and the composition constraint of `H`
(`Cattrace.Pseudofunctor.StrongTrans.postcompNaturality`). The composite pseudofunctor `H ∘ G` is
Mathlib's `G.comp H`. -/
@[simps]
def postcomp : StrongTrans (G.comp H) (G'.comp H) where
  app X := H.map (σ.app X)
  naturality f := postcompNaturality σ H f
  naturality_naturality := postcomp_naturality_naturality σ H
  naturality_id := postcomp_naturality_id σ H
  naturality_comp := postcomp_naturality_comp σ H

/-- The `hom` of the naturality isomorphism of the post-whiskering, written out. -/
@[simp]
theorem postcomp_naturality_hom {X Y : B} (f : X ⟶ Y) :
    ((postcomp σ H).naturality f).hom = (H.mapComp (G.map f) (σ.app Y)).inv ≫
      H.map₂ (σ.naturality f).hom ≫ (H.mapComp (σ.app X) (G'.map f)).hom :=
  rfl

/-- The `inv` of the naturality isomorphism of the post-whiskering, written out. -/
@[simp]
theorem postcomp_naturality_inv {X Y : B} (f : X ⟶ Y) :
    ((postcomp σ H).naturality f).inv = (H.mapComp (σ.app X) (G'.map f)).inv ≫
      H.map₂ (σ.naturality f).inv ≫ (H.mapComp (G.map f) (σ.app Y)).hom := by
  rw [← Category.assoc]; rfl

end Postcomp

end Cattrace.Pseudofunctor.StrongTrans
