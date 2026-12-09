import Cattrace.Bicategory.Monoidal.Basic

/-!
# Merging tensor factors along a unit strand: associativity of the interchange 2-cells

DAG node `lem_tensor_interchange_unit_strand_assoc`. Let `(B, ⊗, I)` be a monoidal bicategory
(`Cattrace.MonoidalBicategoryStruct`; only the tensor product pseudofunctor is used), `Z` a 0-cell
with unit 1-cell `U := 𝟙 Z`, and for a 1-cell `x` write `X_x := x ⊗ₘ 𝟙 Z` (the paper's `x ⊗ U_Z`, a
1-cell acting on one strand while the strand `Z` is carried along). For composable `x`, `y` the
interchange 2-cell of the paper, `(x ⊗ U) ⊙ (y ⊗ U) ⇒ (x ⊙ y) ⊗ (U ⊙ U)` (Campbell–Ponto, Definition
6.3, `literature/iterated_traces-src/iterated_traces.tex` lines 965-967), is the inverse of the
tensorator `tensor.mapComp (x, U) (y, U)`; followed by `𝟙 ⊗ l_U` it merges `X_x ⊙ X_y` into `X_{x ⊙ y}`:

* `tensorRightMerge x y Z : (x ⊗ₘ 𝟙 Z) ≫ (y ⊗ₘ 𝟙 Z) ⟶ (x ≫ y) ⊗ₘ 𝟙 Z`, the node's `φ_{x,y}`;
  it is the `hom` of the landed isomorphism `tensorRightComp x y Z`
  (`tensorRightMerge_eq_tensorRightComp_hom`, by `rfl`), whose unitor is the same `λ_ (𝟙 Z)`.
* `tensorRightMerge_assoc`: merging three factors `X_f ⊙ X_g ⊙ X_h` into `X_{(f ⊙ g) ⊙ h}` gives the same
  2-cell whether the first two or the last two are merged first, the rebracketing of `f ⊙ g ⊙ h` being
  by the associator of `B`. This is the identity the paper's circuit diagrams assume when they
  suppress the interchange 2-cells and the unit strand (Section 6, after Figure
  `fig:dualizable_0_cell`, lines 1048-1050); Stay, `ccb.tex` lines 694-696, appeals to coherence
  for it ("any 2-morphism involving the tensorator is the same no matter how it is inserted"). It is
  used by the penumbra axioms (P1)-(P4) of Theorem 6.18 (DAG nodes `lem_penumbra_B_P1` to `_P4`) and
  by `def_shadow_rearrangement_either_side`.

Conceptually `φ_{x,y}` is the inverse of the composition constraint of the pseudofunctor
`− ⊗ Z = ⊗ ∘ (1_B, Z)` (DAG node `def_tensor_with_0_cell`, Mathlib
`(Prod.sectL B Z).toPseudofunctor.comp tensor`, stated in its own module): Mathlib's `Prod.sectL`
has composition constraint `(Iso.refl _, (λ_ (𝟙 Z)).symm)`, so `((− ⊗ Z).mapComp x y).inv` unfolds by
`Pseudofunctor.comp_mapComp` to `(tensor.mapComp (x, 𝟙 Z) (y, 𝟙 Z)).inv ≫ tensor.map₂ (𝟙 ×ₘ (λ_ (𝟙 Z)).hom)`,
which is `tensorRightMerge x y Z` literally; and `tensorRightMerge_assoc` is the associativity axiom
`map₂_associator` of that pseudofunctor, with every constraint inverted and `map₂ (α_ f g h).inv`
moved to the right side. (The node `def_tensor_with_0_cell` describes the constraint of `sectL` with
`r_{U_Z}⁻¹`; Mathlib's `sectL` uses `λ_`, `sectR` uses `ρ_`; the two agree by `unitors_equal`.)

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic`: composition is diagrammatic (`f ≫ g` is "`f` then `g`",
the paper's `f ⊙ g`), `x ⊗ₘ y` is `tensor.map (x ×ₘ y)`, 2-cells of `B × B` are pairs, the tensorator
`χ` is `tensor.mapComp` (the paper's interchange 2-cell is `χ⁻¹`), the associator and unitors of `B` are
`α_`, `λ_`, `ρ_`, and `α ⊗ 𝟙` on 2-cells is `tensor.map₂ (α ×ₘ 𝟙 _)`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (F : C ⥤ᵖ D)

/-- Naturality of the inverse composition constraint of a pseudofunctor in the first argument:
`F.map₂_whisker_right` with the constraints inverted. -/
@[reassoc]
theorem map₂_whiskerRight_comp_mapComp_inv {a b c : C} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c) :
    F.map₂ η ▷ F.map z ≫ (F.mapComp y z).inv = (F.mapComp x z).inv ≫ F.map₂ (η ▷ z) := by
  rw [F.map₂_whisker_right, Iso.inv_hom_id_assoc]

/-- Naturality of the inverse composition constraint of a pseudofunctor in the second argument:
`F.map₂_whisker_left` with the constraints inverted. -/
@[reassoc]
theorem whiskerLeft_map₂_comp_mapComp_inv {a b c : C} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z) :
    F.map x ◁ F.map₂ η ≫ (F.mapComp x z).inv = (F.mapComp x y).inv ≫ F.map₂ (x ◁ η) := by
  rw [F.map₂_whisker_left, Iso.inv_hom_id_assoc]

end CategoryTheory.Pseudofunctor

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The node's `φ_{x,y} := χ⁻¹_{x,y} ; (𝟙_{x ⊙ y} ⊗ l_U) : X_x ⊙ X_y ⇒ X_{x ⊙ y}` (DAG node
`lem_tensor_interchange_unit_strand_assoc`): the paper's interchange 2-cell
`(x ⊗ U) ⊙ (y ⊗ U) ⇒ (x ⊙ y) ⊗ (U ⊙ U)` (Campbell–Ponto, Definition 6.3, lines 965-967; the inverse of
the tensorator `tensor.mapComp (x, 𝟙 Z) (y, 𝟙 Z)`), followed by `⊗` applied to the 2-cell
`(𝟙_{x ⊙ y}, λ_ (𝟙 Z))` of `B × B`, which removes the doubled unit strand. It merges two factors acting
on a strand, with the strand `Z` carried along, into one. Equal by `rfl` to
`(tensorRightComp x y Z).hom` of `Cattrace.Bicategory.Monoidal.Basic`, and, once the pseudofunctor
`− ⊗ Z` (DAG node `def_tensor_with_0_cell`) is stated, to the inverse of its composition constraint
`((− ⊗ Z).mapComp x y).inv`. -/
def tensorRightMerge {X Y W : B} (x : X ⟶ Y) (y : Y ⟶ W) (Z : B) :
    (x ⊗ₘ 𝟙 Z) ≫ (y ⊗ₘ 𝟙 Z) ⟶ (x ≫ y) ⊗ₘ 𝟙 Z :=
  ((tensorFun B).mapComp (x ×ₘ 𝟙 Z) (y ×ₘ 𝟙 Z)).inv ≫
    (tensorFun B).map₂ (𝟙 (x ≫ y) ×ₘ (λ_ (𝟙 Z)).hom)

/-- `tensorRightMerge` is the `hom` of the landed isomorphism `tensorRightComp` (same tensorator, same
unitor `λ_ (𝟙 Z)`); its inverse `(tensorRightComp x y Z).inv` is the node's `φ⁻¹_{x,y}`, the splitting
2-cell used by `lem_penumbra_B_P2`, `lem_penumbra_B_P3` and `def_shadow_rearrangement_either_side`. -/
theorem tensorRightMerge_eq_tensorRightComp_hom {X Y W : B} (x : X ⟶ Y) (y : Y ⟶ W) (Z : B) :
    tensorRightMerge x y Z = (tensorRightComp x y Z).hom :=
  rfl

/-- Associativity of merging along a unit strand (DAG node `lem_tensor_interchange_unit_strand_assoc`;
Campbell–Ponto, Definition 6.3, lines 965-967, and the suppression of the interchange 2-cells in
Section 6, lines 1048-1050; Stay, `ccb.tex` lines 694-696). For composable `f, g, h` and a 0-cell `Z`,
with `X_x := x ⊗ₘ 𝟙 Z` and `φ := tensorRightMerge`, as 2-cells `(X_f ⊙ X_g) ⊙ X_h ⇒ X_{(f ⊙ g) ⊙ h}`:

`(φ_{f,g} ▷ X_h) ; φ_{f ⊙ g, h} = a_{X_f,X_g,X_h} ; (X_f ◁ φ_{g,h}) ; φ_{f, g ⊙ h} ; (a⁻¹_{f,g,h} ⊗ 𝟙_U)`.

Proof (the node's six steps). (1) The associativity axiom of the pseudofunctor `⊗` at the composable
triple `(f, U), (g, U), (h, U)` of `B × B` (`Pseudofunctor.map₂_associator`), whose associator is the
pair `(α_ f g h, α_ U U U)`, read with every tensorator inverted:
`(χ⁻¹_{f,g} ▷ X_h) ; χ⁻¹_{(f ⊙ g, U ⊙ U),(h,U)} ; (a_{f,g,h} ⊗ a_{U,U,U}) = a_{X_f,X_g,X_h} ; (X_f ◁ χ⁻¹_{g,h}) ; χ⁻¹_{(f,U),(g ⊙ h, U ⊙ U)}`.
(2) Naturality of the inverse tensorator in each argument (`map₂_whisker_right`, `map₂_whisker_left`;
here `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, `whiskerLeft_map₂_comp_mapComp_inv`) moves
the unitor cells `𝟙 ⊗ l_U` of `φ_{f,g}` and `φ_{g,h}` past the second tensorator, where they become
`𝟙 ⊗ (l_U ▷ U)` and `𝟙 ⊗ (U ◁ l_U)`. (3), (4) Both sides are then a common core,
`(χ⁻¹_{f,g} ▷ X_h) ; χ⁻¹_{(f ⊙ g, U ⊙ U),(h,U)}`, followed by `⊗` applied to one 2-cell of `B × B`
(`⊗` preserves vertical composition, `map₂_comp`): on the left `(𝟙, (l_U ▷ U) ; l_U)`, on the right
`(a_{f,g,h} ; a⁻¹_{f,g,h}, a_{U,U,U} ; (U ◁ l_U) ; l_U)`. (5) The two 2-cells of `B × B` agree
componentwise: the first components are both `𝟙`, and `a_{U,U,U} ; (U ◁ l_U) ; l_U = (l_U ▷ U) ; l_U`
is the unit coherence of `B` (the triangle axiom with `l_U = r_U`, `unitors_equal`; here `simp`). (6) Hence the two sides are equal. -/
theorem tensorRightMerge_assoc {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (Z : B) :
    tensorRightMerge f g Z ▷ (h ⊗ₘ 𝟙 Z) ≫ tensorRightMerge (f ≫ g) h Z =
      (α_ (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z) (h ⊗ₘ 𝟙 Z)).hom ≫ (f ⊗ₘ 𝟙 Z) ◁ tensorRightMerge g h Z ≫
        tensorRightMerge f (g ≫ h) Z ≫ (tensorFun B).map₂ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 Z)) := by
  -- Step (1): the associativity axiom of `⊗`, with the tensorators inverted.
  have key : ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z)).inv ▷ (tensorFun B).map (h ×ₘ 𝟙 Z) ≫
      ((tensorFun B).mapComp ((f ×ₘ 𝟙 Z) ≫ (g ×ₘ 𝟙 Z)) (h ×ₘ 𝟙 Z)).inv ≫
        (tensorFun B).map₂ (α_ (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z) (h ×ₘ 𝟙 Z)).hom =
      (α_ ((tensorFun B).map (f ×ₘ 𝟙 Z)) ((tensorFun B).map (g ×ₘ 𝟙 Z))
          ((tensorFun B).map (h ×ₘ 𝟙 Z))).hom ≫
        (tensorFun B).map (f ×ₘ 𝟙 Z) ◁ ((tensorFun B).mapComp (g ×ₘ 𝟙 Z) (h ×ₘ 𝟙 Z)).inv ≫
          ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) ((g ×ₘ 𝟙 Z) ≫ (h ×ₘ 𝟙 Z))).inv := by
    rw [(tensorFun B).map₂_associator]
    simp
  -- Steps (2)-(4): unfold `φ`, move the unitor cells past the tensorators, collect the `map₂`'s.
  dsimp only [tensorRightMerge, tensorHom]
  rw [comp_whiskerRight, Category.assoc, Category.assoc,
    Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc, ← PrelaxFunctor.map₂_comp,
    whiskerLeft_comp, Category.assoc, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc,
    ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, ← reassoc_of% key,
    ← PrelaxFunctor.map₂_comp]
  -- Step (5): the two 2-cells of `B × B` agree componentwise.
  congr 3
  apply Prod.ext
  · simp
  · simp

end Cattrace.MonoidalBicategory
