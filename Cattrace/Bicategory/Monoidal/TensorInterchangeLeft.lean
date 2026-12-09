import Cattrace.Bicategory.Monoidal.TensorInterchange

/-!
# Merging tensor factors along a unit strand below them: associativity of the interchange 2-cells

DAG node `lem_tensor_unit_interchange_assoc`, the mirror image of G1's
`lem_tensor_interchange_unit_strand_assoc` (`Cattrace.Bicategory.Monoidal.TensorInterchange`): the unit
strand lies in the *first* tensor factor. Let `(B, ⊗, I)` be a monoidal bicategory
(`Cattrace.MonoidalBicategoryStruct`; only the tensor product pseudofunctor is used), `Z` a 0-cell with
unit 1-cell `U := 𝟙 Z`, and for a 1-cell `x` write `Y_x := 𝟙 Z ⊗ₘ x` (the node's `U ⊗ x`, the unit strand
below `x` in the paper's circuit diagrams, where the first tensor factor is drawn below). For composable
`x`, `y` the interchange 2-cell of the paper, `(U ⊗ x) ⊙ (U ⊗ y) ⇒ (U ⊙ U) ⊗ (x ⊙ y)` (Campbell–Ponto,
Definition 6.3, `literature/iterated_traces-src/iterated_traces.tex` lines 965-967), is the inverse of
the tensorator `tensor.mapComp (U, x) (U, y)`; followed by `l_U ⊗ 𝟙` it merges `Y_x ⊙ Y_y` into `Y_{x ⊙ y}`:

* `tensorLeftMerge x y Z : (𝟙 Z ⊗ₘ x) ≫ (𝟙 Z ⊗ₘ y) ⟶ 𝟙 Z ⊗ₘ (x ≫ y)`, the node's `ψ_{x,y}`; it is the
  `hom` of the landed isomorphism `tensorLeftComp Z x y` (`tensorLeftMerge_eq_tensorLeftComp_hom`, by
  `rfl`), whose unitor is the same `λ_ (𝟙 Z)`.
* `tensorLeftMerge_assoc`: merging three factors `Y_f ⊙ Y_g ⊙ Y_h` into `Y_{(f ⊙ g) ⊙ h}` gives the same
  2-cell whether the first two or the last two are merged first, the rebracketing of `f ⊙ g ⊙ h` being
  by the associator of `B`. This is the identity the paper's circuit diagrams assume when they suppress
  the interchange 2-cells and the unit strand (Section 6, after Figure `fig:dualizable_0_cell`, lines
  1048-1050); Stay, `ccb.tex` lines 694-696, appeals to coherence for it ("any 2-morphism involving the
  tensorator is the same no matter how it is inserted", Gurski, Remark 3.1.6). It is needed where the
  penumbra functor `⟨M⟩⟩ = E* ⊙ (U_{A*} ⊗ M) ⊙ E` of `def_penumbra_functors_B` merges or splits three
  factors on the strand `U_{A*} ⊗ −` (where `λ_esh` or `κ_dsh` act), while G1's identity serves the strand
  `A ⊗ U_{A*}` (as in (P1)).

Conceptually `ψ_{x,y}` is the inverse of the composition constraint of the pseudofunctor
`Z ⊗ − = ⊗ ∘ (Z, 1_B)` (Mathlib `(Prod.sectR Z B).toPseudofunctor.comp tensor`, `tensorLeft Z` of
`Cattrace.Bicategory.Monoidal.TensorWith`): Mathlib's `Prod.sectR` has composition constraint
`((ρ_ (𝟙 Z)).symm, Iso.refl _)`, which agrees with the `λ_ (𝟙 Z)` used here by `unitors_equal`; and
`tensorLeftMerge_assoc` is the associativity axiom `map₂_associator` of that pseudofunctor, with every
constraint inverted and `map₂ (𝟙 ×ₘ (α_ f g h).inv)` moved to the right side.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic` and `TensorInterchange`: composition is diagrammatic (`f ≫ g` is
"`f` then `g`", the paper's `f ⊙ g`), `x ⊗ₘ y` is `tensor.map (x ×ₘ y)`, 2-cells of `B × B` are pairs, the
tensorator `χ` is `tensor.mapComp` (the paper's interchange 2-cell is `χ⁻¹`), the associator and unitors of
`B` are `α_`, `λ_`, `ρ_`, and `𝟙 ⊗ α` on 2-cells is `tensor.map₂ (𝟙 _ ×ₘ α)`. The general lemmas
`Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, `whiskerLeft_map₂_comp_mapComp_inv` (naturality of the
inverse tensorator in each argument) are those of `TensorInterchange`, reused.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The node's `ψ_{x,y} := χ⁻¹_{(U,x),(U,y)} ; (l_U ⊗ 𝟙_{x ⊙ y}) : Y_x ⊙ Y_y ⇒ Y_{x ⊙ y}` (DAG node
`lem_tensor_unit_interchange_assoc`): the paper's interchange 2-cell `(U ⊗ x) ⊙ (U ⊗ y) ⇒ (U ⊙ U) ⊗ (x ⊙ y)`
(Campbell–Ponto, Definition 6.3, lines 965-967; the inverse of the tensorator `tensor.mapComp (𝟙 Z, x) (𝟙 Z, y)`),
followed by `⊗` applied to the 2-cell `(λ_ (𝟙 Z), 𝟙_{x ⊙ y})` of `B × B`, which removes the doubled unit
strand (`l_U = r_U` by `unitors_equal`). It merges two factors acting on a strand, with the strand `Z`
carried along below them, into one. Equal by `rfl` to `(tensorLeftComp Z x y).hom` of
`Cattrace.Bicategory.Monoidal.Basic`; the mirror of `tensorRightMerge`. -/
def tensorLeftMerge {X Y W : B} (x : X ⟶ Y) (y : Y ⟶ W) (Z : B) :
    (𝟙 Z ⊗ₘ x) ≫ (𝟙 Z ⊗ₘ y) ⟶ 𝟙 Z ⊗ₘ (x ≫ y) :=
  ((tensorFun B).mapComp (𝟙 Z ×ₘ x) (𝟙 Z ×ₘ y)).inv ≫
    (tensorFun B).map₂ ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 (x ≫ y))

/-- `tensorLeftMerge` is the `hom` of the landed isomorphism `tensorLeftComp` (same tensorator, same
unitor `λ_ (𝟙 Z)`); its inverse `(tensorLeftComp Z x y).inv` is the node's `ψ⁻¹_{x,y}`, the splitting
2-cell. -/
theorem tensorLeftMerge_eq_tensorLeftComp_hom {X Y W : B} (x : X ⟶ Y) (y : Y ⟶ W) (Z : B) :
    tensorLeftMerge x y Z = (tensorLeftComp Z x y).hom :=
  rfl

/-- Associativity of merging along a unit strand below (DAG node `lem_tensor_unit_interchange_assoc`;
Campbell–Ponto, Definition 6.3, lines 965-967, and the suppression of the interchange 2-cells in Section 6,
lines 1048-1050; Stay, `ccb.tex` lines 694-696). For composable `f, g, h` and a 0-cell `Z`, with
`Y_x := 𝟙 Z ⊗ₘ x` and `ψ := tensorLeftMerge`, as 2-cells `(Y_f ⊙ Y_g) ⊙ Y_h ⇒ Y_{(f ⊙ g) ⊙ h}`:

`(ψ_{f,g} ▷ Y_h) ; ψ_{f ⊙ g, h} = a_{Y_f,Y_g,Y_h} ; (Y_f ◁ ψ_{g,h}) ; ψ_{f, g ⊙ h} ; (𝟙_U ⊗ a⁻¹_{f,g,h})`

(the node's CLAIM as stated; its equivalent form moves `𝟙_U ⊗ a_{f,g,h}` to the left side). The exact mirror
of `tensorRightMerge_assoc`, with the two components of every pair of `B × B` exchanged.

Proof (the node's steps 1-7, in the order of the Lean proof). (1) Conventions: in `B × B` 1-cells,
2-cells, whiskerings, associator and unitors are componentwise, `⊗` preserves vertical composition of 2-cells
(`map₂_comp`), whiskering is functorial (`comp_whiskerRight`, `whiskerLeft_comp`). (6) The associativity
axiom of the pseudofunctor `⊗` at the composable triple `(U, f), (U, g), (U, h)` of `B × B`
(`Pseudofunctor.map₂_associator`), whose associator is the pair `(α_ U U U, α_ f g h)`, read with every
tensorator inverted (`key`):
`(χ⁻¹_{(U,f),(U,g)} ▷ Y_h) ; χ⁻¹_{(U ⊙ U, f ⊙ g),(U,h)} ; (a_{U,U,U} ⊗ a_{f,g,h}) = a_{Y_f,Y_g,Y_h} ; (Y_f ◁ χ⁻¹_{(U,g),(U,h)}) ; χ⁻¹_{(U,f),(U ⊙ U, g ⊙ h)}`.
(2) Unfold `ψ` on both sides. (3), (7) Naturality of the inverse tensorator in each argument
(`map₂_whisker_right`, `map₂_whisker_left`; here `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`,
`whiskerLeft_map₂_comp_mapComp_inv`) moves the unitor cells `l_U ⊗ 𝟙` of `ψ_{f,g}` and `ψ_{g,h}` past the
second tensorator, where they become `(l_U ▷ U) ⊗ 𝟙` and `(U ◁ l_U) ⊗ 𝟙`. (4) Both sides are then a common
core, `(χ⁻¹_{(U,f),(U,g)} ▷ Y_h) ; χ⁻¹_{(U ⊙ U, f ⊙ g),(U,h)}`, followed by `⊗` applied to one 2-cell of
`B × B` (`map₂_comp`): on the left `((l_U ▷ U) ; l_U, 𝟙)`, on the right
`(a_{U,U,U} ; (U ◁ l_U) ; l_U, a_{f,g,h} ; a⁻¹_{f,g,h})`. (5) The two 2-cells of `B × B` agree componentwise:
`(l_U ▷ U) ; l_U = a_{U,U,U} ; (U ◁ l_U) ; l_U` is the unit coherence of `B(Z, Z)` (the triangle axiom with
`l_U = r_U`, `unitors_equal`; here `simp`), and the second components are both `𝟙`. Hence the two sides are
equal. -/
theorem tensorLeftMerge_assoc {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (Z : B) :
    tensorLeftMerge f g Z ▷ (𝟙 Z ⊗ₘ h) ≫ tensorLeftMerge (f ≫ g) h Z =
      (α_ (𝟙 Z ⊗ₘ f) (𝟙 Z ⊗ₘ g) (𝟙 Z ⊗ₘ h)).hom ≫ (𝟙 Z ⊗ₘ f) ◁ tensorLeftMerge g h Z ≫
        tensorLeftMerge f (g ≫ h) Z ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ f g h).inv) := by
  -- Step (6): the associativity axiom of `⊗`, with the tensorators inverted.
  have key : ((tensorFun B).mapComp (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ g)).inv ▷ (tensorFun B).map (𝟙 Z ×ₘ h) ≫
      ((tensorFun B).mapComp ((𝟙 Z ×ₘ f) ≫ (𝟙 Z ×ₘ g)) (𝟙 Z ×ₘ h)).inv ≫
        (tensorFun B).map₂ (α_ (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ g) (𝟙 Z ×ₘ h)).hom =
      (α_ ((tensorFun B).map (𝟙 Z ×ₘ f)) ((tensorFun B).map (𝟙 Z ×ₘ g))
          ((tensorFun B).map (𝟙 Z ×ₘ h))).hom ≫
        (tensorFun B).map (𝟙 Z ×ₘ f) ◁ ((tensorFun B).mapComp (𝟙 Z ×ₘ g) (𝟙 Z ×ₘ h)).inv ≫
          ((tensorFun B).mapComp (𝟙 Z ×ₘ f) ((𝟙 Z ×ₘ g) ≫ (𝟙 Z ×ₘ h))).inv := by
    rw [(tensorFun B).map₂_associator]
    simp
  -- Steps (2)-(4), (7): unfold `ψ`, move the unitor cells past the tensorators, collect the `map₂`'s.
  dsimp only [tensorLeftMerge, tensorHom]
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
