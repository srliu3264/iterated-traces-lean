import Mathlib.CategoryTheory.Monoidal.Bimod
import Cattrace.Monoidal.TensorMuAssociativityInv

/-!
# The external tensor product of bimodule objects

DAG node `def_bimod_external_tensor`. Source: Shulman, *Constructing symmetric monoidal bicategories*,
Example 2.10 (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`
line 473: the double category of rings and bimodules is "symmetric monoidal under the tensor product
of rings"); Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
`literature/iterated_traces-src/iterated_traces.tex` line 2315 ("The symmetric monoidal structure on
`D_1` is defined pointwise: `M ⊗ N ∈ _{A ⊗ B}Mod_{C ⊗ D}`"); Johnson–Yau, *2-Dimensional Categories*,
`literature/johnson-yau-2-dimensional-categories/src/monoidal_bicat.tex`, Exercise
`exercise:psd-bimodules-monoidal`, line 4373. Written here for monoid objects in a braided monoidal
category, as the node states it.

Let `C` be a braided monoidal category (`CategoryTheory.BraidedCategory`, DAG leaf
`mathlib_braided_monoidal_category`). Mathlib makes the monoid objects of `C` a monoidal category
(`Mon.monMonoidal`, `Mathlib/CategoryTheory/Monoidal/Mon.lean`): `A ⊗ A'` is the monoid on
`A.X ⊗ A'.X` whose multiplication is
`(A.X ⊗ A'.X) ⊗ (A.X ⊗ A'.X) → (A.X ⊗ A.X) ⊗ (A'.X ⊗ A'.X) → A.X ⊗ A'.X`, the middle-four interchange
`tensorμ` (built from the braiding) followed by `μ ⊗ₘ μ`, and whose unit is
`(λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)`. For monoid objects `A, B, A', B'` and bimodule objects
`M : Bimod A B`, `N : Bimod A' B'` (Mathlib's `Bimod`, DAG leaf `mathlib_bimod_bicategory`), the
*external tensor product* `M ⊠ N : Bimod (A ⊗ A') (B ⊗ B')` has

* underlying object `M.X ⊗ N.X`;
* left action `(A.X ⊗ A'.X) ⊗ (M.X ⊗ N.X) → (A.X ⊗ M.X) ⊗ (A'.X ⊗ N.X) → M.X ⊗ N.X`, that is
  `tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)`;
* right action `(M.X ⊗ N.X) ⊗ (B.X ⊗ B'.X) → (M.X ⊗ B.X) ⊗ (N.X ⊗ B'.X) → M.X ⊗ N.X`, that is
  `tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)`.

The five bimodule axioms (`one_actLeft`, `left_assoc`, `actRight_one`, `right_assoc`,
`middle_assoc`) follow from those of `M` and `N` and the coherence of the braided monoidal category
`C`, by the computation that makes `M ⊗ N` a monoid object when `M` and `N` are (Mathlib's instance
`MonObj (M ⊗ N)` and its lemmas `Mon_tensor_one_mul`, `Mon_tensor_mul_one`, `Mon_tensor_mul_assoc`
in `Mon.lean`): the naturality of `tensorμ` moves the actions past the interchange, and the
monoidality of the tensor product functor (`tensor_left_unitality`, `tensor_right_unitality`,
`tensor_associativity` in `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean`) supplies the unit and
associativity equations; `right_assoc`, which Mathlib states with `(α_ _ _ _).inv`, uses the
inverse-associator form `Cattrace.tensor_associativity_inv` (imported from
`Cattrace.Monoidal.TensorMuAssociativityInv`, DAG node `lem_tensor_mu_associativity_inv`). On bimodule maps `α : M ⟶ M'`, `β : N ⟶ N'` the external tensor is
`α ⊠ β := α.hom ⊗ₘ β.hom`, equivariant by the naturality of `tensorμ`; more generally a map that is
equivariant over a pair of monoid maps `(f, g)` tensored with one equivariant over `(f', g')` is
equivariant over `(f ⊗ f', g ⊗ g')` (the squares of `Mod(C)`, `def_mod_double_category`).

For `C = ModuleCat k` and `k`-algebras `A, B, A', B'` this is `M ⊗_k N` with
`(a ⊗ a') · (m ⊗ n) = a m ⊗ a' n` and `(m ⊗ n) · (b ⊗ b') = m b ⊗ n b'`: the tensor product `⊗` of
`Morita k` on 1-cells (`GOAL.md`: "⊗ is ⊗_k on algebras and bimodules"; the paper's line 983
"monoidal under the tensor product over `Z`") and the `⊗` of `D_1` in
`lem_mod_double_category_symmetric_monoidal`.

## Conventions

Composition is diagrammatic throughout (`f ≫ g` is "`f` then `g`"), as in Mathlib. The horizontal
composition `⊙` of the bicategory `Bimod.monBicategory` (the tensor over the middle monoid,
`M ⊙ N = M ≫ N` in diagrammatic order) is not used here: the external tensor product needs no
coequalizers, only the braiding of `C`. The notation `M ⊠ N` is scoped to `Cattrace.Bimod`.

## Main declarations

* `Cattrace.Bimod.externalTensor M N`, notation `M ⊠ N`: the external tensor product.
* `Cattrace.Bimod.externalTensorHom α β`: its action on bimodule maps.
* `Cattrace.Bimod.externalTensor_square_actLeft`, `externalTensor_square_actRight`: the tensor of two
  squares of `Mod(C)` is a square over the tensor of their boundaries.
* The five axioms as named theorems `externalTensor_one_actLeft`, `externalTensor_left_assoc`,
  `externalTensor_actRight_one`, `externalTensor_right_assoc`, `externalTensor_middle_assoc`, and
  the two equivariance equations `externalTensor_hom_left_act`, `externalTensor_hom_right_act`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

section Axioms

variable {A B A' B' : Mon C} (M : Bimod A B) (N : Bimod A' B')

/-- Unit axiom of the left action of `M ⊠ N` (`Bimod.one_actLeft`): the unit of `A ⊗ A'` acts
trivially. Source: `def_bimod_external_tensor`; the computation of Mathlib's `Mon_tensor_one_mul`
(`Mon.lean`): move `η ⊗ₘ η` past `tensorμ` by `tensorμ_natural_left`, use `one_actLeft` of `M` and
`N`, and conclude by `tensor_left_unitality`. -/
theorem externalTensor_one_actLeft :
    (((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A'.X])) ▷ (M.X ⊗ N.X)) ≫
        tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) =
      (λ_ (M.X ⊗ N.X)).hom := by
  simp only [comp_whiskerRight_assoc]
  slice_lhs 2 3 => rw [tensorμ_natural_left]
  slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, M.one_actLeft, N.one_actLeft]
  symm
  exact tensor_left_unitality M.X N.X

/-- Associativity of the left action of `M ⊠ N` (`Bimod.left_assoc`). Source:
`def_bimod_external_tensor`; the computation of Mathlib's `Mon_tensor_mul_assoc` (`Mon.lean`):
`tensorμ_natural_left`, `left_assoc` of `M` and `N`, `tensor_associativity`,
`tensorμ_natural_right`. -/
theorem externalTensor_left_assoc :
    ((tensorμ A.X A'.X A.X A'.X ≫ (μ[A.X] ⊗ₘ μ[A'.X])) ▷ (M.X ⊗ N.X)) ≫
        tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) =
      (α_ (A.X ⊗ A'.X) (A.X ⊗ A'.X) (M.X ⊗ N.X)).hom ≫
        ((A.X ⊗ A'.X) ◁ (tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft))) ≫
          tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) := by
  simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  slice_lhs 2 3 => rw [tensorμ_natural_left]
  slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, M.left_assoc, N.left_assoc,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  slice_lhs 1 3 => rw [tensor_associativity]
  slice_lhs 3 4 => rw [← tensorμ_natural_right]
  simp only [Category.assoc]

/-- Unit axiom of the right action of `M ⊠ N` (`Bimod.actRight_one`): the unit of `B ⊗ B'` acts
trivially. Source: `def_bimod_external_tensor`; the computation of Mathlib's `Mon_tensor_mul_one`
(`Mon.lean`): `tensorμ_natural_right`, `actRight_one` of `M` and `N`, `tensor_right_unitality`. -/
theorem externalTensor_actRight_one :
    ((M.X ⊗ N.X) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[B.X] ⊗ₘ η[B'.X]))) ≫
        tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight) =
      (ρ_ (M.X ⊗ N.X)).hom := by
  simp only [whiskerLeft_comp_assoc]
  slice_lhs 2 3 => rw [tensorμ_natural_right]
  slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, M.actRight_one, N.actRight_one]
  symm
  exact tensor_right_unitality M.X N.X

/-- Associativity of the right action of `M ⊠ N` (`Bimod.right_assoc`). Source:
`def_bimod_external_tensor`; the mirror of Mathlib's `Mon_tensor_mul_assoc` (`Mon.lean`):
`tensorμ_natural_right`, `right_assoc` of `M` and `N`, the associativity of `tensorμ` with inverted
associators (`Cattrace.tensor_associativity_inv`, module `Cattrace.Monoidal.TensorMuAssociativityInv`,
node `lem_tensor_mu_associativity_inv`), `tensorμ_natural_left`. -/
theorem externalTensor_right_assoc :
    ((M.X ⊗ N.X) ◁ (tensorμ B.X B'.X B.X B'.X ≫ (μ[B.X] ⊗ₘ μ[B'.X]))) ≫
        tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight) =
      (α_ (M.X ⊗ N.X) (B.X ⊗ B'.X) (B.X ⊗ B'.X)).inv ≫
        ((tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)) ▷ (B.X ⊗ B'.X)) ≫
          tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight) := by
  simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  slice_lhs 2 3 => rw [tensorμ_natural_right]
  slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, M.right_assoc, N.right_assoc,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  slice_lhs 1 3 => rw [tensor_associativity_inv]
  slice_lhs 3 4 => rw [← tensorμ_natural_left]
  simp only [Category.assoc]

/-- The two actions of `M ⊠ N` commute (`Bimod.middle_assoc`). Source:
`def_bimod_external_tensor`; the computation of Mathlib's `Mon_tensor_mul_assoc` (`Mon.lean`) with
`middle_assoc` of `M` and `N` in place of `mul_assoc`: `tensorμ_natural_left`, `middle_assoc`,
`tensor_associativity`, `tensorμ_natural_right`. -/
theorem externalTensor_middle_assoc :
    ((tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)) ▷ (B.X ⊗ B'.X)) ≫
        tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight) =
      (α_ (A.X ⊗ A'.X) (M.X ⊗ N.X) (B.X ⊗ B'.X)).hom ≫
        ((A.X ⊗ A'.X) ◁ (tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight))) ≫
          tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) := by
  simp only [comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
  slice_lhs 2 3 => rw [tensorμ_natural_left]
  slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, M.middle_assoc, N.middle_assoc,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  slice_lhs 1 3 => rw [tensor_associativity]
  slice_lhs 3 4 => rw [← tensorμ_natural_right]
  simp only [Category.assoc]

/-- The external tensor product `M ⊠ N : Bimod (A ⊗ A') (B ⊗ B')` of bimodule objects
`M : Bimod A B` and `N : Bimod A' B'` over a braided monoidal category (Shulman, Example 2.10,
`smbicat.tex` line 473: the tensor product of bimodules under which the double category of rings and
bimodules is symmetric monoidal; the paper's line 2315, `M ⊗ N ∈ _{A ⊗ B}Mod_{C ⊗ D}`; DAG node
`def_bimod_external_tensor`). Its underlying object is `M.X ⊗ N.X`; its left action is the
middle-four interchange `tensorμ` followed by `M.actLeft ⊗ₘ N.actLeft`, its right action `tensorμ`
followed by `M.actRight ⊗ₘ N.actRight`; `A ⊗ A'` and `B ⊗ B'` are Mathlib's tensor products of
monoid objects (`Mon.monMonoidal`), whose unit and multiplication are the ones the axioms below
unfold. For `C = ModuleCat k` it is `M ⊗_k N` with `(a ⊗ a') · (m ⊗ n) = a m ⊗ a' n` and
`(m ⊗ n) · (b ⊗ b') = m b ⊗ n b'`, the `⊗` of `Morita k` on 1-cells. -/
@[implicit_reducible, simps]
def externalTensor : Bimod (A ⊗ A') (B ⊗ B') where
  X := M.X ⊗ N.X
  actLeft := tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)
  one_actLeft := externalTensor_one_actLeft M N
  left_assoc := externalTensor_left_assoc M N
  actRight := tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)
  actRight_one := externalTensor_actRight_one M N
  right_assoc := externalTensor_right_assoc M N
  middle_assoc := externalTensor_middle_assoc M N

@[inherit_doc externalTensor]
scoped infixr:70 " ⊠ " => externalTensor

end Axioms

section Hom

variable {A B A' B' : Mon C} {M M' : Bimod A B} {N N' : Bimod A' B'}

/-- `α.hom ⊗ₘ β.hom` is left-equivariant for `M ⊠ N → M' ⊠ N'` (`Bimod.Hom.left_act_hom`).
Source: `def_bimod_external_tensor` ("`α ⊠ β := α ⊗ β`, equivariant by naturality of `tensorμ`");
Mathlib's `IsMonHom (f ⊗ₘ g)` proof (`Mon.lean`): `tensorμ_natural_right`, then `left_act_hom` of
`α` and `β`. -/
theorem externalTensor_hom_left_act (α : M ⟶ M') (β : N ⟶ N') :
    (tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)) ≫ (α.hom ⊗ₘ β.hom) =
      ((A.X ⊗ A'.X) ◁ (α.hom ⊗ₘ β.hom)) ≫
        tensorμ A.X A'.X M'.X N'.X ≫ (M'.actLeft ⊗ₘ N'.actLeft) := by
  slice_rhs 1 2 => rw [tensorμ_natural_right]
  slice_rhs 2 3 => rw [tensorHom_comp_tensorHom, ← Bimod.Hom.left_act_hom,
    ← Bimod.Hom.left_act_hom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

/-- `α.hom ⊗ₘ β.hom` is right-equivariant for `M ⊠ N → M' ⊠ N'` (`Bimod.Hom.right_act_hom`).
Source: `def_bimod_external_tensor`; Mathlib's `IsMonHom (f ⊗ₘ g)` proof (`Mon.lean`):
`tensorμ_natural_left`, then `right_act_hom` of `α` and `β`. -/
theorem externalTensor_hom_right_act (α : M ⟶ M') (β : N ⟶ N') :
    (tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)) ≫ (α.hom ⊗ₘ β.hom) =
      ((α.hom ⊗ₘ β.hom) ▷ (B.X ⊗ B'.X)) ≫
        tensorμ M'.X N'.X B.X B'.X ≫ (M'.actRight ⊗ₘ N'.actRight) := by
  slice_rhs 1 2 => rw [tensorμ_natural_left]
  slice_rhs 2 3 => rw [tensorHom_comp_tensorHom, ← Bimod.Hom.right_act_hom,
    ← Bimod.Hom.right_act_hom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

/-- The external tensor product of bimodule maps: for `α : M ⟶ M'` and `β : N ⟶ N'`,
`α ⊠ β : M ⊠ N ⟶ M' ⊠ N'` is `α.hom ⊗ₘ β.hom` on the underlying objects, equivariant by the
naturality of `tensorμ` (Shulman Example 2.10; the paper's line 2315; DAG node
`def_bimod_external_tensor`, "on bimodule maps `α ⊠ β := α ⊗ β`"). -/
@[simps]
def externalTensorHom (α : M ⟶ M') (β : N ⟶ N') :
    externalTensor M N ⟶ externalTensor M' N' where
  hom := α.hom ⊗ₘ β.hom
  left_act_hom := externalTensor_hom_left_act α β
  right_act_hom := externalTensor_hom_right_act α β

end Hom

section Square

variable {A B A' B' A₁ B₁ A₁' B₁' : Mon C}
  {M : Bimod A B} {N : Bimod A' B'} {M₁ : Bimod A₁ B₁} {N₁ : Bimod A₁' B₁'}

/-- Squares of `Mod(C)` tensor: if `α : M.X ⟶ M₁.X` is left-equivariant over the monoid map
`f : A ⟶ A₁` (`M.actLeft ≫ α = (f.hom ⊗ₘ α) ≫ M₁.actLeft`) and `β : N.X ⟶ N₁.X` over
`f' : A' ⟶ A₁'`, then `α ⊗ₘ β` is left-equivariant from `M ⊠ N` to `M₁ ⊠ N₁` over `f ⊗ f'`.
Source: `def_bimod_external_tensor` ("a square of `Mod(C)` over `(f, g)` tensored with one over
`(f', g')` is a square over `(f ⊗ f', g ⊗ g')`"; Shulman Example 2.10); the proof is the naturality
of `tensorμ` (`tensorμ_natural`) and the two hypotheses. The square convention is that of
`def_mod_double_category` and `lem_bimod_square_tensor_descends`. -/
theorem externalTensor_square_actLeft (f : A ⟶ A₁) (f' : A' ⟶ A₁')
    (α : M.X ⟶ M₁.X) (β : N.X ⟶ N₁.X)
    (hα : M.actLeft ≫ α = (f.hom ⊗ₘ α) ≫ M₁.actLeft)
    (hβ : N.actLeft ≫ β = (f'.hom ⊗ₘ β) ≫ N₁.actLeft) :
    (externalTensor M N).actLeft ≫ (α ⊗ₘ β) =
      ((f ⊗ₘ f').hom ⊗ₘ (α ⊗ₘ β)) ≫ (externalTensor M₁ N₁).actLeft := by
  -- `show` the unfolded form: a `simp only` with the projection lemmas leaves the implicit
  -- object of `≫` as `(M₁ ⊠ N₁).X`, which `rw` then rejects as ill-typed at low transparency.
  show (tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)) ≫ (α ⊗ₘ β) =
      ((f.hom ⊗ₘ f'.hom) ⊗ₘ (α ⊗ₘ β)) ≫
        tensorμ A₁.X A₁'.X M₁.X N₁.X ≫ (M₁.actLeft ⊗ₘ N₁.actLeft)
  slice_rhs 1 2 => rw [tensorμ_natural]
  slice_rhs 2 3 => rw [tensorHom_comp_tensorHom, ← hα, ← hβ, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

/-- Squares of `Mod(C)` tensor, right actions: if `α : M.X ⟶ M₁.X` is right-equivariant over the
monoid map `g : B ⟶ B₁` (`M.actRight ≫ α = (α ⊗ₘ g.hom) ≫ M₁.actRight`) and `β : N.X ⟶ N₁.X` over
`g' : B' ⟶ B₁'`, then `α ⊗ₘ β` is right-equivariant from `M ⊠ N` to `M₁ ⊠ N₁` over `g ⊗ g'`.
Source: as `externalTensor_square_actLeft`. -/
theorem externalTensor_square_actRight (g : B ⟶ B₁) (g' : B' ⟶ B₁')
    (α : M.X ⟶ M₁.X) (β : N.X ⟶ N₁.X)
    (hα : M.actRight ≫ α = (α ⊗ₘ g.hom) ≫ M₁.actRight)
    (hβ : N.actRight ≫ β = (β ⊗ₘ g'.hom) ≫ N₁.actRight) :
    (externalTensor M N).actRight ≫ (α ⊗ₘ β) =
      ((α ⊗ₘ β) ⊗ₘ (g ⊗ₘ g').hom) ≫ (externalTensor M₁ N₁).actRight := by
  show (tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)) ≫ (α ⊗ₘ β) =
      ((α ⊗ₘ β) ⊗ₘ (g.hom ⊗ₘ g'.hom)) ≫
        tensorμ M₁.X N₁.X B₁.X B₁'.X ≫ (M₁.actRight ⊗ₘ N₁.actRight)
  slice_rhs 1 2 => rw [tensorμ_natural]
  slice_rhs 2 3 => rw [tensorHom_comp_tensorHom, ← hα, ← hβ, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

end Square

end Cattrace.Bimod
