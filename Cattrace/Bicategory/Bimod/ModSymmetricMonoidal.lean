import Cattrace.Bicategory.Bimod.ModDoubleCategory
import Cattrace.Bicategory.Bimod.ExternalTensor
import Cattrace.DoubleCategory.SymmetricMonoidal
import Cattrace.Monoidal.TensorMuBraiding
import Cattrace.Monoidal.TensorReflexiveCoequalizers

/-!
# `Mod(C)` is a symmetric monoidal double category

DAG node `lem_mod_double_category_symmetric_monoidal` (G3 hand MS, 2026-11-12, in the split of the target
`thm_morita_symmetric_monoidal`; stated and proved by G4). Source: M. Shulman, *Constructing symmetric monoidal
bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Example 2.10,
line 473 ("The examples `Mod`, `nCob`, and `Prof` are all easily seen to be symmetric monoidal under the tensor
product of rings, ..."), with the conditions of Definition 2.9 (1)-(10), lines 378-498; the paper
(`literature/iterated_traces-src/iterated_traces.tex` lines 2290-2377) gives the method, verifies (4a) for its
enriched bimodules (the Proposition of lines 2345-2375, "at each level of the geometric realizations ... all of the
maps are appropriate shuffle homomorphisms. This diagram commutes by assumption") and leaves the other conditions
to the reader (line 2377, "as tedious and unilluminating as this one ... consequences of the corresponding
statements for `V`"). Every condition is written out here, by that method.

## Statement

Let `C` be a symmetric monoidal category with coequalizers preserved by `tensorLeft X` and `tensorRight X` for
every `X` (the hypotheses of Mathlib's `Bimod.monBicategory`; for the target, `C = ModuleCat k`). The double
category `Mod(C)` of monoids, monoid homomorphisms, bimodules and equivariant maps
(`Cattrace.Bimod.modDoubleCategory`, `Cattrace.Bicategory.Bimod.ModDoubleCategory`, node
`def_mod_double_category`) is a symmetric monoidal double category in the unpacked sense of Shulman's
Definition 2.9 (`Cattrace.SymmetricMonoidalDoubleCategory`, `Cattrace.DoubleCategory.SymmetricMonoidal`, node
`def_symmetric_monoidal_double_category`, over `Cattrace.MonoidalDoubleCategory`):

* `Cattrace.Bimod.modDoubleCategoryMonoidal : MonoidalDoubleCategory (Mon C)` — items (1)-(6);
* `Cattrace.Bimod.modDoubleCategorySymmetricMonoidal : SymmetricMonoidalDoubleCategory (Mon C)` — items
  (7)-(10); the node's declaration.

The structure (node steps 2-13): on `D₀ = Mon C`, Mathlib's symmetric monoidal structure (`Mon.monMonoidal`,
`Mon.instSymmetricCategory`: `A ⊗ B` the monoid on `A.X ⊗ B.X` with multiplication through `tensorμ`). On `D₁`:
the external tensor `M ⊠ N` of `Cattrace.Bicategory.Bimod.ExternalTensor` (G2, node `def_bimod_external_tensor`)
on 1-cells, `α ⊠ β := α.hom ⊗ₘ β.hom` on squares (`Square.tensor`); the associator, unitors and braiding of `D₁`
are those of `C` on the underlying objects, as invertible squares over those of `Mon C`
(`tensorAssociatorSqIso`, `tensorLeftUnitorSqIso`, `tensorRightUnitorSqIso`, `tensorBraidingSqIso`, through
`Square.sqIsoOfIso`); the interchange `x : (M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂) ≅ (M₁ ⊙ M₂) ⊠ (N₁ ⊙ N₂)` is the isomorphism
of coequalizers `interchangeGlobularIso` (below); `u : U_{A ⊗ B} ≅ U_A ⊠ U_B` is the identity of `A.X ⊗ B.X`
(`unitInterchangeGlobularIso`), the two bimodules having the same object and actions.

## The interchange `x` (node steps 7-11, the hard point)

Both sides are coequalizers: the left, `Q_L`, of the action pair `(F, G)` of `(M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂)`, out of
`((M₁ ⊗ N₁) ⊗ (A₂ ⊗ B₂)) ⊗ (M₂ ⊗ N₂)`; the right, `Q₁ ⊗ Q₂`, because `π₁ ⊗ₘ π₂` is a coequalizer of the tensored
pair `(f₁ ⊗ f₂, g₁ ⊗ g₂)` — the action pairs are reflexive (`isReflexivePair_actRight_actLeft`: the common
section inserts the unit of the middle monoid), so `Cattrace.isColimitCoforkTensorCoequalizerOfReflexive`
(`Cattrace.Monoidal.TensorReflexiveCoequalizers`, node `lem_bimod_tensor_of_reflexive_coequalizers`) applies.
The shuffles `σ = (tensorμ M₁ N₁ A₂ B₂ ▷ _) ≫ tensorμ (M₁ ⊗ A₂) (N₁ ⊗ B₂) M₂ N₂` and `τ = tensorμ M₁ N₁ M₂ N₂`
identify the two parallel pairs (`interchange_sq₁`, `interchange_sq₂`: `tensorμ_natural_left/right` and
`tensor_associativity`), so `x = coequalizer.desc (τ ≫ (π₁ ⊗ₘ π₂))` (`interchangeHom`, `π_interchangeHom`) and
`x⁻¹` is induced on `π₁ ⊗ₘ π₂` by `tensorδ ≫ π_L` (`interchangeInv`, `tensorπ_interchangeInv`), inverse to each
other by `coequalizer.hom_ext` on each side (`interchangeHom_inv`, `interchangeInv_hom`). `x` is equivariant
(`interchangeHom_actLeft`, `interchangeHom_actRight`): after the epimorphism `(A₁ ⊗ B₁) ◁ π_L`, resp.
`π_L ▷ (A₃ ⊗ B₃)`, the equation is `tensor_associativity` (in its inverse form
`Cattrace.tensor_associativity_inv` on the left), so `Bimod.isoOfIso` makes it a bimodule isomorphism
(`interchangeBimodIso`) and `globularIsoOfIso` a globular square.

## The axioms

Each field of the two classes is a named theorem `mod_*` in the exact shape of the field, stated over the raw data
(`Square`, `Square.tensor`, `Square.hcomp`, the `SqIso`s and `GlobularIso`s), so that the instances refer to them
(AGENTS.md §5); all are proved. The ones on the constraints of `D₁` alone (`mod_tensorAssociator_naturality`,
`mod_tensorLeftUnitor_naturality`, `mod_tensorRightUnitor_naturality`, `mod_tensor_pentagon`, `mod_tensor_triangle`,
`mod_tensorBraiding_naturality`, `mod_tensor_hexagon_forward`, `mod_tensor_hexagon_reverse`, `mod_tensor_symmetry`)
are, by `Square.ext`, the corresponding axioms of `C` (node step 6, 20); those with `u` alone
(`mod_unitInterchange_naturality`, (5b), (6b), (6d), (9b)) are identities; the rest are the paper's method: both sides
are maps out of a coequalizer, compare after the projection (`coequalizer.hom_ext`; for (4a), whose source is the
iterated coequalizer, after the epimorphism `π_L ▷ (M₃ ⊗ N₃)` as well), push the projections through `x`
(`π_interchangeHom`), `⊙` of squares (`Square.π_hcomp_hom`) and the constraints of `⊙`
(`Square.π_leftUnitorBimod_hom_hom`, `π_rightUnitorBimod_hom_hom`, `π_associatorBimod_hom_hom`,
`whiskerRight_π_homAux`, from `Cattrace.Bicategory.Bimod.ModConstraintsNatural`), and what remains is one of the
identities of Mathlib's `tensorμ` (`tensorμ_natural` for the naturality of `x`, `tensor_associativity` for (4a),
`associator_monoidal` for (5a), `rightUnitor_monoidal`/`leftUnitor_monoidal` for (6a)/(6c)) or the library's
`Cattrace.tensorμ_braiding` (node `lem_bimod_tensor_mu_braiding`) for (9a) — the one place, with the equivariance of
the braiding square, where the symmetry of `C` is used. The equivariance of the constraint squares
(`externalTensor_associator_actLeft`, …, `externalTensor_braiding_actRight`) is Mathlib's `MonObj.mul_associator`,
`mul_leftUnitor`, `mul_rightUnitor`, `mul_braiding` with actions in place of multiplications.

For `C = ModuleCat k`: `D₀` is `⊗_k` of `k`-algebras, `M ⊠ N = M ⊗_k N` with `(a ⊗ a')(m ⊗ n)(b ⊗ b') = amb ⊗ a'nb'`,
`x` is `(m₁ ⊗ n₁) ⊗_{A₂ ⊗ B₂} (m₂ ⊗ n₂) ↦ (m₁ ⊗_{A₂} m₂) ⊗ (n₁ ⊗_{B₂} n₂)`, `u` the identity of `A ⊗_k B`: Shulman's
Example 2.10 for rings is `k = ℤ`.

## Conventions and a Lean note

Composition is diagrammatic (`f ≫ g` is `f` then `g`); `M.tensorBimod N` is the project's `M ⊙ N`, `Square.hcomp α β`
Shulman's `β ⊙ α`, `Square.vcomp α β hf hg` his `β ∘ α` over the boundary given with the proofs that it is the
composite (`Cattrace.DoubleCategory.Basic`). The coequalizer projection of `M ⊙ N` is written as Mathlib's
`coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft))`. Composites that mix the two forms
of an object, `(M ⊠ N).X` and `M.X ⊗ N.X`, are well typed only up to unfolding `externalTensor`; Mathlib marks its
own `TensorBimod.X` and `tensorBimod` `implicit_reducible` so that `rw`/`simp` accept such composites, `externalTensor`
carries the attribute (G2's module, since v3), and this module sets it locally for Mathlib's `Bimod.regular` (see the
attribute line); where a rewrite's explicit objects still differ by such an unfolding, `erw` is used.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/- The objects `(M ⊠ N).X`, `(M ⊠ N).actLeft`, … must unfold to `M.X ⊗ N.X`, `tensorμ … ≫ …` when Lean
checks the implicit object arguments of `≫` (the "motive is not type correct at implicit transparency"
failures of `rw`/`simp` on composites that mix the two forms, as `π_L ≫ x = tensorμ … ≫ (π₁ ⊗ₘ π₂)`).
Mathlib gives `Bimod.TensorBimod.X` and `Bimod.tensorBimod` the attribute `implicit_reducible` for the
same reason (`Mathlib/CategoryTheory/Monoidal/Bimod.lean` lines 191, 342), and `externalTensor`
(`Cattrace.Bicategory.Bimod.ExternalTensor`, G2) carries it since its v3 (landed as one set with this
module); Mathlib's `Bimod.regular` lacks it, so it is set locally here, as Mathlib does for
`Submodule.restrictScalars` in `RingTheory/Ideal/Cotangent.lean`. -/
attribute [local implicit_reducible] _root_.Bimod.regular

/-! ## A. The tensor of squares: `α ⊠ β` -/

section TensorSquare

variable [BraidedCategory C]
variable {A B A' B' A₁ B₁ A₁' B₁' : Mon C} {M : Bimod A B} {N : Bimod A' B'} {M₁ : Bimod A₁ B₁}
  {N₁ : Bimod A₁' B₁'}

/-- The tensor `α ⊠ β : M ⊠ N → M₁ ⊠ N₁` of two squares of `Mod(C)`, `α : M → M₁` over `(f, g)` and
`β : N → N₁` over `(f', g')`: the square over `(f ⊗ f', g ⊗ g')` (given over any boundary `(h, k)` with
the proofs that it is the tensor, the shape of `MonoidalDoubleCategory.tensorSq`) whose underlying
morphism is `α.hom ⊗ₘ β.hom`; equivariant by `externalTensor_square_actLeft`/`actRight` (the naturality
of `tensorμ`). Node `lem_mod_double_category_symmetric_monoidal`, step 3 ("`α ⊠ β := α ⊗ β`"). -/
@[simps]
def Square.tensor {f : A ⟶ A₁} {g : B ⟶ B₁} {f' : A' ⟶ A₁'} {g' : B' ⟶ B₁'} (α : Square f g M M₁)
    (β : Square f' g' N N₁) {h : A ⊗ A' ⟶ A₁ ⊗ A₁'} {k : B ⊗ B' ⟶ B₁ ⊗ B₁'} (hf : f ⊗ₘ f' = h)
    (hg : g ⊗ₘ g' = k) : Square h k (externalTensor M N) (externalTensor M₁ N₁) where
  hom := α.hom ⊗ₘ β.hom
  left_act_hom := by
    subst hf
    exact externalTensor_square_actLeft f f' α.hom β.hom α.left_act_hom β.left_act_hom
  right_act_hom := by
    subst hg
    exact externalTensor_square_actRight g g' α.hom β.hom α.right_act_hom β.right_act_hom

/-- `⊠` preserves identity squares: `1_M ⊠ 1_N = 1_{M ⊠ N}` (node step 3, "`𝟙 ⊗ 𝟙 = 𝟙`";
the field `tensorSq_id`). -/
theorem Square.tensor_id (M : Bimod A B) (N : Bimod A' B') :
    Square.tensor (Square.id M) (Square.id N) (MonoidalCategory.id_tensorHom_id A A')
      (MonoidalCategory.id_tensorHom_id B B') = Square.id (externalTensor M N) := by
  ext
  simp only [Square.tensor_hom, Square.id_hom, MonoidalCategory.id_tensorHom_id]
  rfl

/-- `⊠` preserves vertical composition: `(α then α') ⊠ (β then β') = (α ⊠ β) then (α' ⊠ β')` for any
presentations of the boundaries (node step 3, `tensorHom_comp_tensorHom`; the field `tensorSq_vcomp`). -/
theorem Square.tensor_vcomp {A₂ B₂ A₂' B₂' : Mon C} {M₂ : Bimod A₂ B₂} {N₂ : Bimod A₂' B₂'}
    {f : A ⟶ A₁} {g : B ⟶ B₁} {f' : A' ⟶ A₁'} {g' : B' ⟶ B₁'}
    {f₂ : A₁ ⟶ A₂} {g₂ : B₁ ⟶ B₂} {f₂' : A₁' ⟶ A₂'} {g₂' : B₁' ⟶ B₂'}
    {f₁₂ : A ⟶ A₂} {g₁₂ : B ⟶ B₂} {f₁₂' : A' ⟶ A₂'} {g₁₂' : B' ⟶ B₂'}
    (α : Square f g M M₁) (α' : Square f₂ g₂ M₁ M₂) (β : Square f' g' N N₁) (β' : Square f₂' g₂' N₁ N₂)
    (hf : f ≫ f₂ = f₁₂) (hg : g ≫ g₂ = g₁₂) (hf' : f' ≫ f₂' = f₁₂') (hg' : g' ≫ g₂' = g₁₂')
    {h : A ⊗ A' ⟶ A₂ ⊗ A₂'} {k : B ⊗ B' ⟶ B₂ ⊗ B₂'}
    (w₁ : f₁₂ ⊗ₘ f₁₂' = h) (w₂ : g₁₂ ⊗ₘ g₁₂' = k)
    (w₁' : (f ⊗ₘ f') ≫ (f₂ ⊗ₘ f₂') = h) (w₂' : (g ⊗ₘ g') ≫ (g₂ ⊗ₘ g₂') = k) :
    Square.tensor (Square.vcomp α α' hf hg) (Square.vcomp β β' hf' hg') w₁ w₂ =
      Square.vcomp (Square.tensor α β rfl rfl) (Square.tensor α' β' rfl rfl) w₁' w₂' := by
  ext
  exact (tensorHom_comp_tensorHom _ _ _ _).symm

end TensorSquare

/-! ## B. Invertible squares over isomorphisms of `Mon C` -/

section SquareInv

variable {A B A' B' : Mon C} {M : Bimod A B} {N : Bimod A' B'}

/-- The inverse equivariance: if the isomorphism `φ : M.X ≅ N.X` is equivariant for the left actions
along `e.hom` (`e : A ≅ A'` in `Mon C`), then `φ.inv` is equivariant along `e.inv`. -/
theorem Square.inv_left_act {e : A ≅ A'} (φ : M.X ≅ N.X)
    (hl : M.actLeft ≫ φ.hom = (e.hom.hom ⊗ₘ φ.hom) ≫ N.actLeft) :
    N.actLeft ≫ φ.inv = (e.inv.hom ⊗ₘ φ.inv) ≫ M.actLeft := by
  rw [← cancel_mono φ.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hl,
    ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, ← Mon.comp_hom', e.inv_hom_id,
    Mon.id_hom', MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- The inverse equivariance for the right actions along `e'.inv`. -/
theorem Square.inv_right_act {e' : B ≅ B'} (φ : M.X ≅ N.X)
    (hr : M.actRight ≫ φ.hom = (φ.hom ⊗ₘ e'.hom.hom) ≫ N.actRight) :
    N.actRight ≫ φ.inv = (φ.inv ⊗ₘ e'.inv.hom) ≫ M.actRight := by
  rw [← cancel_mono φ.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hr,
    ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, ← Mon.comp_hom', e'.inv_hom_id,
    Mon.id_hom', MonoidalCategory.id_tensorHom_id, Category.id_comp]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An invertible square of `Mod(C)` (`Cattrace.DoubleCategory.SqIso`, the shape of the constraint
isomorphisms of `D₁` in a monoidal double category) from an isomorphism `φ : M.X ≅ N.X` of `C` that is
equivariant along `e : A ≅ A'`, `e' : B ≅ B'` in the forward direction only; the inverse's equivariance
is `Square.inv_left_act`/`inv_right_act`, the inverse laws are those of `φ` (`Square.ext`). -/
noncomputable def Square.sqIsoOfIso (e : A ≅ A') (e' : B ≅ B') (φ : M.X ≅ N.X)
    (hl : M.actLeft ≫ φ.hom = (e.hom.hom ⊗ₘ φ.hom) ≫ N.actLeft)
    (hr : M.actRight ≫ φ.hom = (φ.hom ⊗ₘ e'.hom.hom) ≫ N.actRight) :
    DoubleCategory.SqIso (D₀ := Mon C) e e' (ModHor.of M) (ModHor.of N) where
  hom := ⟨φ.hom, hl, hr⟩
  inv := ⟨φ.inv, Square.inv_left_act φ hl, Square.inv_right_act φ hr⟩
  hom_inv_id := by
    show Square.vcomp _ _ _ _ = Square.id _
    ext
    simp
  inv_hom_id := by
    show Square.vcomp _ _ _ _ = Square.id _
    ext
    simp

@[simp] theorem Square.sqIsoOfIso_hom_hom (e : A ≅ A') (e' : B ≅ B') (φ : M.X ≅ N.X) (hl) (hr) :
    (Square.sqIsoOfIso e e' φ hl hr).hom.hom = φ.hom := rfl

@[simp] theorem Square.sqIsoOfIso_inv_hom (e : A ≅ A') (e' : B ≅ B') (φ : M.X ≅ N.X) (hl) (hr) :
    (Square.sqIsoOfIso e e' φ hl hr).inv.hom = φ.inv := rfl

/-- A globular isomorphism of `Mod(C)` from an isomorphism of bimodules (`Square.ofHom` on both
squares; the inverse laws are `Square.ofHom_comp` and the laws of the isomorphism). -/
noncomputable def globularIsoOfIso {M N : Bimod A B} (e : M ≅ N) :
    DoubleCategory.GlobularIso (D₀ := Mon C) (ModHor.of M) (ModHor.of N) where
  hom := Square.ofHom e.hom
  inv := Square.ofHom e.inv
  hom_inv_id := by
    show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
    rw [← Square.ofHom_comp, Iso.hom_inv_id, Square.ofHom_id]
  inv_hom_id := by
    show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
    rw [← Square.ofHom_comp, Iso.inv_hom_id, Square.ofHom_id]

@[simp] theorem globularIsoOfIso_hom {M N : Bimod A B} (e : M ≅ N) :
    (globularIsoOfIso e).hom = Square.ofHom e.hom := rfl

@[simp] theorem globularIsoOfIso_inv {M N : Bimod A B} (e : M ≅ N) :
    (globularIsoOfIso e).inv = Square.ofHom e.inv := rfl

end SquareInv

/-! ## C. The constraint squares of `D₁`: associator, unitors, braiding -/

section Constraints

variable [BraidedCategory C]
variable {A B A' B' A'' B'' : Mon C}

/-- Left equivariance of the associator of `C` as a square `(M ⊠ N) ⊠ P → M ⊠ (N ⊠ P)` over the
associator of `Mon C` (node step 5): the actions pass the associator by `associator_naturality`, and
what remains is Mathlib's `associator_monoidal` (identity (iv)) with `(X₁, X₂, X₃) = (A, A', A'')`,
`(Y₁, Y₂, Y₃) = (M, N, P)`. The computation of Mathlib's `MonObj.mul_associator` with actions in
place of multiplications. -/
theorem externalTensor_associator_actLeft (M : Bimod A B) (N : Bimod A' B') (P : Bimod A'' B'') :
    (tensorμ (A.X ⊗ A'.X) A''.X (M.X ⊗ N.X) P.X ≫
        ((tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)) ⊗ₘ P.actLeft)) ≫
      (α_ M.X N.X P.X).hom =
    ((α_ A.X A'.X A''.X).hom ⊗ₘ (α_ M.X N.X P.X).hom) ≫
      tensorμ A.X (A'.X ⊗ A''.X) M.X (N.X ⊗ P.X) ≫
        (M.actLeft ⊗ₘ (tensorμ A'.X A''.X N.X P.X ≫ (N.actLeft ⊗ₘ P.actLeft))) := by
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [← Category.id_comp P.actLeft, ← tensorHom_comp_tensorHom]
  slice_lhs 3 4 => rw [associator_naturality]
  slice_rhs 3 4 => rw [← Category.id_comp M.actLeft, ← tensorHom_comp_tensorHom]
  simp only [tensorHom_id, id_tensorHom]
  slice_lhs 1 3 => rw [associator_monoidal]
  simp only [Category.assoc]

/-- Right equivariance of the associator square (node step 5): `associator_monoidal` with
`(X₁, X₂, X₃) = (M, N, P)`, `(Y₁, Y₂, Y₃) = (B, B', B'')`. -/
theorem externalTensor_associator_actRight (M : Bimod A B) (N : Bimod A' B') (P : Bimod A'' B'') :
    (tensorμ (M.X ⊗ N.X) P.X (B.X ⊗ B'.X) B''.X ≫
        ((tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)) ⊗ₘ P.actRight)) ≫
      (α_ M.X N.X P.X).hom =
    ((α_ M.X N.X P.X).hom ⊗ₘ (α_ B.X B'.X B''.X).hom) ≫
      tensorμ M.X (N.X ⊗ P.X) B.X (B'.X ⊗ B''.X) ≫
        (M.actRight ⊗ₘ (tensorμ N.X P.X B'.X B''.X ≫ (N.actRight ⊗ₘ P.actRight))) := by
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [← Category.id_comp P.actRight, ← tensorHom_comp_tensorHom]
  slice_lhs 3 4 => rw [associator_naturality]
  slice_rhs 3 4 => rw [← Category.id_comp M.actRight, ← tensorHom_comp_tensorHom]
  simp only [tensorHom_id, id_tensorHom]
  slice_lhs 1 3 => rw [associator_monoidal]
  simp only [Category.assoc]

/-- Left equivariance of the left unitor of `C` as a square `U_I ⊠ M → M` over `λ_ A` (node step 5):
`leftUnitor_naturality`, then Mathlib's `leftUnitor_monoidal` (identity (v)) with `(X₁, X₂) = (A, M)`;
the left action of `U_I` is `μ_I = (λ_ 𝟙).hom`. Mathlib's `MonObj.mul_leftUnitor` with an action. -/
theorem externalTensor_leftUnitor_actLeft (M : Bimod A B) :
    (tensorμ (𝟙_ C) A.X (𝟙_ C) M.X ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ M.actLeft)) ≫ (λ_ M.X).hom =
      ((λ_ A.X).hom ⊗ₘ (λ_ M.X).hom) ≫ M.actLeft := by
  rw [← Category.comp_id (λ_ (𝟙_ C)).hom, ← Category.id_comp M.actLeft, ← tensorHom_comp_tensorHom]
  simp only [tensorHom_id, id_tensorHom]
  slice_lhs 3 4 => rw [leftUnitor_naturality]
  slice_lhs 1 3 => rw [← leftUnitor_monoidal]
  simp only [Category.id_comp]

/-- Right equivariance of the left unitor square over `λ_ B` (node step 5): `leftUnitor_monoidal`
with `(X₁, X₂) = (M, B)`; the right action of `U_I` is again `(λ_ 𝟙).hom`. -/
theorem externalTensor_leftUnitor_actRight (M : Bimod A B) :
    (tensorμ (𝟙_ C) M.X (𝟙_ C) B.X ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ M.actRight)) ≫ (λ_ M.X).hom =
      ((λ_ M.X).hom ⊗ₘ (λ_ B.X).hom) ≫ M.actRight := by
  rw [← Category.comp_id (λ_ (𝟙_ C)).hom, ← Category.id_comp M.actRight, ← tensorHom_comp_tensorHom]
  simp only [tensorHom_id, id_tensorHom]
  slice_lhs 3 4 => rw [leftUnitor_naturality]
  slice_lhs 1 3 => rw [← leftUnitor_monoidal]
  simp only [Category.id_comp]

/-- Left equivariance of the right unitor of `C` as a square `M ⊠ U_I → M` over `ρ_ A` (node step 5):
`rightUnitor_naturality`, then `rightUnitor_monoidal` (identity (vi)) with `(X₁, X₂) = (A, M)`.
Mathlib's `MonObj.mul_rightUnitor` with an action. -/
theorem externalTensor_rightUnitor_actLeft (M : Bimod A B) :
    (tensorμ A.X (𝟙_ C) M.X (𝟙_ C) ≫ (M.actLeft ⊗ₘ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ M.X).hom =
      ((ρ_ A.X).hom ⊗ₘ (ρ_ M.X).hom) ≫ M.actLeft := by
  rw [← Category.id_comp M.actLeft, ← Category.comp_id (λ_ (𝟙_ C)).hom, ← tensorHom_comp_tensorHom]
  simp only [tensorHom_id, id_tensorHom]
  slice_lhs 3 4 => rw [rightUnitor_naturality]
  slice_lhs 1 3 => rw [← rightUnitor_monoidal]
  simp only [Category.id_comp]

/-- Right equivariance of the right unitor square over `ρ_ B` (node step 5): `rightUnitor_monoidal`
with `(X₁, X₂) = (M, B)`. -/
theorem externalTensor_rightUnitor_actRight (M : Bimod A B) :
    (tensorμ M.X (𝟙_ C) B.X (𝟙_ C) ≫ (M.actRight ⊗ₘ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ M.X).hom =
      ((ρ_ M.X).hom ⊗ₘ (ρ_ B.X).hom) ≫ M.actRight := by
  rw [← Category.id_comp M.actRight, ← Category.comp_id (λ_ (𝟙_ C)).hom, ← tensorHom_comp_tensorHom]
  simp only [tensorHom_id, id_tensorHom]
  slice_lhs 3 4 => rw [rightUnitor_naturality]
  slice_lhs 1 3 => rw [← rightUnitor_monoidal]
  simp only [Category.id_comp]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The associator `a_⊠ : (M ⊠ N) ⊠ P ≅ M ⊠ (N ⊠ P)` of `D₁`, an invertible square over the associators
of `Mon C` with underlying `α_ M.X N.X P.X` (node step 5; the field `tensorAssociator`). -/
noncomputable def tensorAssociatorSqIso (M : Bimod A B) (N : Bimod A' B') (P : Bimod A'' B'') :
    DoubleCategory.SqIso (D₀ := Mon C) (α_ A A' A'') (α_ B B' B'')
      (ModHor.of (externalTensor (externalTensor M N) P))
      (ModHor.of (externalTensor M (externalTensor N P))) :=
  Square.sqIsoOfIso _ _ (α_ M.X N.X P.X) (externalTensor_associator_actLeft M N P)
    (externalTensor_associator_actRight M N P)

/-- The left unitor `l_⊠ : U_I ⊠ M ≅ M` of `D₁`, over the left unitors of `Mon C`, with underlying
`λ_ M.X` (node step 5; the field `tensorLeftUnitor`). -/
noncomputable def tensorLeftUnitorSqIso (M : Bimod A B) :
    DoubleCategory.SqIso (D₀ := Mon C) (λ_ A) (λ_ B)
      (ModHor.of (externalTensor (Bimod.regular (𝟙_ (Mon C))) M)) (ModHor.of M) :=
  Square.sqIsoOfIso _ _ (λ_ M.X) (externalTensor_leftUnitor_actLeft M)
    (externalTensor_leftUnitor_actRight M)

/-- The right unitor `r_⊠ : M ⊠ U_I ≅ M` of `D₁`, over the right unitors of `Mon C`, with underlying
`ρ_ M.X` (node step 5; the field `tensorRightUnitor`). -/
noncomputable def tensorRightUnitorSqIso (M : Bimod A B) :
    DoubleCategory.SqIso (D₀ := Mon C) (ρ_ A) (ρ_ B)
      (ModHor.of (externalTensor M (Bimod.regular (𝟙_ (Mon C))))) (ModHor.of M) :=
  Square.sqIsoOfIso _ _ (ρ_ M.X) (externalTensor_rightUnitor_actLeft M)
    (externalTensor_rightUnitor_actRight M)

@[simp] theorem tensorAssociatorSqIso_hom_hom (M : Bimod A B) (N : Bimod A' B') (P : Bimod A'' B'') :
    (tensorAssociatorSqIso M N P).hom.hom = (α_ M.X N.X P.X).hom := rfl

@[simp] theorem tensorAssociatorSqIso_inv_hom (M : Bimod A B) (N : Bimod A' B') (P : Bimod A'' B'') :
    (tensorAssociatorSqIso M N P).inv.hom = (α_ M.X N.X P.X).inv := rfl

@[simp] theorem tensorLeftUnitorSqIso_hom_hom (M : Bimod A B) :
    (tensorLeftUnitorSqIso M).hom.hom = (λ_ M.X).hom := rfl

@[simp] theorem tensorLeftUnitorSqIso_inv_hom (M : Bimod A B) :
    (tensorLeftUnitorSqIso M).inv.hom = (λ_ M.X).inv := rfl

@[simp] theorem tensorRightUnitorSqIso_hom_hom (M : Bimod A B) :
    (tensorRightUnitorSqIso M).hom.hom = (ρ_ M.X).hom := rfl

@[simp] theorem tensorRightUnitorSqIso_inv_hom (M : Bimod A B) :
    (tensorRightUnitorSqIso M).inv.hom = (ρ_ M.X).inv := rfl

/-- The unit interchange `u : U_{A ⊗ B} ≅ U_A ⊠ U_B` (node step 13): the regular bimodule of `A ⊗ B` and
the external tensor of the regular bimodules have the same underlying object `A.X ⊗ B.X` and the same
actions `tensorμ ≫ (μ_A ⊗ₘ μ_B)` (`Mon.tensor_mul`, a definitional equality), so `u` is the identity
of `A.X ⊗ B.X` as a globular square. -/
@[simps]
def unitInterchangeSq (A B : Mon C) :
    Square (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) (Bimod.regular (A ⊗ B))
      (externalTensor (Bimod.regular A) (Bimod.regular B)) where
  hom := 𝟙 (A.X ⊗ B.X)
  left_act_hom := by
    show μ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ A.X B.X A.X B.X ≫ (μ ⊗ₘ μ)
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  right_act_hom := by
    show μ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ A.X B.X A.X B.X ≫ (μ ⊗ₘ μ)
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl

/-- The inverse of `u`: the identity of `A.X ⊗ B.X` as a square `U_A ⊠ U_B → U_{A ⊗ B}`. -/
@[simps]
def unitInterchangeSqInv (A B : Mon C) :
    Square (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) (externalTensor (Bimod.regular A) (Bimod.regular B))
      (Bimod.regular (A ⊗ B)) where
  hom := 𝟙 (A.X ⊗ B.X)
  left_act_hom := by
    show (tensorμ A.X B.X A.X B.X ≫ (μ ⊗ₘ μ)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  right_act_hom := by
    show (tensorμ A.X B.X A.X B.X ≫ (μ ⊗ₘ μ)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl

/-- `u` as a globular isomorphism (its inverse is the identity square the other way). -/
noncomputable def unitInterchangeGlobularIso (A B : Mon C) :
    DoubleCategory.GlobularIso (D₀ := Mon C) (ModHor.of (Bimod.regular (A ⊗ B)))
      (ModHor.of (externalTensor (Bimod.regular A) (Bimod.regular B))) where
  hom := unitInterchangeSq A B
  inv := unitInterchangeSqInv A B
  hom_inv_id := by
    show Square.vcomp _ _ _ _ = Square.id _
    ext
    show 𝟙 (A.X ⊗ B.X) ≫ 𝟙 (A.X ⊗ B.X) = 𝟙 (A.X ⊗ B.X)
    simp
  inv_hom_id := by
    show Square.vcomp _ _ _ _ = Square.id _
    ext
    show 𝟙 (A.X ⊗ B.X) ≫ 𝟙 (A.X ⊗ B.X) = 𝟙 (A.X ⊗ B.X)
    simp

@[simp] theorem unitInterchangeGlobularIso_hom (A B : Mon C) :
    (unitInterchangeGlobularIso A B).hom = unitInterchangeSq A B := rfl

@[simp] theorem unitInterchangeGlobularIso_inv (A B : Mon C) :
    (unitInterchangeGlobularIso A B).inv = unitInterchangeSqInv A B := rfl

end Constraints

section Braiding

variable [SymmetricCategory C]
variable {A B A' B' : Mon C}

/-- Left equivariance of the braiding of `C` as a square `M ⊠ N → N ⊠ M` over the braiding of `Mon C`
(node step 20): `braiding_naturality` moves the actions past the braiding, and what remains is
`Cattrace.tensorμ_braiding` (node `lem_bimod_tensor_mu_braiding`) with `(X₁, X₂, Y₁, Y₂) = (A, A', M, N)`
— the one place, with (9a), where the symmetry of `C` enters. -/
theorem externalTensor_braiding_actLeft (M : Bimod A B) (N : Bimod A' B') :
    (tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)) ≫ (β_ M.X N.X).hom =
      ((β_ A.X A'.X).hom ⊗ₘ (β_ M.X N.X).hom) ≫
        tensorμ A'.X A.X N.X M.X ≫ (N.actLeft ⊗ₘ M.actLeft) := by
  rw [Category.assoc, BraidedCategory.braiding_naturality, ← Category.assoc, tensorμ_braiding,
    Category.assoc]

/-- Right equivariance of the braiding square (node step 20): `tensorμ_braiding` with
`(X₁, X₂, Y₁, Y₂) = (M, N, B, B')`. -/
theorem externalTensor_braiding_actRight (M : Bimod A B) (N : Bimod A' B') :
    (tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)) ≫ (β_ M.X N.X).hom =
      ((β_ M.X N.X).hom ⊗ₘ (β_ B.X B'.X).hom) ≫
        tensorμ N.X M.X B'.X B.X ≫ (N.actRight ⊗ₘ M.actRight) := by
  rw [Category.assoc, BraidedCategory.braiding_naturality, ← Category.assoc, tensorμ_braiding,
    Category.assoc]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The braiding `s_{M,N} : M ⊠ N ≅ N ⊠ M` of `D₁`, an invertible square over the braidings of `Mon C`
with underlying `β_ M.X N.X` (node step 20; the field `tensorBraiding`). -/
noncomputable def tensorBraidingSqIso (M : Bimod A B) (N : Bimod A' B') :
    DoubleCategory.SqIso (D₀ := Mon C) (β_ A A') (β_ B B')
      (ModHor.of (externalTensor M N)) (ModHor.of (externalTensor N M)) :=
  Square.sqIsoOfIso _ _ (β_ M.X N.X) (externalTensor_braiding_actLeft M N)
    (externalTensor_braiding_actRight M N)

@[simp] theorem tensorBraidingSqIso_hom_hom (M : Bimod A B) (N : Bimod A' B') :
    (tensorBraidingSqIso M N).hom.hom = (β_ M.X N.X).hom := rfl

@[simp] theorem tensorBraidingSqIso_inv_hom (M : Bimod A B) (N : Bimod A' B') :
    (tensorBraidingSqIso M N).inv.hom = (β_ M.X N.X).inv := rfl

end Braiding

/-! ## D. The interchange `x : (M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂) ≅ (M₁ ⊙ M₂) ⊠ (N₁ ⊙ N₂)` -/

section Interchange

variable [BraidedCategory C]

/-- `tensorμ` is an isomorphism (a composite of associators and a braiding). -/
instance isIso_tensorμ (X₁ X₂ Y₁ Y₂ : C) : IsIso (tensorμ X₁ X₂ Y₁ Y₂) := by
  unfold tensorμ; infer_instance

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The action pair `(actRight_M ▷ N, α ≫ (M ◁ actLeft_N))` whose coequalizer is `M ⊙ N` is reflexive
(node step 8): its common section is `((ρ_ M)⁻¹ ≫ (M ◁ η_B)) ▷ N` — insert the unit of the middle
monoid — by `actRight_one` on one side and `associator_naturality_middle`, `one_actLeft` and the
triangle on the other. This is what lets `lem_bimod_tensor_of_reflexive_coequalizers` apply to the
bimodule coequalizers. -/
instance isReflexivePair_actRight_actLeft {A B D : Mon C} (M : Bimod A B) (N : Bimod B D) :
    IsReflexivePair (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) :=
  IsReflexivePair.mk' (((ρ_ M.X).inv ≫ (M.X ◁ η[B.X])) ▷ N.X)
    (by rw [← comp_whiskerRight, Category.assoc, M.actRight_one, Iso.inv_hom_id, id_whiskerRight])
    (by
      rw [comp_whiskerRight]
      simp only [Category.assoc]
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, N.one_actLeft, triangle,
        ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight])

variable {A₁ A₂ A₃ B₁ B₂ B₃ : Mon C} (M₁ : Bimod A₁ A₂) (N₁ : Bimod B₁ B₂) (M₂ : Bimod A₂ A₃)
  (N₂ : Bimod B₂ B₃)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Node step 9, first square: the first leg `F = actRight_{M₁⊠N₁} ▷ (M₂ ⊗ N₂)` of the action pair of
`(M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂)` followed by the shuffle `τ = tensorμ M₁ N₁ M₂ N₂` equals the shuffle
`σ = (tensorμ M₁ N₁ A₂ B₂ ▷ _) ≫ tensorμ (M₁ ⊗ A₂) (N₁ ⊗ B₂) M₂ N₂` followed by the tensor
`f₁ ⊗ f₂` of the first legs of the pairs of `M₁ ⊙ M₂` and `N₁ ⊙ N₂` (`tensorμ_natural_left`). -/
theorem interchange_sq₁ :
    ((externalTensor M₁ N₁).actRight ▷ (externalTensor M₂ N₂).X) ≫ tensorμ M₁.X N₁.X M₂.X N₂.X =
      ((tensorμ M₁.X N₁.X A₂.X B₂.X ▷ (M₂.X ⊗ N₂.X)) ≫
          tensorμ (M₁.X ⊗ A₂.X) (N₁.X ⊗ B₂.X) M₂.X N₂.X) ≫
        ((M₁.actRight ▷ M₂.X) ⊗ₘ (N₁.actRight ▷ N₂.X)) := by
  show ((tensorμ M₁.X N₁.X A₂.X B₂.X ≫ (M₁.actRight ⊗ₘ N₁.actRight)) ▷ (M₂.X ⊗ N₂.X)) ≫
      tensorμ M₁.X N₁.X M₂.X N₂.X = _
  rw [comp_whiskerRight, Category.assoc, tensorμ_natural_left, Category.assoc]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Node step 9, second square: the second leg `G = α ≫ ((M₁ ⊗ N₁) ◁ actLeft_{M₂⊠N₂})` followed by `τ`
equals `σ` followed by `g₁ ⊗ g₂` (`tensorμ_natural_right` and `tensor_associativity`, identity (ii), with
`(X₁,X₂) = (M₁,N₁)`, `(Y₁,Y₂) = (A₂,B₂)`, `(Z₁,Z₂) = (M₂,N₂)`). -/
theorem interchange_sq₂ :
    ((α_ (externalTensor M₁ N₁).X (A₂ ⊗ B₂).X (externalTensor M₂ N₂).X).hom ≫
        ((externalTensor M₁ N₁).X ◁ (externalTensor M₂ N₂).actLeft)) ≫
        tensorμ M₁.X N₁.X M₂.X N₂.X =
      ((tensorμ M₁.X N₁.X A₂.X B₂.X ▷ (M₂.X ⊗ N₂.X)) ≫
          tensorμ (M₁.X ⊗ A₂.X) (N₁.X ⊗ B₂.X) M₂.X N₂.X) ≫
        (((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
          ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) := by
  show ((α_ (M₁.X ⊗ N₁.X) (A₂.X ⊗ B₂.X) (M₂.X ⊗ N₂.X)).hom ≫
      ((M₁.X ⊗ N₁.X) ◁ (tensorμ A₂.X B₂.X M₂.X N₂.X ≫ (M₂.actLeft ⊗ₘ N₂.actLeft)))) ≫
      tensorμ M₁.X N₁.X M₂.X N₂.X = _
  rw [← tensorHom_comp_tensorHom, whiskerLeft_comp]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [tensorμ_natural_right]
  slice_lhs 1 3 => rw [← tensor_associativity]
  simp only [Category.assoc]

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Node step 10: `τ ≫ (π₁ ⊗ π₂)` coequalizes the action pair of `(M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂)`, by the two
squares and `coequalizer.condition` for `M₁ ⊙ M₂` and `N₁ ⊙ N₂`; so `x` descends. -/
theorem interchange_desc_condition :
    ((externalTensor M₁ N₁).actRight ▷ (externalTensor M₂ N₂).X) ≫
        tensorμ M₁.X N₁.X M₂.X N₂.X ≫
          (coequalizer.π (M₁.actRight ▷ M₂.X) ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
            coequalizer.π (N₁.actRight ▷ N₂.X) ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) =
      ((α_ (externalTensor M₁ N₁).X (A₂ ⊗ B₂).X (externalTensor M₂ N₂).X).hom ≫
          ((externalTensor M₁ N₁).X ◁ (externalTensor M₂ N₂).actLeft)) ≫
        tensorμ M₁.X N₁.X M₂.X N₂.X ≫
          (coequalizer.π (M₁.actRight ▷ M₂.X) ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
            coequalizer.π (N₁.actRight ▷ N₂.X) ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) := by
  rw [← Category.assoc, interchange_sq₁, ← Category.assoc, interchange_sq₂]
  simp only [Category.assoc, tensorHom_comp_tensorHom]
  rw [coequalizer.condition, coequalizer.condition]
  simp only [Category.assoc]

/-- **The interchange morphism `x`** (node step 10): the morphism of coequalizers
`((M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂)).X ⟶ ((M₁ ⊙ M₂) ⊠ (N₁ ⊙ N₂)).X` induced by `τ ≫ (π₁ ⊗ₘ π₂)`, `τ` the shuffle
`tensorμ M₁ N₁ M₂ N₂ : (M₁ ⊗ N₁) ⊗ (M₂ ⊗ N₂) ⟶ (M₁ ⊗ M₂) ⊗ (N₁ ⊗ N₂)`. Characterized by
`π_interchangeHom`: `π_L ≫ x = τ ≫ (π₁ ⊗ₘ π₂)`. In `Mod` (rings):
`(m₁ ⊗ n₁) ⊗_{A₂⊗B₂} (m₂ ⊗ n₂) ↦ (m₁ ⊗_{A₂} m₂) ⊗ (n₁ ⊗_{B₂} n₂)`. -/
noncomputable def interchangeHom :
    ((externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂)).X ⟶
      (externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂)).X :=
  coequalizer.desc
    (tensorμ M₁.X N₁.X M₂.X N₂.X ≫
      (coequalizer.π (M₁.actRight ▷ M₂.X) ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
        coequalizer.π (N₁.actRight ▷ N₂.X) ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))))
    (interchange_desc_condition M₁ N₁ M₂ N₂)

/-- The defining equation of `x`: `π_L ≫ x = τ ≫ (π₁ ⊗ₘ π₂)` (`coequalizer.π_desc`). -/
@[reassoc]
theorem π_interchangeHom :
    coequalizer.π ((externalTensor M₁ N₁).actRight ▷ (externalTensor M₂ N₂).X)
        ((α_ (externalTensor M₁ N₁).X (A₂ ⊗ B₂).X (externalTensor M₂ N₂).X).hom ≫
          ((externalTensor M₁ N₁).X ◁ (externalTensor M₂ N₂).actLeft)) ≫
        interchangeHom M₁ N₁ M₂ N₂ =
      tensorμ M₁.X N₁.X M₂.X N₂.X ≫
        (coequalizer.π (M₁.actRight ▷ M₂.X) ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
          coequalizer.π (N₁.actRight ▷ N₂.X) ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) :=
  coequalizer.π_desc _ _

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Node step 10, the inverse: `τ⁻¹ ≫ π_L` coequalizes the tensored pair `(f₁ ⊗ f₂, g₁ ⊗ g₂)`, since
after the isomorphism `σ` the two sides are `F ≫ π_L` and `G ≫ π_L` (`interchange_sq₁`, `interchange_sq₂`,
`coequalizer.condition` for `(M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂)`). -/
theorem interchange_inv_condition :
    ((M₁.actRight ▷ M₂.X) ⊗ₘ (N₁.actRight ▷ N₂.X)) ≫
        (tensorδ M₁.X N₁.X M₂.X N₂.X ≫
          coequalizer.π ((externalTensor M₁ N₁).actRight ▷ (externalTensor M₂ N₂).X)
            ((α_ (externalTensor M₁ N₁).X (A₂ ⊗ B₂).X (externalTensor M₂ N₂).X).hom ≫
              ((externalTensor M₁ N₁).X ◁ (externalTensor M₂ N₂).actLeft))) =
      (((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
          ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) ≫
        (tensorδ M₁.X N₁.X M₂.X N₂.X ≫
          coequalizer.π ((externalTensor M₁ N₁).actRight ▷ (externalTensor M₂ N₂).X)
            ((α_ (externalTensor M₁ N₁).X (A₂ ⊗ B₂).X (externalTensor M₂ N₂).X).hom ≫
              ((externalTensor M₁ N₁).X ◁ (externalTensor M₂ N₂).actLeft))) := by
  rw [← cancel_epi ((tensorμ M₁.X N₁.X A₂.X B₂.X ▷ (M₂.X ⊗ N₂.X)) ≫
    tensorμ (M₁.X ⊗ A₂.X) (N₁.X ⊗ B₂.X) M₂.X N₂.X)]
  have h₁ := interchange_sq₁ M₁ N₁ M₂ N₂
  have h₂ := interchange_sq₂ M₁ N₁ M₂ N₂
  conv_lhs => rw [← Category.assoc, ← h₁]
  conv_rhs => rw [← Category.assoc, ← h₂]
  simp only [Category.assoc, tensorμ_tensorδ_assoc]
  rw [coequalizer.condition, Category.assoc]

/-- **The inverse `x⁻¹` of the interchange** (node step 10): the morphism out of the coequalizer
`π₁ ⊗ₘ π₂` of the tensored pair (`isColimitCoforkTensorCoequalizerOfReflexive`, node
`lem_bimod_tensor_of_reflexive_coequalizers`; the action pairs are reflexive,
`isReflexivePair_actRight_actLeft`) induced by `τ⁻¹ ≫ π_L`. Characterized by `tensorπ_interchangeInv`:
`(π₁ ⊗ₘ π₂) ≫ x⁻¹ = τ⁻¹ ≫ π_L`. -/
noncomputable def interchangeInv :
    (externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂)).X ⟶
      ((externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂)).X :=
  Cofork.IsColimit.desc
    (isColimitCoforkTensorCoequalizerOfReflexive (M₁.actRight ▷ M₂.X)
      ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) (N₁.actRight ▷ N₂.X)
      ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft)))
    _ (interchange_inv_condition M₁ N₁ M₂ N₂)

/-- The defining equation of `x⁻¹`: `(π₁ ⊗ₘ π₂) ≫ x⁻¹ = τ⁻¹ ≫ π_L`. -/
@[reassoc]
theorem tensorπ_interchangeInv :
    (coequalizer.π (M₁.actRight ▷ M₂.X) ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
        coequalizer.π (N₁.actRight ▷ N₂.X) ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) ≫
        interchangeInv M₁ N₁ M₂ N₂ =
      tensorδ M₁.X N₁.X M₂.X N₂.X ≫
        coequalizer.π ((externalTensor M₁ N₁).actRight ▷ (externalTensor M₂ N₂).X)
          ((α_ (externalTensor M₁ N₁).X (A₂ ⊗ B₂).X (externalTensor M₂ N₂).X).hom ≫
            ((externalTensor M₁ N₁).X ◁ (externalTensor M₂ N₂).actLeft)) :=
  Cofork.IsColimit.π_desc'
    (isColimitCoforkTensorCoequalizerOfReflexive (M₁.actRight ▷ M₂.X)
      ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) (N₁.actRight ▷ N₂.X)
      ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft)))
    _ (interchange_inv_condition M₁ N₁ M₂ N₂)

/-- `x ≫ x⁻¹ = 𝟙` (node step 10): after `π_L`, `τ ≫ (π₁ ⊗ π₂) ≫ x⁻¹ = τ ≫ τ⁻¹ ≫ π_L = π_L`. -/
theorem interchangeHom_inv : interchangeHom M₁ N₁ M₂ N₂ ≫ interchangeInv M₁ N₁ M₂ N₂ = 𝟙 _ := by
  apply coequalizer.hom_ext
  rw [← Category.assoc, π_interchangeHom]
  erw [Category.assoc, tensorπ_interchangeInv, tensorμ_tensorδ_assoc]
  exact (Category.comp_id _).symm

/-- `x⁻¹ ≫ x = 𝟙` (node step 10): after the coequalizer projection `π₁ ⊗ π₂` of the tensored pair,
`τ⁻¹ ≫ π_L ≫ x = τ⁻¹ ≫ τ ≫ (π₁ ⊗ π₂) = π₁ ⊗ π₂`. -/
theorem interchangeInv_hom : interchangeInv M₁ N₁ M₂ N₂ ≫ interchangeHom M₁ N₁ M₂ N₂ = 𝟙 _ := by
  apply Cofork.IsColimit.hom_ext (isColimitCoforkTensorCoequalizerOfReflexive (M₁.actRight ▷ M₂.X)
    ((α_ M₁.X A₂.X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) (N₁.actRight ▷ N₂.X)
    ((α_ N₁.X B₂.X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft)))
  simp only [Cofork.π_ofπ]
  erw [← Category.assoc, tensorπ_interchangeInv, Category.assoc, π_interchangeHom,
    tensorδ_tensorμ_assoc]
  exact (Category.comp_id _).symm

/-- The interchange as an isomorphism of the underlying objects of `C`. -/
@[simps]
noncomputable def interchangeIso :
    ((externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂)).X ≅
      (externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂)).X where
  hom := interchangeHom M₁ N₁ M₂ N₂
  inv := interchangeInv M₁ N₁ M₂ N₂
  hom_inv_id := interchangeHom_inv M₁ N₁ M₂ N₂
  inv_hom_id := interchangeInv_hom M₁ N₁ M₂ N₂

/-- **`x` is equivariant for the left `(A₁ ⊗ B₁)`-actions** (node step 11). Proof: both sides are
morphisms out of `(A₁ ⊗ B₁) ⊗ Q_L`, so compose with the epimorphism `(A₁ ⊗ B₁) ◁ π_L`
(`tensorLeft` preserves the coequalizer). Using `TensorBimod.whiskerLeft_π_actLeft`
(`((A₁⊗B₁) ◁ π_L) ≫ actLeft_{Q_L} = α⁻¹ ≫ (actLeft_{M₁⊠N₁} ▷ (M₂ ⊗ N₂)) ≫ π_L`), `π_interchangeHom`,
the definition of the external left action `tensorμ A₁ B₁ Q₁ Q₂ ≫ (actLeft_{M₁⊙M₂} ⊗ actLeft_{N₁⊙N₂})`
with `(A₁ ◁ π₁) ≫ actLeft_{M₁⊙M₂} = α⁻¹ ≫ (actLeft_{M₁} ▷ M₂) ≫ π₁` (and likewise for `N`), and
`tensorμ_natural_right` to pull `(A₁ ⊗ B₁) ◁ (π₁ ⊗ π₂)` through `tensorμ`, the left side becomes
`α⁻¹ ≫ ((tensorμ A₁ B₁ M₁ N₁ ≫ (actL_{M₁} ⊗ actL_{N₁})) ▷ (M₂ ⊗ N₂)) ≫ tensorμ M₁ N₁ M₂ N₂ ≫ (π₁ ⊗ π₂)`
and the right side `((A₁ ⊗ B₁) ◁ tensorμ M₁ N₁ M₂ N₂) ≫ tensorμ A₁ B₁ (M₁⊗M₂) (N₁⊗N₂) ≫
((α⁻¹ ≫ (actL_{M₁} ▷ M₂)) ⊗ (α⁻¹ ≫ (actL_{N₁} ▷ N₂))) ≫ (π₁ ⊗ π₂)`; after moving the two actions to the
end (`tensorμ_natural_left`) the equation is `tensor_associativity` (identity (ii)) read from right to
left, in its inverse-associator form `Cattrace.tensor_associativity_inv`, with `(X₁,X₂) = (A₁,B₁)`,
`(Y₁,Y₂) = (M₁,N₁)`, `(Z₁,Z₂) = (M₂,N₂)`. -/
theorem interchangeHom_actLeft :
    ((externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂)).actLeft ≫ interchangeHom M₁ N₁ M₂ N₂ =
      ((A₁ ⊗ B₁).X ◁ interchangeHom M₁ N₁ M₂ N₂) ≫
        (externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂)).actLeft := by
  refine (cancel_epi ((tensorLeft (A₁ ⊗ B₁).X).map (coequalizer.π _ _))).1 ?_
  dsimp only [curriedTensor_obj_map, _root_.Bimod.tensorBimod_actLeft]
  slice_lhs 1 2 => rw [_root_.Bimod.TensorBimod.whiskerLeft_π_actLeft]
  slice_lhs 3 4 => rw [π_interchangeHom]
  slice_rhs 1 2 => rw [← whiskerLeft_comp, π_interchangeHom, whiskerLeft_comp]
  simp only [externalTensor_actLeft, Mon.monMonoidalStruct_tensorObj_X,
    _root_.Bimod.tensorBimod_actLeft, Category.assoc]
  slice_rhs 2 3 => erw [tensorμ_natural_right]
  slice_rhs 3 4 => rw [tensorHom_comp_tensorHom, _root_.Bimod.TensorBimod.whiskerLeft_π_actLeft,
    _root_.Bimod.TensorBimod.whiskerLeft_π_actLeft, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  slice_rhs 1 3 => rw [tensor_associativity_inv]
  slice_lhs 2 3 => erw [comp_whiskerRight, Category.assoc, tensorμ_natural_left]
  simp only [Category.assoc]
  try rfl

/-- **`x` is equivariant for the right `(A₃ ⊗ B₃)`-actions** (node step 11): the mirror computation,
after the epimorphism `π_L ▷ (A₃ ⊗ B₃)`, with `TensorBimod.π_tensor_id_actRight`, the external right
action `tensorμ Q₁ Q₂ A₃ B₃ ≫ (actRight ⊗ actRight)` with `(π₁ ▷ A₃) ≫ actRight_{M₁⊙M₂} =
α ≫ (M₁ ◁ actRight_{M₂}) ≫ π₁`, `tensorμ_natural_left`, and `tensor_associativity` with
`(X₁,X₂) = (M₁,N₁)`, `(Y₁,Y₂) = (M₂,N₂)`, `(Z₁,Z₂) = (A₃,B₃)`. -/
theorem interchangeHom_actRight :
    ((externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂)).actRight ≫ interchangeHom M₁ N₁ M₂ N₂ =
      (interchangeHom M₁ N₁ M₂ N₂ ▷ (A₃ ⊗ B₃).X) ≫
        (externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂)).actRight := by
  refine (cancel_epi ((tensorRight (A₃ ⊗ B₃).X).map (coequalizer.π _ _))).1 ?_
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app, _root_.Bimod.tensorBimod_actRight]
  slice_lhs 1 2 => rw [_root_.Bimod.TensorBimod.π_tensor_id_actRight]
  slice_lhs 3 4 => rw [π_interchangeHom]
  slice_rhs 1 2 => rw [← comp_whiskerRight, π_interchangeHom, comp_whiskerRight]
  simp only [externalTensor_actRight, Mon.monMonoidalStruct_tensorObj_X,
    _root_.Bimod.tensorBimod_actRight, Category.assoc]
  slice_rhs 2 3 => erw [tensorμ_natural_left]
  slice_rhs 3 4 => rw [tensorHom_comp_tensorHom, _root_.Bimod.TensorBimod.π_tensor_id_actRight,
    _root_.Bimod.TensorBimod.π_tensor_id_actRight, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  slice_rhs 1 3 => rw [tensor_associativity]
  slice_lhs 2 3 => erw [whiskerLeft_comp, Category.assoc, tensorμ_natural_right]
  simp only [Category.assoc]
  try rfl

/-- **The interchange isomorphism of bimodules** `x : (M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂) ≅ (M₁ ⊙ M₂) ⊠ (N₁ ⊙ N₂)`
(node steps 10-11): `Bimod.isoOfIso` of `interchangeIso` with the equivariance `interchangeHom_actLeft`,
`interchangeHom_actRight` (the inverse's equivariance follows, inside `isoOfIso`). -/
noncomputable def interchangeBimodIso :
    (externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂) ≅
      externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂) :=
  Bimod.isoOfIso (interchangeIso M₁ N₁ M₂ N₂) (interchangeHom_actLeft M₁ N₁ M₂ N₂)
    (interchangeHom_actRight M₁ N₁ M₂ N₂)

/-- `x` as a globular isomorphism of `Mod(C)` (the field `interchange`). -/
noncomputable def interchangeGlobularIso :
    DoubleCategory.GlobularIso (D₀ := Mon C)
      (ModHor.of ((externalTensor M₁ N₁).tensorBimod (externalTensor M₂ N₂)))
      (ModHor.of (externalTensor (M₁.tensorBimod M₂) (N₁.tensorBimod N₂))) :=
  globularIsoOfIso (interchangeBimodIso M₁ N₁ M₂ N₂)

@[simp] theorem interchangeGlobularIso_hom_hom :
    (interchangeGlobularIso M₁ N₁ M₂ N₂).hom.hom = interchangeHom M₁ N₁ M₂ N₂ := rfl

@[simp] theorem interchangeGlobularIso_inv_hom :
    (interchangeGlobularIso M₁ N₁ M₂ N₂).inv.hom = interchangeInv M₁ N₁ M₂ N₂ := rfl

end Interchange

/-! ## E. The axioms, as named theorems in the shapes of the class fields

Each theorem below is one field of `Cattrace.MonoidalDoubleCategory (Mon C)` or
`Cattrace.SymmetricMonoidalDoubleCategory (Mon C)`, stated over the raw data (`Square`, `Square.tensor`,
`Square.hcomp`, the `SqIso`s and `GlobularIso`s above) so that the instances can refer to them
(AGENTS.md §5). All are proved; each docstring records the node's step it carries out. -/

section Axioms

variable [BraidedCategory C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- `a_⊠` is natural in all squares (node step 6): the underlying equation is
`associator_naturality` of `C`, the boundary equation that of `Mon C` (carried by the witnesses). -/
theorem mod_tensorAssociator_naturality {A₁ B₁ A₂ B₂ A₃ B₃ A₁' B₁' A₂' B₂' A₃' B₃' : Mon C}
    {f : A₁ ⟶ A₁'} {g : B₁ ⟶ B₁'} {f' : A₂ ⟶ A₂'} {g' : B₂ ⟶ B₂'} {f'' : A₃ ⟶ A₃'} {g'' : B₃ ⟶ B₃'}
    {M : Bimod A₁ B₁} {M' : Bimod A₁' B₁'} {N : Bimod A₂ B₂} {N' : Bimod A₂' B₂'} {P : Bimod A₃ B₃}
    {P' : Bimod A₃' B₃'} (α : Square f g M M') (β : Square f' g' N N') (γ : Square f'' g'' P P')
    {h : (A₁ ⊗ A₂) ⊗ A₃ ⟶ A₁' ⊗ (A₂' ⊗ A₃')} {k : (B₁ ⊗ B₂) ⊗ B₃ ⟶ B₁' ⊗ (B₂' ⊗ B₃')}
    (w₁ : ((f ⊗ₘ f') ⊗ₘ f'') ≫ (α_ A₁' A₂' A₃').hom = h)
    (w₂ : ((g ⊗ₘ g') ⊗ₘ g'') ≫ (α_ B₁' B₂' B₃').hom = k)
    (w₁' : (α_ A₁ A₂ A₃).hom ≫ (f ⊗ₘ (f' ⊗ₘ f'')) = h)
    (w₂' : (α_ B₁ B₂ B₃).hom ≫ (g ⊗ₘ (g' ⊗ₘ g'')) = k) :
    Square.vcomp (Square.tensor (Square.tensor α β rfl rfl) γ rfl rfl)
        (tensorAssociatorSqIso M' N' P').hom w₁ w₂ =
      Square.vcomp (tensorAssociatorSqIso M N P).hom
        (Square.tensor α (Square.tensor β γ rfl rfl) rfl rfl) w₁' w₂' := by
  ext
  exact associator_naturality α.hom β.hom γ.hom

/-- `l_⊠` is natural in all squares (node step 6): `leftUnitor_naturality` of `C`. -/
theorem mod_tensorLeftUnitor_naturality {A B A' B' : Mon C} {f : A ⟶ A'} {g : B ⟶ B'} {M : Bimod A B}
    {M' : Bimod A' B'} (α : Square f g M M') {h : 𝟙_ (Mon C) ⊗ A ⟶ A'} {k : 𝟙_ (Mon C) ⊗ B ⟶ B'}
    (w₁ : (𝟙 (𝟙_ (Mon C)) ⊗ₘ f) ≫ (λ_ A').hom = h) (w₂ : (𝟙 (𝟙_ (Mon C)) ⊗ₘ g) ≫ (λ_ B').hom = k)
    (w₁' : (λ_ A).hom ≫ f = h) (w₂' : (λ_ B).hom ≫ g = k) :
    Square.vcomp (Square.tensor (Square.id (Bimod.regular (𝟙_ (Mon C)))) α rfl rfl)
        (tensorLeftUnitorSqIso M').hom w₁ w₂ =
      Square.vcomp (tensorLeftUnitorSqIso M).hom α w₁' w₂' := by
  ext
  show (𝟙 (𝟙_ C) ⊗ₘ α.hom) ≫ (λ_ M'.X).hom = (λ_ M.X).hom ≫ α.hom
  rw [id_tensorHom, leftUnitor_naturality]

/-- `r_⊠` is natural in all squares (node step 6): `rightUnitor_naturality` of `C`. -/
theorem mod_tensorRightUnitor_naturality {A B A' B' : Mon C} {f : A ⟶ A'} {g : B ⟶ B'} {M : Bimod A B}
    {M' : Bimod A' B'} (α : Square f g M M') {h : A ⊗ 𝟙_ (Mon C) ⟶ A'} {k : B ⊗ 𝟙_ (Mon C) ⟶ B'}
    (w₁ : (f ⊗ₘ 𝟙 (𝟙_ (Mon C))) ≫ (ρ_ A').hom = h) (w₂ : (g ⊗ₘ 𝟙 (𝟙_ (Mon C))) ≫ (ρ_ B').hom = k)
    (w₁' : (ρ_ A).hom ≫ f = h) (w₂' : (ρ_ B).hom ≫ g = k) :
    Square.vcomp (Square.tensor α (Square.id (Bimod.regular (𝟙_ (Mon C)))) rfl rfl)
        (tensorRightUnitorSqIso M').hom w₁ w₂ =
      Square.vcomp (tensorRightUnitorSqIso M).hom α w₁' w₂' := by
  ext
  show (α.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ M'.X).hom = (ρ_ M.X).hom ≫ α.hom
  rw [tensorHom_id, rightUnitor_naturality]

/-- The pentagon of `D₁` (node step 6): Mac Lane's pentagon of `C` on the underlying objects. -/
theorem mod_tensor_pentagon {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : Mon C} (M : Bimod A₁ B₁) (N : Bimod A₂ B₂)
    (P : Bimod A₃ B₃) (Q : Bimod A₄ B₄)
    {h : ((A₁ ⊗ A₂) ⊗ A₃) ⊗ A₄ ⟶ A₁ ⊗ (A₂ ⊗ (A₃ ⊗ A₄))}
    {k : ((B₁ ⊗ B₂) ⊗ B₃) ⊗ B₄ ⟶ B₁ ⊗ (B₂ ⊗ (B₃ ⊗ B₄))}
    (w₁ : (((α_ A₁ A₂ A₃).hom ⊗ₘ 𝟙 A₄) ≫ (α_ A₁ (A₂ ⊗ A₃) A₄).hom) ≫ (𝟙 A₁ ⊗ₘ (α_ A₂ A₃ A₄).hom) = h)
    (w₂ : (((α_ B₁ B₂ B₃).hom ⊗ₘ 𝟙 B₄) ≫ (α_ B₁ (B₂ ⊗ B₃) B₄).hom) ≫ (𝟙 B₁ ⊗ₘ (α_ B₂ B₃ B₄).hom) = k)
    (w₁' : (α_ (A₁ ⊗ A₂) A₃ A₄).hom ≫ (α_ A₁ A₂ (A₃ ⊗ A₄)).hom = h)
    (w₂' : (α_ (B₁ ⊗ B₂) B₃ B₄).hom ≫ (α_ B₁ B₂ (B₃ ⊗ B₄)).hom = k) :
    Square.vcomp (Square.vcomp (Square.tensor (tensorAssociatorSqIso M N P).hom (Square.id Q) rfl rfl)
        (tensorAssociatorSqIso M (externalTensor N P) Q).hom rfl rfl)
      (Square.tensor (Square.id M) (tensorAssociatorSqIso N P Q).hom rfl rfl) w₁ w₂ =
    Square.vcomp (tensorAssociatorSqIso (externalTensor M N) P Q).hom
      (tensorAssociatorSqIso M N (externalTensor P Q)).hom w₁' w₂' := by
  ext
  show (((α_ M.X N.X P.X).hom ⊗ₘ 𝟙 Q.X) ≫ (α_ M.X (N.X ⊗ P.X) Q.X).hom) ≫
      (𝟙 M.X ⊗ₘ (α_ N.X P.X Q.X).hom) =
    (α_ (M.X ⊗ N.X) P.X Q.X).hom ≫ (α_ M.X N.X (P.X ⊗ Q.X)).hom
  rw [tensorHom_id, id_tensorHom, Category.assoc]
  exact pentagon _ _ _ _

/-- The triangle of `D₁` (node step 6): the triangle of `C`. -/
theorem mod_tensor_triangle {A₁ B₁ A₂ B₂ : Mon C} (M : Bimod A₁ B₁) (N : Bimod A₂ B₂)
    {h : (A₁ ⊗ 𝟙_ (Mon C)) ⊗ A₂ ⟶ A₁ ⊗ A₂} {k : (B₁ ⊗ 𝟙_ (Mon C)) ⊗ B₂ ⟶ B₁ ⊗ B₂}
    (w₁ : (α_ A₁ (𝟙_ (Mon C)) A₂).hom ≫ (𝟙 A₁ ⊗ₘ (λ_ A₂).hom) = h)
    (w₂ : (α_ B₁ (𝟙_ (Mon C)) B₂).hom ≫ (𝟙 B₁ ⊗ₘ (λ_ B₂).hom) = k)
    (w₁' : (ρ_ A₁).hom ⊗ₘ 𝟙 A₂ = h) (w₂' : (ρ_ B₁).hom ⊗ₘ 𝟙 B₂ = k) :
    Square.vcomp (tensorAssociatorSqIso M (Bimod.regular (𝟙_ (Mon C))) N).hom
        (Square.tensor (Square.id M) (tensorLeftUnitorSqIso N).hom rfl rfl) w₁ w₂ =
      Square.tensor (tensorRightUnitorSqIso M).hom (Square.id N) w₁' w₂' := by
  ext
  show (α_ M.X (𝟙_ C) N.X).hom ≫ (𝟙 M.X ⊗ₘ (λ_ N.X).hom) = (ρ_ M.X).hom ⊗ₘ 𝟙 N.X
  rw [id_tensorHom, tensorHom_id]
  exact triangle _ _

/-- **`x` is natural in all squares** (node step 12). Proof: by `Square.ext` and `coequalizer.hom_ext`
after `π_L`; the left side is `((α₁ ⊗ β₁) ⊗ (α₂ ⊗ β₂)) ≫ π_L' ≫ x' = ((α₁ ⊗ β₁) ⊗ (α₂ ⊗ β₂)) ≫ τ' ≫
(π₁' ⊗ π₂')` (`π_hcomp_hom`, `π_interchangeHom`), the right side `τ ≫ (π₁ ⊗ π₂) ≫ ((α₁ ⊙ α₂) ⊗ (β₁ ⊙ β₂))
= τ ≫ ((α₁ ⊗ α₂) ⊗ (β₁ ⊗ β₂)) ≫ (π₁' ⊗ π₂')` (`tensorHom_comp_tensorHom`, `π_hcomp_hom` twice); the two
agree by `tensorμ_natural` (identity (i)). -/
theorem mod_interchange_naturality {A₁ A₂ A₃ B₁ B₂ B₃ A₁' A₂' A₃' B₁' B₂' B₃' : Mon C}
    {f₁ : A₁ ⟶ A₁'} {f₂ : A₂ ⟶ A₂'} {f₃ : A₃ ⟶ A₃'} {g₁ : B₁ ⟶ B₁'} {g₂ : B₂ ⟶ B₂'} {g₃ : B₃ ⟶ B₃'}
    {M₁ : Bimod A₁ A₂} {M₂ : Bimod A₂ A₃} {N₁ : Bimod B₁ B₂} {N₂ : Bimod B₂ B₃}
    {M₁' : Bimod A₁' A₂'} {M₂' : Bimod A₂' A₃'} {N₁' : Bimod B₁' B₂'} {N₂' : Bimod B₂' B₃'}
    (α₁ : Square f₁ f₂ M₁ M₁') (α₂ : Square f₂ f₃ M₂ M₂') (β₁ : Square g₁ g₂ N₁ N₁')
    (β₂ : Square g₂ g₃ N₂ N₂') :
    Square.vcomp (Square.hcomp (Square.tensor α₁ β₁ rfl rfl) (Square.tensor α₂ β₂ rfl rfl))
        (interchangeGlobularIso M₁' N₁' M₂' N₂').hom (Category.comp_id _) (Category.comp_id _) =
      Square.vcomp (interchangeGlobularIso M₁ N₁ M₂ N₂).hom
        (Square.tensor (Square.hcomp α₁ α₂) (Square.hcomp β₁ β₂) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, interchangeGlobularIso_hom_hom]
  rw [Square.π_hcomp_hom_assoc, π_interchangeHom, π_interchangeHom_assoc]
  simp only [Square.tensor_hom]
  rw [tensorHom_comp_tensorHom, Square.π_hcomp_hom, Square.π_hcomp_hom, ← tensorHom_comp_tensorHom,
    ← Category.assoc, tensorμ_natural, Category.assoc]

/-- `u` is natural in vertical 1-morphisms (node step 13): both sides have underlying `f.hom ⊗ₘ g.hom`
(`(f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom` in `Mon C`). -/
theorem mod_unitInterchange_naturality {A B A' B' : Mon C} (f : A ⟶ A') (g : B ⟶ B') :
    Square.vcomp (Square.unit (f ⊗ₘ g)) (unitInterchangeGlobularIso A' B').hom
        (Category.comp_id _) (Category.comp_id _) =
      Square.vcomp (unitInterchangeGlobularIso A B).hom
        (Square.tensor (Square.unit f) (Square.unit g) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) := by
  ext
  show (f ⊗ₘ g).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom)
  rw [Category.comp_id, Category.id_comp]
  rfl

/-- **(4a)** (node step 14): `(x ⊙ 1) then x then (a ⊗ a) = a then (1 ⊙ x) then x` as globular squares
`((M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂)) ⊙ (M₃ ⊠ N₃) → (M₁ ⊙ (M₂ ⊙ M₃)) ⊠ (N₁ ⊙ (N₂ ⊙ N₃))`.

Proof (the paper's Proposition, lines 2345-2375, at the coequalizer level). The source is the coequalizer
(projection `π'`) of a pair out of `Q_L ⊗ (M₃ ⊗ N₃)`, and `(π_L ▷ (M₃ ⊗ N₃)) ≫ π'` is an epimorphism
(`π_L ▷ _` is the projection of the preserved coequalizer), so compare after it. Left side:
`(π_L ▷ _) ≫ π' ≫ (x ⊙ 1) ≫ x ≫ (a ⊗ a) = ((π_L ≫ x) ▷ _) ≫ π' ≫ x ≫ (a ⊗ a)` (`π_hcomp_hom`)
`= ((τ ≫ (π₁ ⊗ π₂)) ▷ _) ≫ tensorμ Q₁ Q₂ M₃ N₃ ≫ (π₁' ⊗ π₂') ≫ (a ⊗ a)` (`π_interchangeHom` twice)
`= (τ ▷ _) ≫ tensorμ (M₁⊗M₂) (N₁⊗N₂) M₃ N₃ ≫ (((π₁ ▷ M₃) ≫ π₁' ≫ a) ⊗ ((π₂ ▷ N₃) ≫ π₂' ≫ a))`
(`tensorμ_natural_left`) `= (τ ▷ _) ≫ tensorμ (M₁⊗M₂) (N₁⊗N₂) M₃ N₃ ≫ ((α ≫ (M₁ ◁ π₁'') ≫ π₁''') ⊗
(α ≫ (N₁ ◁ π₂'') ≫ π₂'''))` (the characterization of `a`, `whiskerRight_π_homAux` with
`π_associatorBimod_hom_hom`). Right side: `(π_L ▷ _) ≫ π' ≫ a ≫ (1 ⊙ x) ≫ x = α ≫ ((M₁ ⊗ N₁) ◁ π_R) ≫ π'' ≫
(1 ⊙ x) ≫ x` (the characterization of `a` at `(M₁⊠N₁, M₂⊠N₂, M₃⊠N₃)`) `= α ≫ ((M₁ ⊗ N₁) ◁ (π_R ≫ x)) ≫ π'' ≫ x`
(`π_hcomp_hom`) `= α ≫ ((M₁ ⊗ N₁) ◁ (tensorμ M₂ N₂ M₃ N₃ ≫ (π₁'' ⊗ π₂''))) ≫ tensorμ M₁ N₁ (M₂⊙M₃) (N₂⊙N₃) ≫
(π₁''' ⊗ π₂''')` `= α ≫ ((M₁ ⊗ N₁) ◁ tensorμ M₂ N₂ M₃ N₃) ≫ tensorμ M₁ N₁ (M₂⊗M₃) (N₂⊗N₃) ≫
(((M₁ ◁ π₁'') ≫ π₁''') ⊗ ((N₁ ◁ π₂'') ≫ π₂'''))` (`tensorμ_natural_right`). The two sides agree by
`tensor_associativity` (identity (ii)) with `(X₁,X₂) = (M₁,N₁)`, `(Y₁,Y₂) = (M₂,N₂)`, `(Z₁,Z₂) = (M₃,N₃)`,
followed by the common `((M₁ ◁ π₁'') ≫ π₁''') ⊗ ((N₁ ◁ π₂'') ≫ π₂''')`: the paper's "this diagram commutes
by assumption". -/
theorem mod_interchange_associator {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Mon C} (M₁ : Bimod A₁ A₂)
    (N₁ : Bimod B₁ B₂) (M₂ : Bimod A₂ A₃) (N₂ : Bimod B₂ B₃) (M₃ : Bimod A₃ A₄) (N₃ : Bimod B₃ B₄) :
    Square.vcomp (Square.hcomp (interchangeGlobularIso M₁ N₁ M₂ N₂).hom (Square.id (externalTensor M₃ N₃)))
        (Square.vcomp (interchangeGlobularIso (M₁.tensorBimod M₂) (N₁.tensorBimod N₂) M₃ N₃).hom
          (Square.tensor (Square.ofHom (_root_.Bimod.associatorBimod M₁ M₂ M₃).hom)
            (Square.ofHom (_root_.Bimod.associatorBimod N₁ N₂ N₃).hom)
            (MonoidalCategory.id_tensorHom_id A₁ B₁) (MonoidalCategory.id_tensorHom_id A₄ B₄))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      Square.vcomp (Square.ofHom (_root_.Bimod.associatorBimod (externalTensor M₁ N₁) (externalTensor M₂ N₂)
          (externalTensor M₃ N₃)).hom)
        (Square.vcomp (Square.hcomp (Square.id (externalTensor M₁ N₁)) (interchangeGlobularIso M₂ N₂ M₃ N₃).hom)
          (interchangeGlobularIso M₁ N₁ (M₂.tensorBimod M₃) (N₂.tensorBimod N₃)).hom
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, Square.ofHom_hom, interchangeGlobularIso_hom_hom]
  erw [Square.π_hcomp_hom_assoc, π_interchangeHom_assoc, Square.π_associatorBimod_hom_hom_assoc]
  refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  simp only [interchangeGlobularIso_hom_hom, Square.id_hom, Square.tensor_hom, Square.ofHom_hom]
  -- the left side (node step 14, "Left side")
  slice_lhs 1 2 => erw [tensorHom_id, ← comp_whiskerRight, π_interchangeHom, comp_whiskerRight]
  slice_lhs 2 3 => erw [tensorμ_natural_left]
  slice_lhs 3 5 => erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Square.π_associatorBimod_hom_hom, Square.π_associatorBimod_hom_hom,
    Square.whiskerRight_π_homAux, Square.whiskerRight_π_homAux]
  conv_lhs => arg 2; arg 2; rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  slice_lhs 1 3 => erw [tensor_associativity]
  -- the right side (node step 14, "Right side")
  slice_rhs 1 2 => erw [Square.whiskerRight_π_homAux]
  slice_rhs 3 4 => erw [Square.π_hcomp_hom]
  simp only [Square.id_hom, interchangeGlobularIso_hom_hom]
  slice_rhs 4 5 => erw [π_interchangeHom]
  slice_rhs 2 3 => erw [id_tensorHom, ← whiskerLeft_comp, π_interchangeHom, whiskerLeft_comp]
  slice_rhs 3 4 => erw [tensorμ_natural_right]
  simp only [Category.assoc]
  try rfl

/-- **(4b)** (node step 15): `(1 ⊙ u) then x then (r ⊗ r) = r`, globular squares
`(M ⊠ N) ⊙ U_{B ⊗ B'} → M ⊠ N`. Proof: `u = 𝟙`, so `1 ⊙ u = 𝟙` (`hcomp_id`); after the projection `π` of the
source, `π ≫ x ≫ (r ⊗ r) = tensorμ M N B B' ≫ (π_M ⊗ π_N) ≫ (r_M ⊗ r_N) = tensorμ M N B B' ≫
(actRight_M ⊗ actRight_N)` (`π_interchangeHom`, `π_rightUnitorBimod_hom_hom`) `= actRight_{M⊠N} = π ≫ r_{M⊠N}`
by the definition of the external right action. -/
theorem mod_interchange_rightUnitor {A B A' B' : Mon C} (M : Bimod A B) (N : Bimod A' B') :
    Square.vcomp (Square.hcomp (Square.id (externalTensor M N)) (unitInterchangeGlobularIso B B').hom)
        (Square.vcomp (interchangeGlobularIso M N (Bimod.regular B) (Bimod.regular B')).hom
          (Square.tensor (Square.ofHom (_root_.Bimod.rightUnitorBimod M).hom)
            (Square.ofHom (_root_.Bimod.rightUnitorBimod N).hom)
            (MonoidalCategory.id_tensorHom_id A A') (MonoidalCategory.id_tensorHom_id B B'))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      Square.ofHom (_root_.Bimod.rightUnitorBimod (externalTensor M N)).hom := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, Square.ofHom_hom, interchangeGlobularIso_hom_hom,
    unitInterchangeGlobularIso_hom]
  rw [Square.π_hcomp_hom_assoc, π_interchangeHom_assoc]
  simp only [Square.id_hom, unitInterchangeSq_hom, Square.tensor_hom, Square.ofHom_hom]
  rw [tensorHom_comp_tensorHom, Square.π_rightUnitorBimod_hom_hom, Square.π_rightUnitorBimod_hom_hom,
    Square.π_rightUnitorBimod_hom_hom]
  show (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight) =
    tensorμ M.X N.X B.X B'.X ≫ (M.actRight ⊗ₘ N.actRight)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- **(4c)** (node step 15): `(u ⊙ 1) then x then (l ⊗ l) = l`, globular squares
`U_{A ⊗ A'} ⊙ (M ⊠ N) → M ⊠ N`: the mirror of (4b) with `π_leftUnitorBimod_hom_hom` and the external left
action `tensorμ A A' M N ≫ (actLeft_M ⊗ actLeft_N)`. -/
theorem mod_interchange_leftUnitor {A B A' B' : Mon C} (M : Bimod A B) (N : Bimod A' B') :
    Square.vcomp (Square.hcomp (unitInterchangeGlobularIso A A').hom (Square.id (externalTensor M N)))
        (Square.vcomp (interchangeGlobularIso (Bimod.regular A) (Bimod.regular A') M N).hom
          (Square.tensor (Square.ofHom (_root_.Bimod.leftUnitorBimod M).hom)
            (Square.ofHom (_root_.Bimod.leftUnitorBimod N).hom)
            (MonoidalCategory.id_tensorHom_id A A') (MonoidalCategory.id_tensorHom_id B B'))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      Square.ofHom (_root_.Bimod.leftUnitorBimod (externalTensor M N)).hom := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, Square.ofHom_hom, interchangeGlobularIso_hom_hom,
    unitInterchangeGlobularIso_hom]
  rw [Square.π_hcomp_hom_assoc, π_interchangeHom_assoc]
  simp only [Square.id_hom, unitInterchangeSq_hom, Square.tensor_hom, Square.ofHom_hom]
  rw [tensorHom_comp_tensorHom, Square.π_leftUnitorBimod_hom_hom, Square.π_leftUnitorBimod_hom_hom,
    Square.π_leftUnitorBimod_hom_hom]
  show (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) =
    tensorμ A.X A'.X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- **(5a)** (node step 16): `x then (x ⊗ 1) then a_⊠ = (a_⊠ ⊙ a_⊠) then x then (1 ⊗ x)`, squares
`((M₁ ⊠ N₁) ⊠ P₁) ⊙ ((M₂ ⊠ N₂) ⊠ P₂) → (M₁ ⊙ M₂) ⊠ ((N₁ ⊙ N₂) ⊠ (P₁ ⊙ P₂))` over `(α_ A₁ B₁ C₁, α_ A₃ B₃ C₃)`.
Proof: after the projection `π` of the source, the left side is `tensorμ (M₁⊗N₁) P₁ (M₂⊗N₂) P₂ ≫
(π_{MN} ⊗ π_P) ≫ (x ⊗ 1) ≫ α = tensorμ (M₁⊗N₁) P₁ (M₂⊗N₂) P₂ ≫ (tensorμ M₁ N₁ M₂ N₂ ▷ (P₁ ⊗ P₂)) ≫
α_{M₁⊗M₂, N₁⊗N₂, P₁⊗P₂} ≫ (π_M ⊗ (π_N ⊗ π_P))` (`π_interchangeHom` twice, `tensorHom_comp_tensorHom`,
`associator_naturality`); the right side is `(α ⊗ α) ≫ π' ≫ x ≫ (1 ⊗ x) = (α ⊗ α) ≫ tensorμ M₁ (N₁⊗P₁) M₂ (N₂⊗P₂)
≫ ((M₁ ⊗ M₂) ◁ tensorμ N₁ P₁ N₂ P₂) ≫ (π_M ⊗ (π_N ⊗ π_P))` (`π_hcomp_hom`, `π_interchangeHom` twice); the two
agree by `associator_monoidal` (identity (iv)) with `(X₁,X₂,X₃) = (M₁,N₁,P₁)`, `(Y₁,Y₂,Y₃) = (M₂,N₂,P₂)`. -/
theorem mod_tensorAssociator_interchange {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Mon C} (M₁ : Bimod A₁ A₂)
    (N₁ : Bimod B₁ B₂) (P₁ : Bimod C₁ C₂) (M₂ : Bimod A₂ A₃) (N₂ : Bimod B₂ B₃) (P₂ : Bimod C₂ C₃) :
    Square.vcomp (Square.vcomp (interchangeGlobularIso (externalTensor M₁ N₁) P₁ (externalTensor M₂ N₂) P₂).hom
          (Square.tensor (interchangeGlobularIso M₁ N₁ M₂ N₂).hom (Square.id (P₁.tensorBimod P₂))
            (MonoidalCategory.id_tensorHom_id (A₁ ⊗ B₁) C₁) (MonoidalCategory.id_tensorHom_id (A₃ ⊗ B₃) C₃))
          (Category.id_comp _) (Category.id_comp _))
        (tensorAssociatorSqIso (M₁.tensorBimod M₂) (N₁.tensorBimod N₂) (P₁.tensorBimod P₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      Square.vcomp (Square.hcomp (tensorAssociatorSqIso M₁ N₁ P₁).hom (tensorAssociatorSqIso M₂ N₂ P₂).hom)
        (Square.vcomp (interchangeGlobularIso M₁ (externalTensor N₁ P₁) M₂ (externalTensor N₂ P₂)).hom
          (Square.tensor (Square.id (M₁.tensorBimod M₂)) (interchangeGlobularIso N₁ P₁ N₂ P₂).hom
            (MonoidalCategory.id_tensorHom_id A₁ (B₁ ⊗ C₁)) (MonoidalCategory.id_tensorHom_id A₃ (B₃ ⊗ C₃)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, interchangeGlobularIso_hom_hom, tensorAssociatorSqIso_hom_hom,
    Category.assoc]
  rw [π_interchangeHom_assoc, Square.π_hcomp_hom_assoc, π_interchangeHom_assoc]
  simp only [Square.tensor_hom, Square.id_hom, interchangeGlobularIso_hom_hom,
    tensorAssociatorSqIso_hom_hom]
  slice_lhs 2 3 => erw [tensorHom_comp_tensorHom, π_interchangeHom, Category.comp_id]
  slice_lhs 2 3 => rw [tensorHom_def, comp_whiskerRight]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← tensorHom_def]
  slice_lhs 3 4 => erw [associator_naturality]
  slice_rhs 3 4 => erw [tensorHom_comp_tensorHom, Category.comp_id, π_interchangeHom]
  conv_rhs => arg 2; arg 2; rw [tensorHom_def', whiskerLeft_comp]
  simp only [Category.assoc]
  slice_rhs 4 5 => rw [← tensorHom_def']
  slice_lhs 1 3 => erw [associator_monoidal]
  simp only [Category.assoc]
  try rfl

/-- **(5b)** (node step 17): with `u = 𝟙`, both sides are the associator of `C` on `A.X ⊗ B.X ⊗ D.X`
(`Mon.associator_hom_hom`). -/
theorem mod_tensorAssociator_unitInterchange (A B D : Mon C) :
    Square.vcomp (Square.vcomp (unitInterchangeGlobularIso (A ⊗ B) D).hom
          (Square.tensor (unitInterchangeGlobularIso A B).hom (Square.id (Bimod.regular D))
            (MonoidalCategory.id_tensorHom_id (A ⊗ B) D) (MonoidalCategory.id_tensorHom_id (A ⊗ B) D))
          (Category.id_comp _) (Category.id_comp _))
        (tensorAssociatorSqIso (Bimod.regular A) (Bimod.regular B) (Bimod.regular D)).hom
        (Category.id_comp _) (Category.id_comp _) =
      Square.vcomp (Square.unit (α_ A B D).hom)
        (Square.vcomp (unitInterchangeGlobularIso A (B ⊗ D)).hom
          (Square.tensor (Square.id (Bimod.regular A)) (unitInterchangeGlobularIso B D).hom
            (MonoidalCategory.id_tensorHom_id A (B ⊗ D)) (MonoidalCategory.id_tensorHom_id A (B ⊗ D)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) := by
  ext
  show (𝟙 ((A.X ⊗ B.X) ⊗ D.X) ≫ (𝟙 (A.X ⊗ B.X) ⊗ₘ 𝟙 D.X)) ≫ (α_ A.X B.X D.X).hom =
    (α_ A.X B.X D.X).hom ≫ 𝟙 (A.X ⊗ (B.X ⊗ D.X)) ≫ (𝟙 A.X ⊗ₘ 𝟙 (B.X ⊗ D.X))
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- **(6a)** (node step 18): `x then (1 ⊗ l_{U_I}) then r_⊠ = r_⊠ ⊙ r_⊠`, squares
`(M ⊠ U_I) ⊙ (N ⊠ U_I) → M ⊙ N` over `(ρ_ A, ρ_ D)`. Proof: after the projection `π` of the source, the left
side is `tensorμ M 𝟙 N 𝟙 ≫ (π_{MN} ⊗ π_{II}) ≫ (1 ⊗ l) ≫ ρ_{M⊙N} = tensorμ M 𝟙 N 𝟙 ≫ (π_{MN} ⊗ (λ_ 𝟙).hom) ≫
ρ_{M⊙N}` (`π_interchangeHom`, `π_leftUnitorBimod_hom_hom`: `π_{II} ≫ l = actLeft_{U_I} = (λ_ 𝟙).hom`)
`= tensorμ M 𝟙 N 𝟙 ≫ ((M ⊗ N) ◁ (λ_ 𝟙).hom) ≫ (ρ_ (M ⊗ N)).hom ≫ π_{MN}` (`rightUnitor_naturality`); the right
side is `((ρ_ M).hom ⊗ (ρ_ N).hom) ≫ π_{MN}` (`π_hcomp_hom`). Equal by `rightUnitor_monoidal` (identity (vi)). -/
theorem mod_tensorRightUnitor_interchange {A B D : Mon C} (M : Bimod A B) (N : Bimod B D) :
    Square.vcomp (Square.vcomp (interchangeGlobularIso M (Bimod.regular (𝟙_ (Mon C))) N
            (Bimod.regular (𝟙_ (Mon C)))).hom
          (Square.tensor (Square.id (M.tensorBimod N))
            (Square.ofHom (_root_.Bimod.leftUnitorBimod (Bimod.regular (𝟙_ (Mon C)))).hom)
            (MonoidalCategory.id_tensorHom_id A (𝟙_ (Mon C))) (MonoidalCategory.id_tensorHom_id D (𝟙_ (Mon C))))
          (Category.id_comp _) (Category.id_comp _))
        (tensorRightUnitorSqIso (M.tensorBimod N)).hom (Category.id_comp _) (Category.id_comp _) =
      Square.hcomp (tensorRightUnitorSqIso M).hom (tensorRightUnitorSqIso N).hom := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, interchangeGlobularIso_hom_hom, tensorRightUnitorSqIso_hom_hom,
    Category.assoc]
  rw [π_interchangeHom_assoc, Square.π_hcomp_hom]
  simp only [Square.tensor_hom, Square.id_hom, Square.ofHom_hom, tensorRightUnitorSqIso_hom_hom]
  slice_lhs 2 3 => erw [tensorHom_comp_tensorHom, Category.comp_id, Square.π_leftUnitorBimod_hom_hom]
  rw [rightUnitor_monoidal]
  simp only [Category.assoc]
  show tensorμ M.X (𝟙_ C) N.X (𝟙_ C) ≫
      (coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) ⊗ₘ
        (λ_ (𝟙_ C)).hom) ≫ (ρ_ (M.tensorBimod N).X).hom =
    tensorμ M.X (𝟙_ C) N.X (𝟙_ C) ≫ ((M.X ⊗ N.X) ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (M.X ⊗ N.X)).hom ≫
      coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft))
  rw [tensorHom_def', Category.assoc]
  erw [rightUnitor_naturality]

/-- **(6b)** (node step 19): `u then r_⊠ = U_{ρ_A}`; with `u = 𝟙` both sides have underlying
`(ρ_ A.X).hom` (`Mon.rightUnitor_hom_hom`). -/
theorem mod_tensorRightUnitor_unitInterchange (A : Mon C) :
    Square.vcomp (unitInterchangeGlobularIso A (𝟙_ (Mon C))).hom
        (tensorRightUnitorSqIso (Bimod.regular A)).hom (Category.id_comp _) (Category.id_comp _) =
      Square.unit (ρ_ A).hom := by
  ext
  show 𝟙 (A.X ⊗ 𝟙_ C) ≫ (ρ_ A.X).hom = (ρ_ A.X).hom
  rw [Category.id_comp]

/-- **(6c)** (node step 18): `x then (l_{U_I} ⊗ 1) then l_⊠ = l_⊠ ⊙ l_⊠`, squares
`(U_I ⊠ M) ⊙ (U_I ⊠ N) → M ⊙ N` over `(λ_ A, λ_ D)`: the mirror of (6a) with `leftUnitor_naturality` and
`leftUnitor_monoidal` (identity (v)). -/
theorem mod_tensorLeftUnitor_interchange {A B D : Mon C} (M : Bimod A B) (N : Bimod B D) :
    Square.vcomp (Square.vcomp (interchangeGlobularIso (Bimod.regular (𝟙_ (Mon C))) M
            (Bimod.regular (𝟙_ (Mon C))) N).hom
          (Square.tensor (Square.ofHom (_root_.Bimod.leftUnitorBimod (Bimod.regular (𝟙_ (Mon C)))).hom)
            (Square.id (M.tensorBimod N))
            (MonoidalCategory.id_tensorHom_id (𝟙_ (Mon C)) A) (MonoidalCategory.id_tensorHom_id (𝟙_ (Mon C)) D))
          (Category.id_comp _) (Category.id_comp _))
        (tensorLeftUnitorSqIso (M.tensorBimod N)).hom (Category.id_comp _) (Category.id_comp _) =
      Square.hcomp (tensorLeftUnitorSqIso M).hom (tensorLeftUnitorSqIso N).hom := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, interchangeGlobularIso_hom_hom, tensorLeftUnitorSqIso_hom_hom,
    Category.assoc]
  rw [π_interchangeHom_assoc, Square.π_hcomp_hom]
  simp only [Square.tensor_hom, Square.id_hom, Square.ofHom_hom, tensorLeftUnitorSqIso_hom_hom]
  slice_lhs 2 3 => erw [tensorHom_comp_tensorHom, Category.comp_id, Square.π_leftUnitorBimod_hom_hom]
  rw [leftUnitor_monoidal]
  simp only [Category.assoc]
  show tensorμ (𝟙_ C) M.X (𝟙_ C) N.X ≫
      ((λ_ (𝟙_ C)).hom ⊗ₘ
        coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft))) ≫
      (λ_ (M.tensorBimod N).X).hom =
    tensorμ (𝟙_ C) M.X (𝟙_ C) N.X ≫ ((λ_ (𝟙_ C)).hom ▷ (M.X ⊗ N.X)) ≫ (λ_ (M.X ⊗ N.X)).hom ≫
      coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft))
  rw [tensorHom_def, Category.assoc]
  erw [leftUnitor_naturality]

/-- **(6d)** (node step 19): `u then l_⊠ = U_{λ_A}`; both sides have underlying `(λ_ A.X).hom`. -/
theorem mod_tensorLeftUnitor_unitInterchange (A : Mon C) :
    Square.vcomp (unitInterchangeGlobularIso (𝟙_ (Mon C)) A).hom
        (tensorLeftUnitorSqIso (Bimod.regular A)).hom (Category.id_comp _) (Category.id_comp _) =
      Square.unit (λ_ A).hom := by
  ext
  show 𝟙 (𝟙_ C ⊗ A.X) ≫ (λ_ A.X).hom = (λ_ A.X).hom
  rw [Category.id_comp]

end Axioms

section SymmetricAxioms

variable [SymmetricCategory C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- `s_⊠` is natural in all squares (node step 20): `braiding_naturality` of `C`. -/
theorem mod_tensorBraiding_naturality {A B A' B' A₁ B₁ A₁' B₁' : Mon C} {f : A ⟶ A₁} {g : B ⟶ B₁}
    {f' : A' ⟶ A₁'} {g' : B' ⟶ B₁'} {M : Bimod A B} {M₁ : Bimod A₁ B₁} {N : Bimod A' B'}
    {N₁ : Bimod A₁' B₁'} (α : Square f g M M₁) (β : Square f' g' N N₁)
    {h : A ⊗ A' ⟶ A₁' ⊗ A₁} {k : B ⊗ B' ⟶ B₁' ⊗ B₁}
    (w₁ : (f ⊗ₘ f') ≫ (β_ A₁ A₁').hom = h) (w₂ : (g ⊗ₘ g') ≫ (β_ B₁ B₁').hom = k)
    (w₁' : (β_ A A').hom ≫ (f' ⊗ₘ f) = h) (w₂' : (β_ B B').hom ≫ (g' ⊗ₘ g) = k) :
    Square.vcomp (Square.tensor α β rfl rfl) (tensorBraidingSqIso M₁ N₁).hom w₁ w₂ =
      Square.vcomp (tensorBraidingSqIso M N).hom (Square.tensor β α rfl rfl) w₁' w₂' := by
  ext
  exact BraidedCategory.braiding_naturality α.hom β.hom

/-- The first hexagon of `D₁` (node step 20): `hexagon_forward` of `C`. -/
theorem mod_tensor_hexagon_forward {A A' B B' D D' : Mon C} (M : Bimod A A') (N : Bimod B B')
    (P : Bimod D D') {h : (A ⊗ B) ⊗ D ⟶ B ⊗ (D ⊗ A)} {k : (A' ⊗ B') ⊗ D' ⟶ B' ⊗ (D' ⊗ A')}
    (w₁ : ((α_ A B D).hom ≫ (β_ A (B ⊗ D)).hom) ≫ (α_ B D A).hom = h)
    (w₂ : ((α_ A' B' D').hom ≫ (β_ A' (B' ⊗ D')).hom) ≫ (α_ B' D' A').hom = k)
    (w₁' : (((β_ A B).hom ⊗ₘ 𝟙 D) ≫ (α_ B A D).hom) ≫ (𝟙 B ⊗ₘ (β_ A D).hom) = h)
    (w₂' : (((β_ A' B').hom ⊗ₘ 𝟙 D') ≫ (α_ B' A' D').hom) ≫ (𝟙 B' ⊗ₘ (β_ A' D').hom) = k) :
    Square.vcomp (Square.vcomp (tensorAssociatorSqIso M N P).hom
        (tensorBraidingSqIso M (externalTensor N P)).hom rfl rfl) (tensorAssociatorSqIso N P M).hom w₁ w₂ =
      Square.vcomp (Square.vcomp (Square.tensor (tensorBraidingSqIso M N).hom (Square.id P) rfl rfl)
          (tensorAssociatorSqIso N M P).hom rfl rfl)
        (Square.tensor (Square.id N) (tensorBraidingSqIso M P).hom rfl rfl) w₁' w₂' := by
  ext
  show ((α_ M.X N.X P.X).hom ≫ (β_ M.X (N.X ⊗ P.X)).hom) ≫ (α_ N.X P.X M.X).hom =
    (((β_ M.X N.X).hom ⊗ₘ 𝟙 P.X) ≫ (α_ N.X M.X P.X).hom) ≫ (𝟙 N.X ⊗ₘ (β_ M.X P.X).hom)
  rw [tensorHom_id, id_tensorHom, Category.assoc, Category.assoc]
  exact BraidedCategory.hexagon_forward _ _ _

/-- The second hexagon of `D₁` (node step 20): `hexagon_reverse` of `C`. -/
theorem mod_tensor_hexagon_reverse {A A' B B' D D' : Mon C} (M : Bimod A A') (N : Bimod B B')
    (P : Bimod D D') {h : A ⊗ (B ⊗ D) ⟶ (D ⊗ A) ⊗ B} {k : A' ⊗ (B' ⊗ D') ⟶ (D' ⊗ A') ⊗ B'}
    (w₁ : ((α_ A B D).inv ≫ (β_ (A ⊗ B) D).hom) ≫ (α_ D A B).inv = h)
    (w₂ : ((α_ A' B' D').inv ≫ (β_ (A' ⊗ B') D').hom) ≫ (α_ D' A' B').inv = k)
    (w₁' : ((𝟙 A ⊗ₘ (β_ B D).hom) ≫ (α_ A D B).inv) ≫ ((β_ A D).hom ⊗ₘ 𝟙 B) = h)
    (w₂' : ((𝟙 A' ⊗ₘ (β_ B' D').hom) ≫ (α_ A' D' B').inv) ≫ ((β_ A' D').hom ⊗ₘ 𝟙 B') = k) :
    Square.vcomp (Square.vcomp (tensorAssociatorSqIso M N P).inv
        (tensorBraidingSqIso (externalTensor M N) P).hom rfl rfl) (tensorAssociatorSqIso P M N).inv w₁ w₂ =
      Square.vcomp (Square.vcomp (Square.tensor (Square.id M) (tensorBraidingSqIso N P).hom rfl rfl)
          (tensorAssociatorSqIso M P N).inv rfl rfl)
        (Square.tensor (tensorBraidingSqIso M P).hom (Square.id N) rfl rfl) w₁' w₂' := by
  ext
  show ((α_ M.X N.X P.X).inv ≫ (β_ (M.X ⊗ N.X) P.X).hom) ≫ (α_ P.X M.X N.X).inv =
    ((𝟙 M.X ⊗ₘ (β_ N.X P.X).hom) ≫ (α_ M.X P.X N.X).inv) ≫ ((β_ M.X P.X).hom ⊗ₘ 𝟙 N.X)
  rw [tensorHom_id, id_tensorHom, Category.assoc, Category.assoc]
  exact BraidedCategory.hexagon_reverse _ _ _

/-- `D₁` is symmetric (node step 20): `SymmetricCategory.symmetry` of `C`. -/
theorem mod_tensor_symmetry {A B A' B' : Mon C} (M : Bimod A B) (N : Bimod A' B') :
    Square.vcomp (tensorBraidingSqIso M N).hom (tensorBraidingSqIso N M).hom
        (SymmetricCategory.symmetry A A') (SymmetricCategory.symmetry B B') =
      Square.id (externalTensor M N) := by
  ext
  show (β_ M.X N.X).hom ≫ (β_ N.X M.X).hom = 𝟙 (M.X ⊗ N.X)
  exact SymmetricCategory.symmetry _ _

/-- **(9a)** (node step 21): `x then s_{M₁⊙M₂, N₁⊙N₂} = (s_{M₁,N₁} ⊙ s_{M₂,N₂}) then x`, globular squares
`(M₁ ⊠ N₁) ⊙ (M₂ ⊠ N₂) → (N₁ ⊙ N₂) ⊠ (M₁ ⊙ M₂)`. Proof: after `π_L`, the left side is `τ ≫ (π₁ ⊗ π₂) ≫
β_{Q₁,Q₂} = τ ≫ β_{M₁⊗M₂, N₁⊗N₂} ≫ (π₂ ⊗ π₁)` (`π_interchangeHom`, `braiding_naturality`); the right side is
`(β_{M₁,N₁} ⊗ β_{M₂,N₂}) ≫ π_L' ≫ x' = (β_{M₁,N₁} ⊗ β_{M₂,N₂}) ≫ tensorμ N₁ M₁ N₂ M₂ ≫ (π₂ ⊗ π₁)` (`π_hcomp_hom`,
`π_interchangeHom` for `(N₁ ⊠ M₁) ⊙ (N₂ ⊠ M₂)`). Equal by `Cattrace.tensorμ_braiding` with
`(X₁,X₂,Y₁,Y₂) = (M₁,N₁,M₂,N₂)` — the second and last use of the symmetry of `C`. -/
theorem mod_tensorBraiding_interchange {A₁ A₂ A₃ B₁ B₂ B₃ : Mon C} (M₁ : Bimod A₁ A₂) (N₁ : Bimod B₁ B₂)
    (M₂ : Bimod A₂ A₃) (N₂ : Bimod B₂ B₃) :
    Square.vcomp (interchangeGlobularIso M₁ N₁ M₂ N₂).hom
        (tensorBraidingSqIso (M₁.tensorBimod M₂) (N₁.tensorBimod N₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      Square.vcomp (Square.hcomp (tensorBraidingSqIso M₁ N₁).hom (tensorBraidingSqIso M₂ N₂).hom)
        (interchangeGlobularIso N₁ M₁ N₂ M₂).hom (Category.comp_id _) (Category.comp_id _) := by
  ext
  apply coequalizer.hom_ext
  simp only [Square.vcomp_hom, interchangeGlobularIso_hom_hom, tensorBraidingSqIso_hom_hom]
  rw [π_interchangeHom_assoc]
  erw [BraidedCategory.braiding_naturality]
  rw [Square.π_hcomp_hom_assoc]
  simp only [tensorBraidingSqIso_hom_hom]
  rw [π_interchangeHom, ← Category.assoc, tensorμ_braiding, Category.assoc]

/-- **(9b)** (node step 21): `u then s_{U_A,U_B} = U_{β_{A,B}} then u`; with `u = 𝟙` both sides have
underlying `(β_ A.X B.X).hom` (`Mon.braiding_hom_hom`). -/
theorem mod_tensorBraiding_unitInterchange (A B : Mon C) :
    Square.vcomp (unitInterchangeGlobularIso A B).hom
        (tensorBraidingSqIso (Bimod.regular A) (Bimod.regular B)).hom
        (Category.id_comp _) (Category.id_comp _) =
      Square.vcomp (Square.unit (β_ A B).hom) (unitInterchangeGlobularIso B A).hom
        (Category.comp_id _) (Category.comp_id _) := by
  ext
  show 𝟙 (A.X ⊗ B.X) ≫ (β_ A.X B.X).hom = (β_ A.X B.X).hom ≫ 𝟙 (B.X ⊗ A.X)
  rw [Category.id_comp, Category.comp_id]

end SymmetricAxioms

/-! ## F. The instances -/

section Instances

variable [SymmetricCategory C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **`Mod(C)` is a monoidal double category** (Shulman Example 2.10; node
`lem_mod_double_category_symmetric_monoidal`, items (1)-(6)), for `C` braided monoidal with coequalizers
preserved by `⊗` in each variable: `⊗` on 1-cells is the external tensor `⊠`, on squares the tensor of
the underlying maps, the constraints of `D₁` are those of `C` as squares over those of `Mon C`, the
interchange `x` is the isomorphism of coequalizers `interchangeGlobularIso`, `u` the identity. Every
axiom is one of the named theorems `mod_*` above (AGENTS.md §5). Stated under `SymmetricCategory C`,
as the symmetric instance below needs it; only the braiding of `C` is used here. -/
noncomputable instance modDoubleCategoryMonoidal : MonoidalDoubleCategory (Mon C) where
  tensorHor M N := ModHor.of (externalTensor M.toBimod N.toBimod)
  tensorSq α β := fun {_h _k} hf hg => Square.tensor α β hf hg
  tensorSq_id M N := Square.tensor_id M.toBimod N.toBimod
  tensorSq_vcomp α α' β β' hf hg hf' hg' := fun {_h _k} w₁ w₂ w₁' w₂' =>
    Square.tensor_vcomp α α' β β' hf hg hf' hg' w₁ w₂ w₁' w₂'
  tensorAssociator M N P := tensorAssociatorSqIso M.toBimod N.toBimod P.toBimod
  tensorLeftUnitor M := tensorLeftUnitorSqIso M.toBimod
  tensorRightUnitor M := tensorRightUnitorSqIso M.toBimod
  tensorAssociator_naturality α β γ := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensorAssociator_naturality α β γ w₁ w₂ w₁' w₂'
  tensorLeftUnitor_naturality α := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensorLeftUnitor_naturality α w₁ w₂ w₁' w₂'
  tensorRightUnitor_naturality α := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensorRightUnitor_naturality α w₁ w₂ w₁' w₂'
  tensor_pentagon M N P Q := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensor_pentagon M.toBimod N.toBimod P.toBimod Q.toBimod w₁ w₂ w₁' w₂'
  tensor_triangle M N := fun {_h _k} w₁ w₂ w₁' w₂' => mod_tensor_triangle M.toBimod N.toBimod w₁ w₂ w₁' w₂'
  interchange M₁ N₁ M₂ N₂ := interchangeGlobularIso M₁.toBimod N₁.toBimod M₂.toBimod N₂.toBimod
  unitInterchange A B := unitInterchangeGlobularIso A B
  interchange_naturality α₁ α₂ β₁ β₂ := mod_interchange_naturality α₁ α₂ β₁ β₂
  unitInterchange_naturality f g := mod_unitInterchange_naturality f g
  interchange_associator M₁ N₁ M₂ N₂ M₃ N₃ :=
    mod_interchange_associator M₁.toBimod N₁.toBimod M₂.toBimod N₂.toBimod M₃.toBimod N₃.toBimod
  interchange_rightUnitor M N := mod_interchange_rightUnitor M.toBimod N.toBimod
  interchange_leftUnitor M N := mod_interchange_leftUnitor M.toBimod N.toBimod
  tensorAssociator_interchange M₁ N₁ P₁ M₂ N₂ P₂ :=
    mod_tensorAssociator_interchange M₁.toBimod N₁.toBimod P₁.toBimod M₂.toBimod N₂.toBimod P₂.toBimod
  tensorAssociator_unitInterchange A B D := mod_tensorAssociator_unitInterchange A B D
  tensorRightUnitor_interchange M N := mod_tensorRightUnitor_interchange M.toBimod N.toBimod
  tensorRightUnitor_unitInterchange A := mod_tensorRightUnitor_unitInterchange A
  tensorLeftUnitor_interchange M N := mod_tensorLeftUnitor_interchange M.toBimod N.toBimod
  tensorLeftUnitor_unitInterchange A := mod_tensorLeftUnitor_unitInterchange A

/-- **`Mod(C)` is a symmetric monoidal double category** (Shulman Example 2.10; node
`lem_mod_double_category_symmetric_monoidal`, items (7)-(10)), for `C` symmetric monoidal with
coequalizers preserved by `⊗` in each variable: the braiding of `D₁` is the braiding of `C` as a square
over the braiding of `Mon C` (`tensorBraidingSqIso`, equivariant by `tensorμ_braiding`), and (9a) is
`tensorμ_braiding` again. For `C = ModuleCat k` this is `Morita k` with `⊗_k`
(`thm_morita_symmetric_monoidal`). -/
noncomputable instance modDoubleCategorySymmetricMonoidal : SymmetricMonoidalDoubleCategory (Mon C) where
  tensorBraiding M N := tensorBraidingSqIso M.toBimod N.toBimod
  tensorBraiding_naturality α β := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensorBraiding_naturality α β w₁ w₂ w₁' w₂'
  tensor_hexagon_forward M N P := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensor_hexagon_forward M.toBimod N.toBimod P.toBimod w₁ w₂ w₁' w₂'
  tensor_hexagon_reverse M N P := fun {_h _k} w₁ w₂ w₁' w₂' =>
    mod_tensor_hexagon_reverse M.toBimod N.toBimod P.toBimod w₁ w₂ w₁' w₂'
  tensor_symmetry M N := mod_tensor_symmetry M.toBimod N.toBimod
  tensorBraiding_interchange M₁ N₁ M₂ N₂ :=
    mod_tensorBraiding_interchange M₁.toBimod N₁.toBimod M₂.toBimod N₂.toBimod
  tensorBraiding_unitInterchange A B := mod_tensorBraiding_unitInterchange A B

end Instances

end Cattrace.Bimod
