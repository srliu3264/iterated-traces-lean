import Cattrace.Bicategory.Bimod.ModAlgDoubleCategory
import Cattrace.Bicategory.Bimod.ModSymmetricMonoidal
import Cattrace.Bicategory.Bimod.Restrict
import Cattrace.Bicategory.Bimod.InverseMonoidal

/-!
# `Mod_alg(k)` is a symmetric monoidal double category

DAG node `lem_mod_alg_double_category_symmetric_monoidal`. Source: Shulman, *Constructing symmetric monoidal
bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Example 2.10
(line 473: `Mod` is symmetric monoidal under the tensor product of rings and bimodules), Definition 2.9 unpacked in
items (1)-(10), lines 357-498; the re-indexing to `k`-algebras and the restriction along the constraints of `G` are
this project's (the node, "by agent"; `lem_mon_module_equivalence_algebra_monoidal`).

Let `k` be a commutative ring and `G = inverse : AlgCat k ⥤ Mon (ModuleCat k)`. The double category `Mod_alg(k)` on
`D₀ = AlgCat k` (`Cattrace.Bimod.modAlgDoubleCategory`, node `def_mod_alg_double_category`: `Hor A B = Bimod (G A) (G B)`,
`Sq f g M N = Square (G f) (G g) M N`, `⊙ = tensorBimod`, all by `rfl`) is made symmetric monoidal over Mathlib's
symmetric monoidal structure of `AlgCat k` (`⊗_k`, unit `k`, `Algebra.TensorProduct.assoc/lid/rid/comm`):
* on horizontal 1-cells `M : A ⇸ B`, `N : C ⇸ D` the **external tensor product restricted along `μ⁻¹`**,
  `modAlgTensorBimod M N = restrict μ⁻¹_{A,C} μ⁻¹_{B,D} (M ⊠ N)` (`def_bimod_external_tensor`, `def_bimod_restrict`),
  where `μ_{A,C} : G A ⊗ G C ≅ G (A ⊗ C)` is the monoidal constraint of `G` (`inverseμIso`, identity underlying linear
  map): the `k`-module `M ⊗_k N` with `(a ⊗ c) (m ⊗ n) (b ⊗ d) = (a m b) ⊗ (c n d)`;
* on squares `α ⊗ β = α.hom ⊗ₘ β.hom` (`Square.tensor` of `Mod(ModuleCat k)` re-indexed by `Square.restrict`, the boundary
  witness being the naturality of `μ⁻¹`, `μinv_natural`);
* the constraint squares `a_⊗`, `l_⊗`, `r_⊗`, `s_⊗` of `D₁` have the underlying maps of `Mod(ModuleCat k)`'s
  (`α_ M.X N.X P.X`, `λ_ M.X`, `ρ_ M.X`, `β_ M.X N.X`), now over `G` of the constraints of `AlgCat k`; their
  equivariance is `Mod`'s (`externalTensor_associator_actLeft`, …) once the identity whiskers of `μ⁻¹` are removed and
  the underlying maps of `G (α_ A C E).hom`, … are read (`inverse_map_associator_hom_hom`, …);
* the unit interchange `u : U_{A ⊗ B} ≅ U_A ⊗ U_B` is the identity of `A ⊗_k B` (`inverse_tensorObj_mul`: the
  multiplication of `G (A ⊗ B)` is that of `G A ⊗ G B`), the interchange `x` is `restrictTensorBimodIso` followed by
  `Mod`'s `interchangeBimodIso` under the restriction functor (`restrict_tensorBimod` of `def_bimod_restrict`);
* every axiom is a named theorem `modAlg_*` below in the exact shape of the class field (`Cattrace.MonoidalDoubleCategory`,
  `Cattrace.SymmetricMonoidalDoubleCategory`): the eleven coherence axioms and the five unit-interchange axioms are
  equations of underlying linear maps (`Square.ext` and Mathlib's coherence of `ModuleCat k`, as the `mod_*` theorems of
  `Cattrace.Bicategory.Bimod.ModSymmetricMonoidal`); the eight axioms of the interchange `x` are coequalizer computations
  on the restricted coequalizers (section `InterchangeAxioms`).

Conventions: those of `ModDoubleCategory.lean`, `ModAlgDoubleCategory.lean` and `ModSymmetricMonoidal.lean` (diagrammatic
order, `vcomp α β _ _` "`α` then `β`"); `Hor`, `Sq`, `vcomp`, `hcompSq`, `idSq`, `unit`, `unitSq`, `gcomp` are those of
`modAlgDoubleCategory`, with G4's `rfl` lemmas `ModAlg.*_def` and `ModAlg.idSq_eq`, `ModAlg.associator_hom_eq`, …
The `rfl` lemmas of this module are in the namespace `Cattrace.Bimod.ModAlg` too.
-/

universe u

open CategoryTheory MonoidalCategory Limits MonObj
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)

namespace Cattrace.Bimod

open Cattrace.DoubleCategory DoubleCategoryStruct

noncomputable section

variable {k : Type u} [CommRing k]

attribute [local implicit_reducible] _root_.Bimod.regular

/-! ## §1 The inverse constraint `μ⁻¹` of `G` -/

/-- `μ⁻¹_{A,B} : G (A ⊗ B) ⟶ G A ⊗ G B`, the inverse of the monoidal constraint of `G = inverse`
(`lem_mon_module_equivalence_algebra_monoidal`, `inverseμIso`); its underlying linear map is the identity of `A ⊗_k B`. -/
abbrev μinv (A B : AlgCat.{u} k) : inverse.obj (A ⊗ B) ⟶ inverse.obj A ⊗ inverse.obj B :=
  (inverseμIso A B).inv

/-- The underlying linear map of `μ⁻¹_{A,B}` is the identity. -/
@[simp] theorem μinv_hom (A B : AlgCat.{u} k) :
    (μinv A B).hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

/-- Naturality of `μ⁻¹`: `μ⁻¹_{A,C} ≫ (G f ⊗ G f') = G (f ⊗ f') ≫ μ⁻¹_{A',C'}` (an equation of monoid homomorphisms,
checked on the underlying linear maps, where both sides are `G f ⊗ G f'` by `inverse_map_tensorHom_hom`). The boundary
witness of every restricted tensor of squares (`Square.restrict`). -/
theorem μinv_natural {A A' C C' : AlgCat.{u} k} (f : A ⟶ A') (f' : C ⟶ C') :
    μinv A C ≫ (inverse.map f ⊗ₘ inverse.map f') = inverse.map (f ⊗ₘ f') ≫ μinv A' C' :=
  Mon.Hom.ext' (by
    rw [Mon.comp_hom', Mon.comp_hom', μinv_hom, μinv_hom]
    erw [Category.id_comp])

/-! ## §2 The data: the restricted external tensor on 1-cells and on squares -/

section Data

variable {A B C D : AlgCat.{u} k}

/-- The tensor `M ⊗ N : A ⊗ C ⇸ B ⊗ D` of `Mod_alg(k)` on horizontal 1-cells (node step 1): the external tensor
`M ⊠ N : Bimod (G A ⊗ G C) (G B ⊗ G D)` restricted along `μ⁻¹_{A,C}`, `μ⁻¹_{B,D}` to a bimodule over `G (A ⊗ C)`,
`G (B ⊗ D)`. Its underlying module is `M.X ⊗ N.X`, its actions those of `M ⊠ N` after the identity whiskers of `μ⁻¹`
(`modAlgTensorBimod_actLeft`, `modAlgTensorBimod_actRight`). -/
abbrev modAlgTensorBimod (M : Bimod (inverse.obj A) (inverse.obj B)) (N : Bimod (inverse.obj C) (inverse.obj D)) :
    Bimod (inverse.obj (A ⊗ C)) (inverse.obj (B ⊗ D)) :=
  Cattrace.Bimod.restrict (μinv A C) (μinv B D) (externalTensor M N)

/-- The left action of `M ⊗ N` is that of `M ⊠ N` (the restriction along `μ⁻¹` composes it with an identity). -/
theorem modAlgTensorBimod_actLeft (M : Bimod (inverse.obj A) (inverse.obj B))
    (N : Bimod (inverse.obj C) (inverse.obj D)) :
    (modAlgTensorBimod M N).actLeft =
      tensorμ (inverse.obj A).X (inverse.obj C).X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) := by
  show 𝟙 ((inverse.obj A).X ⊗ (inverse.obj C).X) ▷ (M.X ⊗ N.X) ≫
      tensorμ (inverse.obj A).X (inverse.obj C).X M.X N.X ≫ (M.actLeft ⊗ₘ N.actLeft) = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The right action of `M ⊗ N` is that of `M ⊠ N`. -/
theorem modAlgTensorBimod_actRight (M : Bimod (inverse.obj A) (inverse.obj B))
    (N : Bimod (inverse.obj C) (inverse.obj D)) :
    (modAlgTensorBimod M N).actRight =
      tensorμ M.X N.X (inverse.obj B).X (inverse.obj D).X ≫ (M.actRight ⊗ₘ N.actRight) := by
  show (M.X ⊗ N.X) ◁ 𝟙 ((inverse.obj B).X ⊗ (inverse.obj D).X) ≫
      tensorμ M.X N.X (inverse.obj B).X (inverse.obj D).X ≫ (M.actRight ⊗ₘ N.actRight) = _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The tensor `M ⊗ N : A ⊗ C ⇸ B ⊗ D` of horizontal 1-cells of `Mod_alg(k)` (the field `tensorHor`): the restricted external
tensor `modAlgTensorBimod` behind the synonym `ModHor`. -/
abbrev modAlgTensorHor (M : Hor A B) (N : Hor C D) : Hor (A ⊗ C) (B ⊗ D) :=
  ModHor.of (modAlgTensorBimod (ModHor.toBimod M) (ModHor.toBimod N))

variable {A' B' C' D' : AlgCat.{u} k}

/-- The tensor `α ⊗ β : M ⊗ N → M' ⊗ N'` of squares of `Mod_alg(k)` (node step 1): `α : M → M'` over `(f, g)` and
`β : N → N'` over `(f', g')` give `Square.tensor α β : M ⊠ N → M' ⊠ N'` over `(G f ⊗ G f', G g ⊗ G g')` in `Mod(ModuleCat k)`,
re-indexed by `Square.restrict` to the restricted bimodules over `(G h, G k)` for any presentation `f ⊗ₘ f' = h`,
`g ⊗ₘ g' = k` of the boundary (the shape of `MonoidalDoubleCategory.tensorSq`); the boundary witnesses are the naturality
of `μ⁻¹`. Its underlying map is `α.hom ⊗ₘ β.hom` (`modAlgTensorSq_hom`). -/
def modAlgTensorSq {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} (α : Sq f g M M') (β : Sq f' g' N N')
    {h : A ⊗ C ⟶ A' ⊗ C'} {l : B ⊗ D ⟶ B' ⊗ D'} (hf : f ⊗ₘ f' = h) (hg : g ⊗ₘ g' = l) :
    Sq h l (modAlgTensorHor M N) (modAlgTensorHor M' N') :=
  Square.restrict (Square.tensor (M := ModHor.toBimod M) (N := ModHor.toBimod N) (M₁ := ModHor.toBimod M')
      (N₁ := ModHor.toBimod N') α β rfl rfl)
    (by subst hf; exact μinv_natural f f') (by subst hg; exact μinv_natural g g')

@[simp] theorem modAlgTensorSq_hom {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} (α : Sq f g M M') (β : Sq f' g' N N')
    {h : A ⊗ C ⟶ A' ⊗ C'} {l : B ⊗ D ⟶ B' ⊗ D'} (hf : f ⊗ₘ f' = h) (hg : g ⊗ₘ g' = l) :
    (modAlgTensorSq α β hf hg).hom = α.hom ⊗ₘ β.hom := rfl

end Data

/-! ## §3 Invertible squares and globular isomorphisms of `Mod_alg(k)` from isomorphisms of modules -/

section Isos

variable {A B A' B' : AlgCat.{u} k} {M : Bimod (inverse.obj A) (inverse.obj B)}
  {N : Bimod (inverse.obj A') (inverse.obj B')}

/-- An invertible square of `Mod_alg(k)` (`Cattrace.DoubleCategory.SqIso` over `e : A ≅ A'`, `e' : B ≅ B'` in `AlgCat k`)
from an isomorphism `φ : M.X ≅ N.X` of `k`-modules equivariant along `G e.hom`, `G e'.hom` in the forward direction (the
analogue of `Square.sqIsoOfIso` of `Mod(ModuleCat k)`): the inverse square is `φ.inv`, equivariant along `G e.inv`,
`G e'.inv` by `Square.inv_left_act`/`inv_right_act` for the isomorphism `G.mapIso e` of `Mon (ModuleCat k)`; the inverse
laws are those of `φ` on the underlying maps (`Square.ext`), the identity square of `Mod_alg(k)` being `Square.id` by
`ModAlg.idSq_eq`. -/
noncomputable def modAlgSqIsoOfIso (e : A ≅ A') (e' : B ≅ B') (φ : M.X ≅ N.X)
    (hl : M.actLeft ≫ φ.hom = ((inverse.map e.hom).hom ⊗ₘ φ.hom) ≫ N.actLeft)
    (hr : M.actRight ≫ φ.hom = (φ.hom ⊗ₘ (inverse.map e'.hom).hom) ≫ N.actRight) :
    SqIso (D₀ := AlgCat.{u} k) e e' (ModHor.of M) (ModHor.of N) where
  hom := ⟨φ.hom, hl, hr⟩
  inv := ⟨φ.inv, Square.inv_left_act (e := inverse.mapIso e) φ hl,
    Square.inv_right_act (e' := inverse.mapIso e') φ hr⟩
  hom_inv_id := by
    erw [ModAlg.idSq_eq]
    refine Square.ext ?_
    show φ.hom ≫ φ.inv = 𝟙 M.X
    exact φ.hom_inv_id
  inv_hom_id := by
    erw [ModAlg.idSq_eq]
    refine Square.ext ?_
    show φ.inv ≫ φ.hom = 𝟙 N.X
    exact φ.inv_hom_id

@[simp] theorem modAlgSqIsoOfIso_hom_hom (e : A ≅ A') (e' : B ≅ B') (φ : M.X ≅ N.X) (hl) (hr) :
    (modAlgSqIsoOfIso e e' φ hl hr).hom.hom = φ.hom := rfl

@[simp] theorem modAlgSqIsoOfIso_inv_hom (e : A ≅ A') (e' : B ≅ B') (φ : M.X ≅ N.X) (hl) (hr) :
    (modAlgSqIsoOfIso e e' φ hl hr).inv.hom = φ.inv := rfl

/-- A globular isomorphism of `Mod_alg(k)` from an isomorphism of bimodules over `(G A, G B)` (`Square.ofHom` on both
squares, as `globularIsoOfIso` of `Mod(ModuleCat k)`; the identity square is `Square.id` by `ModAlg.idSq_eq`). -/
noncomputable def modAlgGlobularIsoOfIso {M N : Bimod (inverse.obj A) (inverse.obj B)} (e : M ≅ N) :
    GlobularIso (D₀ := AlgCat.{u} k) (ModHor.of M) (ModHor.of N) where
  hom := Square.ofHom e.hom
  inv := Square.ofHom e.inv
  hom_inv_id := by
    erw [ModAlg.idSq_eq]
    show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
    rw [← Square.ofHom_comp, Iso.hom_inv_id, Square.ofHom_id]
  inv_hom_id := by
    erw [ModAlg.idSq_eq]
    show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
    rw [← Square.ofHom_comp, Iso.inv_hom_id, Square.ofHom_id]

@[simp] theorem modAlgGlobularIsoOfIso_hom {M N : Bimod (inverse.obj A) (inverse.obj B)} (e : M ≅ N) :
    (modAlgGlobularIsoOfIso e).hom = Square.ofHom e.hom := rfl

@[simp] theorem modAlgGlobularIsoOfIso_inv {M N : Bimod (inverse.obj A) (inverse.obj B)} (e : M ≅ N) :
    (modAlgGlobularIsoOfIso e).inv = Square.ofHom e.inv := rfl

end Isos

/-! ## §4 The constraint squares of `D₁`: associator, unitors, braiding (node step 3) -/

section Constraints

variable {A B C D E F : AlgCat.{u} k}

/-- Left equivariance of `α_ M.X N.X P.X` as a square `(M ⊗ N) ⊗ P → M ⊗ (N ⊗ P)` of `Mod_alg(k)` over `G (α_ A C E)`:
after the identity whiskers of `μ⁻¹` are removed (`modAlgTensorBimod_actLeft`) and the underlying map of `G (α_ A C E).hom`
is read (`inverse_map_associator_hom_hom`), it is `Mod`'s `externalTensor_associator_actLeft`. -/
theorem modAlgTensorAssociator_actLeft (M : Bimod (inverse.obj A) (inverse.obj B))
    (N : Bimod (inverse.obj C) (inverse.obj D)) (P : Bimod (inverse.obj E) (inverse.obj F)) :
    (modAlgTensorBimod (modAlgTensorBimod M N) P).actLeft ≫ (α_ M.X N.X P.X).hom =
      ((inverse.map (α_ A C E).hom).hom ⊗ₘ (α_ M.X N.X P.X).hom) ≫
        (modAlgTensorBimod M (modAlgTensorBimod N P)).actLeft := by
  rw [modAlgTensorBimod_actLeft, modAlgTensorBimod_actLeft, modAlgTensorBimod_actLeft,
    modAlgTensorBimod_actLeft, inverse_map_associator_hom_hom]
  exact externalTensor_associator_actLeft M N P

/-- Right equivariance of the associator square over `G (α_ B D F)`: `Mod`'s `externalTensor_associator_actRight`. -/
theorem modAlgTensorAssociator_actRight (M : Bimod (inverse.obj A) (inverse.obj B))
    (N : Bimod (inverse.obj C) (inverse.obj D)) (P : Bimod (inverse.obj E) (inverse.obj F)) :
    (modAlgTensorBimod (modAlgTensorBimod M N) P).actRight ≫ (α_ M.X N.X P.X).hom =
      ((α_ M.X N.X P.X).hom ⊗ₘ (inverse.map (α_ B D F).hom).hom) ≫
        (modAlgTensorBimod M (modAlgTensorBimod N P)).actRight := by
  rw [modAlgTensorBimod_actRight, modAlgTensorBimod_actRight, modAlgTensorBimod_actRight,
    modAlgTensorBimod_actRight, inverse_map_associator_hom_hom]
  exact externalTensor_associator_actRight M N P

/-- Left equivariance of `λ_ M.X` as a square `U_k ⊗ M → M` over `G (λ_ A)`: the left action of `U_k = regular (G k)` is
the multiplication of `G k`, which is that of the unit monoid object (`inverse_tensorUnit_mul`), and then it is `Mod`'s
`externalTensor_leftUnitor_actLeft` (`inverse_map_leftUnitor_hom_hom`). -/
theorem modAlgTensorLeftUnitor_actLeft (M : Bimod (inverse.obj A) (inverse.obj B)) :
    (modAlgTensorBimod (Bimod.regular (inverse.obj (𝟙_ (AlgCat.{u} k)))) M).actLeft ≫ (λ_ M.X).hom =
      ((inverse.map (λ_ A).hom).hom ⊗ₘ (λ_ M.X).hom) ≫ M.actLeft := by
  rw [modAlgTensorBimod_actLeft, inverse_map_leftUnitor_hom_hom]
  show (tensorμ _ _ _ _ ≫ (μ[((inverse (R := k)).obj (𝟙_ (AlgCat.{u} k))).X] ⊗ₘ M.actLeft)) ≫ (λ_ M.X).hom = _
  rw [← inverse_tensorUnit_mul]
  exact externalTensor_leftUnitor_actLeft M

/-- Right equivariance of the left unitor square over `G (λ_ B)`: `Mod`'s `externalTensor_leftUnitor_actRight`. -/
theorem modAlgTensorLeftUnitor_actRight (M : Bimod (inverse.obj A) (inverse.obj B)) :
    (modAlgTensorBimod (Bimod.regular (inverse.obj (𝟙_ (AlgCat.{u} k)))) M).actRight ≫ (λ_ M.X).hom =
      ((λ_ M.X).hom ⊗ₘ (inverse.map (λ_ B).hom).hom) ≫ M.actRight := by
  rw [modAlgTensorBimod_actRight, inverse_map_leftUnitor_hom_hom]
  show (tensorμ _ _ _ _ ≫ (μ[((inverse (R := k)).obj (𝟙_ (AlgCat.{u} k))).X] ⊗ₘ M.actRight)) ≫ (λ_ M.X).hom = _
  rw [← inverse_tensorUnit_mul]
  exact externalTensor_leftUnitor_actRight M

/-- Left equivariance of `ρ_ M.X` as a square `M ⊗ U_k → M` over `G (ρ_ A)`: `Mod`'s `externalTensor_rightUnitor_actLeft`
(`inverse_tensorUnit_mul`, `inverse_map_rightUnitor_hom_hom`). -/
theorem modAlgTensorRightUnitor_actLeft (M : Bimod (inverse.obj A) (inverse.obj B)) :
    (modAlgTensorBimod M (Bimod.regular (inverse.obj (𝟙_ (AlgCat.{u} k))))).actLeft ≫ (ρ_ M.X).hom =
      ((inverse.map (ρ_ A).hom).hom ⊗ₘ (ρ_ M.X).hom) ≫ M.actLeft := by
  rw [modAlgTensorBimod_actLeft, inverse_map_rightUnitor_hom_hom]
  show (tensorμ _ _ _ _ ≫ (M.actLeft ⊗ₘ μ[((inverse (R := k)).obj (𝟙_ (AlgCat.{u} k))).X])) ≫ (ρ_ M.X).hom = _
  rw [← inverse_tensorUnit_mul]
  exact externalTensor_rightUnitor_actLeft M

/-- Right equivariance of the right unitor square over `G (ρ_ B)`: `Mod`'s `externalTensor_rightUnitor_actRight`. -/
theorem modAlgTensorRightUnitor_actRight (M : Bimod (inverse.obj A) (inverse.obj B)) :
    (modAlgTensorBimod M (Bimod.regular (inverse.obj (𝟙_ (AlgCat.{u} k))))).actRight ≫ (ρ_ M.X).hom =
      ((ρ_ M.X).hom ⊗ₘ (inverse.map (ρ_ B).hom).hom) ≫ M.actRight := by
  rw [modAlgTensorBimod_actRight, inverse_map_rightUnitor_hom_hom]
  show (tensorμ _ _ _ _ ≫ (M.actRight ⊗ₘ μ[((inverse (R := k)).obj (𝟙_ (AlgCat.{u} k))).X])) ≫ (ρ_ M.X).hom = _
  rw [← inverse_tensorUnit_mul]
  exact externalTensor_rightUnitor_actRight M

/-- Left equivariance of `β_ M.X N.X` as a square `M ⊗ N → N ⊗ M` over `G (β_ A C)`: `Mod`'s
`externalTensor_braiding_actLeft` (`inverse_map_braiding_hom_hom`). -/
theorem modAlgTensorBraiding_actLeft (M : Bimod (inverse.obj A) (inverse.obj B))
    (N : Bimod (inverse.obj C) (inverse.obj D)) :
    (modAlgTensorBimod M N).actLeft ≫ (β_ M.X N.X).hom =
      ((inverse.map (β_ A C).hom).hom ⊗ₘ (β_ M.X N.X).hom) ≫ (modAlgTensorBimod N M).actLeft := by
  rw [modAlgTensorBimod_actLeft, modAlgTensorBimod_actLeft, inverse_map_braiding_hom_hom]
  exact externalTensor_braiding_actLeft M N

/-- Right equivariance of the braiding square over `G (β_ B D)`: `Mod`'s `externalTensor_braiding_actRight`. -/
theorem modAlgTensorBraiding_actRight (M : Bimod (inverse.obj A) (inverse.obj B))
    (N : Bimod (inverse.obj C) (inverse.obj D)) :
    (modAlgTensorBimod M N).actRight ≫ (β_ M.X N.X).hom =
      ((β_ M.X N.X).hom ⊗ₘ (inverse.map (β_ B D).hom).hom) ≫ (modAlgTensorBimod N M).actRight := by
  rw [modAlgTensorBimod_actRight, modAlgTensorBimod_actRight, inverse_map_braiding_hom_hom]
  exact externalTensor_braiding_actRight M N

/-- The associator `a_⊗ : (M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` of `D₁`, an invertible square over the associators of `AlgCat k`
with underlying map `α_ M.X N.X P.X` (node step 3; the field `tensorAssociator`). -/
noncomputable def modAlgTensorAssociator (M : Hor A B) (N : Hor C D) (P : Hor E F) :
    SqIso (α_ A C E) (α_ B D F) (modAlgTensorHor (modAlgTensorHor M N) P) (modAlgTensorHor M (modAlgTensorHor N P)) :=
  modAlgSqIsoOfIso _ _ (α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X)
    (modAlgTensorAssociator_actLeft (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P))
    (modAlgTensorAssociator_actRight (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P))

/-- The left unitor `l_⊗ : U_k ⊗ M ≅ M` of `D₁`, over the left unitors of `AlgCat k`, with underlying map `λ_ M.X`
(node step 3; the field `tensorLeftUnitor`). -/
noncomputable def modAlgTensorLeftUnitor (M : Hor A B) :
    SqIso (λ_ A) (λ_ B) (modAlgTensorHor (unit (𝟙_ (AlgCat.{u} k))) M) M :=
  modAlgSqIsoOfIso _ _ (λ_ (ModHor.toBimod M).X) (modAlgTensorLeftUnitor_actLeft (ModHor.toBimod M))
    (modAlgTensorLeftUnitor_actRight (ModHor.toBimod M))

/-- The right unitor `r_⊗ : M ⊗ U_k ≅ M` of `D₁`, over the right unitors of `AlgCat k`, with underlying map `ρ_ M.X`
(node step 3; the field `tensorRightUnitor`). -/
noncomputable def modAlgTensorRightUnitor (M : Hor A B) :
    SqIso (ρ_ A) (ρ_ B) (modAlgTensorHor M (unit (𝟙_ (AlgCat.{u} k)))) M :=
  modAlgSqIsoOfIso _ _ (ρ_ (ModHor.toBimod M).X) (modAlgTensorRightUnitor_actLeft (ModHor.toBimod M))
    (modAlgTensorRightUnitor_actRight (ModHor.toBimod M))

/-- The braiding `s_{M,N} : M ⊗ N ≅ N ⊗ M` of `D₁`, over the braidings of `AlgCat k`, with underlying map `β_ M.X N.X`
(node step 3; the field `tensorBraiding`). -/
noncomputable def modAlgTensorBraiding (M : Hor A B) (N : Hor C D) :
    SqIso (β_ A C) (β_ B D) (modAlgTensorHor M N) (modAlgTensorHor N M) :=
  modAlgSqIsoOfIso _ _ (β_ (ModHor.toBimod M).X (ModHor.toBimod N).X)
    (modAlgTensorBraiding_actLeft (ModHor.toBimod M) (ModHor.toBimod N))
    (modAlgTensorBraiding_actRight (ModHor.toBimod M) (ModHor.toBimod N))

end Constraints

/-! ## §5 The unit interchange `u` and the interchange `x` (node step 4) -/

section Interchange

variable (A B : AlgCat.{u} k)

/-- `u_{A,B} : U_{A ⊗ B} → U_A ⊗ U_B` as a square: the identity of `A ⊗_k B`. The regular bimodule of `G (A ⊗ B)` and the
restricted external tensor of the regular bimodules of `G A`, `G B` have the same underlying module and, by
`inverse_tensorObj_mul` (the multiplication of `G (A ⊗ B)` is `tensorμ ≫ (μ ⊗ₘ μ)`, that of `G A ⊗ G B`), the same actions. -/
def modAlgUnitInterchangeSq :
    Square (𝟙 (inverse.obj (A ⊗ B))) (𝟙 (inverse.obj (A ⊗ B))) (Bimod.regular (inverse.obj (A ⊗ B)))
      (modAlgTensorBimod (Bimod.regular (inverse.obj A)) (Bimod.regular (inverse.obj B))) where
  hom := 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)
  left_act_hom := by
    rw [modAlgTensorBimod_actLeft]
    show μ[(inverse.obj (A ⊗ B)).X] ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ _ _ _ _ ≫ (μ[(inverse.obj A).X] ⊗ₘ μ[(inverse.obj B).X])
    rw [← inverse_tensorObj_mul]
    show μ[(inverse.obj A ⊗ inverse.obj B).X] ≫ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) =
      (𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ⊗ₘ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)) ≫
        μ[(inverse.obj A ⊗ inverse.obj B).X]
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    erw [Category.comp_id]
  right_act_hom := by
    rw [modAlgTensorBimod_actRight]
    show μ[(inverse.obj (A ⊗ B)).X] ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ _ _ _ _ ≫ (μ[(inverse.obj A).X] ⊗ₘ μ[(inverse.obj B).X])
    rw [← inverse_tensorObj_mul]
    show μ[(inverse.obj A ⊗ inverse.obj B).X] ≫ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) =
      (𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ⊗ₘ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)) ≫
        μ[(inverse.obj A ⊗ inverse.obj B).X]
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    erw [Category.comp_id]

/-- The inverse of `u_{A,B}`: the identity of `A ⊗_k B` the other way. -/
def modAlgUnitInterchangeSqInv :
    Square (𝟙 (inverse.obj (A ⊗ B))) (𝟙 (inverse.obj (A ⊗ B)))
      (modAlgTensorBimod (Bimod.regular (inverse.obj A)) (Bimod.regular (inverse.obj B)))
      (Bimod.regular (inverse.obj (A ⊗ B))) where
  hom := 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)
  left_act_hom := by
    rw [modAlgTensorBimod_actLeft]
    show (tensorμ _ _ _ _ ≫ (μ[(inverse.obj A).X] ⊗ₘ μ[(inverse.obj B).X])) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ[(inverse.obj (A ⊗ B)).X]
    rw [← inverse_tensorObj_mul]
    show μ[(inverse.obj A ⊗ inverse.obj B).X] ≫ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) =
      (𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ⊗ₘ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)) ≫
        μ[(inverse.obj A ⊗ inverse.obj B).X]
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    erw [Category.comp_id]
  right_act_hom := by
    rw [modAlgTensorBimod_actRight]
    show (tensorμ _ _ _ _ ≫ (μ[(inverse.obj A).X] ⊗ₘ μ[(inverse.obj B).X])) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ[(inverse.obj (A ⊗ B)).X]
    rw [← inverse_tensorObj_mul]
    show μ[(inverse.obj A ⊗ inverse.obj B).X] ≫ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) =
      (𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ⊗ₘ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)) ≫
        μ[(inverse.obj A ⊗ inverse.obj B).X]
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    erw [Category.comp_id]

/-- `u_{A,B} : U_{A ⊗ B} ≅ U_A ⊗ U_B` as a globular isomorphism of `Mod_alg(k)` (the field `unitInterchange`): the identity of
`A ⊗_k B` both ways. -/
noncomputable def modAlgUnitInterchange :
    GlobularIso (unit (A ⊗ B)) (modAlgTensorHor (unit A) (unit B)) where
  hom := modAlgUnitInterchangeSq A B
  inv := modAlgUnitInterchangeSqInv A B
  hom_inv_id := by
    erw [ModAlg.idSq_eq]
    refine Square.ext ?_
    show 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ≫ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) =
      𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)
    rw [Category.comp_id]
  inv_hom_id := by
    erw [ModAlg.idSq_eq]
    refine Square.ext ?_
    show 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ≫ 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) =
      𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)
    rw [Category.comp_id]

@[simp] theorem modAlgUnitInterchange_hom_hom :
    (modAlgUnitInterchange A B).hom.hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

@[simp] theorem modAlgUnitInterchange_inv_hom :
    (modAlgUnitInterchange A B).inv.hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

/-- The underlying linear map of `μ⁻¹_{A,B}` is an isomorphism (it is the identity): the hypothesis of
`restrictTensorBimodIso` for the middle restriction of the interchange. -/
instance isIso_μinv_hom : IsIso (μinv A B).hom :=
  inferInstanceAs (IsIso (𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X)))

variable {A₁ A₂ A₃ B₁ B₂ B₃ : AlgCat.{u} k}

/-- The interchange `x : (M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂) ≅ (M₁ ⊙ M₂) ⊗ (N₁ ⊙ N₂)` of `Mod_alg(k)` as an isomorphism of bimodules over
`G (A₁ ⊗ B₁)`, `G (A₃ ⊗ B₃)` (node step 4): the tensor over `G (A₂ ⊗ B₂)` of the restricted bimodules is the restriction of
the tensor over `G A₂ ⊗ G B₂` (`restrictTensorBimodIso`, the middle restriction `μ⁻¹_{A₂,B₂}` having an invertible underlying
map; `def_bimod_restrict`), and `Mod`'s interchange `interchangeBimodIso` (`lem_mod_double_category_symmetric_monoidal`) is
restricted along `μ⁻¹_{A₁,B₁}`, `μ⁻¹_{A₃,B₃}` (`restrictFunctor`). Its underlying map is `restrictTensorBimodHomAux ≫
interchangeHom M₁ N₁ M₂ N₂`: the identity on the coequalizers followed by `Mod`'s `x`. -/
noncomputable def modAlgInterchangeBimodIso (M₁ : Bimod (inverse.obj A₁) (inverse.obj A₂))
    (N₁ : Bimod (inverse.obj B₁) (inverse.obj B₂)) (M₂ : Bimod (inverse.obj A₂) (inverse.obj A₃))
    (N₂ : Bimod (inverse.obj B₂) (inverse.obj B₃)) :
    (modAlgTensorBimod M₁ N₁).tensorBimod (modAlgTensorBimod M₂ N₂) ≅
      modAlgTensorBimod (M₁.tensorBimod M₂) (N₁.tensorBimod N₂) :=
  restrictTensorBimodIso (μinv A₁ B₁) (μinv A₂ B₂) (μinv A₃ B₃) (externalTensor M₁ N₁) (externalTensor M₂ N₂) ≪≫
    (restrictFunctor (μinv A₁ B₁) (μinv A₃ B₃)).mapIso (interchangeBimodIso M₁ N₁ M₂ N₂)

/-- `x` as a globular isomorphism of `Mod_alg(k)` (the field `interchange`). -/
noncomputable def modAlgInterchange (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) :
    GlobularIso (hcomp (modAlgTensorHor M₁ N₁) (modAlgTensorHor M₂ N₂)) (modAlgTensorHor (hcomp M₁ M₂) (hcomp N₁ N₂)) :=
  modAlgGlobularIsoOfIso
    (modAlgInterchangeBimodIso (ModHor.toBimod M₁) (ModHor.toBimod N₁) (ModHor.toBimod M₂) (ModHor.toBimod N₂))

@[simp] theorem modAlgInterchange_hom_hom (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) :
    (modAlgInterchange M₁ N₁ M₂ N₂).hom.hom =
      restrictTensorBimodHomAux (μinv A₁ B₁) (μinv A₂ B₂) (μinv A₃ B₃) (externalTensor (ModHor.toBimod M₁) (ModHor.toBimod N₁))
          (externalTensor (ModHor.toBimod M₂) (ModHor.toBimod N₂)) ≫
        interchangeHom (ModHor.toBimod M₁) (ModHor.toBimod N₁) (ModHor.toBimod M₂) (ModHor.toBimod N₂) := rfl

@[simp] theorem modAlgInterchange_inv_hom (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) :
    (modAlgInterchange M₁ N₁ M₂ N₂).inv.hom =
      interchangeInv (ModHor.toBimod M₁) (ModHor.toBimod N₁) (ModHor.toBimod M₂) (ModHor.toBimod N₂) ≫
        restrictTensorBimodInvAux (μinv A₁ B₁) (μinv A₂ B₂) (μinv A₃ B₃) (externalTensor (ModHor.toBimod M₁) (ModHor.toBimod N₁))
          (externalTensor (ModHor.toBimod M₂) (ModHor.toBimod N₂)) := rfl

end Interchange

/-! ## §6 The axioms of `D₁` as a monoidal category and of its constraints (node steps 2-3)

Each theorem is the field of `Cattrace.MonoidalDoubleCategory`/`SymmetricMonoidalDoubleCategory` with the data above
(`modAlgTensorHor`, `modAlgTensorSq`, …): an equation of squares of `Mod_alg(k)`, decided on the underlying linear maps
(`Square.ext`), where it is Mathlib's coherence of `ModuleCat k` — the `mod_*` theorems of `ModSymmetricMonoidal.lean`
read for the restricted bimodules (the restrictions change no underlying map). -/

section Axioms

variable {A B C D E F : AlgCat.{u} k}

/-- `⊗` preserves identity squares (the field `tensorSq_id`; node step 2): `𝟙 ⊗ₘ 𝟙 = 𝟙`. -/
theorem modAlg_tensorSq_id (M : Hor A B) (N : Hor C D) :
    modAlgTensorSq (idSq M) (idSq N) (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D) =
      idSq (modAlgTensorHor M N) := by
  simp only [ModAlg.idSq_eq]
  refine Square.ext ?_
  show 𝟙 (ModHor.toBimod M).X ⊗ₘ 𝟙 (ModHor.toBimod N).X = 𝟙 ((ModHor.toBimod M).X ⊗ (ModHor.toBimod N).X)
  exact MonoidalCategory.id_tensorHom_id _ _

/-- `⊗` preserves vertical composition (the field `tensorSq_vcomp`; node step 2): `tensorHom_comp_tensorHom`. -/
theorem modAlg_tensorSq_vcomp {A' B' C' D' A'' B'' C'' D'' : AlgCat.{u} k}
    {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {f₂ : A' ⟶ A''} {g₂ : B' ⟶ B''} {f₂' : C' ⟶ C''} {g₂' : D' ⟶ D''}
    {f₁₂ : A ⟶ A''} {g₁₂ : B ⟶ B''} {f₁₂' : C ⟶ C''} {g₁₂' : D ⟶ D''}
    {M : Hor A B} {M' : Hor A' B'} {M'' : Hor A'' B''} {N : Hor C D} {N' : Hor C' D'} {N'' : Hor C'' D''}
    (α : Sq f g M M') (α' : Sq f₂ g₂ M' M'') (β : Sq f' g' N N') (β' : Sq f₂' g₂' N' N'')
    (hf : f ≫ f₂ = f₁₂) (hg : g ≫ g₂ = g₁₂) (hf' : f' ≫ f₂' = f₁₂') (hg' : g' ≫ g₂' = g₁₂')
    {h : A ⊗ C ⟶ A'' ⊗ C''} {l : B ⊗ D ⟶ B'' ⊗ D''}
    (w₁ : f₁₂ ⊗ₘ f₁₂' = h) (w₂ : g₁₂ ⊗ₘ g₁₂' = l)
    (w₁' : (f ⊗ₘ f') ≫ (f₂ ⊗ₘ f₂') = h) (w₂' : (g ⊗ₘ g') ≫ (g₂ ⊗ₘ g₂') = l) :
    modAlgTensorSq (vcomp α α' hf hg) (vcomp β β' hf' hg') w₁ w₂ =
      vcomp (modAlgTensorSq α β rfl rfl) (modAlgTensorSq α' β' rfl rfl) w₁' w₂' := by
  refine Square.ext ?_
  show (α.hom ≫ α'.hom) ⊗ₘ (β.hom ≫ β'.hom) = (α.hom ⊗ₘ β.hom) ≫ (α'.hom ⊗ₘ β'.hom)
  exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- `a_⊗` is natural in all squares (the field `tensorAssociator_naturality`; node step 3): `associator_naturality`. -/
theorem modAlg_tensorAssociator_naturality {A' B' C' D' E' F' : AlgCat.{u} k}
    {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'} {f'' : E ⟶ E'} {g'' : F ⟶ F'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} {P : Hor E F} {P' : Hor E' F'}
    (α : Sq f g M M') (β : Sq f' g' N N') (γ : Sq f'' g'' P P')
    {h : (A ⊗ C) ⊗ E ⟶ A' ⊗ (C' ⊗ E')} {l : (B ⊗ D) ⊗ F ⟶ B' ⊗ (D' ⊗ F')}
    (w₁ : ((f ⊗ₘ f') ⊗ₘ f'') ≫ (α_ A' C' E').hom = h) (w₂ : ((g ⊗ₘ g') ⊗ₘ g'') ≫ (α_ B' D' F').hom = l)
    (w₁' : (α_ A C E).hom ≫ (f ⊗ₘ (f' ⊗ₘ f'')) = h) (w₂' : (α_ B D F).hom ≫ (g ⊗ₘ (g' ⊗ₘ g'')) = l) :
    vcomp (modAlgTensorSq (modAlgTensorSq α β rfl rfl) γ rfl rfl) (modAlgTensorAssociator M' N' P').hom w₁ w₂ =
      vcomp (modAlgTensorAssociator M N P).hom (modAlgTensorSq α (modAlgTensorSq β γ rfl rfl) rfl rfl) w₁' w₂' := by
  refine Square.ext ?_
  show ((α.hom ⊗ₘ β.hom) ⊗ₘ γ.hom) ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (α.hom ⊗ₘ (β.hom ⊗ₘ γ.hom))
  exact associator_naturality α.hom β.hom γ.hom

/-- `l_⊗` is natural in all squares (the field `tensorLeftUnitor_naturality`; node step 3): `leftUnitor_naturality`. -/
theorem modAlg_tensorLeftUnitor_naturality {A' B' : AlgCat.{u} k} {f : A ⟶ A'} {g : B ⟶ B'}
    {M : Hor A B} {M' : Hor A' B'} (α : Sq f g M M')
    {h : 𝟙_ (AlgCat.{u} k) ⊗ A ⟶ A'} {l : 𝟙_ (AlgCat.{u} k) ⊗ B ⟶ B'}
    (w₁ : (𝟙 (𝟙_ (AlgCat.{u} k)) ⊗ₘ f) ≫ (λ_ A').hom = h) (w₂ : (𝟙 (𝟙_ (AlgCat.{u} k)) ⊗ₘ g) ≫ (λ_ B').hom = l)
    (w₁' : (λ_ A).hom ≫ f = h) (w₂' : (λ_ B).hom ≫ g = l) :
    vcomp (modAlgTensorSq (idSq (unit (𝟙_ (AlgCat.{u} k)))) α rfl rfl) (modAlgTensorLeftUnitor M').hom w₁ w₂ =
      vcomp (modAlgTensorLeftUnitor M).hom α w₁' w₂' := by
  rw [ModAlg.idSq_eq]
  refine Square.ext ?_
  show (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ α.hom) ≫ (λ_ (ModHor.toBimod M').X).hom = (λ_ (ModHor.toBimod M).X).hom ≫ α.hom
  rw [id_tensorHom, MonoidalCategory.leftUnitor_naturality]

/-- `r_⊗` is natural in all squares (the field `tensorRightUnitor_naturality`; node step 3): `rightUnitor_naturality`. -/
theorem modAlg_tensorRightUnitor_naturality {A' B' : AlgCat.{u} k} {f : A ⟶ A'} {g : B ⟶ B'}
    {M : Hor A B} {M' : Hor A' B'} (α : Sq f g M M')
    {h : A ⊗ 𝟙_ (AlgCat.{u} k) ⟶ A'} {l : B ⊗ 𝟙_ (AlgCat.{u} k) ⟶ B'}
    (w₁ : (f ⊗ₘ 𝟙 (𝟙_ (AlgCat.{u} k))) ≫ (ρ_ A').hom = h) (w₂ : (g ⊗ₘ 𝟙 (𝟙_ (AlgCat.{u} k))) ≫ (ρ_ B').hom = l)
    (w₁' : (ρ_ A).hom ≫ f = h) (w₂' : (ρ_ B).hom ≫ g = l) :
    vcomp (modAlgTensorSq α (idSq (unit (𝟙_ (AlgCat.{u} k)))) rfl rfl) (modAlgTensorRightUnitor M').hom w₁ w₂ =
      vcomp (modAlgTensorRightUnitor M).hom α w₁' w₂' := by
  rw [ModAlg.idSq_eq]
  refine Square.ext ?_
  show (α.hom ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ (ρ_ (ModHor.toBimod M').X).hom = (ρ_ (ModHor.toBimod M).X).hom ≫ α.hom
  rw [tensorHom_id, MonoidalCategory.rightUnitor_naturality]

/-- The pentagon of `D₁` (the field `tensor_pentagon`; node step 3): Mac Lane's pentagon of `ModuleCat k`. -/
theorem modAlg_tensor_pentagon {A' B' C' E' : AlgCat.{u} k} (M : Hor A A') (N : Hor B B') (P : Hor C C') (Q : Hor E E')
    {h : ((A ⊗ B) ⊗ C) ⊗ E ⟶ A ⊗ (B ⊗ (C ⊗ E))} {l : ((A' ⊗ B') ⊗ C') ⊗ E' ⟶ A' ⊗ (B' ⊗ (C' ⊗ E'))}
    (w₁ : (((α_ A B C).hom ⊗ₘ 𝟙 E) ≫ (α_ A (B ⊗ C) E).hom) ≫ (𝟙 A ⊗ₘ (α_ B C E).hom) = h)
    (w₂ : (((α_ A' B' C').hom ⊗ₘ 𝟙 E') ≫ (α_ A' (B' ⊗ C') E').hom) ≫ (𝟙 A' ⊗ₘ (α_ B' C' E').hom) = l)
    (w₁' : (α_ (A ⊗ B) C E).hom ≫ (α_ A B (C ⊗ E)).hom = h)
    (w₂' : (α_ (A' ⊗ B') C' E').hom ≫ (α_ A' B' (C' ⊗ E')).hom = l) :
    vcomp (vcomp (modAlgTensorSq (modAlgTensorAssociator M N P).hom (idSq Q) rfl rfl)
        (modAlgTensorAssociator M (modAlgTensorHor N P) Q).hom rfl rfl)
      (modAlgTensorSq (idSq M) (modAlgTensorAssociator N P Q).hom rfl rfl) w₁ w₂ =
    vcomp (modAlgTensorAssociator (modAlgTensorHor M N) P Q).hom
      (modAlgTensorAssociator M N (modAlgTensorHor P Q)).hom w₁' w₂' := by
  simp only [ModAlg.idSq_eq]
  refine Square.ext ?_
  show (((α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X).hom ⊗ₘ 𝟙 (ModHor.toBimod Q).X) ≫
      (α_ (ModHor.toBimod M).X ((ModHor.toBimod N).X ⊗ (ModHor.toBimod P).X) (ModHor.toBimod Q).X).hom) ≫
      (𝟙 (ModHor.toBimod M).X ⊗ₘ (α_ (ModHor.toBimod N).X (ModHor.toBimod P).X (ModHor.toBimod Q).X).hom) =
    (α_ ((ModHor.toBimod M).X ⊗ (ModHor.toBimod N).X) (ModHor.toBimod P).X (ModHor.toBimod Q).X).hom ≫
      (α_ (ModHor.toBimod M).X (ModHor.toBimod N).X ((ModHor.toBimod P).X ⊗ (ModHor.toBimod Q).X)).hom
  rw [tensorHom_id, id_tensorHom, Category.assoc]
  exact MonoidalCategory.pentagon _ _ _ _

/-- The triangle of `D₁` (the field `tensor_triangle`; node step 3): the triangle of `ModuleCat k`. -/
theorem modAlg_tensor_triangle {A' C' : AlgCat.{u} k} (M : Hor A A') (N : Hor C C')
    {h : (A ⊗ 𝟙_ (AlgCat.{u} k)) ⊗ C ⟶ A ⊗ C} {l : (A' ⊗ 𝟙_ (AlgCat.{u} k)) ⊗ C' ⟶ A' ⊗ C'}
    (w₁ : (α_ A (𝟙_ (AlgCat.{u} k)) C).hom ≫ (𝟙 A ⊗ₘ (λ_ C).hom) = h)
    (w₂ : (α_ A' (𝟙_ (AlgCat.{u} k)) C').hom ≫ (𝟙 A' ⊗ₘ (λ_ C').hom) = l)
    (w₁' : (ρ_ A).hom ⊗ₘ 𝟙 C = h) (w₂' : (ρ_ A').hom ⊗ₘ 𝟙 C' = l) :
    vcomp (modAlgTensorAssociator M (unit (𝟙_ (AlgCat.{u} k))) N).hom
        (modAlgTensorSq (idSq M) (modAlgTensorLeftUnitor N).hom rfl rfl) w₁ w₂ =
      modAlgTensorSq (modAlgTensorRightUnitor M).hom (idSq N) w₁' w₂' := by
  simp only [ModAlg.idSq_eq]
  refine Square.ext ?_
  show (α_ (ModHor.toBimod M).X (𝟙_ (ModuleCat.{u} k)) (ModHor.toBimod N).X).hom ≫
      (𝟙 (ModHor.toBimod M).X ⊗ₘ (λ_ (ModHor.toBimod N).X).hom) =
    (ρ_ (ModHor.toBimod M).X).hom ⊗ₘ 𝟙 (ModHor.toBimod N).X
  rw [id_tensorHom, tensorHom_id]
  exact MonoidalCategory.triangle _ _

/-- `s_⊗` is natural in all squares (the field `tensorBraiding_naturality`; node step 3): `braiding_naturality`. -/
theorem modAlg_tensorBraiding_naturality {A' B' C' D' : AlgCat.{u} k} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} (α : Sq f g M M') (β : Sq f' g' N N')
    {h : A ⊗ C ⟶ C' ⊗ A'} {l : B ⊗ D ⟶ D' ⊗ B'}
    (w₁ : (f ⊗ₘ f') ≫ (β_ A' C').hom = h) (w₂ : (g ⊗ₘ g') ≫ (β_ B' D').hom = l)
    (w₁' : (β_ A C).hom ≫ (f' ⊗ₘ f) = h) (w₂' : (β_ B D).hom ≫ (g' ⊗ₘ g) = l) :
    vcomp (modAlgTensorSq α β rfl rfl) (modAlgTensorBraiding M' N').hom w₁ w₂ =
      vcomp (modAlgTensorBraiding M N).hom (modAlgTensorSq β α rfl rfl) w₁' w₂' := by
  refine Square.ext ?_
  show (α.hom ⊗ₘ β.hom) ≫ (β_ _ _).hom = (β_ _ _).hom ≫ (β.hom ⊗ₘ α.hom)
  exact BraidedCategory.braiding_naturality α.hom β.hom

/-- The first hexagon of `D₁` (the field `tensor_hexagon_forward`; node step 3): `hexagon_forward` of `ModuleCat k`. -/
theorem modAlg_tensor_hexagon_forward {A' B' C' : AlgCat.{u} k} (M : Hor A A') (N : Hor B B') (P : Hor C C')
    {h : (A ⊗ B) ⊗ C ⟶ B ⊗ (C ⊗ A)} {l : (A' ⊗ B') ⊗ C' ⟶ B' ⊗ (C' ⊗ A')}
    (w₁ : ((α_ A B C).hom ≫ (β_ A (B ⊗ C)).hom) ≫ (α_ B C A).hom = h)
    (w₂ : ((α_ A' B' C').hom ≫ (β_ A' (B' ⊗ C')).hom) ≫ (α_ B' C' A').hom = l)
    (w₁' : (((β_ A B).hom ⊗ₘ 𝟙 C) ≫ (α_ B A C).hom) ≫ (𝟙 B ⊗ₘ (β_ A C).hom) = h)
    (w₂' : (((β_ A' B').hom ⊗ₘ 𝟙 C') ≫ (α_ B' A' C').hom) ≫ (𝟙 B' ⊗ₘ (β_ A' C').hom) = l) :
    vcomp (vcomp (modAlgTensorAssociator M N P).hom (modAlgTensorBraiding M (modAlgTensorHor N P)).hom rfl rfl)
        (modAlgTensorAssociator N P M).hom w₁ w₂ =
      vcomp (vcomp (modAlgTensorSq (modAlgTensorBraiding M N).hom (idSq P) rfl rfl)
          (modAlgTensorAssociator N M P).hom rfl rfl)
        (modAlgTensorSq (idSq N) (modAlgTensorBraiding M P).hom rfl rfl) w₁' w₂' := by
  simp only [ModAlg.idSq_eq]
  refine Square.ext ?_
  show ((α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X).hom ≫
      (β_ (ModHor.toBimod M).X ((ModHor.toBimod N).X ⊗ (ModHor.toBimod P).X)).hom) ≫
      (α_ (ModHor.toBimod N).X (ModHor.toBimod P).X (ModHor.toBimod M).X).hom =
    (((β_ (ModHor.toBimod M).X (ModHor.toBimod N).X).hom ⊗ₘ 𝟙 (ModHor.toBimod P).X) ≫
      (α_ (ModHor.toBimod N).X (ModHor.toBimod M).X (ModHor.toBimod P).X).hom) ≫
      (𝟙 (ModHor.toBimod N).X ⊗ₘ (β_ (ModHor.toBimod M).X (ModHor.toBimod P).X).hom)
  rw [tensorHom_id, id_tensorHom, Category.assoc, Category.assoc]
  exact BraidedCategory.hexagon_forward _ _ _

/-- The second hexagon of `D₁` (the field `tensor_hexagon_reverse`; node step 3): `hexagon_reverse` of `ModuleCat k`. -/
theorem modAlg_tensor_hexagon_reverse {A' B' C' : AlgCat.{u} k} (M : Hor A A') (N : Hor B B') (P : Hor C C')
    {h : A ⊗ (B ⊗ C) ⟶ (C ⊗ A) ⊗ B} {l : A' ⊗ (B' ⊗ C') ⟶ (C' ⊗ A') ⊗ B'}
    (w₁ : ((α_ A B C).inv ≫ (β_ (A ⊗ B) C).hom) ≫ (α_ C A B).inv = h)
    (w₂ : ((α_ A' B' C').inv ≫ (β_ (A' ⊗ B') C').hom) ≫ (α_ C' A' B').inv = l)
    (w₁' : ((𝟙 A ⊗ₘ (β_ B C).hom) ≫ (α_ A C B).inv) ≫ ((β_ A C).hom ⊗ₘ 𝟙 B) = h)
    (w₂' : ((𝟙 A' ⊗ₘ (β_ B' C').hom) ≫ (α_ A' C' B').inv) ≫ ((β_ A' C').hom ⊗ₘ 𝟙 B') = l) :
    vcomp (vcomp (modAlgTensorAssociator M N P).inv (modAlgTensorBraiding (modAlgTensorHor M N) P).hom rfl rfl)
        (modAlgTensorAssociator P M N).inv w₁ w₂ =
      vcomp (vcomp (modAlgTensorSq (idSq M) (modAlgTensorBraiding N P).hom rfl rfl)
          (modAlgTensorAssociator M P N).inv rfl rfl)
        (modAlgTensorSq (modAlgTensorBraiding M P).hom (idSq N) rfl rfl) w₁' w₂' := by
  simp only [ModAlg.idSq_eq]
  refine Square.ext ?_
  show ((α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X).inv ≫
      (β_ ((ModHor.toBimod M).X ⊗ (ModHor.toBimod N).X) (ModHor.toBimod P).X).hom) ≫
      (α_ (ModHor.toBimod P).X (ModHor.toBimod M).X (ModHor.toBimod N).X).inv =
    ((𝟙 (ModHor.toBimod M).X ⊗ₘ (β_ (ModHor.toBimod N).X (ModHor.toBimod P).X).hom) ≫
      (α_ (ModHor.toBimod M).X (ModHor.toBimod P).X (ModHor.toBimod N).X).inv) ≫
      ((β_ (ModHor.toBimod M).X (ModHor.toBimod P).X).hom ⊗ₘ 𝟙 (ModHor.toBimod N).X)
  rw [tensorHom_id, id_tensorHom, Category.assoc, Category.assoc]
  exact BraidedCategory.hexagon_reverse _ _ _

/-- `D₁` is symmetric (the field `tensor_symmetry`; node step 3): `SymmetricCategory.symmetry` of `ModuleCat k`. -/
theorem modAlg_tensor_symmetry (M : Hor A B) (N : Hor C D) :
    vcomp (modAlgTensorBraiding M N).hom (modAlgTensorBraiding N M).hom
        (SymmetricCategory.symmetry A C) (SymmetricCategory.symmetry B D) =
      idSq (modAlgTensorHor M N) := by
  rw [ModAlg.idSq_eq]
  refine Square.ext ?_
  show (β_ (ModHor.toBimod M).X (ModHor.toBimod N).X).hom ≫ (β_ (ModHor.toBimod N).X (ModHor.toBimod M).X).hom =
    𝟙 ((ModHor.toBimod M).X ⊗ (ModHor.toBimod N).X)
  exact SymmetricCategory.symmetry _ _

/-- `u` is natural in vertical 1-morphisms (the field `unitInterchange_naturality`; node step 4): with `u = 𝟙` both sides
have underlying map `G f ⊗ₘ G g = G (f ⊗ₘ g)` (`inverse_map_tensorHom_hom`). -/
theorem modAlg_unitInterchange_naturality {A' B' : AlgCat.{u} k} (f : A ⟶ A') (g : B ⟶ B') :
    vcomp (unitSq (f ⊗ₘ g)) (modAlgUnitInterchange A' B').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (modAlgUnitInterchange A B).hom (modAlgTensorSq (unitSq f) (unitSq g) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) := by
  refine Square.ext ?_
  show ((inverse.map f).hom ⊗ₘ (inverse.map g).hom) ≫ 𝟙 ((inverse.obj A').X ⊗ (inverse.obj B').X) =
    𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ≫ ((inverse.map f).hom ⊗ₘ (inverse.map g).hom)
  rw [Category.comp_id, Category.id_comp]

/-- (5b), the associator of `⊗` against `u` (the field `tensorAssociator_unitInterchange`; node step 4): with `u = 𝟙` both
sides have underlying map `α_ (G A).X (G B).X (G C).X` (`inverse_map_associator_hom_hom`). -/
theorem modAlg_tensorAssociator_unitInterchange (A B C : AlgCat.{u} k) :
    vcomp (gcomp (modAlgUnitInterchange (A ⊗ B) C).hom
          (modAlgTensorSq (modAlgUnitInterchange A B).hom (idSq (unit C))
            (MonoidalCategory.id_tensorHom_id (A ⊗ B) C) (MonoidalCategory.id_tensorHom_id (A ⊗ B) C)))
        (modAlgTensorAssociator (unit A) (unit B) (unit C)).hom (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (α_ A B C).hom)
        (gcomp (modAlgUnitInterchange A (B ⊗ C)).hom
          (modAlgTensorSq (idSq (unit A)) (modAlgUnitInterchange B C).hom
            (MonoidalCategory.id_tensorHom_id A (B ⊗ C)) (MonoidalCategory.id_tensorHom_id A (B ⊗ C))))
        (Category.comp_id _) (Category.comp_id _) := by
  simp only [ModAlg.idSq_eq]
  refine Square.ext ?_
  show (𝟙 (((inverse.obj A).X ⊗ (inverse.obj B).X) ⊗ (inverse.obj C).X) ≫
      (𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ⊗ₘ 𝟙 (inverse.obj C).X)) ≫
      (α_ (inverse.obj A).X (inverse.obj B).X (inverse.obj C).X).hom =
    (inverse.map (α_ A B C).hom).hom ≫ (𝟙 ((inverse.obj A).X ⊗ ((inverse.obj B).X ⊗ (inverse.obj C).X)) ≫
      (𝟙 (inverse.obj A).X ⊗ₘ 𝟙 ((inverse.obj B).X ⊗ (inverse.obj C).X)))
  rw [inverse_map_associator_hom_hom]
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  erw [Category.id_comp]
  erw [Category.comp_id]

/-- (6b), the right unitor of `⊗` against `u` (the field `tensorRightUnitor_unitInterchange`; node step 4): both sides have
underlying map `ρ_ (G A).X` (`inverse_map_rightUnitor_hom_hom`). -/
theorem modAlg_tensorRightUnitor_unitInterchange (A : AlgCat.{u} k) :
    vcomp (modAlgUnitInterchange A (𝟙_ (AlgCat.{u} k))).hom (modAlgTensorRightUnitor (unit A)).hom
        (Category.id_comp _) (Category.id_comp _) =
      unitSq (ρ_ A).hom := by
  refine Square.ext ?_
  show 𝟙 ((inverse.obj A).X ⊗ 𝟙_ (ModuleCat.{u} k)) ≫ (ρ_ (inverse.obj A).X).hom = (inverse.map (ρ_ A).hom).hom
  rw [inverse_map_rightUnitor_hom_hom, Category.id_comp]

/-- (6d), the left unitor of `⊗` against `u` (the field `tensorLeftUnitor_unitInterchange`; node step 4): both sides have
underlying map `λ_ (G A).X` (`inverse_map_leftUnitor_hom_hom`). -/
theorem modAlg_tensorLeftUnitor_unitInterchange (A : AlgCat.{u} k) :
    vcomp (modAlgUnitInterchange (𝟙_ (AlgCat.{u} k)) A).hom (modAlgTensorLeftUnitor (unit A)).hom
        (Category.id_comp _) (Category.id_comp _) =
      unitSq (λ_ A).hom := by
  refine Square.ext ?_
  show 𝟙 (𝟙_ (ModuleCat.{u} k) ⊗ (inverse.obj A).X) ≫ (λ_ (inverse.obj A).X).hom = (inverse.map (λ_ A).hom).hom
  rw [inverse_map_leftUnitor_hom_hom, Category.id_comp]

/-- (9b), the braiding against `u` (the field `tensorBraiding_unitInterchange`; node step 4): both sides have underlying map
`β_ (G A).X (G B).X` (`inverse_map_braiding_hom_hom`). -/
theorem modAlg_tensorBraiding_unitInterchange (A B : AlgCat.{u} k) :
    vcomp (modAlgUnitInterchange A B).hom (modAlgTensorBraiding (unit A) (unit B)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitSq (β_ A B).hom) (modAlgUnitInterchange B A).hom (Category.comp_id _) (Category.comp_id _) := by
  refine Square.ext ?_
  show 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) ≫ (β_ (inverse.obj A).X (inverse.obj B).X).hom =
    (inverse.map (β_ A B).hom).hom ≫ 𝟙 ((inverse.obj B).X ⊗ (inverse.obj A).X)
  rw [inverse_map_braiding_hom_hom, Category.id_comp]
  erw [Category.comp_id]

end Axioms

/-! ## §7 The axioms of the interchange `x` (node step 4)

The eight fields that compose `x` with squares: coequalizer computations on the restricted coequalizers. A square out of
`(M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂)` is determined after the projection `π` of the coequalizer of the restricted pair
(`coequalizer.hom_ext`); `π ≫ restrictTensorBimodHomAux = π'` (`π_restrictTensorBimodHomAux`, the projection of the
unrestricted coequalizer), so the underlying map of `x` is `π ↦ π' ≫ interchangeHom` and `π_interchangeHom`,
`Square.π_hcomp_hom` reduce each side to the corresponding equation `mod_*` of `Mod(ModuleCat k)`
(`ModSymmetricMonoidal.lean` §Axioms) on the same underlying maps. Proved by G4's interchange hand (text protocol,
2026-11-13); its helpers carry the prefix `modAlg_` and live in this section. -/

section InterchangeAxioms

variable {A B C D A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ C₁ C₂ C₃ : AlgCat.{u} k}

/-! ### The proofs of the axioms (G4, text protocol)

The eight proofs below read the squares of `Mod_alg(k)` through their underlying linear maps, as the proofs of the `mod_*`
axioms of `ModSymmetricMonoidal.lean` do for `Mod(ModuleCat k)`. For this section only, `induced` and `inducedStruct` are
made instance-reducible, so that `rw` and `simp` see `Sq f g M N` as `Square (G f) (G g) M N` and the `rfl` lemmas
`ModAlg.*_def` apply without `erw`. The `modAlg_*_hom` lemmas are the `rfl` readings of the structure maps the scripts
use; `modAlg_π_interchangeHom` is the projection formula of the interchange isomorphism, and `modAlg_unit_actLeft` reads
the action of the unit `U_k` as the left unitor of `𝟙_ (ModuleCat k)`. -/

attribute [local instance_reducible] Cattrace.DoubleCategory.induced Cattrace.DoubleCategory.inducedStruct

/-- `(vcomp α β _ _).hom = α.hom ≫ β.hom` (`ModAlg.vcomp_def` and `Square.vcomp_hom`). -/
theorem modAlg_vcomp_hom {E F : AlgCat.{u} k} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F} {f'' : A ⟶ E}
    {g'' : B ⟶ F} {M : Hor A B} {N : Hor C D} {P : Hor E F} (α : Sq f g M N) (β : Sq f' g' N P) (hf : f ≫ f' = f'')
    (hg : g ≫ g' = g'') : (vcomp α β hf hg).hom = α.hom ≫ β.hom := rfl

/-- `(gcomp α β).hom = α.hom ≫ β.hom` (`ModAlg.gcomp_def` and `Square.vcomp_hom`). -/
theorem modAlg_gcomp_hom {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N) (β : Sq (𝟙 A) (𝟙 B) N P) :
    (gcomp α β).hom = α.hom ≫ β.hom := rfl

/-- The identity square has the identity as underlying map (`ModAlg.idSq_eq`). -/
theorem modAlg_idSq_hom (M : Hor A B) : (idSq M).hom = 𝟙 (ModHor.toBimod M).X := by
  rw [ModAlg.idSq_eq]; rfl

/-- The associator of `⊙` is Mathlib's `associatorBimod` on the underlying maps (`ModAlg.associator_hom_eq`). -/
theorem modAlg_associator_hom_hom {E F : AlgCat.{u} k} (M : Hor A B) (N : Hor B E) (P : Hor E F) :
    (DoubleCategory.associator M N P).hom.hom =
      (_root_.Bimod.associatorBimod (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P)).hom.hom := by
  rw [ModAlg.associator_hom_eq]; rfl

/-- The left unitor of `⊙` is Mathlib's `leftUnitorBimod` on the underlying maps (`ModAlg.leftUnitor_hom_eq`). -/
theorem modAlg_leftUnitor_hom_hom (M : Hor A B) :
    (DoubleCategory.leftUnitor M).hom.hom = (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).hom.hom := by
  rw [ModAlg.leftUnitor_hom_eq]; rfl

/-- The right unitor of `⊙` is Mathlib's `rightUnitorBimod` on the underlying maps (`ModAlg.rightUnitor_hom_eq`). -/
theorem modAlg_rightUnitor_hom_hom (M : Hor A B) :
    (DoubleCategory.rightUnitor M).hom.hom = (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).hom.hom := by
  rw [ModAlg.rightUnitor_hom_eq]; rfl

/-- The underlying map of the associator of `⊗` is the associator of `ModuleCat k`. -/
theorem modAlg_tensorAssociator_hom_hom {E F : AlgCat.{u} k} (M : Hor A B) (N : Hor C D) (P : Hor E F) :
    (modAlgTensorAssociator M N P).hom.hom =
      (α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X).hom := rfl

/-- The underlying map of the braiding of `⊗` is the braiding of `ModuleCat k`. -/
theorem modAlg_tensorBraiding_hom_hom (M : Hor A B) (N : Hor C D) :
    (modAlgTensorBraiding M N).hom.hom = (β_ (ModHor.toBimod M).X (ModHor.toBimod N).X).hom := rfl

/-- The projection formula of the interchange isomorphism: after the projection `π` of the restricted coequalizer
`(M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂)`, the underlying map of `x` is `tensorμ ≫ (π₁ ⊗ π₂)` (`π_restrictTensorBimodHomAux` and
`π_interchangeHom`); every `π_interchangeHom` step of the `mod_*` proofs becomes this lemma. -/
@[reassoc]
theorem modAlg_π_interchangeHom (M₁ : Bimod (inverse.obj A₁) (inverse.obj A₂))
    (N₁ : Bimod (inverse.obj B₁) (inverse.obj B₂)) (M₂ : Bimod (inverse.obj A₂) (inverse.obj A₃))
    (N₂ : Bimod (inverse.obj B₂) (inverse.obj B₃)) :
    coequalizer.π ((modAlgTensorBimod M₁ N₁).actRight ▷ (modAlgTensorBimod M₂ N₂).X)
        ((α_ (modAlgTensorBimod M₁ N₁).X (inverse.obj (A₂ ⊗ B₂)).X (modAlgTensorBimod M₂ N₂).X).hom ≫
          ((modAlgTensorBimod M₁ N₁).X ◁ (modAlgTensorBimod M₂ N₂).actLeft)) ≫
        restrictTensorBimodHomAux (μinv A₁ B₁) (μinv A₂ B₂) (μinv A₃ B₃) (externalTensor M₁ N₁) (externalTensor M₂ N₂) ≫
          interchangeHom M₁ N₁ M₂ N₂ =
      tensorμ M₁.X N₁.X M₂.X N₂.X ≫
        (coequalizer.π (M₁.actRight ▷ M₂.X) ((α_ M₁.X (inverse.obj A₂).X M₂.X).hom ≫ (M₁.X ◁ M₂.actLeft)) ⊗ₘ
          coequalizer.π (N₁.actRight ▷ N₂.X) ((α_ N₁.X (inverse.obj B₂).X N₂.X).hom ≫ (N₁.X ◁ N₂.actLeft))) := by
  rw [← Category.assoc, π_restrictTensorBimodHomAux, π_interchangeHom]

/-- The unit `U_k = regular (G k)` of `Mod_alg(k)` acts on itself by the multiplication of `G k`, which is the left unitor of
`𝟙_ (ModuleCat k)` (`inverse_tensorUnit_mul`): the reading of `(regular (𝟙_ (Mon C))).actLeft = (λ_ (𝟙_ C)).hom` of the
`mod_*` proofs, propositional here. -/
theorem modAlg_unit_actLeft :
    (ModHor.toBimod (unit (𝟙_ (AlgCat.{u} k)))).actLeft = (λ_ (𝟙_ (ModuleCat.{u} k))).hom := by
  show μ[(inverse.obj (𝟙_ (AlgCat.{u} k))).X] = _
  rw [← inverse_tensorUnit_mul]
  rfl

/-- `x` is natural in all squares (the field `interchange_naturality`; node step 4). **Proof.** `Square.ext`, then
`coequalizer.hom_ext` after `π` of the restricted coequalizer of `(M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂)`. Left side: `π ≫ ((α₁ ⊗ β₁) ⊙ (α₂ ⊗ β₂)).hom
≫ x'.hom = ((α₁.hom ⊗ β₁.hom) ⊗ (α₂.hom ⊗ β₂.hom)) ≫ π' ≫ x'.hom` (`Square.π_hcomp_hom`, then `π_restrictTensorBimodHomAux`) `=
((α₁ ⊗ β₁) ⊗ (α₂ ⊗ β₂)) ≫ tensorμ ≫ (π₁' ⊗ π₂')` (`π_interchangeHom`). Right side: `π ≫ x.hom ≫ ((α₁ ⊙ α₂) ⊗ (β₁ ⊙ β₂)).hom =
tensorμ ≫ (π₁ ⊗ π₂) ≫ ((α₁ ⊙ α₂).hom ⊗ (β₁ ⊙ β₂).hom) = tensorμ ≫ ((α₁.hom ⊗ α₂.hom) ⊗ (β₁.hom ⊗ β₂.hom)) ≫ (π₁' ⊗ π₂')`
(`π_restrictTensorBimodHomAux`, `π_interchangeHom`, `tensorHom_comp_tensorHom`, `Square.π_hcomp_hom` twice). The two agree by
`tensorμ_natural`: the proof of `mod_interchange_naturality` with one `π_restrictTensorBimodHomAux` step on each side. -/
theorem modAlg_interchange_naturality {A₁' A₂' A₃' B₁' B₂' B₃' : AlgCat.{u} k}
    {f₁ : A₁ ⟶ A₁'} {f₂ : A₂ ⟶ A₂'} {f₃ : A₃ ⟶ A₃'} {g₁ : B₁ ⟶ B₁'} {g₂ : B₂ ⟶ B₂'} {g₃ : B₃ ⟶ B₃'}
    {M₁ : Hor A₁ A₂} {M₂ : Hor A₂ A₃} {N₁ : Hor B₁ B₂} {N₂ : Hor B₂ B₃}
    {M₁' : Hor A₁' A₂'} {M₂' : Hor A₂' A₃'} {N₁' : Hor B₁' B₂'} {N₂' : Hor B₂' B₃'}
    (α₁ : Sq f₁ f₂ M₁ M₁') (α₂ : Sq f₂ f₃ M₂ M₂') (β₁ : Sq g₁ g₂ N₁ N₁') (β₂ : Sq g₂ g₃ N₂ N₂') :
    vcomp (hcompSq (modAlgTensorSq α₁ β₁ rfl rfl) (modAlgTensorSq α₂ β₂ rfl rfl))
        (modAlgInterchange M₁' N₁' M₂' N₂').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (modAlgInterchange M₁ N₁ M₂ N₂).hom (modAlgTensorSq (hcompSq α₁ α₂) (hcompSq β₁ β₂) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_vcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, Category.assoc]
  rw [Square.π_hcomp_hom_assoc, modAlg_π_interchangeHom, modAlg_π_interchangeHom_assoc]
  simp only [modAlgTensorSq_hom]
  rw [tensorHom_comp_tensorHom, Square.π_hcomp_hom, Square.π_hcomp_hom, ← tensorHom_comp_tensorHom,
    ← Category.assoc, tensorμ_natural, Category.assoc]

/-- (4a), the associativity axiom of the double functor `⊗` (the field `interchange_associator`; node step 4). **Proof.**
`Square.ext`; both sides are maps out of the restricted coequalizer `((M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂)) ⊙ (M₃ ⊗ N₃)`, so
`coequalizer.hom_ext` twice (the outer coequalizer, then the inner one under `− ▷ (M₃ ⊗ N₃).X`, through
`π_tensor_id_actRight`/`Square.π_hcomp_hom`); after `ModAlg.idSq_eq`, `ModAlg.associator_hom_eq` (the associator of `⊙` is
Mathlib's `associatorBimod`, whose `hom` after `π ▷ _ ≫ π` is `π ≫ π` rebracketed, `Bimod.AssociatorBimod.hom`) and
`π_restrictTensorBimodHomAux` on each coequalizer, the two sides are those of `mod_interchange_associator` after its projections
(`π_interchangeHom`, `tensorμ` on three factors): `tensor_associativity` of `Cattrace.Monoidal.TensorMuAssociativityInv`. -/
theorem modAlg_interchange_associator (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃)
    (M₃ : Hor A₃ A₄) (N₃ : Hor B₃ B₄) :
    gcomp (hcompSq (modAlgInterchange M₁ N₁ M₂ N₂).hom (idSq (modAlgTensorHor M₃ N₃)))
        (gcomp (modAlgInterchange (hcomp M₁ M₂) (hcomp N₁ N₂) M₃ N₃).hom
          (modAlgTensorSq (DoubleCategory.associator M₁ M₂ M₃).hom (DoubleCategory.associator N₁ N₂ N₃).hom
            (MonoidalCategory.id_tensorHom_id A₁ B₁) (MonoidalCategory.id_tensorHom_id A₄ B₄))) =
      gcomp (DoubleCategory.associator (modAlgTensorHor M₁ N₁) (modAlgTensorHor M₂ N₂) (modAlgTensorHor M₃ N₃)).hom
        (gcomp (hcompSq (idSq (modAlgTensorHor M₁ N₁)) (modAlgInterchange M₂ N₂ M₃ N₃).hom)
          (modAlgInterchange M₁ N₁ (hcomp M₂ M₃) (hcomp N₂ N₃)).hom) := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_gcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, modAlg_associator_hom_hom,
    Category.assoc]
  rw [Square.π_hcomp_hom_assoc, modAlg_π_interchangeHom_assoc]
  erw [Square.π_associatorBimod_hom_hom_assoc]
  refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  simp only [modAlgInterchange_hom_hom, modAlg_idSq_hom, modAlgTensorSq_hom, modAlg_associator_hom_hom]
  -- the left side
  slice_lhs 1 2 => rw [tensorHom_id, ← comp_whiskerRight, modAlg_π_interchangeHom, comp_whiskerRight]
  slice_lhs 2 3 => erw [tensorμ_natural_left]
  slice_lhs 3 5 =>
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    erw [Square.π_associatorBimod_hom_hom (ModHor.toBimod M₁) (ModHor.toBimod M₂) (ModHor.toBimod M₃),
      Square.π_associatorBimod_hom_hom (ModHor.toBimod N₁) (ModHor.toBimod N₂) (ModHor.toBimod N₃)]
    rw [Square.whiskerRight_π_homAux, Square.whiskerRight_π_homAux]
  conv_lhs => arg 2; arg 2; rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  slice_lhs 1 3 => erw [tensor_associativity]
  -- the right side
  slice_rhs 1 2 => erw [Square.whiskerRight_π_homAux]
  slice_rhs 3 4 => erw [Square.π_hcomp_hom]
  simp only [modAlg_idSq_hom, modAlgInterchange_hom_hom]
  slice_rhs 4 6 => rw [modAlg_π_interchangeHom]
  slice_rhs 2 3 => rw [id_tensorHom, ← whiskerLeft_comp, modAlg_π_interchangeHom, whiskerLeft_comp]
  slice_rhs 3 4 => erw [tensorμ_natural_right]
  simp only [Category.assoc]
  try rfl

/-- (4b), the right unit axiom of the double functor `⊗` (the field `interchange_rightUnitor`; node step 4). **Proof.**
`Square.ext` and `coequalizer.hom_ext` after `π` of `(M ⊗ N) ⊙ U_{B ⊗ D}`; `ModAlg.idSq_eq`, `ModAlg.rightUnitor_hom_eq`
(`rightUnitorBimod`, whose `hom` after `π` is the right action), `Square.π_hcomp_hom` with `u = 𝟙`,
`π_restrictTensorBimodHomAux`, `π_interchangeHom`: the left side is `tensorμ ≫ (π₁ ⊗ π₂) ≫ (r_M ⊗ r_N) = tensorμ ≫ (actRight_M ⊗
actRight_N)`, the right side `(M ⊗ N).actRight` of the restricted external tensor, which is `tensorμ ≫ (actRight ⊗ actRight)` by
`modAlgTensorBimod_actRight`: the proof of `mod_interchange_rightUnitor`. -/
theorem modAlg_interchange_rightUnitor (M : Hor A B) (N : Hor C D) :
    gcomp (hcompSq (idSq (modAlgTensorHor M N)) (modAlgUnitInterchange B D).hom)
        (gcomp (modAlgInterchange M N (unit B) (unit D)).hom
          (modAlgTensorSq (DoubleCategory.rightUnitor M).hom (DoubleCategory.rightUnitor N).hom
            (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D))) =
      (DoubleCategory.rightUnitor (modAlgTensorHor M N)).hom := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_gcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, modAlg_rightUnitor_hom_hom,
    Category.assoc]
  rw [Square.π_hcomp_hom_assoc, modAlg_π_interchangeHom_assoc]
  simp only [modAlg_idSq_hom, modAlgUnitInterchange_hom_hom, modAlgTensorSq_hom, modAlg_rightUnitor_hom_hom]
  rw [tensorHom_comp_tensorHom]
  erw [Square.π_rightUnitorBimod_hom_hom, Square.π_rightUnitorBimod_hom_hom, Square.π_rightUnitorBimod_hom_hom]
  rw [modAlgTensorBimod_actRight]
  show (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ (ModHor.toBimod M).X (ModHor.toBimod N).X (inverse.obj B).X (inverse.obj D).X ≫
      ((ModHor.toBimod M).actRight ⊗ₘ (ModHor.toBimod N).actRight) =
    tensorμ (ModHor.toBimod M).X (ModHor.toBimod N).X (inverse.obj B).X (inverse.obj D).X ≫
      ((ModHor.toBimod M).actRight ⊗ₘ (ModHor.toBimod N).actRight)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- (4c), the left unit axiom of the double functor `⊗` (the field `interchange_leftUnitor`; node step 4). **Proof.** As
(4b) with `U_{A ⊗ C} ⊙ (M ⊗ N)`, `ModAlg.leftUnitor_hom_eq` (`leftUnitorBimod`, the left action after `π`) and
`modAlgTensorBimod_actLeft`: the proof of `mod_interchange_leftUnitor`. -/
theorem modAlg_interchange_leftUnitor (M : Hor A B) (N : Hor C D) :
    gcomp (hcompSq (modAlgUnitInterchange A C).hom (idSq (modAlgTensorHor M N)))
        (gcomp (modAlgInterchange (unit A) (unit C) M N).hom
          (modAlgTensorSq (DoubleCategory.leftUnitor M).hom (DoubleCategory.leftUnitor N).hom
            (MonoidalCategory.id_tensorHom_id A C) (MonoidalCategory.id_tensorHom_id B D))) =
      (DoubleCategory.leftUnitor (modAlgTensorHor M N)).hom := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_gcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, modAlg_leftUnitor_hom_hom,
    Category.assoc]
  rw [Square.π_hcomp_hom_assoc, modAlg_π_interchangeHom_assoc]
  simp only [modAlg_idSq_hom, modAlgUnitInterchange_hom_hom, modAlgTensorSq_hom, modAlg_leftUnitor_hom_hom]
  rw [tensorHom_comp_tensorHom]
  erw [Square.π_leftUnitorBimod_hom_hom, Square.π_leftUnitorBimod_hom_hom, Square.π_leftUnitorBimod_hom_hom]
  rw [modAlgTensorBimod_actLeft]
  show (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ (inverse.obj A).X (inverse.obj C).X (ModHor.toBimod M).X (ModHor.toBimod N).X ≫
      ((ModHor.toBimod M).actLeft ⊗ₘ (ModHor.toBimod N).actLeft) =
    tensorμ (inverse.obj A).X (inverse.obj C).X (ModHor.toBimod M).X (ModHor.toBimod N).X ≫
      ((ModHor.toBimod M).actLeft ⊗ₘ (ModHor.toBimod N).actLeft)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- (5a), the associator of `⊗` as a transformation of double categories (the field `tensorAssociator_interchange`; node
step 4). **Proof.** `Square.ext`, `coequalizer.hom_ext` after `π` of `((M₁ ⊗ N₁) ⊗ P₁) ⊙ ((M₂ ⊗ N₂) ⊗ P₂)`; `ModAlg.idSq_eq`,
`π_restrictTensorBimodHomAux` on each of the three restricted coequalizers, `π_interchangeHom`, `Square.π_hcomp_hom`: the
left side is `tensorμ ≫ ((tensorμ ≫ (π₁ ⊗ π₂)) ⊗ π₃) ≫ α_`, the right side `(α_ ⊗ α_) ≫ tensorμ ≫ (π₁ ⊗ (tensorμ ≫ (π₂ ⊗ π₃)))`,
equal by `associator_naturality` and `associator_monoidal` (identity (iv)): the proof of `mod_tensorAssociator_interchange`. -/
theorem modAlg_tensorAssociator_interchange (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (P₁ : Hor C₁ C₂)
    (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) (P₂ : Hor C₂ C₃) :
    vcomp (gcomp (modAlgInterchange (modAlgTensorHor M₁ N₁) P₁ (modAlgTensorHor M₂ N₂) P₂).hom
          (modAlgTensorSq (modAlgInterchange M₁ N₁ M₂ N₂).hom (idSq (hcomp P₁ P₂))
            (MonoidalCategory.id_tensorHom_id (A₁ ⊗ B₁) C₁) (MonoidalCategory.id_tensorHom_id (A₃ ⊗ B₃) C₃)))
        (modAlgTensorAssociator (hcomp M₁ M₂) (hcomp N₁ N₂) (hcomp P₁ P₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (modAlgTensorAssociator M₁ N₁ P₁).hom (modAlgTensorAssociator M₂ N₂ P₂).hom)
        (gcomp (modAlgInterchange M₁ (modAlgTensorHor N₁ P₁) M₂ (modAlgTensorHor N₂ P₂)).hom
          (modAlgTensorSq (idSq (hcomp M₁ M₂)) (modAlgInterchange N₁ P₁ N₂ P₂).hom
            (MonoidalCategory.id_tensorHom_id A₁ (B₁ ⊗ C₁)) (MonoidalCategory.id_tensorHom_id A₃ (B₃ ⊗ C₃))))
        (Category.comp_id _) (Category.comp_id _) := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_vcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, modAlg_tensorAssociator_hom_hom,
    Category.assoc]
  rw [modAlg_π_interchangeHom_assoc, Square.π_hcomp_hom_assoc, modAlg_π_interchangeHom_assoc]
  simp only [modAlgTensorSq_hom, modAlg_idSq_hom, modAlgInterchange_hom_hom, modAlg_tensorAssociator_hom_hom]
  slice_lhs 2 3 => erw [tensorHom_comp_tensorHom, modAlg_π_interchangeHom, Category.comp_id]
  slice_lhs 2 3 => rw [tensorHom_def, comp_whiskerRight]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← tensorHom_def]
  slice_lhs 3 4 => erw [MonoidalCategory.associator_naturality]
  slice_rhs 3 4 => erw [tensorHom_comp_tensorHom, Category.comp_id, modAlg_π_interchangeHom]
  conv_rhs => arg 2; arg 2; rw [tensorHom_def', whiskerLeft_comp]
  simp only [Category.assoc]
  slice_rhs 4 5 => rw [← tensorHom_def']
  slice_lhs 1 3 => erw [associator_monoidal]
  simp only [Category.assoc]
  try rfl

/-- (6a), the right unitor of `⊗` as a transformation (the field `tensorRightUnitor_interchange`; node step 4). **Proof.**
`Square.ext`, `coequalizer.hom_ext` after `π` of `(M ⊗ U_k) ⊙ (N ⊗ U_k)`; `ModAlg.idSq_eq`, `ModAlg.leftUnitor_hom_eq` for
`l_{U_k} : U_k ⊙ U_k ≅ U_k` (the multiplication of `G k` after `π`, `inverse_tensorUnit_mul`), `π_restrictTensorBimodHomAux`,
`π_interchangeHom`, `Square.π_hcomp_hom`: the left side is `tensorμ ≫ (π ⊗ μ_k) ≫ ρ_`, the right side `(ρ_ ⊗ ρ_) ≫ π`, equal by
`rightUnitor_naturality` and `rightUnitor_monoidal` (identity (vi)): the proof of `mod_tensorRightUnitor_interchange`. -/
theorem modAlg_tensorRightUnitor_interchange (M : Hor A B) (N : Hor B C) :
    vcomp (gcomp (modAlgInterchange M (unit (𝟙_ (AlgCat.{u} k))) N (unit (𝟙_ (AlgCat.{u} k)))).hom
          (modAlgTensorSq (idSq (hcomp M N)) (DoubleCategory.leftUnitor (unit (𝟙_ (AlgCat.{u} k)))).hom
            (MonoidalCategory.id_tensorHom_id A (𝟙_ (AlgCat.{u} k)))
            (MonoidalCategory.id_tensorHom_id C (𝟙_ (AlgCat.{u} k)))))
        (modAlgTensorRightUnitor (hcomp M N)).hom (Category.id_comp _) (Category.id_comp _) =
      hcompSq (modAlgTensorRightUnitor M).hom (modAlgTensorRightUnitor N).hom := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_vcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, Category.assoc]
  rw [modAlg_π_interchangeHom_assoc, Square.π_hcomp_hom]
  simp only [modAlgTensorSq_hom, modAlg_idSq_hom, modAlg_leftUnitor_hom_hom]
  slice_lhs 2 3 => erw [tensorHom_comp_tensorHom, Category.comp_id, Square.π_leftUnitorBimod_hom_hom]
  rw [modAlg_unit_actLeft]
  show tensorμ (ModHor.toBimod M).X (𝟙_ (ModuleCat.{u} k)) (ModHor.toBimod N).X (𝟙_ (ModuleCat.{u} k)) ≫
      (coequalizer.π ((ModHor.toBimod M).actRight ▷ (ModHor.toBimod N).X)
          ((α_ (ModHor.toBimod M).X (inverse.obj B).X (ModHor.toBimod N).X).hom ≫
            ((ModHor.toBimod M).X ◁ (ModHor.toBimod N).actLeft)) ⊗ₘ (λ_ (𝟙_ (ModuleCat.{u} k))).hom) ≫
        (ρ_ ((ModHor.toBimod M).tensorBimod (ModHor.toBimod N)).X).hom =
    ((ρ_ (ModHor.toBimod M).X).hom ⊗ₘ (ρ_ (ModHor.toBimod N).X).hom) ≫
      coequalizer.π ((ModHor.toBimod M).actRight ▷ (ModHor.toBimod N).X)
        ((α_ (ModHor.toBimod M).X (inverse.obj B).X (ModHor.toBimod N).X).hom ≫
          ((ModHor.toBimod M).X ◁ (ModHor.toBimod N).actLeft))
  rw [rightUnitor_monoidal, tensorHom_def']
  simp only [Category.assoc]
  erw [MonoidalCategory.rightUnitor_naturality]

/-- (6c), the left unitor of `⊗` as a transformation (the field `tensorLeftUnitor_interchange`; node step 4). **Proof.** As
(6a) with `(U_k ⊗ M) ⊙ (U_k ⊗ N)`, `leftUnitor_naturality` and `leftUnitor_monoidal` (identity (v)): the proof of
`mod_tensorLeftUnitor_interchange`. -/
theorem modAlg_tensorLeftUnitor_interchange (M : Hor A B) (N : Hor B C) :
    vcomp (gcomp (modAlgInterchange (unit (𝟙_ (AlgCat.{u} k))) M (unit (𝟙_ (AlgCat.{u} k))) N).hom
          (modAlgTensorSq (DoubleCategory.leftUnitor (unit (𝟙_ (AlgCat.{u} k)))).hom (idSq (hcomp M N))
            (MonoidalCategory.id_tensorHom_id (𝟙_ (AlgCat.{u} k)) A)
            (MonoidalCategory.id_tensorHom_id (𝟙_ (AlgCat.{u} k)) C)))
        (modAlgTensorLeftUnitor (hcomp M N)).hom (Category.id_comp _) (Category.id_comp _) =
      hcompSq (modAlgTensorLeftUnitor M).hom (modAlgTensorLeftUnitor N).hom := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_vcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, Category.assoc]
  rw [modAlg_π_interchangeHom_assoc, Square.π_hcomp_hom]
  simp only [modAlgTensorSq_hom, modAlg_idSq_hom, modAlg_leftUnitor_hom_hom]
  slice_lhs 2 3 => erw [tensorHom_comp_tensorHom, Category.comp_id, Square.π_leftUnitorBimod_hom_hom]
  rw [modAlg_unit_actLeft]
  show tensorμ (𝟙_ (ModuleCat.{u} k)) (ModHor.toBimod M).X (𝟙_ (ModuleCat.{u} k)) (ModHor.toBimod N).X ≫
      ((λ_ (𝟙_ (ModuleCat.{u} k))).hom ⊗ₘ
        coequalizer.π ((ModHor.toBimod M).actRight ▷ (ModHor.toBimod N).X)
          ((α_ (ModHor.toBimod M).X (inverse.obj B).X (ModHor.toBimod N).X).hom ≫
            ((ModHor.toBimod M).X ◁ (ModHor.toBimod N).actLeft))) ≫
        (λ_ ((ModHor.toBimod M).tensorBimod (ModHor.toBimod N)).X).hom =
    ((λ_ (ModHor.toBimod M).X).hom ⊗ₘ (λ_ (ModHor.toBimod N).X).hom) ≫
      coequalizer.π ((ModHor.toBimod M).actRight ▷ (ModHor.toBimod N).X)
        ((α_ (ModHor.toBimod M).X (inverse.obj B).X (ModHor.toBimod N).X).hom ≫
          ((ModHor.toBimod M).X ◁ (ModHor.toBimod N).actLeft))
  rw [leftUnitor_monoidal, tensorHom_def]
  simp only [Category.assoc]
  erw [MonoidalCategory.leftUnitor_naturality]

/-- (9a), the braiding as a transformation `⊗ ⇒ ⊗ ∘ τ` (the field `tensorBraiding_interchange`; node step 4). **Proof.**
`Square.ext`, `coequalizer.hom_ext` after `π` of `(M₁ ⊗ N₁) ⊙ (M₂ ⊗ N₂)`; `π_restrictTensorBimodHomAux`, `π_interchangeHom`,
`Square.π_hcomp_hom`: the left side is `tensorμ ≫ (π₁ ⊗ π₂) ≫ β_ = tensorμ ≫ β_ ≫ (π₂ ⊗ π₁)` (`braiding_naturality`), the right
side `(β_ ⊗ β_) ≫ tensorμ ≫ (π₂ ⊗ π₁)`, equal by `Cattrace.tensorμ_braiding`: the proof of `mod_tensorBraiding_interchange`. -/
theorem modAlg_tensorBraiding_interchange (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) :
    vcomp (modAlgInterchange M₁ N₁ M₂ N₂).hom (modAlgTensorBraiding (hcomp M₁ M₂) (hcomp N₁ N₂)).hom
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcompSq (modAlgTensorBraiding M₁ N₁).hom (modAlgTensorBraiding M₂ N₂).hom)
        (modAlgInterchange N₁ M₁ N₂ M₂).hom (Category.comp_id _) (Category.comp_id _) := by
  refine Square.ext ?_
  apply coequalizer.hom_ext
  simp only [modAlg_vcomp_hom, ModAlg.hcompSq_def, modAlgInterchange_hom_hom, modAlg_tensorBraiding_hom_hom,
    Category.assoc]
  rw [modAlg_π_interchangeHom_assoc]
  erw [BraidedCategory.braiding_naturality]
  rw [Square.π_hcomp_hom_assoc]
  simp only [modAlg_tensorBraiding_hom_hom]
  rw [modAlg_π_interchangeHom, ← Category.assoc, tensorμ_braiding, Category.assoc]

end InterchangeAxioms

/-! ## §8 The instances (node step 5) -/

/-- **`Mod_alg(k)` is a monoidal double category** (Shulman Example 2.10 for `k`-algebras; node
`lem_mod_alg_double_category_symmetric_monoidal`, items (1)-(6)): `⊗` on 1-cells the restricted external tensor
`modAlgTensorHor`, on squares `modAlgTensorSq`, the constraints of `D₁` those of `ModuleCat k` as squares over `G` of the
constraints of `AlgCat k`, `x = modAlgInterchange`, `u = modAlgUnitInterchange`; every axiom a named theorem `modAlg_*`. -/
noncomputable instance modAlgDoubleCategoryMonoidal : MonoidalDoubleCategory (AlgCat.{u} k) where
  tensorHor M N := modAlgTensorHor M N
  tensorSq α β := fun {_h _l} hf hg => modAlgTensorSq α β hf hg
  tensorSq_id M N := modAlg_tensorSq_id M N
  tensorSq_vcomp α α' β β' hf hg hf' hg' := fun {_h _l} w₁ w₂ w₁' w₂' =>
    modAlg_tensorSq_vcomp α α' β β' hf hg hf' hg' w₁ w₂ w₁' w₂'
  tensorAssociator M N P := modAlgTensorAssociator M N P
  tensorLeftUnitor M := modAlgTensorLeftUnitor M
  tensorRightUnitor M := modAlgTensorRightUnitor M
  tensorAssociator_naturality α β γ := fun {_h _l} w₁ w₂ w₁' w₂' =>
    modAlg_tensorAssociator_naturality α β γ w₁ w₂ w₁' w₂'
  tensorLeftUnitor_naturality α := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensorLeftUnitor_naturality α w₁ w₂ w₁' w₂'
  tensorRightUnitor_naturality α := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensorRightUnitor_naturality α w₁ w₂ w₁' w₂'
  tensor_pentagon M N P Q := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensor_pentagon M N P Q w₁ w₂ w₁' w₂'
  tensor_triangle M N := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensor_triangle M N w₁ w₂ w₁' w₂'
  interchange M₁ N₁ M₂ N₂ := modAlgInterchange M₁ N₁ M₂ N₂
  unitInterchange A B := modAlgUnitInterchange A B
  interchange_naturality α₁ α₂ β₁ β₂ := modAlg_interchange_naturality α₁ α₂ β₁ β₂
  unitInterchange_naturality f g := modAlg_unitInterchange_naturality f g
  interchange_associator M₁ N₁ M₂ N₂ M₃ N₃ := modAlg_interchange_associator M₁ N₁ M₂ N₂ M₃ N₃
  interchange_rightUnitor M N := modAlg_interchange_rightUnitor M N
  interchange_leftUnitor M N := modAlg_interchange_leftUnitor M N
  tensorAssociator_interchange M₁ N₁ P₁ M₂ N₂ P₂ := modAlg_tensorAssociator_interchange M₁ N₁ P₁ M₂ N₂ P₂
  tensorAssociator_unitInterchange A B C := modAlg_tensorAssociator_unitInterchange A B C
  tensorRightUnitor_interchange M N := modAlg_tensorRightUnitor_interchange M N
  tensorRightUnitor_unitInterchange A := modAlg_tensorRightUnitor_unitInterchange A
  tensorLeftUnitor_interchange M N := modAlg_tensorLeftUnitor_interchange M N
  tensorLeftUnitor_unitInterchange A := modAlg_tensorLeftUnitor_unitInterchange A

/-- **`Mod_alg(k)` is a symmetric monoidal double category** (Shulman Example 2.10 for `k`-algebras; node
`lem_mod_alg_double_category_symmetric_monoidal`, items (7)-(10)): the braiding of `D₁` is `β_ M.X N.X` as a square over the
braiding of `AlgCat k` (`modAlgTensorBraiding`); the carrier of `thm_morita_symmetric_monoidal`. -/
noncomputable instance modAlgDoubleCategorySymmetricMonoidal : SymmetricMonoidalDoubleCategory (AlgCat.{u} k) where
  tensorBraiding M N := modAlgTensorBraiding M N
  tensorBraiding_naturality α β := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensorBraiding_naturality α β w₁ w₂ w₁' w₂'
  tensor_hexagon_forward M N P := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensor_hexagon_forward M N P w₁ w₂ w₁' w₂'
  tensor_hexagon_reverse M N P := fun {_h _l} w₁ w₂ w₁' w₂' => modAlg_tensor_hexagon_reverse M N P w₁ w₂ w₁' w₂'
  tensor_symmetry M N := modAlg_tensor_symmetry M N
  tensorBraiding_interchange M₁ N₁ M₂ N₂ := modAlg_tensorBraiding_interchange M₁ N₁ M₂ N₂
  tensorBraiding_unitInterchange A B := modAlg_tensorBraiding_unitInterchange A B

/-! ## §9 The structure read in `Mod(ModuleCat k)` and in Mathlib (`rfl` lemmas, not `simp` lemmas; G4's convention) -/

namespace ModAlg

variable {A B C D E F : AlgCat.{u} k}

/-- The tensor of 1-cells is the restricted external tensor. -/
theorem tensorHor_def (M : Hor A B) (N : Hor C D) :
    MonoidalDoubleCategory.tensorHor M N = modAlgTensorHor M N := rfl

/-- The tensor of 1-cells, as Mathlib's bimodule: `restrict μ⁻¹ μ⁻¹ (M ⊠ N)`. -/
theorem tensorHor_eq_restrict (M : Hor A B) (N : Hor C D) :
    MonoidalDoubleCategory.tensorHor M N =
      ModHor.of (Cattrace.Bimod.restrict (μinv A C) (μinv B D)
        (externalTensor (ModHor.toBimod M) (ModHor.toBimod N))) := rfl

/-- The underlying `k`-module of `M ⊗ N` is `M.X ⊗ N.X`. -/
theorem tensorHor_X (M : Hor A B) (N : Hor C D) :
    (ModHor.toBimod (MonoidalDoubleCategory.tensorHor M N)).X = (ModHor.toBimod M).X ⊗ (ModHor.toBimod N).X := rfl

/-- The tensor of squares is `modAlgTensorSq`. -/
theorem tensorSq_def {A' B' C' D' : AlgCat.{u} k} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} (α : Sq f g M M') (β : Sq f' g' N N')
    {h : A ⊗ C ⟶ A' ⊗ C'} {l : B ⊗ D ⟶ B' ⊗ D'} (hf : f ⊗ₘ f' = h) (hg : g ⊗ₘ g' = l) :
    MonoidalDoubleCategory.tensorSq α β hf hg = modAlgTensorSq α β hf hg := rfl

/-- The underlying map of `α ⊗ β` is `α.hom ⊗ₘ β.hom`. -/
theorem tensorSq_hom {A' B' C' D' : AlgCat.{u} k} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'} {g' : D ⟶ D'}
    {M : Hor A B} {M' : Hor A' B'} {N : Hor C D} {N' : Hor C' D'} (α : Sq f g M M') (β : Sq f' g' N N')
    {h : A ⊗ C ⟶ A' ⊗ C'} {l : B ⊗ D ⟶ B' ⊗ D'} (hf : f ⊗ₘ f' = h) (hg : g ⊗ₘ g' = l) :
    (MonoidalDoubleCategory.tensorSq α β hf hg).hom = α.hom ⊗ₘ β.hom := rfl

theorem tensorAssociator_def (M : Hor A B) (N : Hor C D) (P : Hor E F) :
    MonoidalDoubleCategory.tensorAssociator M N P = modAlgTensorAssociator M N P := rfl

/-- The underlying map of `a_⊗` is the associator of `ModuleCat k`. -/
theorem tensorAssociator_hom_hom (M : Hor A B) (N : Hor C D) (P : Hor E F) :
    (MonoidalDoubleCategory.tensorAssociator M N P).hom.hom =
      (α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X).hom := rfl

theorem tensorAssociator_inv_hom (M : Hor A B) (N : Hor C D) (P : Hor E F) :
    (MonoidalDoubleCategory.tensorAssociator M N P).inv.hom =
      (α_ (ModHor.toBimod M).X (ModHor.toBimod N).X (ModHor.toBimod P).X).inv := rfl

theorem tensorLeftUnitor_def (M : Hor A B) : MonoidalDoubleCategory.tensorLeftUnitor M = modAlgTensorLeftUnitor M := rfl

/-- The underlying map of `l_⊗` is the left unitor of `ModuleCat k`. -/
theorem tensorLeftUnitor_hom_hom (M : Hor A B) :
    (MonoidalDoubleCategory.tensorLeftUnitor M).hom.hom = (λ_ (ModHor.toBimod M).X).hom := rfl

theorem tensorLeftUnitor_inv_hom (M : Hor A B) :
    (MonoidalDoubleCategory.tensorLeftUnitor M).inv.hom = (λ_ (ModHor.toBimod M).X).inv := rfl

theorem tensorRightUnitor_def (M : Hor A B) : MonoidalDoubleCategory.tensorRightUnitor M = modAlgTensorRightUnitor M := rfl

/-- The underlying map of `r_⊗` is the right unitor of `ModuleCat k`. -/
theorem tensorRightUnitor_hom_hom (M : Hor A B) :
    (MonoidalDoubleCategory.tensorRightUnitor M).hom.hom = (ρ_ (ModHor.toBimod M).X).hom := rfl

theorem tensorRightUnitor_inv_hom (M : Hor A B) :
    (MonoidalDoubleCategory.tensorRightUnitor M).inv.hom = (ρ_ (ModHor.toBimod M).X).inv := rfl

theorem tensorBraiding_def (M : Hor A B) (N : Hor C D) :
    SymmetricMonoidalDoubleCategory.tensorBraiding M N = modAlgTensorBraiding M N := rfl

/-- The underlying map of `s_⊗` is the braiding of `ModuleCat k`. -/
theorem tensorBraiding_hom_hom (M : Hor A B) (N : Hor C D) :
    (SymmetricMonoidalDoubleCategory.tensorBraiding M N).hom.hom =
      (β_ (ModHor.toBimod M).X (ModHor.toBimod N).X).hom := rfl

theorem tensorBraiding_inv_hom (M : Hor A B) (N : Hor C D) :
    (SymmetricMonoidalDoubleCategory.tensorBraiding M N).inv.hom =
      (β_ (ModHor.toBimod M).X (ModHor.toBimod N).X).inv := rfl

theorem unitInterchange_def (A B : AlgCat.{u} k) :
    MonoidalDoubleCategory.unitInterchange A B = modAlgUnitInterchange A B := rfl

/-- The underlying map of `u_{A,B}` is the identity of `A ⊗_k B`. -/
theorem unitInterchange_hom_hom (A B : AlgCat.{u} k) :
    (MonoidalDoubleCategory.unitInterchange A B).hom.hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

theorem unitInterchange_inv_hom (A B : AlgCat.{u} k) :
    (MonoidalDoubleCategory.unitInterchange A B).inv.hom = 𝟙 ((inverse.obj A).X ⊗ (inverse.obj B).X) := rfl

variable {A₁ A₂ A₃ B₁ B₂ B₃ : AlgCat.{u} k}

theorem interchange_def (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) :
    MonoidalDoubleCategory.interchange M₁ N₁ M₂ N₂ = modAlgInterchange M₁ N₁ M₂ N₂ := rfl

/-- The underlying map of `x`: the identity on the coequalizers (`restrictTensorBimodHomAux`) then `Mod`'s `interchangeHom`. -/
theorem interchange_hom_hom (M₁ : Hor A₁ A₂) (N₁ : Hor B₁ B₂) (M₂ : Hor A₂ A₃) (N₂ : Hor B₂ B₃) :
    (MonoidalDoubleCategory.interchange M₁ N₁ M₂ N₂).hom.hom =
      restrictTensorBimodHomAux (μinv A₁ B₁) (μinv A₂ B₂) (μinv A₃ B₃)
          (externalTensor (ModHor.toBimod M₁) (ModHor.toBimod N₁)) (externalTensor (ModHor.toBimod M₂) (ModHor.toBimod N₂)) ≫
        interchangeHom (ModHor.toBimod M₁) (ModHor.toBimod N₁) (ModHor.toBimod M₂) (ModHor.toBimod N₂) := rfl

end ModAlg

end

end Cattrace.Bimod
