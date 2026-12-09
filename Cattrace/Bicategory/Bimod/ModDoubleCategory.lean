import Cattrace.DoubleCategory.Basic
import Cattrace.DoubleCategory.Horizontal
import Cattrace.Bicategory.Bimod.ModSquareHComp
import Cattrace.Bicategory.Bimod.ModConstraintsNatural

/-!
# The double category `Mod(C)` of monoids, monoid homomorphisms, bimodules and equivariant maps

DAG node `def_mod_double_category`. Source: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Example 2.4, lines 251-256 ("The double
category `Mod` has as objects rings, as 1-morphisms ring homomorphisms, as 1-cells bimodules, and as 2-morphisms equivariant
bimodule maps. Its horizontal bicategory `H(Mod)` is the usual bicategory of rings and bimodules"), for `C = Ab`; Definition 2.1
(lines 140-167) and its unpacking (lines 175-226); the paper `iterated_traces.tex`, Definition `defn:double_cat` l. 2268 and
l. 2254-2288 (the enriched-homotopical analogue); Mathlib `Mathlib/CategoryTheory/Monoidal/Bimod.lean` (`Bimod`, `regular`,
`tensorBimod`, `associatorBimod`, `leftUnitorBimod`, `rightUnitorBimod`, `pentagon_bimod`, `triangle_bimod`, `monBicategory`).

Let `C` be a monoidal category with coequalizers preserved by tensoring on either side (the hypotheses of `Bimod.monBicategory`).
`Cattrace.Bimod.modDoubleCategory : DoubleCategory (Mon C)` (`Cattrace.DoubleCategory`, `def_double_category`, the indexed presentation) is
`Mod(C)`:
* `D₀ = Mon C`, the monoid objects and monoid homomorphisms (for `C = ModuleCat k`: `k`-algebras and `k`-algebra homomorphisms);
* `Hor A B = ModHor A B`, the bimodule objects `Bimod A B` behind a type synonym (see "Design" below);
* `Sq f g M N = Square f g M N` (`Cattrace.Bimod.Square`, `lem_mod_double_category_squares`): the equivariant maps `α : M.X ⟶ N.X` over
  `(f : A ⟶ A', g : B ⟶ B')`, `actLeft_M ≫ α = (f ⊗ α) ≫ actLeft_N`, `actRight_M ≫ α = (α ⊗ g) ≫ actRight_N` (for `k`: `α(a m b) = f(a) α(m) g(b)`);
* vertical composition `Square.vcomp` (composition in `C`), identities `Square.id`;
* `unit A = Bimod.regular A` (`A` as a bimodule over itself), `unitSq f = Square.unit f` (`f` as a square `U_A → U_B` over `(f, f)`,
  equivariant because `f` is a monoid homomorphism);
* `hcomp M N = M.tensorBimod N` (the coequalizer `M ⊗_B N`, Mathlib's `tensorBimod`), and on squares `hcompSq α β = Square.hcomp α β`,
  the map of coequalizers induced by `α ⊗ β` (`Cattrace.Bimod.squareTensor`, `lem_bimod_square_tensor_descends`: it descends because the
  equivariance of `α` and of `β` along `g` identify the two middle actions);
* `associator`, `leftUnitor`, `rightUnitor` = Mathlib's globular isomorphisms `associatorBimod`, `leftUnitorBimod`, `rightUnitorBimod`
  read as globular squares (`Square.ofHom`, the inverse of `Square.globularEquiv`), with their inverse laws.

The double-category axioms and where their proofs live (the definition refers to them by name and contains no proof of its own,
AGENTS.md §5): the vertical category laws `Square.vcomp_id`, `id_vcomp`, `vcomp_assoc` and the functoriality of `U`, `Square.unit_id`,
`unit_comp` (N1, `lem_mod_double_category_squares`, `Cattrace.Bicategory.Bimod.ModSquare`); the existence of `α ⊙ β` (N2,
`lem_bimod_square_tensor_descends`, `Cattrace.Bicategory.Bimod.SquareTensor`); the functoriality of `⊙` on squares, `Square.hcomp_id`,
`hcomp_vcomp` (interchange), and its agreement with Mathlib's whiskerings on globular squares, `Square.hcomp_ofHom_ofHom` (N3,
`lem_mod_double_category_hcomp_functorial`, `Cattrace.Bicategory.Bimod.ModSquareHComp`); the naturality of `a`, `l`, `r` in ALL squares
(N4, `lem_mod_double_category_constraints_natural`, G1: `Cattrace.Bimod.Square.associator_natural`, `leftUnitor_natural`,
`rightUnitor_natural` in `Cattrace.Bicategory.Bimod.ModConstraintsNatural`, all proved); the pentagon and the triangle (N5): Mathlib's `pentagon_bimod`, `triangle_bimod` on the globular squares,
transported along `Square.hcomp_ofHom_id`, `hcomp_id_ofHom`, `ofHom_comp`. All equalities out of coequalizers are checked after composing
with the coequalizer projections (`coequalizer.hom_ext`), inside those lemmas.

Its horizontal bicategory `H(Mod(C))` (`Cattrace.DoubleCategory.Horizontal`, `def_horizontal_bicategory`) is `Bimod.monBicategory` by
construction: the same 1-cells, the globular squares are exactly `Bimod.Hom` (`Square.globularEquiv`), the same `⊙`, `U`, whiskerings
(`Square.hcomp_ofHom_id`, `hcomp_id_ofHom`), `a`, `l`, `r`; hence for `C = ModuleCat k` it is `Morita k` (`def_morita_bicategory`,
`Cattrace.Bicategory.Morita`). The identification is the `rfl`-level API of the section `ModHorizontal` below.

## Design: the type synonym `ModHor`
`Hor A B` is NOT set to `Bimod A B` literally. `Cattrace.DoubleCategory.horCategory A B : Category (Hor A B)` (`Horizontal.lean`) makes the
globular squares the morphisms of `Hor A B` (`𝟙 = idSq`, `≫ = gcomp`); if `Hor A B` reduced to `Bimod A B` under the instance, type-class
resolution could also find Mathlib's `Category (Bimod A B)` (`Bimod.Hom`, `Bimod.comp`) for the same type — two `Category` instances on
one type, equal only through `Square.globularEquiv`, a diamond that breaks `H(D)`'s globular-square category (G1's warning, G3's stage-2
brief). So `ModHor A B` is a `def` synonym of `Bimod A B`, which instance resolution does not unfold (the same device as
`Cattrace.BimodBicat C` for `Mon C` in `Bicategory/Morita.lean`), with the explicit identities `ModHor.of` and `ModHor.toBimod`;
`Sq`, `unit`, `hcomp` are stated through `toBimod`, so every lemma of `ModSquare`, `SquareTensor`, `ModSquareHComp` applies verbatim.

## Conventions
Composition is diagrammatic (`f ≫ g` is `f` then `g`; `M ⊙ N = M.tensorBimod N` is `M` then `N`, Shulman's `N ⊙ M`). A square's
boundary morphisms are morphisms of `Mon C`, used through `.hom` in the equivariance equations (`ModSquare`). The vertical composite
takes its boundary with the proofs that it is the composite (`DoubleCategoryStruct.vcomp α β hf hg`, `Basic.lean`).
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- The horizontal 1-cells `A ⇸ B` of `Mod(C)`: the bimodule objects `Bimod A B`, behind a type synonym so that the category
`horCategory A B : Category (Hor A B)` of globular squares (`Cattrace.DoubleCategory.Horizontal`) is the only `Category` instance
resolution finds on them (module docstring, "Design"). `ModHor.of` and `ModHor.toBimod` are the identities. -/
def ModHor (A B : Mon C) := _root_.Bimod A B

/-- A bimodule as a horizontal 1-cell of `Mod(C)` (the identity). -/
abbrev ModHor.of {A B : Mon C} (M : _root_.Bimod A B) : ModHor A B := M

/-- The bimodule of a horizontal 1-cell of `Mod(C)` (the identity). -/
abbrev ModHor.toBimod {A B : Mon C} (M : ModHor A B) : _root_.Bimod A B := M

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The data of the double category `Mod(C)`** (Shulman Example 2.4; node `def_mod_double_category`): monoid objects and monoid homomorphisms,
bimodules as horizontal 1-cells (`ModHor`), equivariant maps over pairs of monoid homomorphisms as squares (`Square`), composition in `C`
vertically, the tensor product over the middle monoid horizontally (`tensorBimod`, on squares `Square.hcomp` = `squareTensor`), the
regular bimodules as units, Mathlib's `associatorBimod`, `leftUnitorBimod`, `rightUnitorBimod` as the globular constraint isomorphisms.
Every axiom is one of the named lemmas of `ModSquare`, `ModSquareHComp`, G1's three (N4) theorems, or Mathlib's
`pentagon_bimod`/`triangle_bimod` transported along `Square.ofHom` (module docstring). -/
noncomputable instance modDoubleCategoryStruct : DoubleCategoryStruct (Mon C) where
  Hor A B := ModHor A B
  Sq f g M N := Square f g M.toBimod N.toBimod
  idSq M := Square.id M.toBimod
  vcomp α β hf hg := Square.vcomp α β hf hg
  unit A := ModHor.of (_root_.Bimod.regular A)
  unitSq f := Square.unit f
  hcomp M N := ModHor.of (M.toBimod.tensorBimod N.toBimod)
  hcompSq α β := Square.hcomp α β

/-- **The double category `Mod(C)`**: the data `modDoubleCategoryStruct` with Shulman's axioms (module docstring: every axiom is a
named lemma of `ModSquare`, `ModSquareHComp`, G1's three (N4) theorems, or Mathlib's `pentagon_bimod`/`triangle_bimod`
transported along `Square.ofHom`). -/
noncomputable instance modDoubleCategory : DoubleCategory (Mon C) where
  toDoubleCategoryStruct := modDoubleCategoryStruct
  vcomp_id α := Square.vcomp_id α
  id_vcomp α := Square.id_vcomp α
  vcomp_assoc := by intros; apply Square.vcomp_assoc
  unitSq_id A := Square.unit_id A
  unitSq_comp hfg := Square.unit_comp hfg
  hcompSq_id M N := Square.hcomp_id M.toBimod N.toBimod
  hcompSq_vcomp α β α' β' hf hg hh := Square.hcomp_vcomp α β α' β' hf hg hh
  associator M N P :=
    { hom := Square.ofHom (_root_.Bimod.associatorBimod M.toBimod N.toBimod P.toBimod).hom
      inv := Square.ofHom (_root_.Bimod.associatorBimod M.toBimod N.toBimod P.toBimod).inv
      hom_inv_id := by
        show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
        rw [← Square.ofHom_comp, Iso.hom_inv_id, Square.ofHom_id]
      inv_hom_id := by
        show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
        rw [← Square.ofHom_comp, Iso.inv_hom_id, Square.ofHom_id] }
  leftUnitor M :=
    { hom := Square.ofHom (_root_.Bimod.leftUnitorBimod M.toBimod).hom
      inv := Square.ofHom (_root_.Bimod.leftUnitorBimod M.toBimod).inv
      hom_inv_id := by
        show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
        rw [← Square.ofHom_comp, Iso.hom_inv_id, Square.ofHom_id]
      inv_hom_id := by
        show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
        rw [← Square.ofHom_comp, Iso.inv_hom_id, Square.ofHom_id] }
  rightUnitor M :=
    { hom := Square.ofHom (_root_.Bimod.rightUnitorBimod M.toBimod).hom
      inv := Square.ofHom (_root_.Bimod.rightUnitorBimod M.toBimod).inv
      hom_inv_id := by
        show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
        rw [← Square.ofHom_comp, Iso.hom_inv_id, Square.ofHom_id]
      inv_hom_id := by
        show Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _ = Square.id _
        rw [← Square.ofHom_comp, Iso.inv_hom_id, Square.ofHom_id] }
  associator_naturality α β γ := Square.associator_natural α β γ
  leftUnitor_naturality α := Square.leftUnitor_natural α
  rightUnitor_naturality α := Square.rightUnitor_natural α
  pentagon M N P Q := by
    show Square.vcomp (Square.hcomp (Square.ofHom _) (Square.id _))
        (Square.vcomp (Square.ofHom _) (Square.hcomp (Square.id _) (Square.ofHom _)) _ _) _ _ =
      Square.vcomp (Square.ofHom _) (Square.ofHom _) _ _
    rw [Square.hcomp_ofHom_id, Square.hcomp_id_ofHom, ← Square.ofHom_comp, ← Square.ofHom_comp, ← Square.ofHom_comp]
    exact congrArg Square.ofHom (_root_.Bimod.pentagon_bimod _ _ _ _)
  triangle M N := by
    show Square.vcomp (Square.ofHom _) (Square.hcomp (Square.id _) (Square.ofHom _)) _ _ =
      Square.hcomp (Square.ofHom _) (Square.id _)
    rw [Square.hcomp_id_ofHom, Square.hcomp_ofHom_id, ← Square.ofHom_comp]
    exact congrArg Square.ofHom (_root_.Bimod.triangle_bimod _ _)

/-! ## The horizontal bicategory of `Mod(C)` is the bicategory of bimodules

The node's last clause: "`H(Mod(C))` is `Bimod.monBicategory` by construction". `H(Mod(C))` is `Cattrace.DoubleCategory.Horizontal (Mon C)`
with `Horizontal.bicategory` (`def_horizontal_bicategory`): 0-cells the wrapper `Horizontal (Mon C)`, 1-cells `Hor a.as b.as = ModHor a.as b.as`,
2-cells the globular squares, `𝟙 = unit`, `≫ = ⊙`, whiskerings `idSq M ⊙ₘ η`, `η ⊙ₘ idSq N`, `a l r` the globular isomorphisms. The lemmas
below read each back as Mathlib's bimodule notion — the components of `Bimod.monBicategory` (`Bimod.lean` line 990: `Hom := Bimod`,
`id := regular`, `comp := tensorBimod`, `whiskerLeft`, `whiskerRight`, `associator := associatorBimod`, `leftUnitor := leftUnitorBimod`,
`rightUnitor := rightUnitorBimod`, 2-cells `Bimod.Hom`), as `rfl`-level `*_def` lemmas in the style of `Cattrace.Bicategory.Morita`
(`BimodBicat.*_def`), with which they compose: a cell of `H(Mod(C))` = Mathlib's `Bimod` notion = the cell of `BimodBicat C`, and of
`Morita k` at `C = ModuleCat k`. Shulman Example 2.4, lines 251-256 ("Its horizontal bicategory `H(Mod)` is the usual bicategory of rings
and bimodules") and lines 243-250. Not `simp` lemmas (the concrete coequalizer form would stop Mathlib's bicategory lemmas): use `rw`/
`simp only`. The faithful form — a `StrictPseudofunctor (Horizontal (Mon C)) (BimodBicat C)` bijective on cells with its inverse — is
deferred (node note), to be stated if a downstream node needs more than this API. -/

namespace ModHorizontal

open Cattrace.DoubleCategory DoubleCategoryStruct Bicategory

/-- The 0-cells of `H(Mod(C))` are the monoid objects (`Horizontal.as`, `Horizontal.mk`). -/
def horizontalEquiv : Horizontal (Mon C) ≃ Mon C where
  toFun a := a.as
  invFun A := ⟨A⟩
  left_inv a := Horizontal.mk_as a
  right_inv _ := rfl

variable {a b c d : Horizontal (Mon C)}

/-- The 1-cells `a ⟶ b` of `H(Mod(C))` are the bimodule objects `Bimod a.as b.as` (through the synonym `ModHor`). -/
theorem hom_def (a b : Horizontal (Mon C)) : (a ⟶ b) = _root_.Bimod a.as b.as := rfl

/-- The unit 1-cell of `H(Mod(C))` is the regular bimodule. -/
theorem id_toBimod (a : Horizontal (Mon C)) : ModHor.toBimod (𝟙 a) = _root_.Bimod.regular a.as := rfl

/-- Composition of 1-cells in `H(Mod(C))` is the tensor product over the middle monoid object. -/
theorem comp_toBimod (M : a ⟶ b) (N : b ⟶ c) : ModHor.toBimod (M ≫ N) = (ModHor.toBimod M).tensorBimod (ModHor.toBimod N) := rfl

/-- The 2-cells `M ⟶ N` of `H(Mod(C))` are the globular squares, i.e. (`Square.globularEquiv`) Mathlib's bimodule maps `Bimod.Hom`. -/
theorem hom₂_def (M N : a ⟶ b) : (M ⟶ N) = Square (𝟙 a.as) (𝟙 b.as) (ModHor.toBimod M) (ModHor.toBimod N) := rfl

/-- The identity 2-cell corresponds to the identity bimodule map. -/
theorem toHom_id₂ (M : a ⟶ b) : Square.toHom (𝟙 M) = 𝟙 (ModHor.toBimod M) := rfl

/-- Vertical composition of 2-cells corresponds to composition of bimodule maps (`Square.toHom_vcomp`). -/
theorem toHom_comp₂ {M N P : a ⟶ b} (η : M ⟶ N) (θ : N ⟶ P) :
    Square.toHom (η ≫ θ) = Square.toHom η ≫ Square.toHom θ := rfl

/-- Left whiskering in `H(Mod(C))` is Mathlib's `Bimod.whiskerLeft` (G1's `Square.hcomp_id_ofHom`). -/
theorem whiskerLeft_def (M : a ⟶ b) {N N' : b ⟶ c} (η : N ⟶ N') :
    M ◁ η = Square.ofHom (_root_.Bimod.whiskerLeft (ModHor.toBimod M) (Square.toHom η)) :=
  Square.hcomp_id_ofHom (ModHor.toBimod M) (Square.toHom η)

/-- Right whiskering in `H(Mod(C))` is Mathlib's `Bimod.whiskerRight` (G1's `Square.hcomp_ofHom_id`). -/
theorem whiskerRight_def {M M' : a ⟶ b} (η : M ⟶ M') (N : b ⟶ c) :
    η ▷ N = Square.ofHom (_root_.Bimod.whiskerRight (Square.toHom η) (ModHor.toBimod N)) :=
  Square.hcomp_ofHom_id (Square.toHom η) (ModHor.toBimod N)

/-- The associator of `H(Mod(C))` is Mathlib's `associatorBimod` (forward square). -/
theorem associator_hom_def (M : a ⟶ b) (N : b ⟶ c) (P : c ⟶ d) :
    (α_ M N P).hom = Square.ofHom (_root_.Bimod.associatorBimod (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P)).hom := rfl

/-- The associator of `H(Mod(C))` is Mathlib's `associatorBimod` (inverse square). -/
theorem associator_inv_def (M : a ⟶ b) (N : b ⟶ c) (P : c ⟶ d) :
    (α_ M N P).inv = Square.ofHom (_root_.Bimod.associatorBimod (ModHor.toBimod M) (ModHor.toBimod N) (ModHor.toBimod P)).inv := rfl

/-- The left unitor of `H(Mod(C))` is Mathlib's `leftUnitorBimod` (forward square). -/
theorem leftUnitor_hom_def (M : a ⟶ b) : (Bicategory.leftUnitor M).hom = Square.ofHom (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).hom := rfl

/-- The left unitor of `H(Mod(C))` is Mathlib's `leftUnitorBimod` (inverse square). -/
theorem leftUnitor_inv_def (M : a ⟶ b) : (Bicategory.leftUnitor M).inv = Square.ofHom (_root_.Bimod.leftUnitorBimod (ModHor.toBimod M)).inv := rfl

/-- The right unitor of `H(Mod(C))` is Mathlib's `rightUnitorBimod` (forward square). -/
theorem rightUnitor_hom_def (M : a ⟶ b) : (Bicategory.rightUnitor M).hom = Square.ofHom (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).hom := rfl

/-- The right unitor of `H(Mod(C))` is Mathlib's `rightUnitorBimod` (inverse square). -/
theorem rightUnitor_inv_def (M : a ⟶ b) : (Bicategory.rightUnitor M).inv = Square.ofHom (_root_.Bimod.rightUnitorBimod (ModHor.toBimod M)).inv := rfl

end ModHorizontal

end Cattrace.Bimod
