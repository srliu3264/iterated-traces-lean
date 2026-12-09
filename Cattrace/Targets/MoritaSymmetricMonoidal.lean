import Cattrace.DoubleCategory.ShulmanSymmetric
import Cattrace.Bicategory.Morita
import Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal
import Cattrace.Bicategory.Morita.SymmetricMonoidalData

/-!
# Target: the Morita bicategory is a symmetric monoidal bicategory (Definitions 6.3 and 6.10, fully weak)

`GOAL.md`, row "Definitions 6.3 and 6.10, for the Morita bicategory" (the human's target of 2026-11-11, `SETUP.md`);
DAG node `thm_morita_symmetric_monoidal`. Source: Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`,
lines 278-283 ("the Morita bicategory of rings, bimodules and bimodule maps"; Notation: `U_A = _A A_A`, `⊙` the tensor
product) and line 983 ("This bicategory is monoidal under the tensor product over Z"); Definition 6.3 (monoidal
bicategory, line 963) and Definition 6.10 (symmetric monoidal bicategory, line 1052) as the paper recalls them from
Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex` (the fully weak notions, no strictness). The paper
states the structure as an example and does not prove it; the proof is Shulman's Theorem 5.1
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`, lines 1654-1658) applied to the
double category of Example 2.4 (line 251), symmetric monoidal by Example 2.10 (line 473) and fibrant by Example 3.6, with
`k`-algebras in place of rings — the route the paper itself takes for its Section 8 bicategories (lines 2251-2256).

## The row, clause by clause

* **"For a commutative ring `k`"**: `(k : Type u) [CommRing k]`, nothing more (no field, no Noetherian hypothesis).
* **"the bicategory `Morita k`"**: `Cattrace.Morita k` (`Cattrace.Bicategory.Morita`, node `def_morita_bicategory`), by
  definition the horizontal bicategory `H(Mod_alg(k))` of the double category `Mod_alg(k)` of `k`-algebras, `k`-algebra
  homomorphisms, bimodules with central `k`-action and equivariant maps (`Cattrace.Bimod.modAlgDoubleCategory`,
  `coord/changes/morita_carrier.md`).
  - 0-cells: `⟨A⟩` for the `k`-algebras `A : AlgCat k` (`Morita.ofAlg`, bijective on the nose);
  - 1-cells `A ⟶ B`: Mathlib's `Bimod (G A) (G B)` over `ModuleCat k` (`Morita.hom_def`), `G = inverse : AlgCat k ⥤
    Mon (ModuleCat k)` — a `k`-module with `k`-linear left `A`- and right `B`-actions, i.e. an `(A, B)`-bimodule on
    which `k` acts centrally (`k`-linearity of the actions is exactly `(r a) m = a (r m) = r (a m)`);
  - 2-cells `M ⟶ N`: the globular squares `Square (𝟙 (G A)) (𝟙 (G B)) M N` (`Morita.hom₂_def`), `k`-linear maps with the
    two equivariance equations `α(a m b) = a α(m) b`, the same data as Mathlib's bimodule maps `Bimod.Hom`
    (`Morita.hom₂EquivBimodHom`, identity on the underlying map);
  - **"`⊙` is the tensor product over the middle algebra"**: `M ≫ N = M ⊗_B N`, Mathlib's `tensorBimod`
    (`Morita.comp_toBimod`, `rfl`);
  - **"`U_A = _A A_A`"**: `𝟙 A = Bimod.regular (G A)` (`Morita.id_toBimod`, `rfl`).
* **"is a symmetric monoidal bicategory in the fully weak sense of Definitions 6.3 and 6.10 (Stay, no strictness)"**:
  the class `Cattrace.SymmetricMonoidalBicategoryWeak (Morita k)` (`Cattrace.Bicategory.Monoidal.Weak.Symmetric`, node
  `def_symmetric_monoidal_bicategory_weak`; `coord/changes/weak_classes.md`), whose data and axioms are Stay's: a monoidal
  bicategory (`MonoidalBicategoryWeak`: `⊗` a pseudofunctor, unit `I`, `a`, `L`, `R` pseudonatural adjoint equivalences,
  `π`, `λ`, `μ`, `ρ` invertible modifications, Stay's axioms), braided (`b` a pseudonatural adjoint equivalence, `R`, `S`
  modifications, the four braided axioms), sylleptic (`ν : b ⊙ b ≅ U`, two axioms) and symmetric (Stay's symmetry
  axiom). Nothing in it is strict: the associator of `Morita k` is a base-change bimodule, not an identity
  (`Morita.assoc_toBimod`), and `b_{X,Y} ⊙ b_{Y,X}` is a coequalizer, not `U_{X ⊗ Y}` (`Morita.braid_comp_braid_toBimod`),
  so only the fully weak classes apply (the quasistrict `Cattrace.SymmetricMonoidalBicategory` of the seven earlier targets
  does not; `SETUP.md` 2026-11-11).
* **"`⊗` is `⊗_k` on algebras and bimodules"**: on 0-cells `⟨A⟩ ⊗ ⟨B⟩ = ⟨A ⊗ B⟩` with `A ⊗ B` Mathlib's tensor product of
  `k`-algebras `A ⊗[k] B` (`AlgCat.instMonoidalCategory`; `Morita.tensorObj_ofAlg`, `tensorObj_as`, `tensorObj_carrier`,
  `tensorObj_mul`), on 1-cells `M ⊗ₘ N` is the external tensor product `M ⊗_k N` (the `k`-module `M.X ⊗ N.X` with
  `(a ⊗ a') (m ⊗ n) (b ⊗ b') = (a m b) ⊗ (a' n b')`), as a bimodule over `A ⊗ A'` and `B ⊗ B'` through the identity
  underlying map `μ⁻¹` (`Morita.tensorHom_toBimod`, `tensorHom_X`); the unit 0-cell is `⟨k⟩` (`Morita.unitObj_def`,
  `unitObj_carrier`).
* **"It is the non-derived Morita bicategory; rings are the case `k = ℤ`"**: bimodules, not complexes
  (`AlgCat.intEquivalence : AlgCat ℤ ≌ RingCat`).

## The declaration

`Cattrace.moritaSymmetricMonoidal k : SymmetricMonoidalBicategoryWeak (Morita k)` is Shulman's Theorem 5.1
(`Cattrace.DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak`, node `shulman_symmetric_5_1`,
`Cattrace.DoubleCategory.ShulmanSymmetric`) at `D₀ = AlgCat k`, under the instances `modAlgDoubleCategory`
(`Mod_alg(k)`, node `def_mod_alg_double_category`), `modAlgFibrant` (fibrancy, node `lem_double_category_induced_fibrant`;
Shulman Example 3.6: the companion of `f : A → B` is `_A B_B`, its conjoint `_B B_A`, `ModAlg.hat_def`, `check_def`),
`modAlgDoubleCategoryMonoidal` and `modAlgDoubleCategorySymmetricMonoidal` (`Mod_alg(k)` symmetric monoidal, node
`lem_mod_alg_double_category_symmetric_monoidal`, `Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal`; Shulman Example
2.10), and Mathlib's `AlgCat.instMonoidalCategory`, `instSymmetricCategory` on the 0-cells. It is an `instance`
definitionally equal to Theorem 5.1's (`Morita.symmetricMonoidal_def`, `rfl`), so there is one structure, in two
spellings that agree by `rfl` at reducible transparency.

The `rfl` lemmas named above live in the companion module `Cattrace.Bicategory.Morita.SymmetricMonoidalData` (namespace
`Cattrace.Morita`, stated against Theorem 5.1's generic instance, which is what `⊗` on the abbrev `Morita k` resolves to):
they read the structure back in Mathlib's terms for the review of `stages/2-statements.md` §4 (`coord/targets-review.md`,
section "Definitions 6.3 and 6.10, for the Morita bicategory"). This module holds the target declaration and its one
companion lemma `Morita.symmetricMonoidal_def` and nothing else (`dag/README.md` § Modules). Compiled 2026-11-13 against the
landed `Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal` (landing 20261113T174533-G3).

Universes: `k : Type u`, `AlgCat.{u} k : Type (u + 1)`, `Morita k : Type (u + 1)` with `Bicategory.{u, u + 1}`,
`Mod_alg(k)` a `DoubleCategory.{u, u + 1} (AlgCat.{u} k)`, `Fibrant.{u, u + 1, u, u + 1}`.
-/

universe u

open CategoryTheory

namespace Cattrace

noncomputable section

/-- **The Morita bicategory `Morita k` of a commutative ring `k` is a symmetric monoidal bicategory in the fully weak
sense of Definitions 6.3 and 6.10** (Campbell–Ponto, `iterated_traces.tex` lines 278-283 and 983; Definitions 6.3 and
6.10, lines 963 and 1052, Stay's definitions; `GOAL.md`, row "Definitions 6.3 and 6.10, for the Morita bicategory"; DAG
node `thm_morita_symmetric_monoidal`): 0-cells the `k`-algebras, 1-cells the bimodules on which `k` acts centrally,
2-cells the bimodule maps, `⊙` the tensor product over the middle algebra, `U_A = _A A_A`, `⊗ = ⊗_k` on algebras and
bimodules, unit `k`.

**Proof** (the node's five steps). (1) `Morita k` is by definition `H(Mod_alg(k))`, the horizontal bicategory of the
double category `Mod_alg(k)` of `k`-algebras, algebra homomorphisms, bimodules with central `k`-action and equivariant maps
(`Cattrace.Bimod.modAlgDoubleCategory`: Shulman's `Mod`, Example 2.4, over `ModuleCat k`, re-indexed along
`G = inverse : AlgCat k ⥤ Mon (ModuleCat k)` so that its objects are the `k`-algebras literally): 0-cells, 1-cells,
2-cells, `⊙` and `U_A` as the row says (`Morita.hom_def`, `hom₂_def`, `comp_toBimod`, `id_toBimod`).
(2) `Mod_alg(k)` is a symmetric monoidal double category (Shulman Example 2.10; `modAlgDoubleCategorySymmetricMonoidal`):
on the algebras Mathlib's `⊗_k` with its canonical constraints, on bimodules the external tensor product `M ⊗_k N`
restricted along the monoid isomorphisms `μ⁻¹ : G (A ⊗ A') ≅ G A ⊗ G A'` of identity underlying map, with the interchange
`(M₁ ⊗_k N₁) ⊗_{B ⊗ B'} (M₂ ⊗_k N₂) ≅ (M₁ ⊗_B M₂) ⊗_k (N₁ ⊗_{B'} N₂)` and `U_{A ⊗ B} = U_A ⊗_k U_B` of
`Mod(ModuleCat k)`, Shulman's conditions (1)-(10) holding because those of `Mod(ModuleCat k)` do.
(3) `Mod_alg(k)` is fibrant (Shulman Example 3.6; `modAlgFibrant`): `f : A → B` has the companion `_A B_B` and the conjoint
`_B B_A` with the squares `𝟙 B` and `f`.
(4) Shulman's Theorem 5.1 (`Cattrace.DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak`): the horizontal bicategory
of a fibrant symmetric monoidal double category is a symmetric monoidal bicategory in the fully weak sense, with `⊗` the
tensor of the double category on 0-cells, 1-cells and 2-cells, unit `I`, the associator, unitors and braiding the companion
bimodules of the algebra isomorphisms `a`, `l`, `r`, `s` with their conjoints as adjoint inverses, `π, λ, μ, ρ, R, S, ν`
the canonical isomorphisms between companions of one vertical isomorphism, and every axiom by their uniqueness.
(5) The structure obtained is the row's: `⊗` is `⊗_k` on algebras (`Morita.tensorObj_ofAlg`) and on bimodules
(`Morita.tensorHom_toBimod`), the unit is `k` (`Morita.unitObj_carrier`), `⊙` and `U_A` are those of step (1); it is
weak, not strict (`Morita.assoc_toBimod`, `braid_comp_braid_toBimod`). The declaration is Theorem 5.1's instance at
`D₀ = AlgCat k` (`Morita.symmetricMonoidal_def`). -/
instance moritaSymmetricMonoidal (k : Type u) [CommRing k] : SymmetricMonoidalBicategoryWeak (Morita k) :=
  DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak

namespace Morita

variable {k : Type u} [CommRing k]

/-- The structure is Shulman's Theorem 5.1 at `D₀ = AlgCat k`, on the nose. -/
theorem symmetricMonoidal_def :
    moritaSymmetricMonoidal k = DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak := rfl

end Morita

end

end Cattrace
