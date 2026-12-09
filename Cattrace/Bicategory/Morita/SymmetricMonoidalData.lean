import Cattrace.DoubleCategory.ShulmanSymmetric
import Cattrace.Bicategory.Morita
import Cattrace.Bicategory.Bimod.InverseMonoidal
import Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal

/-!
# The symmetric monoidal structure of `Morita k`, read back in Mathlib's terms

Companion of the target module `Cattrace.Targets.MoritaSymmetricMonoidal` (`GOAL.md`, row "Definitions 6.3 and 6.10,
for the Morita bicategory"; DAG node `thm_morita_symmetric_monoidal`), which holds the target declaration
`Cattrace.moritaSymmetricMonoidal k : SymmetricMonoidalBicategoryWeak (Morita k)` alone. The structure is Shulman's
Theorem 5.1 (`Cattrace.DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak`, `Cattrace.DoubleCategory.ShulmanSymmetric`)
at `D₀ = AlgCat k`, under `Cattrace.Bimod.modAlgDoubleCategory`, `modAlgFibrant` (`Cattrace.Bicategory.Bimod.ModAlgDoubleCategory`)
and `modAlgDoubleCategoryMonoidal`, `modAlgDoubleCategorySymmetricMonoidal` (`Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal`);
since `Morita k` is the abbrev `Horizontal (AlgCat k)` (`Cattrace.Bicategory.Morita`), that generic instance is what `⊗`, `I`, `a`,
`L`, `R`, `b` on `Morita k` resolve to, and the lemmas below are stated against it (the target instance is definitionally the same,
`Cattrace.Morita.symmetricMonoidal_def`).

## What the lemmas certify

The clauses of the row that the type `SymmetricMonoidalBicategoryWeak (Morita k)` does not fix, for the review of
`stages/2-statements.md` §4 (`coord/targets-review.md`, section "Definitions 6.3 and 6.10, for the Morita bicategory"), each by
`rfl` (or one Mathlib lemma):

* **"`⊗` is `⊗_k` on algebras"**: `⟨A⟩ ⊗ ⟨B⟩ = ⟨A ⊗ B⟩` with `A ⊗ B` Mathlib's tensor product of `k`-algebras `A ⊗[k] B`
  (`AlgCat.instMonoidalCategory`): `tensorObj_ofAlg`, `tensorObj_as`, `tensorObj_carrier`, `tensorObj_mul`.
* **the unit is `k`**: `unitObj_def`, `unitObj_carrier`.
* **"`⊗` is `⊗_k` on bimodules"**: `M ⊗ₘ N` is the external tensor product `M ⊗_k N` — the `k`-module `M.X ⊗ N.X` with
  `(a ⊗ a') (m ⊗ n) (b ⊗ b') = (a m b) ⊗ (a' n b')` — as a bimodule over `A ⊗ A'` and `B ⊗ B'` through the identity underlying map
  `μ⁻¹`: `tensorHom_toBimod`, `tensorHom_X`, `tensorHom_toBimod_eq_modAlgTensorBimod`; on 2-cells `(α ⊗ β).hom = α.hom ⊗ₘ β.hom`:
  `tensorHom₂_hom`, `tensorHom₂_eq_tensorG`.
* **"`⊙` is the tensor product over the middle algebra", "`U_A = _A A_A`"**: these are the bicategory's, fixed by `Morita k` itself
  (`Cattrace.Morita.comp_toBimod`, `Cattrace.Morita.id_toBimod` of `Cattrace.Bicategory.Morita`, `rfl`); not restated here.
* **"fully weak, no strictness"**: the constraint 1-cells are the companion bimodules of Mathlib's algebra isomorphisms
  (`Algebra.TensorProduct.assoc`, `lid`, `rid`, `comm`; Shulman Example 3.6, `baseChangeLeft`), their adjoint inverses the conjoints
  (`baseChangeRight`): `assoc_toBimod`, `assocInv_toBimod`, `assoc_X`, `lunit_toBimod`, `lunitInv_toBimod`, `runit_toBimod`,
  `runitInv_toBimod`, `braid_toBimod`, `braidInv_toBimod`, `braid_X`; and `b_{X,Y} ⊙ b_{Y,X}` is a coequalizer, not `U_{X ⊗ Y}`
  (`braid_comp_braid_toBimod`), so the quasistrict class does not apply and the weak one does.

They are not `simp` lemmas (the concrete coequalizer forms would stop the bicategory lemmas from applying). Written by the G4
stater of the target on 2026-11-13; moved here from the target module on the G4 lead's instruction (a target module holds its
target declaration, `dag/README.md` § Modules).
-/

universe u

open CategoryTheory
open scoped TensorProduct
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)

namespace Cattrace

noncomputable section

namespace Morita

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory DoubleCategory Cattrace.Bimod

variable {k : Type u} [CommRing k]

/-! ### `⊗` on 0-cells is `⊗_k` of `k`-algebras (Theorem 5.1 (i), `Horizontal.tensorObj_as`) -/

/-- `⟨A⟩ ⊗ ⟨B⟩ = ⟨A ⊗ B⟩`, with `A ⊗ B` Mathlib's tensor product of `k`-algebras (`AlgCat.instMonoidalCategory`). -/
theorem tensorObj_ofAlg (A B : AlgCat.{u} k) :
    ofAlg A ⊗ ofAlg B = ofAlg (MonoidalCategoryStruct.tensorObj A B) := rfl

/-- The algebra under `X ⊗ Y` is `X.as ⊗[k] Y.as` (`Algebra.TensorProduct`). -/
theorem tensorObj_as (X Y : Morita k) : (X ⊗ Y).as = AlgCat.of k (X.as ⊗[k] Y.as) := rfl

/-- The elements of `X ⊗ Y` are the tensors `X ⊗[k] Y`. -/
theorem tensorObj_carrier (X Y : Morita k) : ((X ⊗ Y : Morita k) : Type u) = (X ⊗[k] Y) := rfl

/-- The multiplication of `X ⊗ Y` is that of the tensor product of algebras, `(a ⊗ b) (a' ⊗ b') = (a a') ⊗ (b b')`. -/
theorem tensorObj_mul (X Y : Morita k) (a a' : X) (b b' : Y) :
    ((a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') : (X ⊗ Y : Morita k)) = (a * a') ⊗ₜ[k] (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-! ### The unit 0-cell is `k` -/

/-- The unit 0-cell is `⟨𝟙_ (AlgCat k)⟩`, the algebra `k`. -/
theorem unitObj_def : unitObj (Morita k) = ofAlg (AlgCat.of k k) := rfl

/-- The elements of the unit 0-cell are those of `k`. -/
theorem unitObj_carrier : ((unitObj (Morita k) : Morita k) : Type u) = k := rfl

/-! ### The structure 1-cells are the companion bimodules of Mathlib's algebra isomorphisms (Theorem 5.1 (ii), (iv))

`a_{X,Y,Z}` is `_{(X ⊗ Y) ⊗ Z}(X ⊗ (Y ⊗ Z))_{X ⊗ (Y ⊗ Z)}`, the algebra `X ⊗ (Y ⊗ Z)` acting on the left through
`Algebra.TensorProduct.assoc` (`baseChangeLeft`, Shulman Example 3.6); its adjoint inverse `a^•` is the conjoint
`_{X ⊗ (Y ⊗ Z)}(X ⊗ (Y ⊗ Z))_{(X ⊗ Y) ⊗ Z}` (`baseChangeRight`); likewise `L`, `R` from `Algebra.TensorProduct.lid`, `rid`
and `b` from `Algebra.TensorProduct.comm`. -/

theorem assoc_toBimod (X Y Z : Morita k) :
    ModHor.toBimod (assoc X Y Z) =
      baseChangeLeft (inverse.map (MonoidalCategoryStruct.associator X.as Y.as Z.as).hom).hom := rfl

theorem assocInv_toBimod (X Y Z : Morita k) :
    ModHor.toBimod (assocInv X Y Z) =
      baseChangeRight (inverse.map (MonoidalCategoryStruct.associator X.as Y.as Z.as).hom).hom := rfl

/-- The module under the associator 1-cell is `X ⊗[k] (Y ⊗[k] Z)`. -/
theorem assoc_X (X Y Z : Morita k) :
    (ModHor.toBimod (assoc X Y Z)).X = ModuleCat.of k (X.as ⊗[k] (Y.as ⊗[k] Z.as)) := rfl

theorem lunit_toBimod (X : Morita k) :
    ModHor.toBimod (lunit X) =
      baseChangeLeft (inverse.map (MonoidalCategoryStruct.leftUnitor X.as).hom).hom := rfl

theorem lunitInv_toBimod (X : Morita k) :
    ModHor.toBimod (lunitInv X) =
      baseChangeRight (inverse.map (MonoidalCategoryStruct.leftUnitor X.as).hom).hom := rfl

theorem runit_toBimod (X : Morita k) :
    ModHor.toBimod (runit X) =
      baseChangeLeft (inverse.map (MonoidalCategoryStruct.rightUnitor X.as).hom).hom := rfl

theorem runitInv_toBimod (X : Morita k) :
    ModHor.toBimod (runitInv X) =
      baseChangeRight (inverse.map (MonoidalCategoryStruct.rightUnitor X.as).hom).hom := rfl

/-- `b_{X,Y} = _{X ⊗ Y}(Y ⊗ X)_{Y ⊗ X}`, the algebra `Y ⊗ X` with `X ⊗ Y` acting through `Algebra.TensorProduct.comm`. -/
theorem braid_toBimod (X Y : Morita k) :
    ModHor.toBimod (braid X Y) =
      baseChangeLeft (inverse.map (BraidedCategory.braiding X.as Y.as).hom).hom := rfl

theorem braidInv_toBimod (X Y : Morita k) :
    ModHor.toBimod (braidInv X Y) =
      baseChangeRight (inverse.map (BraidedCategory.braiding X.as Y.as).hom).hom := rfl

/-- The module under the braiding 1-cell is `Y ⊗[k] X`. -/
theorem braid_X (X Y : Morita k) : (ModHor.toBimod (braid X Y)).X = ModuleCat.of k (Y.as ⊗[k] X.as) := rfl

/-- `b_{X,Y} ⊙ b_{Y,X}` is the coequalizer `b_{X,Y} ⊗_{Y ⊗ X} b_{Y,X}`, not `U_{X ⊗ Y}`: the syllepsis `ν` is a
non-identity isomorphism, and the structure is weak, not quasistrict. -/
theorem braid_comp_braid_toBimod (X Y : Morita k) :
    ModHor.toBimod (braid X Y ≫ braid Y X) =
      (ModHor.toBimod (braid X Y)).tensorBimod (ModHor.toBimod (braid Y X)) := rfl

/-! ### `⊗` on 1-cells is the external tensor product of bimodules (Theorem 5.1 (i), `Horizontal.tensorHom_eq`)

These read the tensor of `Mod_alg(k)` (`Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal`, node
`lem_mod_alg_double_category_symmetric_monoidal`: `tensorHor M N := ModHor.of (modAlgTensorBimod M N)`,
`modAlgTensorBimod M N := restrict (μinv A C) (μinv B D) (externalTensor M N)`, `ModAlg.tensorHor_eq_restrict`,
`ModAlg.tensorHor_X`) through Theorem 5.1 (i) (`Horizontal.tensorHom_eq`). -/
-- RA-DEPENDENT BEGIN

/-- `M ⊗ₘ N` is the external tensor product `M ⊗_k N` (`Cattrace.Bimod.externalTensor`: the module `M.X ⊗ N.X` with
`(a ⊗ a') (m ⊗ n) (b ⊗ b') = (a m b) ⊗ (a' n b')`), read as a bimodule over `G (X ⊗ Y)` and `G (X' ⊗ Y')` through the
monoid isomorphisms `μ⁻¹` of identity underlying map (`Cattrace.Bimod.restrict`, `inverseμIso`). -/
theorem tensorHom_toBimod {X X' Y Y' : Morita k} (M : X ⟶ X') (N : Y ⟶ Y') :
    ModHor.toBimod (M ⊗ₘ N) =
      restrict (inverseμIso X.as Y.as).inv (inverseμIso X'.as Y'.as).inv
        (externalTensor (ModHor.toBimod M) (ModHor.toBimod N)) := rfl

/-- The `k`-module under `M ⊗ₘ N` is `M ⊗_k N`. -/
theorem tensorHom_X {X X' Y Y' : Morita k} (M : X ⟶ X') (N : Y ⟶ Y') :
    (ModHor.toBimod (M ⊗ₘ N)).X =
      ModuleCat.of k ((ModHor.toBimod M).X ⊗[k] (ModHor.toBimod N).X) := rfl

/-- `⊗` on 2-cells: for bimodule maps `α : M ⟶ M'`, `β : N ⟶ N'`, the 2-cell `α ⊗ β` of `Morita k` (the pseudofunctor
`⊗` on the 2-cell `α ×ₘ β` of `Morita k × Morita k`) has underlying linear map `α ⊗_k β` (`TensorProduct.map`):
Theorem 5.1 (i) on 2-cells, `tensorFunctor_mapSq`, `ModAlg.tensorSq_hom`. (Not a clause of the row; recorded for the review.) -/
theorem tensorHom₂_hom {X X' Y Y' : Morita k} {M M' : X ⟶ X'} {N N' : Y ⟶ Y'} (α : M ⟶ M') (β : N ⟶ N') :
    ((tensorFun (Morita k)).map₂ (a := (X, Y)) (b := (X', Y')) (f := CategoryTheory.Prod.mkHom M N)
        (g := CategoryTheory.Prod.mkHom M' N') (CategoryTheory.Prod.mkHom α β)).hom =
      MonoidalCategoryStruct.tensorHom α.hom β.hom := rfl

/-- The 2-cell `α ⊗ β` of `Morita k` is the tensor `tensorG α β` of globular squares of `Mod_alg(k)`. -/
theorem tensorHom₂_eq_tensorG {X X' Y Y' : Morita k} {M M' : X ⟶ X'} {N N' : Y ⟶ Y'} (α : M ⟶ M') (β : N ⟶ N') :
    (tensorFun (Morita k)).map₂ (a := (X, Y)) (b := (X', Y')) (f := CategoryTheory.Prod.mkHom M N)
        (g := CategoryTheory.Prod.mkHom M' N') (CategoryTheory.Prod.mkHom α β) =
      MonoidalDoubleCategory.tensorG α β := rfl

/-- `M ⊗ₘ N` in the spelling of `Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal`, `modAlgTensorBimod`. -/
theorem tensorHom_toBimod_eq_modAlgTensorBimod {X X' Y Y' : Morita k} (M : X ⟶ X') (N : Y ⟶ Y') :
    ModHor.toBimod (M ⊗ₘ N) = modAlgTensorBimod (ModHor.toBimod M) (ModHor.toBimod N) := rfl

-- RA-DEPENDENT END

end Morita

end

end Cattrace
