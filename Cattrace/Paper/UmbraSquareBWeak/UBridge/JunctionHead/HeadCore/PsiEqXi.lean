import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.PsiEqXiAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore

/-!
# The three-object cell `Ψ(X, V, Z)` is the three-block braiding cell `Ξ_{Z,X,V}`

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`psiEqXi (X V Z : B) : PsiEqXi X V Z`.

The proposition is that of its statement module, unchanged: `PsiEqXi X V Z` is `psiCell X V Z = threeBlockXiIso Z X V`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts`). It is the first of the three parts into which that module
cuts the top square of the junction head core; it is used there at `(R', S ⊗ S', R)` and at `(R' ⊗ S, S', R)`. `psiCell X V Z`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`) and `threeBlockXiIso Z X V` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`)
are two isomorphisms from `b_{X,V⊗Z} ⊙ a_{V,Z,X} ⊙ b_{V,Z⊗X}` to `a•_{X,V,Z} ⊙ b_{X⊗V,Z} ⊙ a•_{Z,X,V}`, each with one syllepsis `ν_{X,V}`.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement module; the landed triangle identity
of the syllepsis cited below is stated over it. Both cells are typed over `SyllepticMonoidalBicategoryStructWeak`.

**Proof.** Both cells unfold to chains on the common source word, with the same four middle cells (the hexagon `R` at `(V, Z, X)` in
its variant form, the hexagon `S` at `(V, X, Z)` inverted, a unit of `a` inverted and a counit of `a`). They compose to the same
2-cell by `PsiEqXiAbstract.psiEqXi_abs` (any bicategory, one letter per 1-cell and per cell;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.PsiEqXiAbstract`), whose hypotheses are closed by:

* the head: `Ξ` opens with `hexRVar₁ X V Z` (both ends of the first hexagon reversed) and closes `a•_{V,Z,X} ⊙ a_{V,Z,X}` by the counit,
  `Ψ` opens with the first hexagon reversed at its first factor only — `hexRVar₁` unfolded, and the left triangle identity
  `assocUnit_assocCounit_left V Z X` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`);
* the tail: `braidNat_symm_braidNat_inv_symm Z` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5`) at the
  equivalence `b_{X,V} ⊣ b_{V,X}`, with the syllepsis as unit and counit and the triangle identity
  `syllepsis_left_triangle_explicit X V` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`): the pseudonaturality cell of the
  braiding at `(b_{V,X}, U_Z)` inverted, then the counit `ν_{X,V} ⊗ U_Z`, is the cell at `(b_{X,V}, U_Z)`, then the counit `U_Z ⊗ ν_{X,V}`;
  the unit forms of that landed statement are the inverses of the counit forms by `whiskerRightEquivUnit_symm_eq` and
  `whiskerLeftEquivCounit_symm_eq` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate`).

Syllepsis count 1 on both sides. Nothing of the classes is used beyond the facts named above.

**Source.** No document states it; the proposition is a comparison of two cells of this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Ψ(X, V, Z) = Ξ_{Z,X,V}`: the three-object cell of `Θ^m_R` is the three-block braiding cell. -/
theorem psiEqXi (X V Z : B) : PsiEqXi X V Z := by
  unfold PsiEqXi
  have hL : whiskerLeftEquivUnit Z (syllepsis X V).symm = (whiskerLeftEquivCounit Z (syllepsis X V)).symm :=
    (congrArg Iso.symm (whiskerLeftEquivCounit_symm_eq Z (syllepsis X V).symm)).symm
  have hLand := congrArg Iso.hom (braidNat_symm_braidNat_inv_symm Z (syllepsis X V).symm (syllepsis V X)
    (syllepsis_left_triangle_explicit X V))
  rw [whiskerRightEquivUnit_symm_eq (syllepsis X V) Z, hL] at hLand
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hLand
  have key := PsiEqXiAbstract.psiEqXi_abs
    (varSrcFirst (assocCounit X V Z) (hexR X V Z))
    (varSrcLast (assocUnit V Z X) (varSrcFirst (assocCounit X V Z) (hexR X V Z)))
    (assocUnit V Z X) (assocCounit V Z X)
    (varSrcLast (assocUnit Z X V) (varSrcFirst (assocCounit V Z X) (hexR V Z X)))
    (hexS V X Z) (assocUnit V X Z) (assocCounit Z V X)
    (braidNat (braid V X) (𝟙 Z)) (whiskerRightEquivCounit (syllepsis X V) Z)
    (braidNat (braid X V) (𝟙 Z)) (whiskerLeftEquivCounit Z (syllepsis X V))
    (by
      simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    (assocUnit_assocCounit_left V Z X)
    (by refine Eq.trans ?_ (hLand.trans ?_) <;> bicategory)
  apply Iso.ext
  simp only [psiCell, threeBlockXiIso, hexRVar₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
