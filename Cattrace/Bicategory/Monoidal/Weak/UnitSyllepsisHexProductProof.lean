import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.NuRVar
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProduct
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProductProof.Pasting

/-!
# (HEX) proved: the unit-syllepsis product on its hexagon side, from the three axiom instances

G3 hand PX, 2026-12-02; DAG node `lem_unit_syllepsis_breen_product_weak` (its de-mated form). The statement is G4's proposition
`UnitSyllepsisHexProduct X Z` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProduct`, G4 hand UN): for 0-cells `X`, `Z` of a sylleptic
monoidal bicategory in the fully weak sense, the seven cells `unitHexH₀ X Z` — `S₁(Z,X,I)`, `R₁(Z,I,X)⁻¹`, the square of `b` at
`(U_I, b_{X,Z})`, `R₁(I,X,Z)`, `S₁(X,I,Z)⁻¹`, the square of `b` at `(b_{I,X}, U_Z)`, `U_Z ⊗ ν_{I,X}` — followed by `ν_{I⊗X,Z}` are `ν_{I,Z⊗X}` followed
by `U_I ⊗ ν_{X,Z}`. No unitor occurs. Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the Breen polytope
(l. 1793-1940) and the two sylleptic axioms (l. 1942-2087); the combination is this project's (scalar shadow:
`lean/.sandbox/G3/xi_fit_PX/probe/scalar_shadow_product.py`, the second certificate). Binder `[SyllepticMonoidalBicategoryWeak B]`: Breen and
the two sylleptic axioms; no symmetry axiom, no unit axiom.

**Proof** (`unitSyllepsisHexProduct`; the pasting itself is `UnitSyllepsisHexProductProof.Pasting`, in a bare bicategory).
(1) BREEN. The four middle cells are the cells of the class field `breen I X Z`, with `S₁(X,I,Z)` in the place of its `S′₁(X,I,Z)`:
by definition `S₁(X,I,Z)⁻¹` is `S′₁(X,I,Z)⁻¹` followed by the counit of `a_{Z,X,I}`. Solving Breen's equation for them, the block is
`R₁(I,Z,X)` on `b_{I,Z⊗X}`, that counit, and `S″₁(I,X,Z)⁻¹` (`unitHex_breen_block`). `S₁(Z,X,I)` is the unit of `a_{Z,X,I}` followed by
`S″₁(Z,X,I)` (`unitHex_var_unit`); unit and counit meet in the right triangle of `a_{Z,X,I}`.
(2) THE SYLLEPSIS AGAINST `S`. Unfolded to the class cells, `S″₁(I,X,Z)⁻¹` is `S_{I,X,Z}⁻¹` and the counit of `a_{Z,I,X}`, and `R₁(Z,I,X)⁻¹` is
`R_{Z,I,X}⁻¹`, that counit and the inverse unit of `a_{I,X,Z}`; with `ν_{I⊗X,Z}` they are, by the landed `syllepsis_hexS_counit_form I X Z`
and the right triangles of `a_{Z,I,X}` and `a_{I,X,Z}`, the inverse unit of `a_{Z,I,X}` followed by the syllepses of the strands
`ν_{I,Z} ⊗ U_X`, the counit of `a_{I,Z,X}`, `U_I ⊗ ν_{X,Z}` (`unitHex_S_side`).
(3) THE SYLLEPSIS AGAINST `R`. `S″₁(Z,X,I)` followed by `U_Z ⊗ ν_{I,X}`, the inverse unit of `a_{Z,I,X}`, `ν_{I,Z} ⊗ U_X` and the counit of
`a_{I,Z,X}` is `R₁(I,Z,X)⁻¹` followed by `ν_{I,Z⊗X}` — the landed `syllepsis_hexR_counit_form_var₁ I X Z`. `R₁(I,Z,X)` and its inverse cancel;
what is left is `ν_{I,Z⊗X}` and `U_I ⊗ ν_{X,Z}` (`unitHex_pasting`). ∎
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **(HEX)**: the hexagon side of the unit-syllepsis product followed by `ν_{I⊗X,Z}` is `ν_{I,Z⊗X}` followed by `U_I ⊗ ν_{X,Z}` — from the
Breen axiom at `(I, X, Z)` and the two sylleptic hexagon axioms at `(I, Z, X)` and `(I, X, Z)`. -/
theorem unitSyllepsisHexProduct (X Z : B) : UnitSyllepsisHexProduct X Z := by
  -- `S₁(Z,X,I)` is the unit of `a_{Z,X,I}` followed by `S″₁(Z,X,I)`
  have hS1 := unitHex_var_unit (hexS Z X (unitObj B)) (assocUnit Z X (unitObj B)) (assocCounit (unitObj B) Z X)
    (hexSVar₁ Z X (unitObj B)) (hexSVarLast Z X (unitObj B))
    (by
      simp only [hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
        Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    (by
      simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
  -- the Breen block
  have hBk := unitHex_breen_block (hexRVar₁ (unitObj B) X Z) (braidNat (𝟙 (unitObj B)) (braid X Z)) (hexRVar₁ (unitObj B) Z X)
    (hexSVarFirst X (unitObj B) Z) (braidNat (braid (unitObj B) X) (𝟙 Z)) (hexSVarLast (unitObj B) X Z)
    (assocCounit Z X (unitObj B)) (hexSVar₁ X (unitObj B) Z)
    (by
      simp only [hexSVar₁, varSrcLast, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory)
    (by
      refine Eq.trans ?_ (Eq.trans (BraidedMonoidalBicategoryWeak.breen (unitObj B) X Z) ?_) <;> bicategory)
  -- the S side
  have hSs := unitHex_S_side (hexS (unitObj B) X Z) (hexR Z (unitObj B) X) (assocUnit Z (unitObj B) X)
    (assocCounit Z (unitObj B) X) (assocUnit_assocCounit_right Z (unitObj B) X) (assocUnit (unitObj B) X Z)
    (assocCounit (unitObj B) X Z) (assocUnit_assocCounit_right (unitObj B) X Z) (syllepsis (unitObj B ⊗ X) Z)
    (whiskerRightEquivCounit (syllepsis (unitObj B) Z) X) (assocCounit (unitObj B) Z X)
    (whiskerLeftEquivCounit (unitObj B) (syllepsis X Z)) (hexRVar₁ Z (unitObj B) X) (hexSVarLast (unitObj B) X Z)
    (by
      simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
        whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory)
    (by
      simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory)
    (by
      have h := syllepsis_hexS_counit_form (unitObj B) X Z
      simp only [syllepsisHexSStrands, syllepsisHexSBundle, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h
      refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory)
  -- the assembly, with the R side
  have key := unitHex_pasting (hexSVar₁ Z X (unitObj B)) (hexSVarLast Z X (unitObj B)) (hexRVar₁ Z (unitObj B) X)
    (hexRVar₁ (unitObj B) Z X) (hexSVarLast (unitObj B) X Z) (assocUnit Z X (unitObj B)) (assocCounit Z X (unitObj B))
    (assocUnit_assocCounit_right Z X (unitObj B)) (assocUnit Z (unitObj B) X) (assocCounit (unitObj B) Z X)
    (whiskerLeftEquivCounit Z (syllepsis (unitObj B) X)) (whiskerRightEquivCounit (syllepsis (unitObj B) Z) X)
    (whiskerLeftEquivCounit (unitObj B) (syllepsis X Z)) (syllepsis (unitObj B) (Z ⊗ X)) (syllepsis (unitObj B ⊗ X) Z) _
    hS1 hBk hSs
    (by
      refine Eq.trans ?_ (Eq.trans (syllepsis_hexR_counit_form_var₁ (unitObj B) X Z) ?_) <;> bicategory)
  unfold UnitSyllepsisHexProduct
  apply Iso.ext
  simp only [unitHexH₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (Eq.trans key ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
