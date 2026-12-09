import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.UnitDefectsOfRunitTensor
import Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore
import Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The source pass itself from the unit-syllepsis product and one combined unit leaf

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand UQ, 2026-12-02). The source pass — marked (H5) in the declaration
docstrings — is the proposition `SourcePassSquare c c'` of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`, for two
sources `c : I ⟶ R' ⊗ A` and `c' : I ⟶ Z` out of the unit 0-cell `I`. Its unit content enters as HYPOTHESES; no unit statement is proved
here. No sink and no syllepsis cell occur.

The hypotheses, with the letters of the declaration docstrings:

* the four reduction statements of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`:
  `SourcePassMirrorNatural c c'`, `SourcePassLowerNatural c c'`, `SourcePassMirrorCore c`, `SourcePassLowerCore c`;
* (T1) `SourcePassCoreDefect R' A` (`Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects`): the unit core of the source pass holds up
  to the cell `sourcePassCoreDefect R' A`, the inverse of the `ζ`-defect on the crossing `unitZetaCrossingDefect R' A` — written
  `Δ_H(R',A)`, a 2-automorphism of the braiding `b_{R',A}` — whiskered by the other letters of the core's source word;
* the modification fact `UnitZetaTensorDefectNatural R' f` (`Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural`);
* the product `UnitSyllepsisProduct T R'` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`) and the combined leaf (Ξ₁₂)
  `BraidNatRunitTensorWeak T R'` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`), at the pair `(T, R')`.

The theorems:

* `whiskerLeft_sourcePassCoreDefect_eq_id c` — if the defect on the crossing is the identity behind the source,
  `c ◁ Δ_H(R',A) = 𝟙`, then so is the core's defect cell: `c ◁ sourcePassCoreDefect R' A = 𝟙`.
* `sourcePassDefectOf_coreDefect_eq_refl c c'` — then the defect cell of the source pass,
  `sourcePassDefectOf c c' (sourcePassCoreDefect R' A)`, is the identity.
* `sourcePassSquare_of_coreDefect c c'` — then the four reduction statements and (T1) give `SourcePassSquare c c'` itself.
* `sourcePassSquare_of_prod_of_runitTensor c₀ f c'` — for a source with a box read in, `c = c₀ ⊙ (U_{R'} ⊗ f)` with `c₀ : I ⟶ R' ⊗ T` and
  `f : T ⟶ A`: the product and the leaf (Ξ₁₂) at `(T, R')`, the modification fact at `f`, (T1) and the four reduction statements at
  `c` give `SourcePassSquare (c₀ ⊙ (U_{R'} ⊗ f)) c'`. No unit leaf at the pair `(R', A)` is assumed.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it.

**Proof.** `sourcePassSquareUpTo_of_core` of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction` gives the source
pass up to the defect cell, which the first two theorems make the identity. For the last theorem
`unitZetaCrossingDefect_eq_refl_of_prod_of_runitTensor T R'` makes `Δ_H(R',T)` the identity and
`whiskerLeft_unitZetaCrossingDefect_of_natural R' c₀ f` carries that to `(c₀ ⊙ (U_{R'} ⊗ f)) ◁ Δ_H(R',A) = 𝟙` — both of
`Cattrace.Bicategory.Monoidal.Weak.UnitDefectsOfRunitTensor`.

**Use.** A later module applies the last theorem at
`(R', T, A, c₀, f) = (dR.dual, R, S, dR.coev, M)`, the source of the head square with the box `M` read in.

**Source.** No document states them; the reduction of the source pass to its unit core is made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- If the `ζ`-defect on the crossing `b_{R',A}` dies behind the source `c`, the core's defect cell dies behind `c`. -/
theorem whiskerLeft_sourcePassCoreDefect_eq_id
    (h0 : c ◁ (unitZetaCrossingDefect R' A).hom = 𝟙 (c ≫ braid R' A)) :
    c ◁ (sourcePassCoreDefect R' A).hom = 𝟙 (c ≫ sourcePassCoreSrc R' A) := by
  have hinv : c ◁ (unitZetaCrossingDefect R' A).inv = 𝟙 (c ≫ braid R' A) := by
    apply (cancel_epi (c ◁ (unitZetaCrossingDefect R' A).hom)).1
    rw [whiskerLeft_hom_inv, h0, Category.comp_id]
  simp only [sourcePassCoreDefect, whiskerRightIso_hom, Iso.symm_hom]
  rw [whisker_assoc_symm, hinv]
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- If the `ζ`-defect on the crossing `b_{R',A}` dies behind the source `c`, the defect cell of the source pass is the identity. -/
theorem sourcePassDefectOf_coreDefect_eq_refl
    (h0 : c ◁ (unitZetaCrossingDefect R' A).hom = 𝟙 (c ≫ braid R' A)) :
    sourcePassDefectOf c c' (sourcePassCoreDefect R' A) = Iso.refl _ := by
  have hD := whiskerLeft_sourcePassCoreDefect_eq_id c h0
  ext
  simp only [sourcePassDefectOf, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hD,
    Category.id_comp, Iso.hom_inv_id, id_whiskerRight]

/-- **(H5) itself from the reduction, (T1) and the death of the defect behind the source.** -/
theorem sourcePassSquare_of_coreDefect (hM₁ : SourcePassMirrorNatural c c') (hL₁ : SourcePassLowerNatural c c')
    (hM₂ : SourcePassMirrorCore c) (hL₂ : SourcePassLowerCore c) (hT : SourcePassCoreDefect R' A)
    (h0 : c ◁ (unitZetaCrossingDefect R' A).hom = 𝟙 (c ≫ braid R' A)) : SourcePassSquare c c' := by
  have h := sourcePassSquareUpTo_of_core c c' (sourcePassCoreDefect R' A) hM₁ hL₁ hM₂ hL₂ hT
  unfold SourcePassSquareUpTo at h
  rw [sourcePassDefectOf_coreDefect_eq_refl c c' h0, Iso.refl_trans] at h
  exact h

/-- **(H5) for a source with a box read in, from the product and the combined leaf (Ξ₁₂) at the pair `(T, R')`** — no leaf of the
head: `c = c₀ ⊙ (U_{R'} ⊗ f)`. -/
theorem sourcePassSquare_of_prod_of_runitTensor {T : B} (c₀ : unitObj B ⟶ R' ⊗ T) (f : T ⟶ A) (c' : unitObj B ⟶ Z)
    (hP : UnitSyllepsisProduct T R') (hΞ : BraidNatRunitTensorWeak T R') (hN : UnitZetaTensorDefectNatural R' f)
    (hT : SourcePassCoreDefect R' A)
    (hM₁ : SourcePassMirrorNatural (c₀ ≫ (𝟙 R' ⊗ₘ f)) c') (hL₁ : SourcePassLowerNatural (c₀ ≫ (𝟙 R' ⊗ₘ f)) c')
    (hM₂ : SourcePassMirrorCore (c₀ ≫ (𝟙 R' ⊗ₘ f))) (hL₂ : SourcePassLowerCore (c₀ ≫ (𝟙 R' ⊗ₘ f))) :
    SourcePassSquare (c₀ ≫ (𝟙 R' ⊗ₘ f)) c' :=
  sourcePassSquare_of_coreDefect (c₀ ≫ (𝟙 R' ⊗ₘ f)) c' hM₁ hL₁ hM₂ hL₂ hT
    (whiskerLeft_unitZetaCrossingDefect_of_natural R' c₀ f hN
      (unitZetaCrossingDefect_eq_refl_of_prod_of_runitTensor T R' hP hΞ))

end BraidedMonoidalBicategory

end Cattrace
