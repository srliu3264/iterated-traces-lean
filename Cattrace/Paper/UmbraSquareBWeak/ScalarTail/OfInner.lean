import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf

/-!
# The scalar-tail square of the raw rearrangement in the form of the proposition `ScalarTailSquare`

The proposition `ScalarTailSquare dR dS s M N` of the statement module `Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar` says,
for events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R` and a scalar `s : I ⟶ I`:

`(gammaLower dRs dS M N).hom ≫ (sc dS.coev dS.ev dR.coev dR.ev s N M).hom = (dR.shTailIso s (M ≫ dS.T ≫ N)).hom ≫ (gammaLower dR dS M N).hom ▷ s`

with `dRs := dR.withSink (dR.ev ≫ s)` — the raw rearrangement at the sink `dR.ev ≫ s`, followed by the extraction `sc` of the scalar
from the zigzag box of its target word (`Cattrace.Bicategory.Monoidal.ScalarBox`), is the re-bracketing `shTailIso` of its
source word (three associators; `Cattrace.Paper.UmbraSquareBWeak.LeftHalf`) followed by the raw rearrangement at `dR.ev`,
whiskered by `s`. The docstrings of this family of modules call it N3. This module derives it from the square called (C) there,
which it takes as a hypothesis. Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ShadowEvents` (typed
and proved by SHEAF G4 hand N3, 2026-12-02).

* `shTailIso_hom_eq` — the re-bracketing `shTailIso` is the coherence isomorphism between the two words (by unfolding and
  coherence);
* `scalarTailSquare_of_inner : KappaInnerScalarTailSquare dR dS s M N → ScalarTailSquare dR dS s M N` — from `scalarTail_of_inner`
  of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage`; `KappaInnerScalarTailSquare`, the square (C) of `κ_{S,R}(N, M)` at its
  inner sink, is the proposition of that module;
* `scalarTailSquare_scZero` — the same equation with the extraction `scZero` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage` in the place of `sc`, with no hypothesis (from `scalarTail_scZero`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The re-bracketing `shTailIso` (three associators) is the coherence isomorphism between the two words. -/
theorem shTailIso_hom_eq (X : R ⟶ R) :
    (dR.shTailIso s X).hom =
      (bicategoricalIso (dR.coev ≫ ((X ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((dR.coev ≫ ((X ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom := by
  simp only [shTailIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- **N3 from its square (C)**: `ShadowEvents.ScalarTailSquare` (at the extraction `Cattrace.ScalarBox.sc`) follows from the
square of `κ_{S,R}(N, M)` at its inner sink with a scalar tail. -/
theorem scalarTailSquare_of_inner (hC : KappaInnerScalarTailSquare dR dS s M N) : ScalarTailSquare dR dS s M N := by
  unfold ScalarTailSquare
  rw [shTailIso_hom_eq]
  exact scalarTail_of_inner dR dS s M N hC

/-- **N3 for the stage extraction, unconditional**, in the form of `ScalarTailSquare`: `Γ[E'_R ≫ s] ≫ scZero = shTailIso ≫ Γ[E'_R] ▷ s`. -/
theorem scalarTailSquare_scZero :
    (gammaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (scZero dR dS s M N).hom =
      (dR.shTailIso s (M ≫ (dS.T ≫ N))).hom ≫ (gammaLower dR dS M N).hom ▷ s := by
  rw [shTailIso_hom_eq]
  exact scalarTail_scZero dR dS s M N

end Cattrace.ShadowEvents
