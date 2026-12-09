import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-! # `CompareThreeShadowsRearrangementCompat.G1RhoBOpenHelpers`: the first three steps of `pentLRhoB` and `rcL_open0BSlot` are casts

G1 helpers (hand C of G3's left residue, text protocol, 2026-10-30; prefix `rcLg1_`) for the frozen statement `rcL_rhoB_open` of
`…Compat.RhoBOpen`. Under the quasistrict fields (`coord/changes/quasistrict.md`; `Cattrace.Bicategory.Monoidal.Quasistrict`) the
first three steps of `pentLRhoB` are casts: step 1 is `tlComp₃₁` of `slotConj` (the tensorators `tensorRightComp₃`,
`tensorLeftComp₃`, the unit `assocUnit` of `a`, the coherence isos of `⊙`), step 2 is `tlWhisk` of `slotIso` at the two syllepsis
cells `ν_{A*,A}` (casts by the σ block, `isCast_syllepsis`), step 3 is `tlComp₁₂` of `slotSinkSrc` (`tensorRightComp⁻¹`,
`lunitUnitIso'` = the unit of `L`); and so is the opening `rcL_open0BSlot` (`nestIso [A]` = `tlWhisk A` of `openSlotFour`:
`tensorRightComp⁻¹` thrice, `assocUnit` twice, `lunitUnitIso'`; `nestSplit₄` = `nestComp` = `tensorLeftComp⁻¹` and the associators).
Steps 4–7 of `pentLRhoB` are NOT casts (step 4 is the Σ-cell `blockInterchange M E_8`); the statement module cancels them as a
common factor of its two sides. Each lemma is closed by G4's `kit_closure` (`NecklaceCasts.Tactic`), which splits the iso along
`≪≫`, `whiskerLeftIso`, `whiskerRightIso`, `≪⊗≫`, the coherence isos, `map₂Iso` and unfolds a named cell that has no `isCast_`
lemma. The cells the statement module defines itself (`nestedSylPairCancel`, `rcL_rhoBCancel1/2`) are closed inline there, since
this module cannot import it. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 1 of `pentLRhoB` (`tlComp₃₁ A (slotConj …)` with the associators of `⊙`) is a cast. -/
theorem rcLg1_isCast_pentLRhoBStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentLRhoBStep1 d M N P) := by
  kit_closure

/-- Step 2 of `pentLRhoB` (`tlWhisk A (slotIso …)` at the two syllepsis cells) is a cast (σ block). -/
theorem rcLg1_isCast_pentLRhoBStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentLRhoBStep2 d M N P) := by
  kit_closure

/-- Step 3 of `pentLRhoB` (`tlComp₁₂ A (slotSinkSrc …)` with the associator) is a cast. -/
theorem rcLg1_isCast_pentLRhoBStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentLRhoBStep3 d M N P) := by
  kit_closure

/-- The composite of the first three steps of `pentLRhoB`, at the hom level, is a cast. -/
theorem rcLg1_isCast_pentLRhoBSteps123 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast ((pentLRhoBStep1 d M N P).hom ≫ (pentLRhoBStep2 d M N P).hom ≫ (pentLRhoBStep3 d M N P).hom) :=
  IsCast.comp (rcLg1_isCast_pentLRhoBStep1 d M N P)
    (IsCast.comp (rcLg1_isCast_pentLRhoBStep2 d M N P) (rcLg1_isCast_pentLRhoBStep3 d M N P))

/-- The opening `rcL_open0BSlot` of the start word `B^{Z₀'}` (`nestIso [A] (openSlotFour …)`, `nestSplit₄ [A]`) is a cast. -/
theorem rcLg1_isCast_open0BSlot (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (rcL_open0BSlot d M N P) := by
  kit_closure

end TwoDualizableData

end Cattrace
