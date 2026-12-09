import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-! # `CompareThreeShadowsRearrangementCompatRight.G1RhoBOpenHelpers`: `pentRRhoB` is a cast

G1 helpers (hand C of G3's right residue, text protocol, 2026-10-30; prefix `rcRg1_`) for the frozen statement `rcR_RhoB_opened`
of `…CompatRight.RhoBOpen`. Under the quasistrict fields (`coord/changes/quasistrict.md`; `Cattrace.Bicategory.Monoidal.Quasistrict`)
every cell of `pentRRhoB`'s three steps and closing is a cast: step 1 is `tlComp₃₁` of `slotConj` (the tensorators
`tensorRightComp₃`, `tensorLeftComp₃`, the unit `assocUnit` of `a`, the coherence isos of `⊙`), step 2 is `tlWhisk` of `slotIso` at
the two syllepsis cells `ν_{A*,A}` (casts by the σ block, `isCast_syllepsis`), step 3 is `tlComp₁₂` of `slotSinkSrc`
(`tensorRightComp⁻¹`, `lunitUnitIso'` = the unit of `L`), the closing is bicategorical coherence. Each lemma is closed by G4's
`kit_closure` (`NecklaceCasts.Tactic`), which splits the iso along `≪≫`, `whiskerLeftIso`, `whiskerRightIso`, `≪⊗≫`, the
coherence isos, `map₂Iso` and unfolds a named cell that has no `isCast_` lemma. The statement module uses `rcRg1_isCast_pentRRhoB`
(the cells it defines itself, `rcR_openB0` and `rcR_RhoBOpen`, are closed inline there, since this module cannot import it). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 1 of `pentRRhoB` (`tlComp₃₁ A (slotConj …)` with the associators of `⊙`) is a cast. -/
theorem rcRg1_isCast_pentRRhoBStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentRRhoBStep1 d M N P) := by
  kit_closure

/-- Step 2 of `pentRRhoB` (`tlWhisk A (slotIso …)` at the two syllepsis cells) is a cast (σ block). -/
theorem rcRg1_isCast_pentRRhoBStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentRRhoBStep2 d M N P) := by
  kit_closure

/-- Step 3 of `pentRRhoB` (`tlComp₁₂ A (slotSinkSrc …)` with the associator) is a cast. -/
theorem rcRg1_isCast_pentRRhoBStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentRRhoBStep3 d M N P) := by
  kit_closure

/-- The closing associators of `pentRRhoB` are a cast. -/
theorem rcRg1_isCast_pentRRhoBClose (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentRRhoBClose d M N P) := by
  kit_closure

/-- `pentRRhoB : B'^{Z₀'} ≅ B3'` is a cast: the composite of its three steps and the closing. -/
theorem rcRg1_isCast_pentRRhoB (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (pentRRhoB d M N P) := by
  unfold pentRRhoB
  exact (rcRg1_isCast_pentRRhoBStep1 d M N P).trans ((rcRg1_isCast_pentRRhoBStep2 d M N P).trans
    ((rcRg1_isCast_pentRRhoBStep3 d M N P).trans (rcRg1_isCast_pentRRhoBClose d M N P)))

end TwoDualizableData

end Cattrace
