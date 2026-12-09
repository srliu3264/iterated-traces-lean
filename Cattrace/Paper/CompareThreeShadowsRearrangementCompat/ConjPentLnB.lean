import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBLadder

/-!
# The conjugation of `pentLnB d M N P (d.coevDual ≫ d.coev)` into the opened encoding: the same program on the opened words (`𝔚_B(Z₀)` opened → `N(Π_B)(Z₀)`)

`pentLnB d M N P (d.coevDual ≫ d.coev)` never moves the slot: its content `Z₀' = b ≫ E_x ≫ E*_8 ≫ b'` resp. `Z₀ = C*_2 ≫ C_5` is a passive factor of every step, so the
same 14 engine moves on the opened start word (`rcLW0BpentText`) give an iso `rcL_pentLnBOp` between the opened start word and the opened normal form,
with the SAME cell texts (the slot enters each step only through the `_` suffix of the window splice). The conjugation
`rcL_conjPentLnB` then says that the landed route, followed by the opening of the normal form, is the opening of the start word followed by the
opened route — step by step `whisker_exchange` and the naturality of the associators (every factor but the moves is a cast under the
quasistrict fields).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The conjugation of `pentLnB d M N P (d.coevDual ≫ d.coev)`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.2; PIECES.md. CLAIM: `pentLnB d M N P (d.coevDual ≫ d.coev) ≪≫ rcL_openBPent d M N P = rcL_open0BPent d M N P ≪≫ rcL_pentLnBOp d M N P`. PROOF: both sides are composites of the same 14 step cells; the openings act on the suffix (the slot's factors) only and every step's cell is a `whiskerLeftIso` prefix of a window splice `α⁻¹ ≪≫ whiskerRightIso brick _ ≪≫ α` whose suffix argument is the only place the slot occurs; `whisker_exchange` moves the opening through each step (the opening of the k-th word is the opening of the start word carried through the first k steps), and the two sides agree after `ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange_assoc, associator_naturality_*]`. Under the quasistrict fields a cast-only identity. -/
theorem rcL_conjPentLnB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    pentLnB d M N P (d.coevDual ≫ d.coev) ≪≫ rcL_openBPent d M N P = rcL_open0BPent d M N P ≪≫ rcL_pentLnBOp d M N P := by
  rw [rcL_conjPentLnB_h0, rcL_conjPentLnB_hN]
  exact rcL_conjPentLnB_ladder d M N P

end

end TwoDualizableData

end Cattrace
