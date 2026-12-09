import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAShapes
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenCells

/-!
# The openings of the γ₁ B-slot into its events (RESIDUES, SCOPE_CONJ.md §5: `rcL_conjG1sB`, Part 1)

The slot of `g1sB` at `Z := pentLZ0 d` is nested under the strands `P` with the rest `R` below its pair. Conjugated (`Zt = b4 ⊙ Z ⊙ b5`) it
opens into six events (`slotConj` backwards, then `openSlotFour`), bare (`Zs = Z`) into four (`openSlotFour`); the nest is distributed
over the events by `nestComp` (`rcL_nestSplit₆`, `rcL_nestSplit₄'`). Casts (kit rows `isCast_slotConj`, `isCast_nestIso_of`,
`isCast_nestComp`; `openSlotFour` by unfolding).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- Four nested events, no rest: the nest distributed over the four (`nestComp` thrice, right-nested). -/
def rcL_nestSplit₄' (P : List B) {X Y Z W V : B} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (e₃ : Z ⟶ W) (e₄ : W ⟶ V) :
    nestHom P (e₁ ≫ e₂ ≫ e₃ ≫ e₄) ≅ nestHom P e₁ ≫ (nestHom P e₂ ≫ (nestHom P e₃ ≫ nestHom P e₄)) :=
  nestComp P e₁ _ ≪≫ whiskerLeftIso _ (nestComp P e₂ _ ≪≫ whiskerLeftIso _ (nestComp P e₃ e₄))

/-- Six nested events in the bracketing `e₁ ≫ ((e₂ ≫ e₃ ≫ e₄ ≫ e₅) ≫ e₆)` that `slotConj` backwards and `openSlotFour` leave, split
and flattened (`nestComp` and `xlc_reg4`). -/
def rcL_nestSplit₆ (P : List B) {X Y Z W V U T : B} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (e₃ : Z ⟶ W) (e₄ : W ⟶ V) (e₅ : V ⟶ U) (e₆ : U ⟶ T) :
    nestHom P (e₁ ≫ ((e₂ ≫ e₃ ≫ e₄ ≫ e₅) ≫ e₆)) ≅
      nestHom P e₁ ≫ (nestHom P e₂ ≫ (nestHom P e₃ ≫ (nestHom P e₄ ≫ (nestHom P e₅ ≫ nestHom P e₆)))) :=
  nestComp P e₁ _ ≪≫ whiskerLeftIso _ (nestComp P _ e₆ ≪≫ whiskerRightIso (rcL_nestSplit₄' P e₂ e₃ e₄ e₅) _ ≪≫ (xlc_reg4 _ _ _ _ _).symm)

/-- The conjugated slot `Zt = b4 ⊙ pentLZ0 d ⊙ b5` on the pair `(A*, A)`, nested under `P` with the rest `R`, opened into its six
events `b4, b, Ex, E8, bp, b5` (`slotConj` backwards, `openSlotFour`, the nest split). -/
def rcL_conjG1sBOp6 (d : TwoDualizableData A) (P : List B) (R : B) :
    nestHom P (assocInv d.dual A R ≫ ((braid d.dual A ≫ pentLZ0 d ≫ braid A d.dual) ⊗ₘ 𝟙 R) ≫ assoc d.dual A R) ≅
      nestHom P (crossEv (braid d.dual A) R) ≫ (nestHom P (crossEv (braid A d.dual) R) ≫ (nestHom P (sinkEv d.ev R) ≫
        (nestHom P (srcEv d.evDual R) ≫ (nestHom P (crossEv (braid d.dual A) R) ≫ nestHom P (crossEv (braid A d.dual) R))))) :=
  nestIso P ((slotConj (pentLZ0 d) R).symm ≪≫
      whiskerLeftIso _ (whiskerRightIso (openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) R) _)) ≪≫
    rcL_nestSplit₆ P _ _ _ _ _ _

/-- The bare slot `Zs = pentLZ0 d` on the pair `(A, A*)`, nested under `P` with the rest `R`, opened into its four events
`b, Ex, E8, bp` (`openSlotFour`, the nest split). -/
def rcL_conjG1sBOp4 (d : TwoDualizableData A) (P : List B) (R : B) :
    nestHom P (assocInv A d.dual R ≫ (pentLZ0 d ⊗ₘ 𝟙 R) ≫ assoc A d.dual R) ≅
      nestHom P (crossEv (braid A d.dual) R) ≫ (nestHom P (sinkEv d.ev R) ≫ (nestHom P (srcEv d.evDual R) ≫ nestHom P (crossEv (braid d.dual A) R))) :=
  nestIso P (openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) R) ≪≫ rcL_nestSplit₄' P _ _ _ _

end

end TwoDualizableData

end Cattrace
