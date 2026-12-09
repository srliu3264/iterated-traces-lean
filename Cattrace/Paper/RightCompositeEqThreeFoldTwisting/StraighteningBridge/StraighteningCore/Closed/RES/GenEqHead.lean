import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqSquaresA1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqSquaresA2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqSquaresB
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqSlotCasts
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqWholeCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqParts36

/-!
# (GEN_eq) step (C), the assembly: `hHead` from the 77 pieces, and `GEN_eq_rcGenLanded` closed through `GEN_eq_rcGenLanded_of_head`.

G1 hand RS, 2026-11-17 (node `lem_rcg_gen_eq_landed`, steps (C6)/(D)). `GEN_eq_rcGenLanded_of_end` closes the sorry of `GenEq.lean` the moment the END cast `hEnd` is proved.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **hHead from the END cast**: GEN's steps 1–64 are the landed prefix `rcrUnitRemove⁻¹ ≫ pentRnA (𝟙 X) ≫ pentRNA_eq_NB (𝟙 X) ≫ (pentRNormB (𝟙 X))⁻¹ ≫ pentREB` —
the 77 landed cells rewritten by their transport squares (64), slot casts (10) and whole-cell casts (START proved, MIDDLE by definition, END the hypothesis `hEnd`), the erasure casts cancelling pairwise. -/
theorem rcgHead_eq_landed_of_end (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hEnd : (pentRFrameBOpen d M N P (𝟙 (A ⊗ d.dual))).inv ≫ (pentREB d M N P).hom = eqToHom (rcgEraseB0 d M N P)) :
    (rcgStep1 d M N P).hom ≫ (rcgStep2 d M N P).hom ≫ (rcgStep3 d M N P).hom ≫ (rcgStep4 d M N P).hom ≫ (rcgStep5 d M N P).hom ≫ (rcgStep6 d M N P).hom ≫ (rcgStep7 d M N P).hom ≫ (rcgStep8 d M N P).hom ≫ (rcgStep9 d M N P).hom ≫ (rcgStep10 d M N P).hom ≫ (rcgStep11 d M N P).hom ≫ (rcgStep12 d M N P).hom ≫ (rcgStep13 d M N P).hom ≫ (rcgStep14 d M N P).hom ≫ (rcgStep15 d M N P).hom ≫ (rcgStep16 d M N P).hom ≫ (rcgStep17 d M N P).hom ≫ (rcgStep18 d M N P).hom ≫ (rcgStep19 d M N P).hom ≫ (rcgStep20 d M N P).hom ≫ (rcgStep21 d M N P).hom ≫ (rcgStep22 d M N P).hom ≫ (rcgStep23 d M N P).hom ≫ (rcgStep24 d M N P).hom ≫ (rcgStep25 d M N P).hom ≫ (rcgStep26 d M N P).hom ≫ (rcgStep27 d M N P).hom ≫ (rcgStep28 d M N P).hom ≫ (rcgStep29 d M N P).hom ≫ (rcgStep30 d M N P).hom ≫ (rcgStep31 d M N P).hom ≫ (rcgStep32 d M N P).hom ≫ (rcgStep33 d M N P).hom ≫ (rcgStep34 d M N P).hom ≫ (rcgStep35 d M N P).hom ≫ (rcgStep36 d M N P).hom ≫ (rcgStep37 d M N P).hom ≫ (rcgStep38 d M N P).hom ≫ (rcgStep39 d M N P).hom ≫ (rcgStep40 d M N P).hom ≫ (rcgStep41 d M N P).hom ≫ (rcgStep42 d M N P).hom ≫ (rcgStep43 d M N P).hom ≫ (rcgStep44 d M N P).hom ≫ (rcgStep45 d M N P).hom ≫ (rcgStep46 d M N P).hom ≫ (rcgStep47 d M N P).hom ≫ (rcgStep48 d M N P).hom ≫ (rcgStep49 d M N P).hom ≫ (rcgStep50 d M N P).hom ≫ (rcgStep51 d M N P).hom ≫ (rcgStep52 d M N P).hom ≫ (rcgStep53 d M N P).hom ≫ (rcgStep54 d M N P).hom ≫ (rcgStep55 d M N P).hom ≫ (rcgStep56 d M N P).hom ≫ (rcgStep57 d M N P).hom ≫ (rcgStep58 d M N P).hom ≫ (rcgStep59 d M N P).hom ≫ (rcgStep60 d M N P).hom ≫ (rcgStep61 d M N P).hom ≫ (rcgStep62 d M N P).hom ≫ (rcgStep63 d M N P).hom ≫ (rcgStep64 d M N P).hom =
      (rcrUnitRemove d M N P).inv ≫ (pentRnA d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentRNA_eq_NB d M N P (𝟙 (A ⊗ d.dual))).hom ≫
        (pentRNormB d M N P (𝟙 (A ⊗ d.dual))).inv ≫ (pentREB d M N P).hom := by
  simp only [pentRnA, pentRNormB, pentRnB, Iso.trans_hom, Iso.trans_inv, Category.assoc, rcgWhole_start_inv, hEnd, rcgSq_mid,
    rcgSq_A1, rcgSq_A2, rcgSq_A3, rcgSq_A4, rcgSq_A5, rcgSq_A6, rcgSq_A7, rcgSq_A8, rcgSq_A9, rcgSq_A10, rcgSq_A11, rcgSq_A12, rcgSq_A13, rcgSq_A14, rcgSq_A15, rcgSq_A24, rcgSq_A25, rcgSq_A26, rcgSq_A27, rcgSq_A28, rcgSq_A29, rcgSq_A30, rcgSq_A31, rcgSq_A32, rcgSq_A33, rcgSq_A34, rcgSq_A35, rcgSq_A36, rcgSq_A37, rcgSq_A38, rcgSq_A39, rcgSq_A40, rcgSq_A41, rcgSq_A42, rcgSq_A43, rcgSq_A44, rcgSq_A45, rcgSq_A46, rcgSq_A47, rcgSq_A48, rcgSq_A49, rcgSq_A50, rcgSq_A51, rcgSq_A52, rcgSq_A53, rcgSq_A54, rcgSq_A55, rcgSq_A56, rcgSq_A57, rcgSq_A58, rcgSlot_A16, rcgSlot_A17, rcgSlot_A18, rcgSlot_A19, rcgSlot_A20, rcgSlot_A21, rcgSlot_A22, rcgSlot_A23, rcgSq_B15, rcgSq_B14, rcgSq_B13, rcgSq_B12, rcgSq_B11, rcgSq_B9, rcgSq_B7, rcgSq_B6, rcgSq_B5, rcgSq_B4, rcgSq_B3, rcgSq_B2, rcgSq_B1, rcgSlot_B10, rcgSlot_B8,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **(GEN_eq) from the END cast**: the generated program is the landed one, given the one cast `hEnd` (`GEN_eq_rcGenLanded_of_head` of
GenEqParts36 on `rcgHead_eq_landed_of_end`). With `hEnd` proved, `GEN_eq_rcGenLanded := GEN_eq_rcGenLanded_of_end d M N P hEnd`. -/
theorem GEN_eq_rcGenLanded_of_end (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hEnd : (pentRFrameBOpen d M N P (𝟙 (A ⊗ d.dual))).inv ≫ (pentREB d M N P).hom = eqToHom (rcgEraseB0 d M N P)) :
    (GEN d M N P).hom = (rcGenLanded d M N P).hom :=
  GEN_eq_rcGenLanded_of_head d M N P (rcgHead_eq_landed_of_end d M N P hEnd)

end TwoDualizableData

end Cattrace
