import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Stair
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Squares
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Rebr

/-! # `XiCoreL_S1UnitSide.StairSkel`: the staircase of (U), inverted, is one letter skeleton (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). The slide `slideUnder₂T` inverted is a skeleton followed
by the bookkeeping of the erased slide word and the right unitor (`xcLS1_u_slide_skel`, from `Slide.xcLS1_u_slide_sq` and
`Skel.xcLS1_u_slide_shape_eq_skel`); G4's bricks `sinkBottomPast` are skeletons (`Skel.xcLS1_u_sbp_skel`); the staircase `xcLS1_uStair`
inverted is their `squarePaste` (`Skel.xcLS1_u_stair_symm_shape`), pasted by the landed `Paste.xcLS1_t_skel_paste` into ONE skeleton on
the station in G4's shape, with the pasted pair-grouping bookkeeping `xcLS1_uκ` (Rebr), the squares `xcLS1_u𝕋g`, `xcLS1_u𝔼g` (Squares) and
the fired bookkeeping `xcLS1_urEg` (Rebr): **`xcLS1_uStair_symm_skel`**. Footprint: the bookkeeping node (`rebr`, `rebr_subst`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The staircase with G4's bricks' 1-cells read as the fired letters `xcLS1_tF1 … tF5`, `xcLS1_tE7` (`rfl`). -/
theorem xcLS1_uStair_eq (d : TwoDualizableData A) :
    xcLS1_uStair d =
      whiskerRightIso (slideUnder₂T d.coevDual A d.dual (xcLS1_tY d).eval) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _
          (compNat (sinkBottomPast d.coevDual (xcLS1_tF1 d).eval).symm (compNat (sinkBottomPast d.coevDual (xcLS1_tF2 d).eval).symm
            (compNat (sinkBottomPast d.coevDual (xcLS1_tF3 d).eval).symm (compNat (sinkBottomPast d.coevDual (xcLS1_tF4 d).eval).symm
              (compNat (sinkBottomPast d.coevDual (xcLS1_tF5 d).eval).symm (sinkBottomPast d.coevDual (xcLS1_tE7 d)).symm))))) ≪≫
        (α_ _ _ _).symm := rfl

/-- **The slide is a skeleton** (inverted): the slide word's transport and unit removal between the sink's associator merged, the sink's
form at the head, the slide's bookkeeping `xcLS1_uRfin⁻¹` and the sink's form at station 1; followed by the bookkeeping of the erased slide
word to the identity, whiskered, and the right unitor. -/
theorem xcLS1_u_slide_skel (d : TwoDualizableData A) :
    (slideUnder₂T d.coevDual A d.dual (xcLS1_tY d).eval).symm =
      xcLS1_tlift_skel _ _ _ (Iso.refl _) _ _ (xcLS1_uRfin d).symm _ _ (xcLS1_tSinkBr d.coevDual _ (xcLS1_uι1 d)) _ _ _ _
          (Word.transport d.coevDual (xcLS1_uMw d)) (Word.eraseNat (xcLS1_uMw d) (xcLS1_uMw_proper d) (xcLS1_uMw_holes d)) _
          (xcLS1_tSinkS d) _ (Iso.refl _) (xcLS1_tAInMerge d) ≪≫
        whiskerLeftIso _ (xcLS1_uMeId d).symm ≪≫ ρ_ _ := by
  rw [xcLS1_u_slide_sq]
  exact xcLS1_u_slide_shape_eq_skel

set_option maxHeartbeats 4000000 in
/-- **The staircase, inverted, is one skeleton** on the station in G4's shape: the slide's skeleton pasted with the six bricks'. -/
theorem xcLS1_uStair_symm_skel (d : TwoDualizableData A) :
    (xcLS1_uStair d).symm =
      xcLS1_tlift_skel _ _ _ (Iso.refl _) _ _ (xcLS1_uκ d) _ _ (xcLS1_tSinkT d) _ _ _ _ (xcLS1_u𝕋g d) (xcLS1_u𝔼g d) _
        (xcLS1_tSinkS d) _ (xcLS1_urEg d) (xcLS1_tAInMerge d) := by
  rw [xcLS1_uStair_eq, xcLS1_u_sbp_skel d.coevDual (xcLS1_tF1 d).eval (xcLS1_uι1 d) (xcLS1_uι2 d),
    xcLS1_u_sbp_skel d.coevDual (xcLS1_tF2 d).eval (xcLS1_uι2 d) (xcLS1_uι3 d),
    xcLS1_u_sbp_skel d.coevDual (xcLS1_tF3 d).eval (xcLS1_uι3 d) (xcLS1_uι4 d),
    xcLS1_u_sbp_skel d.coevDual (xcLS1_tF4 d).eval (xcLS1_uι4 d) (xcLS1_uι5 d),
    xcLS1_u_sbp_skel d.coevDual (xcLS1_tF5 d).eval (xcLS1_uι5 d) (xcLS1_tι6 d),
    xcLS1_u_sbp_skel d.coevDual (xcLS1_tE7 d) (xcLS1_tι6 d) (xcLS1_tι6 d)]
  erw [xcLS1_u_stair_symm_shape6 _ _ _ (xcLS1_u_slide_skel d)]
  erw [xcLS1_u_skel_paste7_refl]
  erw [xcLS1_u_skel_trans_wl_refl]
  rfl

end

end TwoDualizableData

end Cattrace
