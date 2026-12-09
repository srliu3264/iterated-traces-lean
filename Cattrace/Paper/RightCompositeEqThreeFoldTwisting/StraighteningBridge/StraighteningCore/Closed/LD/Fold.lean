import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R7
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R8
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R9
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R10
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R11
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R12
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R13
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R14
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R15
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R16
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R17
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R18
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R19
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R20
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R21
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R22
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R23
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R24
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R25
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R26
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R27
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R28
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Words

/-!
# The right ladder fold `rcLadder` (W2 worker, `rl_fold.py`; RL_PLAN.md §1, §5)

The 28 insertion squares `rcl<k>LDt` (`LD/R1..R28`) pasted into one: the right hand program `P_H' = hsRA ≪≫ hsRB ≪≫ hsRC ≪≫ hsRD` (28 moves,
`HandStage/A..D`) followed by the last insertion `rcl28B` equals the first insertion `rcl1A` followed by the lifted program `P_H'⁺ = rcl1M4 ≪≫ …
≪≫ rcl28M4`. The 27 links `rcl<k>_link : rcl<k+1>A = rcl<k>B` are `rfl` (the same insertion run on the same word, emitted twice); the two end
words are frozen by text in `LD/Words` (`rcl1AWord4_eq`, `rcl28BWord4_eq`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The 27 joints -/

/-- Joint 1: the insertion run on the hand's word after move 1, spelled for move 2 and for move 1. -/
theorem rcl1_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2A d M N P = rcl1B d M N P := rfl

/-- Joint 2: the insertion run on the hand's word after move 2, spelled for move 3 and for move 2. -/
theorem rcl2_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl3A d M N P = rcl2B d M N P := rfl

/-- Joint 3: the insertion run on the hand's word after move 3, spelled for move 4 and for move 3. -/
theorem rcl3_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl4A d M N P = rcl3B d M N P := rfl

/-- Joint 4: the insertion run on the hand's word after move 4, spelled for move 5 and for move 4. -/
theorem rcl4_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl5A d M N P = rcl4B d M N P := rfl

/-- Joint 5: the insertion run on the hand's word after move 5, spelled for move 6 and for move 5. -/
theorem rcl5_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl6A d M N P = rcl5B d M N P := rfl

/-- Joint 6: the insertion run on the hand's word after move 6, spelled for move 7 and for move 6. -/
theorem rcl6_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl7A d M N P = rcl6B d M N P := rfl

/-- Joint 7: the insertion run on the hand's word after move 7, spelled for move 8 and for move 7. -/
theorem rcl7_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8A d M N P = rcl7B d M N P := rfl

/-- Joint 8: the insertion run on the hand's word after move 8, spelled for move 9 and for move 8. -/
theorem rcl8_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl9A d M N P = rcl8B d M N P := rfl

/-- Joint 9: the insertion run on the hand's word after move 9, spelled for move 10 and for move 9. -/
theorem rcl9_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10A d M N P = rcl9B d M N P := rfl

/-- Joint 10: the insertion run on the hand's word after move 10, spelled for move 11 and for move 10. -/
theorem rcl10_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11A d M N P = rcl10B d M N P := rfl

/-- Joint 11: the insertion run on the hand's word after move 11, spelled for move 12 and for move 11. -/
theorem rcl11_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12A d M N P = rcl11B d M N P := rfl

/-- Joint 12: the insertion run on the hand's word after move 12, spelled for move 13 and for move 12. -/
theorem rcl12_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl13A d M N P = rcl12B d M N P := rfl

/-- Joint 13: the insertion run on the hand's word after move 13, spelled for move 14 and for move 13. -/
theorem rcl13_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl14A d M N P = rcl13B d M N P := rfl

/-- Joint 14: the insertion run on the hand's word after move 14, spelled for move 15 and for move 14. -/
theorem rcl14_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl15A d M N P = rcl14B d M N P := rfl

/-- Joint 15: the insertion run on the hand's word after move 15, spelled for move 16 and for move 15. -/
theorem rcl15_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl16A d M N P = rcl15B d M N P := rfl

/-- Joint 16: the insertion run on the hand's word after move 16, spelled for move 17 and for move 16. -/
theorem rcl16_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl17A d M N P = rcl16B d M N P := rfl

/-- Joint 17: the insertion run on the hand's word after move 17, spelled for move 18 and for move 17. -/
theorem rcl17_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl18A d M N P = rcl17B d M N P := rfl

/-- Joint 18: the insertion run on the hand's word after move 18, spelled for move 19 and for move 18. -/
theorem rcl18_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl19A d M N P = rcl18B d M N P := rfl

/-- Joint 19: the insertion run on the hand's word after move 19, spelled for move 20 and for move 19. -/
theorem rcl19_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl20A d M N P = rcl19B d M N P := rfl

/-- Joint 20: the insertion run on the hand's word after move 20, spelled for move 21 and for move 20. -/
theorem rcl20_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl21A d M N P = rcl20B d M N P := rfl

/-- Joint 21: the insertion run on the hand's word after move 21, spelled for move 22 and for move 21. -/
theorem rcl21_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl22A d M N P = rcl21B d M N P := rfl

/-- Joint 22: the insertion run on the hand's word after move 22, spelled for move 23 and for move 22. -/
theorem rcl22_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl23A d M N P = rcl22B d M N P := rfl

/-- Joint 23: the insertion run on the hand's word after move 23, spelled for move 24 and for move 23. -/
theorem rcl23_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24A d M N P = rcl23B d M N P := rfl

/-- Joint 24: the insertion run on the hand's word after move 24, spelled for move 25 and for move 24. -/
theorem rcl24_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25A d M N P = rcl24B d M N P := rfl

/-- Joint 25: the insertion run on the hand's word after move 25, spelled for move 26 and for move 25. -/
theorem rcl25_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl26A d M N P = rcl25B d M N P := rfl

/-- Joint 26: the insertion run on the hand's word after move 26, spelled for move 27 and for move 26. -/
theorem rcl26_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27A d M N P = rcl26B d M N P := rfl

/-- Joint 27: the insertion run on the hand's word after move 27, spelled for move 28 and for move 27. -/
theorem rcl27_link (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28A d M N P = rcl27B d M N P := rfl

/-! ### The hand program and its lift -/

/-- The right hand program `P_H'`: the 28 moves of `HandStage/A..D` as one iso `hsRAWord0 ≅ hsRDWord2`. -/
noncomputable def rcPH (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord0 d M N P ≅ hsRDWord2 d M N P :=
  hsRA d M N P ≪≫ hsRB d M N P ≪≫ hsRC d M N P ≪≫ hsRD d M N P

/-- The lifted right hand program `P_H'⁺`: the 28 lifted moves on the lifted words, `rcl1AWord4 ≅ rcl28BWord4`. -/
noncomputable def rcPHplus (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl1AWord4 d M N P ≅ rcl28BWord4 d M N P :=
  rcl1M4 d M N P ≪≫
    rcl2M4 d M N P ≪≫
    rcl3M4 d M N P ≪≫
    rcl4M4 d M N P ≪≫
    rcl5M4 d M N P ≪≫
    rcl6M4 d M N P ≪≫
    rcl7M4 d M N P ≪≫
    rcl8M4 d M N P ≪≫
    rcl9M4 d M N P ≪≫
    rcl10M4 d M N P ≪≫
    rcl11M4 d M N P ≪≫
    rcl12M4 d M N P ≪≫
    rcl13M4 d M N P ≪≫
    rcl14M4 d M N P ≪≫
    rcl15M4 d M N P ≪≫
    rcl16M4 d M N P ≪≫
    rcl17M4 d M N P ≪≫
    rcl18M4 d M N P ≪≫
    rcl19M4 d M N P ≪≫
    rcl20M4 d M N P ≪≫
    rcl21M4 d M N P ≪≫
    rcl22M4 d M N P ≪≫
    rcl23M4 d M N P ≪≫
    rcl24M4 d M N P ≪≫
    rcl25M4 d M N P ≪≫
    rcl26M4 d M N P ≪≫
    rcl27M4 d M N P ≪≫
    rcl28M4 d M N P

/-- **The right ladder fold (LD')**: the hand program followed by the last insertion is the first insertion followed by the lifted program. -/
theorem rcLadder (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcPH d M N P).hom ≫ (rcl28B d M N P).hom = (rcl1A d M N P).hom ≫ (rcPHplus d M N P).hom := by
  simp only [rcPH, rcPHplus, hsRA, hsRB, hsRC, hsRD, Iso.trans_hom, Category.assoc]
  rw [rcl28LDt, rcl27_link, reassoc_of% rcl27LDt, rcl26_link, reassoc_of% rcl26LDt, rcl25_link, reassoc_of% rcl25LDt, rcl24_link, reassoc_of% rcl24LDt, rcl23_link, reassoc_of% rcl23LDt, rcl22_link, reassoc_of% rcl22LDt, rcl21_link, reassoc_of% rcl21LDt, rcl20_link, reassoc_of% rcl20LDt, rcl19_link, reassoc_of% rcl19LDt, rcl18_link, reassoc_of% rcl18LDt, rcl17_link, reassoc_of% rcl17LDt, rcl16_link, reassoc_of% rcl16LDt, rcl15_link, reassoc_of% rcl15LDt, rcl14_link, reassoc_of% rcl14LDt, rcl13_link, reassoc_of% rcl13LDt, rcl12_link, reassoc_of% rcl12LDt, rcl11_link, reassoc_of% rcl11LDt, rcl10_link, reassoc_of% rcl10LDt, rcl9_link, reassoc_of% rcl9LDt, rcl8_link, reassoc_of% rcl8LDt, rcl7_link, reassoc_of% rcl7LDt, rcl6_link, reassoc_of% rcl6LDt, rcl5_link, reassoc_of% rcl5LDt, rcl4_link, reassoc_of% rcl4LDt, rcl3_link, reassoc_of% rcl3LDt, rcl2_link, reassoc_of% rcl2LDt, rcl1_link, reassoc_of% rcl1LDt]
end

end TwoDualizableData

end Cattrace
