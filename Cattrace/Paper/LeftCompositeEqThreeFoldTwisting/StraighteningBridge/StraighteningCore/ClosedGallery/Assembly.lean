import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.Bridge.ChainLeft
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.Bridge.ChainRight
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.Paper.LcResidueFlat

/-! # `lem_left_composite_closed_core_residue`: the Σ-residue R2 of the left closed core

`lcnResidueStatement d M N P` (`ClosedGallery/Natural.lean`): the hand straightening read at the fused box `N' = T* ⊙ N ⊙ T` and the generated straightening agree. Proof. The hand side is the left flat chain (`lcnResidue_left_flat`), the generated side the right flat chain (`lcnResidue_right_flat`) — the landed composites unfolded to their cells, the cast cells merged into one `eqToHom` per run by their cast facts (`lem_left_composite_closed_core_bridge_casts`); the two flat chains agree by `lcResidueFlat`, the instance of the Σ-gallery coherence theorem `sigma_gallery_coherence` through the core-instance encoding kit, at the 35 word equalities the cast facts give. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory ShadowDatum LcCore

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **R2, the Σ-residue** (`lem_left_composite_closed_core_residue`): `lcrHand d M N' P ; eshSplit = (W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ connOpen))) ; (eqToIso pentLFrameA_obj)⁻¹ ; Ψ_1 ; e_B ; (B4 ≅ C4^T) ; σ_T`. Both sides are flat chains of Σ cells and casts (the bridge), equal by the instance `lcResidueFlat` of the coherence theorem. -/
theorem leftComposite_closed_core_residue : lcnResidueStatement d M N P :=
  (LcBridge.lcnResidue_left_flat d M N P).trans
    ((lcResidueFlat d M N P
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (runitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((𝟙 (A ⊗ d.dual)) ⊗ₘ (lowerDatum d).coev) (isCast_lcHandGroup0 d M N P)))))
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (runitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((𝟙 (A ⊗ d.dual)) ⊗ₘ (lowerDatum d).coev) (isCast_lcHandGroup1 d M N P)))))
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (runitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((𝟙 (A ⊗ d.dual)) ⊗ₘ (lowerDatum d).coev) (isCast_lcHandGroup2 d M N P)))))
        (Exists.fst (isCast_lcHandGroup3 d M N P))
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (lunitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((lowerDatum d).coev ⊗ₘ (𝟙 (A ⊗ d.dual))) (isCast_lcHandGroup4 d M N P)))))
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (lunitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((lowerDatum d).coev ⊗ₘ (𝟙 (A ⊗ d.dual))) (isCast_lcHandGroup5 d M N P)))))
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (lunitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((lowerDatum d).coev ⊗ₘ (𝟙 (A ⊗ d.dual))) (IsCastIso.inv (isCast_lcHandGroup6 d M N P))))))
        (Exists.fst (IsCast.whiskerLeft (pentLWplus d M (lcnBoxN d N) P) (IsCast.whiskerLeft (lunitInv (A ⊗ d.dual)) (IsCast.whiskerLeft ((lowerDatum d).coev ⊗ₘ (𝟙 (A ⊗ d.dual))) (IsCastIso.inv (isCast_lcHandGroup7 d M N P))))))
        (Exists.fst (isCast_lcHandGroup8 d M N P))
        (Exists.fst (isCast_lcHandGroup9 d M N P))
        ((Exists.fst (isCast_lcnConnOpen d M N P)).trans (((pentLFrameA_obj d M N P (𝟙 (A ⊗ d.dual))).symm).trans (Exists.fst (isCast_pentLFrameAOpen_unit d M N P))))
        (Exists.fst (isCast_pentLnAStep7_unit d M N P))
        (Exists.fst (isCast_pentLnAStep9 d M N P (𝟙 (A ⊗ d.dual))))
        ((Exists.fst (isCast_pentLnAStep11 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep12_unit d M N P)).trans ((Exists.fst (isCast_pentLnAStep13_unit d M N P)).trans ((Exists.fst (isCast_pentLnAStep14 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep15 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep16 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep17 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep18 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep19 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep20 d M N P (𝟙 (A ⊗ d.dual)))))))))))))
        (Exists.fst (isCast_pentLnAStep22 d M N P (𝟙 (A ⊗ d.dual))))
        ((Exists.fst (isCast_pentLnAStep24 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep25 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep26 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep27 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep28 d M N P (𝟙 (A ⊗ d.dual))))))))
        (Exists.fst (isCast_pentLnAStep30_unit d M N P))
        (Exists.fst (isCast_pentLnAStep32 d M N P (𝟙 (A ⊗ d.dual))))
        ((Exists.fst (isCast_pentLnAStep34 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep35 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep36 d M N P (𝟙 (A ⊗ d.dual))))))
        ((Exists.fst (isCast_pentLnAStep38 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep39 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep40 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep41 d M N P (𝟙 (A ⊗ d.dual)))))))
        (Exists.fst (isCast_pentLnAStep43 d M N P (𝟙 (A ⊗ d.dual))))
        ((Exists.fst (isCast_pentLnAStep45_unit d M N P)).trans ((Exists.fst (isCast_pentLnAStep46 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep47 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep48 d M N P (𝟙 (A ⊗ d.dual)))))))
        ((Exists.fst (isCast_pentLnAStep50 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep51 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep52 d M N P (𝟙 (A ⊗ d.dual))))))
        ((Exists.fst (isCast_pentLnAStep55 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep56 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep57 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep58 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep59 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep60 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep61 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep62 d M N P (𝟙 (A ⊗ d.dual)))).trans (Exists.fst (isCast_pentLnAStep63 d M N P (𝟙 (A ⊗ d.dual))))))))))))
        (((Exists.fst (isCast_pentLnAStep67 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep68 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep69 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep70 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep71 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep72 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep73 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep74 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep75 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep76 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep77 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep78 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep79 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep80 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep81 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep82 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep83 d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (isCast_pentLnAStep84_unit d M N P)).trans (Exists.fst (isCast_pentLnAStep85_unit d M N P)))))))))))))))))))).trans ((Exists.fst (isCast_pentLNA_eq_NB d M N P (𝟙 (A ⊗ d.dual)))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLnBStep14 d M N P (𝟙 (A ⊗ d.dual))))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLnBStep13 d M N P (𝟙 (A ⊗ d.dual))))).trans (Exists.fst (IsCastIso.inv (isCast_pentLnBStep12 d M N P (𝟙 (A ⊗ d.dual)))))))))
        ((Exists.fst (IsCastIso.inv (isCast_pentLnBStep7 d M N P (𝟙 (A ⊗ d.dual))))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLnBStep6 d M N P (𝟙 (A ⊗ d.dual))))).trans (Exists.fst (IsCastIso.inv (isCast_pentLnBStep5 d M N P (𝟙 (A ⊗ d.dual)))))))
        ((Exists.fst (IsCastIso.inv (isCast_pentLFrameBOpen_unit d M N P))).trans ((Exists.fst (isCast_pentLEB d M N P)).trans ((Exists.fst (IsCastIso.inv (isCast_pentLB4OpenClose d M N P))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLB4OpenStep9 d M N P))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLB4OpenStep8 d M N P))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLB4OpenStep7 d M N P))).trans ((Exists.fst (IsCastIso.inv (isCast_pentLB4OpenStep6 d M N P))).trans (Exists.fst (IsCastIso.inv (isCast_pentLB4OpenStep5 d M N P))))))))))
        (Exists.fst (IsCastIso.inv (isCast_pentLB4OpenStep1 d M N P)))
        ((Exists.fst (isCast_gamma2SlotS1Step3 d M N P d.T)).trans ((Exists.fst (isCast_gamma2SlotS1Step4 d M N P d.T)).trans (Exists.fst (isCast_gamma2SlotS1Step5 d M N P d.T))))
        ((Exists.fst (isCast_gamma2SlotS1Step7 d M N P d.T)).trans ((Exists.fst (isCast_gamma2SlotS1Step8 d M N P d.T)).trans (Exists.fst (isCast_gamma2SlotS1Step9 d M N P d.T))))
        (Exists.fst (isCast_gamma2SlotS1Step11 d M N P d.T))
        (Exists.fst (isCast_gamma2SlotS1Step14 d M N P d.T))
        ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotXi d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep13 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep12 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep11 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep10 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep9 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep8 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep7 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep6 d M N P d.T))).trans ((Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep5 d M N P d.T))).trans (Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep4 d M N P d.T)))))))))))))
        (Exists.fst (IsCastIso.inv (isCast_gamma2SlotJStep1 d M N P d.T)))
        (Exists.fst (IsCastIso.inv (isCast_gamma2SlotOpen d M N P d.T)))).trans
      (LcBridge.lcnResidue_right_flat d M N P).symm)

end TwoDualizableData

end Cattrace
