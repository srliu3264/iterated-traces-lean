import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue

/-!
# The frame of block A' of the right hand-stage reading, part 6 of 11 (`lem_right_composite_closed_core`, part HandRead.Support.AFrameEqs6)

The landed dictionaries `hsRADict15 … hsRADict16` factored through the frame dictionary `hsRAFrame`, their `rebr` piece and the sink pieces
(`hsRADict_k_eq`), with the regrouping of the hand words (`hsRAGlueH_k`) and of the braid segments (`hsRACoh_k`, a `rebr` with its explicit
chain), continuing `Support.AFrame` (G4 worker, gen_right_frameA.py).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- `hsRADict15` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict15_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict15 d M N P =
      hsRAGlueH15 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 A) ≫ (braid ((A ⊗ d.dual) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ braid (A ⊗ d.dual) d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh15 d ≪≫ hsRARebr15 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE12 d M N P := by
  ext
  simp only [hsRADict15, hsRAGlueH15, hsRAGlueE12, hsRACoh15_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsRADict16` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict16_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict16 d M N P =
      hsRAGlueH16 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 A) ≫ (braid ((A ⊗ d.dual) ⊗ d.dual) A) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ braid (A ⊗ d.dual) d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh16 d ≪≫ hsRARebr16 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE12 d M N P := by
  ext
  simp only [hsRADict16, hsRAGlueH16, hsRAGlueE12, hsRACoh16_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
