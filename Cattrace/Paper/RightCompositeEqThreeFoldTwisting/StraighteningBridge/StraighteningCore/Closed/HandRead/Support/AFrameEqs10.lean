import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue

/-!
# The frame of block A' of the right hand-stage reading, part 10 of 11 (`lem_right_composite_closed_core`, part HandRead.Support.AFrameEqs10)

The landed dictionaries `hsRADict21 … hsRADict22` factored through the frame dictionary `hsRAFrame`, their `rebr` piece and the sink pieces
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

/-- `hsRADict21` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict21_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict21 d M N P =
      hsRAGlueH21 d M N P ≪≫ hsRAFrame d M N P ((assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ (assoc (A ⊗ d.dual) A d.dual) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh21 d ≪≫ hsRARebr21 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE15 d M N P := by
  ext
  simp only [hsRADict21, hsRAGlueH21, hsRAGlueE15, hsRACoh21_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsRADict22` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict22_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict22 d M N P =
      hsRAGlueH22 d M N P ≪≫ hsRAFrame d M N P ((assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (assoc (A ⊗ d.dual) A d.dual) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh22 d ≪≫ hsRARebr22 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE15 d M N P := by
  ext
  simp only [hsRADict22, hsRAGlueH22, hsRAGlueE15, hsRACoh22_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
