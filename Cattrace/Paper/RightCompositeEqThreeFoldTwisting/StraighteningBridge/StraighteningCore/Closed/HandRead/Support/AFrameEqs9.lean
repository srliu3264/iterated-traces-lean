import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue

/-!
# The frame of block A' of the right hand-stage reading, part 9 of 11 (`lem_right_composite_closed_core`, part HandRead.Support.AFrameEqs9)

The landed dictionaries `hsRADict19 … hsRADict20` factored through the frame dictionary `hsRAFrame`, their `rebr` piece and the sink pieces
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

/-- `hsRADict19` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict19_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict19 d M N P =
      hsRAGlueH19 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 A) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ braid d.dual A) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh19 d ≪≫ hsRARebr19 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE14 d M N P := by
  ext
  simp only [hsRADict19, hsRAGlueH19, hsRAGlueE14, hsRACoh19_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsRADict20` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict20_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict20 d M N P =
      hsRAGlueH20 d M N P ≪≫ hsRAFrame d M N P ((assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 A) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ braid d.dual A) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh20 d ≪≫ hsRARebr20 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE14 d M N P := by
  ext
  simp only [hsRADict20, hsRAGlueH20, hsRAGlueE14, hsRACoh20_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
