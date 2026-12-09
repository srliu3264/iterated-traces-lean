import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue

/-!
# The frame of block A' of the right hand-stage reading, part 4 of 11 (`lem_right_composite_closed_core`, part HandRead.Support.AFrameEqs4)

The landed dictionaries `hsRADict11 … hsRADict12` factored through the frame dictionary `hsRAFrame`, their `rebr` piece and the sink pieces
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

/-- `hsRADict11` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict11_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict11 d M N P =
      hsRAGlueH11 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) d.dual ⊗ₘ 𝟙 A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (braid ((d.dual ⊗ A) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh11 d ≪≫ hsRARebr11 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE9 d M N P := by
  ext
  simp only [hsRADict11, hsRAGlueH11, hsRAGlueE9, hsRACoh11_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsRADict12` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict12_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict12 d M N P =
      hsRAGlueH12 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (braid ((d.dual ⊗ A) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh12 d ≪≫ hsRARebr12 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE10 d M N P := by
  ext
  simp only [hsRADict12, hsRAGlueH12, hsRAGlueE10, hsRACoh12_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
