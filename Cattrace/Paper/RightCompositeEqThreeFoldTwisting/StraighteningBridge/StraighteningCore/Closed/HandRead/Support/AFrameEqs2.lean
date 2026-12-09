import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue

/-!
# The frame of block A' of the right hand-stage reading, part 2 of 11 (`lem_right_composite_closed_core`, part HandRead.Support.AFrameEqs2)

The landed dictionaries `hsRADict7 … hsRADict8` factored through the frame dictionary `hsRAFrame`, their `rebr` piece and the sink pieces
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

/-- `hsRADict7` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict7_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict7 d M N P =
      hsRAGlueH7 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) d.dual ⊗ₘ 𝟙 A) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ braid (d.dual ⊗ A) A) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh7 d ≪≫ hsRARebr7 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE7 d M N P := by
  ext
  simp only [hsRADict7, hsRAGlueH7, hsRAGlueE7, hsRACoh7_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsRADict8` factored through the frame dictionary, its `rebr` piece and the sink pieces. -/
theorem hsRADict8_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict8 d M N P =
      hsRAGlueH8 d M N P ≪≫ hsRAFrame d M N P ((assocInv (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) d.dual ⊗ₘ 𝟙 A) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerRightIso (hsRACoh8 d ≪≫ hsRARebr8 d M N P) (hsRASufE1 d M N P)) ≪≫
        whiskerLeftIso (hsRAPreE d M N P) (whiskerLeftIso (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) (hsRASufIso2 d M N P)) ≪≫ hsRAGlueE8 d M N P := by
  ext
  simp only [hsRADict8, hsRAGlueH8, hsRAGlueE8, hsRACoh8_hom, hsRAFrame_hom, hsRAPreIso, hsRASufIso1, hsRASufIso2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
