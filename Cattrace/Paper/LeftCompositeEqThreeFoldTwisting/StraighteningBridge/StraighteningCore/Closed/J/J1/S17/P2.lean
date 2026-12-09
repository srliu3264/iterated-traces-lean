import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.N7

/-!
# lcj1s17: part P2 of the generated module chain (G4 emitter)
Generated cells, words and squares; estimated 2 s.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- Cancellation: a move of the chain undone by the run's step 2. -/
theorem lcj1s17NK13 (d : TwoDualizableData A) (M N P : A ⟶ A) : (lcj1s17NC12 d M N P).hom ≫ (lcj1w32Step2 d M N P).hom = 𝟙 _ := by
  have h : (lcj1s17NC12 d M N P).hom = (lcj1w32Step2 d M N P).inv := by
    first
      | (simp only [lcj1s17NC12, lcj1w32Step2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, dtTlSymm, dtTrSymm, Category.assoc]; (try rfl); done)
      | (simp only [lcj1s17NC12, lcj1w32Step2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv]; erw [Iso.trans_hom, Iso.trans_inv]; (repeat erw [Category.assoc]); simp only [dtTlSymm, dtTrSymm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc])
  rw [h, Iso.inv_hom_id]

noncomputable def lcj1s17NX15Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≅ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- the residual's move 1 after the brick: hexagon merge of `k3`, `jE8`. -/
noncomputable def lcj1s17NC15 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w30Word4 d M N P ≅ lcj1w32Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ A ((lcj1s17NX15Aux1 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) (whiskerRightIso ((hexRVar₁ (d.dual ⊗ A) d.dual (A ⊗ d.dual)).symm) ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) _))))

end

end TwoDualizableData

end Cattrace
