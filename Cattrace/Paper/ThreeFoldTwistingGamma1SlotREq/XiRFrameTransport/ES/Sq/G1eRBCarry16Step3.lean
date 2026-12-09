import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part2
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part3
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1Open
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P20
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# xrs_frame_transport: the κ-square of the Σ step `g1eRBCarry16Step3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR3` (κ of the word before) and `kR4` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The Σ-sequences differ: κ(w) [('C2', 'Ca'), ('Ed', 'Ca'), ('C7', 'Ca'), ('C7', 'Ed')], the side [('E6', 'C7'), ('C2', 'Ca'), ('Ed', 'Ca'), ('C7', 'E6'), ('C7', 'Ca'), ('C7', 'Ed')]. -/
@[reassoc]
theorem kapSq_g1eRBCarry16Step3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step3 d M N P).hom ≫ (XrsFrameTransport.kR4C d M N P).hom = (XrsFrameTransport.kR3C d M N P).hom := by
  -- far commutation in the iso spelling (hand J's text): far_A = a κ cell `σ` two letters above the step `τ` (the step is `τ.inv` on the rest),
  -- far_B = the step `τ` (as `τ.inv`) two letters above a κ cell `θ`, far_C = a κ cast `σ` two letters above a κ swap `θ`, both `.hom`
  have far_A : ∀ {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
      (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S' ≅ S),
      (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).inv ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
        ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).inv := by
    intro a b c e e' f₁ f₂ g₁ g₂ S S' σ τ
    have h := sigma_far_comm σ τ.inv
    simp only [Category.assoc] at h
    simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Category.assoc] using h.symm
  have far_B : ∀ {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
      (τ : g₁ ≫ g₂ ≅ f₁ ≫ f₂) (θ : S ≅ S'),
      ((α_ g₁ g₂ S).symm ≪≫ whiskerRightIso τ S ≪≫ α_ f₁ f₂ S).inv ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ θ)).hom =
        (whiskerLeftIso f₁ (whiskerLeftIso f₂ θ)).hom ≫ ((α_ g₁ g₂ S').symm ≪≫ whiskerRightIso τ S' ≪≫ α_ f₁ f₂ S').inv := by
    intro a b c e e' f₁ f₂ g₁ g₂ S S' τ θ
    have h := sigma_far_comm_inv τ θ.hom
    simp only [Category.assoc] at h
    simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_inv, Category.assoc] using h
  have lift : ∀ {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : q ≅ p} {y : q ≅ r} {y' : p ≅ s} {x' : r ≅ s},
      x.inv ≫ y.hom = y'.hom ≫ x'.inv →
      (whiskerLeftIso w x).inv ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').inv := by
    intro a b c w p q r s x y y' x' h
    simp only [whiskerLeftIso_inv, whiskerLeftIso_hom, ← whiskerLeft_comp, h]
  -- κ(w′) = κ(w)'s first four cells (letters 10–11, 9–10, 15, 14–15; disjoint from the step's 12–13) ≫ undo ≫ κ(w)[4:];
  -- the step's U brick re-spelled on κ(w′)/κ(w)'s words 1..3 (the bridge's text, the words ascribed); after the fourth exchange it is the undo itself
  have e1 : (g1eRBCarry16Step3 d M N P).hom ≫ (XrsFrameTransport.kR4Step1 d M N P).hom = (XrsFrameTransport.kR3Step1 d M N P).hom ≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) : XrsFrameTransport.kR4Word1 d M N P ≅ XrsFrameTransport.kR3Word1 d M N P).inv := by
    unfold g1eRBCarry16Step3 g1eRBCarry16U3 XrsFrameTransport.kR3Step1 XrsFrameTransport.kR4Step1
    exact lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (far_A _ _)))))))))
  have e2 : (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) : XrsFrameTransport.kR4Word1 d M N P ≅ XrsFrameTransport.kR3Word1 d M N P).inv ≫ (XrsFrameTransport.kR4Step2 d M N P).hom = (XrsFrameTransport.kR3Step2 d M N P).hom ≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) : XrsFrameTransport.kR4Word2 d M N P ≅ XrsFrameTransport.kR3Word2 d M N P).inv := by
    unfold XrsFrameTransport.kR3Step2 XrsFrameTransport.kR4Step2
    exact lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (far_A _ _))))))))
  have e3 : (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) : XrsFrameTransport.kR4Word2 d M N P ≅ XrsFrameTransport.kR3Word2 d M N P).inv ≫ (XrsFrameTransport.kR4Step3 d M N P).hom = (XrsFrameTransport.kR3Step3 d M N P).hom ≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) : XrsFrameTransport.kR4Word3 d M N P ≅ XrsFrameTransport.kR3Word3 d M N P).inv := by
    unfold XrsFrameTransport.kR3Step3 XrsFrameTransport.kR4Step3
    exact lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (far_B _ _)))))))))))
  have e4 : (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) : XrsFrameTransport.kR4Word3 d M N P ≅ XrsFrameTransport.kR3Word3 d M N P).inv ≫ (XrsFrameTransport.kR4Step4 d M N P).hom = (XrsFrameTransport.kR3Step4 d M N P).hom ≫ (XrsFrameTransport.kR4Step5 d M N P).inv := by
    unfold XrsFrameTransport.kR3Step4 XrsFrameTransport.kR4Step4 XrsFrameTransport.kR4Step5
    exact lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (far_B _ _)))))))))))
  simp only [XrsFrameTransport.kR3C, XrsFrameTransport.kR4C, Iso.trans_hom]
  rw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3, reassoc_of% e4, Iso.inv_hom_id_assoc]
  rfl


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
