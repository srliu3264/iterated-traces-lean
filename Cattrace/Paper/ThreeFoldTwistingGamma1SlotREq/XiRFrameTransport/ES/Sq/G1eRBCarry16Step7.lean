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
# xrs_frame_transport: the κ-square of the Σ step `g1eRBCarry16Step7` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR7` (κ of the word before) and `kR8` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The Σ-sequences differ: κ(w) [('Ed', 'C5'), ('C2', 'Ca'), ('Ed', 'E6'), ('Ed', 'Ca'), ('C7', 'C5'), ('C7', 'E6'), ('C7', 'Ca'), ('C7', 'Ed')], the side [('E6', 'C2'), ('Ed', 'C5'), ('C2', 'E6'), ('C2', 'Ca'), ('Ed', 'E6'), ('Ed', 'Ca'), ('C7', 'C5'), ('C7', 'E6'), ('C7', 'Ca'), ('C7', 'Ed')]. -/
@[reassoc]
theorem kapSq_g1eRBCarry16Step7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step7 d M N P).hom ≫ (XrsFrameTransport.kR8C d M N P).hom = (XrsFrameTransport.kR7C d M N P).hom := by
  -- far commutation, the κ swap `σ` two letters above the step `τ` (the step is `τ.inv` on the rest):
  have far : ∀ {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
      (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S' ≅ S),
      (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).inv ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
        ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).inv := by
    intro a b c e e' f₁ f₂ g₁ g₂ S S' σ τ
    have h := sigma_far_comm σ τ.inv
    simp only [Category.assoc] at h
    simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Category.assoc] using h.symm
  have lift : ∀ {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : q ≅ p} {y : q ≅ r} {y' : p ≅ s} {x' : r ≅ s},
      x.inv ≫ y.hom = y'.hom ≫ x'.inv →
      (whiskerLeftIso w x).inv ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').inv := by
    intro a b c w p q r s x y y' x' h
    simp only [whiskerLeftIso_inv, whiskerLeftIso_hom, ← whiskerLeft_comp, h]
  have fcExch : (g1eRBCarry16Step7 d M N P).hom ≫ (XrsFrameTransport.kR8Step1 d M N P).hom =
      (XrsFrameTransport.kR7Step1 d M N P).hom ≫ (XrsFrameTransport.kR8Step2 d M N P).inv := by
    unfold g1eRBCarry16Step7 g1eRBCarry16U6 XrsFrameTransport.kR7Step1 XrsFrameTransport.kR8Step1 XrsFrameTransport.kR8Step2
    exact lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (far _ _)))))))))))
  simp only [XrsFrameTransport.kR7C, XrsFrameTransport.kR8C, Iso.trans_hom]
  rw [reassoc_of% fcExch, Iso.inv_hom_id_assoc]
  rfl


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
