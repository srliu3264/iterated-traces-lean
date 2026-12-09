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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# xrs_frame_transport: the κ-square of the Σ step `g1eRBCarry16Step6` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR6` (κ of the word before) and `kR7` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The reverse of κ(w′)'s swap back (`kR7Step1` reversed): the side's swap on κ(w′)'s word, as the engine spells it. -/
noncomputable def g1eRBCarry16Step6Rev (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kR7Word1 d M N P ≅ XrsFrameTransport.kR7Word0 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((srcBottomPast d.coev (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).symm))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 1000000 in
/-- The swap back is the inverse of its reverse (the same whiskering structure, the brick's `.symm` toggled). -/
theorem g1eRBCarry16Step6Rev_inv (d : TwoDualizableData A) (M N P : A ⟶ A) : (XrsFrameTransport.kR7Step1 d M N P).inv = (g1eRBCarry16Step6Rev d M N P).hom := by
  unfold kR7Step1 g1eRBCarry16Step6Rev
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_inv, Bicategory.whiskerRightIso_hom, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]

syntax "cc_g1eRBCarry16Step6" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_g1eRBCarry16Step6) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.merge_θ; cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.merge_W; cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_g1eRBCarry16Step6; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_g1eRBCarry16Step6; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_g1eRBCarry16Step6; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_g1eRBCarry16Step6; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_g1eRBCarry16Step6)
      | (apply Cattrace.CastConj.comp_right; cc_g1eRBCarry16Step6))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step's swap against the reverse of κ(w′)'s swap back, on the same word (local route: 11 layers peeled). -/
theorem castSq_g1eRBCarry16Step6_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (g1eRBCarry16Step6 d M N P).hom (g1eRBCarry16Step6Rev d M N P).hom := by
  simp only [g1eRBCarry16Step6, g1eRBCarry16Step6Rev, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 11 (refine CastConj.whiskerLeft _ ?_)
  first
    | exact CastConj.refl _
    | (cc_g1eRBCarry16Step6
       all_goals first
         | exact IsCast.eqToHom _
         | kit_closure
         | rfl)

/-- **κ-square of the Σ step `g1eRBCarry16Step6`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_g1eRBCarry16Step6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step6 d M N P).hom ≫ (XrsFrameTransport.kR7C d M N P).hom = (XrsFrameTransport.kR6C d M N P).hom := by
  simp only [kR6C, kR7C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR6C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (by rw [g1eRBCarry16Step6Rev_inv d M N P]; exact castSq_g1eRBCarry16Step6_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR6Step5_isCast d M N P) (CastConj.cast_left (kR6Step6_isCast d M N P) (CastConj.comp_left (kR7Step6_isCast d M N P) (CastConj.comp_left (kR7Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
