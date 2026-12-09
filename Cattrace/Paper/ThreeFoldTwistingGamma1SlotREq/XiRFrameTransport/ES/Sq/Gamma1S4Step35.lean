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
# xrs_frame_transport: the κ-square of the Σ step `gamma1S4Step35` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR27` (κ of the word before) and `kR28` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The reverse of κ(w′)'s swap back (`kR28Step1` reversed): the side's swap on κ(w′)'s word, as the engine spells it. -/
noncomputable def gamma1S4Step35Rev (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kR28Word1 d M N P ≅ XrsFrameTransport.kR28Word0 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.coevDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _)))))))))))))))))

set_option maxHeartbeats 1000000 in
/-- The swap back is the inverse of its reverse (the same whiskering structure, the brick's `.symm` toggled). -/
theorem gamma1S4Step35Rev_inv (d : TwoDualizableData A) (M N P : A ⟶ A) : (XrsFrameTransport.kR28Step1 d M N P).inv = (gamma1S4Step35Rev d M N P).hom := by
  unfold kR28Step1 gamma1S4Step35Rev
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_inv, Bicategory.whiskerRightIso_hom, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]

syntax "cc_gamma1S4Step35" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_gamma1S4Step35) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.merge_θ; cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.merge_W; cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_gamma1S4Step35; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_gamma1S4Step35; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_gamma1S4Step35; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_gamma1S4Step35; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_gamma1S4Step35)
      | (apply Cattrace.CastConj.comp_right; cc_gamma1S4Step35))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step's swap against the reverse of κ(w′)'s swap back, on the same word (local route: 16 layers peeled). -/
theorem castSq_gamma1S4Step35_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (gamma1S4Step35 d M N P).hom (gamma1S4Step35Rev d M N P).hom := by
  simp only [gamma1S4Step35, gamma1S4Step35Rev, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 16 (refine CastConj.whiskerLeft _ ?_)
  first
    | exact CastConj.refl _
    | (cc_gamma1S4Step35
       all_goals first
         | exact IsCast.eqToHom _
         | kit_closure
         | rfl)

/-- **κ-square of the Σ step `gamma1S4Step35`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_gamma1S4Step35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step35 d M N P).hom ≫ (XrsFrameTransport.kR28C d M N P).hom = (XrsFrameTransport.kR27C d M N P).hom := by
  simp only [kR27C, kR28C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR27C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (by rw [gamma1S4Step35Rev_inv d M N P]; exact castSq_gamma1S4Step35_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.refl _))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
