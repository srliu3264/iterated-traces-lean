import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLg1sAOpStep23` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL22` (κ of the word before) and `kL23` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- Hand-class aux (G1 hand J): the region of the κ-words of `rcLg1sAOpStep23`'s heads — the strand `d.dual` sliding over the pair
`(d.dual ⊗ A)` under `A`, then the strand `A` sliding over it (κ(w)'s spelling, two letters) equal the block `A ⊗ d.dual` sliding over the pair
in one letter (κ(w′)'s spelling): the hexagon `hexSVar₁ A d.dual (d.dual ⊗ A)` (a cast, `isCast_hexSVar₁`), the associators casts. -/
private theorem rcLg1sAOpStep23_aux0 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))) = (assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
  rw [(isCast_hexSVar₁ A d.dual (d.dual ⊗ A)).choose]
  simp only [id_tensorHom_comp, Category.assoc, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sAOpStep23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sAOpStep23 d M N P) := by
  unfold rcLg1sAOpStep23
  kit_closure

/-! ### The end bridge: the step's move (`HSm`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLg1sAOpStep23Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL22Word39 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLg1sAOpStep23Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual))))))) ≅ ((assocInv A d.dual (d.dual ⊗ A)) ≫ (((assoc A d.dual (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A))) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ (assoc (d.dual ⊗ A) A d.dual))))) ≫ (assoc d.dual A (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)) (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- The word after step 1: `Cc, C1, E8, Eb, C5, M, N, P, beta1, beta4, cross_Eb_o4+cross_Eb_o3, beta3, E6, Ca, Ed, b, bp, Ex, C2`. -/
abbrev ceRcLg1sAOpStep23Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 1: hexagon merge of `cross_Eb_o4`, `cross_Eb_o3`. -/
noncomputable def ceRcLg1sAOpStep23Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sAOpStep23Word0 d M N P ≅ ceRcLg1sAOpStep23Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ d.dual (tlComp₂₁ A (tlComp₂₁ A (tlComp₂₁ d.dual (tlComp₂₁ A (tlComp₂₁ d.dual ((ceRcLg1sAOpStep23Aux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))))))))) _)))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sAOpStep23Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sAOpStep23Step1 d M N P) := by
  unfold ceRcLg1sAOpStep23Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLg1sAOpStep23 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL22Word39 d M N P = RcLSideALeaf.kL23Word35 d M N P := by
  have e := (ceRcLg1sAOpStep23Step1_isCast d M N P).choose
  simp only [ceRcLg1sAOpStep23Word0, ceRcLg1sAOpStep23Word1, kL22Word39, kL23Word35, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N', 'E6'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step1 d M N P).hom (RcLSideALeaf.kL23Step1 d M N P).hom := by
  have hl : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step1 kL23Step1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N', 'E6'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step3 d M N P).hom (RcLSideALeaf.kL23Step3 d M N P).hom := by
  have hl : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step3 kL23Step3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N', 'E6'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step4 d M N P).hom (RcLSideALeaf.kL23Step4 d M N P).hom := by
  have hl : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step4 kL23Step4
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N', 'E6'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step5 d M N P).hom (RcLSideALeaf.kL23Step5 d M N P).hom := by
  have hl : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step5 kL23Step5
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N', 'E8'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step6 d M N P).hom (RcLSideALeaf.kL23Step6 d M N P).hom := by
  have hl : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step6 kL23Step6
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'E8', 'N'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step7 d M N P).hom (RcLSideALeaf.kL23Step7 d M N P).hom := by
  have hl : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step7 kL23Step7
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'beta1', 'beta4', 'Eb', 'E8', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step11 d M N P).hom (RcLSideALeaf.kL23Step10 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step11 kL23Step10
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [← hl]; simp only [Category.assoc]) (CastConj.refl _)

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'C5', 'E8', 'beta1', 'beta4', 'Eb', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step14 d M N P).hom (RcLSideALeaf.kL23Step13 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step14 kL23Step13
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [← hl]; simp only [Category.assoc]) (CastConj.refl _)

/-- Σ_9: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'E8', 'C5', 'Eb', 'beta1', 'beta4', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3', 'M', 'N'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step17 d M N P).hom (RcLSideALeaf.kL23Step16 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step17 kL23Step16
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [← hl]; simp only [Category.assoc]) (CastConj.refl _)

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'E8', 'Eb', 'C5', 'M', 'N', 'beta1', 'beta4', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step29 d M N P).hom (RcLSideALeaf.kL23Step26 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step29 kL23Step26
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_11: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'E8', 'Eb', 'C5', 'M', 'N', 'beta1', 'beta4', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step31 d M N P).hom (RcLSideALeaf.kL23Step28 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step31 kL23Step28
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_12: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'E8', 'Eb', 'C5', 'M', 'N', 'beta1', 'beta4', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step32 d M N P).hom (RcLSideALeaf.kL23Step29 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step32 kL23Step29
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- Σ_13: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'E8', 'Eb', 'C5', 'M', 'N', 'beta1', 'beta4', 'cross_Eb_o4', 'cross_Eb_o3', 'beta3'; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sAOpStep23_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL22Step33 d M N P).hom (RcLSideALeaf.kL23Step30 d M N P).hom := by
  have hl : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))))) = 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rcLg1sAOpStep23_aux0]
  unfold kL22Step33 kL23Step30
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W ?_
  refine CastConj.whiskerLeft_eq hl ?_
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.refl _

/-- **κ-square of the cast step `rcLg1sAOpStep23`** (engine kind `HSm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sAOpStep23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep23 d M N P).hom ≫ (RcLSideALeaf.kL23C d M N P).hom = (RcLSideALeaf.kL22C d M N P).hom ≫ eqToHom (castEnd_rcLg1sAOpStep23 d M N P) := by
  simp only [kL22C, kL23C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL22C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sAOpStep23_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head1 d M N P) (CastConj.cast_left (kL22Step2_isCast d M N P) (CastConj.comp_left (kL23Step2_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head2 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head3 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head4 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head5 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head6 d M N P) (CastConj.cast_left (kL22Step8_isCast d M N P) (CastConj.cast_left (kL22Step9_isCast d M N P) (CastConj.cast_left (kL22Step10_isCast d M N P) (CastConj.comp_left (kL23Step8_isCast d M N P) (CastConj.comp_left (kL23Step9_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head7 d M N P) (CastConj.cast_left (kL22Step12_isCast d M N P) (CastConj.cast_left (kL22Step13_isCast d M N P) (CastConj.comp_left (kL23Step11_isCast d M N P) (CastConj.comp_left (kL23Step12_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head8 d M N P) (CastConj.cast_left (kL22Step15_isCast d M N P) (CastConj.cast_left (kL22Step16_isCast d M N P) (CastConj.comp_left (kL23Step14_isCast d M N P) (CastConj.comp_left (kL23Step15_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head9 d M N P) (CastConj.cast_left (kL22Step18_isCast d M N P) (CastConj.cast_left (kL22Step19_isCast d M N P) (CastConj.cast_left (kL22Step20_isCast d M N P) (CastConj.cast_left (kL22Step21_isCast d M N P) (CastConj.cast_left (kL22Step22_isCast d M N P) (CastConj.cast_left (kL22Step23_isCast d M N P) (CastConj.cast_left (kL22Step24_isCast d M N P) (CastConj.cast_left (kL22Step25_isCast d M N P) (CastConj.cast_left (kL22Step26_isCast d M N P) (CastConj.cast_left (kL22Step27_isCast d M N P) (CastConj.cast_left (kL22Step28_isCast d M N P) (CastConj.comp_left (kL23Step17_isCast d M N P) (CastConj.comp_left (kL23Step18_isCast d M N P) (CastConj.comp_left (kL23Step19_isCast d M N P) (CastConj.comp_left (kL23Step20_isCast d M N P) (CastConj.comp_left (kL23Step21_isCast d M N P) (CastConj.comp_left (kL23Step22_isCast d M N P) (CastConj.comp_left (kL23Step23_isCast d M N P) (CastConj.comp_left (kL23Step24_isCast d M N P) (CastConj.comp_left (kL23Step25_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head10 d M N P) (CastConj.cast_left (kL22Step30_isCast d M N P) (CastConj.comp_left (kL23Step27_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head11 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep23_head12 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLg1sAOpStep23_head13 d M N P) (IsCast.comp (kL23Step31_isCast d M N P) (IsCast.comp (kL23Step32_isCast d M N P) (IsCast.comp (kL23Step33_isCast d M N P) (IsCast.comp (kL23Step34_isCast d M N P) (kL23Step35_isCast d M N P)))))) (IsCast.comp (kL22Step34_isCast d M N P) (IsCast.comp (kL22Step35_isCast d M N P) (IsCast.comp (kL22Step36_isCast d M N P) (IsCast.comp (kL22Step37_isCast d M N P) (IsCast.comp (kL22Step38_isCast d M N P) (kL22Step39_isCast d M N P))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
