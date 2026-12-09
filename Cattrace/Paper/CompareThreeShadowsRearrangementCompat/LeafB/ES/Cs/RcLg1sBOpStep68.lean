import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTwoSinks
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastStrand
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep68` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR67` (κ of the word before) and `kR68` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- Hand aux (G1 hand I). The core of `castSq_rcLg1sBOpStep68_head1` (KIND-DIFF): the sink `ev` of the pair `(d*, A)` past the sink letter of the second pair `(d*, A)` with the rest `d*`, read backwards (κ(w): the first pair above the second), against the engine's block crossing of the two pairs followed by the same swap read forwards (κ(w′): the second pair above the first), under `A, A, d*`. The Σ-library's two-sinks exchange `StarTwoSinks.star_two_sinks` (the first pair down past the whole bundle of the second pair and the rest, `sink_top_of_slide` for the rest back under the pair), inverted; the braid `b_{(d* A), (d* A) ⊗ d*}` is the engine's block letter followed by `d*` back over the first pair (the hexagon `braid_hex`, `braid_braid_eq_id`). -/
private theorem rcLg1sBOpStep68_aux1 (d : TwoDualizableData A) :
    CastConj (tlComp₂₂ A (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.ev (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).symm))).hom
      ((𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))) ◁ (tlComp₂₂ A (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.ev (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom) := by
  have hslide := sink_top_of_slide d.dual d.ev
  have hcT : IsCastIso (blockInterchange d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) := by kit_closure
  have hbr : HEq (braid (d.dual ⊗ A) ((d.dual ⊗ A) ⊗ d.dual)) (braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) := by
    rw [tensorObj_assoc d.dual A d.dual]
  have hc : HEq ((((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ braid (d.dual ⊗ A) d.dual)))) (braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) := by
    refine HEq.trans ?_ hbr
    refine heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ?_
    rw [braid_hex (d.dual ⊗ A) (d.dual ⊗ A) d.dual]
    simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, id_id_tensorHom_eq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have star := star_two_sinks [A, A, d.dual] d.ev d.ev rfl (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (heq_sinkLetter d.ev d.dual) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
    (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) hslide hcT _ hc
  simp only [nestComp₂₂, nestHom] at star
  have hT : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ braid (d.dual ⊗ A) d.dual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))) = 𝟙 _ := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, Category.assoc, reassoc_of% (braid_braid_eq_id (d.dual ⊗ A) d.dual), assocInv_comp_assoc,
      id_tensorHom_id, id_tensorHom_id]
  have hcc : ((((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ braid (d.dual ⊗ A) d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))) = ((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) := by
    simp only [Category.assoc]
    rw [hT, Category.comp_id]
  rw [hcc] at star
  have K := CastConj.inv (W := tlComp₂₂ A (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.ev (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))) (e := whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))) (tlComp₂₂ A (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.ev (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).symm))))
    (by simpa only [whiskerLeftIso_hom] using star)
  simp only [whiskerLeftIso_inv, MonoidalBicategory.tlComp₂₂_symm, Iso.symm_inv] at K
  simpa only [MonoidalBicategory.tlComp₂₂_symm, Iso.symm_hom] using K

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sBOpStep68_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep68 d M N P) := by
  unfold rcLg1sBOpStep68
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLg1sBOpStep68Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR67Word1 d M N P

/-- The word after step 1: `Cc, C1, Eb, C5, M, N, G1, G2a, G2b, s2, s3, s4, s5, s6, s7, Ed, E6, Ca, ZPC2`. -/
abbrev ceRcLg1sBOpStep68Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)

/-- Step 1: (B5) the sink `Ed` slides under the bundle `(c5A* mA)`. -/
noncomputable def ceRcLg1sBOpStep68Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sBOpStep68Word0 d M N P ≅ ceRcLg1sBOpStep68Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ A (tlComp₁₂ d.dual (slideUnder₂T d.ev d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sBOpStep68Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sBOpStep68Step1 d M N P) := by
  unfold ceRcLg1sBOpStep68Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLg1sBOpStep68 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR67Word1 d M N P = RcLSideBLeaf.kR68Word1 d M N P := by
  have e := (ceRcLg1sBOpStep68Step1_isCast d M N P).choose
  simp only [ceRcLg1sBOpStep68Word0, ceRcLg1sBOpStep68Word1, kR67Word1, kR68Word1, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- Σ_1: KIND-DIFF head — the same swap `('E6', 'Ed')` spelled by different bricks (κ(w): sink/sink/inside, side: sink/sink/below): a DEPTH head for a source/sink (`star_core_g` with the source/sink as g₁, BraidSlide §7 rows `heq_srcEmptyPast_*`/`heq_srcBottomPast_*`), not a region transposition (('a jump at the pair', 'tpRcLg1sBOpStep68R1', 0, 14, 14); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcLg1sBOpStep68_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR67Step1 d M N P).hom (RcLSideBLeaf.kR68Step1 d M N P).hom := by
  unfold kR67Step1 kR68Step1
  simp only [whiskerLeftIso_hom]
  iterate 14 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact (CastConj.splice_left _ (rcLg1sBOpStep68_aux1 d).symm).symm

/-- **κ-square of the cast step `rcLg1sBOpStep68`** (engine kind `slide_over2T`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep68 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep68 d M N P).hom ≫ (RcLSideBLeaf.kR68C d M N P).hom = (RcLSideBLeaf.kR67C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep68 d M N P) := by
  simp only [kR67C, kR68C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR67C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sBOpStep68_isCast d M N P) (castSq_rcLg1sBOpStep68_head1 d M N P)
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
