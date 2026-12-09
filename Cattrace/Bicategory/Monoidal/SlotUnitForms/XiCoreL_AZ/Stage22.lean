import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.NbBetaL2a.Bridge
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Stations4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids5
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Braids6
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Helpers

/-!
# The left core `XiCoreL_AZ`: stage 22 of the chain derivation

`xcLAZ_s22` : one group of rewrite steps of the derivation of `xcLAZ_core`, as an identity of isomorphisms between the stations
(`Stations`): the two sides are the `rebrConj` chains of the tensor side before and after the steps; the proof passes to the hom
chains (`ext`, the station abbreviations unfolded) and performs the steps — exchanges of atoms on disjoint segments (`exchange_free`),
cancellations (`cancel_free`), alignments of contexts (`ctxIso_hom_align_assoc`), and the laws transported into the chain under the
whisker towers (`breen42_rebrConj`, `nu_braidNat_rebrConj`, the kill bridges `ic_kill_right`/`l2a_ic_kill`, `rebrConj_tl_tr_swap`,
`rebrConj_tr_tr_assoc`, `rebrConj_tl_tl_assoc`, `ctxIso_rebr`) — generated and checked step by step. `xcLAZ_core` chains the stages.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
theorem xcLAZ_s22 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    rebrConj (xcLAZ_wd15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br6 X₁ X₂ X₃
      X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W (X₅.tensor (X₆.tensor X₇)) X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))) (xcLAZ_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br20 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd72 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))) (xcLAZ_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd73 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd70 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br44
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd73 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd70 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br45 X₁ X₂ X₃ X₄
      X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd91 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd92 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₃ X₄ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd93 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br57 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd91 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd94 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd95 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd96 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br58 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd94 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd97 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd92 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (trW (nuW X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd98 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br59 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd97 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd78 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br60 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd60 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (rebr
      ((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.id (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp (Word.id ((X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₉.tensor (X₈.tensor X₁₀))))))) (((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀)))).comp (((Word.id (X₁.tensor (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp (Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))).tensor (X₉.tensor (X₈.tensor X₁₀)))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      (xcLAZ_wd61 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br48 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_br36 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) =
    rebrConj (xcLAZ_wd15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br6 X₁ X₂ X₃
      X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W (X₅.tensor (X₆.tensor X₇)) X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))) (xcLAZ_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br20 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd72 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))) (xcLAZ_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd73 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd70 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br44
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd73 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd70 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br45 X₁ X₂ X₃ X₄
      X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd91 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd92 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₃ X₄ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd93 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br57 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd91 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd94 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd95 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (ybW' X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd96 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br58 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd94 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd97 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd92 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (trW (nuW X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd98 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br59 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd97 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd78 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br60 X₁ X₂
      X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_br61 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  ext
  simp only [xcLAZ_wd15, xcLAZ_wd16, xcLAZ_wd17, xcLAZ_wd18, xcLAZ_wd20, xcLAZ_wd23, xcLAZ_wd28, xcLAZ_wd39, xcLAZ_wd40, xcLAZ_wd43, xcLAZ_wd60, xcLAZ_wd61, xcLAZ_wd64, xcLAZ_wd69, xcLAZ_wd70, xcLAZ_wd71, xcLAZ_wd72, xcLAZ_wd73, xcLAZ_wd77, xcLAZ_wd78, xcLAZ_wd91, xcLAZ_wd92, xcLAZ_wd93, xcLAZ_wd94, xcLAZ_wd95, xcLAZ_wd96, xcLAZ_wd97, xcLAZ_wd98, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  -- step: raw erw [ctxIso_rebr]
  erw [ctxIso_rebr]
  all_goals try simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  all_goals rfl

end TwoDualizableData
end Cattrace
