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
# The left core `XiCoreL_AZ`: stage 18 of the chain derivation

`xcLAZ_s18` : one group of rewrite steps of the derivation of `xcLAZ_core`, as an identity of isomorphisms between the stations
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
theorem xcLAZ_s18 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
      rebrConj (xcLAZ_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd79 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (trW (tlW X₂ (tlW X₅ (tlW X₆ (tlW X₇ (nuW X₃ X₄))))) (X₈.tensor (X₉.tensor X₁₀)))) (xcLAZ_wd81 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br49 X₁ X₂ X₃ X₄
      X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd79 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd78 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br50 X₁ X₂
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
      rebrConj (xcLAZ_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd82 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd83 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (tlW X₅ (tlW X₆ (tlW X₇ (nuW X₃ X₄)))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd84 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br51 X₁ X₂ X₃ X₄
      X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
      rebrConj (xcLAZ_wd82 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_wd77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLAZ_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₂ (trW (hexSVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xcLAZ_wd78 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br52 X₁ X₂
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
      (xcLAZ_wd61 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xcLAZ_br48 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_br36 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  ext
  simp only [xcLAZ_wd15, xcLAZ_wd16, xcLAZ_wd17, xcLAZ_wd18, xcLAZ_wd20, xcLAZ_wd23, xcLAZ_wd28, xcLAZ_wd39, xcLAZ_wd40, xcLAZ_wd43, xcLAZ_wd60, xcLAZ_wd61, xcLAZ_wd64, xcLAZ_wd69, xcLAZ_wd70, xcLAZ_wd71, xcLAZ_wd72, xcLAZ_wd73, xcLAZ_wd77, xcLAZ_wd78, xcLAZ_wd79, xcLAZ_wd80, xcLAZ_wd81, xcLAZ_wd82, xcLAZ_wd83, xcLAZ_wd84, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  -- step: inject R5 lhs
  have hX := congrArg (fun θ => (ctxIso ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor
      (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp
      ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
      X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor
      X₁₀)))))))))))))))))))) (tlW X₁ θ) ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp ((Word.whiskerR (Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid
      X₈ X₉)) X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor
      X₇)) X₃ X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor
      X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerR (Word.whiskerR
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))) X₄) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))) (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor
      (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerR
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp
      ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))) (X₈.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))) (X₈.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))) (X₈.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor
      (X₃.tensor X₄)))) X₉)) (X₈.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      X₉)) (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL
      X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅
      (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor
      X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid
      X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerR (Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp ((Word.whiskerR (Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅
      (Word.assoc X₆ X₇ (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))
      X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp ((Word.whiskerR (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))) X₄).comp ((Word.whiskerR (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))) X₄).comp ((Word.whiskerR (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))) X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor
      (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ X₉ X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      (X₁.tensor X₉) X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
      (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).hom) (rebrConj_tl_tr_swap
      (tlW X₅ (tlW X₆ (tlW X₇ (nuW X₃ X₄)))) X₂ (X₈.tensor (X₉.tensor X₁₀)) (Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor
      (X₉.tensor X₁₀)))) (Word.id (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))).tensor (X₈.tensor (X₉.tensor X₁₀))))) (h₁ := rfl) (h₂ := rfl))
  simp only [tlW_trans, trW_trans, rebrConj_tlW, rebrConj_trW, rebrConj_tlW_ctx, rebrConj_trW_ctx, tlW_ctx_eq, trW_ctx_eq, ctxIso_trans, ctxIso_rebrConj, rebrConj_ctx_nest, rebrConj_conj, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans] at hX
  rw [ctxIso_hom_align_assoc (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor
      (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor
      X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))).comp ((Word.id
      ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))))) (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor
      (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor
      X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor
      (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor
      (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))).comp (Word.whiskerL X₁ (Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))).tensor (X₈.tensor (X₉.tensor X₁₀)))))) (tlW X₁ (trW (tlW X₂ (tlW X₅ (tlW X₆ (tlW X₇ (nuW X₃ X₄))))) (X₈.tensor (X₉.tensor X₁₀)))) ((Word.id
      (X₁.tensor ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp
      (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ((Word.whiskerL
      X₁ ((Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.id (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))
      (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp
      only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil])]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  have hX2 := congrArg (fun g => (rebr ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.id
      (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerR ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).comp (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₃
      X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄))
      X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))).comp
      ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp
      ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor
      X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))).comp
      ((Word.whiskerL X₁ ((Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₃ X₄).comp (Word.braid X₄ X₃)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.id (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))).tensor
      (X₈.tensor (X₉.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR
      X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor
      X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor
      (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor
      X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp
      ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor
      X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid
      (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
      X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))
      X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid
      (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc
      X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉
      (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc
      X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
      (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
      (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp
      only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])).hom ≫ g ≫ (rebr (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor
      X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄))
      (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))).comp ((Word.whiskerL
      X₁ ((Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.id (X₃.tensor X₄)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.id (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))).tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp
      (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor
      (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor
      X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))
      (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.id (X₃.tensor X₄))))))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp
      ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈
      X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp
      only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])).hom) hX
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans, rebr_hom_self, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at hX2
  first | erw [reassoc_of% hX2] | erw [hX2]
  try clear hX hX2
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  all_goals rfl

end TwoDualizableData
end Cattrace
