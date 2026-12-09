import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Chain4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailGlue
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCells
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailTheta
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCore

/-! # `XiCoreL_S1Id_Tail`: the s1 identity with the sink at the tail — openNB's carries 40–52 and S4 51/52 equal the two bridges and
the carries' braid-level chain `xcLS1_chainLHS` whiskered (stage B of `xcLS1_id`)

SKELETON v2 (G2 worker a652, 2026-10-27 04:20Z, re-cut on XiCoreL_S1Id.Defs; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_Tail`; one `sorry`,
`xcLS1_tail`). Position in the cut agreed with G3 (02:49Z): Bricks (BricksZ/W/Slide/Unit) → Chain (S1ChainWords, S1Chain1–4, landed) →
ChainEq (`xcLS1_chainEq : xcLS1_chainLHS = xcLS1_cell`, G3's a450e) → THIS module → XiCoreL_S1Id (`xcLS1_id`, frozen df1ebdbc). The words, the two bridges and the GENERIC whisker shape `xcLS1_whiskerOf d M N P θ` are the landed `XiCoreL_S1Id.Defs` (af404's re-cut of
XiCoreL_S1Id, Q5 answered 04:08Z): the frozen core `xcLS1_whisker := xcLS1_whiskerOf … (rebr ≪≫ xcLS1_cell ≪≫ rebr)`; no copies here.

PROOF (G2 worker ad5f, 2026-10-27 09:40Z; proof-only re-land, statement byte-identical). `xcLS1_transport` (T) and `xcLS1_unitSide` (U) turn
the carries 40–52 into `xcLS1_tSegOf₃₉ (xcLS1_tCell) ≪≫ xcLS1_tSegOf₄₅ (xcLS1_uCell)`; the generic glue `xcLS1_tailG_main`
(XiCoreL_S1Id_TailGlue) over abstract 1-cells is instantiated on the words' factors (the goal first normalised to the raw factors by
`dsimp only [… Word.eval, Obj.eval]` after `unfold`, the braid-level cell generalised before unfolding), with the three concrete facts
`xcLS1_tail_cells` (TailCells: (T) ≪≫ (U) is the braid-word cell `xcLS1_tail_Ψ` whiskered by the sink, by (F) and (L)), `xcLS1_tail_theta`
(TailTheta: the statement's `rebr ≪≫ xcLS1_chainLHS ≪≫ rebr` is `xcLS1_tail_θ₁` under the three letters, by the identification
`xcLS1_tail_chainLHS_eq'`) and `xcLS1_tail_core` (TailCore: `θ₁` is `Ψ` conjugated by the naturality of the sink's associator). Words and
cells: XiCoreL_S1Id_TailAsmDefs.

## Statement
`xcLS1_tail : g1eBCarry39Step40 ≪≫ … ≪≫ g1eBCarry39Step52 ≪≫ gamma1S4Step51 ≪≫ gamma1S4Step52 = xcLS1_bridge1 ≪≫ xcLS1_bridge2 ≪≫
xcLS1_whiskerOf d M N P (rebr ≪≫ xcLS1_chainLHS … ≪≫ rebr)` — the frozen `xcLS1_whisker` with `xcLS1_chainLHS` (XiCoreL_S1Chain4) in place of
`xcLS1_cell`, the same `rebr`s. Stage C: `unfold xcLS1_whisker; rw [xcLS1_chainEq]` (G3's `xcLS1_chainLHS = xcLS1_cell`), hence `xcLS1_id` from
`xcLS1_tail`.

## Proof plan (the transport ladder; a652's stage-B architecture, af404's cut 04:08Z)
The sink `C*_7 = d.coevDual : A ⊗ d.dual ⟶ 𝟙` is the 1-cell on the hole `u` (the pair as ONE atom) of the hole-words of `XiCoreL_S1HWords`
(the carried segment `s2^Z s3^Z s4^Z s5 s6^Z s7`). Three pieces: (T) `XiCoreL_S1Transport` (to be frozen by a652): the composite of the
bridge `s8` past `C7` and moves 40–45 (the SINKT bricks and the EV moves before the slide) equals `(Word.transport d.coevDual (xcLS1_HWZ d))`
read backwards, between a652's bridges (the pair's bracketing `Word.subst`/`rebr`, `sinkAtF` vs `Obj.hom`, `id_tensorHom_id`); (L)
`XiCoreL_S1Ladder` (PROVED, a652 04:15Z: `xcLS1_ladder d : IsModif (Word.transport d.coevDual (xcLS1_HWZ d)) (Word.transport d.coevDual
(xcLS1_HWPi d)) (xcLS1_cellH d 𝟙).hom (xcLS1_cellH d (A ⊗ d.dual)).hom`, fourteen rungs from `XiCoreL_S1LadderRungs`); (U) the unit side: the
slide 46 and the EV moves 47–52, S4 51/52 equal `Word.transport d.coevDual (xcLS1_HWPi d)` read forwards and the FIRED chain
`xcLS1_cellH d 𝟙` is unit bookkeeping (`braidNat_lunit`, `braidNat_lunitFirst`, `braidUnitInvZeta_tensor`), to be frozen with (T). The
assembly: `(frame-Z chain) ▷ sink = (T)⁻¹ ≫ sink ◁ (fired chain) ≫ (U)`, then `xcLS1_cellH d (A ⊗ d.dual)` is `xcLS1_chainLHS`'s middle part
(`rebrConj_lift_tlW`/`trW`, `rebr_subst`), whiskered into `xcLS1_whiskerOf`.
Axioms expected (FOOTPRINT): standard + the bookkeeping node `lem_3_fold_braid_compat_assoc_bookkeeping` (`rebr`, `rebr_transport`) +
`syllepsis_unit_left` (through `xcR_nuSlidePair`) + `braidNat_lunitFirst` (BraidingNatLunitFirst) + the blocked siblings `braidNat_lunit`
(through `braidNat_lunitInv`) and `braidUnitInvZeta_tensor` where the unit side uses them. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The s1 identity with the sink at the tail**: openNB's carries 40–52 of the sink `C*_7` and the stage-4 moves 51, 52 equal the two
bookkeeping moves first (`s8` past `E6`, `s8` past `C7`) and then the carries' braid-level chain `xcLS1_chainLHS` whiskered in `gamma1Xi`'s
shape (`xcLS1_whiskerOf`, XiCoreL_S1Id.Defs). Proof plan in the module docstring. -/
theorem xcLS1_tail (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step40 d M N P ≪≫ g1eBCarry39Step41 d M N P ≪≫ g1eBCarry39Step42 d M N P ≪≫ g1eBCarry39Step43 d M N P ≪≫
        g1eBCarry39Step44 d M N P ≪≫ g1eBCarry39Step45 d M N P ≪≫ g1eBCarry39Step46 d M N P ≪≫ g1eBCarry39Step47 d M N P ≪≫
        g1eBCarry39Step48 d M N P ≪≫ g1eBCarry39Step49 d M N P ≪≫ g1eBCarry39Step50 d M N P ≪≫ g1eBCarry39Step51 d M N P ≪≫
        g1eBCarry39Step52 d M N P ≪≫ gamma1S4Step51 d M N P ≪≫ gamma1S4Step52 d M N P =
      xcLS1_bridge1 d M N P ≪≫ xcLS1_bridge2 d M N P ≪≫
        xcLS1_whiskerOf d M N P
    ((rebr (xcLS1_W39braid d) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) ≪≫
          xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
          (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _)) := by
  generalize hθ : ((rebr (xcLS1_W39braid d) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) ≪≫
          xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
          (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _)) = θ'
  have hTU :
    g1eBCarry39Step40 d M N P ≪≫ g1eBCarry39Step41 d M N P ≪≫ g1eBCarry39Step42 d M N P ≪≫ g1eBCarry39Step43 d M N P ≪≫
        g1eBCarry39Step44 d M N P ≪≫ g1eBCarry39Step45 d M N P ≪≫ g1eBCarry39Step46 d M N P ≪≫ g1eBCarry39Step47 d M N P ≪≫
        g1eBCarry39Step48 d M N P ≪≫ g1eBCarry39Step49 d M N P ≪≫ g1eBCarry39Step50 d M N P ≪≫ g1eBCarry39Step51 d M N P ≪≫
        g1eBCarry39Step52 d M N P ≪≫ gamma1S4Step51 d M N P ≪≫ gamma1S4Step52 d M N P =
      xcLS1_tSegOf₃₉ d M N P (xcLS1_tCell d) ≪≫ xcLS1_tSegOf₄₅ d M N P (xcLS1_uCell d) ≪≫ gamma1S4Step51 d M N P ≪≫
        gamma1S4Step52 d M N P := by
    rw [← xcLS1_transport, ← xcLS1_unitSide]; simp only [Iso.trans_assoc]
  rw [hTU]
  unfold xcLS1_tSegOf₃₉ xcLS1_tSegOf₄₅ gamma1S4Step51 gamma1S4Step52 xcLS1_bridge1 xcLS1_bridge2 xcLS1_whiskerOf
  dsimp only [g1eBCarry39Word39, g1eBCarry39Word45, gamma1S4Word50, gamma1S4Word51, gamma1S4Word52, xcLS1_Word39a, xcLS1_Word39b,
    xcLS1_tSeg39, xcLS1_tSeg45, xcLS1_tSeg50, xcLS1_tW39, xcLS1_tW45, xcLS1_tW50, xcLS1_tAOut, xcLS1_tX, xcLS1_tY, xcLS1_W39braid,
    xcLS1_W52braid, Word.eval, Obj.eval]
  refine xcLS1_tailG_main _ _ _ _ _ _ _ _ _ _ _
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))))))))
    ((𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv d.dual A ((A ⊗ (d.dual ⊗ A)) ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (d.dual ⊗ A) (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ A) ((d.dual ⊗ A) ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual A ((d.dual ⊗ A) ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))))
    ((𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))))
    ((((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ A)) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc A (d.dual ⊗ A) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual A ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))))))
    ((((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))))
    ((𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))
    ((𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))
    (((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))
    ((𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))))
    _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact xcLS1_tail_Ψ d
  · exact xcLS1_tail_θ₁ d
  · exact xcLS1_tail_cells d
  · subst hθ; exact xcLS1_tail_theta d
  · exact xcLS1_tail_core d

end

end TwoDualizableData

end Cattrace
