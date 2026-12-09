import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bNF
import Cattrace.Bicategory.Monoidal.SlotUnitForms.NbBetaWords
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiTransportBlock
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame

/-! # XiRChainDefsC1 — block C1A of the slot-order chain, with the continuation word as a parameter (CHAINS_PLAN.md §1, v2 replacing v1 of 09:58Z; G3 a0426, 2026-10-27)

v2 (correction of 10:18Z; decision (B) of 10:33Z: q = beta2 ⊙ beta3 ⊙ the (3 4)-survivors): the frame word at the Compare1 stage is `xrs_L2 (slot sub-word) ⊙ q`, where `q` is the continuation —
the (3 4)-side letters that survive in the frame (s8b's and jEb's pieces, a3502's list) followed by the (1 2)-letter suffix (beta2, beta3, …). Block C1A
= Compare1A1's sixteen atoms (a9fa's `xcK1b_cmp1A1_nf`: `xcK1b_nf_pre/eta/post/M<k>`) lifted by `xrs_L2` (the pair (1 2) idle as the LEFT context) and
whiskered on the right by `q`: `xrs_c1a1 d q ≪≫ … ≪≫ xrs_c1a16 d q : (xrs_c1W0 d q).eval ≅ (xrs_c1W16 d q).eval`, stations `xrs_L2 (M_k) ⊙ q`. Every
helper statement of F1/F2 imports this module and instantiates `q` once XiRChainDefsTail fixes it. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option linter.unusedSimpArgs false

/-- The lift of a slot (eight-strand) word to the ten-strand frame: the pair (1 2) = `A ◁ A* ◁ ·` idle as the left context. -/
abbrev xrs_L2 (d : TwoDualizableData A) {s t : Obj B} (w : Word s t) :
    Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor s)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor t)) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) w)

/-! ## Block C1A: Compare1A1 lifted (a9fa's atoms), continuation `q` -/
abbrev xrs_c1W0 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (g1rCmp1AWord0 d)) q
abbrev xrs_c1W1 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M1 d)) q
abbrev xrs_c1W2 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M2 d)) q
abbrev xrs_c1W3 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M3 d)) q
abbrev xrs_c1W4 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M4 d)) q
abbrev xrs_c1W5 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M5 d)) q
abbrev xrs_c1W6 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M6 d)) q
abbrev xrs_c1W7 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M7 d)) q
abbrev xrs_c1W8 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M8 d)) q
abbrev xrs_c1W9 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M9 d)) q
abbrev xrs_c1W10 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M10 d)) q
abbrev xrs_c1W11 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M11 d)) q
abbrev xrs_c1W12 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M12 d)) q
abbrev xrs_c1W13 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M13 d)) q
abbrev xrs_c1W14 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M14 d)) q
abbrev xrs_c1W15 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (xcK1b_nf_M15 d)) q
abbrev xrs_c1W16 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : xra_TenWord d := Word.comp (xrs_L2 d (g1rCmp1AWord16 d)) q

set_option maxHeartbeats 4000000 in
/-- Atom 1 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta1`), continuation `q`. -/
noncomputable def xrs_c1a1 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W0 d q).eval ≅ (xrs_c1W1 d q).eval :=
  rebrConj (xrs_c1W0 d q) (xrs_c1W1 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre1 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta1 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post1 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 2 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta2`), continuation `q`. -/
noncomputable def xrs_c1a2 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W1 d q).eval ≅ (xrs_c1W2 d q).eval :=
  rebrConj (xrs_c1W1 d q) (xrs_c1W2 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre2 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta2 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post2 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 3 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta3`), continuation `q`. -/
noncomputable def xrs_c1a3 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W2 d q).eval ≅ (xrs_c1W3 d q).eval :=
  rebrConj (xrs_c1W2 d q) (xrs_c1W3 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre3 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta3 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post3 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 4 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta4`), continuation `q`. -/
noncomputable def xrs_c1a4 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W3 d q).eval ≅ (xrs_c1W4 d q).eval :=
  rebrConj (xrs_c1W3 d q) (xrs_c1W4 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre4 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta4 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post4 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 5 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta5`), continuation `q`. -/
noncomputable def xrs_c1a5 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W4 d q).eval ≅ (xrs_c1W5 d q).eval :=
  rebrConj (xrs_c1W4 d q) (xrs_c1W5 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre5 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta5 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post5 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 6 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta6`), continuation `q`. -/
noncomputable def xrs_c1a6 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W5 d q).eval ≅ (xrs_c1W6 d q).eval :=
  rebrConj (xrs_c1W5 d q) (xrs_c1W6 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre6 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta6 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post6 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 7 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta7`), continuation `q`. -/
noncomputable def xrs_c1a7 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W6 d q).eval ≅ (xrs_c1W7 d q).eval :=
  rebrConj (xrs_c1W6 d q) (xrs_c1W7 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre7 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta7 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post7 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 8 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta8`), continuation `q`. -/
noncomputable def xrs_c1a8 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W7 d q).eval ≅ (xrs_c1W8 d q).eval :=
  rebrConj (xrs_c1W7 d q) (xrs_c1W8 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre8 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta8 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post8 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 9 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta9`), continuation `q`. -/
noncomputable def xrs_c1a9 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W8 d q).eval ≅ (xrs_c1W9 d q).eval :=
  rebrConj (xrs_c1W8 d q) (xrs_c1W9 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre9 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta9 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post9 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 10 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta10`), continuation `q`. -/
noncomputable def xrs_c1a10 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W9 d q).eval ≅ (xrs_c1W10 d q).eval :=
  rebrConj (xrs_c1W9 d q) (xrs_c1W10 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre10 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta10 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post10 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 11 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta11`), continuation `q`. -/
noncomputable def xrs_c1a11 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W10 d q).eval ≅ (xrs_c1W11 d q).eval :=
  rebrConj (xrs_c1W10 d q) (xrs_c1W11 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre11 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta11 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post11 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 12 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta12`), continuation `q`. -/
noncomputable def xrs_c1a12 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W11 d q).eval ≅ (xrs_c1W12 d q).eval :=
  rebrConj (xrs_c1W11 d q) (xrs_c1W12 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre12 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta12 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post12 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 13 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta13`), continuation `q`. -/
noncomputable def xrs_c1a13 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W12 d q).eval ≅ (xrs_c1W13 d q).eval :=
  rebrConj (xrs_c1W12 d q) (xrs_c1W13 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre13 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta13 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post13 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 14 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta14`), continuation `q`. -/
noncomputable def xrs_c1a14 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W13 d q).eval ≅ (xrs_c1W14 d q).eval :=
  rebrConj (xrs_c1W13 d q) (xrs_c1W14 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre14 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta14 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post14 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 15 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta15`), continuation `q`. -/
noncomputable def xrs_c1a15 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W14 d q).eval ≅ (xrs_c1W15 d q).eval :=
  rebrConj (xrs_c1W14 d q) (xrs_c1W15 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre15 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta15 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post15 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

set_option maxHeartbeats 4000000 in
/-- Atom 16 of Compare1A1 in the frame (a9fa's `xcK1b_nf_eta16`), continuation `q`. -/
noncomputable def xrs_c1a16 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W15 d q).eval ≅ (xrs_c1W16 d q).eval :=
  rebrConj (xrs_c1W15 d q) (xrs_c1W16 d q)
    (ctxIso (xrs_L2 d (xcK1b_nf_pre16 d)) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (xcK1b_nf_eta16 d))) (Word.comp (xrs_L2 d (xcK1b_nf_post16 d)) q))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

/-- Block C1A: Compare1A1 in the frame, in slot order, continuation `q`. -/
noncomputable def xrs_blkC1A (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : (xrs_c1W0 d q).eval ≅ (xrs_c1W16 d q).eval :=
  (xrs_c1a1 d q ≪≫ (xrs_c1a2 d q ≪≫ (xrs_c1a3 d q ≪≫ (xrs_c1a4 d q ≪≫ (xrs_c1a5 d q ≪≫ (xrs_c1a6 d q ≪≫ (xrs_c1a7 d q ≪≫ (xrs_c1a8 d q ≪≫ (xrs_c1a9 d q ≪≫ (xrs_c1a10 d q ≪≫ (xrs_c1a11 d q ≪≫ (xrs_c1a12 d q ≪≫ (xrs_c1a13 d q ≪≫ (xrs_c1a14 d q ≪≫ (xrs_c1a15 d q ≪≫ xrs_c1a16 d q)))))))))))))))

end TwoDualizableData
end Cattrace
