import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Cores
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_SlotLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_Lhs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_Exchange
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_TargetEq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_Final

/-! # `XiCoreL_Reorder`: the slot's lifted chain equals the cores' slot sides — the slot's rules in the slot's order vs in the ten's regional order (F4)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:10Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder`).
PROVED by the frame (G2 ad64, batches 3b-A/3b-C/3b-B): `xL_reorder := by rw [xL_rf_lhs d, xL_rf_exchange, xL_rf_target]; exact xL_rf_final d _ _ _ _` — see `XiCoreL_ReorderFrame_*`; helpers `xL_reorder_`. Profile: rebr (bookkeeping) — `rebrConj_exchange` for disjoint rules, `rebrConj_trans_symm_self`
for the frame-bookkeeping pairs across the cores' cuts, `hexS3`/`shuffle22` for the slot's sorting interchanges against the cores' interchanges,
the refinement of the hole into the bundle by `Word.subst` (`rebr_subst`, `Word.braids_subst_eq`). Taker: G2. CORES_L.md §3.4 (F4).

## What it says
`xL_slotLift d` (XiCoreL_SlotLift) is the slot's `Ξ^Z` through the seven hole-template chains at the filling `Zb = A ⊗ (d.dual ⊗ A)`: a cell
`Π_J^Z-lifted ≅ Π'^Z-lifted` on hole-words with the bundle as ONE strand and `G1` first. `xL_coresSlot` (XiCoreL_Cores) is the SAME set of rules
(B1–B61, A1–A35, plus the frame bookkeeping pairs that cancel) in the ten's regional order (parts A, B, C, D1, D2, E1, E2, E3), on the ten-strand
words `X₁ … X₁₀ := A A* A A* A A* A A* A* A` with the bundle as THREE strands and `G1` third. The statement: `(xL_slotLift d).symm` equals
the refinement bridge (`rebr` between `Word.fill A ((xL_B1W0 d).subst σ₃)`, `σ₃ = atom A ⊗ (atom A* ⊗ atom A)`, whose `eval` is `(Word.fill Zb
(xL_B1W0 d)).eval` definitionally, and `xL_rW0` at the atoms), the two interchanges of `G1` (`xL_reorderIC`), the cores' slot sides, and the
refinement bridge back (`rebr` between `xcLE3_Wend` at the atoms and `Word.fill A ((xL_A1W0 d).subst σ₃)`). The hole-fill's objects have the bundle
`5 6 7` as ONE block inside the right-nested chain, the ten-strand words' objects are fully right-nested: the bracketing words `xL_rIn`, `xL_rOut`
(assoc letters, no braids; XiCoreL_Cores) conjugate, whiskering `(xL_slotLift d).symm` on the left side and sitting inside the `rebr`s on the right.

## Route
Both sides are `rebrConj` chains of the same atoms (`hexSVar₁W`, `hexRVar₁W`, `nuW`, `ybW'`, `icW'` at the same positions) in two orders, over
words whose braids agree after the refinement: (1) `ext`, `simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]`;
(2) pass the refinement through the hole chain factor by factor (`rebr_subst`, `Word.braids_subst_eq`; the atoms at `Obj.fill Zb (atom none)` ARE
the atoms at the bundle `A ⊗ (d.dual ⊗ A)`); (3) commute the factors into the regional order: factors on disjoint supports by `rebrConj_exchange`
(the slot sorts its interchanges B13–B16, B21, B23–B27, B31, B33–B40, B44–B46, B50–B54, B56–B61, A4–A6, A10–A32 against the cores' interchanges:
`hexS3_*`, `shuffle22_pair`, `rebrConj_ctx`), the frame bookkeeping pairs of D1/D2/E1 cancel (`rebrConj_trans_symm_self`); (4) the remaining
`rebr`s compose (`rebr_hom_trans`). Expect long compiles; cut by parts (A ↔ AZ, B, C, D1, D2, E1, E2, E3) into part lemmas if one exceeds 40 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The bundle `ccA e8A* e8A` as a tensor word, the refinement `σ₃` of the hole (strand 5). -/
abbrev xL_reorder_sigma (d : TwoDualizableData A) : Obj (Option B) :=
  Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))

theorem xL_reorder_brB (d : TwoDualizableData A) :
    ((xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).comp ((Word.fill A ((xL_B1W0 d).subst (xL_reorder_sigma d))).comp (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))).braids =
      (xL_rW0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.fill, Obj.fill, Word.subst, Obj.subst, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_reorder_brA (d : TwoDualizableData A) :
    (xcLE3_Wend (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids =
      ((xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).comp ((Word.fill A ((xL_A1W0 d).subst (xL_reorder_sigma d))).comp (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))).braids := by
  simp only [Word.fill, Obj.fill, Word.subst, Obj.subst, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option maxHeartbeats 4000000 in
/-- **The reorder (F4)**: the slot's lifted `Ξ^Z` (slot order, hole-words; whiskered by the bracketings `xL_rIn`, `xL_rOut` between the
ten-strand objects and the hole-fill objects) is the two interchanges of `G1` and the cores' slot sides (regional order, ten strands) between
the refinement bridges. -/
theorem xL_reorder (d : TwoDualizableData A) :
    whiskerLeftIso (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval (whiskerRightIso (xL_slotLift d).symm (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval) =
      (rebr ((xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).comp ((Word.fill A ((xL_B1W0 d).subst (xL_reorder_sigma d))).comp (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))
          (xL_rW0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xL_reorder_brB d) : _ ≅ _) ≪≫
        xL_reorderIC (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫ xL_coresSlot (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
        (rebr (xcLE3_Wend (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))
          ((xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).comp ((Word.fill A ((xL_A1W0 d).subst (xL_reorder_sigma d))).comp (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))) (xL_reorder_brA d) : _ ≅ _) := by
  rw [xL_rf_lhs d, xL_rf_exchange, xL_rf_target]
  exact xL_rf_final d _ _ _ _

end

end TwoDualizableData

end Cattrace
