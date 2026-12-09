import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1OpenA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1OpenDefsB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1OpenB

/-! # XiRT1Open — the opening square `xrs_T1_open` of the frame transport (F1_SPEC.md §1, row T1_open; G3 a36fb8 (A side, `xrs_t1_A`) and
a3502's plan for the B side (`xrs_t1_Bend`, XiRT1OpenDefsB, 2026-10-30))

`xrs_T1_open : Ξ' ≪≫ Op16A ≪≫ Op16B = Op46A ≪≫ xrs_openXi` — the two openings of the slot `Z₁' = T_A ⊗ U_{A*}` commute with the slot cells:
the LHS is the slot cell `gamma1SlotRXi d M N P Z₁'` (Compare1 on Π₁^A, Compare2 on Π₂^A, in `gamma1SlotRNA Z₁'`) followed by the B opening
(`g1eRBOp16A`: c1 ⊙ Z₁' ⊙ c2 fused into the conjugated slot Zt; `g1eRBOp16B`: `conjSlotOpen` — the box T_A through c2, ν(4,3) — and
`lowerTriangleOpen` under U_{A*}); the RHS opens first (`g1eRAOp46A`: `lowerTriangleOpen` in the slot, C5 ⊙ E6 at the slot position) and then
applies the same Compare cells on the opened word (`xrs_openCmp1`, `xrs_openCmp2`) and the opened conjugation (`xrs_t1_Bend`). Both sides are
isos `gamma1SlotRNA d M N P Z₁' ≅ g1eRBOpen16 d M N P` (F1_SPEC §0: an iso equation between the same two 1-cells). -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section

/-- The slot cells on the opened words: Compare1, Compare2 (`xrs_openCmp`, XiRT1OpenDefs), then the opened conjugated slot (`xrs_t1_Bend`,
XiRT1OpenDefsB): `g1eRAOpen46 ≅ g1eRBOpen16`. -/
def xrs_openXi (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eRAOpen46 d M N P ≅ g1eRBOpen16 d M N P :=
  xrs_openCmp d M N P ≪≫ xrs_t1_Bend d M N P

/-- **The square from its two halves**: given the B-side reading `xrs_t1_B : g1eRBOp16A ≪≫ g1eRBOp16B = xrs_t1_openB ≪≫ xrs_t1_Bend`
(XiRT1OpenB), the square follows from the A half `xrs_t1_A` (XiRT1OpenA) by `Iso` algebra. -/
theorem xrs_T1_open_of_B (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hB : g1eRBOp16A d M N P ≪≫ g1eRBOp16B d M N P = xrs_t1_openB d M N P ≪≫ xrs_t1_Bend d M N P) :
    gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ g1eRBOp16A d M N P ≪≫ g1eRBOp16B d M N P =
      g1eRAOp46A d M N P ≪≫ xrs_openXi d M N P := by
  rw [hB, ← Iso.trans_assoc, xrs_t1_A, Iso.trans_assoc]
  rfl

/-- **The opening square** (F1 piece T1_open, F1_SPEC.md §1; the slot program of `lem_3_fold_twisting_gamma1_eq_slot_right` against γ₁'s
openings, node `lem_gamma1_slot_xi_right`): the slot cell at the closed slot followed by the B opening equals the A opening followed by the
slot cells on the opened words.

Proof (three steps). (1) B side, `xrs_t1_B` (XiRT1OpenB): `g1eRBOp16A ≪≫ g1eRBOp16B = xrs_t1_openB ≪≫ xrs_t1_Bend`. `xrs_t1_Bend` is by
definition the cells of `g1eRBOp16A` (`slotConj` under `tlComp₃₁`) and `g1eRBOp16B` (`conjSlotOpen ≪≫ tlComp₁₂ A* lowerTriangleOpen` under
`tlComp₁₂`) preceded by the inverse of the opening cell of `xrs_t1_openB` at the same factor, all under the same nine left whiskerings; so the
equation is the whisker algebra `whiskerLeftIso f (e ≪≫ e') = whiskerLeftIso f e ≪≫ whiskerLeftIso f e'`, `(whiskerLeftIso f e).symm =
whiskerLeftIso f e.symm`, the same for `whiskerRightIso`, and `e ≪≫ (e.symm ≪≫ x) = x`. (2) A side, `xrs_t1_A` (XiRT1OpenA, proved):
`gamma1SlotRXi Z₁' ≪≫ xrs_t1_openB = g1eRAOp46A ≪≫ xrs_openCmp` — the two Compare cells act on Π₁ and Π₂ and the opening on the slot factor,
disjoint factors of the same word: `whisker_exchange` twice with the associator bookkeeping of `gamma1SlotRXi`'s nesting. (3) Compose:
rewrite the LHS by (1), associate, rewrite by (2), associate: the RHS with `xrs_openXi = xrs_openCmp ≪≫ xrs_t1_Bend` (`xrs_T1_open_of_B`).
Axioms: standard plus what `xrs_openCmp` carries (the bookkeeping leaves inside `slotBraidCompatR1`/`R2`); the B side adds no leaf. -/
theorem xrs_T1_open (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ g1eRBOp16A d M N P ≪≫ g1eRBOp16B d M N P =
      g1eRAOp46A d M N P ≪≫ xrs_openXi d M N P := by
  exact xrs_T1_open_of_B d M N P (xrs_t1_B d M N P)

end
end TwoDualizableData
end Cattrace
