import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1CellB2

/-! # `XiLAssemblyCoreDefs`: the frames and segment isos of the left Ξ core (v2 of `xla_core`), part 1 — the ten-strand chain

DEFINITIONS MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs`;
prefix `xlc_`; 0 sorry). The left Ξ core `xla_core : xla_bA ≪≫ xiRCore = gamma1SlotXi Z₁ ≪≫ xla_bB` is proved (XiLAssembly v2) as a `rw` chain
through the segments defined here and in `XiLAssemblyCoreFrames`. This part: γ₁'s chain `xra_gammaChain` cut at the left's stations.

## The ten-strand stations (words `xra_TenWord d`, i.e. `Word tenObjSource tenObjTarget` over the atoms `A A* A A* A A* A A* A* A`)
`tenWordJ` (Π_J, G4) → `xlc_WA` (Π_J lifted at the bundle: `xL_rIn ⊙ fill A (xL_A1W0.subst σ₃) ⊙ xL_rOut`, the words of `XiCoreL_Reorder`'s
statement) → `xlc_WB` (Π'^Z lifted, slot order, `G1` first) → `xL_rW0` → `xcLAZ_W0` (= `xcLS1_WZ`: `G1` third) → `xcLA_W0` (= `xcLS1_WPi`: Π' with `s1`)
→ `tenWordC2` (Π', G4). The segment isos in γ₁'s frame (`xra_frameIso`):
* `xlc_segJ := frameIso (rebr tenWordJ xlc_WA)`; `xlc_segLift := frameIso (xL_reorder's right side)⁻¹` (= `xL_rIn ▷ xL_slotLift ◁ xL_rOut` by
  `xL_reorder`); `xlc_segIC := frameIso (rebr xlc_WB xL_rW0 ≪≫ xL_reorderIC)`; `xlc_segS1 := frameIso xcLS1_cell`; `xlc_segC2 := frameIso (rebr xcLA_W0 tenWordC2)`.
* `xlc_gammaChain_eq : xra_gammaChain = segJ ≪≫ segLift ≪≫ segIC ≪≫ segS1 ≪≫ segC2` is SEG-F (module `XiLAssemblyCoreSegF`), from
  `xla_tenChain_eq`, `xla_coresZ` and `rebr` algebra. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- Π_J lifted at the bundle, as a ten-strand word: `xL_rIn ⊙ Word.fill A ((xL_A1W0 d).subst σ₃) ⊙ xL_rOut` (the word of `xL_reorder`'s right end;
`(Word.fill A (w.subst σ₃)).eval = (Word.fill Zb w).eval` definitionally). -/
abbrev xlc_WA (d : TwoDualizableData A) : xra_TenWord d :=
  (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).comp ((Word.fill A ((xL_A1W0 d).subst (xL_reorder_sigma d))).comp (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))

/-- Π'^Z lifted at the bundle in the slot's order (`G1` first), as a ten-strand word (the word of `xL_reorder`'s left end). -/
abbrev xlc_WB (d : TwoDualizableData A) : xra_TenWord d :=
  (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).comp ((Word.fill A ((xL_B1W0 d).subst (xL_reorder_sigma d))).comp (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))

theorem xlc_brJA (d : TwoDualizableData A) : (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).braids = (xlc_WA d).braids := by
  simp only [tenWordJ, Word.fill, Obj.fill, Word.subst, Obj.subst, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xlc_brC2 (d : TwoDualizableData A) : (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).braids := by
  simp only [tenWordC2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **Segment J**: `tenWordJ` → Π_J lifted at the bundle, the bookkeeping cell in γ₁'s frame. -/
def xlc_segJ (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (xlc_WA d) :=
  xra_frameIso d M N P (rebr (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (xlc_WA d) (xlc_brJA d) : _ ≅ _)

/-- **Segment Lift**: the slot's lifted `Ξ^Z` in γ₁'s frame, written as the inverse of `xL_reorder`'s right side
`rebr xlc_WB xL_rW0 ≪≫ xL_reorderIC ≪≫ xL_coresSlot ≪≫ rebr xcLE3_Wend xlc_WA` (Word level only; by `xL_reorder` it is `xL_rIn ▷ xL_slotLift ◁ xL_rOut`). -/
def xlc_segLift (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (xlc_WA d) ≅ xiRWordA d M N P (xlc_WB d) :=
  xra_frameIso d M N P ((rebr (xlc_WB d) (xL_rW0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xL_reorder_brB d) : _ ≅ _) ≪≫ xL_reorderIC (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
    xL_coresSlot (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫ (rebr (xcLE3_Wend (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xlc_WA d) (xL_reorder_brA d) : _ ≅ _)).symm

/-- **Segment IC**: `G1` from first to third (`xL_reorderIC`, after the bracketing `rebr`), in γ₁'s frame. -/
def xlc_segIC (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (xlc_WB d) ≅ xiRWordA d M N P (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) :=
  xra_frameIso d M N P ((rebr (xlc_WB d) (xL_rW0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xL_reorder_brB d) : _ ≅ _) ≪≫ xL_reorderIC (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))

/-- **Segment S1**: the frame conversion `xcLS1_cell` (Π'^Z lifted → Π' with `s1`; `xcLAZ_W0 = xcLS1_WZ`, `xcLA_W0 = xcLS1_WPi` textually), in γ₁'s frame. -/
def xlc_segS1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) ≅ xiRWordA d M N P (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) :=
  xra_frameIso d M N P (xcLS1_cell (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))

/-- **Segment C2**: Π' (G3's word) → `tenWordC2` (G4's), the bookkeeping cell in γ₁'s frame. -/
def xlc_segC2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) ≅ xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (xlc_brC2 d) : _ ≅ _)

/-- The left's cut of γ₁'s chain, as one iso: the right side of SEG-F (`xlc_gammaChain_eq : xra_gammaChain = xlc_chain`). -/
def xlc_chain (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xlc_segJ d M N P ≪≫ xlc_segLift d M N P ≪≫ xlc_segIC d M N P ≪≫ xlc_segS1 d M N P ≪≫ xlc_segC2 d M N P

end

end TwoDualizableData

end Cattrace
