import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA1_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA2_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA3_1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB1_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB2_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB3_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB4_4

/-! # `XiCoreL_SlotLift`: the slot's `Ξ^Z` as one hole-template chain, lifted to frame Z (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:10Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_SlotLift`; no `sorry`. CORES_L.md §3.4 (F1/F4).
`xL_slotLift d : (Word.fill Zb (xL_A1W0 d)).eval ≅ (Word.fill Zb (xL_B1W0 d)).eval` with `Zb := A ⊗ (d.dual ⊗ A)` (the bundle `ccA e8A* e8A` as the
filling of the hole, strand 5): the slot's `slotBraidCompat = g1sCmpA1 ≪≫ g1sCmpA2 ≪≫ g1sCmpA3 ≪≫ (g1sCmpB1 ≪≫ … ≪≫ g1sCmpB4)⁻¹` written through the
seven hole-template chains `xL_tmplA1 … xL_tmplB4` (XiCoreL_TmplA1_4 … TmplB4_4; `xL_tmpl<P> d A` is `g1sCmp<P> d` up to the bracketing `rebr`s,
`XiCoreL_Tmpl<P>Eq`) at the lifted filling: `Π_J^Z-lifted ≅ Π'^Z-lifted` (both with the slot's letter order, `G1` first). The seven chains compose
without `rebr`: the consecutive stations are the same hole-words, and the two normal-form words `xL_A3W3`, `xL_B4W13` (the Coxeter normal form
`N` reached from both sides) are the same word. The ladders `XiCoreL_LadderA1 … LadderB4` carry `E*_8`'s source through each chain
(`Word.transport`), so `xL_slotLift` is what `g1eAOpenNA`'s and `g1eBOpenNB`'s E*_8/P parts leave between the two openings (★). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot's `Ξ^Z` as one hole-template chain at the lifted filling `Zb = A ⊗ (d.dual ⊗ A)`: `A1 ≪≫ A2 ≪≫ A3 ≪≫ B4⁻¹ ≪≫ B3⁻¹ ≪≫ B2⁻¹ ≪≫ B1⁻¹`. -/
def xL_slotLift (d : TwoDualizableData A) :
    (Word.fill (A ⊗ (d.dual ⊗ A)) (xL_A1W0 d)).eval ≅ (Word.fill (A ⊗ (d.dual ⊗ A)) (xL_B1W0 d)).eval :=
  xL_tmplA1 d (A ⊗ (d.dual ⊗ A)) ≪≫ xL_tmplA2 d (A ⊗ (d.dual ⊗ A)) ≪≫ xL_tmplA3 d (A ⊗ (d.dual ⊗ A)) ≪≫
    (xL_tmplB4 d (A ⊗ (d.dual ⊗ A))).symm ≪≫ (xL_tmplB3 d (A ⊗ (d.dual ⊗ A))).symm ≪≫ (xL_tmplB2 d (A ⊗ (d.dual ⊗ A))).symm ≪≫ (xL_tmplB1 d (A ⊗ (d.dual ⊗ A))).symm

end

end TwoDualizableData

end Cattrace
