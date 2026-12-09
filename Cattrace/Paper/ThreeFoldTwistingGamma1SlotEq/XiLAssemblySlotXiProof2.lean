import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiLAssemblySlotXiProof2`: the generic glue law of `xla_slotXi_eq`

Helper of `XiLAssemblySlotXi` (G3 worker a8b00, 2026-10-27). `slotBraidCompat` is `rebr ≪≫ (A1 ≪≫ A2 ≪≫ A3) ≪≫ (B1 ≪≫ B2 ≪≫ B3 ≪≫ B4).symm ≪≫ rebr`, and each
of the seven cells is, by its `xL_tmpl<P>_eq` and its plain form, `rebr ≪≫ (T ≪≫ rebr)` with `T` the template chain in plain parts. The law below is that
identity over free words and free `T`s: the bookkeeping `rebr`s merge (`rebr_trans`), the pairs at the six junctions cancel (`rebr_refl`), and what remains is
the frozen right side of `xla_slotXi_eq` re-typed on the plain objects (`xla_slotXi_rhs_plain`). It is stated over variables so that `simp` normalizes it; at
the concrete words the junction objects differ in spelling (`Obj.fill` against the plain objects, `g1sCmpAWord35` against `g1sCmpBWord61`) and `simp`'s
reducible matching fails there, while `exact` of this law (in the form `xla_glue_law_cells`, the seven cells as hypotheses) unifies them at default
transparency. The words at the junctions are shared variables: `a1` is the end of `TA1` and the start of `TA2` (the junction templates coincide), `a3` is the
end of both `TA3` and `TB4`, `m` the common word `g1sCmpAWord35 = g1sCmpBWord61`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The glue law of `xla_slotXi_eq` over free words and free template chains: the seven cells `rebr ≪≫ (T ≪≫ rebr)` chained as in
`slotBraidCompat` equal `rebr ≪≫ ((TA1 ≪≫ TA2 ≪≫ TA3 ≪≫ TB4⁻¹ ≪≫ TB3⁻¹ ≪≫ TB2⁻¹ ≪≫ TB1⁻¹) ≪≫ rebr)`. -/
theorem xla_glue_law {s t : Obj B} (pJ gA0 a0 a1 gA16 a2 gA32 a3 m gB0 b0 b1 gB16 b2 gB32 b3 gB48 pP : Word s t)
    (TA1 : a0.eval ≅ a1.eval) (TA2 : a1.eval ≅ a2.eval) (TA3 : a2.eval ≅ a3.eval)
    (TB1 : b0.eval ≅ b1.eval) (TB2 : b1.eval ≅ b2.eval) (TB3 : b2.eval ≅ b3.eval) (TB4 : b3.eval ≅ a3.eval)
    (hJ : pJ.braids = gA0.braids) (hA0 : gA0.braids = a0.braids) (hA1 : a1.braids = gA16.braids) (hA1' : gA16.braids = a1.braids)
    (hA2 : a2.braids = gA32.braids) (hA2' : gA32.braids = a2.braids) (hA3 : a3.braids = m.braids)
    (hB0 : gB0.braids = b0.braids) (hB1 : b1.braids = gB16.braids) (hB1' : gB16.braids = b1.braids)
    (hB2 : b2.braids = gB32.braids) (hB2' : gB32.braids = b2.braids) (hB3 : b3.braids = gB48.braids) (hB3' : gB48.braids = b3.braids)
    (hB4 : a3.braids = m.braids) (hP : gB0.braids = pP.braids) (h0 : pJ.braids = a0.braids) (hN : b0.braids = pP.braids) :
    rebr pJ gA0 hJ ≪≫
        ((rebr gA0 a0 hA0 ≪≫ (TA1 ≪≫ rebr a1 gA16 hA1)) ≪≫ (rebr gA16 a1 hA1' ≪≫ (TA2 ≪≫ rebr a2 gA32 hA2)) ≪≫
          (rebr gA32 a2 hA2' ≪≫ (TA3 ≪≫ rebr a3 m hA3))) ≪≫
        ((rebr gB0 b0 hB0 ≪≫ (TB1 ≪≫ rebr b1 gB16 hB1)) ≪≫ (rebr gB16 b1 hB1' ≪≫ (TB2 ≪≫ rebr b2 gB32 hB2)) ≪≫
          (rebr gB32 b2 hB2' ≪≫ (TB3 ≪≫ rebr b3 gB48 hB3)) ≪≫ (rebr gB48 b3 hB3' ≪≫ (TB4 ≪≫ rebr a3 m hB4))).symm ≪≫
        rebr gB0 pP hP =
      rebr pJ a0 h0 ≪≫ ((TA1 ≪≫ (TA2 ≪≫ (TA3 ≪≫ (TB4.symm ≪≫ (TB3.symm ≪≫ (TB2.symm ≪≫ TB1.symm)))))) ≪≫ rebr b0 pP hN) := by
  simp only [Iso.trans_assoc, Iso.trans_symm, rebr_symm, xLal_rebr_trans_assoc, rebr_trans, rebr_refl, Iso.refl_trans]

/-- `xla_glue_law` with the seven cells as variables and their plain forms as hypotheses: `slotBraidCompat`'s shape on the left, so that the
glue is `exact xla_glue_law_cells eA1 … eB4` with `e<P> : g1sCmp<P> d = rebr ≪≫ (T<P> ≪≫ rebr)` (the `xL_tmpl<P>_eq` and the plain form of
the frozen left side), with no rewriting of the big words. Everything but the seven hypotheses is implicit and found by unification with the
goal. -/
theorem xla_glue_law_cells {s t : Obj B} {pJ gA0 a0 a1 gA16 a2 gA32 a3 m gB0 b0 b1 gB16 b2 gB32 b3 gB48 pP : Word s t}
    {A1 : gA0.eval ≅ gA16.eval} {A2 : gA16.eval ≅ gA32.eval} {A3 : gA32.eval ≅ m.eval}
    {B1 : gB0.eval ≅ gB16.eval} {B2 : gB16.eval ≅ gB32.eval} {B3 : gB32.eval ≅ gB48.eval} {B4 : gB48.eval ≅ m.eval}
    {TA1 : a0.eval ≅ a1.eval} {TA2 : a1.eval ≅ a2.eval} {TA3 : a2.eval ≅ a3.eval}
    {TB1 : b0.eval ≅ b1.eval} {TB2 : b1.eval ≅ b2.eval} {TB3 : b2.eval ≅ b3.eval} {TB4 : b3.eval ≅ a3.eval}
    {hJ : pJ.braids = gA0.braids} {hA0 : gA0.braids = a0.braids} {hA1 : a1.braids = gA16.braids} {hA1' : gA16.braids = a1.braids}
    {hA2 : a2.braids = gA32.braids} {hA2' : gA32.braids = a2.braids} {hA3 : a3.braids = m.braids}
    {hB0 : gB0.braids = b0.braids} {hB1 : b1.braids = gB16.braids} {hB1' : gB16.braids = b1.braids}
    {hB2 : b2.braids = gB32.braids} {hB2' : gB32.braids = b2.braids} {hB3 : b3.braids = gB48.braids} {hB3' : gB48.braids = b3.braids}
    {hB4 : a3.braids = m.braids} {hP : gB0.braids = pP.braids} {h0 : pJ.braids = a0.braids} {hN : b0.braids = pP.braids}
    (eA1 : A1 = rebr gA0 a0 hA0 ≪≫ (TA1 ≪≫ rebr a1 gA16 hA1)) (eA2 : A2 = rebr gA16 a1 hA1' ≪≫ (TA2 ≪≫ rebr a2 gA32 hA2))
    (eA3 : A3 = rebr gA32 a2 hA2' ≪≫ (TA3 ≪≫ rebr a3 m hA3))
    (eB1 : B1 = rebr gB0 b0 hB0 ≪≫ (TB1 ≪≫ rebr b1 gB16 hB1)) (eB2 : B2 = rebr gB16 b1 hB1' ≪≫ (TB2 ≪≫ rebr b2 gB32 hB2))
    (eB3 : B3 = rebr gB32 b2 hB2' ≪≫ (TB3 ≪≫ rebr b3 gB48 hB3)) (eB4 : B4 = rebr gB48 b3 hB3' ≪≫ (TB4 ≪≫ rebr a3 m hB4)) :
    rebr pJ gA0 hJ ≪≫ (A1 ≪≫ A2 ≪≫ A3) ≪≫ (B1 ≪≫ B2 ≪≫ B3 ≪≫ B4).symm ≪≫ rebr gB0 pP hP =
      rebr pJ a0 h0 ≪≫ ((TA1 ≪≫ (TA2 ≪≫ (TA3 ≪≫ (TB4.symm ≪≫ (TB3.symm ≪≫ (TB2.symm ≪≫ TB1.symm)))))) ≪≫ rebr b0 pP hN) := by
  subst eA1 eA2 eA3 eB1 eB2 eB3 eB4
  exact xla_glue_law pJ gA0 a0 a1 gA16 a2 gA32 a3 m gB0 b0 b1 gB16 b2 gB32 b3 gB48 pP TA1 TA2 TA3 TB1 TB2 TB3 TB4
    hJ hA0 hA1 hA1' hA2 hA2' hA3 hB0 hB1 hB1' hB2 hB2' hB3 hB3' hB4 hP h0 hN

end TwoDualizableData

end Cattrace
