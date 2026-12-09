import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmTyped

/-! # `XiCoreL_S1Transport.AsmTypedT`: the station's transport is the left-nested nest of the letters' transports, at the ten-strand letters

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmTypedT`;
no `sorry`; prefix `xcLS1_t`). One theorem, `xcLS1_tT_eq`: `AsmTyped.xcLS1_tT` (the station's transport typed at the ten-strand letters) is the
left-nested `compNat` nest of `AsmStations.xcLS1_tT1 … tT6` (the letters' transports typed at the ten-strand letters). Its proof is the
`comp` clause `AsmRenest.xcLS1_t_transport_comp6L`, whose nest carries the pair-filled lower edges `((xcLS1_tLk d).fill (A ⊗ A*)).eval`:
checking it against the ten-strand nest compares the two lower edges of every letter once per nesting level of the nest (about 30 s; measured
2026-10-30: 32 s, against 24-38 s for the `HEq`- and cast-based re-typings and 9 s for the type-level check alone), hence the module of its own
and the raised heartbeat budget. The cost is a definition's (the `fill`/`subst` boundary of `Word`, met once per letter per level), not a
proof's; it is reported, not split (`stages/3-proving-and-pruning.md` §4). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The station's transport is the left-nested `compNat` nest of the letters' transports (the `comp` clause of `Word.transport`), at the
ten-strand letters. -/
theorem xcLS1_tT_eq (d : TwoDualizableData A) :
    xcLS1_tT d = compNat (compNat (compNat (compNat (compNat (xcLS1_tT1 d) (xcLS1_tT2 d)) (xcLS1_tT3 d)) (xcLS1_tT4 d)) (xcLS1_tT5 d))
      (xcLS1_tT6 d) :=
  xcLS1_t_transport_comp6L d.coevDual (xcLS1_tL1 d) (xcLS1_tL2 d) (xcLS1_tL3 d) (xcLS1_tL4 d) (xcLS1_tL5 d) (xcLS1_tL6 d)

end

end TwoDualizableData

end Cattrace
