import Cattrace.Paper.ThreeFoldTwistingGamma1.Jumps3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA1Words
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-! # `XiLAssemblyCoreSegAStubs`: the one-hole transports of SEG-A — instances of G2's `Word.transport_isCast` (closed)

G3 worker for the SEG-A source square, 2026-10-30 23:15Z (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAStubs`; prefix
`xlcs_`). Each theorem is an INSTANCE of G2's `Cattrace.BraidedMonoidalBicategory.Word.transport_isCast` (`ThreeFoldBraidCompat/TransportCast`,
md5 b1da1ef6, Phase B): `Word.transport f w` is a cast when the template `w` has at most one hole — induction on `w`: `id` gives the unitors,
`assoc`/`assocInv` give `assocNat`/`assocInvNat` (GM2), `braid` gives `braidNat` at a pair with a hole-free bundle (QS.2 after
`Obj.hom_eq_eqToHom_of_holes_zero`), `comp` pastes the two transports between associators, `whiskerL`/`whiskerR` conjugate `⊗` of the transport
and the unitors by the two tensorators, cubical when the whiskered bundle is hole-free and otherwise the interchanger with a coherence 1-cell
(`isCast_interchanger_word_snd/fst`, QS.3/GM3). The templates here (`xL_A1W0 d`, the words of `gamma1JAux19/20`) have exactly one hole, so the
autoparam `s.holes ≤ 1` of the general row discharges by `simp [Obj.holes]`. The statements are specialized, so they never collide with the
general row. Stated 23:15Z as named `sorry`s; CLOSED 23:40Z by the proof-only re-land (statements byte-identical) once `TransportCast` landed
(23:22Z): each body is `Word.transport_isCast _ _` (after `unfold` for the two `gamma1JAux`). Users: Blocks' re-land (`xlcs_transport_isCast_srcIns`,
for `xlc_segA_srcBlock`) and K5B_T35's `XiLAssemblyCoreSegABoxRows` (the other three). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- Instance of `Word.transport_isCast` (G2's TransportCast, lands in Phase B) at the source insertion `xL_srcIns d = R•_A ⊙ (U_A ⊗ E*)` on the
one-hole template `xL_A1W0 d` (the transport inside `xlc_srcThrough`). -/
theorem xlcs_transport_isCast_srcIns (d : TwoDualizableData A) : IsCastIso (Word.transport (xL_srcIns d) (xL_A1W0 d)) := by
  exact Word.transport_isCast _ _

/-- Instance of `Word.transport_isCast` (G2's TransportCast, lands in Phase B) at the box insertion `xla_boxIns d P = U_A ⊗ (U_{A*} ⊗ P)` on the
one-hole template `xL_A1W0 d` (the transport inside `xlc_boxThrough`). -/
theorem xlcs_transport_isCast_boxIns (d : TwoDualizableData A) (P : A ⟶ A) : IsCastIso (Word.transport (xla_boxIns d P) (xL_A1W0 d)) := by
  exact Word.transport_isCast _ _

/-- Instance of `Word.transport_isCast` (G2's TransportCast, lands in Phase B): `gamma1JAux19 d P` is by definition `Word.transport P w` for the
one-hole template `w` of γ₁'s jump 39 (`P` across `β4`, `ThreeFoldTwistingGamma1/Jumps3`). -/
theorem xlcs_transport_isCast_jaux19 (d : TwoDualizableData A) (P : A ⟶ A) : IsCastIso (gamma1JAux19 d P) := by
  unfold gamma1JAux19
  exact Word.transport_isCast _ _

/-- Instance of `Word.transport_isCast` (G2's TransportCast, lands in Phase B): `gamma1JAux20 d P` is by definition `Word.transport P w` for the
one-hole template `w` of γ₁'s jump 41 (`P` across `β1`). -/
theorem xlcs_transport_isCast_jaux20 (d : TwoDualizableData A) (P : A ⟶ A) : IsCastIso (gamma1JAux20 d P) := by
  unfold gamma1JAux20
  exact Word.transport_isCast _ _

end TwoDualizableData
end Cattrace
