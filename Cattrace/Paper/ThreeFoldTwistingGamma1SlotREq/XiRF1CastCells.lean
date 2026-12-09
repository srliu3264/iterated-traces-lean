import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsOpen
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsR

/-! # `XiRF1CastCells`: the four whole casts of `xrs_frame_transport`'s two sides as NAMED cells, with their cast rows

Module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells` (F1 assembler, G3, 2026-10-31; G4's designer's request (2) for the
erase+sort pipeline: every step of the two sides must be a NAME, the statements say `(<name> d M N P).hom`). The four cells that are not
engine steps — σ_A⁻¹, the slot-order chain in the frame, `xrs_openXi` and σ_B⁻¹ — are CAST blocks of the instance file
(`lean/.sandbox/G3/xiR/bridge/direct/emitter/xrs_frame_transport_input.py`, `BRAID_CELLS`/`CLASSES`); their `IsCastIso` rows are the landed ones
(`xlcb_isCast_sigmaA`, `xrs_isCast_slotChainFrame`, `xrs_isCast_openXi`, `xrs_isCast_sigmaBInv`), restated here only about the new names. -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

universe w v u

namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- σ_A⁻¹: the LEFT's assembly iso read backwards, `gamma1JWord41 ≅ xiRWordA … tenWordJ` (the last factor of `xra_bA`). -/
noncomputable def xrs_f1_sigmaAInv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1JWord41 d M N P ≅ xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm

/-- The slot-order chain in the frame, as the LEFT's last cell. -/
noncomputable def xrs_f1_chainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xrs_slotChainFrame d M N P

/-- The RIGHT's opening comparison `g1eRAOpen46 ≅ g1eRBOpen16` (`xrs_openXi`, the T1 opening), as the RIGHT's first cell. -/
noncomputable def xrs_f1_openXi (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eRAOpen46 d M N P ≅ g1eRBOpen16 d M N P :=
  xrs_openXi d M N P

/-- σ_B⁻¹: the RIGHT's assembly iso read backwards, `gamma1S4Word55 ≅ xiRWordA … tenWordC2` (the last factor of `xra_bB`). -/
noncomputable def xrs_f1_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1S4Word55 d M N P ≅ xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  (xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm

theorem xrs_f1_isCast_sigmaAInv (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_sigmaAInv d M N P) :=
  (xlcb_isCast_sigmaA d M N P).symm

theorem xrs_f1_isCast_chainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_chainFrame d M N P) :=
  xrs_isCast_slotChainFrame d M N P

theorem xrs_f1_isCast_openXi (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_openXi d M N P) :=
  xrs_isCast_openXi d M N P

theorem xrs_f1_isCast_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_sigmaBInv d M N P) :=
  xrs_isCast_sigmaBInv d M N P

end TwoDualizableData
end Cattrace
