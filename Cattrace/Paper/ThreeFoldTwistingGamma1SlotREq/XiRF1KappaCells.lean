import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells

/-! # `XiRF1KappaCells`: the chain's cells on the κ-words (F1 assembler, G3, 2026-10-31; the designer's ask (a), C1 census)

With C1 (NO_SINK_LIFT, NO_SRC_JUMP) the κ-run of the LEFT's frame words is the identity on the ENGINE words: kL42 = kL43 =
`gamma1JWord41`'s event list (`Cc E8 C1 Eb C5 M N P beta1 beta2 beta4 beta3 E6 Ca Ed C7 C2`) and kL44 = kR48 = `gamma1S4Word55`'s
(`… P G2a G2b G1 s1 … s8 E6 Ca Ed C7 C2`), while the step `xrs_f1_chainFrame` is stated on the FRAME texts `xiRWordA d M N P (tenWordJ …)` →
`xiRWordA d M N P (tenWordC2 …)`. The cells the κ-square needs are therefore the two frame↔engine casts σ_A, σ_B (landed, `xiRSigmaA`/`xiRSigmaB`
with their `rfl` braid equalities) and the chain carried onto the engine words: `xrs_f1_kappa_chain : gamma1JWord41 ≅ gamma1S4Word55 :=
σ_A⁻¹ ≫ chainFrame ≫ σ_B`, a cast by the three landed rows (`xlcb_isCast_sigmaA`, `xrs_isCast_slotChainFrame`, `xrs_isCast_sigmaBInv`).
`xrs_f1_openXi`'s two words are engine words with genuine κ-moves between them (C5 past `s8a`, the sinks to the back): its κ-cell is the
Erase hand's conjugation, not assembled here. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- σ_A: the LEFT's frame word at `tenWordJ` to its κ-word, the engine word `gamma1JWord41` (kL42 = kL43). -/
noncomputable def xrs_f1_kappa_srcJ (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ gamma1JWord41 d M N P :=
  xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl

/-- σ_B: the END frame word at `tenWordC2` to its κ-word, the engine word `gamma1S4Word55` (kL44 = kR48). -/
noncomputable def xrs_f1_kappa_endC2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ gamma1S4Word55 d M N P :=
  xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl

/-- The chain on the κ-words: `kL43 ≅ kL44` as engine words, `σ_A⁻¹ ≫ chainFrame ≫ σ_B`. -/
noncomputable def xrs_f1_kappa_chain (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1JWord41 d M N P ≅ gamma1S4Word55 d M N P :=
  (xrs_f1_kappa_srcJ d M N P).symm ≪≫ xrs_f1_chainFrame d M N P ≪≫ xrs_f1_kappa_endC2 d M N P

theorem xrs_f1_isCast_kappa_srcJ (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_kappa_srcJ d M N P) :=
  xlcb_isCast_sigmaA d M N P

theorem xrs_f1_isCast_kappa_endC2 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_kappa_endC2 d M N P) :=
  (xrs_isCast_sigmaBInv d M N P).symm

theorem xrs_f1_isCast_kappa_chain (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_f1_kappa_chain d M N P) :=
  IsCastIso.trans (xrs_f1_isCast_kappa_srcJ d M N P).symm (IsCastIso.trans (xrs_f1_isCast_chainFrame d M N P) (xrs_f1_isCast_kappa_endC2 d M N P))

/-- The κ-square of the whole cast `chainFrame` in the form the walk uses: the frame cells conjugate the step to its κ-cell. -/
theorem xrs_f1_kappa_chain_sq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xrs_f1_kappa_srcJ d M N P).hom ≫ (xrs_f1_kappa_chain d M N P).hom = (xrs_f1_chainFrame d M N P).hom ≫ (xrs_f1_kappa_endC2 d M N P).hom := by
  simp only [xrs_f1_kappa_chain, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end TwoDualizableData
end Cattrace
