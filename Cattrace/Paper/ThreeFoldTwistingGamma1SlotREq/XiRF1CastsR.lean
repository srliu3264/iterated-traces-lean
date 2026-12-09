import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `XiRF1CastsR`: F1's RIGHT side — every cast factor is a cast (phase 0 of the direct route)

G3 worker T1OPEN for the F1 assembler, 2026-10-31 (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsR`; prefix `xrs_`;
SCOPE_F1_DIRECT.md §3 phase 0, §5 module 2). The RIGHT side of `xrs_frame_transport` is `xrs_openXi ≪≫ B1 ≪≫ … ≪≫ B17 ≪≫ S26 ≪≫ … ≪≫ S55 ≪≫ σ_B⁻¹`
(`r0/census.json`); its cast factors are, under the quasistrict fields (`coord/changes/quasistrict.md`), casts: this module proves
`IsCastIso` for each of them by `unfold` + the kit's closure (`NecklaceCasts.Tactic.kit_closure`, with the local strict and Gray-monoid instances).

* The S-side plain casts S26 S27 S31 S36 S39 S43 S47 S50 (`gamma1S4Step k`, `ThreeFoldTwistingGamma1/Stage4Part2–4`): the sink slides
  `slideUnder₂T`, `slideOverT`, `slideUnderTop`, `slideOver₂T` of the tail's sinks under whiskers and `α_`-conjugations — the kit's rows
  `isCast_slide*` (`NecklaceCasts.Core1`).
* σ_B⁻¹ (`xiRSigmaB … (tenWordC2 …) rfl`, `XiSigma`): `rebr` whiskered, then the regrouping of the crossing factors — `rebr_isCast` (EvalIsCast).
* NOT here yet (they wait for the QS.3 row `xrs_isCast_srcBottomPast_braidWord` and its `sinkBottomPast` twin, LEFT_HOLDER's, SCOPE §9):
  B1, B2 (`sinkBottomPast d.ev E`, `srcBottomPast d.coev E` at the braid-word letter `E` of the slot — the kit stops at the tensorator
  projection inside `tensorIdLeft`), and the 16 CAST_SIGMACROSS steps B12–B14, S28 S29 S32 S33 S37 S40 S41 S44 S45 S46 S48 S51 S52.
* `xrs_openXi` has its own module (`XiRF1CastsOpen`). -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

universe w v u

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] Cattrace.MonoidalBicategory.strict Cattrace.MonoidalBicategory.isGrayMonoid

/-! ## The S-side plain casts (the sink slides of the tail) -/

set_option maxHeartbeats 2000000 in
/-- S26: `slideUnder₂T` of the sink under eleven whiskers. -/
theorem xrs_isCast_gamma1S4Step26 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step26 d M N P) := by
  unfold gamma1S4Step26
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S27. -/
theorem xrs_isCast_gamma1S4Step27 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step27 d M N P) := by
  unfold gamma1S4Step27
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S31. -/
theorem xrs_isCast_gamma1S4Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step31 d M N P) := by
  unfold gamma1S4Step31
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S36. -/
theorem xrs_isCast_gamma1S4Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step36 d M N P) := by
  unfold gamma1S4Step36
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S39. -/
theorem xrs_isCast_gamma1S4Step39 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step39 d M N P) := by
  unfold gamma1S4Step39
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S43. -/
theorem xrs_isCast_gamma1S4Step43 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step43 d M N P) := by
  unfold gamma1S4Step43
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S47. -/
theorem xrs_isCast_gamma1S4Step47 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step47 d M N P) := by
  unfold gamma1S4Step47
  kit_closure

set_option maxHeartbeats 2000000 in
/-- S50. -/
theorem xrs_isCast_gamma1S4Step50 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1S4Step50 d M N P) := by
  unfold gamma1S4Step50
  kit_closure


/-! ## σ_B⁻¹: the right frame regrouping at `tenWordC2` -/

set_option maxHeartbeats 2000000 in
/-- σ_B⁻¹ = `(xiRSigmaB d M N P (tenWordC2 …) rfl).symm` is a cast: `rebr tenWordC2 gamma1PiPrimeWord` whiskered (`rebr_isCast`, EvalIsCast), then
the regrouping of the eleven crossing factors by `α_⁻¹`s under whiskers. -/
theorem xrs_isCast_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm := by
  unfold xiRSigmaB
  refine IsCastIso.symm ?_
  repeat' refine IsCastIso.whiskerLeftIso _ ?_
  refine IsCastIso.trans (IsCastIso.whiskerRightIso (rebr_isCast _ _ _) _) ?_
  repeat' first
    | exact IsCastIso.associator _ _ _
    | refine IsCastIso.whiskerLeftIso _ ?_
    | refine IsCastIso.symm ?_
    | refine IsCastIso.trans ?_ ?_


/-! ## Export: the 1-cell equalities the rows yield (`IsCastIso e` gives `src = tgt`; phase 3/4 absorb the casts by them) and the rewrite rules -/

/-- The 1-cell equation of S26. -/
theorem xrs_eq_gamma1S4Step26 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word25 d M N P = gamma1S4Word26 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step26 d M N P; exact p

/-- S26's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step26 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step26 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step26 d M N P) _

/-- The 1-cell equation of S27. -/
theorem xrs_eq_gamma1S4Step27 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word26 d M N P = gamma1S4Word27 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step27 d M N P; exact p

/-- S27's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step27 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step27 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step27 d M N P) _

/-- The 1-cell equation of S31. -/
theorem xrs_eq_gamma1S4Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word30 d M N P = gamma1S4Word31 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step31 d M N P; exact p

/-- S31's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step31 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step31 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step31 d M N P) _

/-- The 1-cell equation of S36. -/
theorem xrs_eq_gamma1S4Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word35 d M N P = gamma1S4Word36 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step36 d M N P; exact p

/-- S36's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step36 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step36 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step36 d M N P) _

/-- The 1-cell equation of S39. -/
theorem xrs_eq_gamma1S4Step39 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word38 d M N P = gamma1S4Word39 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step39 d M N P; exact p

/-- S39's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step39 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step39 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step39 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step39 d M N P) _

/-- The 1-cell equation of S43. -/
theorem xrs_eq_gamma1S4Step43 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word42 d M N P = gamma1S4Word43 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step43 d M N P; exact p

/-- S43's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step43 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step43 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step43 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step43 d M N P) _

/-- The 1-cell equation of S47. -/
theorem xrs_eq_gamma1S4Step47 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word46 d M N P = gamma1S4Word47 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step47 d M N P; exact p

/-- S47's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step47 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step47 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step47 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step47 d M N P) _

/-- The 1-cell equation of S50. -/
theorem xrs_eq_gamma1S4Step50 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word49 d M N P = gamma1S4Word50 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_gamma1S4Step50 d M N P; exact p

/-- S50's `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_gamma1S4Step50 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step50 d M N P).hom = eqToHom (xrs_eq_gamma1S4Step50 d M N P) :=
  IsCast.eq_of (xrs_isCast_gamma1S4Step50 d M N P) _

/-- The 1-cell equation of σ_B⁻¹: `gamma1S4Word55 = xiRWordB … tenWordC2`. -/
theorem xrs_eq_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1S4Word55 d M N P = xiRWordB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) := by
  obtain ⟨p, _⟩ := xrs_isCast_sigmaBInv d M N P; exact p

/-- σ_B⁻¹'s `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm.hom = eqToHom (xrs_eq_sigmaBInv d M N P) :=
  IsCast.eq_of (xrs_isCast_sigmaBInv d M N P) _

end TwoDualizableData
end Cattrace
