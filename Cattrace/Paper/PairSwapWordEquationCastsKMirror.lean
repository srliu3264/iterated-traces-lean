import Cattrace.Paper.PairSwapStrandTransportMirrorDefs
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.BraidingNatRunitInv
import Cattrace.Paper.PairSwapWordEquationCastsB
import Cattrace.Paper.PairSwapWordEquationCastsK
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts

/-! # `PairSwapWordEquationCastsKMirror`: the cast letters of the mirror pair-swap words (`lem_pair_swap_word_equation_mirror`, G2)

G2 helper module for `lem_pair_swap_word_equation_mirror` (the mirror hand; no node of its own), the mirror of
`Cattrace.Paper.PairSwapWordEquationCastsK` cell for cell. Under the quasistrict ruling (`SETUP.md`, `coord/changes/quasistrict.md`;
G1's kit `Cattrace.Bicategory.Monoidal.Quasistrict`) every trivialized structure cell is a cast (`IsCastIso`). This module proves that the
cast letters of the two mirror words of the node's claims (a°^m), (b°^m) — `sigmaMirror d d M (𝟙 A)` and `necklaceTransportMirror d M`
(`Cattrace.Paper.PairSwapStrandTransportMirrorDefs`) — are casts, so that the word equation reduces to the equation of their interchanger
letters (the residue, closed by the mirror assembly module from the laws of `QuasistrictInterchanger(Laws)`). Everything is a finite
computation from the quasistrict fields through G1's kit, G3's `QuasistrictCastsG3`, the erasenat hand's `XiUnitCastTools`, `CastsB` and
`CastsK`:

* (v3, 2026-10-31) the casts of the cells `pentagonInvPairMirror` (k15°), `k2°`, `k5°`, `k6°`, `k8°`, `k9°`, `k11°`, `k12°`, `k14°`, `k16°`,
  `k18°` of `kappaCoreMirror` are G4's `isCast_pentagonInvPairMirror`, `isCast_k2Mirror` … `isCast_k18Mirror` of the landed
  `Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary` (same names and statements; imported, not restated), and the mirror cyclic-shift
  comparison `Θ^{mir}_{R,S} = cyclicShiftMirrorBraid` with its cells is `isCast_cyclicShiftMirrorBraid` (`…PentR0`, `…PentR3`, `…HexR4`,
  `…BraidL`, `…BraidR`) of `Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts` (the mirror three-block helper; imported). k4°
  `runitInvTensor` is `isCast_runitInvTensor` of the landed `BraidingNatRunitInv`, k17° `leftTwoUnitorAssocInv` is
  `isCast_leftTwoUnitorAssocInv` of the landed `SlotUnitForms.XiUnitLeafCasts`; k7° = `isCast_blockUnitMerge dR.coev dS.coev`, k13° =
  `isCast_blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)`, k19° = `isCast_blockUnitMerge dS.ev dR.ev` (`NecklaceSigma.Tensorator`, G4: on the
  mirror side these merges are the cubical `V`-merges, casts for all boxes), k20° = `isCast_unitorsAgreeIso` (G4, via CastsB);
* the identity-box cases of `k3°`, `k10°` and of `s2Mirror`, which only typecheck with `R = S` as in `kappaCoreMirror d d (𝟙 A) M` and
  `kappaCoreMirror d d M (𝟙 A)` (`isCast_k3Mirror_id`, `isCast_k10Mirror_id`: `blockInterchange` at an identity, GM3; `isCast_s2Mirror_snd_id`,
  `isCast_s2Mirror_fst_id`: `braidNat` at the cast 1-cell `𝟙 S' ⊗ₘ 𝟙 R`, QS.2);
* the unit boxes `sigmaPlusMirror`, `sigmaMinusMirror` (`isCast_sigmaPlusMirror`, `isCast_sigmaMinusMirror`: `ρ_`/`λ_`, `ι⁻¹`, the
  five-fold left splitting of `CastsK`).

The letters `k3°` (`𝟙 ⊗ Σ_{M,C'}`), `k10°` (`𝟙 ⊗ Σ_{E',N}`) at a general box are interchangers, not casts; they belong to the residue, with
the zigzag exchanges (t3°), (t6°) (`CastsB` (v)) and `blockInterchange T' M` (t5°, `CastsB` (i)). Strictness is activated per section by
`attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never globally. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section SameObject

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R : B}
  (dR dS : ShadowDatum .upper R) (M : R ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- (k3°) at an identity box (`R = S`, as in `kappaCoreMirror d d (𝟙 A) M`): `𝟙 ⊗ blockInterchange (𝟙 R) C'_S` is a cast (GM3). -/
theorem isCast_k3Mirror_id : IsCastIso (k3Mirror dR dS (𝟙 R)) := by
  unfold k3Mirror
  exact (isCast_tensorLeftComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _)
    (isCast_blockInterchange_id_fst _ _).symm).trans (isCast_tensorLeftComp _ _ _).symm)

/-- (k10°) at an identity box (`R = S`, as in `kappaCoreMirror d d M (𝟙 A)`): `𝟙 ⊗ blockInterchange E'_S (𝟙 R)` is a cast (GM3). -/
theorem isCast_k10Mirror_id : IsCastIso (k10Mirror dR dS (𝟙 R)) := by
  unfold k10Mirror
  exact (isCast_tensorLeftComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _)
    (isCast_blockInterchange_id_snd _ _).symm).trans (isCast_tensorLeftComp _ _ _).symm)

/-- `s2Mirror` with the right box an identity: `b_{(𝟙⊗𝟙, 𝟙⊗M)}⁻¹` is a cast (QS.2 at `𝟙 S' ⊗ₘ 𝟙 R`). -/
theorem isCast_s2Mirror_snd_id : IsCastIso (s2Mirror dR dS M (𝟙 R)) := by
  unfold s2Mirror
  exact (pswB_isCast_braidNat_tensorId_fst _).symm

/-- `s2Mirror` with the left box an identity. -/
theorem isCast_s2Mirror_fst_id : IsCastIso (s2Mirror dR dS (𝟙 R) M) := by
  unfold s2Mirror
  exact (pswB_isCast_braidNat_tensorId_snd _).symm

end SameObject

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `Σ°⁺_M` is a cast (`ρ_`, `ι⁻¹`, the five-fold left splitting). -/
theorem isCast_sigmaPlusMirror : IsCastIso (sigmaPlusMirror d M) := by
  unfold sigmaPlusMirror
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso
    ((IsCastIso.rightUnitor _).symm.trans ((IsCastIso.whiskerLeftIso _ (isCast_mapId _).symm).trans
      (IsCastIso.whiskerRightIso (isCast_tensorLeftFivefold _ _ _ _ _ _) _))) _))) (by xqs_coh) ?_
  exact IsCastIso.refl _

/-- `Σ°⁻_M` is a cast (`λ_`, `ι⁻¹`, the five-fold left splitting). -/
theorem isCast_sigmaMinusMirror : IsCastIso (sigmaMinusMirror d M) := by
  unfold sigmaMinusMirror
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso
    ((IsCastIso.leftUnitor _).symm.trans ((IsCastIso.whiskerRightIso (isCast_mapId _).symm _).trans
      (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftFivefold _ _ _ _ _ _)))) _)) (by xqs_coh) ?_
  exact IsCastIso.refl _

end Core

end ShadowDatum

end Cattrace
