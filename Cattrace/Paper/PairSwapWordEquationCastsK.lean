import Cattrace.Paper.PairSwapStrandTransportDefs
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Paper.PairSwapWordEquationCastsB

/-! # `PairSwapWordEquationCastsK`: the cast letters of the lower pair-swap words (`lem_pair_swap_word_equation`, G2)

G2 helper module for `lem_pair_swap_word_equation` (owner: the CastsK hand; no node of its own). Under the quasistrict ruling
(`SETUP.md`, `coord/changes/quasistrict.md`; G1's kit `Cattrace.Bicategory.Monoidal.Quasistrict`) every trivialized structure cell is a
cast (`IsCastIso`). This module proves that the cast letters of the two lower words of the node's claims (a°), (b°) —
`sigmaLower d d M (𝟙 A)` and `necklaceTransport d M` (`Cattrace.Paper.PairSwapStrandTransportDefs`) — are casts, so that the word
equation reduces to the equation of their interchanger letters (the residue, closed by the lower hand's assembly module
`Cattrace.Paper.PairSwapWordEquationCasts` from the laws of `QuasistrictInterchanger`). Everything here is a finite computation from the
quasistrict fields through G1's kit, G3's `QuasistrictCastsG3` and the mirror hand's `PairSwapWordEquationCastsB`:

* (ii) the five-fold tensorator splittings `tensorLeftFivefold`, `tensorRightFivefold` (`isCast_tensorLeftFivefold`,
  `isCast_tensorRightFivefold`: four inverse tensorators `tensorLeftComp`/`tensorRightComp`);
* the cell (k15) of `kappaCoreLower`, `pentagonInvPair` (`isCast_pentagonInvPair`: `λ_`, `α_`, the counit of `a`, `ι`, the tensorator at
  `(a•, a)`, the pentagonator);
* the named cells `k2`, `k5`, `k6`, `k8`, `k9`, `k11`, `k12`, `k14`, `k16`, `k18` of `kappaCoreLower` (`isCast_k2` … `isCast_k18`: the
  pseudonaturality cells of the unitors and the associator (`lunitInvNaturality`, `runitNat`, `assocNat`, `assocInvNat`), the tensorators
  at identities (`tensorIdLeft`, `tensorIdRight`, `tensorRightComp`, `tensorLeftComp₃`, `tensorRightComp₃`) and the one-sided `braidNat`
  (QS.2)); the remaining letters need no lemma of their own: k4 = `xqs_isCast_lunitInvTensor`, k17 = `isCast_rightTwoUnitor`,
  k20 = the mirror hand's `isCast_unitorsAgreeIso`;
* the identity-box cases of `k3`, `k10`, `k13` and of `s2` of `sigmaLower`, which only typecheck with `R = S` as in
  `kappaCoreLower d d (𝟙 A) M` and `kappaCoreLower d d M (𝟙 A)` (`isCast_k3_id`, `isCast_k10_id`: `blockInterchange` at an identity, GM3;
  `isCast_k13_fst_id`, `isCast_k13_snd_id`: `unitBlockMerge` at the cast 1-cell `𝟙 R ⊗ₘ 𝟙 Y`, the cubical tensorator fields;
  `isCast_s2_snd_id`, `isCast_s2_fst_id`: `braidNat` at the cast 1-cell `𝟙 R ⊗ₘ 𝟙 Y`, QS.2);
* the unit boxes `sigmaPlus`, `sigmaMinus` (`isCast_sigmaPlus`, `isCast_sigmaMinus`: `ρ_`/`λ_`, `ι⁻¹`, the five-fold splitting).

The letters `k3`, `k7`, `k10`, `k19` at a general box and `k13` with both boxes general are interchangers, not casts; they belong to the
residue. Strictness is activated per section by `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`,
never globally. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- (ii) The five-fold left splitting is a cast (four inverse tensorators `tensorLeftComp`). -/
theorem isCast_tensorLeftFivefold (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃)
    (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) : IsCastIso (tensorLeftFivefold X s₁ s₂ s₃ s₄ s₅) := by
  unfold tensorLeftFivefold
  exact (isCast_tensorLeftComp X _ _).symm.trans (IsCastIso.whiskerLeftIso _ ((isCast_tensorLeftComp X _ _).symm.trans
    (IsCastIso.whiskerLeftIso _ ((isCast_tensorLeftComp X _ _).symm.trans
      (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp X _ _).symm)))))

/-- (ii) The five-fold right splitting is a cast (four inverse tensorators `tensorRightComp`). -/
theorem isCast_tensorRightFivefold {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃)
    (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (W : B) : IsCastIso (tensorRightFivefold s₁ s₂ s₃ s₄ s₅ W) := by
  unfold tensorRightFivefold
  exact (isCast_tensorRightComp _ _ W).symm.trans (IsCastIso.whiskerLeftIso _ ((isCast_tensorRightComp _ _ W).symm.trans
    (IsCastIso.whiskerLeftIso _ ((isCast_tensorRightComp _ _ W).symm.trans
      (IsCastIso.whiskerLeftIso _ (isCast_tensorRightComp _ _ W).symm)))))

/-- The cell (k15) of `kappaCoreLower`: the inverse pentagonator pair is a cast (`λ_`, `α_`, the counit of `a`, `ι`, the tensorator at
`(a•, a)`, the pentagonator). -/
theorem isCast_pentagonInvPair (X Y Z W : B) : IsCastIso (pentagonInvPair X Y Z W) := by
  unfold pentagonInvPair
  refine (IsCastIso.leftUnitor _).symm.trans ?_
  refine (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _).symm _).trans ?_
  refine (IsCastIso.associator _ _ _).trans ?_
  refine IsCastIso.whiskerLeftIso _ ?_
  refine (IsCastIso.leftUnitor _).symm.trans ?_
  refine (IsCastIso.whiskerRightIso (isCast_mapId _).symm _).trans ?_
  refine (IsCastIso.whiskerRightIso (IsCastIso.tensor_map₂_prod (isCast_assocCounit _ _ _).symm (IsCastIso.refl _)) _).trans ?_
  refine (IsCastIso.whiskerRightIso (isCast_tensorRightComp _ _ _).symm _).trans ?_
  refine (IsCastIso.associator _ _ _).trans ?_
  exact IsCastIso.whiskerLeftIso _ (isCast_pentagonator _ _ _ _)

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Kappa

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem isCast_k2 : IsCastIso (k2 dR M) := by
  unfold k2
  exact (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (xqs_isCast_lunitInvNaturality M) (IsCastIso.refl _)).trans
    (isCast_tensorRightComp _ _ _).symm)

theorem isCast_k5 : IsCastIso (k5 dR) := xqs_isCast_lunitInvNaturality dR.coev

theorem isCast_k6 : IsCastIso (k6 dR dS) := by
  unfold k6
  exact (isCast_assocInvNat _ _ _).symm.trans (IsCastIso.whiskerRightIso (isCast_tensorIdRight _ _ _) _)

theorem isCast_k8 : IsCastIso (k8 dR dS M) := by
  unfold k8
  exact (isCast_assocInvNat _ _ _).symm

theorem isCast_k9 : IsCastIso (k9 dR N) := by
  unfold k9
  exact (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (isCast_runitNat N).symm (IsCastIso.refl _)).trans
    (isCast_tensorRightComp _ _ _).symm)

theorem isCast_k11 : IsCastIso (k11 dR dS N) := by
  unfold k11
  exact (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod
    ((IsCastIso.whiskerLeftIso _ (isCast_tensorIdRight _ _ _).symm).trans (isCast_assocNat _ _ _).symm) (IsCastIso.refl _)).trans
    (isCast_tensorRightComp _ _ _).symm)

theorem isCast_k12 : IsCastIso (k12 dR dS N) := by
  unfold k12
  exact (isCast_assocInvNat _ _ _).symm.trans (IsCastIso.whiskerRightIso (isCast_tensorIdRight _ _ _) _)

theorem isCast_k14 : IsCastIso (k14 dR dS) := by
  unfold k14
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_tensorRightComp₃ _ _ _ _) _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (isCast_braidNat_id_snd _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp₃ _ _ _ _).symm) (by xqs_coh) ?_
  exact IsCastIso.refl _

theorem isCast_k16 : IsCastIso (k16 dR dS) := by
  unfold k16
  exact (isCast_assocNat _ _ _).symm.trans (IsCastIso.whiskerRightIso (isCast_tensorIdLeft _ _ _) _)

theorem isCast_k18 : IsCastIso (k18 dR) := by
  unfold k18
  exact (isCast_runitNat _).symm

end Kappa


section SameObject

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R : B}
  (dR dS : ShadowDatum .lower R) (M : R ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- (k3) at an identity box (`R = S`, as in `kappaCoreLower d d (𝟙 A) M`): `blockInterchange C'_S (𝟙 R)` is a cast (GM3). -/
theorem isCast_k3_id : IsCastIso (k3 dR dS (𝟙 R)) := by
  unfold k3
  exact (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (isCast_blockInterchange_id_snd _ _) (IsCastIso.refl _)).trans
    (isCast_tensorRightComp _ _ _).symm)

/-- (k10) at an identity box (`R = S`, as in `kappaCoreLower d d M (𝟙 A)`): `blockInterchange (𝟙 S) E'_S` is a cast (GM3). -/
theorem isCast_k10_id : IsCastIso (k10 dR dS (𝟙 R)) := by
  unfold k10
  exact (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (isCast_blockInterchange_id_fst _ _) (IsCastIso.refl _)).trans
    (isCast_tensorRightComp _ _ _).symm)

/-- (k13) with the left box an identity: `unitBlockMerge (𝟙 R ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')` is a cast (cubical at a cast 1-cell). -/
theorem isCast_k13_fst_id : IsCastIso (unitBlockMerge (𝟙 R ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) :=
  pswB_isCast_unitBlockMerge_castHom_fst (MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id _) (IsCastHom.id _)) _

/-- (k13) with the right box an identity. -/
theorem isCast_k13_snd_id : IsCastIso (unitBlockMerge (M ⊗ₘ 𝟙 dS.dual) (𝟙 R ⊗ₘ 𝟙 dR.dual)) :=
  pswB_isCast_unitBlockMerge_castHom_snd _ (MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id _) (IsCastHom.id _))

/-- `s2` of `sigmaLower` with the right box an identity: `b_{(M⊗1, 𝟙⊗𝟙)}⁻¹` is a cast (QS.2 at `𝟙 R ⊗ₘ 𝟙 S'`). -/
theorem isCast_s2_snd_id : IsCastIso (s2 dR dS M (𝟙 R)) := by
  unfold s2
  exact (pswB_isCast_braidNat_castHom_snd _ (MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id _) (IsCastHom.id _))).symm

/-- `s2` of `sigmaLower` with the left box an identity. -/
theorem isCast_s2_fst_id : IsCastIso (s2 dR dS (𝟙 R) M) := by
  unfold s2
  exact (pswB_isCast_braidNat_castHom_fst (MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id _) (IsCastHom.id _)) _).symm

end SameObject

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `Σ⁺_M` is a cast (`ρ_`, `ι⁻¹`, the five-fold splitting). -/
theorem isCast_sigmaPlus : IsCastIso (sigmaPlus d M) := by
  unfold sigmaPlus
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso
    ((IsCastIso.rightUnitor _).symm.trans ((IsCastIso.whiskerLeftIso _ (isCast_mapId _).symm).trans
      (IsCastIso.whiskerRightIso (isCast_tensorRightFivefold _ _ _ _ _ _) _))) _))) (by xqs_coh) ?_
  exact IsCastIso.refl _

/-- `Σ⁻_M` is a cast (`λ_`, `ι⁻¹`, the five-fold splitting). -/
theorem isCast_sigmaMinus : IsCastIso (sigmaMinus d M) := by
  unfold sigmaMinus
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso
    ((IsCastIso.leftUnitor _).symm.trans ((IsCastIso.whiskerRightIso (isCast_mapId _).symm _).trans
      (IsCastIso.whiskerLeftIso _ (isCast_tensorRightFivefold _ _ _ _ _ _)))) _)) (by xqs_coh) ?_
  exact IsCastIso.refl _

end Core

end ShadowDatum

end Cattrace
