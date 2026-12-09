import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.HeadTail
import Cattrace.Bicategory.Monoidal.SlotGenericCellsSuffix
import Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNaturalMirror
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Decompose

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of the right straightening core's reduction elaborate through the weak-class projections and
-- exceed the default heartbeats (whnf timeout at 200000, l. 438). Proof budget only; no statement changes.
set_option maxHeartbeats 4000000

/-!
# `lem_right_composite_core_reduction`, part (R2'): the decomposition at the composite slot

The hand tail `Ψ'⁰` of the right (`rcrTail`, `Reduction.SlotCells`) as a slot-generic composite on the closed SUFFIX-slot frames
of `SlotGenericCellsSuffix`: the tensored chain `rcrPsiChain` (blocks 1-7 of `rcrTail`, on the frame `slotFrameWR C*_2 W⁰'`), the
frame-conversion chain `rcrAssemChain` (from the tensored frame to G1's bare frame: `unitBlockMerge⁻¹`, `R_{(Z)}`; its inverse
`rcrConvChain` is blocks 0a-0b of `rcrTail`), `rcrFull = rcrConvChain ; rcrPsiChain` on the bare frame, `rcrTail_eq_full_app`; the
re-whiskering of `sigmaMirror`, `kappaMirror⁻¹`, `shadowTransportIso` without the slot factor `E'_R`; the compatibility
`rcr_assemChainG_compat` of the frame conversion with the assemblies; the value at `I` of the
braiding–unit law (`rcr_braidUnitRunitIso_hom`: `braidUnitRunitIso ; unitorsAgreeIso⁻¹ = u_I`, from the right cancellation defining
`braidUnitBetaIso`); the original reading `rcr_tailOrig` (`σ° ; κ°⁻¹ ; β` is `Ψ'⁰` at `C*_7` on the tensored frame); G1's assembly as
the frame conversion at `C*_7` (`rcr_slotAssemblyR_eq`); and `rcr_decompose`, the node's (R2'), by `slotGenericCellsR_decompose`.
PLAN.md §4, §7.21-22.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section AssemG
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The frame conversion from the tensored frame to the bare frame as a slot-generic chain** (generic): `(Z ⊗ K') ⊙ R_Y ≅
(U_X ⊗ K') ⊙ R_X ⊙ Z` by `unitBlockMerge Z K'`⁻¹ and `R_{(Z)}` (`unitBlockMergeSlotCellR` inverted, `runitNatCellR`, the
re-bracketings), after a fixed prefix `Pre`. Its component at `Z₁` is G1's `slotAssemblyR` without `Z₂` (`rcr_slotAssemblyR_eq`). -/
noncomputable def rcrAssemChainG {W X : B} (K' : W ⟶ unitObj B) (Pre : unitObj B ⟶ X ⊗ W) :
    SlotCellR (slotFrameWR K' Pre) ((SlotContextR.hole X).precompose (Pre ≫ ((𝟙 X ⊗ₘ K') ≫ runit X))) :=
  ((((unitBlockMergeSlotCellR K' X).invOfIso (fun Z => unitBlockMerge Z K') (fun _ => rfl)).postcompose
      runitSuffix).precompose Pre).comp <|
  (((SlotCellR.assoc (SlotContextR.tensorRightCtx (𝟙 (unitObj B)) X) (𝟙 X ⊗ₘ K') runitSuffix).invOfIso
      (fun _ => (α_ _ _ _).symm) (fun _ => rfl)).precompose Pre).comp <|
  (((runitNatCellR X).precompose (𝟙 X ⊗ₘ K')).precompose Pre).comp <|
  ((SlotCellR.preAssoc (SlotContextR.hole X) (𝟙 X ⊗ₘ K') (runit X)).precompose Pre).comp <|
  SlotCellR.preAssoc (SlotContextR.hole X) Pre ((𝟙 X ⊗ₘ K') ≫ runit X)

/-- The component of `rcrAssemChainG` at `Z` as an isomorphism. -/
noncomputable def rcrAssemIsoG {W X : B} (K' : W ⟶ unitObj B) (Pre : unitObj B ⟶ X ⊗ W) {Y : B} (Z : X ⟶ Y) :
    Pre ≫ ((Z ⊗ₘ K') ≫ runit Y) ≅ (Pre ≫ ((𝟙 X ⊗ₘ K') ≫ runit X)) ≫ Z :=
  whiskerLeftIso Pre (whiskerRightIso (unitBlockMerge Z K').symm (runit Y)) ≪≫
    whiskerLeftIso Pre (α_ _ _ _) ≪≫
    whiskerLeftIso Pre (whiskerLeftIso (𝟙 X ⊗ₘ K') (runitNat Z)) ≪≫
    whiskerLeftIso Pre (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm

theorem rcrAssemChainG_app {W X : B} (K' : W ⟶ unitObj B) (Pre : unitObj B ⟶ X ⊗ W) {Y : B} (Z : X ⟶ Y) :
    (rcrAssemChainG K' Pre).app Z = (rcrAssemIsoG K' Pre Z).hom := by
  dsimp only [rcrAssemChainG, rcrAssemIsoG, SlotCellR.comp, SlotCellR.precompose, SlotCellR.postcompose,
    SlotCellR.invOfIso, SlotCellR.preAssoc, SlotCellR.assoc, runitNatCellR, rightUnitCtxR, idCtxR, SlotCellR.ofStrongTrans]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  erw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The frame conversion from the bare frame to the tensored frame: the inverse of `rcrAssemChainG`. -/
noncomputable def rcrConvChainG {W X : B} (K' : W ⟶ unitObj B) (Pre : unitObj B ⟶ X ⊗ W) :
    SlotCellR ((SlotContextR.hole X).precompose (Pre ≫ ((𝟙 X ⊗ₘ K') ≫ runit X))) (slotFrameWR K' Pre) :=
  (rcrAssemChainG K' Pre).invOfIso (fun Z => rcrAssemIsoG K' Pre Z) (fun Z => rcrAssemChainG_app K' Pre Z)

/-- The compatibility of the frame conversion with the assemblies, at the components: `u'_{Z₁,Z₂} ; conv(Z₁ ⊙ Z₂) = (conv(Z₁) ▷ Z₂) ; a`
(`rcrAssemChainG.compat` read through `rcrAssemChainG_app`; the bare frame's assembly is the associator). -/
theorem rcr_assemChainG_compat {W X : B} (K' : W ⟶ unitObj B) (Pre : unitObj B ⟶ X ⊗ W) {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (slotAssemblyWR K' Pre Z₁ Z₂).hom ≫ (rcrAssemIsoG K' Pre (Z₁ ≫ Z₂)).hom =
      (rcrAssemIsoG K' Pre Z₁).hom ▷ Z₂ ≫ (α_ (Pre ≫ ((𝟙 X ⊗ₘ K') ≫ runit X)) Z₁ Z₂).hom := by
  have h := (rcrAssemChainG K' Pre).compat Z₁ Z₂
  simp only [rcrAssemChainG_app, SlotContextR.precompose, SlotContextR.hole, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom,
    whiskerLeft_id, Category.comp_id] at h
  exact h

end AssemG

section AssemG2
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- G1's assembly `slotAssemblyR` under the prefix `Pre` is the component of `rcrAssemChainG` at `Z₁`, whiskered by `Z₂`
(up to the associators). -/
theorem rcr_slotAssemblyR_eq {W X : B} (K' : W ⟶ unitObj B) (Pre : unitObj B ⟶ X ⊗ W) {Y : B} (Z₁ : X ⟶ unitObj B)
    (Z₂ : unitObj B ⟶ Y) (Λ' : Y ⟶ unitObj B) :
    Pre ◁ ((TwoDualizableData.slotAssemblyR K' Z₁ Z₂).hom ▷ Λ') =
      𝟙 (Pre ≫ ((Z₁ ⊗ₘ K') ≫ runit (unitObj B) ≫ Z₂) ≫ Λ') ⊗≫ ((rcrAssemIsoG K' Pre Z₁).hom ▷ Z₂) ▷ Λ' ⊗≫
        𝟙 (Pre ≫ (((𝟙 X ⊗ₘ K') ≫ runit X) ≫ Z₁ ≫ Z₂) ≫ Λ') := by
  simp only [TwoDualizableData.slotAssemblyR, rcrAssemIsoG, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight]
  generalize (unitBlockMerge Z₁ K').inv = u
  generalize (runitNat Z₁).hom = r
  bicategory

end AssemG2


end MonoidalBicategory


/-! ### The tail of `θ'2` re-whiskered: the library's cells without the slot factor `E'_R` -/

section Rewhisker

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]



variable {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- `σ°` is `rcrSigmaPre` on the prefix followed by `s4°` on the sinks. -/
theorem rcr_sigmaMirror_hom :
    (ShadowDatum.sigmaMirror dR dS M N).hom =
      𝟙 (ShadowDatum.necklaceMirror dR dS M N) ⊗≫
        (ShadowDatum.rcrSigmaPre dR dS M N).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
        ShadowDatum.rcrNecklacePre dS dR N M ◁ (ShadowDatum.s4Mirror dR dS).hom ⊗≫
        𝟙 (ShadowDatum.necklaceMirror dS dR N M) := by
  simp only [ShadowDatum.sigmaMirror, ShadowDatum.rcrSigmaPre, TwoDualizableData.lcr_isoComp_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  generalize (ShadowDatum.s1Mirror dR dS).hom = a1
  generalize (ShadowDatum.s2Mirror dR dS M N).hom = a2
  generalize (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom = a3
  generalize (ShadowDatum.s4Mirror dR dS).hom = a4
  bicategory

/-- `κ°` is the chain of its tails (`kappaMirror_eq_tail`), the `eqToIso` being the identity. -/
theorem rcr_kappaMirror_hom :
    (ShadowDatum.kappaMirror dR dS M N).hom = (ShadowDatum.kappaMirrorTail_1 dR dS M N).hom := by
  rw [ShadowDatum.kappaMirror_eq_tail]
  simp only [bicategoricalIsoComp, Iso.trans_hom, eqToIso.hom]
  erw [show eqToHom (ShadowDatum.mirrorShadowFunctor_obj dR (M ≫ (dS.T ≫ N))) = 𝟙 _ from rfl, Category.id_comp]
  bicategory

set_option maxHeartbeats 1600000 in
/-- `κ°⁻¹` is `(k20°)⁻¹`, `(k19°)⁻¹`, `(k18°)⁻¹` at the slot followed by `rcrKappaPre⁻¹` on the prefix. -/
theorem rcr_kappaMirrorTail_1_inv :
    (ShadowDatum.kappaMirrorTail_1 dR dS M N).inv =
      𝟙 (ShadowDatum.necklaceMirror dR dS M N) ⊗≫
        ShadowDatum.rcrNecklacePre dR dS M N ◁ ((dS.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.inv) ⊗≫
        ShadowDatum.rcrNecklacePre dR dS M N ◁ ((blockUnitMerge dS.ev dR.ev).inv ▷ lunit (unitObj B)) ⊗≫
        ShadowDatum.rcrNecklacePre dR dS M N ◁ ((dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (ShadowDatum.k18Mirror dR).inv) ⊗≫
        (ShadowDatum.rcrKappaPre dR dS M N).inv ▷ dR.ev ⊗≫
        𝟙 (dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≫ braid dR.dual R ≫ dR.ev) := by
  simp only [ShadowDatum.kappaMirrorTail_1, ShadowDatum.kappaMirrorTail_2, ShadowDatum.kappaMirrorTail_3, ShadowDatum.kappaMirrorTail_4, ShadowDatum.kappaMirrorTail_5, ShadowDatum.kappaMirrorTail_6, ShadowDatum.kappaMirrorTail_7, ShadowDatum.kappaMirrorTail_8, ShadowDatum.kappaMirrorTail_9, ShadowDatum.kappaMirrorTail_10, ShadowDatum.kappaMirrorTail_11, ShadowDatum.kappaMirrorTail_12, ShadowDatum.kappaMirrorTail_13, ShadowDatum.kappaMirrorTail_14, ShadowDatum.kappaMirrorTail_15, ShadowDatum.kappaMirrorTail_16, ShadowDatum.kappaMirrorTail_17, ShadowDatum.kappaMirrorTail_18, ShadowDatum.kappaMirrorTail_19, ShadowDatum.kappaMirrorTail_20, ShadowDatum.rcrKappaPre, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
    Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, 
    
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
  generalize (ShadowDatum.k1Mirror dR dS M N).inv = c1
  generalize (ShadowDatum.k2Mirror dR M).inv = c2
  generalize (ShadowDatum.k3Mirror dR dS M).inv = c3
  generalize (runitInvTensor dR.dual R).inv = c4
  generalize (ShadowDatum.k5Mirror dR).inv = c5
  generalize (ShadowDatum.k6Mirror dR dS).inv = c6
  generalize (blockUnitMerge dR.coev dS.coev).inv = c7
  generalize (ShadowDatum.k8Mirror dR dS M).inv = c8
  generalize (ShadowDatum.k9Mirror dR N).inv = c9
  generalize (ShadowDatum.k10Mirror dR dS N).inv = c10
  generalize (ShadowDatum.k11Mirror dR dS N).inv = c11
  generalize (ShadowDatum.k12Mirror dR dS N).inv = c12
  generalize (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).inv = c13
  generalize (ShadowDatum.k14Mirror dR dS).inv = c14
  generalize (pentagonInvPairMirror S dS.dual R dR.dual).inv = c15
  generalize (ShadowDatum.k16Mirror dR dS).inv = c16
  generalize (leftTwoUnitorAssocInv R dR.dual).inv = c17
  generalize (ShadowDatum.k18Mirror dR).inv = c18
  generalize (unitorsAgreeIso (B := B)).inv = c20
  generalize (blockUnitMerge dS.ev dR.ev).inv = c19
  bicategory

/-- The transport `β` is `rcrBetaPre` on the prefix. -/
theorem rcr_shadowTransportIso_hom (f : R ⟶ R) :
    (ShadowDatum.shadowTransportIso dR f).hom =
      𝟙 (dR.coev ≫ ((𝟙 dR.dual ⊗ₘ f) ≫ (braid dR.dual R ≫ dR.ev))) ⊗≫ (ShadowDatum.rcrBetaPre dR f).hom ▷ dR.ev ⊗≫
        𝟙 (dR.coev ≫ (braid dR.dual R ≫ ((f ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))) := by
  rw [ShadowDatum.shadowTransportIso_hom]
  simp only [ShadowDatum.rcrBetaPre, whiskerLeftIso_hom]
  generalize (braidNat (𝟙 dR.dual) f).hom = b
  bicategory

/-- (U2') The value at `I` of the braiding–unit law: `s4°`'s `braidUnitRunitIso` followed by `(k20°)⁻¹ = unitorsAgreeIso⁻¹` is
`u_I = braidUnitU I` (the right cancellation defining `braidUnitBetaIso`, `whiskerRight_rightCancel`, and the left triangle
identity of the adjoint equivalence `R_I`). -/
theorem rcr_braidUnitRunitIso_hom :
    (braidUnitRunitIso (B := B)).hom ≫ unitorsAgreeIso.inv = braidUnitU (unitObj B) := by
  have h : braidUnitBeta (B := B) ▷ runit (unitObj B) = braidUnitThetaIso.hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B))
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)) ((runitEquiv B).app (unitObj B)).left_triangle_hom
      braidUnitThetaIso.hom
  simp only [braidUnitRunitIso, Iso.trans_hom, whiskerRightIso_hom]
  erw [h]
  simp [braidUnitThetaIso]

end Rewhisker

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (N P : A ⟶ A)

/-- The tensored frame of the right tail: `W⁰' ⊙ (Z ⊗ C*_2) ⊙ R_Y` (`slotFrameWR C*_2 W⁰'`). -/
abbrev rcrFrameT : TopContextR (A ⊗ d.upperShadowDatum.dual) (unitObj B) :=
  slotFrameWR d.upperShadowDatum.ev (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P)

/-- G1's bare frame of the right tail: `W⁰' ⊙ ((U_X ⊗ C*_2) ⊙ R_X) ⊙ Z`. -/
abbrev rcrFrameB : TopContextR (A ⊗ d.upperShadowDatum.dual) (unitObj B) :=
  (SlotContextR.hole (A ⊗ d.upperShadowDatum.dual)).precompose
    (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ≫
      ((𝟙 (A ⊗ d.upperShadowDatum.dual) ⊗ₘ d.upperShadowDatum.ev) ≫ runit (A ⊗ d.upperShadowDatum.dual)))

/-- The target frame `𝔙'(Z) = Q'' ⊙ Z` with `Q'' = E*_8 ⊙ b' ⊙ X_{P ⊙ T' ⊙ N}` (`slotFrameVR`). -/
abbrev rcrFrameV : TopContextR (A ⊗ d.upperShadowDatum.dual) (unitObj B) :=
  slotFrameVR (d.upperShadowDatum.coev ≫ (braid d.upperShadowDatum.dual A ≫
    ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual)))

/-- **The hand tail on the tensored frame as a slot-generic chain** (blocks 1-7 of `rcrTail`): phase A' on the prefix (`const`),
`b_{(C*_2,Z)}⁻¹` (`braidSlotCellR` inverted), the braiding–unit law `u_Y` (`ofModification` with `braidUnitU_naturality`),
`(k19°)⁻¹` (`blockUnitMergeSlotCellR` inverted), `L_{(Z)}` (`lunitNatCellR`), `(k17°)⁻¹ … (k1°)⁻¹` and `β` on the prefix (`const`),
with the re-bracketings `preAssoc`, `assoc`, `postAssoc`. -/
noncomputable def rcrPsiChain : SlotCellR (rcrFrameT d N P) (rcrFrameV d N P) :=
  (SlotCellR.const ((SlotContextR.tensorRightCtx d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual)).postcompose runitSuffix)
      (ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P).hom).comp <|
  ((SlotCellR.preAssoc ((SlotContextR.tensorRightCtx d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual)).postcompose runitSuffix)
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)
      (braid (A ⊗ d.upperShadowDatum.dual) (A ⊗ d.upperShadowDatum.dual))).invOfIso
      (fun _ => (α_ _ _ _).symm) (fun _ => rfl)).comp <|
  ((SlotCellR.assoc (SlotContextR.tensorRightCtx d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual))
      (braid (A ⊗ d.upperShadowDatum.dual) (A ⊗ d.upperShadowDatum.dual)) runitSuffix).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  ((((braidSlotCellR d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual)).invOfIso
      (fun Z => braidNat d.upperShadowDatum.ev Z) (fun _ => rfl)).postcompose runitSuffix).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  ((SlotCellR.postAssoc (SlotContextR.tensorLeftCtx d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual))
      (braidLeftPrefix (unitObj B)) runitSuffix).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  ((SlotCellR.ofModification (SlotSuffix.comp (braidLeftPrefix (unitObj B)) runitSuffix) lunitSuffix (fun Y => braidUnitU Y)
      (fun f => braidUnitU_naturality f)
      (SlotContextR.tensorLeftCtx d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual))).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  ((((blockUnitMergeSlotCellR d.upperShadowDatum.ev (A ⊗ d.upperShadowDatum.dual)).invOfIso
      (fun Z => blockUnitMerge d.upperShadowDatum.ev Z) (fun _ => rfl)).postcompose lunitSuffix).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  (((SlotCellR.assoc (SlotContextR.tensorLeftCtx (𝟙 (unitObj B)) (A ⊗ d.upperShadowDatum.dual))
      (d.upperShadowDatum.ev ⊗ₘ 𝟙 (A ⊗ d.upperShadowDatum.dual)) lunitSuffix).invOfIso
      (fun _ => (α_ _ _ _).symm) (fun _ => rfl)).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  (((lunitNatCellR (A ⊗ d.upperShadowDatum.dual)).precompose
      (d.upperShadowDatum.ev ⊗ₘ 𝟙 (A ⊗ d.upperShadowDatum.dual))).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  ((SlotCellR.preAssoc (SlotContextR.hole (A ⊗ d.upperShadowDatum.dual))
      (d.upperShadowDatum.ev ⊗ₘ 𝟙 (A ⊗ d.upperShadowDatum.dual)) (lunit (A ⊗ d.upperShadowDatum.dual))).precompose
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)).comp <|
  (SlotCellR.preAssoc (SlotContextR.hole (A ⊗ d.upperShadowDatum.dual))
      (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N)
      ((d.upperShadowDatum.ev ⊗ₘ 𝟙 (A ⊗ d.upperShadowDatum.dual)) ≫ lunit (A ⊗ d.upperShadowDatum.dual))).comp <|
  (SlotCellR.const (SlotContextR.hole (A ⊗ d.upperShadowDatum.dual))
      (ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N).inv).comp <|
  SlotCellR.const (SlotContextR.hole (A ⊗ d.upperShadowDatum.dual))
      (ShadowDatum.rcrBetaPre d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom

/-- The frame conversion at the right necklace: `rcrAssemChainG` at `K' = C*_2`, `Pre = W⁰'`. -/
noncomputable abbrev rcrAssemChain : SlotCellR (rcrFrameT d N P) (rcrFrameB d N P) :=
  rcrAssemChainG d.upperShadowDatum.ev (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P)

/-- The frame conversion from G1's bare frame to the tensored frame (blocks 0a-0b of `rcrTail`). -/
noncomputable abbrev rcrConvChain : SlotCellR (rcrFrameB d N P) (rcrFrameT d N P) :=
  rcrConvChainG d.upperShadowDatum.ev (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P)

/-- The whole hand tail on G1's bare frame as a slot-generic chain: the frame conversion, then `rcrPsiChain`. -/
noncomputable def rcrFull : SlotCellR (rcrFrameB d N P) (rcrFrameV d N P) :=
  (rcrConvChain d N P).comp (rcrPsiChain d N P)

/-- The component of the suffix `R` is `runit` (by definition). -/
theorem rcr_runitEquiv_app (Y : B) : (runitEquiv B).hom.app Y = runit Y := rfl

/-- The component of the suffix `L` is `lunit` (by definition). -/
theorem rcr_lunitEquiv_app (Y : B) : (lunitEquiv B).hom.app Y = lunit Y := rfl

/-- **The hand tail is the slot-generic chain `rcrFull` on G1's bare frame**: `rcrTail Z Λ' = (rcrFull.app Z) ▷ Λ'` up to the
bracketing glue (the chain's associator cells against the `⊗≫` glue of `rcrTail`; the suffix components `R_Y`, `L_Y` folded back to
`runit`/`lunit`). -/
theorem rcrTail_eq_full_app {Y' : B} (Z : A ⊗ d.upperShadowDatum.dual ⟶ Y') (Λ' : Y' ⟶ unitObj B) :
    rcrTail d N P Z Λ' =
      𝟙 (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ≫
          ((𝟙 (A ⊗ d.upperShadowDatum.dual) ⊗ₘ d.upperShadowDatum.ev) ≫ runit (A ⊗ d.upperShadowDatum.dual)) ≫ Z ≫ Λ') ⊗≫
        (rcrFull d N P).app Z ▷ Λ' ⊗≫
        𝟙 (d.upperShadowDatum.coev ≫ braid d.upperShadowDatum.dual A ≫
          ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual) ≫ Z ≫ Λ') := by
  simp only [rcrFull, rcrConvChain, rcrConvChainG, rcrPsiChain, SlotCellR.comp_app, SlotCellR.invOfIso_app,
    SlotCellR.const_app, SlotCellR.precompose_app, SlotCellR.postcompose_app, SlotCellR.preAssoc_app, SlotCellR.assoc_app,
    SlotCellR.postAssoc_app, SlotCellR.ofModification_app, lunitNatCellR_app]
  dsimp only [rcrTail, rcrAssemIsoG, SlotCellR.comp, SlotCellR.invOfIso, SlotCellR.const, SlotCellR.precompose,
    SlotCellR.postcompose, SlotCellR.preAssoc, SlotCellR.assoc, SlotCellR.postAssoc, SlotCellR.ofModification,
    SlotContextR.precompose, SlotContextR.postcompose, SlotContextR.tensorRightCtx,
    SlotContextR.tensorLeftCtx, SlotContextR.hole, runitSuffix, lunitSuffix, SlotPrefix.ofStrongTrans, braidLeftPrefix,
    SlotSuffix.comp, braidUnitU, bicategoricalComp]
  simp only [rcr_runitEquiv_app, rcr_lunitEquiv_app, Iso.trans_inv, Iso.symm_inv, 
    whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight,
    Category.id_comp, Category.comp_id, Category.assoc]
  generalize (runitNat Z).inv = c1
  generalize (unitBlockMerge Z d.upperShadowDatum.ev).hom = c2
  generalize (ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P).hom = c3
  generalize (braidNat d.upperShadowDatum.ev Z).inv = c4
  change braid (A ⊗ d.upperShadowDatum.dual) (A ⊗ d.upperShadowDatum.dual) ≫ (Z ⊗ₘ d.upperShadowDatum.ev) ⟶
    (d.upperShadowDatum.ev ⊗ₘ Z) ≫ braid (unitObj B) Y' at c4
  generalize (braidUnitUIso Y').hom = c5
  generalize (blockUnitMerge d.upperShadowDatum.ev Z).inv = c6
  generalize (lunitNat Z).hom = c7
  generalize (ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N).inv = c8
  generalize (ShadowDatum.rcrBetaPre d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom = c9
  bicategory

/-- (iii) **The original reading**: `θ2`'s tail `σ° ; κ°(P, N)⁻¹ ; β` is `Ψ'⁰` at the slot content `C*_7 = E'_R` on the tensored frame
(`rcrPsiChain.app E'_R`), up to the bracketing glue: the three re-whiskering lemmas, and (U2') `braidUnitRunitIso ; unitorsAgreeIso⁻¹ =
u_I` joining `s4°`'s last cell to `(k20°)⁻¹` as the chain's `braidUnitU I`. -/
theorem rcr_tailOrig :
    (ShadowDatum.sigmaMirror d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum P N).inv ≫
        (ShadowDatum.shadowTransportIso d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom =
      𝟙 (ShadowDatum.necklaceMirror d.upperShadowDatum d.upperShadowDatum N P) ⊗≫
        (rcrPsiChain d N P).app d.upperShadowDatum.ev ⊗≫
        𝟙 (d.upperShadowDatum.coev ≫ (braid d.upperShadowDatum.dual A ≫
          (((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual) ≫ d.upperShadowDatum.ev))) := by
  have hκ : (ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum P N).inv =
      (ShadowDatum.kappaMirrorTail_1 d.upperShadowDatum d.upperShadowDatum P N).inv :=
    congrArg Iso.inv (Iso.ext (rcr_kappaMirror_hom d.upperShadowDatum d.upperShadowDatum P N))
  rw [rcr_sigmaMirror_hom, hκ, rcr_kappaMirrorTail_1_inv, rcr_shadowTransportIso_hom]
  simp only [rcrPsiChain, SlotCellR.comp_app, 
    SlotCellR.const_app, SlotCellR.precompose_app, SlotCellR.postcompose_app, SlotCellR.preAssoc_app, SlotCellR.assoc_app,
    SlotCellR.postAssoc_app, SlotCellR.ofModification_app, lunitNatCellR_app]
  dsimp only [SlotCellR.comp, SlotCellR.invOfIso, SlotCellR.const, SlotCellR.precompose,
    SlotCellR.postcompose, SlotCellR.preAssoc, SlotCellR.assoc, SlotCellR.postAssoc, SlotCellR.ofModification,
    SlotContextR.precompose, SlotContextR.postcompose, SlotContextR.tensorRightCtx,
    SlotContextR.tensorLeftCtx, SlotContextR.hole, runitSuffix, lunitSuffix, SlotPrefix.ofStrongTrans, braidLeftPrefix,
    SlotSuffix.comp, bicategoricalComp, ShadowDatum.s4Mirror, ShadowDatum.k18Mirror]
  rw [← rcr_braidUnitRunitIso_hom]
  simp only [rcr_runitEquiv_app, rcr_lunitEquiv_app, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, 
    Category.id_comp, Category.comp_id, Category.assoc]
  generalize (ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P).hom = c3
  generalize (braidNat d.upperShadowDatum.ev d.upperShadowDatum.ev).inv = c4
  change braid (A ⊗ d.upperShadowDatum.dual) (A ⊗ d.upperShadowDatum.dual) ≫ (d.upperShadowDatum.ev ⊗ₘ d.upperShadowDatum.ev) ⟶
    (d.upperShadowDatum.ev ⊗ₘ d.upperShadowDatum.ev) ≫ braid (unitObj B) (unitObj B) at c4
  generalize (braidUnitRunitIso (B := B)).hom = c5
  generalize (unitorsAgreeIso (B := B)).inv = c5'
  generalize (blockUnitMerge d.upperShadowDatum.ev d.upperShadowDatum.ev).inv = c6
  change d.upperShadowDatum.ev ⊗ₘ d.upperShadowDatum.ev ⟶ (d.upperShadowDatum.ev ⊗ₘ 𝟙 (A ⊗ d.upperShadowDatum.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.upperShadowDatum.ev) at c6
  generalize (lunitNat d.upperShadowDatum.ev).hom = c7
  change (𝟙 (unitObj B) ⊗ₘ d.upperShadowDatum.ev) ≫ lunit (unitObj B) ⟶ lunit (A ⊗ d.upperShadowDatum.dual) ≫ d.upperShadowDatum.ev at c7
  generalize (ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N).inv = c8
  generalize (ShadowDatum.rcrBetaPre d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom = c9
  bicategory


/-- `Ψ'⁰` on the tensored frame as a closed slot-generic composite (`slotGenericCellsR_decompose`'s input). -/
noncomputable def rcrPsiT : slotGenericCompositeR d.upperShadowDatum.ev
    (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P)
    (d.upperShadowDatum.coev ≫ (braid d.upperShadowDatum.dual A ≫
      ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual))) :=
  ClosedSlotCellR.ofSlotCell (rcrPsiChain d N P)

variable (M : A ⟶ A)

/-! The words of the decomposition in the atoms of `d` (the `dsimp` normal form of the `d.upperShadowDatum` words). -/
local notation "W0" => runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫
          cyclicShiftMirror A d.dual A d.dual
local notation "Λ" => (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)
local notation "Pre'" => d.evDual ≫ (braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual))
local notation "VF" => d.evDual ≫ braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual ≫ d.coev) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)
local notation "tR" => (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)
local notation "ins" => (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)
local notation "hT" => runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫
          cyclicShiftMirror A d.dual A d.dual ≫ (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)

/-- (R2') **The decomposition at the composite slot**: `pre⁰' ; Ψ'⁰_{Z₀', Pi'} = (κ' ▷ ⟨M⟩) ; (⟨M⟩ opened) ; glue ; Ψ'^{(2)}_{C*_7} ; glue`
(`slotGenericCellsR_decompose` at `Z₁ = C*_7`, `Z₂ = C_1`, `Λ' = Pi'`, through `rcrTail_eq_full_app`, `rcr_slotAssemblyR_eq` and the
compatibility `rcr_assemChainG_compat` of the frame conversion, which turns G1's assembly `u'` into the tensored assembly followed by
the conversion at `Z₀'`; the glue is `pre0R`'s own). Proof route: the words of `d.upperShadowDatum` and of `d` are made one by `dsimp`
(`upperShadowDatum_coev/ev/dual`, the necklace prefix unfolded), the cells at the slot are generalized, and the equation is the
coherence of the bracketing glue around `hdec` (`bicategory` twice, `hdec` in between). -/
theorem rcr_decompose :
    pre0R d M N P ≫ rcrTail d N P (d.coevDual ≫ d.coev) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) =
      ((kappaHeadR d N P).hom ▷ d.sh.obj M) ≫
        ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫
          cyclicShiftMirror A d.dual A d.dual ≫ (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)) ◁ (pentRSOpen d M N P).hom) ≫
        (⊗𝟙 : (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫
            cyclicShiftMirror A d.dual A d.dual ≫ (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)) ≫
            (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≅
          (openW0R d N P ≫ ((d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B))) ≫
            d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).hom ≫
        slotOriginalReadingR (rcrPsiT d N P) d.coevDual d.coev ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≫
        (⊗𝟙 : ((d.evDual ≫ (braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual))) ≫ (d.coevDual ≫ d.coev)) ≫
            ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≅
          d.evDual ≫ braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual ≫ d.coev) ≫
            ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).hom := by
  have hdec := slotGenericCellsR_decompose (rcrPsiT d N P) d.coevDual d.coev ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))
  have hu := rcr_assemChainG_compat d.upperShadowDatum.ev (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P)
    d.coevDual d.coev
  rw [rcrTail_eq_full_app]
  simp only [pre0R, bicategoricalComp]
  rw [rcr_slotAssemblyR_eq]
  simp only [rcrFull, SlotCellR.comp_app, rcrConvChain, rcrConvChainG, SlotCellR.invOfIso_app, slotOriginalReadingR, rcrPsiT,
    bicategoricalComp]
  dsimp only [rcrPsiT, ClosedSlotCellR.ofSlotCell, slotOriginalReadingR] at hdec ⊢
  generalize (rcrPsiChain d N P).app d.coevDual = ψ1 at hdec ⊢
  generalize (rcrPsiChain d N P).app (d.coevDual ≫ d.coev) = ψ12 at hdec ⊢
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, 
    
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, comp_whiskerRight, whiskerLeft_comp] at hdec hu ⊢
  dsimp only [ShadowDatum.rcrNecklacePre, openW0R, openFrameR, upperShadowDatum_coev, upperShadowDatum_ev,
    upperShadowDatum_dual] at hdec hu ψ1 ψ12 ⊢
  simp only [Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight] at hdec hu ⊢
  generalize (kappaHeadR d N P).hom = κ
  generalize (pentRSOpen d M N P).hom = s
  generalize rcrAssemIsoG d.coevDual (W0) d.coevDual = e1 at hu ⊢
  generalize rcrAssemIsoG d.coevDual (W0) (d.coevDual ≫ d.coev) = e12 at hu ⊢
  generalize slotAssemblyWR d.coevDual (W0) d.coevDual d.coev = u at hu hdec ⊢
  have hu' : u.hom = e1.hom ▷ d.coev ≫ (α_ (W0 ≫ ins) d.coevDual d.coev).hom ≫ e12.inv := by
    rw [← Category.assoc, ← hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hu'] at hdec
  refine Eq.trans (b := κ ▷ d.sh.obj M ≫ (hT) ◁ s ⊗≫
        ((α_ (W0 ≫ tR) d.coev (Λ)).inv ≫
          (e1.hom ▷ d.coev ≫ (α_ (W0 ≫ ins) d.coevDual d.coev).hom ≫ e12.inv) ▷ (Λ) ≫ ψ12 ▷ (Λ)) ⊗≫
        𝟙 (VF)) ?_ (Eq.trans (b := κ ▷ d.sh.obj M ≫ (hT) ◁ s ⊗≫
        (ψ1 ▷ (d.coev ≫ Λ) ≫ (α_ (Pre' ≫ d.coevDual) d.coev (Λ)).inv ≫ (α_ (Pre') d.coevDual d.coev).hom ▷ (Λ)) ⊗≫
        𝟙 (VF)) ?_ ?_)
  · bicategory
  · rw [hdec]
  · bicategory

end TwoDualizableData

end Cattrace
