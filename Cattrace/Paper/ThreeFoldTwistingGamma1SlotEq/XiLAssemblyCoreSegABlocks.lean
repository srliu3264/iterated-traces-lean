import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAZ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASrc
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABox
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAStubs
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `XiLAssemblyCoreSegABlocks`: the two block squares of SEG-A`

G3 left holder of `gamma1Slot_xi`, 2026-10-30 (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABlocks`; prefix `xlc_`;
the two block squares of SEG-A, PROVED: `xlc_segA_srcBlock` by T1OPEN's `xlc_segA_srcBlockP_of` (`…XiLAssemblyCoreSegASrc`) and `xlc_segA_boxBlock` by
K5B_T35's `xlc_segA_boxBlockP_of` (`…XiLAssemblyCoreSegABox`), both cast computations (`IsCastIso.ext`) whose remaining hypotheses are the `rebr` casts
(`rebr_isCast`, EvalIsCast) and the transport casts of `…XiLAssemblyCoreSegAStubs` (`xlcs_transport_isCast_srcIns/boxIns/jaux19/jaux20`, named sorries
until `Word.transport_isCast` lands); the docstrings keep the cast proofs. No `sorry` here. Part of
`lem_gamma1_slot_xi` (the left Ξ core, SEG-A): `xlc_segA` (CoreSegA) is the ladder of the twelve regrouping-naturality squares
(`XiLAssemblyCoreSegASquares1/2`) over these two block squares; the shared definitions (`xlc_segA_Z0/Zmid`, the regroupings `xlc_segA_rho_k`)
are in `XiLAssemblyCoreSegAZ`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **SEG-A, the source passage** (one `sorry`; part of `lem_gamma1_slot_xi` — the left Ξ core, module CoreSegA; source: G4's bridge of word 35,
`BridgeA35`/`BricksA` (`g1eACarry35Step4–7`, `g1eASrcAcross4/5` = `srcAcrossRest`), and the transport form of the carry, `XiLAssemblyCoreCarry`
(`xlc_srcThrough`)). STATEMENT: G4's four steps carrying `E*_8` through the braid block of `g1eACarry35Word3` — past `β3` (`tlComp₂₂ A (srcBottomPast
d.evDual β3)`, depth 9), across `β4` (`g1eASrcAcross4`, depth 8), past `β2` (depth 7), across `β1` (`g1eASrcAcross5`, depth 6) — then the regrouping of
the carried block (`xlc_regZ (xlc_segA_Zmid d)`, depth 7) equal the regrouping of the start block (`xlc_regZ (xlc_segA_Z0 d)`, depth 6) then
`whiskerLeftIso⁶ ((α_ …).symm ≪≫ whiskerRightIso (xlc_srcThrough d (xL_A1W0 d)) _ ≪≫ α_ …)`.
PROOF (complete; the quasistrict fields, R0). Both sides are isomorphisms between the same two 1-cells and both are CASTS, hence equal by
`IsCastIso.ext`. Casts compose, whisker and conjugate by `α_` (`IsCastIso.trans/.whiskerLeftIso/.whiskerRightIso/.associator/.symm`), so it is enough
to list the atoms. LEFT: (a) steps 4 and 6, `tlComp₂₂ A (srcBottomPast d.evDual E)` with `E = β3`, `β2` a letter of the coherence word
`gamma1SlotPiJWord d`: `tlComp₂₂ X h = tensorLeftComp ≪≫ tlWhisk X h ≪≫ tensorLeftComp⁻¹` (rows `isCast_tensorLeftComp`, `isCast_tlWhisk`), and
`srcBottomPast S E = Iso.refl ≪⊗≫ wr (lunitInvNaturality E) _ ≪⊗≫ wl _ (wr (blockInterchange S E) _) ≪⊗≫ wl _ (wl _ (wr (tensorIdLeft _ _ E).symm _ ≪≫
assocNat (𝟙 _) (𝟙 _) E)) ≪⊗≫ Iso.refl` (NecklaceMoves): rows `xqs_isCast_lunitInvNaturality`, `isCast_tensorIdLeft`, `isCast_assocNat`, the `≪⊗≫`
coherence isos (`IsCastIso.bicategoricalIsoComp` with `IsCastIso.coherence_refl/_whiskerLeft/_whiskerRight/.associator`), and the interchanger
`blockInterchange S u.eval` with the WORD in the SECOND argument (QS.3 for the braid letters + the cubical laws for the structural ones; the kit has
the first-argument form `isCast_blockInterchange_eval` (XiRebrConjCastIc) and the letter rows `isCast_blockInterchange_braid_snd/_id_snd/_eqToHom_snd`;
the second-argument word form is the D2 hand's row in progress). (b) steps 5 and 7, the bricks `srcAcrossRest d R` (SlotUnitForms): the source
inserted inside the crossing's bundle carried across it — `braidNat` at the inserted source (`isCast_braidNat_braid_snd`, or
`braidNat_eq_interchanger` + `isCast_interchanger_braid_*`, QuasistrictInterchanger) between associators and `srcNest`/`srcNestInv` (tensorator casts:
`isCast_tensorLeftComp₃`, `isCast_assocNat`), under `≪⊗≫`. (c) the regroupings: `α_`, `gamma1SlotPiJ_eq d` (the four crossings' composite is the
word's `eval` by definition: `Iso.refl`-like, a cast), `rebr` (`rebr_isCast`, EvalIsCast) for both `xlc_segA_Z0` and `xlc_segA_Zmid`. RIGHT:
`xlc_srcThrough d w = wl _ (xlc_srcConvT d).symm ≪≫ α⁻¹ ≪≫ wr (Word.transport (xL_srcIns d) w).symm _ ≪≫ α ≪≫ wr (xlc_srcConvS d).symm _ ≪≫ α`:
(d) `IsCastIso (Word.transport f w)` — the one-hole transport (G2's `TransportCast`, in progress: by induction on `w`, each letter's transport is the
`braidNat`/`assocNat`/unitor naturality at the inserted 1-cell, a cast); (e) the conversions: `xlc_srcConvT d = wr ((tensorFun B).map₂Iso (Iso.prod
(Iso.refl _) (xlc_idR7 d))) _ ≪≫ xlc_nestSrc A d.evDual (xlc_R7 d)` — rows `IsCastIso.tensor_map₂_prod`, `Obj.homIdIso` (the hom of an object word at
an insertion: `mapId`/unitors, `isCast_mapId` + Strict), `xlc_nestSrc` = `tensorRightComp⁻¹ ≪⊗≫ wl (wr (assocNat …) _) ≪⊗≫ wr (lunitInvTensorIso …).symm _
≪⊗≫ tensorLeftComp₃` (rows `isCast_tensorRightComp`, `isCast_assocNat`, `xqs_isCast_lunitInvTensor`, `isCast_tensorLeftComp₃`); `xlc_srcConvS d` =
`tlComp₃₁` (cast of a cast) of `xlc_unnestSrc ≪≫ map₂Iso (refl ×ₘ (xlc_idR3 d).symm)` with `xlc_unnestSrc` = `tlComp₁₃`, `tlComp₂₁ (assocUnit …).symm ≪≫
mapId`, `assocInvNat`, `runitInvTensorIso⁻¹`, `tensorRightComp` (rows `isCast_tlComp₁₂`-type, `isCast_assocUnit`, `isCast_mapId`, `isCast_assocInvNat`,
`xqs_isCast_runitInvOfTensor`, `isCast_tensorRightComp`). WEAK-SETTING ALTERNATIVE (no field): `Word.transport`'s `comp` clause pastes the four
letters' transports; a hole-free letter's transport is the EV cell (`xcLS1_t_*_eq_rebr`, HoleFree), `β4^Z`/`β1^Z`'s is `braidNat` at the source =
`srcAcrossRest` after `srcNest` (the conversions); the regroupings cancel by `rebr_trans`/`rebr_eq_cell`. -/
theorem xlc_segA_srcBlock (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step4 d M N P ≪≫ g1eACarry35Step5 d M N P ≪≫ g1eACarry35Step6 d M N P ≪≫ g1eACarry35Step7 d M N P ≪≫ xlc_segA_rho7 d M N P =
      xlc_segA_rho3 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xlc_srcThrough d (xL_A1W0 d)) _ ≪≫ α_ _ _ _)))))) :=
  xlc_segA_srcBlockP_of d M N P (rebr_isCast _ _ _) (rebr_isCast _ _ _) (xlcs_transport_isCast_srcIns d)

set_option maxHeartbeats 4000000 in
/-- **SEG-A, the box passage and the end** (one `sorry`; part of `lem_gamma1_slot_xi` — the left Ξ core, module CoreSegA; source: γ₁'s Jumps
38–41, `ThreeFoldTwistingGamma1.Jumps3` (`gamma1JStep38–41`, `gamma1JAux19/20`), the frame regrouping `xiRSigmaA` (SlotREq.XiSigma), `xlc_segJ`
(CoreDefs) and the transport form `xlc_boxThrough` (CoreCarry)). STATEMENT: γ₁'s four steps carrying `P` through the carried block of
`gamma1JWord37` — past `β3` (`tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P β3))`, depth 10), across `β4` (the transport cell `gamma1JAux19`,
depth 9), past `β2` (depth 8), across `β1` (`gamma1JAux20`, depth 7) — then `σ_A⁻¹ = (xiRSigmaA … tenWordJ rfl).symm` (the block regrouped at
`tenWordJ`: three `α_` and `(rebr tenWordJ gamma1PiJWord)⁻¹`) and `xlc_segJ = xra_frameIso (rebr tenWordJ xlc_WA)`, equal the regrouping of the carried
block (`xlc_regZ (xlc_segA_Zmid d)`, depth 7) then `whiskerLeftIso⁷ ((α_ …).symm ≪≫ whiskerRightIso (xlc_boxThrough d P (xL_A1W0 d)) _ ≪≫ α_ …)`,
whose end `xra_frameOf (xlc_lift d (xL_A1W0 d))` is `xiRWordA (xlc_WA d)` definitionally (the fill/subst identification).
PROOF (complete; the quasistrict fields, R0). Both sides are casts between the same 1-cells: `IsCastIso.ext`. LEFT atoms: (a) `blockInterchange P E`
with `E = β3`, `β2` a letter of the coherence word: the second-argument word interchanger (D2's row; letter rows `isCast_blockInterchange_braid_snd`
etc.), under `tlComp₂₂` (`isCast_tensorLeftComp`, `isCast_tlWhisk`); (b) `gamma1JAux19/20`, the bookkeeping transports of `P` across `β4`, `β1`
(`Word.transport`-shaped: the box moved through the letters of the crossing's word — `braidNat` at the box's strand (`isCast_braidNat_braid_*`) and
`assocNat`), under `tlComp₂₂`; (c) `σ_A⁻¹`: `α_` and `rebr` (`rebr_isCast`), whiskered (`xra_frameIso'` = eight `whiskerLeftIso` and one `whiskerRightIso`);
(d) `xlc_segJ`: `xra_frameIso` of `rebr` (`rebr_isCast`; `xra_retype` copies the structure, so `IsCastIso` transfers by `IsCastIso.ofEq`);
(e) `xlc_regZ (xlc_segA_Zmid d)`: `α_` and `rebr`. RIGHT: `xlc_boxThrough d P w = α ≪≫ wl _ (α ≪≫ wl _ (xlc_boxConvT d P).symm ≪≫ α⁻¹ ≪≫ wr (Word.transport
(xla_boxIns d P) w).symm _ ≪≫ α) ≪≫ α⁻¹ ≪≫ wr (xlc_boxConvS d P).symm _ ≪≫ α`: (f) `IsCastIso (Word.transport f w)` (G2's `TransportCast`, in progress);
(g) the box conversions `xlc_boxConvT/S` = `xlc_boxCoreT/S` (generic `≪⊗≫` chains of `tensorLeftComp`, `assocNat`, unitor cells) with
`xlc_idR7box/xlc_idR3box` (`Obj.homIdIso` at the box insertion: `isCast_mapId`, Strict) — rows `isCast_tensorLeftComp(₃)`, `isCast_assocNat`,
`isCast_assocInvNat`, `xqs_isCast_lunitInvTensor`, `xqs_isCast_runitInvOfTensor`, `IsCastIso.tensor_map₂_prod`, the `≪⊗≫` coherence isos.
WEAK-SETTING ALTERNATIVE: `Word.transport (xla_boxIns d P)`'s `comp` clause; a hole-free letter's transport is the EV cell `blockInterchange P E`
(HoleFree), the letters with the hole give the `gamma1JAux` transports; `rebr_trans`/`rebr_eq_cell` for the three `rebr`s and `gamma1PiJ_eq`. -/
theorem xlc_segA_boxBlock (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1JStep38 d M N P ≪≫ gamma1JStep39 d M N P ≪≫ gamma1JStep40 d M N P ≪≫ gamma1JStep41 d M N P ≪≫
        (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm ≪≫ xlc_segJ d M N P =
      xlc_segA_rho16 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xlc_boxThrough d P (xL_A1W0 d)) _ ≪≫ α_ _ _ _))))))) :=
  xlc_segA_boxBlockP_of d M N P (xlcs_transport_isCast_boxIns d P) (xlcs_transport_isCast_jaux19 d P) (xlcs_transport_isCast_jaux20 d P)

end

end TwoDualizableData
end Cattrace
