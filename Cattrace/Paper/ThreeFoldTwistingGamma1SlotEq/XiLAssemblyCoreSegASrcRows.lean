import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAZ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.BridgeA35
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools

/-! # `XiLAssemblyCoreSegASrcRows`: SEG-A, the source passage — every factor is a cast

Module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASrcRows` (prefix `xlc_`). The rows are the LEFT HOLDER's of `gamma1Slot_xi`
(G3, 2026-10-30, `lean/.sandbox/G3/xiL_holder/segA/SegA_blocks_draft8.lean`, md5 9df340bc, 0 sorry), packaged into this module by the G3 worker for
the source square (2026-10-30 23:00Z; the draft's import of CoreSegA replaced by the landed modules Z, BridgeA35 and the cast kit, so that Blocks can
import the Src module without a cycle; the draft's commented-out sketch dropped; its `xlc_isCast_compNat` and `xlc_isCast_blockInterchange_word_snd`
replaced by the landed rows they restated, `isCast_compNat` (`SlotUnitForms/XiUnitCastTools`) and `isCast_blockInterchange_eval_snd`; nothing else changed). The rows for the first block square of SEG-A,
`xlc_segA_srcBlock` (G4's steps 4–7 of `BridgeA35` carrying `E*_8` through the braid block of `g1eACarry35Word3`, then the regrouping of the carried
block, against the regrouping of the start block and the transport-form carry `xlc_srcThrough`): under the quasistrict fields
(`coord/changes/quasistrict.md`) every factor of both sides is a cast. The square itself is `xlc_segA_srcBlockP` of `XiLAssemblyCoreSegASrc`
(`IsCastIso.ext`); the two modules sit BELOW `XiLAssemblyCoreSegABlocks`, which imports the Src module to close its `sorry`.

* The letters of the slot's `Π_J` and of γ₁'s `Π_J` as Words (`xlc_segA_wβ1–4`, `xlc_segA_wγ1–4`, the `rfl` factorizations of the two words), the
  braid letters as they stand in steps 4 and 6 (`xlc_segA_wβ3core`, `xlc_segA_wβ2core`: the second argument of `srcBottomPast`'s interchanger,
  D2's `isCast_blockInterchange_eval_snd`, `XiRebrConjCastIc2`).
* LEFT factors: steps 4 and 6 (`xlc_isCast_srcBottomPast_word` under `tlComp₂₂` and the conjugation `xlc_isCast_conj`), steps 5 and 7 (G3's brick
  `srcAcrossRest`, BricksA: the seven letters pasted by `compNat`; letter 4 is `braidNat (𝟙 A ⊗ₘ 𝟙 A*) (𝟙 A ⊗ₘ e8Ins)` whiskered — QS.2 via
  `tensor_map_id`, the tensorators through G1's `tensor_mapComp_eq_interchanger` + `isCast_interchanger_id_snd`; letters 1 and 7 are the
  repackagings of `srcRegroup`, `rhoCounit`, `e8RegroupInv` and the structural `srcBottomPast`).
* RIGHT factor: `xlc_srcThrough` (`xlc_isCast_srcThrough_of`, given the one-hole transport as a hypothesis): the source conversions `xlc_srcConvT/S`
  (`Obj.homIdIso` — `xlc_isCast_homIdIso` —, `xlc_nestSrc`/`xlc_unnestSrc`: `tensorRightComp`, `assocNat`, `assocInvNat`, the mates
  `lunitInvTensorIso`/`runitInvTensorIso`, `tensorLeftComp₃`, `tlComp₁₃/₂₁/₃₁`), under `α_`.
* No `sorry`: the two rows landing elsewhere (`rebr_isCast`, `Word.transport_isCast`) enter only as hypotheses of the `_of` theorems; the Src
  module discharges them. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section


/-! ## The letters as Words (extracted from the generated `gamma1SlotPiJWord` / `gamma1PiJWord`; `gamma1SlotPiJWord d = comp β1 (comp β2 (comp β4 β3))`) -/
abbrev xlc_segA_wβ1 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))))
abbrev xlc_segA_wβ2 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))
abbrev xlc_segA_wβ4 (d : TwoDualizableData A) := (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))
abbrev xlc_segA_wβ3 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))
abbrev xlc_segA_wγ1 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))))))))
abbrev xlc_segA_wγ2 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))
abbrev xlc_segA_wγ4 (d : TwoDualizableData A) := (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))))))
abbrev xlc_segA_wγ3 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))))

theorem xlc_segA_slotWord_eq (d : TwoDualizableData A) :
    gamma1SlotPiJWord d = Word.comp (xlc_segA_wβ1 d) (Word.comp (xlc_segA_wβ2 d) (Word.comp (xlc_segA_wβ4 d) (xlc_segA_wβ3 d))) := rfl
theorem xlc_segA_gammaWord_eq (d : TwoDualizableData A) :
    gamma1PiJWord d = Word.comp (xlc_segA_wγ1 d) (Word.comp (xlc_segA_wγ2 d) (Word.comp (xlc_segA_wγ4 d) (xlc_segA_wγ3 d))) := rfl

/-! ## Generic rows the squares need (closure over the kit) -/

theorem xlc_isCast_tlComp₂₂ (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {h : a ≫ b ≅ a' ≫ b'}
    (hh : IsCastIso h) : IsCastIso (tlComp₂₂ X h) :=
  (isCast_tensorLeftComp X a b).trans ((isCast_tlWhisk X hh).trans (isCast_tensorLeftComp X a' b').symm)


/-- `srcBottomPast S E` at a coherence-word letter `E = w.eval` is a cast. -/
theorem xlc_isCast_srcBottomPast_word {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {s t : Obj B} (w : Word s t) :
    IsCastIso (srcBottomPast S w.eval) := by
  unfold srcBottomPast
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_lunitInvNaturality _) _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_blockInterchange_eval_snd S w) _)) (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_tensorIdLeft _ _ _).symm _) (isCast_assocNat _ _ _)))) (by xiu_cast_coh) (IsCastIso.refl _)

/-- a brick conjugated by the two associators and whiskered `n` times is a cast when the brick is -/
theorem xlc_isCast_conj {a b b' c e : B} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c} {R : c ⟶ e} {θ : f ≫ g ≅ f' ≫ g'} (h : IsCastIso θ) :
    IsCastIso ((α_ f g R).symm ≪≫ whiskerRightIso θ R ≪≫ α_ f' g' R) :=
  (IsCastIso.associator _ _ _).symm.trans ((h.whiskerRightIso R).trans (IsCastIso.associator _ _ _))

/-! ## Rows for G3's brick `srcAcrossRest` (BricksA) — definition-driven: unfold + the kit's closure -/


theorem xlc_isCast_rhoCounit (d : TwoDualizableData A) (Y : B) : IsCastIso (rhoCounit d Y) := by
  unfold rhoCounit
  repeat' refine IsCastIso.bicategoricalIsoComp ?_ ?_ ?_
  all_goals first
    | (xiu_cast_coh; done)
    | (apply_rules (maxDepth := 60) [isCast_mapId, isCast_tensor_mapComp_cubical_fst, isCast_tensor_mapComp_cubical_snd, isCast_tensor_mapComp_of_blockInterchange, isCast_tensor_mapComp_of_interchanger, isCast_interchanger_eval_snd, isCast_blockInterchange_eval_snd, isCast_leftTwoUnitor, isCast_middleTwoUnitor, isCast_rightTwoUnitor, isCast_lunitEquiv_unit, isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_tensorLeftComp, isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃, isCast_tlWhisk, xlc_isCast_tlComp₂₂, isCast_assocUnit, isCast_assocCounit, isCast_assocNat, isCast_assocInvNat, isCast_tensorIdLeft, isCast_tensorIdRight, isCast_pentagonator, isCast_lunitNat, isCast_runitNat, xqs_isCast_lunitInvTensor, xqs_isCast_lunitInvNaturality, xqs_isCast_runitInvNaturality, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_blockInterchange_eval_snd, IsCastIso.trans, IsCastIso.symm, IsCastIso.refl, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.tensor_map₂_prod]; done)

/-- `srcRegroup S r T` (the regrouping of a source onto its strand, SlotUnitForms): tensorator, unitor, `assocInvNat`, `tensorIdRight`, pentagonator
and counit cells under `≪⊗≫` — all casts. -/
theorem xlc_isCast_srcRegroup {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) : IsCastIso (srcRegroup S r T) := by
  unfold srcRegroup
  refine IsCastIso.symm ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_tensorRightComp₃ _ _ _ _).symm _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_lunitInvTensor r T) _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocInvNat _ _ _).symm _)) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_tensorIdRight _ _ _) _)) (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_pentagonator _ _ _ _)) (IsCastIso.trans (IsCastIso.associator _ _ _).symm
      (IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _) (IsCastIso.leftUnitor _)))))) (by xiu_cast_coh) (IsCastIso.refl _)

theorem xlc_isCast_e8RegroupInv (d : TwoDualizableData A) (T : B) : IsCastIso (e8RegroupInv d T) := by
  unfold e8RegroupInv
  apply_rules (maxDepth := 60) [isCast_mapId, isCast_tensor_mapComp_cubical_fst, isCast_tensor_mapComp_cubical_snd, isCast_tensor_mapComp_of_blockInterchange, isCast_tensor_mapComp_of_interchanger, isCast_interchanger_eval_snd, isCast_blockInterchange_eval_snd, isCast_leftTwoUnitor, isCast_middleTwoUnitor, isCast_rightTwoUnitor, isCast_lunitEquiv_unit, isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_tensorLeftComp, isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃, isCast_tlWhisk, xlc_isCast_tlComp₂₂, isCast_assocUnit, isCast_assocCounit, isCast_assocNat, isCast_assocInvNat, isCast_tensorIdLeft, isCast_tensorIdRight, isCast_pentagonator, isCast_lunitNat, isCast_runitNat, xqs_isCast_lunitInvTensor, xqs_isCast_lunitInvNaturality, xqs_isCast_runitInvNaturality, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_blockInterchange_eval_snd, xlc_isCast_srcRegroup, xlc_isCast_rhoCounit, IsCastIso.trans, IsCastIso.symm, IsCastIso.refl, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.tensor_map₂_prod]

theorem xlc_isCast_srcL1Inner (d : TwoDualizableData A) (T : B) : IsCastIso (srcL1Inner d T) := by
  unfold srcL1Inner
  exact IsCastIso.trans (isCast_compNat (xlc_isCast_e8RegroupInv d T) (isCast_assocInvNat _ _ _))
    (IsCastIso.whiskerRightIso (IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_mapId _) _) (IsCastIso.leftUnitor _)) _)

theorem xlc_isCast_srcAcrossL1 (d : TwoDualizableData A) (T : B) : IsCastIso (srcAcrossL1 d T) := by
  unfold srcAcrossL1; apply_rules (maxDepth := 60) [isCast_mapId, isCast_tensor_mapComp_cubical_fst, isCast_tensor_mapComp_cubical_snd, isCast_tensor_mapComp_of_blockInterchange, isCast_tensor_mapComp_of_interchanger, isCast_interchanger_eval_snd, isCast_blockInterchange_eval_snd, isCast_leftTwoUnitor, isCast_middleTwoUnitor, isCast_rightTwoUnitor, isCast_lunitEquiv_unit, isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_tensorLeftComp, isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃, isCast_tlWhisk, xlc_isCast_tlComp₂₂, isCast_assocUnit, isCast_assocCounit, isCast_assocNat, isCast_assocInvNat, isCast_tensorIdLeft, isCast_tensorIdRight, isCast_pentagonator, isCast_lunitNat, isCast_runitNat, xqs_isCast_lunitInvTensor, xqs_isCast_lunitInvNaturality, xqs_isCast_runitInvNaturality, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_blockInterchange_eval_snd, xlc_isCast_srcL1Inner, IsCastIso.trans, IsCastIso.symm, IsCastIso.refl, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.tensor_map₂_prod]

/-- letter 7: `srcBottomPast` at the structural letter `𝟙 ⊗ assoc` (the word `whiskerL (atom d.dual) (assoc …)`), the source regrouped back -/
theorem xlc_isCast_srcAcrossL7 (d : TwoDualizableData A) (T : B) : IsCastIso (srcAcrossL7 d T) := by
  unfold srcAcrossL7
  refine IsCastIso.trans (isCast_tensorLeftComp _ _ _) (IsCastIso.trans (isCast_tlWhisk _ ?_) (IsCastIso.trans (isCast_tensorLeftComp _ _ _).symm
    (xlc_isCast_tlComp₂₂ A (xlc_isCast_srcBottomPast_word d.evDual
      (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom T))))).symm))
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp _ _ _).symm)) (by xiu_cast_coh)
    (IsCastIso.whiskerRightIso (IsCastIso.trans (IsCastIso.whiskerRightIso (IsCastIso.tensor_map₂_prod (IsCastIso.refl _)
      (IsCastIso.trans (isCast_tensorIdLeft _ _ _) (isCast_mapId _))) _) (xlc_isCast_srcRegroup _ _ _).symm) _)

/-- a compositor whose second components are identities is a cast: SP cubical, through G1's `tensor_mapComp_eq_interchanger`
(the compositor is `interchanger b (𝟙 D)` between two casts) and `isCast_interchanger_id_snd`. -/
theorem xlc_isCast_mapComp_id_right' {X X' X'' : B} (a : X ⟶ X') (b : X' ⟶ X'') (D : B) :
    IsCastIso ((tensorFun B).mapComp (a ×ₘ 𝟙 D) (b ×ₘ 𝟙 D)) := by
  rw [tensor_mapComp_eq_interchanger]
  exact IsCastIso.trans (IsCastIso.eqToIso _) (IsCastIso.trans (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_interchanger_id_snd _ _) _))
    (IsCastIso.eqToIso _))

/-- the naturality square of a cast `n`, whiskered on the right by an identity strand (`whiskerNatRight n (𝟙 D)`), is a cast -/
theorem xlc_isCast_whiskerNatRight_id {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} {n : x ≫ s' ≅ s ≫ y}
    (h : IsCastIso n) (D : B) : IsCastIso (whiskerNatRight n (𝟙 D)) := by
  unfold whiskerNatRight
  exact IsCastIso.trans (xlc_isCast_mapComp_id_right' _ _ _).symm (IsCastIso.trans
    (IsCastIso.tensor_map₂_prod h (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)) (xlc_isCast_mapComp_id_right' _ _ _))

/-- `braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) g`: the first argument is `𝟙 (A ⊗ d.dual)` by the Gray law `id_tensorHom_id`, then QS.2 (`isCast_braidNat_id_fst`). -/
theorem xlc_isCast_braidNat_idid_fst (X Y : B) {Z Z' : B} (g : Z ⟶ Z') : IsCastIso (braidNat (𝟙 X ⊗ₘ 𝟙 Y) g) := by
  rw [MonoidalBicategory.id_tensorHom_id]
  exact isCast_braidNat_id_fst _

/-- G3's brick: the seven letters pasted by `compNat` (letter 4 = `braidNat (𝟙 ⊗ 𝟙) (𝟙 A ⊗ₘ e8Ins)` whiskered right by `𝟙 T`: QS.2) -/
theorem xlc_isCast_srcAcrossRest (d : TwoDualizableData A) (T : B) : IsCastIso (srcAcrossRest d T) := by
  unfold srcAcrossRest
  exact IsCastIso.symm (isCast_compNat (isCast_compNat (isCast_compNat (xlc_isCast_srcAcrossL1 d T) (isCast_assocInvNat _ _ _))
      (isCast_assocInvNat _ _ _))
    (isCast_compNat (xlc_isCast_whiskerNatRight_id (xlc_isCast_braidNat_idid_fst _ _ _) _)
      (isCast_compNat (isCast_assocNat _ _ _) (isCast_compNat (isCast_assocNat _ _ _) (xlc_isCast_srcAcrossL7 d T)))))

theorem xlc_isCast_g1eASrcAcross4 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eASrcAcross4 d M N P) := by
  unfold g1eASrcAcross4
  repeat' refine IsCastIso.bicategoricalIsoComp ?_ ?_ ?_
  all_goals first | (xiu_cast_coh; done) | (exact IsCastIso.refl _) | (exact xlc_isCast_srcAcrossRest d _)
theorem xlc_isCast_g1eASrcAcross5 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eASrcAcross5 d M N P) :=
  xlc_isCast_srcAcrossRest d _

/-! ## The source square: `IsCastIso.ext` of the two sides (the step cells' core words are matched at compile time: the `srcBottomPast`
letters of steps 4 and 6 are the cores of `xlc_segA_wβ3`, `xlc_segA_wβ2` under their `tlComp₂₂` nestings) -/
/-! ## The conversions, the right factor, the left steps, and the source square modulo the two pending rows -/

abbrev xlc_segA_wβ3core (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))))
abbrev xlc_segA_wβ2core (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

theorem xlc_isCast_homIdIso (X : B) : ∀ s : Obj (Option B), IsCastIso (Obj.homIdIso X s)
  | .atom none => IsCastIso.refl _
  | .atom (some _) => IsCastIso.refl _
  | .tensor s t => IsCastIso.trans (IsCastIso.tensor_map₂_prod (xlc_isCast_homIdIso X s) (xlc_isCast_homIdIso X t)) (isCast_mapId _)

theorem xlc_isCast_tlComp₃₁ (X : B) {Y Z₁ Z₂ W : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ W} {e : Y ⟶ W} {h : a ≫ b ≫ c ≅ e} (hh : IsCastIso h) :
    IsCastIso (tlComp₃₁ X h) := by
  unfold tlComp₃₁; exact (isCast_tensorLeftComp₃ _ _ _ _).trans (isCast_tlWhisk X hh)
theorem xlc_isCast_tlComp₁₃ (X : B) {Y Z₁' Z₂' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ W} {h : a ≅ a' ≫ b' ≫ c'}
    (hh : IsCastIso h) : IsCastIso (tlComp₁₃ X h) := by
  unfold tlComp₁₃; exact (isCast_tlWhisk X hh).trans (isCast_tensorLeftComp₃ _ _ _ _).symm

theorem xlc_isCast_lunitInvTensorIso (W X : B) : IsCastIso (lunitInvTensorIso W X) := by
  unfold lunitInvTensorIso
  apply_rules [isCast_fullMate, isCast_whiskerLeftEquivCounit, isCast_whiskerLeftEquivUnit, isCast_whiskerRightEquivCounit, isCast_whiskerRightEquivUnit,
    isCast_lunitEquiv_counit, isCast_lunitEquiv_unit, isCast_runitEquiv_counit, isCast_runitEquiv_unit, isCast_assocUnit, isCast_assocCounit, isCast_middleTwoUnitor, isCast_leftTwoUnitor, isCast_rightTwoUnitor,
    isCast_varSrcFirst, isCast_varTgtFirst, isCast_varSrcLast, isCast_varTgtLast, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.associator,
    IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.refl, IsCastIso.symm, IsCastIso.trans]
theorem xlc_isCast_runitInvTensorIso (X W : B) : IsCastIso (runitInvTensorIso X W) := by
  unfold runitInvTensorIso
  apply_rules [isCast_fullMate, isCast_whiskerLeftEquivCounit, isCast_whiskerLeftEquivUnit, isCast_whiskerRightEquivCounit, isCast_whiskerRightEquivUnit,
    isCast_lunitEquiv_counit, isCast_lunitEquiv_unit, isCast_runitEquiv_counit, isCast_runitEquiv_unit, isCast_assocUnit, isCast_assocCounit, isCast_middleTwoUnitor, isCast_leftTwoUnitor, isCast_rightTwoUnitor,
    isCast_varSrcFirst, isCast_varTgtFirst, isCast_varSrcLast, isCast_varTgtLast, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.associator,
    IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.refl, IsCastIso.symm, IsCastIso.trans]

theorem xlc_isCast_nestSrc (W : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) : IsCastIso (xlc_nestSrc W S R) := by
  unfold xlc_nestSrc
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_tensorRightComp _ _ _).symm _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocNat _ _ _) _)) (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xlc_isCast_lunitInvTensorIso _ _).symm _) (by xiu_cast_coh) (isCast_tensorLeftComp₃ _ _ _ _)

theorem xlc_isCast_unnestSrc (W : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) : IsCastIso (xlc_unnestSrc W S R) := by
  unfold xlc_unnestSrc
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xlc_isCast_tlComp₁₃ _ (IsCastIso.refl _)) _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso
    (IsCastIso.trans (xqs_isCast_tlComp₂₁ _ (isCast_assocUnit _ _ _).symm) (isCast_mapId _)) _))) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_assocInvNat _ _ _)) (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xlc_isCast_runitInvTensorIso _ _).symm _) (by xiu_cast_coh) (isCast_tensorRightComp _ _ _)

theorem xlc_isCast_srcConvT (d : TwoDualizableData A) : IsCastIso (xlc_srcConvT d) := by
  unfold xlc_srcConvT xlc_idR7
  exact IsCastIso.trans (IsCastIso.whiskerRightIso (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (xlc_isCast_homIdIso _ _)) _) (xlc_isCast_nestSrc _ _ _)
theorem xlc_isCast_srcConvS (d : TwoDualizableData A) : IsCastIso (xlc_srcConvS d) := by
  unfold xlc_srcConvS xlc_idR3
  exact xlc_isCast_tlComp₃₁ _ (xlc_isCast_tlComp₃₁ _ (xlc_isCast_tlComp₃₁ _ (xlc_isCast_tlComp₃₁ _
    (IsCastIso.trans (xlc_isCast_unnestSrc _ _ _) (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (xlc_isCast_homIdIso _ _).symm)))))

/-- the transport-form passage is a cast once the transport is (G2's `Word.transport_isCast`, pending) -/
theorem xlc_isCast_srcThrough_of (d : TwoDualizableData A) (w : Word (xlc_sw d) (xlc_tw d)) (ht : IsCastIso (Word.transport (xL_srcIns d) w)) :
    IsCastIso (xlc_srcThrough d w) := by
  unfold xlc_srcThrough
  exact IsCastIso.trans (IsCastIso.whiskerLeftIso _ (xlc_isCast_srcConvT d).symm) (IsCastIso.trans (IsCastIso.associator _ _ _).symm
    (IsCastIso.trans (IsCastIso.whiskerRightIso ht.symm _) (IsCastIso.trans (IsCastIso.associator _ _ _)
      (IsCastIso.trans (IsCastIso.whiskerRightIso (xlc_isCast_srcConvS d).symm _) (IsCastIso.associator _ _ _)))))

theorem xlc_isCast_step4 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eACarry35Step4 d M N P) := by
  unfold g1eACarry35Step4
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_tlComp₂₂ A (xlc_isCast_srcBottomPast_word d.evDual (xlc_segA_wβ3core d))))))))))))
theorem xlc_isCast_step5 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eACarry35Step5 d M N P) := by
  unfold g1eACarry35Step5
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_g1eASrcAcross5 d M N P)))))))))
theorem xlc_isCast_step6 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eACarry35Step6 d M N P) := by
  unfold g1eACarry35Step6
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_tlComp₂₂ A (xlc_isCast_tlComp₂₂ d.dual (xlc_isCast_tlComp₂₂ A (xlc_isCast_srcBottomPast_word d.evDual (xlc_segA_wβ2core d))))))))))))
theorem xlc_isCast_step7 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eACarry35Step7 d M N P) := by
  unfold g1eACarry35Step7
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_tlComp₂₂ A (xlc_isCast_tlComp₂₂ d.dual (xlc_isCast_g1eASrcAcross4 d M N P)))))))))


end
end TwoDualizableData
end Cattrace
