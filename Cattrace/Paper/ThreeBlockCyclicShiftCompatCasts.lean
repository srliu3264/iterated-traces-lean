import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi

/-! # `Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts`: the cast closures of instance (Σ) (G2 lower hand)

DAG node `lem_three_block_cyclic_shift_compat`, instance (Σ): every factor of the two sides of `threeBlockSwapsResidue`,
`threeBlockSwapsResiduePrefix`, `threeBlockSwapsResidueSuffix` (`Cattrace.Paper.ThreeBlockCyclicShiftCompat`) is shown a cast under the
quasistrict ruling (`coord/changes/quasistrict.md` §9.2 A.13), so that the three theorems are `IsCast.ext` of the closures proved here
(the proof-only re-land of the statement module, whose own composites `threeBlockXiIsoA`, `cyclicShiftThreeFirstIso`, `swapTopBlock`,
`swapBotBlock`, `swapsResidueTop/Bot`, `unitSwap*`, `unitResidue*` are closed inside its three proofs with the rows and the tactic of this
module, since a helper of the statement module cannot import it). Contents, all library-level cells:
* `Θ_{R,S} = cyclicShiftBraid` with its cells `cyclicShiftPentR0/PentR3/HexR4`, `cyclicShiftBraidL/R` (QS.1–QS.3, the σ block);
* `Ξ_{X,Y,Z} = threeBlockXiIso`;
* the (w5) rebracketings `rebracketPre`, `rebracketPostA`, `rebracketPostB` with their cells `pentVar₁`, `pentVar₂`, `pentShiftRight`,
  `chiSimp`, `cancelInner`;
* the unit cells `braidUnitBetaIso` (from `braidUnitBeta_eq`), `braidUnitLunitInvIso`, `braidUnitLunitIso`, `lunitInvNatLunitInv`,
  `lunitInvUnitSplit`, `lunitUnitMerge`.
Closure tactic `tbc_closure [rows]`: G4's `dict_closure_only` (`Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary`) copied as a
macro, so that this module imports only the definition modules and the landed cast kits. Strictness per section by
`attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

/-- Structural cast closure restricted to the given rules (G4's `dict_closure_only`, copied): `≪⊗≫` and the coherence isos
unfolded, then `apply_rules` with the given cast rows and the closure under `≪≫`, `.symm`, whiskerings, `⊗`, `α_ λ_ ρ_`. -/
syntax "tbc_closure" " [" Lean.Parser.Tactic.SolveByElim.arg,* "]" : tactic
macro_rules
  | `(tactic| tbc_closure [$rules,*]) => `(tactic| (
      try simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.tensorRight_iso,
        BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
        BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.assoc_iso,
        BicategoricalCoherence.assoc'_iso]
      apply_rules (transparency := .instances) (maxDepth := 4000) [$rules,*,
        Cattrace.MonoidalBicategory.IsCastIso.tensor_map₂_prod, Cattrace.IsCastIso.eqToIso, Cattrace.IsCastIso.trans,
        Cattrace.IsCastIso.symm, Cattrace.IsCastIso.whiskerLeftIso, Cattrace.IsCastIso.whiskerRightIso,
        Cattrace.IsCastIso.associator, Cattrace.IsCastIso.leftUnitor, Cattrace.IsCastIso.rightUnitor, Cattrace.IsCastIso.refl]))

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

section Theta
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step R0 of `Θ`: the varied pentagonator is a cast. -/
theorem isCast_cyclicShiftPentR0 (R R' S S' : B) : IsCastIso (cyclicShiftPentR0 R R' S S') := by
  unfold cyclicShiftPentR0
  exact isCast_varTgtLast (isCast_assocUnit _ _ _) (IsCastIso.bicategoricalIsoComp
    (isCast_varSrcFirst (isCast_assocCounit _ _ _)
      (isCast_varSrcFirst (isCast_whiskerRightEquivCounit (isCast_assocCounit _ _ _) _) (isCast_pentagonator _ _ _ _)))
    (by xqs_coh) (IsCastIso.refl _))

/-- Step R3 of `Θ`: the varied pentagonator is a cast. -/
theorem isCast_cyclicShiftPentR3 (R R' S S' : B) : IsCastIso (cyclicShiftPentR3 R R' S S') := by
  unfold cyclicShiftPentR3
  exact isCast_varSrcLast (isCast_whiskerLeftEquivUnit _ (isCast_assocUnit _ _ _))
    (IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh)
      (isCast_varTgtFirst (isCast_assocCounit _ _ _) (isCast_pentagonator _ _ _ _)))

/-- Step R4 of `Θ`: the varied hexagon `S` is a cast. -/
theorem isCast_cyclicShiftHexR4 (R R' S S' : B) : IsCastIso (cyclicShiftHexR4 R R' S S') := by
  unfold cyclicShiftHexR4
  exact isCast_varSrcLast (isCast_assocCounit _ _ _).symm
    (isCast_varSrcFirst (isCast_assocUnit _ _ _).symm (isCast_hexS _ _ _))

/-- `Θ_L` is a cast: hexagons (QS.1), units/counits of `a`, the one-sided `braidNat` (QS.2) and the syllepsis component `ν_{R',R⊗S'}` (σ block). -/
theorem isCast_cyclicShiftBraidL (R R' S S' : B) : IsCastIso (cyclicShiftBraidL R R' S S') := by
  unfold cyclicShiftBraidL
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp
    (IsCastIso.whiskerRightIso (isCast_varSrcFirst (isCast_assocUnit _ _ _).symm (isCast_hexS _ _ _)) _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_varSrcFirst (isCast_assocUnit _ _ _).symm (isCast_hexS _ _ _)) _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_hexR _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocUnit _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_fst _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_whiskerLeftEquivCounit _ (isCast_syllepsis _ _)) _)) (by xqs_coh) ?_
  exact IsCastIso.refl _

/-- `Θ_R` is a cast: R0–R8 (pentagonators, hexagons, units/counits of `a`, one-sided `braidNat`, the syllepsis component `ν_{R'⊗R,S'}`). -/
theorem isCast_cyclicShiftBraidR (R R' S S' : B) : IsCastIso (cyclicShiftBraidR R R' S S') := by
  unfold cyclicShiftBraidR
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_cyclicShiftPentR0 _ _ _ _).symm _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_snd _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_varSrcFirst (isCast_assocUnit _ _ _).symm (isCast_hexS _ _ _)) _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_cyclicShiftPentR3 _ _ _ _) _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_cyclicShiftHexR4 _ _ _ _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_hexR _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocUnit _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_fst _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_whiskerLeftEquivCounit _ (isCast_syllepsis _ _)) _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_fst _) _))
    (by xqs_coh) ?_
  exact IsCastIso.refl _

/-- `Θ_{R,S} = Θ_L ; Θ_R⁻¹` is a cast outright (the node's (s3), both syllepsis components casts under the σ block). -/
theorem isCast_cyclicShiftBraid (R R' S S' : B) : IsCastIso (cyclicShiftBraid R R' S S') := by
  unfold cyclicShiftBraid
  exact (isCast_cyclicShiftBraidL _ _ _ _).trans (isCast_cyclicShiftBraidR _ _ _ _).symm

end Theta

section Factors
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `Ξ_{X,Y,Z}` is a cast: `R_1` (QS.1), the units of `a`, `S` (QS.1), `b_{(b,U)}` (QS.2), the syllepsis `ν` (σ block). -/
theorem isCast_threeBlockXiIso (X Y Z : B) : IsCastIso (threeBlockXiIso X Y Z) := by
  unfold threeBlockXiIso
  tbc_closure [isCast_hexRVar₁, isCast_assocCounit, isCast_hexS, isCast_assocUnit, isCast_braidNat_id_snd,
    isCast_whiskerLeftEquivCounit, isCast_syllepsis]

/-- `π_1` is a cast (variations of the pentagonator along units/counits of `a`). -/
theorem isCast_pentVar₁ (X Y Z W : B) : IsCastIso (pentVar₁ X Y Z W) := by
  unfold pentVar₁
  tbc_closure [isCast_varSrcLast, isCast_varTgtFirst, isCast_assocUnit, isCast_whiskerRightEquivCounit, isCast_assocCounit,
    isCast_pentagonator]

/-- `π_2` is a cast. -/
theorem isCast_pentVar₂ (X Y Z W : B) : IsCastIso (pentVar₂ X Y Z W) := by
  unfold pentVar₂
  tbc_closure [isCast_varTgtLast, isCast_varSrcFirst, isCast_whiskerLeftEquivUnit, isCast_assocUnit, isCast_assocCounit,
    isCast_pentagonator]

theorem isCast_pentShiftRight (X Y Z W : B) : IsCastIso (pentShiftRight X Y Z W) := by
  unfold pentShiftRight; tbc_closure [isCast_assocUnit, isCast_pentVar₂]

theorem isCast_chiSimp (v r q p t : B) : IsCastIso (chiSimp v r q p t) := by
  unfold chiSimp
  tbc_closure [isCast_tensorRightComp₃, isCast_pentShiftRight, isCast_assocNat, isCast_tensorIdRight, isCast_pentVar₁,
    isCast_assocCounit]

theorem isCast_cancelInner (v x p t s : B) : IsCastIso (cancelInner v x p t s) := by
  unfold cancelInner; tbc_closure [isCast_tensorRightComp, isCast_tensorLeftComp, isCast_assocCounit, isCast_mapId]

/-- (w5), before the braiding. -/
theorem isCast_rebracketPre (x p t s v : B) : IsCastIso (rebracketPre x p t s v) := by
  unfold rebracketPre; tbc_closure [isCast_tensorIdRight, isCast_assocInvNat, isCast_pentRev, isCast_tensorRightComp]

/-- (w5), after the braiding, first part. -/
theorem isCast_rebracketPostA (v r q p t s : B) : IsCastIso (rebracketPostA v r q p t s) := by
  unfold rebracketPostA
  tbc_closure [isCast_tensorLeftComp, isCast_tensorIdRight, isCast_assocNat, isCast_pentagonator, isCast_tensorRightComp₃,
    isCast_chiSimp, isCast_tensorRightComp]

/-- (w5), after the braiding, second part. -/
theorem isCast_rebracketPostB (v r q p t s : B) : IsCastIso (rebracketPostB v r q p t s) := by
  unfold rebracketPostB
  tbc_closure [isCast_assocInvNat, isCast_cancelInner, isCast_pentRev, isCast_tensorIdRight, isCast_assocNat, isCast_pentVar₂,
    isCast_tensorLeftComp₃]

end Factors

section Units
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `β_I : b_{I,I} ≅ U` is a cast (its formula `braidUnitBeta_eq`: `u_I`, `υ_I`, the unit of `R_I` and the coherence cells). -/
theorem isCast_braidUnitBetaIso : IsCastIso (braidUnitBetaIso (B := B)) := by
  show IsCast (braidUnitBeta (B := B))
  rw [braidUnitBeta_eq]
  exact IsCast.comp (IsCastIso.inv (IsCastIso.rightUnitor _)) (IsCast.comp (IsCast.whiskerLeft _ (isCast_runitEquiv_unit _))
    (IsCast.comp (IsCastIso.inv (IsCastIso.associator _ _ _)) (IsCast.comp (IsCast.whiskerRight (IsCast.comp (isCast_braidUnitUIso _)
      (IsCast.comp isCast_unitorsAgreeIso (IsCastIso.inv (IsCastIso.leftUnitor _)))) _) (IsCast.comp (IsCastIso.associator _ _ _)
      (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_runitEquiv_unit _))) (IsCastIso.rightUnitor _))))))

theorem isCast_braidUnitLunitInvIso : IsCastIso (braidUnitLunitInvIso (B := B)) := by
  unfold braidUnitLunitInvIso; exact (IsCastIso.whiskerLeftIso _ isCast_braidUnitBetaIso).trans (IsCastIso.rightUnitor _)

theorem isCast_braidUnitLunitIso : IsCastIso (braidUnitLunitIso (B := B)) := by
  unfold braidUnitLunitIso; exact (IsCastIso.whiskerRightIso isCast_braidUnitBetaIso _).trans (IsCastIso.leftUnitor _)

theorem isCast_lunitInvNatLunitInv : IsCastIso (lunitInvNatLunitInv (B := B)) := by
  unfold lunitInvNatLunitInv; exact xqs_isCast_lunitInvNaturality _

theorem isCast_lunitInvUnitSplit : IsCastIso (lunitInvUnitSplit (B := B)) := by
  unfold lunitInvUnitSplit; tbc_closure [xqs_isCast_lunitInvTensor, isCast_lunitInvNatLunitInv]

theorem isCast_lunitUnitMerge : IsCastIso (lunitUnitMerge (B := B)) := by
  unfold lunitUnitMerge; tbc_closure [isCast_unitorsAgreeIso, isCast_middleTwoUnitor]

end Units

end Cattrace.BraidedMonoidalBicategory
