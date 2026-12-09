import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts

/-! # The cast rows of the (Σ°) residue: `Θ^{mir}`, `Ξ'`, the unit crossings of the mirrored necklace, and the closure

DAG node `lem_three_block_cyclic_shift_compat`, INSTANCE (Σ°) (`Cattrace.Paper.ThreeBlockCyclicShiftCompatMirror`), G2 quasistrict desk,
2026-10-31; module `Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts` (a G2 helper module, sorry-free; the mirror of
`Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts`, which hosts the lower rows and `β_I`). Under the quasistrict ruling
(`coord/changes/quasistrict.md` §9.2 A.13) every factor of the two sides of the three residue theorems is a cast. This module holds

* the rows of `Θ^{mir} = cyclicShiftMirrorBraid` (DAG node `lem_cyclic_shift_braiding_compat_mirror`): `isCast_cyclicShiftMirrorPentR0`,
  `isCast_cyclicShiftMirrorPentR3`, `isCast_cyclicShiftMirrorHexR4`, `isCast_cyclicShiftMirrorBraidL`, `isCast_cyclicShiftMirrorBraidR`,
  `isCast_cyclicShiftMirrorBraid` — taken over verbatim (names and statements) from the pair-swap desk's frozen
  `PairSwapWordEquationCastsKMirror` v2, which from v3 imports this module instead (the landing order of 2026-10-31);
* the mirror three-block braiding cell `Ξ'` (`isCast_threeBlockXiIso'`: two `S₁` hexagon variants, the units and counits of `a`, a hexagon
  `R`, the one-sided `braidNat` of QS.2 and the syllepsis component of the σ block);
* the two unit crossings of the mirrored necklace, `isCast_braidUnitRunitInvIso`, `isCast_braidUnitRunitIso` (`β_I` whiskered, then a
  unitor of `B`; `β_I` is `isCast_braidUnitBetaIso` of the lower helper);
* the closure tactic `tbm_closure` over the complete rule list of the residue module's composites.

The other rows are reused by import: the (w5°) rebracketings and the unit-end splits (`isCast_rebracketPreMirror`,
`isCast_rebracketPostAMirror`, `isCast_rebracketPostBMirror`, `isCast_runitInvUnitSplit`, `isCast_runitUnitMerge`, G4's
`ShadowThreeBlockOpeningUpper.Dictionary`, whose `dict_closure_only` is the closure engine), and G1's kit. Nothing here is an instance or
a simp lemma; the strict instance is local to this module's proofs. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

/-! ### `Θ^{mir}` (taken over from the pair-swap desk's frozen `PairSwapWordEquationCastsKMirror` v2, 2026-10-30, verbatim) -/

section ThetaMirror

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step R0 of `Θ^{mir}`: the varied `pentRev` is a cast. -/
theorem isCast_cyclicShiftMirrorPentR0 (R R' S S' : B) : IsCastIso (cyclicShiftMirrorPentR0 R R' S S') := by
  unfold cyclicShiftMirrorPentR0
  exact isCast_varTgtLast (isCast_assocCounit _ _ _).symm (IsCastIso.bicategoricalIsoComp
    (isCast_varSrcFirst (isCast_assocUnit _ _ _).symm
      (isCast_varSrcFirst (isCast_whiskerLeftEquivUnit _ (isCast_assocUnit _ _ _)).symm (isCast_pentRev _ _ _ _)))
    (by xqs_coh) (IsCastIso.refl _))

/-- Step R3 of `Θ^{mir}`: the varied `pentRev` is a cast. -/
theorem isCast_cyclicShiftMirrorPentR3 (R R' S S' : B) : IsCastIso (cyclicShiftMirrorPentR3 R R' S S') := by
  unfold cyclicShiftMirrorPentR3
  exact isCast_varSrcLast (isCast_whiskerRightEquivCounit (isCast_assocCounit _ _ _) _).symm
    (IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh)
      (isCast_varTgtFirst (isCast_assocUnit _ _ _).symm (isCast_pentRev _ _ _ _)))

/-- Step R4 of `Θ^{mir}`: the varied hexagon `R` is a cast. -/
theorem isCast_cyclicShiftMirrorHexR4 (R R' S S' : B) : IsCastIso (cyclicShiftMirrorHexR4 R R' S S') := by
  unfold cyclicShiftMirrorHexR4
  exact isCast_varSrcLast (isCast_assocUnit _ _ _) (isCast_varSrcFirst (isCast_assocCounit _ _ _) (isCast_hexR _ _ _))

/-- `Θ^{mir}_L` is a cast: hexagons (QS.1), units/counits of `a`, the one-sided `braidNat` (QS.2) and the syllepsis component
`ν_{S'⊗R,R'}` (σ block). -/
theorem isCast_cyclicShiftMirrorBraidL (R R' S S' : B) : IsCastIso (cyclicShiftMirrorBraidL R R' S S') := by
  unfold cyclicShiftMirrorBraidL
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp
    (IsCastIso.whiskerRightIso (isCast_varSrcFirst (isCast_assocCounit _ _ _) (isCast_hexR _ _ _)) _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_varSrcFirst (isCast_assocCounit _ _ _) (isCast_hexR _ _ _)) _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_hexS _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocUnit _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_snd _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_whiskerRightEquivCounit (isCast_syllepsis _ _) _) _)) (by xqs_coh) ?_
  exact IsCastIso.refl _

/-- `Θ^{mir}_R` is a cast: R0–R8 (`pentRev`s, hexagons, units/counits of `a`, one-sided `braidNat`, the syllepsis component `ν_{S',R⊗R'}`). -/
theorem isCast_cyclicShiftMirrorBraidR (R R' S S' : B) : IsCastIso (cyclicShiftMirrorBraidR R R' S S') := by
  unfold cyclicShiftMirrorBraidR
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_cyclicShiftMirrorPentR0 _ _ _ _).symm _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_fst _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_varSrcFirst (isCast_assocCounit _ _ _) (isCast_hexR _ _ _)) _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_cyclicShiftMirrorPentR3 _ _ _ _) _) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_cyclicShiftMirrorHexR4 _ _ _ _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_hexS _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocUnit _ _ _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_snd _).symm _))
    (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso (isCast_whiskerRightEquivCounit (isCast_syllepsis _ _) _) _)) (by xqs_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_braidNat_id_snd _) _))
    (by xqs_coh) ?_
  exact IsCastIso.refl _

/-- `Θ^{mir}_{R,S} = Θ^{mir}_L ; (Θ^{mir}_R)⁻¹` is a cast outright (the node's (s3°), both syllepsis components casts under the σ block). -/
theorem isCast_cyclicShiftMirrorBraid (R R' S S' : B) : IsCastIso (cyclicShiftMirrorBraid R R' S S') := by
  unfold cyclicShiftMirrorBraid
  exact (isCast_cyclicShiftMirrorBraidL _ _ _ _).trans (isCast_cyclicShiftMirrorBraidR _ _ _ _).symm

end ThetaMirror

section Rows

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `Ξ'_{X,Y,Z} : Λ' ≅ Ρ'` is a cast: (x1'), (x2') `S₁` (`isCast_hexSVar₁`), (x3') `R⁻¹` (QS.1) with the unit and counit of `a`, (x4')
`b_{(U_Z, b_{X,Y})}` (QS.2), (x5') the syllepsis `ν_{X,Y}` under the whisker-equivalence counit (σ block); `≪⊗≫` in the strict `B`. -/
theorem isCast_threeBlockXiIso' (X Y Z : B) : IsCastIso (threeBlockXiIso' X Y Z) := by
  unfold threeBlockXiIso'
  dict_closure_only [isCast_hexSVar₁, isCast_hexR, isCast_assocUnit, isCast_assocCounit, isCast_braidNat_id_fst,
    isCast_whiskerRightEquivCounit, isCast_syllepsis]

/-- `Ξ'_{X,Y,Z}` as a 2-cell is a cast. -/
theorem isCast_threeBlockXi' (X Y Z : B) : IsCast (threeBlockXi' X Y Z) :=
  isCast_threeBlockXiIso' X Y Z

/-- The (s1°) unit crossing `R•_I ⊙ b_{I,I} ≅ R•_I` is a cast: `β_I` (CSS.2(a), `isCast_braidUnitBetaIso`) whiskered, then `ρ_`. -/
theorem isCast_braidUnitRunitInvIso : IsCastIso (braidUnitRunitInvIso (B := B)) := by
  unfold braidUnitRunitInvIso
  exact (IsCastIso.whiskerLeftIso _ isCast_braidUnitBetaIso).trans (IsCastIso.rightUnitor _)

/-- The (s4°) unit crossing `b_{I,I} ⊙ R_I ≅ R_I` is a cast: `β_I` whiskered, then `λ_`. -/
theorem isCast_braidUnitRunitIso : IsCastIso (braidUnitRunitIso (B := B)) := by
  unfold braidUnitRunitIso
  exact (IsCastIso.whiskerRightIso isCast_braidUnitBetaIso _).trans (IsCastIso.leftUnitor _)

end Rows

end Cattrace.BraidedMonoidalBicategory

/-- The closure for the composites of `Cattrace.Paper.ThreeBlockCyclicShiftCompatMirror`: G4's `dict_closure_only` (`≪⊗≫` and the
coherence isos unfolded, then `apply_rules` with the structural closure) over the rows the (Σ°) factors need — `Ξ'`, `Θ^{mir}`, the
(w5°) rebracketings, the unit-end splits and crossings, the units and counits of `a`, and `braidNat` with an identity slot (QS.2). Needs
`Bicategory.Strict B` in scope (`letI := MonoidalBicategory.strict`). -/
macro "tbm_closure" : tactic => `(tactic| dict_closure_only [
  Cattrace.BraidedMonoidalBicategory.isCast_threeBlockXiIso', Cattrace.BraidedMonoidalBicategory.isCast_cyclicShiftMirrorBraid,
  Cattrace.MonoidalBicategory.isCast_rebracketPreMirror, Cattrace.MonoidalBicategory.isCast_rebracketPostAMirror,
  Cattrace.MonoidalBicategory.isCast_rebracketPostBMirror, Cattrace.MonoidalBicategory.isCast_runitInvUnitSplit,
  Cattrace.MonoidalBicategory.isCast_runitUnitMerge, Cattrace.BraidedMonoidalBicategory.isCast_braidUnitRunitInvIso,
  Cattrace.BraidedMonoidalBicategory.isCast_braidUnitRunitIso, Cattrace.MonoidalBicategory.isCast_assocUnit,
  Cattrace.MonoidalBicategory.isCast_assocCounit, Cattrace.BraidedMonoidalBicategory.isCast_braidNat_id_fst,
  Cattrace.BraidedMonoidalBicategory.isCast_braidNat_id_snd])
