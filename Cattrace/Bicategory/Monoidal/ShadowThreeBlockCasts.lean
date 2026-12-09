import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Paper.PairSwapWordEquationCastsK

/-!
# The cast layer of (O): the cast cells of `kappaLower`, `omegaTop` and `omegaBot` under the quasistrict fields

DAG node `lem_shadow_three_block_openings_agree_lower` (G3, 2026-10-30; the proof module is
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningsAgree`). Under the quasistrict ruling (`coord/changes/quasistrict.md`, the kit
`Cattrace.Bicategory.Monoidal.Quasistrict`) every cell of `κ^top ≫ ω^top` and `closedAssoc ≫ κ^bot ≫ ω^bot` is either a cast or one of the
Σ atoms (`k3`, `k10`, `w10`, `unitBlockMerge`, `tensorIdCompLeft`, `compTensorRightId`, `blockInterchange` at two generating events).
This module proves `IsCastIso` for every cast cell of the two sides, so that the proof module erases them (`IsCast.eq_eqToHom`,
`IsCastIso.inv`) and only the Σ atoms remain. G1's twin nodes (the upper openings `…Mirror`, the swaps) import it for the shared cells.

Contents (every statement proved, no postponed proof):
* §1 generic, namespace `MonoidalBicategory`: `isCast_lunitEquiv_inv_naturality` (the naturality 2-cell of `L•` is a cast; the `R•` form
  is G1's `isCast_runitEquiv_inv_naturality`), the tensorator at a pair with a cast slot and a general partner
  `isCast_tensor_mapComp_id_eqToHom`, `isCast_tensor_mapComp_eqToHom_id` (generalizing `isCast_tensor_mapComp_id_eqToHom_fst`,
  `isCast_tensor_mapComp_eqToHom_id_snd` of `NecklaceCasts.Tactic` from `𝟙` to any partner), T6 and T7 at a structural letter
  `isCast_tensorIdCompLeft_lunitInv`, `isCast_tensorIdCompLeft_assoc`, `isCast_tensorIdCompLeft_assocInv`,
  `isCast_tensorIdCompLeft_assocInv_tensorId`, `isCast_compTensorRightId_lunit`, `isCast_compTensorRightId_assoc`,
  `isCast_compTensorRightId_assocInv`, `isCast_compTensorRightId_assocInv_tensorId` (closed instances of G1's
  `isCast_tensorIdCompLeft_of_eq` / `isCast_compTensorRightId_of_eq`, usable as `apply_rules` leaves), and the two tensorators at `a•`
  of the strand shifts `isCast_tensor_mapComp_assocInv_fst`, `isCast_tensor_mapComp_assocInv_snd`.
* §2 (gone, 01:30Z): `isCast_pentagonInvPair` and the κ-cells `isCast_k2, k5, k6, k8, k9, k11, k12, k14, k16, k18` are G2's
  `Paper.PairSwapWordEquationCastsK` (landed 00:18Z, same statements and names) — imported, not restated.
* §3 cells of the openings, namespace `ShadowDatum`: `isCast_strandShiftSecond`, `isCast_strandShiftFirst` (`ShadowThreeBlockOpeningCells`),
  `isCast_k1` (`ShadowRearrangement`; the other κ-cells are G2's), `isCast_w1`, `isCast_w9`, `isCast_w11`, `isCast_w12` (`ShadowThreeBlockOpeningCells`),
  `isCast_evalTail`, `isCast_omegaBotRebracketFront`, `isCast_omegaBotRebracketBack` (`ShadowThreeBlockOpening`), `isCast_closedAssoc`
  (`ShadowThreeBlockNecklace`).
* the closure tactics `stbc_rules` (`apply_rules` at default transparency, for the small cells typed through `AdjEquiv.invApp`),
  `stbc_rules_r` and `stbc_rules_rr` (reducible transparency, depth 600, for the deep cells; `_rr` adds G2's rebracket leaves),
  `stbc_rules_shift` (the strand shifts: the `blockInterchange (a• …) f` leaves first).

Imported, not restated: `isCast_pentagonInvPair`, `isCast_k2`, `isCast_k5`, `isCast_k6`, `isCast_k8`, `isCast_k9`, `isCast_k11`, `isCast_k12`,
`isCast_k14`, `isCast_k16`, `isCast_k18` (G2's `Paper.PairSwapWordEquationCastsK`); `isCast_pentVar₁`, `isCast_pentVar₂`, `isCast_lunitInvUnitSplit`, `isCast_lunitUnitMerge`, `isCast_rebracketPre`,
`isCast_pentShiftRight`, `isCast_chiSimp`, `isCast_cancelInner`, `isCast_rebracketPostA`, `isCast_rebracketPostB` (G2's
`Paper.ThreeBlockCyclicShiftCompatCasts`, namespace `BraidedMonoidalBicategory`); `IsCastIso.coherence_*`, `IsCastIso.functor_mapIso`,
`isCast_blockInterchange_assocInv_fst`, `isCast_blockInterchange_assocInv_snd` (`NecklaceCasts.Tactic`, v2 of 2026-10-31 00:09Z: `_fst`
with the binders `(X Y Z : B) {W W' : B} (g : W ⟶ W')`); `isCast_blockUnitMerge`, `isCast_tensorIdCompRight`, `isCast_compTensorLeftId` (`NecklaceSigma.Tensorator`);
`isCast_leftCancel`, `isCast_rightCancel`, `isCast_unitorsAgreeIso` (`SlotUnitForms.XiCoreK5bS2bR_UnitPsi`); `eqToHom_tensorHom_id`,
`id_tensorHom_eqToHom`, `assoc_eqToHom`, `assocInv_eqToHom`, `lunit_eqToHom`, `lunitInv_eqToHom` (`Gray`); the rewrite forms
`IsCast.eq_eqToHom`, `IsCastIso.inv`, `IsCastIso.eq_eqToIso` (`Quasistrict`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The cast-iso rule set at default transparency: the kit's closure and atoms, the coherence glue of `≪⊗≫`; for the small cells
whose sub-isos are typed through `Pseudofunctor.AdjEquiv.invApp` (reducible matching fails there). -/
macro "stbc_rules" : tactic => `(tactic| apply_rules [IsCastIso.trans, IsCastIso.symm, IsCastIso.whiskerLeftIso,
  IsCastIso.whiskerRightIso, IsCastIso.refl, IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.associator,
  IsCastIso.eqToIso, IsCastIso.bicategoricalIsoComp, IsCastIso.coherence_refl, IsCastIso.coherence_whiskerLeft,
  IsCastIso.coherence_whiskerRight, IsCastIso.coherence_tensorRight, IsCastIso.coherence_tensorRight',
  IsCastIso.coherence_left, IsCastIso.coherence_left', IsCastIso.coherence_right, IsCastIso.coherence_right',
  IsCastIso.coherence_assoc, IsCastIso.coherence_assoc', IsCastIso.tensor_map₂_prod, isCast_mapId, isCast_tensorLeftComp,
  isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃, isCast_tensorIdLeft, isCast_tensorIdRight,
  isCast_assocUnit, isCast_assocCounit, isCast_lunitEquiv_unit, isCast_lunitEquiv_counit, isCast_runitEquiv_unit,
  isCast_runitEquiv_counit, isCast_leftTwoUnitor, isCast_middleTwoUnitor, isCast_rightTwoUnitor, isCast_pentagonator,
  isCast_lunitNat, isCast_runitNat, isCast_assocNat, isCast_assocInvNat, isCast_whiskerLeftEquivUnit,
  isCast_whiskerLeftEquivCounit, isCast_whiskerRightEquivUnit, isCast_whiskerRightEquivCounit, isCast_varSrcFirst,
  isCast_varTgtFirst, isCast_varSrcLast, isCast_varTgtLast, isCast_fullMate, isCast_compUnit₂, isCast_compCounit₂,
  isCast_pentRev, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_tensor_mapComp_cubical_fst,
  isCast_tensor_mapComp_cubical_snd, xqs_isCast_lunitInvTensor, xqs_isCast_lunitAssocInv, xqs_isCast_lunitInvNaturality,
  xqs_isCast_runitInvNaturality])

/-! ### §1 Generic: the naturality of `L•`, tensorators with a cast slot, T6 and T7 at a structural letter -/

namespace MonoidalBicategory

/-- The naturality 2-cell of `L•` at any 1-cell is a cast (GM2: `lunitEquiv` is the identity adjoint equivalence transported). -/
theorem isCast_lunitEquiv_inv_naturality {X X' : B} (f : X ⟶ X') : IsCastIso ((lunitEquiv B).inv.naturality f) := by
  rw [IsGrayMonoid.lunitEquiv_eq]; exact ⟨_, Pseudofunctor.AdjEquiv.castId_inv_naturality_hom _ _⟩

/-- The tensorator at `(U_X, eqToHom q), (f, h)` is a cast for any partner `(f, h)` (the interchanger at a cast is a cast, QS). -/
theorem isCast_tensor_mapComp_id_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (q : Y = Y') (h : Y' ⟶ Y'') :
    IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ eqToHom q) (f ×ₘ h)) := by
  rw [tensor_mapComp_eq_interchanger]
  exact (IsCastIso.eqToIso _).trans ((IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_interchanger_eqToHom_snd f q) _)).trans
    (IsCastIso.eqToIso _))
/-- The tensorator at `(g, f'), (eqToHom p, U_{Y'})` is a cast for any first pair `(g, f')`. -/
theorem isCast_tensor_mapComp_eqToHom_id {X X' X'' Y Y' : B} (g : X ⟶ X') (f' : Y ⟶ Y') (p : X' = X'') :
    IsCastIso ((tensorFun B).mapComp (g ×ₘ f') (eqToHom p ×ₘ 𝟙 Y')) := by
  rw [tensor_mapComp_eq_interchanger]
  exact (IsCastIso.eqToIso _).trans ((IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_interchanger_eqToHom_fst p f') _)).trans
    (IsCastIso.eqToIso _))

/-- T6 at `g = L•_I`: `tensorIdCompLeft f (lunitInv I) h` is a cast. -/
theorem isCast_tensorIdCompLeft_lunitInv {X X' Y : B} (f : X ⟶ X') (h : unitObj B ⊗ unitObj B ⟶ Y) :
    IsCastIso (tensorIdCompLeft f (lunitInv (unitObj B)) h) := by
  unfold tensorIdCompLeft; rw [lunitInv_eqToHom]
  exact (isCast_tensor_mapComp_id_eqToHom f _ h).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.refl _))
/-- T6 at `g = a•`: `tensorIdCompLeft f (assocInv Y Z W) h` is a cast. -/
theorem isCast_tensorIdCompLeft_assocInv {X X' Y Z W V : B} (f : X ⟶ X') (h : (Y ⊗ Z) ⊗ W ⟶ V) :
    IsCastIso (tensorIdCompLeft f (assocInv Y Z W) h) := by
  unfold tensorIdCompLeft; rw [assocInv_eqToHom]
  exact (isCast_tensor_mapComp_id_eqToHom f _ h).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.refl _))
/-- T6 at `g = a`: `tensorIdCompLeft f (assoc Y Z W) h` is a cast. -/
theorem isCast_tensorIdCompLeft_assoc {X X' Y Z W V : B} (f : X ⟶ X') (h : Y ⊗ (Z ⊗ W) ⟶ V) :
    IsCastIso (tensorIdCompLeft f (assoc Y Z W) h) := by
  unfold tensorIdCompLeft; rw [assoc_eqToHom]
  exact (isCast_tensor_mapComp_id_eqToHom f _ h).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.refl _))
/-- T6 at `g = a• ⊗ U_S`: `tensorIdCompLeft f (assocInv Y Z W ⊗ₘ 𝟙 S) h` is a cast. -/
theorem isCast_tensorIdCompLeft_assocInv_tensorId {X X' Y Z W S V : B} (f : X ⟶ X') (h : ((Y ⊗ Z) ⊗ W) ⊗ S ⟶ V) :
    IsCastIso (tensorIdCompLeft f (assocInv Y Z W ⊗ₘ 𝟙 S) h) := by
  unfold tensorIdCompLeft; rw [assocInv_eqToHom, eqToHom_tensorHom_id]
  exact (isCast_tensor_mapComp_id_eqToHom f _ h).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.refl _))

/-- T7 at `h = L_I`: `compTensorRightId f g (lunit I)` is a cast. -/
theorem isCast_compTensorRightId_lunit {X X' Y : B} (f : X ⟶ X') (g : Y ⟶ unitObj B ⊗ unitObj B) :
    IsCastIso (compTensorRightId f g (lunit (unitObj B))) := by
  unfold compTensorRightId; rw [lunit_eqToHom]
  exact (isCast_tensor_mapComp_eqToHom_id g f _).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.rightUnitor f))
/-- T7 at `h = a•`: `compTensorRightId f g (assocInv Y Z W)` is a cast. -/
theorem isCast_compTensorRightId_assocInv {X X' Y Z W V : B} (f : X ⟶ X') (g : V ⟶ Y ⊗ (Z ⊗ W)) :
    IsCastIso (compTensorRightId f g (assocInv Y Z W)) := by
  unfold compTensorRightId; rw [assocInv_eqToHom]
  exact (isCast_tensor_mapComp_eqToHom_id g f _).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.rightUnitor f))
/-- T7 at `h = a`: `compTensorRightId f g (assoc Y Z W)` is a cast. -/
theorem isCast_compTensorRightId_assoc {X X' Y Z W V : B} (f : X ⟶ X') (g : V ⟶ (Y ⊗ Z) ⊗ W) :
    IsCastIso (compTensorRightId f g (assoc Y Z W)) := by
  unfold compTensorRightId; rw [assoc_eqToHom]
  exact (isCast_tensor_mapComp_eqToHom_id g f _).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.rightUnitor f))
/-- T7 at `h = a• ⊗ U_S`: `compTensorRightId f g (assocInv Y Z W ⊗ₘ 𝟙 S)` is a cast. -/
theorem isCast_compTensorRightId_assocInv_tensorId {X X' Y Z W S V : B} (f : X ⟶ X') (g : V ⟶ (Y ⊗ (Z ⊗ W)) ⊗ S) :
    IsCastIso (compTensorRightId f g (assocInv Y Z W ⊗ₘ 𝟙 S)) := by
  unfold compTensorRightId; rw [assocInv_eqToHom, eqToHom_tensorHom_id]
  exact (isCast_tensor_mapComp_eqToHom_id g f _).symm.trans (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.rightUnitor f))

/-- The tensorator `(U, f), (a•, U)` of the strand shifts is a cast (`a•` is `eqToHom`). -/
theorem isCast_tensor_mapComp_assocInv_fst {X X' Y Y' W : B} (f : W ⟶ Y) :
    IsCastIso ((tensorFun B).mapComp (𝟙 (X' ⊗ (X ⊗ Y')) ×ₘ f) (assocInv X' X Y' ×ₘ 𝟙 Y)) := by
  rw [assocInv_eqToHom]; exact isCast_tensor_mapComp_eqToHom_id _ _ _
/-- The tensorator `(f, U), (U, a•)` of the strand shifts is a cast (cubical, GM3). -/
theorem isCast_tensor_mapComp_assocInv_snd {X X' Y Y' W : B} (f : W ⟶ Y) :
    IsCastIso ((tensorFun B).mapComp (f ×ₘ 𝟙 (X' ⊗ (X ⊗ Y'))) (𝟙 Y ×ₘ assocInv X' X Y')) :=
  isCast_tensor_mapComp_cubical_snd _ _ _

end MonoidalBicategory


/-- The rule set at reducible transparency and depth 600, for the deep cells: structure first, then the kit's atoms and the leaves
of §1 and §2 (`isCast_pentVar₁/₂` are G2's `ThreeBlockCyclicShiftCompatCasts`; `isCast_blockUnitMerge`, `isCast_tensorIdCompRight`,
`isCast_compTensorLeftId` the Tensorator's; `isCast_unitorsAgreeIso` is `XiCoreK5bS2bR_UnitPsi`'s). -/
macro "stbc_rules_r" : tactic => `(tactic| apply_rules (maxDepth := 600) (transparency := .reducible) [IsCastIso.trans, IsCastIso.symm,
  IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.refl,
  IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.associator, IsCastIso.eqToIso, IsCastIso.bicategoricalIsoComp,
  IsCastIso.coherence_refl, IsCastIso.coherence_whiskerLeft, IsCastIso.coherence_whiskerRight, IsCastIso.coherence_tensorRight,
  IsCastIso.coherence_tensorRight', IsCastIso.coherence_left, IsCastIso.coherence_left', IsCastIso.coherence_right,
  IsCastIso.coherence_right', IsCastIso.coherence_assoc, IsCastIso.coherence_assoc', IsCastIso.tensor_map₂_prod,
  isCast_mapId, isCast_tensorLeftComp, isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃,
  isCast_tensorIdLeft, isCast_tensorIdRight, isCast_assocUnit, isCast_assocCounit, isCast_lunitEquiv_unit,
  isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_leftTwoUnitor, isCast_middleTwoUnitor,
  isCast_rightTwoUnitor, isCast_pentagonator, isCast_lunitNat, isCast_runitNat, isCast_assocNat, isCast_assocInvNat,
  isCast_pentRev, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_tensor_mapComp_cubical_fst,
  isCast_tensor_mapComp_cubical_snd, xqs_isCast_lunitInvTensor, isCast_lunitEquiv_inv_naturality, isCast_pentVar₁,
  isCast_pentVar₂, isCast_pentagonInvPair, isCast_blockUnitMerge, isCast_tensorIdCompRight, isCast_compTensorLeftId,
  isCast_unitorsAgreeIso, isCast_tensorIdCompLeft_lunitInv, isCast_compTensorRightId_lunit])


/-- `stbc_rules_r` with G2's rebracket leaves `isCast_pentShiftRight`, `isCast_chiSimp`, `isCast_cancelInner`. -/
macro "stbc_rules_rr" : tactic => `(tactic| apply_rules (maxDepth := 600) (transparency := .reducible) [IsCastIso.trans, IsCastIso.symm,
  IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.refl,
  IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.associator, IsCastIso.eqToIso, IsCastIso.bicategoricalIsoComp,
  IsCastIso.coherence_refl, IsCastIso.coherence_whiskerLeft, IsCastIso.coherence_whiskerRight, IsCastIso.coherence_tensorRight,
  IsCastIso.coherence_tensorRight', IsCastIso.coherence_left, IsCastIso.coherence_left', IsCastIso.coherence_right,
  IsCastIso.coherence_right', IsCastIso.coherence_assoc, IsCastIso.coherence_assoc', IsCastIso.tensor_map₂_prod,
  isCast_mapId, isCast_tensorLeftComp, isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃,
  isCast_tensorIdLeft, isCast_tensorIdRight, isCast_assocUnit, isCast_assocCounit, isCast_lunitEquiv_unit,
  isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_leftTwoUnitor, isCast_middleTwoUnitor,
  isCast_rightTwoUnitor, isCast_pentagonator, isCast_lunitNat, isCast_runitNat, isCast_assocNat, isCast_assocInvNat,
  isCast_pentRev, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_tensor_mapComp_cubical_fst,
  isCast_tensor_mapComp_cubical_snd, xqs_isCast_lunitInvTensor, isCast_lunitEquiv_inv_naturality, isCast_pentVar₁,
  isCast_pentVar₂, isCast_pentagonInvPair, isCast_blockUnitMerge, isCast_tensorIdCompRight, isCast_compTensorLeftId,
  isCast_unitorsAgreeIso, isCast_tensorIdCompLeft_lunitInv, isCast_compTensorRightId_lunit, isCast_pentShiftRight,
  isCast_chiSimp, isCast_cancelInner])


/-- The rule set of the strand shifts: their one weak-looking cell `blockInterchange (a• …) f` is a cast
(`isCast_blockInterchange_assocInv_fst/snd` of `NecklaceCasts.Tactic`) and must be matched before `IsCastIso.trans` unfolds it. -/
macro "stbc_rules_shift" : tactic => `(tactic| apply_rules (maxDepth := 600) (transparency := .reducible) [isCast_blockInterchange_assocInv_fst,
  isCast_blockInterchange_assocInv_snd, IsCastIso.trans, IsCastIso.symm, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.refl,
  IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.associator, IsCastIso.eqToIso, IsCastIso.bicategoricalIsoComp,
  IsCastIso.coherence_refl, IsCastIso.coherence_whiskerLeft, IsCastIso.coherence_whiskerRight, IsCastIso.coherence_tensorRight,
  IsCastIso.coherence_tensorRight', IsCastIso.coherence_left, IsCastIso.coherence_left', IsCastIso.coherence_right,
  IsCastIso.coherence_right', IsCastIso.coherence_assoc, IsCastIso.coherence_assoc', IsCastIso.tensor_map₂_prod, isCast_assocInvNat,
  isCast_assocNat, isCast_braidNat_id_snd, isCast_braidNat_id_fst, isCast_tensorIdLeft, isCast_tensorIdRight, isCast_tensorRightComp,
  isCast_tensorLeftComp, isCast_mapId])

/-! ### §3 The cells of the openings -/

namespace ShadowDatum

set_option maxHeartbeats 1000000 in
/-- The strand shift of the second strand is a cast. -/
theorem isCast_strandShiftSecond (X X' Y Y' Z : B) (f : Z ⟶ Y) : IsCastIso (strandShiftSecond X X' Y Y' Z f) := by
  unfold strandShiftSecond; stbc_rules_shift
set_option maxHeartbeats 1000000 in
/-- The strand shift of the first strand is a cast. -/
theorem isCast_strandShiftFirst (X X' Y Y' Z : B) (f : Z ⟶ X) : IsCastIso (strandShiftFirst X X' Y Y' Z f) := by
  unfold strandShiftFirst; stbc_rules_shift

section Kappa
variable {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- (k1): the regrouping of the box into its whiskered factors is a cast. -/
theorem isCast_k1 : IsCastIso (k1 dR dS M N) := by unfold k1; stbc_rules_r

/-- (w1) of the inner opening: a cast. -/
theorem isCast_w1 {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    IsCastIso (w1 dX dY M N) := by unfold w1; stbc_rules_r
/-- (w9) of the inner opening: a cast. -/
theorem isCast_w9 {X Y Z : B} (dX : ShadowDatum .lower X) (N : Y ⟶ Z) : IsCastIso (w9 dX N) := by unfold w9; stbc_rules_r
/-- (w11) of the inner opening: a cast. -/
theorem isCast_w11 {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    IsCastIso (w11 dX dY N) := by unfold w11; stbc_rules_r
/-- (w12) of the inner opening: a cast. -/
theorem isCast_w12 {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    IsCastIso (w12 dX dY N) := by unfold w12; stbc_rules_r

end Kappa

section ThreeBlock
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P)
  (Q : P ⟶ R)

/-- The evaluation tail of `omegaTop` is a cast (its leaves are `lunitUnitMerge`s). -/
theorem isCast_evalTail : IsCastIso (evalTail dR dS dP) := by
  unfold evalTail; stbc_rules_r; exact isCast_lunitUnitMerge
/-- The closed-form reassociation `closedAssoc` is a cast (the shadow functor applied to a cast). -/
theorem isCast_closedAssoc : IsCastIso (closedAssoc dR dS dP M N Q) := by
  unfold closedAssoc; exact IsCastIso.functor_mapIso _ (by stbc_rules)
/-- The front rebracketing of `omegaBot` is a cast (leaves `lunitInvUnitSplit`, `rebracketPre`). -/
theorem isCast_omegaBotRebracketFront : IsCastIso (omegaBotRebracketFront dR dS dP M N Q) := by
  unfold omegaBotRebracketFront; stbc_rules_rr <;> first | exact isCast_lunitInvUnitSplit | exact isCast_rebracketPre _ _ _ _ _
/-- The back rebracketing of `omegaBot` is a cast (leaves `rebracketPostA`, `rebracketPostB`). -/
theorem isCast_omegaBotRebracketBack : IsCastIso (omegaBotRebracketBack dR dS dP M N Q) := by
  unfold omegaBotRebracketBack; stbc_rules_rr <;> first | exact isCast_rebracketPostA _ _ _ _ _ _ | exact isCast_rebracketPostB _ _ _ _ _ _

end ThreeBlock
end ShadowDatum

end Cattrace
