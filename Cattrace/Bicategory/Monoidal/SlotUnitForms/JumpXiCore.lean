import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiAssembly
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop

/-!
# The one-strand Ξ-stretch core (L1''₁) and the one-strand transport bricks

`insOne E T = λ•_T ⊙ (E ⊗ U_T)` inserts a one-strand source `E : I → v` on `T`; `insOneBottomPast`, `insOneRegroupCore`,
`insOneRegroup` are its naturality and regroup cells, `srcAcrossBlockOne E w₁ w₄` the brick carrying `U_{w₁} ⊗ ins E`
back across the block crossing `⟦Z ▷ (w₁ w₄)⟧` (which grows to `⟦Z ▷ (w₁ v w₄)⟧`), and `srcAcrossBlockOneT` its stacked
twin on `srcAcrossCore` with the end letters `srcAcrossBlockOneT_h₁/h₇`.

**L1''₁** (`jumpsUnderSource_eq_srcAcross₁`, proved): a pair `S` jumps under `w₄` and `w₁`, the two crossings merge
(`mergeTop₂`), the one-strand source `E` is carried across the block crossing and `S`'s insertion passes `E`; this equals
`E` past `S` on top, then `S` jumping under `w₄`, `v`, `w₁` with the merges at `(v, w₄)` and `(w₁; v ⊗ w₄)`. JumpBundle v2
(`SlotUnitForms.JumpXiStretch`) derives L1'' from it at `v = v₁ ⊗ v₂` (L1 bundles the jumps under `v₂, v₁`, the transports
`xiL_transport`/`xiR_transport` move the `E`-letter, `mergeTop_assoc` reorders the merges); `lem_gamma1_slot_eq_xi_core_1`
(`g1eAXiCore1`) is L1'' spliced into γ₁'s word.

**L1''₁(T)** (`jumpsUnderSource_eq_srcAcrossT₁`), the stacked twin (pair at depth 2 below the stacking `T = Tw.eval`, every
crossing carrying `T`), is proved in `SlotUnitForms.JumpXiCoreT` (G2, a7c52, G4, G1), which imports this module.

Authors: statements, vocabulary and bricks G3 (frozen 2026-10-26 09:30Z as `JumpXiCore_stmt.lean`); the proof of L1''₁
G2 (`JumpXiCore_stmt_split.lean`, md5 9a37f46a7ec48af30da25517fff3f200): body `xiCore₁_assembly`, on the naturality
route — the left side is the nested top jump `nestedJumpTop w₁ w₄ S` (`SlotUnitForms.JumpNaturality`), i.e. the top jump
of the bundle `w₁ ⊗ w₄` (`nestedJumpTop_eq`, `mergedJumpTop_eq_jumpUnderTop`); the brick is the regroup block
(`insOneRegroup`, `assocNat`) followed by the naturality letters of `crossTop` (`braidNat`, `tensorIdLeft`, `assocInvNat`);
the regroup block is exchanged past the top jump, which is natural along `G₁ = U_{w₁} ⊗ ins E` (`jumpUnderTop_modif_eq`,
from `jumpUnderCell_isModif` and `assocUnit_isModif`); the source side is `tlComp₂₂ (insOneBottomPast E (srcTop w₄ S))`
followed by the two un-nestings (`srcSide_lift`, from `srcSide_core`: `blockInterchange_rightIns_isModif`,
`lunitInvTensor_isModif`, `lunitInvNaturality_runitInv_eq`, `counitCarry_eq`, `assocCounit_carry`), and the right side
bundles to the two un-nestings followed by the top jump of `w₁ ⊗ (v ⊗ w₄)` (`rhsNested_hom_eq`: `nestedJumpTop_eq`
twice, `mergeTop₃_eq_mergeTop₂`, `tlComp₁₂_nested`). The generic half is the part `SlotUnitForms.JumpXiAssembly`.
Closure of `jumpsUnderSource_eq_srcAcross₁` (G2's scan, 2026-10-26 13:20Z): `sorryAx` only through the bookkeeping node
`lem_3_fold_braid_compat_assoc_bookkeeping` (`Cell.eval_unique`, `threeFoldBraid_quasistrictBookkeeping`, via the merges'
`rebr`) and `braidUnitInvZeta_tensor` (`lem_braiding_unit_inv_zeta_tensor`, via `jumpUnderCell_tensor`); `srcSide_core`,
`srcSide_lift` use the standard axioms only.
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section OneStrand

variable {v : B} (E : unitObj B ⟶ v)

/-- The insertion of a one-strand source `E : I ⟶ v` at the top of `T`. -/
abbrev insOne (T : B) : T ⟶ v ⊗ T := lunitInv T ≫ (E ⊗ₘ 𝟙 T)

/-- A one-strand insertion is natural in the strand (`lunitInvNaturality`, `blockInterchange`). -/
def insOneBottomPast {R R' : B} (G : R ⟶ R') : G ≫ insOne E R' ≅ insOne E R ≫ (𝟙 v ⊗ₘ G) :=
  compNat (lunitInvNaturality G) (blockInterchange E G)

/-- The core of the one-strand regroup: `E` inserted on `r ⊗ T` followed by `a•_{v,r,T}` is `E` inserted on `r`, whiskered by
`U_T` (`tensorIdRight E r T` backwards, `(assocInvNat E U_r U_T).symm`, `lunitInvTensor r T` backwards, `tensorRightComp`). -/
def insOneRegroupCore (r T : B) : insOne E (r ⊗ T) ≫ assocInv v r T ≅ insOne E r ⊗ₘ 𝟙 T :=
  ((tensorRightComp (lunitInv r) (E ⊗ₘ 𝟙 r) T).symm ≪⊗≫
    whiskerRightIso (lunitInvTensor r T) ((E ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T) ≪⊗≫
    whiskerLeftIso (lunitInv (r ⊗ T)) (assocInvNat E (𝟙 r) (𝟙 T)).symm ≪⊗≫
    whiskerLeftIso (lunitInv (r ⊗ T)) (whiskerRightIso (tensorIdRight E r T) (assocInv v r T)) ≪⊗≫
    Iso.refl _).symm

/-- A one-strand insertion on `r ⊗ T` regroups to the insertion on `r` whiskered by `U_T` followed by `a_{v,r,T}`: the
counit of `a_{v,r,T}` inserted, then `insOneRegroupCore` (the one-strand `srcRegroup`, with the same letters and no pentagon). -/
def insOneRegroup (r T : B) : insOne E (r ⊗ T) ≅ (insOne E r ⊗ₘ 𝟙 T) ≫ assoc v r T :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit v r T).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (insOneRegroupCore E r T) (assoc v r T)

/-- The transport brick of a one-strand source across the block crossing `⟦Z ▷ (w₁ w₄)⟧`: `E` inserted above `w₄`
after the crossing is `E` inserted before it, the crossing growing to `⟦Z ▷ (w₁ v w₄)⟧` — `braidNat (𝟙 Z) (U_{w₁} ⊗ ins E)`
with the coherence of `assocInvNat`, `tensorIdLeft`, `assocNat U_{w₁} (ins E) U_Z` and `insOneRegroup`
(the one-strand twin of `srcAcrossBlock₂`). -/
def srcAcrossBlockOne {z₁ z₂ : B} (w₁ w₄ : B) :
    crossBlock₂ z₁ z₂ w₁ w₄ ≫ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂))) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ insOne E w₄))) ≫ crossBlock₃ z₁ z₂ w₁ v w₄ :=
  (compNat (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 w₁ ⊗ₘ insOne E w₄) ≪≫
      whiskerLeftIso (assocInv z₁ z₂ (w₁ ⊗ w₄)) (tensorIdLeft z₁ z₂ (𝟙 w₁ ⊗ₘ insOne E w₄)))
    (compNat (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄))
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (z₁ ⊗ z₂))) (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ z₂)) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assoc w₁ w₄ (z₁ ⊗ z₂)) (tlComp₂₁ w₁ (insOneRegroup E w₄ (z₁ ⊗ z₂)).symm)))).symm

section SrcSide

variable (w₄ : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "zZ" => (z₁ ⊗ z₂)
local notation "sT₄" => (runitInv w₄ ≫ (𝟙 w₄ ⊗ₘ S))
local notation "L₄" => (lunitInv w₄)
local notation "Eb" => (E ⊗ₘ 𝟙 w₄)
local notation "R₄" => (runitInv w₄)
local notation "S₄" => (𝟙 w₄ ⊗ₘ S)
local notation "LZ" => (lunitInv (w₄ ⊗ (z₁ ⊗ z₂)))
local notation "EZ" => (E ⊗ₘ 𝟙 (w₄ ⊗ (z₁ ⊗ z₂)))
local notation "aV" => (assoc v w₄ (z₁ ⊗ z₂))
local notation "aiV" => (assocInv v w₄ (z₁ ⊗ z₂))
local notation "Rt" => (runitInv (v ⊗ w₄))
local notation "St" => (𝟙 (v ⊗ w₄) ⊗ₘ S)
local notation "aI" => (assoc (unitObj B) w₄ (z₁ ⊗ z₂))
local notation "aiI" => (assocInv (unitObj B) w₄ (z₁ ⊗ z₂))
local notation "RI" => (runitInv (unitObj B ⊗ w₄))
local notation "SI" => (𝟙 (unitObj B ⊗ w₄) ⊗ₘ S)
local notation "tIUv" => (topInsertUnnest' v w₄ S)
local notation "tIUI" => (topInsertUnnest' (unitObj B) w₄ S)
local notation "lINS" => (lunitInvNaturality (𝟙 w₄ ⊗ₘ S))
local notation "lINR" => (lunitInvNaturality (runitInv w₄))
local notation "tlcI" => (tensorLeftComp (unitObj B) (runitInv w₄) (𝟙 w₄ ⊗ₘ S))
local notation "rITI" => (runitInvTensor (unitObj B) w₄)
local notation "aNI" => (assocNat (𝟙 (unitObj B)) (𝟙 w₄) S)
local notation "aINI" => (assocInvNat (𝟙 (unitObj B)) (𝟙 w₄) S)
local notation "tILI" => (tensorIdLeft (unitObj B) w₄ S)
local notation "tIRE" => (tensorIdRight E w₄ (z₁ ⊗ z₂))
local notation "aNE" => (assocNat E (𝟙 w₄) (𝟙 (z₁ ⊗ z₂)))
local notation "aINE" => (assocInvNat E (𝟙 w₄) (𝟙 (z₁ ⊗ z₂)))
local notation "bIEb" => (blockInterchange (E ⊗ₘ 𝟙 w₄) S)
local notation "bIL" => (blockInterchange (lunitInv w₄) S)
local notation "rINEb" => (runitInvNaturality (E ⊗ₘ 𝟙 w₄))
local notation "rINL" => (runitInvNaturality (lunitInv w₄))
local notation "lITZ" => (lunitInvTensor w₄ (z₁ ⊗ z₂))
local notation "lITI" => (lunitInvTensor w₄ (unitObj B))
local notation "εV" => (assocCounit v w₄ (z₁ ⊗ z₂))
local notation "εZI" => (assocCounit (unitObj B) w₄ (z₁ ⊗ z₂))
local notation "εII" => (assocCounit (unitObj B) w₄ (unitObj B))
local notation "tRCZ" => (tensorRightComp (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (z₁ ⊗ z₂))
local notation "tRCI" => (tensorRightComp (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (unitObj B))
local notation "LwI" => (lunitInv (w₄ ⊗ unitObj B))
local notation "aII" => (assoc (unitObj B) w₄ (unitObj B))
local notation "aiII" => (assocInv (unitObj B) w₄ (unitObj B))
local notation "Lb" => (lunitInv w₄ ⊗ₘ 𝟙 (unitObj B))
local notation "LbZ" => (lunitInv w₄ ⊗ₘ 𝟙 (z₁ ⊗ z₂))
local notation "EbI" => ((E ⊗ₘ 𝟙 w₄) ⊗ₘ 𝟙 (unitObj B))
local notation "EbZ" => ((E ⊗ₘ 𝟙 w₄) ⊗ₘ 𝟙 (z₁ ⊗ z₂))
local notation "XE" => (E ⊗ₘ (𝟙 w₄ ⊗ₘ 𝟙 (z₁ ⊗ z₂)))
local notation "TI" => (𝟙 (unitObj B) ⊗ₘ (𝟙 w₄ ⊗ₘ S))
local notation "YI" => ((𝟙 (unitObj B) ⊗ₘ 𝟙 w₄) ⊗ₘ S)

set_option maxHeartbeats 2000000 in
/-- **The source side of L1''₁ (Src₀)**: `E` inserted at the bottom of `w₄` and `S` inserted on top of `w₄` commute: moving
`S`'s insertion past `E`'s (`insOneBottomPast`) and un-nesting it (`topInsertUnnest'`) is regrouping `E`'s insertion
(`insOneRegroup`) and moving it past `S`'s (`srcBottomPastR`). -/
theorem srcSide_core :
    (insOneBottomPast E (sT₄)).hom ⊗≫ insOne E w₄ ◁ ((tIUv).hom ≫ (α_ Rt St aV).inv) ⊗≫
        𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) =
      sT₄ ◁ (insOneRegroup E w₄ zZ).hom ⊗≫ (srcBottomPastR S (insOne E w₄)).inv ▷ aV ⊗≫
        𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
  -- (I1) the interchange of `E` with the nested right insertion, un-nested (`blockInterchange_rightIns_isModif`)
  have hI1 : (blockInterchange E (sT₄)).hom ≫ Eb ◁ (tIUv).hom =
      (tIUI).hom ▷ EZ ≫
        (compNat (runitInvNaturality Eb) (compNat (blockInterchange Eb S).symm
          (assocNat E (𝟙 w₄) (𝟙 zZ) ≪≫ whiskerLeftIso aI (tensorIdRight E w₄ zZ)))).inv := by
    have h : Eb ◁ (tIUv).hom ≫ (compNat (runitInvNaturality Eb) (compNat (blockInterchange Eb S).symm
          (assocNat E (𝟙 w₄) (𝟙 zZ) ≪≫ whiskerLeftIso aI (tensorIdRight E w₄ zZ)))).hom =
        (blockInterchange E (sT₄)).inv ≫ (tIUI).hom ▷ EZ := blockInterchange_rightIns_isModif E w₄ S
    rw [Iso.eq_comp_inv, Category.assoc, h, Iso.hom_inv_id_assoc]
  -- (I4) `L•` past the top insertion letter `U_{w₄} ⊗ S` (`lunitInvTensor_isModif`)
  have hI4 : (compNat (lunitInvNaturality S₄) (slotKappaInv (unitObj B) w₄ S)).hom =
      S₄ ◁ (lunitInvTensor w₄ zZ).inv ≫ (blockInterchange L₄ S).hom ≫ (lunitInvTensor w₄ (unitObj B)).hom ▷ SI := by
    have h : S₄ ◁ (lunitInvTensor w₄ zZ).hom ≫ (compNat (lunitInvNaturality S₄) (slotKappaInv (unitObj B) w₄ S)).hom =
        (blockInterchange L₄ S).hom ≫ (lunitInvTensor w₄ (unitObj B)).hom ▷ SI := lunitInvTensor_isModif w₄ S
    rw [← h]
    simp only [whiskerLeft_inv_hom_assoc]
  -- the counit of `a_{I,w₄,−}` carried along `S` (`counitCarry_eq`), solved for the inverse naturality of `a`
  have hCC : (λ_ TI).inv ≫ (εII).inv ▷ TI ≫ (α_ aiII aII TI).hom ≫ aiII ◁ (aNI).inv =
      (ρ_ TI).inv ≫ TI ◁ (εZI).inv ≫ (α_ TI aiI aI).inv ≫ (aINI).hom ▷ aI ≫ (α_ aiII YI aI).hom := by
    have cc := counitCarry_eq (unitObj B) w₄ S
    rw [← cancel_mono ((α_ aiII YI aI).inv ≫ (aINI).inv ▷ aI ≫ (α_ TI aiI aI).hom)]
    simp only [Category.assoc]
    rw [cc]
    simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  have hI4' : (α_ S₄ LZ aiI).inv ≫ (lINS).hom ▷ aiI ≫ (α_ LwI TI aiI).hom ≫
      LwI ◁ ((aINI).hom ≫ aiII ◁ (tILI).hom) ≫ (α_ LwI aiII SI).inv =
      S₄ ◁ (lITZ).inv ≫ (bIL).hom ≫ (lITI).hom ▷ SI := by
    have h := hI4
    simp only [compNat_hom, slotKappaInv, Iso.trans_hom, whiskerLeftIso_hom] at h
    exact h
  -- the counit of `a_{−,w₄,zZ}` carried along `E` (`assocCounit_carry`), solved for the naturality of `a•`
  have hCCE : (ρ_ XE).inv ≫ XE ◁ (εV).inv ≫ (α_ XE aiV aV).inv ≫ (aINE).hom ▷ aV ≫ (α_ aiI EbZ aV).hom =
      (λ_ XE).inv ≫ (εZI).inv ▷ XE ≫ (α_ aiI aI XE).hom ≫ aiI ◁ (aNE).inv := by
    have cc := assocCounit_carry E (𝟙 w₄) (𝟙 zZ)
    symm
    rw [← cancel_mono ((α_ aiI EbZ aV).inv ≫ (aINE).inv ▷ aV ≫ (α_ XE aiV aV).hom)]
    simp only [Category.assoc]
    rw [cc]
    simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [insOneBottomPast, insOneRegroup, insOneRegroupCore, srcBottomPastR, runitInvNaturality_comp,
    blockInterchange_comp_left, lunitInvNaturality_comp]
  simp only [compNat, squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, bicategoricalIsoComp,
    bicategoricalComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp,
    comp_whiskerRight, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lunitInvNaturality S₄).hom ▷ EZ ⊗≫
          (lunitInvNaturality R₄).hom ▷ (𝟙 (unitObj B) ⊗ₘ S₄) ▷ EZ ⊗≫
          L₄ ◁ ((tensorLeftComp (unitObj B) R₄ S₄).hom ▷ EZ) ⊗≫
          L₄ ◁ ((blockInterchange E (sT₄)).hom ≫ Eb ◁ (tIUv).hom) ⊗≫
          𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lunitInvNaturality S₄).hom ▷ EZ ⊗≫
          (lunitInvNaturality R₄).hom ▷ (𝟙 (unitObj B) ⊗ₘ S₄) ▷ EZ ⊗≫
          L₄ ◁ ((tensorLeftComp (unitObj B) R₄ S₄).hom ▷ EZ) ⊗≫
          L₄ ◁ ((tIUI).hom ▷ EZ ≫
            (compNat (runitInvNaturality Eb) (compNat (blockInterchange Eb S).symm
              (assocNat E (𝟙 w₄) (𝟙 zZ) ≪≫ whiskerLeftIso aI (tensorIdRight E w₄ zZ)))).inv) ⊗≫
          𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [hI1]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫ (lINR).hom ▷ TI ▷ EZ ⊗≫
          L₄ ◁ (((tlcI).hom ≫ (tlcI).inv) ▷ EZ) ⊗≫ L₄ ◁ ((rITI).hom ▷ TI ▷ EZ) ⊗≫
          L₄ ◁ RI ◁ ((aNI).inv ▷ EZ) ⊗≫ L₄ ◁ RI ◁ ((tILI).hom ▷ aI ▷ EZ) ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [topInsertUnnest']
        simp only [compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫ (lINR).hom ▷ TI ▷ EZ ⊗≫
          L₄ ◁ ((rITI).hom ▷ TI ▷ EZ) ⊗≫
          L₄ ◁ RI ◁ ((aNI).inv ▷ EZ) ⊗≫ L₄ ◁ RI ◁ ((tILI).hom ▷ aI ▷ EZ) ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫
          R₄ ◁ (LwI ◁ (εII).inv) ▷ TI ▷ EZ ⊗≫ R₄ ◁ ((lITI).inv ▷ aII) ▷ TI ▷ EZ ⊗≫
          (rINL).inv ▷ aII ▷ TI ▷ EZ ⊗≫ L₄ ◁ (((rITI).inv ≫ (rITI).hom) ▷ TI ▷ EZ) ⊗≫
          L₄ ◁ RI ◁ ((aNI).inv ▷ EZ) ⊗≫ L₄ ◁ RI ◁ ((tILI).hom ▷ aI ▷ EZ) ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [lunitInvNaturality_runitInv_eq]
        simp only [lunitInvTensor', varTgtLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
          Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫
          R₄ ◁ (LwI ◁ (εII).inv) ▷ TI ▷ EZ ⊗≫ R₄ ◁ ((lITI).inv ▷ aII) ▷ TI ▷ EZ ⊗≫
          ((rINL).inv ▷ (aII ≫ TI) ≫ (L₄ ≫ RI) ◁ ((aNI).inv ≫ (tILI).hom ▷ aI)) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        simp only [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫
          R₄ ◁ (LwI ◁ (εII).inv) ▷ TI ▷ EZ ⊗≫
          R₄ ◁ ((lITI).inv ▷ (aII ≫ TI) ≫ Lb ◁ ((aNI).inv ≫ (tILI).hom ▷ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ ((λ_ TI).inv ≫ (εII).inv ▷ TI ≫ (α_ aiII aII TI).hom ≫ aiII ◁ (aNI).inv) ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ aiII ◁ ((tILI).hom ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((lITI).inv ▷ (SI ≫ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ (lINS).hom ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ ((ρ_ TI).inv ≫ TI ◁ (εZI).inv ≫ (α_ TI aiI aI).inv ≫ (aINI).hom ▷ aI ≫
            (α_ aiII YI aI).hom) ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ aiII ◁ ((tILI).hom ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((lITI).inv ▷ (SI ≫ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [hCC]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          R₄ ◁ ((lINS).hom ▷ 𝟙 (unitObj B ⊗ (w₄ ⊗ zZ)) ≫ (LwI ≫ TI) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ ((α_ TI aiI aI).inv ≫ (aINI).hom ▷ aI ≫ (α_ aiII YI aI).hom) ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ aiII ◁ ((tILI).hom ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((lITI).inv ▷ (SI ≫ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv ≫ (lINS).hom ▷ (aiI ≫ aI)) ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ ((α_ TI aiI aI).inv ≫ (aINI).hom ▷ aI ≫ (α_ aiII YI aI).hom) ▷ EZ ⊗≫
          R₄ ◁ LwI ◁ aiII ◁ ((tILI).hom ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((lITI).inv ▷ (SI ≫ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [← whisker_exchange]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (((α_ S₄ LZ aiI).inv ≫ (lINS).hom ▷ aiI ≫ (α_ LwI TI aiI).hom ≫
            LwI ◁ ((aINI).hom ≫ aiII ◁ (tILI).hom) ≫ (α_ LwI aiII SI).inv) ▷ aI) ▷ EZ ⊗≫
          R₄ ◁ ((lITI).inv ▷ (SI ≫ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ ((S₄ ◁ (lITZ).inv ≫ (bIL).hom ≫ (lITI).hom ▷ SI) ▷ aI) ▷ EZ ⊗≫
          R₄ ◁ ((lITI).inv ▷ (SI ≫ aI)) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [hI4']
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (S₄ ◁ (lITZ).inv ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((bIL).hom ▷ aI) ▷ EZ ⊗≫
          R₄ ◁ (((lITI).hom ≫ (lITI).inv) ▷ SI ▷ aI) ▷ EZ ⊗≫
          (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫ L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (S₄ ◁ (lITZ).inv ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((bIL).hom ▷ aI) ▷ EZ ⊗≫ (rINL).inv ▷ (SI ≫ aI) ▷ EZ ⊗≫
          L₄ ◁ RI ◁ SI ◁ aI ◁ (tIRE).inv ⊗≫ L₄ ◁ RI ◁ SI ◁ (aNE).inv ⊗≫ L₄ ◁ RI ◁ ((bIEb).hom ▷ aV) ⊗≫
          L₄ ◁ ((rINEb).inv ▷ (St ≫ aV)) ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
  -- the right side
  symm
  calc _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ sT₄ ◁ ((LZ ≫ EZ) ◁ (εV).inv) ⊗≫
          sT₄ ◁ (LZ ◁ ((tIRE).inv ▷ aiV)) ▷ aV ⊗≫ sT₄ ◁ (LZ ◁ (aINE).hom) ▷ aV ⊗≫
          sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ (S₄ ◁ ((tRCZ).hom ≫ (tRCZ).inv)) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          R₄ ◁ (((tRCI).hom ≫ (tRCI).inv) ▷ St) ▷ aV ⊗≫ (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ sT₄ ◁ ((LZ ≫ EZ) ◁ (εV).inv) ⊗≫
          sT₄ ◁ (LZ ◁ ((tIRE).inv ▷ aiV)) ▷ aV ⊗≫ sT₄ ◁ (LZ ◁ (aINE).hom) ▷ aV ⊗≫
          sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ (EZ ◁ (εV).inv ≫ (tIRE).inv ▷ (aiV ≫ aV)) ⊗≫
          sT₄ ◁ (LZ ◁ (aINE).hom) ▷ aV ⊗≫ sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ ((tIRE).inv ▷ 𝟙 (v ⊗ (w₄ ⊗ zZ)) ≫ XE ◁ (εV).inv) ⊗≫
          sT₄ ◁ (LZ ◁ (aINE).hom) ▷ aV ⊗≫ sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [whisker_exchange]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ (tIRE).inv ▷ 𝟙 (v ⊗ (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ ((ρ_ XE).inv ≫ XE ◁ (εV).inv ≫ (α_ XE aiV aV).inv ≫ (aINE).hom ▷ aV ≫
            (α_ aiI EbZ aV).hom) ⊗≫ sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ (tIRE).inv ▷ 𝟙 (v ⊗ (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ ((λ_ XE).inv ≫ (εZI).inv ▷ XE ≫ (α_ aiI aI XE).hom ≫ aiI ◁ (aNE).inv) ⊗≫
          sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [hCCE]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ (𝟙 (unitObj B ⊗ (w₄ ⊗ zZ)) ◁ (tIRE).inv ≫ (εZI).inv ▷ XE) ⊗≫
          sT₄ ◁ LZ ◁ aiI ◁ (aNE).inv ⊗≫ sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫
          sT₄ ◁ LZ ◁ ((εZI).inv ▷ EZ ≫ (aiI ≫ aI) ◁ (tIRE).inv) ⊗≫
          sT₄ ◁ LZ ◁ aiI ◁ (aNE).inv ⊗≫ sT₄ ◁ ((lITZ).inv ▷ EbZ) ▷ aV ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [whisker_exchange]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          sT₄ ◁ ((LZ ≫ aiI) ◁ (aI ◁ (tIRE).inv ≫ (aNE).inv) ≫ (lITZ).inv ▷ (EbZ ≫ aV)) ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          sT₄ ◁ ((lITZ).inv ▷ (aI ≫ EZ) ≫ LbZ ◁ (aI ◁ (tIRE).inv ≫ (aNE).inv)) ⊗≫
          R₄ ◁ ((bIL).hom ▷ EbZ) ▷ aV ⊗≫ R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫
          (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [whisker_exchange]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (S₄ ◁ (lITZ).inv ▷ aI) ▷ EZ ⊗≫
          R₄ ◁ ((S₄ ≫ LbZ) ◁ (aI ◁ (tIRE).inv ≫ (aNE).inv) ≫ (bIL).hom ▷ (EbZ ≫ aV)) ⊗≫
          R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫ (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (S₄ ◁ (lITZ).inv ▷ aI) ▷ EZ ⊗≫
          R₄ ◁ ((bIL).hom ▷ (aI ≫ EZ) ≫ (Lb ≫ SI) ◁ (aI ◁ (tIRE).inv ≫ (aNE).inv)) ⊗≫
          R₄ ◁ Lb ◁ (bIEb).hom ▷ aV ⊗≫ (rINL).inv ▷ EbI ▷ St ▷ aV ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [whisker_exchange]
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (S₄ ◁ (lITZ).inv ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((bIL).hom ▷ aI) ▷ EZ ⊗≫
          ((R₄ ≫ Lb) ◁ (SI ◁ (aI ◁ (tIRE).inv ≫ (aNE).inv) ≫ (α_ SI EbZ aV).inv ≫ (bIEb).hom ▷ aV) ≫
            (rINL).inv ▷ ((EbI ≫ St) ≫ aV)) ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = 𝟙 (sT₄ ≫ insOne E (w₄ ⊗ zZ)) ⊗≫ R₄ ◁ ((S₄ ≫ LZ) ◁ (εZI).inv) ▷ EZ ⊗≫
          R₄ ◁ (S₄ ◁ (lITZ).inv ▷ aI) ▷ EZ ⊗≫ R₄ ◁ ((bIL).hom ▷ aI) ▷ EZ ⊗≫
          ((rINL).inv ▷ (SI ≫ (aI ≫ EZ)) ≫
            (L₄ ≫ RI) ◁ (SI ◁ (aI ◁ (tIRE).inv ≫ (aNE).inv) ≫ (α_ SI EbZ aV).inv ≫ (bIEb).hom ▷ aV)) ⊗≫
          L₄ ◁ (rINEb).inv ▷ St ▷ aV ⊗≫ 𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `srcSide_core` as an equation of isos. -/
theorem srcSide_iso :
    insOneBottomPast E (sT₄) ≪≫ whiskerLeftIso (insOne E w₄) (tIUv ≪≫ (α_ Rt St aV).symm) =
      whiskerLeftIso (sT₄) (insOneRegroup E w₄ zZ) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPastR S (insOne E w₄)).symm aV ≪≫ α_ _ _ _ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = (insOneBottomPast E (sT₄)).hom ⊗≫ insOne E w₄ ◁ ((tIUv).hom ≫ (α_ Rt St aV).inv) ⊗≫
          𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := by
        bicategory
    _ = sT₄ ◁ (insOneRegroup E w₄ zZ).hom ⊗≫ (srcBottomPastR S (insOne E w₄)).inv ▷ aV ⊗≫
          𝟙 (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV)) := srcSide_core E w₄ S
    _ = _ := by
        bicategory

variable (w₁ : B)

set_option maxHeartbeats 1000000 in
/-- **Src₀ under `U_{w₁} ⊗ −`**: `tlComp₂₂ w₁` of `srcSide_iso`, with the tensorators distributed. -/
theorem srcSide_lift' :
    (𝟙 w₁ ⊗ₘ sT₄) ◁ (tlComp₁₂ w₁ (insOneRegroup E w₄ zZ)).hom ⊗≫
        (tlComp₂₂ w₁ (srcBottomPastR S (insOne E w₄))).inv ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
        𝟙 ((𝟙 w₁ ⊗ₘ insOne E w₄) ≫ ((𝟙 w₁ ⊗ₘ (Rt ≫ St)) ≫ (𝟙 w₁ ⊗ₘ aV))) =
      (tlComp₂₂ w₁ (insOneBottomPast E (sT₄))).hom ⊗≫
        (𝟙 w₁ ⊗ₘ insOne E w₄) ◁ (tlComp₁₂ w₁ (tIUv ≪≫ (α_ Rt St aV).symm)).hom ⊗≫
        𝟙 ((𝟙 w₁ ⊗ₘ insOne E w₄) ≫ ((𝟙 w₁ ⊗ₘ (Rt ≫ St)) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
  have hΦΨ : (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
        (insOneBottomPast E (sT₄) ≪≫ whiskerLeftIso (insOne E w₄) (tIUv ≪≫ (α_ Rt St aV).symm)).hom : (𝟙 w₁ ×ₘ (sT₄ ≫ insOne E (w₄ ⊗ zZ))) ⟶ (𝟙 w₁ ×ₘ (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV))))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
        (whiskerLeftIso (sT₄) (insOneRegroup E w₄ zZ) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (srcBottomPastR S (insOne E w₄)).symm aV ≪≫ α_ _ _ _).hom : (𝟙 w₁ ×ₘ (sT₄ ≫ insOne E (w₄ ⊗ zZ))) ⟶ (𝟙 w₁ ×ₘ (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV))))) := by
    rw [srcSide_iso]
  calc _ = (tensorLeftComp w₁ (sT₄) (insOne E (w₄ ⊗ zZ))).hom ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
            (whiskerLeftIso (sT₄) (insOneRegroup E w₄ zZ) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (srcBottomPastR S (insOne E w₄)).symm aV ≪≫ α_ _ _ _).hom : (𝟙 w₁ ×ₘ (sT₄ ≫ insOne E (w₄ ⊗ zZ))) ⟶ (𝟙 w₁ ×ₘ (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV))))) ≫
          (tensorLeftComp₃ w₁ (insOne E w₄) (Rt ≫ St) aV).inv := by
        simp only [tlComp₁₂, tlComp₂₂, tlWhisk, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
          Iso.refl_inv, Category.assoc]
        repeat (first | rw [map₂_id_prod_comp] | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight] |
          rw [map₂_id_prod_associator_hom] | rw [map₂_id_prod_associator_inv])
        simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
        bicategory
    _ = (tensorLeftComp w₁ (sT₄) (insOne E (w₄ ⊗ zZ))).hom ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
            (insOneBottomPast E (sT₄) ≪≫ whiskerLeftIso (insOne E w₄) (tIUv ≪≫ (α_ Rt St aV).symm)).hom : (𝟙 w₁ ×ₘ (sT₄ ≫ insOne E (w₄ ⊗ zZ))) ⟶ (𝟙 w₁ ×ₘ (insOne E w₄ ≫ ((Rt ≫ St) ≫ aV))))) ≫
          (tensorLeftComp₃ w₁ (insOne E w₄) (Rt ≫ St) aV).inv := by
        rw [hΦΨ]
    _ = _ := by
        simp only [tlComp₁₂, tlComp₂₂, tlWhisk, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        repeat (first | rw [map₂_id_prod_comp] | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_associator_inv])
        simp only [Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Iso.hom_inv_id,
          Category.comp_id]
        bicategory

local notation "G₁" => (𝟙 w₁ ⊗ₘ insOne E w₄)
local notation "G₁'" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂)))
local notation "a₀" => (assoc w₁ w₄ (z₁ ⊗ z₂))
local notation "aW" => (assoc w₁ (v ⊗ w₄) (z₁ ⊗ z₂))
local notation "tIU₀" => (topInsertUnnest' w₁ w₄ S)
local notation "tIUw" => (topInsertUnnest' w₁ (v ⊗ w₄) S)

set_option maxHeartbeats 1000000 in
/-- **The source side of L1''₁**: the un-nesting of `S`'s insertion under `w₁`, followed by the regroup of `E`'s insertion
and the carry of `U_{w₁} ⊗ ins E` past the un-nested insertion, is `E`'s insertion carried past `S`'s on top of `w₄`
(`insOneBottomPast`, `tlComp₂₂`) followed by the two un-nestings at `(v, w₄)` under `U_{w₁} ⊗ −` and at `(w₁, v ⊗ w₄)`
(`topInsertUnnest_isModif`, `srcSide_lift'`). -/
theorem srcSide_lift :
    (tIU₀).hom ▷ G₁' ⊗≫
        (runitInv (w₁ ⊗ w₄) ≫ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S)) ◁ (a₀ ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ zZ).symm).inv ≫
          (α_ a₀ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ)) (𝟙 w₁ ⊗ₘ aV)).inv ≫
          (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 zZ)).inv ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
        (compNat (runitInvNaturality G₁) (blockInterchange G₁ S).symm).inv ▷ (aW ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
        𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) =
      (tlComp₂₂ w₁ (insOneBottomPast E (sT₄))).hom ⊗≫
        G₁ ◁ ((tlComp₁₂ w₁ (tIUv ≪≫ (α_ Rt St aV).symm)).hom ⊗≫ (tIUw ≪≫ (α_ _ _ _).symm).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
        𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
  -- `topInsertUnnest_isModif` along `ins E`, inverted
  have hT : (tIU₀).hom ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ)) ≫
      (compNat (runitInvNaturality G₁) (compNat (blockInterchange G₁ S).symm
        (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 zZ)))).inv =
      (tlComp₂₂ w₁ (srcBottomPastR S (insOne E w₄))).inv ≫ G₁ ◁ (tIUw).hom := by
    have h : G₁ ◁ (tIUw).hom ≫ (compNat (runitInvNaturality G₁) (compNat (blockInterchange G₁ S).symm
          (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 zZ)))).hom =
        (whiskerNatLeft (𝟙 w₁) (srcBottomPastR S (insOne E w₄))).hom ≫
          (tIU₀).hom ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ)) := topInsertUnnest_isModif w₁ (insOne E w₄) S
    rw [← tlComp₂₂_eq_whiskerNatLeft] at h
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : tlComp₂₁ w₁ (insOneRegroup E w₄ zZ).symm = (tlComp₁₂ w₁ (insOneRegroup E w₄ zZ)).symm := by
    ext
    rw [tlComp₂₁_hom_eq, Iso.symm_symm_eq, Iso.symm_hom]
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight] at hT ⊢
  calc _ = 𝟙 ((𝟙 w₁ ⊗ₘ sT₄) ≫ G₁') ⊗≫
          ((tIU₀).hom ▷ G₁' ≫ (runitInv (w₁ ⊗ w₄) ≫ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ≫ a₀)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ zZ).symm).inv) ⊗≫
          ((α_ (runitInv (w₁ ⊗ w₄)) ((𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ≫ a₀) (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ))).hom ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) a₀ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ))).hom ≫
            runitInv (w₁ ⊗ w₄) ◁ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 zZ)).inv ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 zZ) aW).inv ≫
            runitInv (w₁ ⊗ w₄) ◁ (blockInterchange G₁ S).hom ▷ aW ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (G₁ ⊗ₘ 𝟙 (unitObj B)) (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) aW).hom ≫
            (α_ (runitInv (w₁ ⊗ w₄)) (G₁ ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW)).inv ≫
            (runitInvNaturality G₁).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW) ≫
            (α_ G₁ (runitInv (w₁ ⊗ (v ⊗ w₄))) ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW)).hom) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
        bicategory
    _ = 𝟙 ((𝟙 w₁ ⊗ₘ sT₄) ≫ G₁') ⊗≫
          ((𝟙 w₁ ⊗ₘ sT₄) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ zZ).symm).inv ≫
            (tIU₀).hom ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ)) ≫ (𝟙 w₁ ⊗ₘ aV))) ⊗≫
          ((α_ (runitInv (w₁ ⊗ w₄)) ((𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ≫ a₀) (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ))).hom ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) a₀ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ))).hom ≫
            runitInv (w₁ ⊗ w₄) ◁ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 zZ)).inv ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 zZ) aW).inv ≫
            runitInv (w₁ ⊗ w₄) ◁ (blockInterchange G₁ S).hom ▷ aW ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (G₁ ⊗ₘ 𝟙 (unitObj B)) (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) aW).hom ≫
            (α_ (runitInv (w₁ ⊗ w₄)) (G₁ ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW)).inv ≫
            (runitInvNaturality G₁).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW) ≫
            (α_ G₁ (runitInv (w₁ ⊗ (v ⊗ w₄))) ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW)).hom) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
        rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 w₁ ⊗ₘ sT₄) ≫ G₁') ⊗≫
          (𝟙 w₁ ⊗ₘ sT₄) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ zZ).symm).inv ⊗≫
          ((tIU₀).hom ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ)) ≫
            (α_ (runitInv (w₁ ⊗ w₄)) ((𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ≫ a₀) (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ))).hom ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) a₀ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 zZ))).hom ≫
            runitInv (w₁ ⊗ w₄) ◁ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 zZ)).inv ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S) ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 zZ) aW).inv ≫
            runitInv (w₁ ⊗ w₄) ◁ (blockInterchange G₁ S).hom ▷ aW ≫
            runitInv (w₁ ⊗ w₄) ◁ (α_ (G₁ ⊗ₘ 𝟙 (unitObj B)) (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) aW).hom ≫
            (α_ (runitInv (w₁ ⊗ w₄)) (G₁ ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW)).inv ≫
            (runitInvNaturality G₁).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW) ≫
            (α_ G₁ (runitInv (w₁ ⊗ (v ⊗ w₄))) ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S) ≫ aW)).hom) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫ 𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
        bicategory
    _ = 𝟙 ((𝟙 w₁ ⊗ₘ sT₄) ≫ G₁') ⊗≫
          (𝟙 w₁ ⊗ₘ sT₄) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ zZ).symm).inv ⊗≫
          ((tlComp₂₂ w₁ (srcBottomPastR S (insOne E w₄))).inv ≫ G₁ ◁ (tIUw).hom) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
        rw [hT]
    _ = ((𝟙 w₁ ⊗ₘ sT₄) ◁ (tlComp₁₂ w₁ (insOneRegroup E w₄ zZ)).hom ⊗≫
          (tlComp₂₂ w₁ (srcBottomPastR S (insOne E w₄))).inv ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          𝟙 ((𝟙 w₁ ⊗ₘ insOne E w₄) ≫ ((𝟙 w₁ ⊗ₘ (Rt ≫ St)) ≫ (𝟙 w₁ ⊗ₘ aV)))) ⊗≫
          G₁ ◁ ((tIUw).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
        rw [h2, Iso.symm_inv]
        bicategory
    _ = ((tlComp₂₂ w₁ (insOneBottomPast E (sT₄))).hom ⊗≫
          (𝟙 w₁ ⊗ₘ insOne E w₄) ◁ (tlComp₁₂ w₁ (tIUv ≪≫ (α_ Rt St aV).symm)).hom ⊗≫
          𝟙 ((𝟙 w₁ ⊗ₘ insOne E w₄) ≫ ((𝟙 w₁ ⊗ₘ (Rt ≫ St)) ≫ (𝟙 w₁ ⊗ₘ aV)))) ⊗≫
          G₁ ◁ ((tIUw).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV))) := by
        rw [srcSide_lift']
    _ = _ := by
        bicategory

end SrcSide

section XiCoreAssembly

variable (w₁ w₄ : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "zZ" => (z₁ ⊗ z₂)
local notation "G₁" => (𝟙 w₁ ⊗ₘ insOne E w₄)
local notation "G₁'" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂)))
local notation "Gb₁" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 (z₁ ⊗ z₂))
local notation "a₀" => (assoc w₁ w₄ (z₁ ⊗ z₂))
local notation "aW" => (assoc w₁ (v ⊗ w₄) (z₁ ⊗ z₂))
local notation "aV" => (assoc v w₄ (z₁ ⊗ z₂))
local notation "Rt" => (runitInv (v ⊗ w₄))
local notation "St" => (𝟙 (v ⊗ w₄) ⊗ₘ S)
local notation "jT₄" => (jumpUnderTop w₄ S)
local notation "jSw₀" => (jumpUnderStrand w₁ w₄ S)
local notation "jSv" => (jumpUnderStrand v w₄ S)
local notation "jSw" => (jumpUnderStrand w₁ (v ⊗ w₄) S)
local notation "M₂₀" => (mergeTop₂ z₁ z₂ w₁ w₄)
local notation "M₂" => (mergeTop₂ z₁ z₂ v w₄)
local notation "M₃" => (mergeTop₃ z₁ z₂ w₁ v w₄)
local notation "sIW₀" => (srcIns (w₁ ⊗ w₄) S)
local notation "sIW" => (srcIns (w₁ ⊗ (v ⊗ w₄)) S)
local notation "cT₄" => (crossTop z₁ z₂ w₄)
local notation "cU" => (crossUnder z₁ z₂ w₁ (v ⊗ w₄))
local notation "cUv" => (crossUnder z₁ z₂ v w₄)
local notation "jTW₀" => (jumpUnderTop (w₁ ⊗ w₄) S)
local notation "jTW'" => (jumpUnderTop (w₁ ⊗ (v ⊗ w₄)) S)
local notation "tIU₀" => (topInsertUnnest' w₁ w₄ S)
local notation "tIUv" => (topInsertUnnest' v w₄ S)
local notation "tIUw" => (topInsertUnnest' w₁ (v ⊗ w₄) S)
local notation "sABO" => (srcAcrossBlockOne E w₁ w₄)
local notation "sBP" => (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E w₄))
local notation "Nt" => (compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E w₄))
  (compNat (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 w₁ ⊗ₘ insOne E w₄) ≪≫
      whiskerLeftIso (assocInv z₁ z₂ (w₁ ⊗ w₄)) (tensorIdLeft z₁ z₂ (𝟙 w₁ ⊗ₘ insOne E w₄)))
    (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄))))
local notation "Ns" => (compNat (runitInvNaturality (𝟙 w₁ ⊗ₘ insOne E w₄))
  (Iso.symm (blockInterchange (𝟙 w₁ ⊗ₘ insOne E w₄) S)))
local notation "cTW" => (crossTop z₁ z₂ (w₁ ⊗ w₄))
local notation "sTW" => (runitInv (w₁ ⊗ w₄) ≫ (𝟙 (w₁ ⊗ w₄) ⊗ₘ S))
local notation "cB₃" => (crossBlock₃ z₁ z₂ w₁ v w₄)
local notation "Rblk" => (assoc w₁ w₄ (z₁ ⊗ z₂) ◁ Iso.inv (tlComp₂₁ w₁ (Iso.symm (insOneRegroup E w₄ (z₁ ⊗ z₂)))) ≫
  Iso.inv (α_ (assoc w₁ w₄ (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 (z₁ ⊗ z₂))) (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ z₂))) ≫
  Iso.inv (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (z₁ ⊗ z₂))) ▷ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ z₂)))

set_option maxHeartbeats 2000000 in
/-- The assembly of L1''₁ (the statement of `jumpsUnderSource_eq_srcAcross₁`, with the local names). -/
theorem xiCore₁_assembly :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂))) ≪≫ α_ _ _ _) ≪≫
      (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) (srcAcrossBlockOne E w₁ w₄) ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E w₄)).symm _ ≪≫ α_ _ _ _) =
    tlComp₂₂ w₁ (insOneBottomPast E (srcTop w₄ S)) ≪≫
      whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E w₄) (tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderTop w₄ S))) ≪≫
      whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v w₄ S)) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ w₄) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₂ z₁ z₂ v w₄)))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (mergeTop₃ z₁ z₂ w₁ v w₄)) := by
  have hN₀ : (nestedJumpTop w₁ w₄ S).hom =
      (tlComp₁₂ w₁ jT₄).hom ≫ (jSw₀).hom ▷ (𝟙 w₁ ⊗ₘ cT₄) ≫ (α_ _ _ _).hom ≫ sIW₀ ◁ (M₂₀).hom := by
    simp only [nestedJumpTop, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hd : G₁ ◁ (jTW').hom ≫ (Nt).hom = (Ns).hom ≫ (jTW₀).hom ▷ Gb₁ := jumpUnderTop_modif_eq G₁ S
  have hd' : (jTW₀).hom ▷ Gb₁ ≫ (Nt).inv = (Ns).inv ≫ G₁ ◁ (jTW').hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he := srcSide_lift E w₄ S w₁
  have hR := rhsNested_hom_eq w₁ v w₄ S
  ext
  calc _ = (nestedJumpTop w₁ w₄ S).hom ▷ G₁' ⊗≫ sIW₀ ◁ (sABO).hom ⊗≫ (sBP).inv ▷ cB₃ ⊗≫
          𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        rw [hN₀]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
        bicategory
    _ = (tIU₀).hom ▷ G₁' ⊗≫ (jTW₀).hom ▷ (a₀ ≫ G₁') ⊗≫ sIW₀ ◁ (sABO).hom ⊗≫ (sBP).inv ▷ cB₃ ⊗≫
          𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        rw [nestedJumpTop_eq, mergedJumpTop_eq_jumpUnderTop]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
          comp_whiskerRight]
        bicategory
    _ = (tIU₀).hom ▷ G₁' ⊗≫ ((jTW₀).hom ▷ (a₀ ≫ G₁') ≫ (sIW₀ ≫ cTW) ◁ Rblk) ⊗≫
          (Nt).inv ▷ (aW ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        simp only [compNat, srcBottomPast_eq_compNat, srcAcrossBlockOne, Iso.symm_hom,
          Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (tIU₀).hom ▷ G₁' ⊗≫ sTW ◁ Rblk ⊗≫ ((jTW₀).hom ▷ Gb₁ ≫ (Nt).inv) ▷ (aW ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
          𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        rw [← whisker_exchange]
        simp only [comp_whiskerRight]
        bicategory
    _ = (tIU₀).hom ▷ G₁' ⊗≫ sTW ◁ Rblk ⊗≫ ((Ns).inv ≫ G₁ ◁ (jTW').hom) ▷ (aW ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
          𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        rw [hd']
    _ = ((tIU₀).hom ▷ G₁' ⊗≫ sTW ◁ Rblk ⊗≫ (Ns).inv ▷ (aW ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
          𝟙 (G₁ ≫ (((runitInv (w₁ ⊗ (v ⊗ w₄)) ≫ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ S)) ≫ aW) ≫ (𝟙 w₁ ⊗ₘ aV)))) ≫
          (G₁ ◁ ((jTW').hom ▷ aW ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (G₁ ≫ (sIW ≫ cB₃))) := by
        simp only [comp_whiskerRight]
        bicategory
    _ = (tlComp₂₂ w₁ (insOneBottomPast E (runitInv w₄ ≫ (𝟙 w₄ ⊗ₘ S)))).hom ⊗≫
          G₁ ◁ ((tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
            ((tIUw ≪≫ (α_ _ _ _).symm).hom ≫ (jTW').hom ▷ aW) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
            𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄)) ⊗≫
          𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        rw [he]
        simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
        bicategory
    _ = (tlComp₂₂ w₁ (insOneBottomPast E (runitInv w₄ ≫ (𝟙 w₄ ⊗ₘ S)))).hom ⊗≫
          G₁ ◁ ((tlComp₁₂ w₁ (tlComp₁₂ v jT₄)).hom ≫
            (whiskerRightIso (tlComp₁₂ w₁ jSv) (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄)) ≪≫ α_ _ _ _).hom ≫
            (whiskerRightIso jSw ((𝟙 w₁ ⊗ₘ cUv) ≫ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄))) ≪≫ α_ _ _ _).hom ≫
            (whiskerLeftIso sIW (whiskerLeftIso cU (tlComp₂₁ w₁ M₂))).hom ≫
            (whiskerLeftIso sIW M₃).hom) ⊗≫
          𝟙 (G₁ ≫ (sIW ≫ cB₃)) := by
        rw [hR]
    _ = _ := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
          whiskerLeft_comp]
        bicategory

end XiCoreAssembly

/-- **(L1''₁) The one-strand Ξ-stretch core.** A pair `S` jumps under `w₄` and `w₁`, the two crossings merge
(`mergeTop₂`, the hexagon at `(w₁,w₄)`), the one-strand source `E` is carried across the block crossing
(`srcAcrossBlockOne`, i.e. `braidNat (𝟙 Z) (U_{w₁} ⊗ ins E)`) and `S`'s insertion passes `E`; this equals `E` past `S`
on top, then `S` jumping under `w₄`, `v`, `w₁` with the merges at `(v,w₄)` and `(w₁; v⊗w₄)`. L1'' is this at
`v = v₁ ⊗ v₂` after L1 bundles the jumps under `v₂, v₁` (`jumpUnderStrand_tensor` at `(v₁, v₂, .atom w₄)`, up to
`bundleBook₁/₂`) and `mergeTop_assoc` reorders the merges.
**Proof** (G2): `xiCore₁_assembly E w₁ w₄ S` — the naturality route described in the module docstring: both sides are
the top jump of the bundle `w₁ ⊗ (v ⊗ w₄)` after the two un-nestings, the left side through the regroup block exchanged
past the top jump (`jumpUnderTop_modif_eq`) and the source side `srcSide_lift`, the right side through `rhsNested_hom_eq`. -/
theorem jumpsUnderSource_eq_srcAcross₁ {z₁ z₂ : B} (w₁ w₄ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂))) ≪≫ α_ _ _ _) ≪≫
      (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) (srcAcrossBlockOne E w₁ w₄) ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E w₄)).symm _ ≪≫ α_ _ _ _) =
    tlComp₂₂ w₁ (insOneBottomPast E (srcTop w₄ S)) ≪≫
      whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E w₄) (tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderTop w₄ S))) ≪≫
      whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v w₄ S)) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ w₄) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₂ z₁ z₂ v w₄)))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (mergeTop₃ z₁ z₂ w₁ v w₄)) :=
  xiCore₁_assembly E w₁ w₄ S

/-- The first end letter of the stacked one-strand brick: `U_{w₁} ⊗ ins E` under `Z`, through the nesting letters
of `crossBlock₃T` to `(U_{w₁} ⊗ ins_{w₄} E) ⊗ U_T` (`insOneRegroupCore`, `assocInvNat U_{w₁} (ins E) U_T`,
`assocInvNat U U`, `tensorIdLeft`) — the one-strand twin of `srcAcrossBlock₂T_h₁`. -/
def srcAcrossBlockOneT_h₁ {z₁ z₂ : B} (w₁ w₄ T : B) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ T)))) ≫
        ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 w₁ ⊗ₘ assocInv v w₄ T) ≫ assocInv w₁ (v ⊗ w₄) T))) ≫
          assocInv z₁ z₂ ((w₁ ⊗ (v ⊗ w₄)) ⊗ T)) ≅
      ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ T)) ≫ assocInv z₁ z₂ ((w₁ ⊗ w₄) ⊗ T)) ≫
        (𝟙 (z₁ ⊗ z₂) ⊗ₘ ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 T)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tlComp₂₂ z₁ (tlComp₂₂ z₂
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ w₁ (insOneRegroupCore E w₄ T)) (assocInv w₁ (v ⊗ w₄) T) ≪≫
        assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 T))))
      (assocInv z₁ z₂ ((w₁ ⊗ (v ⊗ w₄)) ⊗ T)) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ T))
      (assocInvNat (𝟙 z₁) (𝟙 z₂) ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 T)) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerLeftIso ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ T)) ≫ assocInv z₁ z₂ ((w₁ ⊗ w₄) ⊗ T))
      (tensorIdLeft z₁ z₂ ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 T))

/-- The last end letter of the stacked one-strand brick: the event after the crossing, beside `Z ⊗ T`, through the
nesting letters of `crossBlock₃T` to `U_{w₁} ⊗ ins_{w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T))} E` (`tensorIdRight`, `assocNat U_{w₁}`,
`insOneRegroup`, `insOneBottomPast` for the last letter `U_{w₄} ⊗ a_{z₁,z₂,T}`) — the twin of `srcAcrossBlock₂T_h₇`. -/
def srcAcrossBlockOneT_h₇ {z₁ z₂ : B} (w₁ w₄ T : B) :
    ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≫
        (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ T) ≫
          (𝟙 w₁ ⊗ₘ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T))))) ≅
      (assoc w₁ w₄ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T))) ≫
        (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T)))) :=
  whiskerRightIso (tensorIdRight (𝟙 w₁ ⊗ₘ insOne E w₄) (z₁ ⊗ z₂) T) _ ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 ((z₁ ⊗ z₂) ⊗ T)))
      (𝟙 w₁ ⊗ₘ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T)))) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc w₁ w₄ ((z₁ ⊗ z₂) ⊗ T)) (tlComp₂₂ w₁
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (insOneRegroup E w₄ ((z₁ ⊗ z₂) ⊗ T)).symm (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T)) ≪≫
        (insOneBottomPast E (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T)).symm)) ≪≫
    (α_ _ _ _).symm

/-- **The stacked one-strand transport brick**: `E` inserted above `w₄` after the stacked block crossing
`⟦Z ▷ (w₁ w₄)⟧_T` is `E` inserted before it, the crossing growing to `⟦Z ▷ (w₁ v w₄)⟧_T` — `srcAcrossCore` at the event
`U_{w₁} ⊗ ins E` with the one-strand end letters (the twin of `srcAcrossBlock₂T`). -/
def srcAcrossBlockOneT {z₁ z₂ : B} (w₁ w₄ T : B) :
    crossBlock₂T z₁ z₂ w₁ w₄ T ≫ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T)))) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ T)))) ≫ crossBlock₃T z₁ z₂ w₁ v w₄ T :=
  whiskerRightIso (α_ _ _ _).symm (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T)))) ≪≫
    srcAcrossCore (srcAcrossBlockOneT_h₁ E w₁ w₄ T) (srcAcrossBlockOneT_h₇ E w₁ w₄ T) ≪≫
    whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ T)))) (α_ _ _ _)

end OneStrand

end

end BraidedMonoidalBicategory
end Cattrace
