import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiAssembly
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStackNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStackBookkeeping
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretch
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiCrossSuffixT
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiCrossSideT

/-!
# L1''₁(T), the stacked one-strand Ξ-stretch core — the complete proof file (holder: G2; from the frozen statement file v2, md5 0462c0b67e6eb8f67341e54abe28219c; every frozen statement untouched; G2's pieces XT-1, XT-2 imported from the landed parts JumpXiCrossSuffixT, JumpXiCrossSideT)

The proof of `jumpsUnderSource_eq_srcAcrossT₁` (G3's statement, landed as a `sorry` in `SlotUnitForms/JumpXiCore`; here
`jumpsUnderSource_eq_srcAcrossT₁'`, the identical statement primed only to avoid the clash with the import, `:=
xiCoreT₁_assembly E w₁ w₄ Tw S`), on G2's naturality route (the route of `xiCore₁_assembly` for L1''₁, stacked), cut into
six pieces proved in parallel under the text protocol and folded back here (2026-10-26 16:48Z). All six frozen statements and
the target are byte-identical to v2 (checked by script).

| piece | statement | proof | source file (read-only), md5 |
|---|---|---|---|
| XT-1 | `crossSuffixT_eq` (+ `regroupT`, `natSqT`, `regroupAiT`, `insOneOmega_eq`, `insOneRegroup(Core)_isModif_rest`, `tlComp₂₂_assoc'`, `whiskerNatLeft_compNat_hom`, `kappaC_hom`) | G2 | landed part `SlotUnitForms.JumpXiCrossSuffixT` (20261026T170420-G2-3570493; sandbox `xicoreT/JumpXiCrossSuffixT.lean`, 42d9e9d037287ee927f8dbd33d59c5ef) |
| XT-2 | `crossSideT_eq` + `tlComp₂₂_nest_eq`, `srcAcrossBlockOneT_h₁_eq`, `natSqT_inv_eq`, `carryT_eq`, `coreT_eq` | G2 | landed part `SlotUnitForms.JumpXiCrossSideT` (20261026T170452-G2-3572417; sandbox `xicoreT/JumpXiCrossSideT.lean`, 02c2a6acb6741425bcbde3dd3918951f) |
| XT-3 | `srcSideT_lift` + `srcSideT_core`, `srcSideT_iso`, `srcSideT_lift'`, `natSqT_first_eq`, `bundleBook₁_hom_eq`, `kappaA_solved`, `counitCarry_solved` | G3's worker a7c52 | `lean/.sandbox/G3/xicoreT/JumpXiCoreT_G3_XT3.lean`, 03c5af140d45bc253112458234688a5b |
| XT-4 | `mergeUnder₃_conv` + section `XT4Helpers` (`xt4_*`; `block₂₃TCell`, `block₂₃T_eq_cell`, `xt4*W` are a7c52's) | G4's worker (cells: a7c52) | `lean/.sandbox/G4/xt6/JumpXiCoreT_G4_XT4.lean`, 470188ccf31947a2109d95580a644daf |
| XT-5 | `rhsNestedT_hom_eq` + 30 local names, `xt5_inner`, `xt5_inner_rhs` | G1's worker | `lean/.sandbox/G1/xicoreT_xt5/JumpXiCoreT_G1_XT5.lean`, 2db599c446e2e1e70b73275df41f5694 |
| XT-6 | `xiCoreT₁_assembly` | G4's worker | `lean/.sandbox/G4/xt6/JumpXiCoreT_G4_XT6.lean`, 4cbbd19087dedb6a4089bc211e1f848c |

Every folded proof and helper is verbatim, except: XT-6's two opening calc steps (its inlined left-side shape) are replaced
by `rw [xiCoreT₁_lhs_shape]` (the lemma below, on the landed L1); and, to avoid clashes of section-local notations with
G4's `let`-names and G1's local names, G2's own notations are renamed `aZ ↦ aZ₀`, `xa ↦ xa₀`, `M₂ ↦ Mc₂`, `M₃ ↦ Mc₃` (G2's
code only). The frozen file of G2's two pieces alone is kept as `JumpXiCoreT_G2_xt12.lean` (md5 b4ac7de112483efa412e57fcc9a11ea0), and the
complete single file before the split (73.5 s) as `JumpXiCoreT_G2_full73.lean` (md5 ac146e57fdcb9205ffff9084adbfd2d4); this holder
imports G2's two pieces from their landed parts and keeps `xiCoreT₁_lhs_shape`, XT-3..6 and the target.

**Landed inputs** (imported; every former copy of this file was byte-identical to the landed declaration and is deleted):
`SlotUnitForms.JumpXiAssembly` (G2: `tlComp₁₂_nested`, `assocCounit_carry`, …), `SlotUnitForms.JumpStackNat` (G2:
`jumpUnderStrand_strand_isModif`, the naturality of the stacked jump in its strand), `SlotUnitForms.JumpStrandNat` (G3: R1
`jumpUnderStrand_isModif` and `crossUnder_natural`), `SlotUnitForms.JumpStageIII` (G3: `bundleBook₂`, `bundleRebr`, `sqOf`),
`MergeAssocStacked` (`mergeUnder_assoc`), `SlotUnitForms.JumpXiStackBookkeeping` (G2: `idSplit`,
`whiskerNatLeft_slotKappa_id_eq`, `kappaA_hom`, `tlComp₂₂_trans'`, `bundleRebrCell`, `bundleRebr_rebr_eq`, `bundleRebr_eq_cells`,
`block₂₃T`), `SlotUnitForms.JumpXiStretch` (G3: L1 `jumpUnderStrand_tensor` proved, `bundleBook₁`), `SlotUnitForms.JumpXiCore`
(G3, through JumpXiStretch: the one-strand vocabulary `insOne`, `insOneBottomPast`, `insOneRegroupCore`, `insOneRegroup`,
`srcAcrossBlockOne`, the stacked brick `srcAcrossBlockOneT_h₁/_h₇`, `srcAcrossBlockOneT`, L1''₁ `jumpsUnderSource_eq_srcAcross₁`
proved, and the (T) statement as a `sorry`), `TlCompPaste`, `BrickNat` (`whiskerNatLeft_id_symm`).

**Also proved here** (G2): `xiCoreT₁_lhs_shape` (the left side after L1, on the landed L1).

**Closure** (`#print axioms` / sorry-leaf scan of `jumpsUnderSource_eq_srcAcrossT₁'`, 2434 constants): the bookkeeping node
`lem_3_fold_braid_compat_assoc_bookkeeping` (`Cell.eval_unique`, `threeFoldBraid_quasistrictBookkeeping`) and
`lem_braiding_unit_inv_zeta_tensor` (`braidUnitInvZeta_tensor`, through L1); nothing else. `srcSideT_lift` (XT-3) has the
standard axioms alone.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section


section XiCoreTAssembly

variable {v : B} (E : unitObj B ⟶ v) (w₁ w₄ : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "T" => Tw.eval
local notation "zZ" => (z₁ ⊗ z₂)
local notation "GT" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))
local notation "GT'" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "G₁" => (𝟙 w₁ ⊗ₘ insOne E w₄)
local notation "sIWT" => (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
local notation "sIW'" => (srcIns (w₁ ⊗ (v ⊗ (w₄ ⊗ Tw.eval))) S)
local notation "cB₃T" => (crossBlock₃T z₁ z₂ w₁ v w₄ Tw.eval)
local notation "jusW" => (jumpUnderStrand (w₁ ⊗ w₄) Tw.eval S)
local notation "sABOT" => (srcAcrossBlockOneT E w₁ w₄ Tw.eval)

local notation "Z'" => (z₁ ⊗ (z₂ ⊗ Tw.eval))
local notation "aT" => (assoc w₁ w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "aT'" => (assoc w₁ (v ⊗ w₄) (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "aiT" => (assocInv w₁ w₄ Tw.eval)
local notation "aiT'" => (assocInv w₁ (v ⊗ w₄) Tw.eval)
local notation "aiV" => (assocInv v w₄ Tw.eval)
local notation "aV'" => (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "g₄" => (insOne E w₄)
local notation "GZ'" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "GTT" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval)
local notation "sIWb" => (srcIns ((w₁ ⊗ w₄) ⊗ Tw.eval) S)
local notation "sIWb'" => (srcIns ((w₁ ⊗ (v ⊗ w₄)) ⊗ Tw.eval) S)
local notation "sIWm" => (srcIns (w₁ ⊗ ((v ⊗ w₄) ⊗ Tw.eval)) S)
local notation "cUb" => (crossUnder z₁ z₂ (w₁ ⊗ w₄) Tw.eval)
local notation "cUb'" => (crossUnder z₁ z₂ (w₁ ⊗ (v ⊗ w₄)) Tw.eval)
local notation "cB₂T'" => (crossBlock₂T z₁ z₂ w₁ (v ⊗ w₄) Tw.eval)

/-- **The left side of L1''₁(T) after L1 at `(w₁, w₄, Tw)`** (used by XT-6; absent from the frozen v2 file, added at this
revision): the five letters of the left side with the bundle jump `jusW ▷ a` in place of the two jumps and the stacked merge. -/
theorem xiCoreT₁_lhs_shape :
    ((whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S))
        (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫ α_ _ _ _) ≪≫
      (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeUnder₂ z₁ z₂ w₁ w₄ Tw) _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) (srcAcrossBlockOneT E w₁ w₄ Tw.eval) ≪≫
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))).symm _ ≪≫ α_ _ _ _)).hom =
    (bundleBook₁ w₁ w₄ Tw.eval S).hom ▷ GT' ⊗≫
      (assocInv w₁ w₄ Tw.eval ◁ ((jusW).hom ▷ assoc w₁ w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ▷ GT' ⊗≫
      (bundleBook₂ w₁ w₄ Tw S).hom ▷ GT' ⊗≫ sIWT ◁ (sABOT).hom ⊗≫
      (srcBottomPast S GT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
  have hN : (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S) ≪≫
        (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) (mergeUnder₂ z₁ z₂ w₁ w₄ Tw)).hom =
      (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S)).hom ≫
        (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S).hom ▷ (𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval) ≫ (α_ _ _ _).hom ≫
        sIWT ◁ (mergeUnder₂ z₁ z₂ w₁ w₄ Tw).hom := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  calc _ = (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S) ≪≫
          (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
          whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) (mergeUnder₂ z₁ z₂ w₁ w₄ Tw)).hom ▷ GT' ⊗≫
          sIWT ◁ (sABOT).hom ⊗≫ (srcBottomPast S GT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [hN]
        simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = _ := by
        rw [jumpUnderStrand_tensor]
        simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
          comp_whiskerRight]
        bicategory

/-! ### XT-3 helpers (G3's worker): the stacked source core, its lift under `U_{w₁} ⊗ −`, and the outer layer's letters -/

/-- **(a) The stacked source core** (the T-twin of `srcSide_core`): `E`'s insertion carried past `U_{w₄} ⊗ ins_T S`
and the un-nesting at `(v, w₄)` is the regroup at `Z'`, the interchange of `ins E ⊗ U` with `U_{w₄} ⊗ ins_T S` and the
regroup core at `T` backwards. -/
theorem srcSideT_core :
    (insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))).hom ⊗≫ insOne E (w₄ ⊗ T) ◁ (bundleBook₁ v w₄ Tw.eval S).hom ⊗≫
        𝟙 (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV'))) =
      (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ⊗≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ⊗≫
        (insOneRegroupCore E w₄ T).inv ▷ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ⊗≫
        𝟙 (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV'))) := by
  have h := insOneRegroup_isModif_rest E w₄ (srcIns Tw.eval S)
  unfold IsModif at h
  simp only [compNat_hom] at h
  have hB : (insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))).hom =
      (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ≫ (α_ _ _ _).hom ≫
        (g₄ ⊗ₘ 𝟙 T) ◁ (slotKappa v w₄ (srcIns Tw.eval S)).hom ≫ (α_ _ _ _).inv ≫ (insOneRegroup E w₄ T).inv ▷ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))) := by
    rw [← cancel_mono ((insOneRegroup E w₄ T).hom ▷ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))))]
    simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
    exact h.symm
  have hRT : (insOneRegroup E w₄ T).inv =
      (insOneRegroupCore E w₄ T).inv ▷ assoc v w₄ T ≫ (α_ _ _ _).hom ≫ insOne E (w₄ ⊗ T) ◁ (assocCounit v w₄ T).hom ≫
        (ρ_ _).hom := by
    simp only [insOneRegroup, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rw [hB, hRT]
  simp only [bundleBook₁, bicategoricalIsoComp, slotKappa, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ⊗≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ⊗≫ ((g₄ ⊗ₘ 𝟙 T) ◁ ((tensorIdLeft v w₄ (srcIns Tw.eval S)).inv ▷ aV' ≫ (assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).hom) ≫ (insOneRegroupCore E w₄ T).inv ▷ (assoc v w₄ T ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))))) ⊗≫
          (insOne E (w₄ ⊗ T) ◁ ((assocCounit v w₄ T).hom ▷ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)))) ≫ insOne E (w₄ ⊗ T) ◁ ((assocCounit v w₄ T).inv ▷ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))))) ⊗≫ insOne E (w₄ ⊗ T) ◁ (aiV ◁ ((assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).inv ≫ (tensorIdLeft v w₄ (srcIns Tw.eval S)).hom ▷ aV')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ⊗≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ⊗≫ ((g₄ ⊗ₘ 𝟙 T) ◁ ((tensorIdLeft v w₄ (srcIns Tw.eval S)).inv ▷ aV' ≫ (assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).hom) ≫ (insOneRegroupCore E w₄ T).inv ▷ (assoc v w₄ T ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))))) ⊗≫ insOne E (w₄ ⊗ T) ◁ (aiV ◁ ((assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).inv ≫ (tensorIdLeft v w₄ (srcIns Tw.eval S)).hom ▷ aV')) ⊗≫ 𝟙 _ := by
        rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ⊗≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ⊗≫ ((insOneRegroupCore E w₄ T).inv ▷ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ≫ (insOne E (w₄ ⊗ T) ≫ aiV) ◁ ((tensorIdLeft v w₄ (srcIns Tw.eval S)).inv ▷ aV' ≫ (assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).hom)) ⊗≫ insOne E (w₄ ⊗ T) ◁ (aiV ◁ ((assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).inv ≫ (tensorIdLeft v w₄ (srcIns Tw.eval S)).hom ▷ aV')) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ⊗≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ⊗≫ (insOneRegroupCore E w₄ T).inv ▷ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ⊗≫ (insOne E (w₄ ⊗ T) ◁ (aiV ◁ ((tensorIdLeft v w₄ (srcIns Tw.eval S)).inv ▷ aV' ≫ (assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).hom)) ≫ insOne E (w₄ ⊗ T) ◁ (aiV ◁ ((assocNat (𝟙 v) (𝟙 w₄) (srcIns Tw.eval S)).inv ≫ (tensorIdLeft v w₄ (srcIns Tw.eval S)).hom ▷ aV'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← whiskerLeft_comp, ← whiskerLeft_comp]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory

/-- (a) as an equation of isos. -/
theorem srcSideT_iso :
    insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≪≫ whiskerLeftIso (insOne E (w₄ ⊗ T)) (bundleBook₁ v w₄ Tw.eval S) =
      whiskerLeftIso (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) (insOneRegroup E w₄ Z') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (blockInterchange g₄ (srcIns Tw.eval S)) aV' ≪≫ α_ _ _ _ ≪≫
        whiskerRightIso (insOneRegroupCore E w₄ T).symm ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ≪≫ α_ _ _ _ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = (insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))).hom ⊗≫ insOne E (w₄ ⊗ T) ◁ (bundleBook₁ v w₄ Tw.eval S).hom ⊗≫
          𝟙 (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV'))) := by
        bicategory
    _ = (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ◁ (insOneRegroup E w₄ Z').hom ⊗≫ (blockInterchange g₄ (srcIns Tw.eval S)).hom ▷ aV' ⊗≫
          (insOneRegroupCore E w₄ T).inv ▷ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ⊗≫
          𝟙 (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV'))) := srcSideT_core E w₄ Tw S
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- **(b) (a) under `U_{w₁} ⊗ −`**: `tlComp₂₂ w₁` of `srcSideT_iso`, with the tensorators distributed. -/
theorem srcSideT_lift' :
    (tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)))).hom ⊗≫
        GT ◁ (tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
        GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ (tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) aV').inv) ⊗≫
        𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S))) ≫ (𝟙 w₁ ⊗ₘ aV')))) =
      (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S))) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫
        (tlComp₂₂ w₁ (blockInterchange g₄ (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫
        (tlComp₂₁ w₁ (insOneRegroupCore E w₄ T)).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S))) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S))) ≫ (𝟙 w₁ ⊗ₘ aV')))) := by
  have hΦΨ : (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
        (insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≪≫ whiskerLeftIso (insOne E (w₄ ⊗ T)) (bundleBook₁ v w₄ Tw.eval S)).hom :
          (𝟙 w₁ ×ₘ ((𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≫ insOne E (w₄ ⊗ Z'))) ⟶ (𝟙 w₁ ×ₘ (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV')))))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
        (whiskerLeftIso (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) (insOneRegroup E w₄ Z') ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (blockInterchange g₄ (srcIns Tw.eval S)) aV' ≪≫ α_ _ _ _ ≪≫
          whiskerRightIso (insOneRegroupCore E w₄ T).symm ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ≪≫ α_ _ _ _).hom :
          (𝟙 w₁ ×ₘ ((𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≫ insOne E (w₄ ⊗ Z'))) ⟶ (𝟙 w₁ ×ₘ (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV')))))) := by
    rw [srcSideT_iso]
  calc _ = (tensorLeftComp w₁ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) (insOne E (w₄ ⊗ Z'))).hom ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
            (insOneBottomPast E (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≪≫ whiskerLeftIso (insOne E (w₄ ⊗ T)) (bundleBook₁ v w₄ Tw.eval S)).hom :
              (𝟙 w₁ ×ₘ ((𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≫ insOne E (w₄ ⊗ Z'))) ⟶ (𝟙 w₁ ×ₘ (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV')))))) ≫
          (tensorLeftComp₃ w₁ (insOne E (w₄ ⊗ T)) aiV ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV')).inv ≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ (tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) aV').inv) := by
        simp only [tlComp₁₂, tlComp₂₂, tlWhisk, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
          Iso.prod_hom, Iso.refl_hom, Category.assoc]
        repeat (first | rw [map₂_id_prod_comp] | rw [map₂_id_prod_whiskerLeft])
        simp only [Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc,
          ]
        bicategory
    _ = (tensorLeftComp w₁ (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) (insOne E (w₄ ⊗ Z'))).hom ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 w₁) ×ₘ
            (whiskerLeftIso (𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) (insOneRegroup E w₄ Z') ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (blockInterchange g₄ (srcIns Tw.eval S)) aV' ≪≫ α_ _ _ _ ≪≫
              whiskerRightIso (insOneRegroupCore E w₄ T).symm ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV') ≪≫ α_ _ _ _).hom :
              (𝟙 w₁ ×ₘ ((𝟙 w₄ ⊗ₘ (srcIns Tw.eval S)) ≫ insOne E (w₄ ⊗ Z'))) ⟶ (𝟙 w₁ ×ₘ (insOne E (w₄ ⊗ T) ≫ (aiV ≫ ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV')))))) ≫
          (tensorLeftComp₃ w₁ (insOne E (w₄ ⊗ T)) aiV ((𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) ≫ aV')).inv ≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ (tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ (srcIns Tw.eval S)) aV').inv) := by
        rw [hΦΨ]
    _ = _ := by
        simp only [tlComp₂₁, tlComp₂₂, tlWhisk, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
          PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
        repeat (first | rw [map₂_id_prod_comp] | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight] |
          rw [map₂_id_prod_associator_hom] | rw [map₂_id_prod_associator_inv])
        simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
          whiskerLeft_hom_inv_assoc,
          ]
        rw [whisker_exchange_assoc, whisker_exchange_assoc, comp_whiskerLeft]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
        bicategory

/-- The carried square of `natSqT` at the identity event, after the identity split, is the interchange of `G₁ ⊗ U_T` with the
insertion (`srcBottomPast_id`, `whiskerNatLeft_unitSwapIso'`; the twin of κC). -/
theorem natSqT_first_eq :
    (𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫
        (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (srcBottomPast S (𝟙 Tw.eval))).inv =
      (blockInterchange G₁ (srcIns Tw.eval S)).hom := by
  have hU : srcBottomPast S (𝟙 Tw.eval) =
      unitSwapIso (Iso.refl (𝟙 Tw.eval))
        (tlWhisk z₁ ((tensorFun B).mapId (z₂, Tw.eval)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ Tw.eval)) (srcAt S Tw.eval) := by
    rw [srcBottomPast_id]
    ext
    simp [unitSwapIso]
  rw [hU, whiskerNatLeft_unitSwapIso', map₂Iso_prod_refl]
  simp only [idSplit, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv, id_whiskerRight,
    Category.comp_id, whiskerLeft_hom_inv_assoc]

/-- `bundleBook₁` in letters: the counit of `a_{u,t,T}` inserted, then `κ_{u,t}` backwards. -/
theorem bundleBook₁_hom_eq (u t : B) :
    (bundleBook₁ u t Tw.eval S).hom =
      (λ_ _).inv ≫ (assocCounit u t Tw.eval).inv ▷ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ srcIns Tw.eval S)) ≫ (α_ _ _ _).hom ≫
        assocInv u t Tw.eval ◁ (slotKappa u t (srcIns Tw.eval S)).inv := by
  simp only [bundleBook₁, slotKappa, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp,
    ]
  bicategory

/-- κA solved for the left side's letters: the nesting letter `a_{w₁,g₄,Z'}` backwards and the interchange of `G₁ ⊗ U_T`
with the insertion are `κ_{w₁,w₄}`, the interchange of `g₄ ⊗ U` with the insertion under `U_{w₁}`, `a_{w₁,g₄,T}` backwards
and `κ_{w₁,v⊗w₄}` backwards (`kappaA_hom`). -/
theorem kappaA_solved :
    (𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Z')).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange G₁ (srcIns Tw.eval S)).hom ▷ aT' =
      (α_ _ _ _).inv ≫ (slotKappa w₁ w₄ (srcIns Tw.eval S)).hom ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z')) ≫ (α_ _ _ _).hom ≫
        assoc w₁ w₄ Tw.eval ◁ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (α_ _ _ _).hom ≫
        GTT ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv ≫ (α_ _ _ _).inv := by
  have h := kappaA_hom w₁ (insOne E w₄) (srcIns Tw.eval S)
  rw [← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_symm] at h
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc] at h
  rw [← cancel_epi (α_ (𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aT (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z'))).hom,
    ← cancel_mono ((α_ GTT (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) aT').hom ≫
      GTT ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom,
    Category.comp_id]
  exact h.symm

/-- `assocCounit_carry (𝟙 w₁) g₄ (𝟙 T)` solved for the counit of `a_{w₁,v⊗w₄,T}`. -/
theorem counitCarry_solved :
    (assocCounit w₁ w₄ Tw.eval).inv ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ (α_ _ _ _).hom ≫
        aiT ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ assoc w₁ (v ⊗ w₄) Tw.eval ≫ (α_ _ _ _).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ◁ (assocCounit w₁ (v ⊗ w₄) Tw.eval).inv := by
  have h := assocCounit_carry (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)
  rw [← cancel_epi (λ_ _).inv]
  simp only [Iso.inv_hom_id_assoc]
  exact h

set_option maxHeartbeats 1000000 in
/-- **(XT-3) The stacked source side** (proof and the helpers above: G3's worker a7c52, `lean/.sandbox/G3/xicoreT/JumpXiCoreT_G3_XT3.lean`, md5 03c5af140d45bc253112458234688a5b): the un-nesting `bundleBook₁ w₁ w₄` with the event `GT'`, the regroup of the event
through `a_{w₁,w₄,Z'}` (`regroupT`), the event passing the insertion `U_W ⊗ ins_T S` backwards in strand form
(`natSqT`'s first square `whiskerNatLeft G₁ (srcBottomPast S U_T)`, inverted, after the identity split) and the regroup
back through `a•_{w₁,w₄,T}` (`regroupAiT⁻¹`) equal: `E` past `U_{w₄} ⊗ ins_T S` (`tlComp₂₂ w₁ (insOneBottomPast …)`), then
the two un-nestings of the right side, `tlComp₁₂ w₁ (bundleBook₁ v w₄)` and `bundleBook₁ w₁ (v ⊗ w₄)` (the T-twin of
`srcSide_lift`). Both sides go from `(U_{w₁} ⊗ (U_{w₄} ⊗ ins_T S)) ⊙ GT'` to
`GT ⊙ ((U_{w₁} ⊗ a•_{v,w₄,T}) ⊙ (a•_{w₁,v⊗w₄,T} ⊙ ((U_{W'} ⊗ ins_T S) ⊙ (a_{w₁,v⊗w₄,Z'} ⊙ (U_{w₁} ⊗ a_{v,w₄,Z'})))))`.
**Route** (the T-twin of `srcSide_core`/`srcSide_lift`, no `R•` letter this time). Unfold `bundleBook₁` (the counit of
`a_{w₁,w₄,T}`, `assocNat (𝟙 w₁) (𝟙 w₄) ins`, `tensorIdLeft`), `regroupT` (`insOneRegroup E w₄ Z'`, `assocNat (𝟙 w₁) (insOne E w₄)
(𝟙 Z')`), `regroupAiT` (`insOneRegroupCore E w₄ T`, `assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 T)`), `insOneBottomPast`
(`lunitInvNaturality`, `blockInterchange`); write `whiskerNatLeft G₁ (srcBottomPast S U_T)` by `srcBottomPast_id` and
`whiskerNatLeft_unitSwapIso'` (the twin of κC); the cubes: `insOneRegroup_isModif_rest E w₄ (srcIns T S)` (the regroups at
`Z'` and at `T` against the event passing `U_{w₄} ⊗ ins`), `assocNat_interchange_isModif w₁ (insOne E w₄) ins` (the event
against `assocNat (𝟙 w₁) (𝟙 w₄) ins` of `bundleBook₁`), `assocCounit_carry (𝟙 w₁) (insOne E w₄) (𝟙 T)` (the counit of
`a_{w₁,w₄,T}` carried across the regroup), `lunitInvNaturality_comp`, `blockInterchange_comp_left/right` for the
insertion `insOne E = L• ⊙ (E ⊗ U)` passing composites; then `whisker_exchange` moves and `bicategory` in a staged
`calc` (the method of `srcSide_core`: both sides to one normal form). Tested on the endpoints (type-checked) and on the
letters: every non-structural letter of the left side (counit, `assocNat`, `tensorIdLeft`, the two regroups, the
`lunitInvNaturality`/`blockInterchange` of `G₁ ⊗ U_T` passing the insertion) has its twin on the right side. -/
theorem srcSideT_lift :
    (bundleBook₁ w₁ w₄ Tw.eval S).hom ▷ GT' ⊗≫
        aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
        aiT ◁ ((((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom) ≫
            (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (srcBottomPast S (𝟙 Tw.eval))).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        (regroupAiT E w₁ w₄ Tw).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ (aiT' ≫ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))))) =
      (tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S))).hom ⊗≫
        GT ◁ ((tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aV').inv ≫
            (bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ (aiT' ≫ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))))) := by
  rw [show (tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S))).hom ⊗≫
        GT ◁ ((tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aV').inv ≫
            (bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ (aiT' ≫ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))))))  =
      ((tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S))).hom ⊗≫
        GT ◁ (tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
        GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ (tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aV').inv) ⊗≫
        𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))))) ⊗≫
      GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
      𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ (aiT' ≫ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))))) from by
    bicategory]
  rw [srcSideT_lift', bundleBook₁_hom_eq, bundleBook₁_hom_eq]
  simp only [regroupT, regroupAiT, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ GT') ⊗≫ ((aiT ◁ (slotKappa w₁ w₄ (srcIns Tw.eval S)).inv) ▷ GT' ≫ (aiT ≫ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ≫ aT)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv) ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ ((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Z')).inv ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ aiT ◁ (((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (srcBottomPast S (𝟙 Tw.eval))).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ GT') ⊗≫ ((aiT ≫ (assoc w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)))) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ≫ (aiT ◁ (slotKappa w₁ w₄ (srcIns Tw.eval S)).inv) ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z')) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ ((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Z')).inv ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ aiT ◁ ((blockInterchange G₁ (srcIns Tw.eval S)).hom ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        rw [natSqT_first_eq, ← whisker_exchange (aiT ◁ (slotKappa w₁ w₄ (srcIns Tw.eval S)).inv) (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv]
    _ = 𝟙 _ ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ GT') ⊗≫ (aiT ≫ (assoc w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)))) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (aiT ◁ (slotKappa w₁ w₄ (srcIns Tw.eval S)).inv) ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z')) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          aiT ◁ (((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Z')).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange G₁ (srcIns Tw.eval S)).hom ▷ aT') ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ GT') ⊗≫ (aiT ≫ (assoc w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)))) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (aiT ◁ (slotKappa w₁ w₄ (srcIns Tw.eval S)).inv) ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z')) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          aiT ◁ (((α_ _ _ _).inv ≫ (slotKappa w₁ w₄ (srcIns Tw.eval S)).hom ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z')) ≫ (α_ _ _ _).hom ≫ assoc w₁ w₄ Tw.eval ◁ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ≫ (α_ _ _ _).inv ≫
            (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (α_ _ _ _).hom ≫ GTT ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv ≫ (α_ _ _ _).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        rw [kappaA_solved]
    _ = 𝟙 _ ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ GT') ⊗≫ (aiT ≫ (assoc w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)))) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ aiT ◁ (((slotKappa w₁ w₄ (srcIns Tw.eval S)).inv ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z')) ≫ (slotKappa w₁ w₄ (srcIns Tw.eval S)).hom ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Z'))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ aiT ◁ ((assoc w₁ w₄ Tw.eval ◁ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ aiT ◁ ((GTT ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ GT') ≫ (aiT ≫ assoc w₁ w₄ Tw.eval) ◁ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ≫ (α_ _ _ _).inv ≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ aiT ◁ ((GTT ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ≫ (α_ _ _ _).inv ≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ (((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ aiT ◁ ((GTT ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT' ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocCounit w₁ w₄ Tw.eval).inv ((𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ≫ (α_ _ _ _).inv ≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV'))]
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((aiT ≫ GTT) ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv ≫ (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ aT')) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ ((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (assoc w₁ (v ⊗ w₄) Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ≫ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ ((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv]
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (assoc w₁ (v ⊗ w₄) Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)))) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv ≫ ((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ aT')) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ 𝟙 _ := by
        bicategory
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (assocCounit w₁ w₄ Tw.eval).inv ▷ ((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ aiT ◁ (((assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ (assoc w₁ (v ⊗ w₄) Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)))) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') ▷ (assoc w₁ (v ⊗ w₄) Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S))) ≫ (((GT ≫ (𝟙 w₁ ⊗ₘ aiV)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv)) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange ((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv]
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫
          (((assocCounit w₁ w₄ Tw.eval).inv ▷ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ≫ (α_ _ _ _).hom ≫ aiT ◁ (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)).inv ▷ assoc w₁ (v ⊗ w₄) Tw.eval ≫ (α_ _ _ _).hom) ▷ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') ▷ (assoc w₁ (v ⊗ w₄) Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)))) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ ((((GT ≫ (𝟙 w₁ ⊗ₘ aiV)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (((λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ◁ (assocCounit w₁ (v ⊗ w₄) Tw.eval).inv) ▷ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ aiT') ▷ (assoc w₁ (v ⊗ w₄) Tw.eval ≫ (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)))) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ ((((GT ≫ (𝟙 w₁ ⊗ₘ aiV)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ 𝟙 _ := by
        rw [counitCarry_solved]
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (((𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 Tw.eval)) ◁ (assocCounit w₁ (v ⊗ w₄) Tw.eval).inv ≫ (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ (aiT' ≫ assoc w₁ (v ⊗ w₄) Tw.eval)) ▷ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          ((((GT ≫ (𝟙 w₁ ⊗ₘ aiV)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm).inv ⊗≫ (tlComp₂₂ w₁ (blockInterchange (insOne E w₄) (srcIns Tw.eval S))).hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ (((tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv ▷ 𝟙 _ ≫ (GT ≫ (𝟙 w₁ ⊗ₘ aiV)) ◁ (assocCounit w₁ (v ⊗ w₄) Tw.eval).inv) ▷ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          ((((GT ≫ (𝟙 w₁ ⊗ₘ aiV)) ≫ aiT') ◁ (slotKappa w₁ (v ⊗ w₄) (srcIns Tw.eval S)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)).inv (assocCounit w₁ (v ⊗ w₄) Tw.eval).inv]
    _ = _ := by
        bicategory

/-! ### XT-4 helpers (G4 worker). The formal cell `block₂₃TCell` and `block₂₃T_eq_cell`, and the four words `xt4SrcW`,
`xt4TgtW`, `xt4PreSrcW`, `xt4PreTgtW`, are G3's (worker a7c52, `lean/.sandbox/G3/xicoreT/set/G3XT/XT4_cells.lean`,
`XT4_work.lean`), copied verbatim. -/

section XT4Helpers

/-- The pentagon for `a•`: `a•_{X,Y,Z⊗W} → (X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W}` (two counits of
`a` inserted, `c5_cPentPP`). -/
def xt4_cPentInv (X Y Z W : Obj B) :
    Cell (Word.assocInv X Y (Z.tensor W))
      ((Word.whiskerL X (Word.assocInv Y Z W)).comp ((Word.assocInv X (Y.tensor Z) W).comp
        ((Word.whiskerR (Word.assocInv X Y Z) W).comp (Word.assoc (X.tensor Y) Z W)))) :=
  let ai : Word _ _ := Word.assocInv X Y (Z.tensor W)
  let xa : Word _ _ := Word.whiskerL X (Word.assoc Y Z W)
  let xai : Word _ _ := Word.whiskerL X (Word.assocInv Y Z W)
  let a₂ : Word _ _ := Word.assoc X (Y.tensor Z) W
  let ai₂ : Word _ _ := Word.assocInv X (Y.tensor Z) W
  .trans (.symm (.idComp ai))
    (.trans (.compR (.trans (.symm (.whiskerLId X (Y.tensor (Z.tensor W))))
        (.trans (.whiskerL X (.symm (.assocCounit Y Z W))) (.symm (.whiskerLComp X (Word.assocInv Y Z W) (Word.assoc Y Z W))))) ai)
      (.trans (.compAssoc xai xa ai)
        (.compL xai (.trans (.symm (.idComp (xa.comp ai)))
          (.trans (.compR (.symm (.assocCounit X (Y.tensor Z) W)) (xa.comp ai))
            (.trans (.compAssoc ai₂ a₂ (xa.comp ai))
              (.compL ai₂ (.trans (.symm (.compAssoc a₂ xa ai)) (c5_cPentPP X Y Z W)))))))))

/-- The pentagon in the form `a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) → (a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` (a counit of `a`
whiskered, inserted). -/
def xt4_cPentC (X Y Z W : Obj B) :
    Cell ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W)))
      ((Word.whiskerR (Word.assocInv X Y Z) W).comp ((Word.assoc (X.tensor Y) Z W).comp (Word.assoc X Y (Z.tensor W)))) :=
  let P : Word _ _ := (Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))
  .trans (.symm (.idComp P))
    (.trans (.compR (.trans (.symm (.whiskerRId (X.tensor (Y.tensor Z)) W))
        (.trans (.whiskerR (.symm (.assocCounit X Y Z)) W) (.symm (.whiskerRComp (Word.assocInv X Y Z) (Word.assoc X Y Z) W)))) P)
      (.trans (.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) (Word.whiskerR (Word.assoc X Y Z) W) P)
        (.compL (Word.whiskerR (Word.assocInv X Y Z) W) (.pentagon X Y Z W))))

/-- **The bookkeeping cell of the stacked merge `mergeUnder₂`, generic in the strand words**: from
`cross_{u,t⊗T} ⊙ (U_u ⊗ cross_{t,T})` to the stacked block around the hexagon's target `wHexR Z u t`. The unit of
`a_{z₁,z₂,t⊗T}` cancelled under `U_u`; the pentagon of `a•` at `(Z,u,t,T)` after the naturality of `a•` at `(U,U,a•_{u,t,T})`;
`b_{Z,u} ⊗ U_{t⊗T}` through `a_{Z⊗u,t,T}` (`assocNatL`); the pentagon at `(u,Z,t,T)`; the unit of `a_{Z,t,T}` cancelled
under `U_u`; `U_u ⊗ (b_{Z,t} ⊗ U_T)` through `a_{u,Z⊗t,T}` (`assocNatM`); the pentagon at `(u,t,Z,T)` with the counit;
the five hexagon letters merged under `⊗ U_T`. At `t := .atom (v ⊗ w₄)` and at `t := (.atom v).tensor (.atom w₄)` it
evaluates to the same 2-cell. -/
def xt4_mergeUnder₂Cell (z₁ z₂ u t Tw : Obj B) :
    Cell (.comp (wCrossUnder z₁ z₂ u (t.tensor Tw)) (.whiskerL u (wCrossUnder z₁ z₂ t Tw)))
      (wBlock₂T z₁ z₂ u t Tw (wHexR (z₁.tensor z₂) u t)) :=
  let Z : Obj B := z₁.tensor z₂
  let tT : Obj B := t.tensor Tw
  let A1 : Word _ _ := Word.assocInv z₁ z₂ (u.tensor tT)
  let A2 : Word _ _ := Word.assocInv Z u tT
  let Bb : Word _ _ := Word.whiskerR (Word.braid Z u) tT
  let A3 : Word _ _ := Word.assoc u Z tT
  let A4 : Word _ _ := Word.whiskerL u (Word.assoc z₁ z₂ tT)
  let A5 : Word _ _ := Word.assocInv z₁ z₂ tT
  let A6 : Word _ _ := Word.assocInv Z t Tw
  let B2 : Word _ _ := Word.whiskerR (Word.braid Z t) Tw
  let A7 : Word _ _ := Word.assoc t Z Tw
  let A8 : Word _ _ := Word.whiskerL t (Word.assoc z₁ z₂ Tw)
  let rest' : Word _ _ := B2.comp (A7.comp A8)
  let rest : Word _ _ := A6.comp rest'
  let inner : Word _ _ := A5.comp rest
  let D1 : Word _ _ := Word.whiskerL z₁ (Word.whiskerL z₂ (Word.assocInv u t Tw))
  let D2 : Word _ _ := Word.assocInv z₁ z₂ ((u.tensor t).tensor Tw)
  let D3 : Word _ _ := Word.assocInv Z (u.tensor t) Tw
  let h1 : Word _ _ := Word.assocInv Z u t
  let h2 : Word _ _ := Word.whiskerR (Word.braid Z u) t
  let h3 : Word _ _ := Word.assoc u Z t
  let h4 : Word _ _ := Word.whiskerL u (Word.braid Z t)
  let h5 : Word _ _ := Word.assocInv u t Z
  let D4 : Word _ _ := Word.assoc (u.tensor t) Z Tw
  let D5 : Word _ _ := Word.assoc u t (Z.tensor Tw)
  let D6 : Word _ _ := Word.whiskerL u (Word.whiskerL t (Word.assoc z₁ z₂ Tw))
  let aX : Word _ _ := Word.assoc (Z.tensor u) t Tw
  let aY : Word _ _ := Word.assoc (u.tensor Z) t Tw
  let aM : Word _ _ := Word.assoc u (Z.tensor t) Tw
  let aN : Word _ _ := Word.assoc u (t.tensor Z) Tw
  let aZ : Word _ _ := Word.assoc Z t Tw
  let X : Word _ _ := D4.comp (D5.comp D6)
  -- α: the unit of `a_{z₁,z₂,t⊗T}` cancelled under `U_u`
  let cα : Cell ((A1.comp (A2.comp (Bb.comp (A3.comp A4)))).comp (Word.whiskerL u inner))
      (A1.comp (A2.comp (Bb.comp (A3.comp (Word.whiskerL u rest))))) :=
    .trans (.compAssoc A1 _ _) (.compL A1 (.trans (.compAssoc A2 _ _) (.compL A2 (.trans (.compAssoc Bb _ _)
      (.compL Bb (.trans (.compAssoc A3 A4 _) (.compL A3 (.trans (.whiskerLComp u (Word.assoc z₁ z₂ tT) inner)
        (.whiskerL u (.trans (.symm (.compAssoc _ A5 rest))
          (.trans (.compR (.symm (.assocUnit z₁ z₂ tT)) rest) (.idComp rest))))))))))))
  -- β: `a•_{z₁,z₂,u⊗tT} ⊙ a•_{Z,u,tT}` to `D1 ⊙ D2 ⊙ D3 ⊙ (h1 ⊗ T) ⊙ a_{Z⊗u,t,T}`
  let Rest : Word _ _ := Bb.comp (A3.comp (Word.whiskerL u rest))
  let cβ : Cell (A1.comp (A2.comp Rest))
      (D1.comp (D2.comp (D3.comp ((Word.whiskerR h1 Tw).comp (aX.comp Rest))))) :=
    .trans (.compL A1 (.compR (xt4_cPentInv Z u t Tw) Rest))
      (.trans (.compL A1 (.compAssoc _ _ Rest))
        (.trans (.symm (.compAssoc A1 _ _))
          (.trans (.compR (.symm (.assocInvNatR z₁ z₂ (Word.assocInv u t Tw))) _)
            (.trans (.compAssoc D1 D2 _)
              (.compL D1 (.compL D2 (.trans (.compAssoc D3 _ Rest) (.compL D3 (.compAssoc _ aX Rest)))))))))
  -- γ: `b_{Z,u} ⊗ U_{tT}` through `a_{Z⊗u,t,T}`
  let cγ : Cell (aX.comp (Bb.comp (A3.comp (Word.whiskerL u rest))))
      ((Word.whiskerR h2 Tw).comp (aY.comp (A3.comp (Word.whiskerL u rest)))) :=
    .trans (.symm (.compAssoc aX Bb _))
      (.trans (.compR (.symm (.assocNatL (Word.braid Z u) t Tw)) _) (.compAssoc _ aY _))
  -- δ: the pentagon at `(u, Z, t, T)`
  let cδ : Cell (aY.comp (A3.comp (Word.whiskerL u rest)))
      ((Word.whiskerR h3 Tw).comp (aM.comp ((Word.whiskerL u aZ).comp (Word.whiskerL u rest)))) :=
    .trans (.symm (.compAssoc aY A3 _))
      (.trans (.compR (.symm (.pentagon u Z t Tw)) _)
        (.trans (.compAssoc _ _ _) (.compL _ (.compAssoc aM _ _))))
  -- ε: the unit of `a_{Z,t,T}` cancelled under `U_u`
  let cε : Cell ((Word.whiskerL u aZ).comp (Word.whiskerL u rest)) (Word.whiskerL u rest') :=
    .trans (.whiskerLComp u aZ rest)
      (.whiskerL u (.trans (.symm (.compAssoc aZ A6 rest')) (.trans (.compR (.symm (.assocUnit Z t Tw)) rest') (.idComp rest'))))
  -- ζ: `U_u ⊗ (b_{Z,t} ⊗ U_T)` through `a_{u,Z⊗t,T}`
  let cζ : Cell (aM.comp (Word.whiskerL u rest'))
      ((Word.whiskerR h4 Tw).comp (aN.comp (Word.whiskerL u (A7.comp A8)))) :=
    .trans (.compL aM (.symm (.whiskerLComp u B2 (A7.comp A8))))
      (.trans (.symm (.compAssoc aM _ _))
        (.trans (.compR (.symm (.assocNatM u (Word.braid Z t) Tw)) _) (.compAssoc _ aN _)))
  -- η: the pentagon at `(u, t, Z, T)` with the counit
  let cη : Cell (aN.comp (Word.whiskerL u (A7.comp A8))) ((Word.whiskerR h5 Tw).comp X) :=
    .trans (.compL aN (.symm (.whiskerLComp u A7 A8)))
      (.trans (.symm (.compAssoc aN _ _))
        (.trans (.compR (xt4_cPentC u t Z Tw) _)
          (.trans (.compAssoc _ _ _) (.compL _ (.compAssoc D4 D5 D6)))))
  -- θ: the five hexagon letters merged under `⊗ U_T`
  let cθ : Cell ((Word.whiskerR h1 Tw).comp ((Word.whiskerR h2 Tw).comp ((Word.whiskerR h3 Tw).comp
      ((Word.whiskerR h4 Tw).comp ((Word.whiskerR h5 Tw).comp X)))))
      ((Word.whiskerR (h1.comp (h2.comp (h3.comp (h4.comp h5)))) Tw).comp X) :=
    .trans (.compL _ (.compL _ (.compL _ (c5_cMergeR h4 h5 Tw X))))
      (.trans (.compL _ (.compL _ (c5_cMergeR h3 (h4.comp h5) Tw X)))
        (.trans (.compL _ (c5_cMergeR h2 (h3.comp (h4.comp h5)) Tw X))
          (c5_cMergeR h1 (h2.comp (h3.comp (h4.comp h5))) Tw X)))
  -- the assembly, then the final re-association
  .trans cα (.trans cβ
    (.trans (.compL D1 (.compL D2 (.compL D3 (.compL _ cγ))))
      (.trans (.compL D1 (.compL D2 (.compL D3 (.compL _ (.compL _ cδ)))))
        (.trans (.compL D1 (.compL D2 (.compL D3 (.compL _ (.compL _ (.compL _ (.compL aM cε)))))))
          (.trans (.compL D1 (.compL D2 (.compL D3 (.compL _ (.compL _ (.compL _ cζ))))))
            (.trans (.compL D1 (.compL D2 (.compL D3 (.compL _ (.compL _ (.compL _ (.compL _ cη)))))))
              (.trans (.compL D1 (.compL D2 (.compL D3 cθ)))
                (.trans (.compL D1 (.symm (.compAssoc D2 D3 _)))
                  (.trans (.symm (.compAssoc D1 (D2.comp D3) _))
                    (.compR (.symm (.compAssoc D1 D2 D3)) _))))))))))

set_option maxHeartbeats 3000000 in
/-- The two instances of the merge cell at a bundle, `t := .atom (v ⊗ w₄)` and `t := (.atom v).tensor (.atom w₄)`, have
the same 2-cell (the words differ only in the splitting of the strand, which `Obj.eval` forgets). -/
theorem xt4_mergeUnder₂Cell_eval_bundle (z₁ z₂ u v w₄ : B) (Tw : Obj B) :
    (xt4_mergeUnder₂Cell (.atom z₁) (.atom z₂) (.atom u) (.atom (v ⊗ w₄)) Tw).eval =
      (xt4_mergeUnder₂Cell (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom v).tensor (.atom w₄)) Tw).eval := by
  rfl

/-- (G3, a7c52) The formal cell of `block₂₃T`: the two nesting letters merged into the prefix (two tensorators), the suffix's
last letter `U_{u⊗(t⊗r)} ⊗ a` carried through `a_{t,r,Z⊗T}` by `Cell.assocNatR` (the 2-cell `slotKappa t r a`) under `U_u ⊗ −`. -/
def block₂₃TCell (z₁ z₂ u t r Tw : Obj B) :
    Cell (.comp (.whiskerL z₁ (.whiskerL z₂ (.whiskerL u (.assocInv t r Tw))))
        (.comp (wBlock₂T z₁ z₂ u (t.tensor r) Tw (.braid (z₁.tensor z₂) (u.tensor (t.tensor r))))
          (.whiskerL u (.assoc t r (z₁.tensor (z₂.tensor Tw))))))
      (wBlock₃T z₁ z₂ u t r Tw (.braid (z₁.tensor z₂) (u.tensor (t.tensor r)))) :=
  let A : Word _ _ := .whiskerL z₁ (.whiskerL z₂ (.whiskerL u (.assocInv t r Tw)))
  let X₂ : Word _ _ := .whiskerL z₁ (.whiskerL z₂ (.assocInv u (t.tensor r) Tw))
  let M : Word _ _ := .whiskerL z₁ (.whiskerL z₂ (.comp (.whiskerL u (.assocInv t r Tw)) (.assocInv u (t.tensor r) Tw)))
  let b₁ : Word _ _ := .assocInv z₁ z₂ ((u.tensor (t.tensor r)).tensor Tw)
  let b₂ : Word _ _ := .assocInv (z₁.tensor z₂) (u.tensor (t.tensor r)) Tw
  let b₃ : Word _ _ := .whiskerR (.braid (z₁.tensor z₂) (u.tensor (t.tensor r))) Tw
  let b₄ : Word _ _ := .assoc (u.tensor (t.tensor r)) (z₁.tensor z₂) Tw
  let b₅ : Word _ _ := .assoc u (t.tensor r) ((z₁.tensor z₂).tensor Tw)
  let b₆ : Word _ _ := .whiskerL u (.whiskerL (t.tensor r) (.assoc z₁ z₂ Tw))
  let c : Word _ _ := .whiskerL u (.assoc t r (z₁.tensor (z₂.tensor Tw)))
  let a₇ : Word _ _ := .assoc t r ((z₁.tensor z₂).tensor Tw)
  let a₈ : Word _ _ := .whiskerL t (.whiskerL r (.assoc z₁ z₂ Tw))
  let S : Word _ _ := b₃.comp (b₄.comp (b₅.comp b₆))
  let P : Word _ _ := (X₂.comp b₁).comp b₂
  let P' : Word _ _ := (M.comp b₁).comp b₂
  let s₁ : Cell _ _ := .symm (.compAssoc A (P.comp S) c)
  let s₂ : Cell _ _ := .compR (.symm (.compAssoc A P S)) c
  let m : Cell (A.comp P) P' :=
    .trans (.symm (.compAssoc A (X₂.comp b₁) b₂))
      (.trans (.compR (.symm (.compAssoc A X₂ b₁)) b₂)
        (.compR (.compR (.trans (.whiskerLComp z₁ _ _) (.whiskerL z₁ (.whiskerLComp z₂ _ _))) b₁) b₂))
  let s₃ : Cell _ _ := .compR (.compR m S) c
  let s₄ : Cell _ _ := .compAssoc P' S c
  let s₅ : Cell _ _ := .compL P' (.trans (.compAssoc b₃ (b₄.comp (b₅.comp b₆)) c)
    (.compL b₃ (.trans (.compAssoc b₄ (b₅.comp b₆) c) (.compL b₄ (.compAssoc b₅ b₆ c)))))
  let k : Cell (b₆.comp c) (.whiskerL u (a₇.comp a₈)) :=
    .trans (.whiskerLComp u _ _)
      (.trans (.whiskerL u (.assocNatR t r (.assoc z₁ z₂ Tw)))
        (.trans (.symm (.whiskerLComp u a₇ a₈)) (.whiskerLComp u a₇ a₈)))
  let s₆ : Cell _ _ := .compL P' (.compL b₃ (.compL b₄ (.compL b₅ k)))
  .trans s₁ (.trans s₂ (.trans s₃ (.trans s₄ (.trans s₅ s₆))))

/-- (G3, a7c52) `block₂₃T` is the 2-cell of `block₂₃TCell`. -/
theorem block₂₃T_eq_cell (z₁ z₂ u t r : B) (Tw : Obj B) :
    block₂₃T z₁ z₂ u t r Tw = (block₂₃TCell (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) Tw).eval := by
  ext
  dsimp only [block₂₃T, block₂₃TCell, Cell.eval, Word.eval, Obj.eval, tlComp₂₁, tlComp₂₂, tlWhisk, tlIso, whiskerLeftIso,
    whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, tensorIsoL, slotKappa, tensorIdLeft, PrelaxFunctor.map₂Iso,
    Functor.mapIso, PrelaxFunctor.mapFunctor, Iso.prod, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso]
  bicategory

/-- (G3, a7c52) The source word of `block₂₃T z₁ z₂ w₁ v w₄ Tw` (the left side's 1-cell before the merge of three). -/
abbrev xt4SrcW (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    Word ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))))
      ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))) :=
  .comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.whiskerL (.atom w₁) (.assocInv (.atom v) (.atom w₄) Tw))))
    (.comp (wBlock₂T (.atom z₁) (.atom z₂) (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) Tw
        (.braid (oZ z₁ z₂) ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄)))))
      (.whiskerL (.atom w₁) (.assoc (.atom v) (.atom w₄) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)))))

/-- (G3, a7c52) The target word: the stacked three-strand block. -/
abbrev xt4TgtW (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    Word ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))))
      ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))) :=
  wBlock₃T (.atom z₁) (.atom z₂) (.atom w₁) (.atom v) (.atom w₄) Tw
    (.braid (oZ z₁ z₂) ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))))

/-- (G3, a7c52) The source word of the right side's structural prefix. -/
abbrev xt4PreSrcW (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    Word ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))))
      ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))) :=
  .comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.whiskerL (.atom w₁) (.assocInv (.atom v) (.atom w₄) Tw))))
    (.comp (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) (((Obj.atom v).tensor (.atom w₄)).tensor Tw))
        (.whiskerL (.atom w₁) (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v).tensor (.atom w₄)) Tw)))
      (.whiskerL (.atom w₁) (.assoc (.atom v) (.atom w₄) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)))))

/-- (G3, a7c52) The target word of the prefix: the source of `mergeUnder₃`. -/
abbrev xt4PreTgtW (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    Word ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))))
      ((Obj.atom w₁).tensor ((Obj.atom v).tensor ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))) :=
  .comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))
    (.whiskerL (.atom w₁) (wBlock₂T (.atom z₁) (.atom z₂) (.atom v) (.atom w₄) Tw (.braid (oZ z₁ z₂) ((Obj.atom v).tensor (.atom w₄)))))

/-- `block₂₃T` is the bookkeeping between its words (`block₂₃T_eq_cell`, `rebr_eq_cell`). -/
theorem xt4_block₂₃T_eq_rebr (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    block₂₃T z₁ z₂ w₁ v w₄ Tw = rebr (xt4SrcW z₁ z₂ w₁ v w₄ Tw) (xt4TgtW z₁ z₂ w₁ v w₄ Tw) (id rfl) := by
  rw [block₂₃T_eq_cell]
  exact (rebr_eq_cell _ _).symm

/-- **`mergeUnder₂` at the bundle `v ⊗ w₄`, in the split words**: `mergeUnder₂ z₁ z₂ u (v ⊗ w₄) Tw` is `(hexR Z u (v ⊗ w₄))⁻¹ ⊗ U_T`
in its context, framed by the bookkeeping of the words whose strand `v ⊗ w₄` is the pair `(.atom v).tensor (.atom w₄)` (so that
it composes with `mergeUnder₃ z₁ z₂ u v w₄ Tw`): `mergeUnder₂_rebrConjT` with its `rebr` replaced by `xt4_mergeUnder₂Cell`,
read at the split strand (`xt4_mergeUnder₂Cell_eval_bundle`). -/
theorem xt4_mergeUnder₂_bundle_rebrConj (z₁ z₂ u v w₄ : B) (Tw : Obj B) :
    mergeUnder₂ z₁ z₂ u (v ⊗ w₄) Tw =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) (((Obj.atom v).tensor (.atom w₄)).tensor Tw))
          (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v).tensor (.atom w₄)) Tw)))
        ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) ((Obj.atom v).tensor (.atom w₄)) Tw))).comp
            (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))).tensor Tw))).comp
            (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))) Tw)).comp
          ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄)))) Tw).comp
            ((Word.assoc ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))) (oZ z₁ z₂) Tw).comp
              ((Word.assoc (.atom u) ((Obj.atom v).tensor (.atom w₄)) ((oZ z₁ z₂).tensor Tw)).comp
                (Word.whiskerL (.atom u) (Word.whiskerL ((Obj.atom v).tensor (.atom w₄)) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) ((Obj.atom v).tensor (.atom w₄)) Tw))).comp
              (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))).tensor Tw))).comp
              (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))) Tw)).comp
            (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) ((Obj.atom v).tensor (.atom w₄))) Tw))
          (trW (hexW (oZ z₁ z₂) (.atom u) ((Obj.atom v).tensor (.atom w₄))).symm Tw)
          ((Word.whiskerR (Word.assocInv (.atom u) ((Obj.atom v).tensor (.atom w₄)) (oZ z₁ z₂)) Tw).comp
            ((Word.assoc ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))) (oZ z₁ z₂) Tw).comp
              ((Word.assoc (.atom u) ((Obj.atom v).tensor (.atom w₄)) ((oZ z₁ z₂).tensor Tw)).comp
                (Word.whiskerL (.atom u) (Word.whiskerL ((Obj.atom v).tensor (.atom w₄)) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))) := by
  rw [mergeUnder₂]
  erw [rebr_eq_cell (xt4_mergeUnder₂Cell (.atom z₁) (.atom z₂) (.atom u) (.atom (v ⊗ w₄)) Tw)]
  rw [xt4_mergeUnder₂Cell_eval_bundle,
    ← rebr_eq_cell (xt4_mergeUnder₂Cell (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom v).tensor (.atom w₄)) Tw) (id rfl)]
  show rebr _ _ _ ≪≫ ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) ((Obj.atom v).tensor (.atom w₄)) Tw))).comp
      (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))).tensor Tw))).comp
      (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))) Tw))
    (trW (hexRVar₁W (oZ z₁ z₂) (.atom u) ((Obj.atom v).tensor (.atom w₄))).symm Tw)
    ((Word.assoc ((Obj.atom u).tensor ((Obj.atom v).tensor (.atom w₄))) (oZ z₁ z₂) Tw).comp
      ((Word.assoc (.atom u) ((Obj.atom v).tensor (.atom w₄)) ((oZ z₁ z₂).tensor Tw)).comp
        (Word.whiskerL (.atom u) (Word.whiskerL ((Obj.atom v).tensor (.atom w₄)) (Word.assoc (.atom z₁) (.atom z₂) Tw))))) = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- The five squares of `crossUnder_natural w₁ (assocInv v w₄ T)` as formal cells, pasted (`c5_cellCompNat`): `κ•_{z₁,z₂}`,
`κ•_{Z,w₁}` (`assocInvNatR`), the interchange of `b_{Z,w₁}` with `a•_{v,w₄,T}`, `κ_{w₁,Z}` (`assocNatR`) and
`U_{w₁} ⊗ κ_{z₁,z₂}` (the tensorator, `assocNatR`, the tensorator back). -/
def xt4_crossUnderNatCell (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    Cell (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.whiskerL (.atom w₁) (.assocInv (.atom v) (.atom w₄) Tw))))
        (wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) (((Obj.atom v).tensor (.atom w₄)).tensor Tw)))
      (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))
        (.whiskerL (.atom w₁) (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom v) (.atom w₄) Tw))))) :=
  let Z : Obj B := (Obj.atom z₁).tensor (.atom z₂)
  let a : Word _ _ := Word.assocInv (.atom v) (.atom w₄) Tw
  c5_cellCompNat (.assocInvNatR (.atom z₁) (.atom z₂) (.whiskerL (.atom w₁) a))
    (c5_cellCompNat (.assocInvNatR Z (.atom w₁) a)
      (c5_cellCompNat (.symm (.interchange (Word.braid Z (.atom w₁)) a (Or.inr rfl)))
        (c5_cellCompNat (.assocNatR (.atom w₁) Z a)
          (.trans (.whiskerLComp (.atom w₁) (.whiskerL Z a) (.assoc (.atom z₁) (.atom z₂) (((Obj.atom v).tensor (.atom w₄)).tensor Tw)))
            (.trans (.whiskerL (.atom w₁) (.assocNatR (.atom z₁) (.atom z₂) a))
              (.symm (.whiskerLComp (.atom w₁) (.assoc (.atom z₁) (.atom z₂) ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw)))
                (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) a)))))))))

/-- The right side's structural prefix as a formal cell: the nesting letter carried across `crossUnder w₁` (the five
squares), the tensorator merging `U_{w₁} ⊗ cross_{v⊗w₄,T}` and `U_{w₁} ⊗ a_{v,w₄,Z'}`, the tensorator of `tlComp₂₁`, and
`bundleRebrCell` under `U_{w₁} ⊗ −`. -/
def xt4_prefixCell (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) : Cell (xt4PreSrcW z₁ z₂ w₁ v w₄ Tw) (xt4PreTgtW z₁ z₂ w₁ v w₄ Tw) :=
  let A : Word _ _ := .whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.whiskerL (.atom w₁) (.assocInv (.atom v) (.atom w₄) Tw)))
  let cUB : Word _ _ := wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) (((Obj.atom v).tensor (.atom w₄)).tensor Tw)
  let cU' : Word _ _ := wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) ((Obj.atom v).tensor ((Obj.atom w₄).tensor Tw))
  let cUvw : Word _ _ := wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v).tensor (.atom w₄)) Tw
  let W : Word _ _ := .whiskerL (.atom w₁) cUvw
  let aV : Word _ _ := .assoc (.atom v) (.atom w₄) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))
  let Y : Word _ _ := .whiskerL (.atom w₁) aV
  let g : Word _ _ := .whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom v) (.atom w₄) Tw))
  let G : Word _ _ := .whiskerL (.atom w₁) g
  .trans (.compL A (.compAssoc cUB W Y))
    (.trans (.symm (.compAssoc A cUB (W.comp Y)))
      (.trans (.compR (xt4_crossUnderNatCell z₁ z₂ w₁ v w₄ Tw) (W.comp Y))
        (.trans (.compAssoc cU' G (W.comp Y))
          (.compL cU' (.trans (.compL G (.whiskerLComp (.atom w₁) cUvw aV))
            (.trans (.whiskerLComp (.atom w₁) g (cUvw.comp aV))
              (.whiskerL (.atom w₁) (bundleRebrCell z₁ z₂ v w₄ Tw))))))))

/-- **The right side's prefix is the bookkeeping between its words**: `crossUnder_natural`, the tensorators and
`bundleRebr` are the 2-cell of `xt4_prefixCell` (`bundleRebr_rebr_eq`; the coherence of `≪⊗≫` by `bicategory`), hence
`rebr` (`rebr_eq_cell`). -/
theorem xt4_prefix_eq_rebr (z₁ z₂ w₁ v w₄ : B) (Tw : Obj B) :
    (Iso.refl ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval))) ≫
          ((crossUnder z₁ z₂ w₁ ((v ⊗ w₄) ⊗ Tw.eval) ≫ (𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval)) ≫
            (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))))) ≪⊗≫
        whiskerRightIso (crossUnder_natural w₁ (assocInv v w₄ Tw.eval))
          ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) ≫ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪⊗≫
        whiskerLeftIso (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
          (whiskerLeftIso (𝟙 w₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv v w₄ Tw.eval)))
              (tensorLeftComp w₁ (crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫
            tlComp₂₁ w₁ (bundleRebr z₁ z₂ v w₄ Tw)) ≪⊗≫
        Iso.refl (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ crossBlock₂T z₁ z₂ v w₄ Tw.eval))) =
      rebr (xt4PreSrcW z₁ z₂ w₁ v w₄ Tw) (xt4PreTgtW z₁ z₂ w₁ v w₄ Tw) (id rfl) := by
  rw [rebr_eq_cell (xt4_prefixCell z₁ z₂ w₁ v w₄ Tw), bundleRebr_rebr_eq]
  ext
  dsimp only [xt4_prefixCell, xt4_crossUnderNatCell, bundleRebrCell, c5_cellCompNat, Cell.eval, Word.eval, Obj.eval,
    crossUnder_natural, compNat, slotKappa, slotKappaInv, tensorIdLeft, tlComp₂₁, tlComp₂₂, tlWhisk, tlIso, tensorIsoL,
    whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Functor.mapIso,
    PrelaxFunctor.mapFunctor, Iso.prod, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso]
  bicategory

end XT4Helpers

/-- **(XT-4) The merge of three through the merge of two, stacked** (proof and the `xt4_` helpers above: G4's worker, `lean/.sandbox/G4/xt6/JumpXiCoreT_G4_XT4.lean`, md5 470188ccf31947a2109d95580a644daf; `block₂₃TCell`, `block₂₃T_eq_cell`, `xt4*W`: a7c52) (the T-twin of `mergeTop₃_eq_mergeTop₂`, read with
R1's `crossUnder_natural`): the merge `mergeUnder₂ w₁ (v ⊗ w₄)` of the bundle with the nesting letter `U_{w₁} ⊗ a•_{v,w₄,T}`
before and `U_{w₁} ⊗ a_{v,w₄,Z'}` after, rebracketed to the three-strand block by `block₂₃T`, is: the nesting letter
carried across `crossUnder w₁ −` (`crossUnder_natural w₁ a•_{v,w₄,T}`, G3's `JumpStrandNat`), `bundleRebr v w₄` under
`U_{w₁} ⊗ −` (with the tensorator), then `mergeUnder₃ w₁ v w₄`. Both sides are structural isos between the same two
1-cells (one braiding `b_{Z,w₁⊗(v⊗w₄)} ⊗ U_T` each, inside the merges' hexagons `hexRVar₁ Z w₁ (v ⊗ w₄)`, the same on both
sides).
**Route.** Every factor is a `rebr` or the 2-cell of an explicit `Cell`: `mergeUnder₂`, `mergeUnder₃` are `rebr ≪≫
(hexagon in context)` (Jump.lean l.218–240; `mergeUnder₂_rebrConjT`, `mergeUnder₃_rebrConj` of MergeAssocStacked give
their normal forms), `bundleRebr` by `bundleRebr_eq_cells` (`Cell.assocNatR`), `block₂₃T` by its definition
(`tlComp₂₁`, `tensorLeftComp`, `tlComp₂₂ w₁ (slotKappa v w₄ a)`: `tensorLeftComp_eq_rebr`, `assocNat_id_id_eq_rebr`),
`crossUnder_natural` (five pieces: `slotKappaInv` twice, `blockInterchange (braid Z w₁) a•`, `slotKappa`, `tlComp₂₂ w₁
slotKappa`: `assocNat_id_id_eq_rebr`, `assocInvNat_id_id_eq_rebr`, `braidNat_id_eq_rebr`, `tensorLeftComp_eq_rebr`), the
associators (`associator_eq_rebr`). Cut both sides at the hexagon; each structural segment is one `rebr` (`rebr_trans`,
`rebr_compL/R`, `rebr_whiskerL/R`, or one explicit `Cell` and `rebr_eq_cell`); `Cell.eval_unique` closes (G2's C6/R5
pattern; G3's `mergeUnder_assoc` is the model, MergeAssocStacked l.256). Footprint: the bookkeeping node only. -/
theorem mergeUnder₃_conv :
    whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ aiV)))
        (whiskerRightIso (mergeUnder₂ z₁ z₂ w₁ (v ⊗ w₄) Tw) (𝟙 w₁ ⊗ₘ aV')) ≪≫ block₂₃T z₁ z₂ w₁ v w₄ Tw =
      Iso.refl _ ≪⊗≫ whiskerRightIso (crossUnder_natural w₁ aiV)
          ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) ≫ (𝟙 w₁ ⊗ₘ aV')) ≪⊗≫
        whiskerLeftIso (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
          (whiskerLeftIso (𝟙 w₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiV)))
              (tensorLeftComp w₁ (crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) aV') ≪≫
            tlComp₂₁ w₁ (bundleRebr z₁ z₂ v w₄ Tw)) ≪⊗≫
        mergeUnder₃ z₁ z₂ w₁ v w₄ Tw := by
  have hsplit : (Iso.refl _ ≪⊗≫ whiskerRightIso (crossUnder_natural w₁ aiV)
          ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) ≫ (𝟙 w₁ ⊗ₘ aV')) ≪⊗≫
        whiskerLeftIso (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
          (whiskerLeftIso (𝟙 w₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiV)))
              (tensorLeftComp w₁ (crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) aV') ≪≫
            tlComp₂₁ w₁ (bundleRebr z₁ z₂ v w₄ Tw)) ≪⊗≫
        mergeUnder₃ z₁ z₂ w₁ v w₄ Tw) =
      (Iso.refl ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval))) ≫
          ((crossUnder z₁ z₂ w₁ ((v ⊗ w₄) ⊗ Tw.eval) ≫ (𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval)) ≫
            (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))))) ≪⊗≫
        whiskerRightIso (crossUnder_natural w₁ (assocInv v w₄ Tw.eval))
          ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) ≫ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪⊗≫
        whiskerLeftIso (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
          (whiskerLeftIso (𝟙 w₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv v w₄ Tw.eval)))
              (tensorLeftComp w₁ (crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval) (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫
            tlComp₂₁ w₁ (bundleRebr z₁ z₂ v w₄ Tw)) ≪⊗≫
        Iso.refl (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ crossBlock₂T z₁ z₂ v w₄ Tw.eval))) ≪≫
        mergeUnder₃ z₁ z₂ w₁ v w₄ Tw := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  rw [hsplit, xt4_prefix_eq_rebr, xt4_mergeUnder₂_bundle_rebrConj, mergeUnder₃_rebrConj]
  erw [rebr_trans_rebrConj]
  show wlIso (Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.whiskerL (.atom w₁) (Word.assocInv (.atom v) (.atom w₄) Tw))))
      (wrIso (rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom w₁) (((Obj.atom v).tensor (.atom w₄)).tensor Tw))
          (.whiskerL (.atom w₁) (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v).tensor (.atom w₄)) Tw)))
        ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) Tw))).comp
            (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))).tensor Tw))).comp
            (Word.assocInv (oZ z₁ z₂) ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))) Tw)).comp
          ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄)))) Tw).comp
            ((Word.assoc ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))) (oZ z₁ z₂) Tw).comp
              ((Word.assoc (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) ((oZ z₁ z₂).tensor Tw)).comp
                (Word.whiskerL (.atom w₁) (Word.whiskerL ((Obj.atom v).tensor (.atom w₄)) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) Tw))).comp
              (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))).tensor Tw))).comp
              (Word.assocInv (oZ z₁ z₂) ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))) Tw)).comp
            (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom w₁) ((Obj.atom v).tensor (.atom w₄))) Tw))
          (trW (hexW (oZ z₁ z₂) (.atom w₁) ((Obj.atom v).tensor (.atom w₄))).symm Tw)
          ((Word.whiskerR (Word.assocInv (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) (oZ z₁ z₂)) Tw).comp
            ((Word.assoc ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))) (oZ z₁ z₂) Tw).comp
              ((Word.assoc (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) ((oZ z₁ z₂).tensor Tw)).comp
                (Word.whiskerL (.atom w₁) (Word.whiskerL ((Obj.atom v).tensor (.atom w₄)) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))
        (Word.whiskerL (.atom w₁) (Word.assoc (.atom v) (.atom w₄) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))) ≪≫
      block₂₃T z₁ z₂ w₁ v w₄ Tw = _
  rw [rebrConj_wrIso, rebrConj_ctx_wr, rebrConj_wlIso, rebrConj_wl_ctx, xt4_block₂₃T_eq_rebr]
  erw [rebrConj_trans_rebr]
  refine rebrConj_ctx' (trW (hexW (oZ z₁ z₂) (.atom w₁) ((Obj.atom v).tensor (.atom w₄))).symm Tw)
    ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) ((Word.whiskerL (.atom w₁) (Word.assocInv (.atom v) (.atom w₄) Tw)).comp (Word.assocInv (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) Tw)))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))) Tw)).comp (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom w₁) ((Obj.atom v).tensor (.atom w₄))) Tw))
    ((Word.whiskerR (Word.assocInv (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) (oZ z₁ z₂)) Tw).comp ((Word.assoc ((Obj.atom w₁).tensor ((Obj.atom v).tensor (.atom w₄))) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom w₁) ((Obj.atom v).tensor (.atom w₄)) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom w₁) ((Word.assoc (.atom v) (.atom w₄) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom v) (Word.whiskerL (.atom w₄) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))
    ?_ ?_ _ _
  all_goals exact id rfl

/-! ### XT-5 (G1): local names for the atoms of `rhsNestedT_hom_eq` and its two bookkeeping steps -/

local notation "jT" => (jumpUnderStrand w₄ Tw.eval S)
local notation "jSv" => (jumpUnderStrand v (w₄ ⊗ Tw.eval) S)
local notation "jSw" => (jumpUnderStrand w₁ (v ⊗ (w₄ ⊗ Tw.eval)) S)
local notation "jSw'" => (jumpUnderStrand w₁ ((v ⊗ w₄) ⊗ Tw.eval) S)
local notation "jSvw" => (jumpUnderStrand (v ⊗ w₄) Tw.eval S)
local notation "jSW" => (jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) Tw.eval S)
local notation "cU₄" => (crossUnder z₁ z₂ w₄ Tw.eval)
local notation "cUv" => (crossUnder z₁ z₂ v (w₄ ⊗ Tw.eval))
local notation "cU" => (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
local notation "cU'" => (crossUnder z₁ z₂ w₁ ((v ⊗ w₄) ⊗ Tw.eval))
local notation "cUvw" => (crossUnder z₁ z₂ (v ⊗ w₄) Tw.eval)
local notation "sI" => (srcIns Tw.eval S)
local notation "sIv'" => (srcIns (v ⊗ (w₄ ⊗ Tw.eval)) S)
local notation "sIvw" => (srcIns ((v ⊗ w₄) ⊗ Tw.eval) S)
local notation "sIW''" => (srcIns (w₁ ⊗ ((v ⊗ w₄) ⊗ Tw.eval)) S)
local notation "M₂" => (mergeUnder₂ z₁ z₂ v w₄ Tw)
local notation "M₂'" => (mergeUnder₂ z₁ z₂ w₁ (v ⊗ w₄) Tw)
local notation "M₃" => (mergeUnder₃ z₁ z₂ w₁ v w₄ Tw)
local notation "bb₁" => (bundleBook₁ v w₄ Tw.eval S)
local notation "bb₂" => (bundleBook₂ v w₄ Tw S)
local notation "BB₁" => (bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S)
local notation "BB₂" => (bundleBook₂ w₁ (v ⊗ w₄) Tw S)
local notation "sbp" => (srcBottomPast S (assocInv v w₄ Tw.eval))
local notation "sBP" => (srcBottomPast S (𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval))
local notation "cUn" => (crossUnder_natural (z₁ := z₁) (z₂ := z₂) w₁ (assocInv v w₄ Tw.eval))
local notation "bR" => (bundleRebr z₁ z₂ v w₄ Tw)
local notation "blk" => (block₂₃T z₁ z₂ w₁ v w₄ Tw)
local notation "cB₂T" => (crossBlock₂T z₁ z₂ v w₄ Tw.eval)
local notation "Uai" => (𝟙 w₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv v w₄ Tw.eval)))
local notation "ZZai" => (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval)))

/-- (XT-5, step 1) The inner block of the left side — the jumps under `w₄` and `v` and the inner merge, under `U_{w₁} ⊗ −`
— is `U_{w₁} ⊗ −` of the right side of L1 at `(v, w₄, Tw)` (`tlComp₁₂_nested`, `jumpUnderStrand_tensor`). -/
theorem xt5_inner :
    (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cU₄)) ≫ (α_ _ _ _).hom ≫
        (𝟙 w₁ ⊗ₘ sIv') ◁ (tlComp₂₁ w₁ M₂).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 w₁) ×ₘ ((bb₁).hom ≫ aiV ◁ ((jSvw).hom ▷ aV') ≫ (bb₂).hom)) ≫
        (tensorLeftComp w₁ sIv' cB₂T).inv := by
  have hL1 := congrArg Iso.hom (jumpUnderStrand_tensor v w₄ Tw S)
  have e := congrArg Iso.hom (tlComp₁₂_nested w₁ (tlComp₁₂ v jT) jSv M₂)
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at hL1 e ⊢
  rw [← e, hL1]

set_option maxHeartbeats 1000000 in
/-- (XT-5, step 2) `U_{w₁} ⊗ −` of the right side of L1 at `(v, w₄, Tw)`, letter by letter: the un-nesting
`tlComp₁₂ w₁ (bundleBook₁ v w₄)`, the jump of the bundle `v ⊗ w₄` under `U_{w₁} ⊗ −` with the tensorators, the carry
`tlComp₂₂ w₁ (srcBottomPast S a•_{v,w₄,T})` and the bookkeeping `tlComp₂₁ w₁ (bundleRebr v w₄)` (the tensorator laws of
`U_{w₁} ⊗ −`: `map₂_id_prod_comp`, `map₂_id_prod_whiskerLeft/Right`, `map₂_id_prod_associator_hom/inv`). -/
theorem xt5_inner_rhs :
    (tensorFun B).map₂ (𝟙 (𝟙 w₁) ×ₘ ((bb₁).hom ≫ aiV ◁ ((jSvw).hom ▷ aV') ≫ (bb₂).hom)) ≫
        (tensorLeftComp w₁ sIv' cB₂T).inv =
      (tlComp₁₂ w₁ bb₁).hom ≫
        (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫ (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV') ≫
          (α_ _ _ _).hom ≫ (𝟙 w₁ ⊗ₘ sIvw) ◁ (tensorLeftComp w₁ cUvw aV').hom) ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ w₁ sbp).hom ▷ (𝟙 w₁ ⊗ₘ (cUvw ≫ aV')) ≫ (α_ _ _ _).hom ≫
        (𝟙 w₁ ⊗ₘ sIv') ◁ (tlComp₂₁ w₁ bR).hom := by
  rw [map₂_id_prod_comp, map₂_id_prod_comp, map₂_id_prod_whiskerLeft, map₂_id_prod_whiskerRight]
  simp only [tlComp₁₂, tlComp₂₂, tlComp₂₁, tlWhisk, bundleBook₂, srcIns, crossUnder, crossBlock₂T, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp,
    id_whiskerRight, Iso.hom_inv_id_assoc, Category.assoc]
  repeat rw [map₂_id_prod_comp]
  repeat (first
    | rw [map₂_id_prod_whiskerLeft]
    | rw [map₂_id_prod_whiskerRight]
    | rw [map₂_id_prod_associator_hom]
    | rw [map₂_id_prod_associator_inv]
    | rw [map₂_id_prod_comp])
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, whiskerLeft_hom_inv_assoc,
    inv_hom_whiskerRight_assoc,
    ]

set_option maxHeartbeats 1000000 in
/-- **(XT-5) The right side of L1''₁(T) bundled** (proof, the local names and `xt5_inner`, `xt5_inner_rhs` above: G1's worker, `lean/.sandbox/G1/xicoreT_xt5/JumpXiCoreT_G1_XT5.lean`, md5 2db599c446e2e1e70b73275df41f5694) (the T-twin of `rhsNested_hom_eq`): the jumps under `w₄`, `v`, `w₁` with
the stacked merges at `(v,w₄)` and `(w₁; v⊗w₄)` are: the inner un-nesting `tlComp₁₂ w₁ (bundleBook₁ v w₄)`, the outer
un-nesting `bundleBook₁ w₁ (v ⊗ w₄)` (under `U_{w₁} ⊗ a•_{v,w₄,T}`), the jump of the bundle `w₁ ⊗ (v ⊗ w₄)` with the stacking
`T`, `bundleBook₂ w₁ (v ⊗ w₄)`, the carry of `U_{w₁} ⊗ a•_{v,w₄,T}` past the insertion, and `block₂₃T`.
**Route.** L1 at `(v, w₄, Tw)` under `tlComp₁₂ w₁` (the jumps under `w₄` and `v` with the inner merge; `tlComp₁₂_nested`,
`tlComp₁₂_trans_whiskerRight` of JumpXiAssembly after exchanging the inner merge past the jump under `w₁`,
`whisker_exchange`); R1 (`jumpUnderStrand_isModif S w₁ a•_{v,w₄,T}`, G3's JumpStrandNat) moves the jump under `w₁` past
`tlComp₂₂ w₁ (srcBottomPast S a•_{v,w₄,T})` (the carry inside `tlComp₁₂ w₁ (bundleBook₂ v w₄)`), changing its stacking
from `v ⊗ (w₄ ⊗ T)` to `(v ⊗ w₄) ⊗ T`; L1 at `(w₁, v ⊗ w₄, Tw)` bundles `tlComp₁₂ w₁ (jumpUnderStrand (v ⊗ w₄) T S)`, the
jump under `w₁` and `mergeUnder₂ w₁ (v ⊗ w₄)`; the remaining structural letters (R1's `crossUnder_natural w₁ a•_{v,w₄,T}`,
`bundleRebr v w₄` under `U_{w₁}` from the inner `bundleBook₂`, and `mergeUnder₃`) are `mergeUnder₃_conv` (XT-4); the carry
of `a•_{v,w₄,T}` at the inner level (`tlComp₂₂ w₁ (srcBottomPast S a•_{v,w₄,T})`) against the carry `srcBottomPast S
(U_{w₁} ⊗ a•_{v,w₄,T})` at the outer level through the outer un-nesting: `srcBottomPast_comp`, `srcBottomPast_conj` and the
counit/`assocNat` letters of `bundleBook₁ w₁ (v ⊗ w₄)` (`assocCounit_carry`, `assocNat_interchange_isModif`); tensorators
by `tlComp₂₂_eq_whiskerNatLeft`, `tensorLeftComp_isModif`; `bicategory` between the moves in a staged `calc`. Tested:
endpoints type-checked; the right side's atoms (`jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S`, the two `bundleBook₁`, `bundleBook₂`,
`srcBottomPast`, `block₂₃T`) are exactly those produced on the left side by `crossSideT_eq` and `srcSideT_lift`. -/
theorem rhsNestedT_hom_eq :
    (tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderStrand w₄ Tw.eval S))).hom ≫
        (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v (w₄ ⊗ Tw.eval) S))
            (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval)) ≪≫ α_ _ _ _).hom ≫
        (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ (w₄ ⊗ Tw.eval)) S)
            ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ v (w₄ ⊗ Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval))) ≪≫
          α_ _ _ _).hom ≫
        (whiskerLeftIso sIW' (whiskerLeftIso (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
          (tlComp₂₁ w₁ (mergeUnder₂ z₁ z₂ v w₄ Tw)))).hom ≫
        (whiskerLeftIso sIW' (mergeUnder₃ z₁ z₂ w₁ v w₄ Tw)).hom =
      (tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
        (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aV').inv ≫
          (bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        (𝟙 w₁ ⊗ₘ aiV) ◁ ((aiT' ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) Tw.eval S).hom ▷ aT')) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        (𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        (srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
  have hL1' := congrArg Iso.hom (jumpUnderStrand_tensor w₁ (v ⊗ w₄) Tw S)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at hL1'
  have hR1 := jumpUnderStrand_isModif S w₁ aiV
  unfold IsModif at hR1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hR1
  have hX4 := congrArg Iso.hom (mergeUnder₃_conv (v := v) (z₁ := z₁) (z₂ := z₂) w₁ w₄ Tw)
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp,
    ] at hX4
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  calc _ = (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ⊗≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cU₄)) ⊗≫
          ((jSw).hom ▷ ((𝟙 w₁ ⊗ₘ cUv) ≫ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cU₄))) ≫ (sIW' ≫ cU) ◁ (tlComp₂₁ w₁ M₂).hom) ⊗≫
          sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        bicategory
    _ = (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ⊗≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cU₄)) ⊗≫
          ((𝟙 w₁ ⊗ₘ sIv') ◁ (tlComp₂₁ w₁ M₂).hom ≫ (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂T)) ⊗≫
          sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [← whisker_exchange]
    _ = ((tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cU₄)) ≫ (α_ _ _ _).hom ≫
            (𝟙 w₁ ⊗ₘ sIv') ◁ (tlComp₂₁ w₁ M₂).hom) ⊗≫
          (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂T) ⊗≫ sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (((𝟙 w₁ ⊗ₘ aiV) ≫ (𝟙 w₁ ⊗ₘ sIvw)) ◁ (tensorLeftComp w₁ cUvw aV').hom ≫
            (tlComp₂₂ w₁ sbp).hom ▷ (𝟙 w₁ ⊗ₘ (cUvw ≫ aV'))) ⊗≫
          (𝟙 w₁ ⊗ₘ sIv') ◁ (tlComp₂₁ w₁ bR).hom ⊗≫
          (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂T) ⊗≫ sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [xt5_inner, xt5_inner_rhs]
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((tlComp₂₂ w₁ sbp).hom ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ≫
            ((𝟙 w₁ ⊗ₘ sIv') ≫ Uai) ◁ (tensorLeftComp w₁ cUvw aV').hom) ⊗≫
          (𝟙 w₁ ⊗ₘ sIv') ◁ (tlComp₂₁ w₁ bR).hom ⊗≫
          (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂T) ⊗≫ sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [whisker_exchange]
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (tlComp₂₂ w₁ sbp).hom ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((𝟙 w₁ ⊗ₘ sIv') ◁ (Uai ◁ (tensorLeftComp w₁ cUvw aV').hom ≫ (tlComp₂₁ w₁ bR).hom) ≫
            (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂T)) ⊗≫
          sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (tlComp₂₂ w₁ sbp).hom ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((jSw).hom ▷ (Uai ≫ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫
            (sIW' ≫ cU) ◁ (Uai ◁ (tensorLeftComp w₁ cUvw aV').hom ≫ (tlComp₂₁ w₁ bR).hom)) ⊗≫
          sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [whisker_exchange]
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((tlComp₂₂ w₁ sbp).hom ≫ (jSw).hom ▷ Uai) ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (sIW' ≫ cU) ◁ (Uai ◁ (tensorLeftComp w₁ cUvw aV').hom ≫ (tlComp₂₁ w₁ bR).hom) ⊗≫
          sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((𝟙 w₁ ⊗ₘ aiV) ◁ (jSw').hom ≫ (α_ _ _ _).inv ≫ (sBP).hom ▷ cU' ≫ (α_ _ _ _).hom ≫ sIW' ◁ (cUn).hom ≫
              (α_ _ _ _).inv) ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (sIW' ≫ cU) ◁ (Uai ◁ (tensorLeftComp w₁ cUvw aV').hom ≫ (tlComp₂₁ w₁ bR).hom) ⊗≫
          sIW' ◁ (M₃).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [← hR1]
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((𝟙 w₁ ⊗ₘ aiV) ◁ (jSw').hom) ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (sBP).hom ▷ ((cU' ≫ (𝟙 w₁ ⊗ₘ cUvw)) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          sIW' ◁ (ZZai ◁ ((M₂').hom ▷ (𝟙 w₁ ⊗ₘ aV')) ≫ (blk).hom) ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [hX4]
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((𝟙 w₁ ⊗ₘ aiV) ◁ (jSw').hom) ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((sBP).hom ▷ ((cU' ≫ (𝟙 w₁ ⊗ₘ cUvw)) ≫ (𝟙 w₁ ⊗ₘ aV')) ≫
            (sIW' ≫ ZZai) ◁ ((M₂').hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          sIW' ◁ (blk).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            (tlComp₁₂ w₁ jSvw).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((𝟙 w₁ ⊗ₘ aiV) ◁ (jSw').hom) ▷ ((𝟙 w₁ ⊗ₘ cUvw) ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (((𝟙 w₁ ⊗ₘ aiV) ≫ sIW'') ◁ ((M₂').hom ▷ (𝟙 w₁ ⊗ₘ aV')) ≫
            (sBP).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          sIW' ◁ (blk).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [← whisker_exchange]
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            ((tlComp₁₂ w₁ jSvw).hom ≫ (jSw').hom ▷ (𝟙 w₁ ⊗ₘ cUvw) ≫ (α_ _ _ _).hom ≫ sIW'' ◁ (M₂').hom) ▷
              (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (sBP).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ sIW' ◁ (blk).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        bicategory
    _ = (tlComp₁₂ w₁ bb₁).hom ⊗≫
          (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ sI) aV').inv ≫
            ((BB₁).hom ≫ aiT' ◁ ((jSW).hom ▷ aT') ≫ (BB₂).hom) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (sBP).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫ sIW' ◁ (blk).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T) := by
        rw [hL1']
    _ = _ := by
        bicategory

/-- **(XT-6) The assembly of L1''₁(T)** (proof: G4's worker, `lean/.sandbox/G4/xt6/JumpXiCoreT_G4_XT6.lean`, md5 4cbbd19087dedb6a4089bc211e1f848c; its inlined left-side shape replaced by `xiCoreT₁_lhs_shape`) (the statement of `jumpsUnderSource_eq_srcAcrossT₁` with the local names; the T-twin of
`xiCore₁_assembly`). **Route.** `ext`; `xiCoreT₁_lhs_shape` (L1 at `(w₁,w₄,Tw)`); `crossSideT_eq` (XT-2) on the crossing
side; the strand naturality of the bundle jump `jumpUnderStrand_strand_isModif G₁ T S` (JumpStackNat) inverted —
`jusW ▷ (G₁ ⊗ (U_{z₁} ⊗ (U_{z₂} ⊗ U_T))) ≫ natSqT.inv = (whiskerNatLeft G₁ (srcBottomPast S U_T)).inv ≫ (G₁ ⊗ U_T) ◁
jumpUnderStrand W' T S` — after the identity split `idSplit`; `srcSideT_lift` (XT-3) on the source side; `rhsNestedT_hom_eq`
(XT-5) on the right side; `bicategory` between the moves in a staged `calc` with the hom chains in `⊗≫` form, exactly as the
ten steps of `xiCore₁_assembly`. The right side's atoms after XT-5 are those of the left side after XT-2, XT-3 and the
naturality, in the same order. -/
theorem xiCoreT₁_assembly :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S))
        (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫ α_ _ _ _) ≪≫
      (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeUnder₂ z₁ z₂ w₁ w₄ Tw) _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) (srcAcrossBlockOneT E w₁ w₄ Tw.eval) ≪≫
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))).symm _ ≪≫ α_ _ _ _) =
    tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≪≫
      whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))
        (tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderStrand w₄ Tw.eval S))) ≪≫
      whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v (w₄ ⊗ Tw.eval) S)) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ (w₄ ⊗ Tw.eval)) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeUnder₂ z₁ z₂ v w₄ Tw)))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (mergeUnder₃ z₁ z₂ w₁ v w₄ Tw)) := by
  have hd : GTT ◁ (jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ≫ (natSqT E w₁ w₄ Tw S).hom =
      (whiskerNatLeft G₁ (srcBottomPast S (𝟙 T))).hom ≫ (jusW).hom ▷ (G₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 T))) :=
    jumpUnderStrand_strand_isModif G₁ T S
  have hd' : (jusW).hom ▷ (G₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 T))) ≫ (natSqT E w₁ w₄ Tw S).inv =
      (whiskerNatLeft G₁ (srcBottomPast S (𝟙 T))).inv ≫ GTT ◁ (jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- the bundle jump exchanged with the identity split, then its strand naturality inverted
  have hx : (jusW).hom ▷ GZ' ≫ (sIWb ≫ cUb) ◁ (idSplit G₁ z₁ z₂ T).hom ≫ (natSqT E w₁ w₄ Tw S).inv =
      (𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ (idSplit G₁ z₁ z₂ T).hom ≫
        (whiskerNatLeft G₁ (srcBottomPast S (𝟙 T))).inv ≫ GTT ◁ (jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom := by
    rw [← whisker_exchange_assoc, hd']
  -- the jump of the grown bundle exchanged with the regroup back through `a•_{w₁,w₄,T}`
  have hy : (aiT ≫ GTT) ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫
        (regroupAiT E w₁ w₄ Tw).inv ▷ ((sIWb' ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) =
      (regroupAiT E w₁ w₄ Tw).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns T S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫
        (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ aiT')) ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) :=
    whisker_exchange _ _
  have hX := crossSideT_eq E w₁ w₄ Tw S
  have he := srcSideT_lift E w₁ w₄ Tw S
  have hR := rhsNestedT_hom_eq (v := v) w₁ w₄ Tw S
  ext
  calc _ = (bundleBook₁ w₁ w₄ T S).hom ▷ GT' ≫
          ((aiT ◁ ((jusW).hom ▷ aT)) ▷ GT' ⊗≫
            (bundleBook₂ w₁ w₄ Tw S).hom ▷ GT' ⊗≫ sIWT ◁ (sABOT).hom ⊗≫
            (srcBottomPast S GT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T))) := by
        rw [xiCoreT₁_lhs_shape]
        bicategory
    _ = (bundleBook₁ w₁ w₄ T S).hom ▷ GT' ≫
          (𝟙 ((aiT ≫ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ≫ aT)) ≫ GT') ⊗≫
            aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
            aiT ◁ (((jusW).hom ▷ GZ') ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            aiT ◁ ((((sIWb ≫ cUb) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (natSqT E w₁ w₄ Tw S).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
            (regroupAiT E w₁ w₄ Tw).inv ▷ ((sIWb' ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T))) := by
        rw [hX]
    _ = (bundleBook₁ w₁ w₄ T S).hom ▷ GT' ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
          aiT ◁ (((jusW).hom ▷ GZ' ≫ (sIWb ≫ cUb) ◁ (idSplit G₁ z₁ z₂ T).hom ≫ (natSqT E w₁ w₄ Tw S).inv) ▷
            (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (regroupAiT E w₁ w₄ Tw).inv ▷ ((sIWb' ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = (bundleBook₁ w₁ w₄ T S).hom ▷ GT' ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
          aiT ◁ (((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ (idSplit G₁ z₁ z₂ T).hom ≫
              (whiskerNatLeft G₁ (srcBottomPast S (𝟙 T))).inv ≫
              GTT ◁ (jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (regroupAiT E w₁ w₄ Tw).inv ▷ ((sIWb' ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [hx]
    _ = (bundleBook₁ w₁ w₄ T S).hom ▷ GT' ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
          aiT ◁ ((((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ (idSplit G₁ z₁ z₂ T).hom) ≫
              (whiskerNatLeft G₁ (srcBottomPast S (𝟙 T))).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          ((aiT ≫ GTT) ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫
            (regroupAiT E w₁ w₄ Tw).inv ▷ ((sIWb' ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = (bundleBook₁ w₁ w₄ T S).hom ▷ GT' ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
          aiT ◁ ((((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns T S) ◁ (idSplit G₁ z₁ z₂ T).hom) ≫
              (whiskerNatLeft G₁ (srcBottomPast S (𝟙 T))).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          ((regroupAiT E w₁ w₄ Tw).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns T S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫
            (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ aiT')) ◁
              ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [hy]
    _ = ((bundleBook₁ w₁ w₄ Tw.eval S).hom ▷ GT' ⊗≫
          aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
          aiT ◁ ((((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom) ≫
              (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (srcBottomPast S (𝟙 Tw.eval))).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (regroupAiT E w₁ w₄ Tw).inv ▷ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ (aiT' ≫ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))))))) ⊗≫
          (GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((aiT' ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ▷ aT')) ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T))) := by
        bicategory
    _ = ((tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S))).hom ⊗≫
          GT ◁ ((tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
            (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aV').inv ≫
              (bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          𝟙 (GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ (aiT' ≫ ((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ srcIns Tw.eval S) ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))))))) ⊗≫
          (GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((aiT' ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) T S).hom ▷ aT')) ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
            GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T))) := by
        rw [he]
    _ = (tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns T S))).hom ⊗≫
          GT ◁ ((tlComp₁₂ w₁ (bundleBook₁ v w₄ Tw.eval S)).hom ⊗≫
            (𝟙 w₁ ⊗ₘ aiV) ◁ ((tensorLeftComp w₁ (𝟙 (v ⊗ w₄) ⊗ₘ srcIns Tw.eval S) aV').inv ≫
              (bundleBook₁ w₁ (v ⊗ w₄) Tw.eval S).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
            (𝟙 w₁ ⊗ₘ aiV) ◁ ((aiT' ◁ ((jumpUnderStrand (w₁ ⊗ (v ⊗ w₄)) Tw.eval S).hom ▷ aT')) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
            (𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
            (srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
            sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom ⊗≫ 𝟙 (sIW' ≫ cB₃T)) ⊗≫
          𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = (tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns T S))).hom ⊗≫
          GT ◁ ((tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderStrand w₄ Tw.eval S))).hom ≫
            (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v (w₄ ⊗ Tw.eval) S))
                (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval)) ≪≫ α_ _ _ _).hom ≫
            (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ (w₄ ⊗ Tw.eval)) S)
                ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ v (w₄ ⊗ Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval))) ≪≫
              α_ _ _ _).hom ≫
            (whiskerLeftIso sIW' (whiskerLeftIso (crossUnder z₁ z₂ w₁ (v ⊗ (w₄ ⊗ Tw.eval)))
              (tlComp₂₁ w₁ (mergeUnder₂ z₁ z₂ v w₄ Tw)))).hom ≫
            (whiskerLeftIso sIW' (mergeUnder₃ z₁ z₂ w₁ v w₄ Tw)).hom) ⊗≫
          𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [hR]
    _ = _ := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
        bicategory

end XiCoreTAssembly

section OneStrandT

variable {v : B} (E : unitObj B ⟶ v)

/-- **(L1''₁(T)) The stacked one-strand Ξ-stretch core** — the statement landed in `SlotUnitForms.JumpXiCore` as
`jumpsUnderSource_eq_srcAcrossT₁` (a `sorry` there; byte-identical), primed here only to avoid the name clash with the import:
its proof term `xiCoreT₁_assembly E w₁ w₄ Tw S` is what the library's theorem receives when the pieces are complete.
 L1''₁ with the pair `S` inserted at depth 2 below the stacking
`T = Tw.eval` (`U_{w₁} ⊗ (U_{w₄} ⊗ ins_T S)`), every crossing carrying `T`: `S` jumps under `w₄` and `w₁`
(`jumpUnderStrand`), the stacked merge `mergeUnder₂`, the stacked brick `srcAcrossBlockOneT` and `S`'s insertion past
`E`, against `E` past the unjumped `S`, the three stacked jumps under `w₄, v, w₁` and the stacked merges `mergeUnder₂ (v,w₄)`,
`mergeUnder₃ (w₁; v w₄)`. L1''(T) is this at `v = v₁ ⊗ v₂` (L1 at `(v₁, v₂, (Obj.atom w₄).tensor Tw)`, `mergeUnder_assoc`).
**Route (G2's route for L1''₁, stacked):** the jump `jumpUnderCell W S` is natural in the strand along `G : W ⟶ W'`
(`jumpUnderCell_isModif G S`, from the syllepsis axiom, `braidNat_interchange`, `braidUnitInvZeta_isModif`), with
`jumpOf_isModif`, `blockInterchange_eq_postNat_idNat`, `blockInterchange_symm_eq_postNat`; the stacked jumps are the
whiskered `jumpUnderCellR T W S = trComp (jumpUnderCell W S) T`, so the same naturality holds whiskered by `U_T`
(`whiskerNatRight`, `trWhisk`); then bundling with the stacked twin of `jumpUnderCell_tensor` (`jumpUnderStrand_tensor`,
L1, at the stacking `Tw`) and bookkeeping. Axiom footprint as L1''₁: `braidUnitInvZeta_tensor` (via
`jumpUnderCell_tensor`) and `lunitInvNaturality_runitInv_eq` (UnitLoop); no other blocked input. -/
theorem jumpsUnderSource_eq_srcAcrossT₁' {z₁ z₂ : B} (w₁ w₄ : B) (Tw : Obj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S))
        (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫ α_ _ _ _) ≪≫
      (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeUnder₂ z₁ z₂ w₁ w₄ Tw) _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) (srcAcrossBlockOneT E w₁ w₄ Tw.eval) ≪≫
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))).symm _ ≪≫ α_ _ _ _) =
    tlComp₂₂ w₁ (insOneBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≪≫
      whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))
        (tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderStrand w₄ Tw.eval S))) ≪≫
      whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v (w₄ ⊗ Tw.eval) S)) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ (w₄ ⊗ Tw.eval)) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeUnder₂ z₁ z₂ v w₄ Tw)))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (mergeUnder₃ z₁ z₂ w₁ v w₄ Tw)) :=
  xiCoreT₁_assembly E w₁ w₄ Tw S

end OneStrandT

end

end BraidedMonoidalBicategory
end Cattrace
