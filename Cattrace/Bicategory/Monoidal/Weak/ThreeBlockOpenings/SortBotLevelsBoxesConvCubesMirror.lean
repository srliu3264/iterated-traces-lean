import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosingMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridgesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesPentShiftMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextMirror

/-!
# MIRROR — The Boxes identity (H-C), part 5: the cubes of the slot conversion

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsBoxesConvCubes` (e67ee0d7), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the cubes of `convSlotGenMirror`'s cells; `slotCloseSplitGen ↦ slotCloseSplitGenMirror` (ConvMirror)).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). The sub-identity (C1) of the core — `convSlotGen eS Bx R'`
(bc's `slotCloseSplitGenMirror`, `slotToCarriedGenMirror`, `prefixRegroupNoFMirror`) is natural in the carried block `Bx` along a letter `u : Bx ⟶ Bx'` —
is the pasting of one cube per cell of the conversion. Each cube says: the cell at `Bx`, then `u` passing the cell's target letters
(right to left), equals `u` passing the cell's source letters, then the cell at `Bx'`. The passes are the kit's cells:
`blockInterchange u g` for a slot letter `U_{Bx} ⊗ g`, `k16Gen u A W` for `a_{Bx,A,W}`, `(assocInvNatLast u A W).symm` for `a_{Bx,A,W}`,
`leftStrandLift n W` for a letter under `(−) ⊗ U_W`, `closingPass` (`k9MirrorGen`–`k12MirrorGen`) for the carried closing.

The cells `pentLiftCell`, `k16LiftCell`, `rtuLiftCell` and their cubes `pentLiftCell_cube`, `k16LiftCell_cube`, `rtuLiftCell_cube` are in
`SortBotLevelsBoxesLiftCubes` (G2 hand cb); this module has the remaining cells and cubes.

**Method** (the readings are in `SortBotLevelsBoxesBridges`). The three cubes of this module proved here are modification axioms read as
2-cell equations. `k8MirrorGen_cube` and
`k16Gen_cube` are the interchange of `a` (`IsModif.interchange (assocEquiv B).inv`, here `assocNat_interchange₃_weak`) at a
triple of squares with unit squares `idNat` in two slots; the squares `postNat ⊗ (Iso.prod _ _)` are read as the kit's cells
(`postNat_prod_slot_idNat`, `postNat_prod_idNat_slot`, `postNat_prod_lift_idNat`, `postNat_prod_slot_lift`, `assocNat_eq_k16Gen_symm`)
and the unit constraints `tensorIdLeft` that this reading introduces cancel in pairs. `auLiftCell_cube` is `assocCounit_isModif` carried
through `(−) ⊗ W` (`IsModif.map₂`, conjugated by `IsModif.mapId`, `IsModif.mapComp`). `pentShiftRight_cube` is cb's modification axiom
`pentShiftRight_isModif_weak` (`SortBotLevelsBoxesPentShift`) read with `IsModif.inv_eq`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `auLiftCell` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The cancelled pair of `prefixRegroupNoFMirror`: `(a_{Bx,A,S} ⊗ U) ⊙ (a_{Bx,A,S} ⊗ U)` is the identity (the unit of `a`, under `(−) ⊗ U_W`,
and the unit constraint of `⊗`). -/
def auLiftCellMirror (Bx A S W : B) :
    (𝟙 W ⊗ₘ assocInv S A Bx) ≫ (𝟙 W ⊗ₘ assoc S A Bx) ≅
      𝟙 (W ⊗ (S ⊗ (A ⊗ Bx))) :=
  tensorLeftComp W (assocInv S A Bx) (assoc S A Bx) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (assocCounit S A Bx)) ≪≫ (tensorFun B).mapId (W, S ⊗ (A ⊗ Bx))

/-- Mirror of `k11Gen_eq_lift_first` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k11MirrorGen` is the lift of the `a` twin of `k16Gen`. -/
theorem k11MirrorGen_eq_lift_last (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    k11MirrorGen W A A' f =
      leftStrandLift (assocInvNatLast A A' f).symm W := by
  ext
  simp only [k11MirrorGen, leftStrandLift, assocInvNatLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

end Cells

section Cubes

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')

/-- Mirror of `k8Gen_cube` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The `k8MirrorGen` cube**: `a_{Bx,−,W}` passing the slot letter `U_{Bx} ⊗ s` is natural in `Bx` along `u`. -/
theorem k8MirrorGen_cube {X Y : B} (s : X ⟶ Y) (W : B) :
    𝟙 (((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ≫ assoc W Y Bx ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u))) ⊗≫ (k8MirrorGen W s Bx).inv ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u)) ⊗≫ assoc W X Bx ◁ (leftStrandLift (blockInterchange s u).symm W).hom ⊗≫ (k16Gen W X u).hom ▷ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx')) ⊗≫ 𝟙 ((𝟙 (W ⊗ X) ⊗ₘ u) ≫ assoc W X Bx' ≫ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx'))) =
      𝟙 (((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ≫ assoc W Y Bx ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u))) ⊗≫
      ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ◁ (k16Gen W Y u).hom ⊗≫
      (blockInterchange (𝟙 W ⊗ₘ s) u).inv ▷ assoc W Y Bx' ⊗≫
      (𝟙 (W ⊗ X) ⊗ₘ u) ◁ (k8MirrorGen W s Bx').inv ⊗≫
      𝟙 ((𝟙 (W ⊗ X) ⊗ₘ u) ≫ assoc W X Bx' ≫ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx'))) := by
  have H := (assocNat_interchange₃_weak (idNat u) (idNat s).symm (idNat (𝟙 W))).eq
  rw [postNatMirror_prod_slot_idNat, postNatMirror_prod_idNat_slot, assocNat_eq_k16Gen_symm u X W, assocNat_eq_k16Gen_symm u Y W] at H
  have H2 : (assocNat (𝟙 W) s (𝟙 Bx)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u)) ≫ (compNat (whiskerRightIso (tensorIdLeft W X u) (assoc W X Bx') ≪≫ (k16Gen W X u).symm) (leftStrandLift (blockInterchange s u).symm W).symm).inv = (compNat (whiskerRightIso (tensorIdLeft W X u) ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx') ≪≫ (blockInterchange (𝟙 W ⊗ₘ s) u) ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) (tensorIdLeft W Y u).symm) (whiskerRightIso (tensorIdLeft W Y u) (assoc W Y Bx') ≪≫ (k16Gen W Y u).symm)).inv ≫ ((𝟙 W ⊗ₘ 𝟙 X) ⊗ₘ u) ◁ (assocNat (𝟙 W) s (𝟙 Bx')).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact H.symm
  simp only [k8MirrorGen_inv]
  rw [← cancel_mono (whiskerRightIso (tensorIdLeft W X u).symm (assoc W X Bx' ≫ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx')))).hom]
  calc _ = (α_ _ _ _).inv ≫ ((assocNat (𝟙 W) s (𝟙 Bx)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u)) ≫ (compNat (whiskerRightIso (tensorIdLeft W X u) (assoc W X Bx') ≪≫ (k16Gen W X u).symm) (leftStrandLift (blockInterchange s u).symm W).symm).inv) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = (α_ _ _ _).inv ≫ ((compNat (whiskerRightIso (tensorIdLeft W X u) ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx') ≪≫ (blockInterchange (𝟙 W ⊗ₘ s) u) ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) (tensorIdLeft W Y u).symm) (whiskerRightIso (tensorIdLeft W Y u) (assoc W Y Bx') ≪≫ (k16Gen W Y u).symm)).inv ≫ ((𝟙 W ⊗ₘ 𝟙 X) ⊗ₘ u) ◁ (assocNat (𝟙 W) s (𝟙 Bx')).hom) := by
        rw [H2]
    _ = 𝟙 (((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ≫ assoc W Y Bx ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u))) ⊗≫
          ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ◁ (k16Gen W Y u).hom ⊗≫
          ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ◁ (((tensorIdLeft W Y u).inv ≫ (tensorIdLeft W Y u).hom) ▷ assoc W Y Bx') ⊗≫
          (blockInterchange (𝟙 W ⊗ₘ s) u).inv ▷ assoc W Y Bx' ⊗≫
          (((tensorIdLeft W X u).inv ▷ (((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx') ≫ assoc W Y Bx')) ≫ ((𝟙 W ⊗ₘ 𝟙 X) ⊗ₘ u) ◁ (assocNat (𝟙 W) s (𝟙 Bx')).hom) ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 X) ⊗ₘ u) ≫ assoc W X Bx' ≫ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx'))) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
        bicategory
    _ = 𝟙 (((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ≫ assoc W Y Bx ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ u))) ⊗≫
          ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) ◁ (k16Gen W Y u).hom ⊗≫
          (blockInterchange (𝟙 W ⊗ₘ s) u).inv ▷ assoc W Y Bx' ⊗≫
          ((𝟙 (W ⊗ X) ⊗ₘ u) ◁ (assocNat (𝟙 W) s (𝟙 Bx')).hom ≫ (tensorIdLeft W X u).inv ▷ (assoc W X Bx' ≫ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx')))) ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 X) ⊗ₘ u) ≫ assoc W X Bx' ≫ (𝟙 W ⊗ₘ (s ⊗ₘ 𝟙 Bx'))) := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, ← whisker_exchange]
        bicategory
    _ = _ := by
        simp only [whiskerRightIso_hom, Iso.symm_hom]
        bicategory


/-- Mirror of `k6Gen_cube` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The `k16Gen` cube**: `a_{−,A,W}` passing a letter `g` is natural in the letter along a square `n : g ⊙ v' ≅ v ⊙ g'`. -/
theorem k16Gen_cube {X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} {v : X ⟶ X'} {v' : Y ⟶ Y'} (n : g ≫ v' ≅ v ≫ g') (A W : B) :
    𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫ (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫ (𝟙 (W ⊗ A) ⊗ₘ g) ◁ (k16Gen W A v').hom ⊗≫ (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫ 𝟙 ((𝟙 (W ⊗ A) ⊗ₘ v) ≫ (𝟙 (W ⊗ A) ⊗ₘ g') ≫ assoc W A Y') =
      𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
      assoc W A X ◁ (leftStrandLift (leftStrandLift n A) W).hom ⊗≫
      (k16Gen W A v).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
      (𝟙 (W ⊗ A) ⊗ₘ v) ◁ (k16Gen W A g').hom ⊗≫
      𝟙 ((𝟙 (W ⊗ A) ⊗ₘ v) ≫ (𝟙 (W ⊗ A) ⊗ₘ g') ≫ assoc W A Y') := by
  have H := (assocNat_interchange₃_weak n.symm (idNat (𝟙 A)) (idNat (𝟙 W))).symm.eq
  rw [postNatMirror_prod_lift_idNat, postNatMirror_prod_slot_lift, assocNat_eq_k16Gen_symm v A W, assocNat_eq_k16Gen_symm v' A W, assocNat_eq_k16Gen_symm g A W, assocNat_eq_k16Gen_symm g' A W] at H
  have H2 : (whiskerRightIso (tensorIdLeft W A g) (assoc W A Y) ≪≫ (k16Gen W A g).symm).inv ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ≫ (compNat (whiskerRightIso (tensorIdLeft W A v) ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≪≫ whiskerLeftIso (𝟙 (W ⊗ A) ⊗ₘ v) (tensorIdLeft W A g') ≪≫ (leftStrandLift n (W ⊗ A)).symm ≪≫ whiskerRightIso (tensorIdLeft W A g).symm (𝟙 (W ⊗ A) ⊗ₘ v') ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) (tensorIdLeft W A v').symm) (whiskerRightIso (tensorIdLeft W A v') (assoc W A Y') ≪≫ (k16Gen W A v').symm)).inv = (compNat (whiskerRightIso (tensorIdLeft W A v) (assoc W A X') ≪≫ (k16Gen W A v).symm) (leftStrandLift (leftStrandLift n A) W).symm).inv ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ (whiskerRightIso (tensorIdLeft W A g') (assoc W A Y') ≪≫ (k16Gen W A g').symm).inv := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact H.symm
  rw [← cancel_mono (whiskerLeftIso (𝟙 (W ⊗ A) ⊗ₘ v) (whiskerRightIso (tensorIdLeft W A g').symm (assoc W A Y')) ≪≫ whiskerRightIso (tensorIdLeft W A v).symm (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y')).hom]
  calc _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
        (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
        (𝟙 (W ⊗ A) ⊗ₘ g) ◁ (k16Gen W A v').hom ⊗≫
        (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫
        ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (tensorIdLeft W A g').inv) ▷ assoc W A Y' ⊗≫
        ((tensorIdLeft W A v).inv ▷ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g')) ▷ assoc W A Y' ⊗≫
        𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ g) ◁ (k16Gen W A v').hom ⊗≫
          ((tensorIdLeft W A g).inv ▷ ((𝟙 (W ⊗ A) ⊗ₘ v') ≫ assoc W A Y') ≫ (tensorIdLeft W A g).hom ▷ ((𝟙 (W ⊗ A) ⊗ₘ v') ≫ assoc W A Y')) ⊗≫
          (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (tensorIdLeft W A g').inv) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A v).inv ▷ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g')) ▷ assoc W A Y' ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ g) ◁ (k16Gen W A v').hom ⊗≫
          ((tensorIdLeft W A g).inv ▷ ((𝟙 (W ⊗ A) ⊗ₘ v') ≫ assoc W A Y') ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ (((tensorIdLeft W A v').inv ≫ (tensorIdLeft W A v').hom) ▷ assoc W A Y') ≫ (tensorIdLeft W A g).hom ▷ ((𝟙 (W ⊗ A) ⊗ₘ v') ≫ assoc W A Y')) ⊗≫
          (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (tensorIdLeft W A g').inv) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A v).inv ▷ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g')) ▷ assoc W A Y' ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        simp only [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ g) ◁ (k16Gen W A v').hom ≫ (tensorIdLeft W A g).inv ▷ ((𝟙 (W ⊗ A) ⊗ₘ v') ≫ assoc W A Y')) ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ ((tensorIdLeft W A v').inv ▷ assoc W A Y') ⊗≫
          (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ (tensorIdLeft W A v').hom) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A g).hom ▷ (𝟙 (W ⊗ A) ⊗ₘ v')) ▷ assoc W A Y' ⊗≫
          (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (tensorIdLeft W A g').inv) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A v).inv ▷ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g')) ▷ assoc W A Y' ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        bicategory
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
          (((tensorIdLeft W A g).inv ▷ (assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')))) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ (k16Gen W A v').hom) ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ ((tensorIdLeft W A v').inv ▷ assoc W A Y') ⊗≫
          (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ (tensorIdLeft W A v').hom) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A g).hom ▷ (𝟙 (W ⊗ A) ⊗ₘ v')) ▷ assoc W A Y' ⊗≫
          (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (tensorIdLeft W A g').inv) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A v).inv ▷ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g')) ▷ assoc W A Y' ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        rw [← whisker_exchange]
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          (k16Gen W A g).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
          ((tensorIdLeft W A g).inv ▷ assoc W A Y) ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ (k16Gen W A v').hom ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ ((tensorIdLeft W A v').inv ▷ assoc W A Y') ⊗≫
          (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) ◁ (tensorIdLeft W A v').hom) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A g).hom ▷ (𝟙 (W ⊗ A) ⊗ₘ v')) ▷ assoc W A Y' ⊗≫
          (leftStrandLift n (W ⊗ A)).hom ▷ assoc W A Y' ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (tensorIdLeft W A g').inv) ▷ assoc W A Y' ⊗≫
          ((tensorIdLeft W A v).inv ▷ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g')) ▷ assoc W A Y' ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        bicategory
    _ = (α_ _ _ _).inv ≫ ((whiskerRightIso (tensorIdLeft W A g) (assoc W A Y) ≪≫ (k16Gen W A g).symm).inv ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v')) ≫ (compNat (whiskerRightIso (tensorIdLeft W A v) ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≪≫ whiskerLeftIso (𝟙 (W ⊗ A) ⊗ₘ v) (tensorIdLeft W A g') ≪≫ (leftStrandLift n (W ⊗ A)).symm ≪≫ whiskerRightIso (tensorIdLeft W A g).symm (𝟙 (W ⊗ A) ⊗ₘ v') ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) (tensorIdLeft W A v').symm) (whiskerRightIso (tensorIdLeft W A v') (assoc W A Y') ≪≫ (k16Gen W A v').symm)).inv) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
        bicategory
    _ = (α_ _ _ _).inv ≫ ((compNat (whiskerRightIso (tensorIdLeft W A v) (assoc W A X') ≪≫ (k16Gen W A v).symm) (leftStrandLift (leftStrandLift n A) W).symm).inv ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ (whiskerRightIso (tensorIdLeft W A g') (assoc W A Y') ≪≫ (k16Gen W A g').symm).inv) := by
        rw [H2]
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          assoc W A X ◁ (leftStrandLift (leftStrandLift n A) W).hom ⊗≫
          (k16Gen W A v).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
          ((tensorIdLeft W A v).inv ▷ assoc W A X') ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ (k16Gen W A g').hom ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ ((tensorIdLeft W A g').inv ▷ assoc W A Y') ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          assoc W A X ◁ (leftStrandLift (leftStrandLift n A) W).hom ⊗≫
          (k16Gen W A v).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
          (((tensorIdLeft W A v).inv ▷ (assoc W A X' ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')))) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ (k16Gen W A g').hom) ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ ((tensorIdLeft W A g').inv ▷ assoc W A Y') ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        bicategory
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          assoc W A X ◁ (leftStrandLift (leftStrandLift n A) W).hom ⊗≫
          (k16Gen W A v).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ (k16Gen W A g').hom ≫ (tensorIdLeft W A v).inv ▷ ((𝟙 (W ⊗ A) ⊗ₘ g') ≫ assoc W A Y')) ⊗≫
          ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ ((tensorIdLeft W A g').inv ▷ assoc W A Y') ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        rw [← whisker_exchange]
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          assoc W A X ◁ (leftStrandLift (leftStrandLift n A) W).hom ⊗≫
          (k16Gen W A v).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ v) ◁ (k16Gen W A g').hom ⊗≫
          (((tensorIdLeft W A v).inv ▷ ((𝟙 (W ⊗ A) ⊗ₘ g') ≫ assoc W A Y')) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ◁ ((tensorIdLeft W A g').inv ▷ assoc W A Y')) ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        bicategory
    _ = 𝟙 (assoc W A X ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ v'))) ⊗≫
          assoc W A X ◁ (leftStrandLift (leftStrandLift n A) W).hom ⊗≫
          (k16Gen W A v).hom ▷ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ g')) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ v) ◁ (k16Gen W A g').hom ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ v) ◁ ((tensorIdLeft W A g').inv ▷ assoc W A Y') ≫ (tensorIdLeft W A v).inv ▷ (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y')) ⊗≫
          𝟙 (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ v) ≫ ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≫ assoc W A Y') := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory


variable (P S S' R' : B) (eS : S ⊗ S' ⟶ unitObj B)

/-- Mirror of `pentShiftLeft_cube` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The `pentShiftRight` cube**: natural in `Bx` along `u`. -/
theorem pentShiftRight_cube (A S W : B) :
    𝟙 ((assoc W S A ⊗ₘ 𝟙 Bx) ≫ assoc W (S ⊗ A) Bx ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u))) ⊗≫ (pentShiftRight W S A Bx).hom ▷ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u)) ⊗≫ (assoc (W ⊗ S) A Bx ≫ assoc W S (A ⊗ Bx)) ◁ (leftStrandLift (assocInvNatLast S A u).symm W).hom ⊗≫ assoc (W ⊗ S) A Bx ◁ ((k16Gen W S (𝟙 A ⊗ₘ u)).hom ▷ (𝟙 W ⊗ₘ assocInv S A Bx')) ⊗≫ (k16Gen (W ⊗ S) A u).hom ▷ (assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) ⊗≫ 𝟙 ((𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ≫ assoc (W ⊗ S) A Bx' ≫ assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) =
      𝟙 ((assoc W S A ⊗ₘ 𝟙 Bx) ≫ assoc W (S ⊗ A) Bx ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u))) ⊗≫
      (assoc W S A ⊗ₘ 𝟙 Bx) ◁ (k16Gen W (S ⊗ A) u).hom ⊗≫
      (blockInterchange (assoc W S A) u).inv ▷ assoc W (S ⊗ A) Bx' ⊗≫
      (𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ◁ (pentShiftRight W S A Bx').hom ⊗≫
      𝟙 ((𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ≫ assoc (W ⊗ S) A Bx' ≫ assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) := by
  have E := IsModif.inv_eq (pentShiftRight_isModif_weak u A S W)
  have E' : (compNat (k16Gen (W ⊗ S) A u).symm (compNat (k16Gen W S (𝟙 A ⊗ₘ u)).symm (leftStrandLift (assocInvNatLast S A u) W))).inv = 𝟙 ((assoc (W ⊗ S) A Bx ≫ assoc W S (A ⊗ Bx) ≫ (𝟙 W ⊗ₘ assocInv S A Bx)) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u))) ⊗≫ (assoc (W ⊗ S) A Bx ≫ assoc W S (A ⊗ Bx)) ◁ (leftStrandLift (assocInvNatLast S A u) W).inv ⊗≫ assoc (W ⊗ S) A Bx ◁ ((k16Gen W S (𝟙 A ⊗ₘ u)).hom ▷ (𝟙 W ⊗ₘ assocInv S A Bx')) ⊗≫ (k16Gen (W ⊗ S) A u).hom ▷ (assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) ⊗≫ 𝟙 ((𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ≫ (assoc (W ⊗ S) A Bx' ≫ assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx'))) := by
    simp only [compNat_inv', Iso.symm_inv]
    bicategory
  have E'' : (compNat (blockInterchange (assoc W S A) u) (k16Gen W (S ⊗ A) u).symm).inv = 𝟙 (((assoc W S A ⊗ₘ 𝟙 Bx) ≫ assoc W (S ⊗ A) Bx) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u))) ⊗≫ (assoc W S A ⊗ₘ 𝟙 Bx) ◁ (k16Gen W (S ⊗ A) u).hom ⊗≫ (blockInterchange (assoc W S A) u).inv ▷ assoc W (S ⊗ A) Bx' ⊗≫ 𝟙 ((𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ≫ ((assoc W S A ⊗ₘ 𝟙 Bx') ≫ assoc W (S ⊗ A) Bx')) := by
    simp only [compNat_inv', Iso.symm_inv]
    bicategory
  rw [E', E''] at E
  rw [← leftStrandLift_symm]
  simp only [Iso.symm_hom]
  calc _ = (α_ _ _ _).inv ≫ ((pentShiftRight W S A Bx).hom ▷ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u)) ≫ (𝟙 ((assoc (W ⊗ S) A Bx ≫ assoc W S (A ⊗ Bx) ≫ (𝟙 W ⊗ₘ assocInv S A Bx)) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u))) ⊗≫ (assoc (W ⊗ S) A Bx ≫ assoc W S (A ⊗ Bx)) ◁ (leftStrandLift (assocInvNatLast S A u) W).inv ⊗≫ assoc (W ⊗ S) A Bx ◁ ((k16Gen W S (𝟙 A ⊗ₘ u)).hom ▷ (𝟙 W ⊗ₘ assocInv S A Bx')) ⊗≫ (k16Gen (W ⊗ S) A u).hom ▷ (assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) ⊗≫ 𝟙 ((𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ≫ (assoc (W ⊗ S) A Bx' ≫ assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx'))))) := by
        bicategory
    _ = (α_ _ _ _).inv ≫ ((𝟙 (((assoc W S A ⊗ₘ 𝟙 Bx) ≫ assoc W (S ⊗ A) Bx) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u))) ⊗≫ (assoc W S A ⊗ₘ 𝟙 Bx) ◁ (k16Gen W (S ⊗ A) u).hom ⊗≫ (blockInterchange (assoc W S A) u).inv ▷ assoc W (S ⊗ A) Bx' ⊗≫ 𝟙 ((𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ≫ ((assoc W S A ⊗ₘ 𝟙 Bx') ≫ assoc W (S ⊗ A) Bx'))) ≫ (𝟙 ((W ⊗ S) ⊗ A) ⊗ₘ u) ◁ (pentShiftRight W S A Bx').hom) := by
        rw [E]
    _ = _ := by
        bicategory

/-- Mirror of `auLiftCell_cube` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The unit cube**: `auLiftCellMirror` is natural in `Bx` along `u`. -/
theorem auLiftCellMirror_cube (A S W : B) :
    𝟙 ((𝟙 W ⊗ₘ assocInv S A Bx) ≫ (𝟙 W ⊗ₘ assoc S A Bx) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))) ⊗≫ (auLiftCellMirror Bx A S W).hom ▷ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ⊗≫ 𝟙 (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) =
      𝟙 ((𝟙 W ⊗ₘ assocInv S A Bx) ≫ (𝟙 W ⊗ₘ assoc S A Bx) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))) ⊗≫
      (𝟙 W ⊗ₘ assocInv S A Bx) ◁ (leftStrandLift (k16Gen S A u) W).hom ⊗≫
      (leftStrandLift (assocInvNatLast S A u).symm W).hom ▷ (𝟙 W ⊗ₘ assoc S A Bx') ⊗≫
      (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ◁ (auLiftCellMirror Bx' A S W).hom ⊗≫
      𝟙 (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) := by
  have h :=
      ((IsModif.mapId (tensorLeft W) (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))).symm.comp (IsModif.map₂ (tensorLeft W) (assocCounit_isModif (𝟙 S) (𝟙 A) u).symm)).comp (IsModif.mapComp (tensorLeft W) (assocInvNat (𝟙 S) (𝟙 A) u) (assocNat (𝟙 S) (𝟙 A) u))
  have hθ : ∀ Z : B, (((tensorLeft W).mapId (S ⊗ (A ⊗ Z))).inv ≫ (tensorLeft W).map₂ (assocCounit S A Z).inv) ≫ ((tensorLeft W).mapComp (assocInv S A Z) (assoc S A Z)).hom = (auLiftCellMirror Z A S W).inv := by
    intro Z
    rw [tensorLeft_mapId, tensorLeft_mapComp_eq]
    rfl
  rw [hθ, hθ] at h
  have E := IsModif.inv_eq (IsModif.symm (θ := (auLiftCellMirror Bx' A S W).symm) (θ' := (auLiftCellMirror Bx A S W).symm) h)
  simp only [Iso.symm_inv, tensorLeft_map] at E
  rw [assocInvNat_eq_assocInvNatLast, assocNat_eq_k16Gen_symm u A S, ← postNat_whiskerLeft, ← postNat_whiskerRight, ← leftStrandLift_eq_postNat, ← leftStrandLift_eq_postNat, ← leftStrandLift_symm] at E
  have E' : (auLiftCellMirror Bx A S W).hom ▷ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ≫ (idNat (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))).inv = 𝟙 (((𝟙 W ⊗ₘ assocInv S A Bx) ≫ (𝟙 W ⊗ₘ assoc S A Bx)) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))) ⊗≫ (𝟙 W ⊗ₘ assocInv S A Bx) ◁ (leftStrandLift (k16Gen S A u) W).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv S A Bx) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorIdLeft S A u).inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorIdLeft S A u).hom)) ▷ (𝟙 W ⊗ₘ assoc S A Bx'))) ⊗≫ (leftStrandLift (assocInvNatLast S A u) W).inv ▷ (𝟙 W ⊗ₘ assoc S A Bx') ⊗≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ◁ (auLiftCellMirror Bx' A S W).hom := by
    refine E.trans ?_
    show (compNat (leftStrandLift (assocInvNatLast S A u) W ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S A Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u).symm : (𝟙 W ×ₘ (𝟙 (S ⊗ A) ⊗ₘ u)) ≅ (𝟙 W ×ₘ ((𝟙 S ⊗ₘ 𝟙 A) ⊗ₘ u))))) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u) : (𝟙 W ×ₘ ((𝟙 S ⊗ₘ 𝟙 A) ⊗ₘ u)) ≅ (𝟙 W ×ₘ (𝟙 (S ⊗ A) ⊗ₘ u)))) (𝟙 W ⊗ₘ assoc S A Bx') ≪≫ (leftStrandLift (k16Gen S A u) W).symm)).inv ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ◁ (auLiftCellMirror Bx' A S W).hom = _
    simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
    bicategory
  have hc : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorIdLeft S A u).inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorIdLeft S A u).hom) = 𝟙 (𝟙 W ⊗ₘ (𝟙 (S ⊗ A) ⊗ₘ u)) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [← leftStrandLift_symm]
  calc _ = (α_ _ _ _).inv ≫ ((auLiftCellMirror Bx A S W).hom ▷ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ≫ (idNat (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))).inv) ≫ (ρ_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))).hom := by
        simp only [idNat_inv]
        bicategory
    _ = (α_ _ _ _).inv ≫ (𝟙 (((𝟙 W ⊗ₘ assocInv S A Bx) ≫ (𝟙 W ⊗ₘ assoc S A Bx)) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))) ⊗≫ (𝟙 W ⊗ₘ assocInv S A Bx) ◁ (leftStrandLift (k16Gen S A u) W).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv S A Bx) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorIdLeft S A u).inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorIdLeft S A u).hom)) ▷ (𝟙 W ⊗ₘ assoc S A Bx'))) ⊗≫ (leftStrandLift (assocInvNatLast S A u) W).inv ▷ (𝟙 W ⊗ₘ assoc S A Bx') ⊗≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ◁ (auLiftCellMirror Bx' A S W).hom) ≫ (ρ_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))).hom := by
        rw [E']
    _ = 𝟙 ((𝟙 W ⊗ₘ assocInv S A Bx) ≫ (𝟙 W ⊗ₘ assoc S A Bx) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv S A Bx) ◁ (leftStrandLift (k16Gen S A u) W).hom ⊗≫
          (leftStrandLift (assocInvNatLast S A u) W).inv ▷ (𝟙 W ⊗ₘ assoc S A Bx') ⊗≫
          (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) ◁ (auLiftCellMirror Bx' A S W).hom ⊗≫
          𝟙 (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 A ⊗ₘ u))) := by
        rw [hc, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        simp only [Iso.symm_hom]

/-- Mirror of `slotCloseSplitGen_cube` (`SortBotLevelsBoxesConvCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The slot cube**: `slotCloseSplitGenMirror` is natural in `Bx` along `u` (`blockInterchange_comp_left_inv`, `blockInterchange_inv_natural_left_weak`). -/
theorem slotCloseSplitGenMirror_cube :
    𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫ (slotCloseSplitGenMirror (Bx := Bx) (R' := R') eS).hom ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫ (((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx)) ◁ (blockInterchange (𝟙 R' ⊗ₘ lunit P) u).inv ⊗≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ ((blockInterchange (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) u).inv ▷ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫ (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫ 𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) =
      𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
      (blockInterchange (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) u).inv ⊗≫
      (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ (slotCloseSplitGenMirror (Bx := Bx') (R' := R') eS).hom ⊗≫
      𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
  simp only [slotCloseSplitGenMirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  have hN1 := blockInterchange_inv_natural_left_weak (tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv u
  have hC1 := blockInterchange_comp_left_inv (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) u
  have hN2 := blockInterchange_inv_natural_left_weak (tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv u
  have hC2 := blockInterchange_comp_left_inv (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) u
  symm
  calc _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
        ((blockInterchange (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) u).inv ≫ (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx'))) ⊗≫
        (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ ((tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx').inv ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx')) ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv)) ⊗≫
        𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          ((tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ≫ (blockInterchange ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P))) u).inv) ⊗≫
          (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ ((tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx').inv ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx')) ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv)) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          rw [← hN1]
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ≫ (α_ _ _ _).hom ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (blockInterchange (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) u).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) ⊗ₘ 𝟙 Bx') ≫ (α_ _ _ _).hom ≫ (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx').hom) ⊗≫
          (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ ((tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx').inv ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx')) ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv)) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          rw [← hC1]
          bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (blockInterchange (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) u).inv ⊗≫
          (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) ⊗ₘ 𝟙 Bx') ⊗≫
          (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ ((tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx').hom ≫ (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx').inv) ⊗≫
          (𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ◁ (((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx')) ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv)) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (blockInterchange (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) u).inv ⊗≫
          ((blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx')) ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx')) ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv)) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          rw [Iso.hom_inv_id, whiskerLeft_id]
          bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (blockInterchange (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) u).inv ⊗≫
          ((((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u)) ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx')) ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv) ≫ (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx'))) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          rw [← whisker_exchange]
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (((blockInterchange (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) u).inv ≫ (𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u) ◁ (tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx'))) ≫ (𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u) ◁ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv) ⊗≫
          (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ≫ (blockInterchange ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) u).inv) ≫ (𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u) ◁ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv) ⊗≫
          (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          rw [← hN2]
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ≫ ((tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ≫ (α_ _ _ _).hom ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx) ◁ (blockInterchange (𝟙 R' ⊗ₘ lunit P) u).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) u).inv ▷ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx') ≫ (α_ _ _ _).hom ≫ (𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u) ◁ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').hom) ≫ (𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u) ◁ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv) ⊗≫
          (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          rw [← hC2]
          bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          (tensorFun B).map₂ ((tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ ((tensorFun B).map₂ ((tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 Bx)) ▷ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ ((tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx).inv ▷ (𝟙 (R' ⊗ P) ⊗ₘ u)) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx) ◁ (blockInterchange (𝟙 R' ⊗ₘ lunit P) u).inv) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ ((blockInterchange (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) u).inv ▷ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫
          ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ◁ ((𝟙 (R' ⊗ ((S ⊗ S') ⊗ P)) ⊗ₘ u) ◁ ((tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').hom ≫ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx').inv)) ⊗≫
          (blockInterchange (𝟙 R' ⊗ₘ assocInv S S' P) u).inv ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ (S ⊗ (S' ⊗ P))) ⊗ₘ u) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx') ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx')) := by
          bicategory
    _ = _ := by
          rw [Iso.hom_inv_id, whiskerLeft_id]
          bicategory

end Cubes

end Cattrace.MonoidalBicategory
