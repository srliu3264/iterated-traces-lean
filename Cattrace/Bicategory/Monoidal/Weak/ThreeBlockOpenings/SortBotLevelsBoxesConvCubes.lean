import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesPentShift

/-!
# The Boxes identity (H-C), part 5: the cubes of the slot conversion

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). The sub-identity (C1) of the core — `convSlotGen eS Bx R'`
(bc's `slotCloseSplitGen`, `slotToCarriedGen`, `prefixRegroupNoF`) is natural in the carried block `Bx` along a letter `u : Bx ⟶ Bx'` —
is the pasting of one cube per cell of the conversion. Each cube says: the cell at `Bx`, then `u` passing the cell's target letters
(right to left), equals `u` passing the cell's source letters, then the cell at `Bx'`. The passes are the kit's cells:
`blockInterchange u g` for a slot letter `U_{Bx} ⊗ g`, `k6Gen u A W` for `a•_{Bx,A,W}`, `(assocNatFirst u A W).symm` for `a_{Bx,A,W}`,
`rightStrandLift n W` for a letter under `(−) ⊗ U_W`, `closingPass` (`k9Gen`–`k12Gen`) for the carried closing.

The cells `pentLiftCell`, `k16LiftCell`, `rtuLiftCell` and their cubes `pentLiftCell_cube`, `k16LiftCell_cube`, `rtuLiftCell_cube` are in
`SortBotLevelsBoxesLiftCubes` (G2 hand cb); this module has the remaining cells and cubes.

**Method** (the readings are in `SortBotLevelsBoxesBridges`). The three cubes of this module proved here are modification axioms read as
2-cell equations. `k8Gen_cube` and
`k6Gen_cube` are the interchange of `a•` (`IsModif.interchange (assocEquiv B).inv`, here `assocInvNat_interchange₃_weak`) at a
triple of squares with unit squares `idNat` in two slots; the squares `postNat ⊗ (Iso.prod _ _)` are read as the kit's cells
(`postNat_prod_slot_idNat`, `postNat_prod_idNat_slot`, `postNat_prod_lift_idNat`, `postNat_prod_slot_lift`, `assocInvNat_eq_k6Gen_symm`)
and the unit constraints `tensorIdRight` that this reading introduces cancel in pairs. `auLiftCell_cube` is `assocUnit_isModif` carried
through `(−) ⊗ W` (`IsModif.map₂`, conjugated by `IsModif.mapId`, `IsModif.mapComp`). `pentShiftLeft_cube` is cb's modification axiom
`pentShiftLeft_isModif_weak` (`SortBotLevelsBoxesPentShift`) read with `IsModif.inv_eq`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The cancelled pair of `prefixRegroupNoF`: `(a_{Bx,A,S} ⊗ U) ⊙ (a•_{Bx,A,S} ⊗ U)` is the identity (the unit of `a`, under `(−) ⊗ U_W`,
and the unit constraint of `⊗`). -/
def auLiftCell (Bx A S W : B) :
    (assoc Bx A S ⊗ₘ 𝟙 W) ≫ (assocInv Bx A S ⊗ₘ 𝟙 W) ≅ 𝟙 (((Bx ⊗ A) ⊗ S) ⊗ W) :=
  tensorRightComp (assoc Bx A S) (assocInv Bx A S) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (assocUnit Bx A S).symm (Iso.refl (𝟙 W))) ≪≫
    (tensorFun B).mapId ((Bx ⊗ A) ⊗ S, W)

/-- `k11Gen` is the lift of the `a` twin of `k6Gen`. -/
theorem k11Gen_eq_lift_first (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    k11Gen A' A f W = rightStrandLift (assocNatFirst f A' A).symm W := by
  ext
  simp only [k11Gen, rightStrandLift, assocNatFirst, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

end Cells

section Cubes

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')

/-- **The `k8Gen` cube**: `a•_{Bx,−,W}` passing the slot letter `U_{Bx} ⊗ s` is natural in `Bx` along `u`. -/
theorem k8Gen_cube {X Y : B} (s : X ⟶ Y) (W : B) :
    𝟙 ((𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ≫ assocInv Bx Y W ≫ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
      (k8Gen Bx s W).inv ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫
      assocInv Bx X W ◁ (rightStrandLift (blockInterchange u s) W).hom ⊗≫
      (k6Gen u X W).hom ▷ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (X ⊗ W)) ≫ assocInv Bx' X W ≫ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W)) =
    𝟙 ((𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ≫ assocInv Bx Y W ≫ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
      (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ◁ (k6Gen u Y W).hom ⊗≫
      (blockInterchange u (s ⊗ₘ 𝟙 W)).hom ▷ assocInv Bx' Y W ⊗≫
      (u ⊗ₘ 𝟙 (X ⊗ W)) ◁ (k8Gen Bx' s W).inv ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (X ⊗ W)) ≫ assocInv Bx' X W ≫ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W)) := by
  have H := (assocInvNat_interchange₃_weak (idNat u) (idNat s).symm (idNat (𝟙 W))).eq
  rw [postNat_prod_slot_idNat, postNat_prod_idNat_slot, assocInvNat_eq_k6Gen_symm u X W, assocInvNat_eq_k6Gen_symm u Y W] at H
  have H2 : (assocInvNat (𝟙 Bx) s (𝟙 W)).hom ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫
      (compNat (whiskerRightIso (tensorIdRight u X W) (assocInv Bx' X W) ≪≫ (k6Gen u X W).symm)
        (rightStrandLift (blockInterchange u s) W).symm).inv =
      (compNat (whiskerRightIso (tensorIdRight u X W) (𝟙 Bx' ⊗ₘ (s ⊗ₘ 𝟙 W)) ≪≫ (blockInterchange u (s ⊗ₘ 𝟙 W)).symm ≪≫
          whiskerLeftIso (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) (tensorIdRight u Y W).symm)
        (whiskerRightIso (tensorIdRight u Y W) (assocInv Bx' Y W) ≪≫ (k6Gen u Y W).symm)).inv ≫
      (u ⊗ₘ (𝟙 X ⊗ₘ 𝟙 W)) ◁ (assocInvNat (𝟙 Bx') s (𝟙 W)).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact H.symm
  simp only [k8Gen_inv]
  rw [← cancel_mono (whiskerRightIso (tensorIdRight u X W).symm (assocInv Bx' X W ≫ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W))).hom]
  calc _ = (α_ _ _ _).inv ≫ ((assocInvNat (𝟙 Bx) s (𝟙 W)).hom ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫
      (compNat (whiskerRightIso (tensorIdRight u X W) (assocInv Bx' X W) ≪≫ (k6Gen u X W).symm)
        (rightStrandLift (blockInterchange u s) W).symm).inv) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = (α_ _ _ _).inv ≫ ((compNat (whiskerRightIso (tensorIdRight u X W) (𝟙 Bx' ⊗ₘ (s ⊗ₘ 𝟙 W)) ≪≫ (blockInterchange u (s ⊗ₘ 𝟙 W)).symm ≪≫
          whiskerLeftIso (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) (tensorIdRight u Y W).symm)
        (whiskerRightIso (tensorIdRight u Y W) (assocInv Bx' Y W) ≪≫ (k6Gen u Y W).symm)).inv ≫
      (u ⊗ₘ (𝟙 X ⊗ₘ 𝟙 W)) ◁ (assocInvNat (𝟙 Bx') s (𝟙 W)).hom) := by
        rw [H2]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ≫ assocInv Bx Y W ≫ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ◁ (k6Gen u Y W).hom ⊗≫ (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ◁ (((tensorIdRight u Y W).inv ≫ (tensorIdRight u Y W).hom) ▷ assocInv Bx' Y W) ⊗≫ (blockInterchange u (s ⊗ₘ 𝟙 W)).hom ▷ assocInv Bx' Y W ⊗≫ (((tensorIdRight u X W).inv ▷ ((𝟙 Bx' ⊗ₘ (s ⊗ₘ 𝟙 W)) ≫ assocInv Bx' Y W)) ≫ (u ⊗ₘ (𝟙 X ⊗ₘ 𝟙 W)) ◁ (assocInvNat (𝟙 Bx') s (𝟙 W)).hom) ⊗≫ 𝟙 ((u ⊗ₘ (𝟙 X ⊗ₘ 𝟙 W)) ≫ assocInv Bx' X W ≫ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W)) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
        bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ≫ assocInv Bx Y W ≫ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) ◁ (k6Gen u Y W).hom ⊗≫ (blockInterchange u (s ⊗ₘ 𝟙 W)).hom ▷ assocInv Bx' Y W ⊗≫ ((u ⊗ₘ 𝟙 (X ⊗ W)) ◁ (assocInvNat (𝟙 Bx') s (𝟙 W)).hom ≫ (tensorIdRight u X W).inv ▷ (assocInv Bx' X W ≫ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 ((u ⊗ₘ (𝟙 X ⊗ₘ 𝟙 W)) ≫ assocInv Bx' X W ≫ ((𝟙 Bx' ⊗ₘ s) ⊗ₘ 𝟙 W)) := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, ← whisker_exchange]
        bicategory
    _ = _ := by
        simp only [whiskerRightIso_hom, Iso.symm_hom]
        bicategory


/-- **The `k6Gen` cube**: `a•_{−,A,W}` passing a letter `g` is natural in the letter along a square `n : g ⊙ v' ≅ v ⊙ g'`. -/
theorem k6Gen_cube {X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} {v : X ⟶ X'} {v' : Y ⟶ Y'} (n : g ≫ v' ≅ v ≫ g') (A W : B) :
    𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen v' A W).hom ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ 𝟙 (A ⊗ W)) ≫ (g' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W) =
    𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      assocInv X A W ◁ (rightStrandLift (rightStrandLift n A) W).hom ⊗≫
      (k6Gen v A W).hom ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen g' A W).hom ⊗≫
      𝟙 ((v ⊗ₘ 𝟙 (A ⊗ W)) ≫ (g' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W) := by
  have H := (assocInvNat_interchange₃_weak n.symm (idNat (𝟙 A)) (idNat (𝟙 W))).symm.eq
  rw [postNat_prod_lift_idNat, postNat_prod_slot_lift, assocInvNat_eq_k6Gen_symm v A W, assocInvNat_eq_k6Gen_symm v' A W,
    assocInvNat_eq_k6Gen_symm g A W, assocInvNat_eq_k6Gen_symm g' A W] at H
  have H2 : (whiskerRightIso (tensorIdRight g A W) (assocInv Y A W) ≪≫ (k6Gen g A W).symm).inv ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫
      (compNat (whiskerRightIso (tensorIdRight v A W) (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≪≫ whiskerLeftIso (v ⊗ₘ 𝟙 (A ⊗ W)) (tensorIdRight g' A W) ≪≫
          (rightStrandLift n (A ⊗ W)).symm ≪≫ whiskerRightIso (tensorIdRight g A W).symm (v' ⊗ₘ 𝟙 (A ⊗ W)) ≪≫
          whiskerLeftIso (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) (tensorIdRight v' A W).symm)
        (whiskerRightIso (tensorIdRight v' A W) (assocInv Y' A W) ≪≫ (k6Gen v' A W).symm)).inv =
      (compNat (whiskerRightIso (tensorIdRight v A W) (assocInv X' A W) ≪≫ (k6Gen v A W).symm)
        (rightStrandLift (rightStrandLift n A) W).symm).inv ≫
      (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (whiskerRightIso (tensorIdRight g' A W) (assocInv Y' A W) ≪≫ (k6Gen g' A W).symm).inv := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact H.symm
  rw [← cancel_mono (whiskerLeftIso (v ⊗ₘ 𝟙 (A ⊗ W)) (whiskerRightIso (tensorIdRight g' A W).symm (assocInv Y' A W)) ≪≫
    whiskerRightIso (tensorIdRight v A W).symm ((g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W)).hom]
  calc _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen v' A W).hom ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight g' A W).inv) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight v A W).inv ▷ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen v' A W).hom ⊗≫
      ((tensorIdRight g A W).inv ▷ ((v' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W) ≫ (tensorIdRight g A W).hom ▷ ((v' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W)) ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight g' A W).inv) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight v A W).inv ▷ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen v' A W).hom ⊗≫
      ((tensorIdRight g A W).inv ▷ ((v' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W) ≫ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (((tensorIdRight v' A W).inv ≫ (tensorIdRight v' A W).hom) ▷ assocInv Y' A W) ≫ (tensorIdRight g A W).hom ▷ ((v' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W)) ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight g' A W).inv) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight v A W).inv ▷ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        simp only [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      ((g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen v' A W).hom ≫ (tensorIdRight g A W).inv ▷ ((v' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W)) ⊗≫
      (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight v' A W).inv ▷ assocInv Y' A W) ⊗≫
      ((g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (tensorIdRight v' A W).hom) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight g A W).hom ▷ (v' ⊗ₘ 𝟙 (A ⊗ W))) ▷ assocInv Y' A W ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight g' A W).inv) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight v A W).inv ▷ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        bicategory
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (((tensorIdRight g A W).inv ▷ (assocInv Y A W ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))) ≫ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (k6Gen v' A W).hom) ⊗≫
      (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight v' A W).inv ▷ assocInv Y' A W) ⊗≫
      ((g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (tensorIdRight v' A W).hom) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight g A W).hom ▷ (v' ⊗ₘ 𝟙 (A ⊗ W))) ▷ assocInv Y' A W ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight g' A W).inv) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight v A W).inv ▷ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        rw [← whisker_exchange]
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen g A W).hom ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      ((tensorIdRight g A W).inv ▷ assocInv Y A W) ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (k6Gen v' A W).hom ⊗≫
      (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight v' A W).inv ▷ assocInv Y' A W) ⊗≫
      ((g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (tensorIdRight v' A W).hom) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight g A W).hom ▷ (v' ⊗ₘ 𝟙 (A ⊗ W))) ▷ assocInv Y' A W ⊗≫
      (rightStrandLift n (A ⊗ W)).hom ▷ assocInv Y' A W ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight g' A W).inv) ▷ assocInv Y' A W ⊗≫
      ((tensorIdRight v A W).inv ▷ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv Y' A W ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        bicategory
    _ = (α_ _ _ _).inv ≫ ((whiskerRightIso (tensorIdRight g A W) (assocInv Y A W) ≪≫ (k6Gen g A W).symm).inv ▷ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫
      (compNat (whiskerRightIso (tensorIdRight v A W) (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≪≫ whiskerLeftIso (v ⊗ₘ 𝟙 (A ⊗ W)) (tensorIdRight g' A W) ≪≫
          (rightStrandLift n (A ⊗ W)).symm ≪≫ whiskerRightIso (tensorIdRight g A W).symm (v' ⊗ₘ 𝟙 (A ⊗ W)) ≪≫
          whiskerLeftIso (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) (tensorIdRight v' A W).symm)
        (whiskerRightIso (tensorIdRight v' A W) (assocInv Y' A W) ≪≫ (k6Gen v' A W).symm)).inv) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
        bicategory
    _ = (α_ _ _ _).inv ≫ ((compNat (whiskerRightIso (tensorIdRight v A W) (assocInv X' A W) ≪≫ (k6Gen v A W).symm)
        (rightStrandLift (rightStrandLift n A) W).symm).inv ≫
      (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (whiskerRightIso (tensorIdRight g' A W) (assocInv Y' A W) ≪≫ (k6Gen g' A W).symm).inv) := by
        rw [H2]
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      assocInv X A W ◁ (rightStrandLift (rightStrandLift n A) W).hom ⊗≫
      (k6Gen v A W).hom ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      ((tensorIdRight v A W).inv ▷ assocInv X' A W) ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (k6Gen g' A W).hom ⊗≫
      (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight g' A W).inv ▷ assocInv Y' A W) ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      assocInv X A W ◁ (rightStrandLift (rightStrandLift n A) W).hom ⊗≫
      (k6Gen v A W).hom ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (((tensorIdRight v A W).inv ▷ (assocInv X' A W ≫ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))) ≫ (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (k6Gen g' A W).hom) ⊗≫
      (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight g' A W).inv ▷ assocInv Y' A W) ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        bicategory
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      assocInv X A W ◁ (rightStrandLift (rightStrandLift n A) W).hom ⊗≫
      (k6Gen v A W).hom ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen g' A W).hom ≫ (tensorIdRight v A W).inv ▷ ((g' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W)) ⊗≫
      (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight g' A W).inv ▷ assocInv Y' A W) ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        rw [← whisker_exchange]
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      assocInv X A W ◁ (rightStrandLift (rightStrandLift n A) W).hom ⊗≫
      (k6Gen v A W).hom ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen g' A W).hom ⊗≫
      (((tensorIdRight v A W).inv ▷ ((g' ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y' A W)) ≫ (v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight g' A W).inv ▷ assocInv Y' A W)) ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        bicategory
    _ = 𝟙 (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((v' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫
      assocInv X A W ◁ (rightStrandLift (rightStrandLift n A) W).hom ⊗≫
      (k6Gen v A W).hom ▷ ((g' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫
      (v ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen g' A W).hom ⊗≫
      ((v ⊗ₘ 𝟙 (A ⊗ W)) ◁ ((tensorIdRight g' A W).inv ▷ assocInv Y' A W) ≫ (tensorIdRight v A W).inv ▷ ((g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W)) ⊗≫
      𝟙 ((v ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ assocInv Y' A W) := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory


variable (P S S' R' : B) (eS : S' ⊗ S ⟶ unitObj B)

/-- **The `pentShiftLeft` cube**: natural in `Bx` along `u`. -/
theorem pentShiftLeft_cube (A S W : B) :
    𝟙 ((𝟙 Bx ⊗ₘ assocInv A S W) ≫ assocInv Bx (A ⊗ S) W ≫ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W)) ⊗≫
      (pentShiftLeft Bx A S W).hom ▷ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W) ⊗≫
      (assocInv Bx A (S ⊗ W) ≫ assocInv (Bx ⊗ A) S W) ◁ (rightStrandLift (assocNatFirst u A S).symm W).hom ⊗≫
      assocInv Bx A (S ⊗ W) ◁ ((k6Gen (u ⊗ₘ 𝟙 A) S W).hom ▷ (assoc Bx' A S ⊗ₘ 𝟙 W)) ⊗≫
      (k6Gen u A (S ⊗ W)).hom ▷ (assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ≫ assocInv Bx' A (S ⊗ W) ≫ assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) =
    𝟙 ((𝟙 Bx ⊗ₘ assocInv A S W) ≫ assocInv Bx (A ⊗ S) W ≫ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W)) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv A S W) ◁ (k6Gen u (A ⊗ S) W).hom ⊗≫
      (blockInterchange u (assocInv A S W)).hom ▷ assocInv Bx' (A ⊗ S) W ⊗≫
      (u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ◁ (pentShiftLeft Bx' A S W).hom ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ≫ assocInv Bx' A (S ⊗ W) ≫ assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) := by
  have E := IsModif.inv_eq (pentShiftLeft_isModif_weak u A S W)
  have E' : (compNat (k6Gen u A (S ⊗ W)).symm (compNat (k6Gen (u ⊗ₘ 𝟙 A) S W).symm (rightStrandLift (assocNatFirst u A S) W))).inv =
      𝟙 ((assocInv Bx A (S ⊗ W) ≫ assocInv (Bx ⊗ A) S W ≫ (assoc Bx A S ⊗ₘ 𝟙 W)) ≫ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W)) ⊗≫ (assocInv Bx A (S ⊗ W) ≫ assocInv (Bx ⊗ A) S W) ◁ (rightStrandLift (assocNatFirst u A S) W).inv ⊗≫ assocInv Bx A (S ⊗ W) ◁ ((k6Gen (u ⊗ₘ 𝟙 A) S W).hom ▷ (assoc Bx' A S ⊗ₘ 𝟙 W)) ⊗≫ (k6Gen u A (S ⊗ W)).hom ▷ (assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ≫ (assocInv Bx' A (S ⊗ W) ≫ assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W))) := by
    simp only [compNat_inv', Iso.symm_inv]
    bicategory
  have E'' : (compNat (blockInterchange u (assocInv A S W)).symm (k6Gen u (A ⊗ S) W).symm).inv = 𝟙 (((𝟙 Bx ⊗ₘ assocInv A S W) ≫ assocInv Bx (A ⊗ S) W) ≫ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 Bx ⊗ₘ assocInv A S W) ◁ (k6Gen u (A ⊗ S) W).hom ⊗≫ (blockInterchange u (assocInv A S W)).hom ▷ assocInv Bx' (A ⊗ S) W ⊗≫ 𝟙 ((u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ≫ ((𝟙 Bx' ⊗ₘ assocInv A S W) ≫ assocInv Bx' (A ⊗ S) W)) := by
    simp only [compNat_inv', Iso.symm_inv]
    bicategory
  rw [E', E''] at E
  rw [← rightStrandLift_symm]
  simp only [Iso.symm_hom]
  calc _ = (α_ _ _ _).inv ≫ ((pentShiftLeft Bx A S W).hom ▷ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W) ≫ (𝟙 ((assocInv Bx A (S ⊗ W) ≫ assocInv (Bx ⊗ A) S W ≫ (assoc Bx A S ⊗ₘ 𝟙 W)) ≫ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W)) ⊗≫ (assocInv Bx A (S ⊗ W) ≫ assocInv (Bx ⊗ A) S W) ◁ (rightStrandLift (assocNatFirst u A S) W).inv ⊗≫ assocInv Bx A (S ⊗ W) ◁ ((k6Gen (u ⊗ₘ 𝟙 A) S W).hom ▷ (assoc Bx' A S ⊗ₘ 𝟙 W)) ⊗≫ (k6Gen u A (S ⊗ W)).hom ▷ (assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ≫ (assocInv Bx' A (S ⊗ W) ≫ assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W))))) := by
        bicategory
    _ = (α_ _ _ _).inv ≫ ((𝟙 (((𝟙 Bx ⊗ₘ assocInv A S W) ≫ assocInv Bx (A ⊗ S) W) ≫ ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 Bx ⊗ₘ assocInv A S W) ◁ (k6Gen u (A ⊗ S) W).hom ⊗≫ (blockInterchange u (assocInv A S W)).hom ▷ assocInv Bx' (A ⊗ S) W ⊗≫ 𝟙 ((u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ≫ ((𝟙 Bx' ⊗ₘ assocInv A S W) ≫ assocInv Bx' (A ⊗ S) W))) ≫ (u ⊗ₘ 𝟙 (A ⊗ (S ⊗ W))) ◁ (pentShiftLeft Bx' A S W).hom) := by
        rw [E]
    _ = _ := by
        bicategory

/-- **The unit cube**: `auLiftCell` is natural in `Bx` along `u`. -/
theorem auLiftCell_cube (A S W : B) :
    𝟙 ((assoc Bx A S ⊗ₘ 𝟙 W) ≫ (assocInv Bx A S ⊗ₘ 𝟙 W) ≫ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ⊗≫
      (auLiftCell Bx A S W).hom ▷ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ⊗≫
      𝟙 (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) =
    𝟙 ((assoc Bx A S ⊗ₘ 𝟙 W) ≫ (assocInv Bx A S ⊗ₘ 𝟙 W) ≫ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ⊗≫
      (assoc Bx A S ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen u A S) W).hom ⊗≫
      (rightStrandLift (assocNatFirst u A S).symm W).hom ▷ (assocInv Bx' A S ⊗ₘ 𝟙 W) ⊗≫
      (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ (auLiftCell Bx' A S W).hom ⊗≫
      𝟙 (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) := by
  have h := ((IsModif.mapId (tensorRight W) ((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S)).symm.comp
    (IsModif.map₂ (tensorRight W) (assocUnit_isModif u (𝟙 A) (𝟙 S)))).comp
    (IsModif.mapComp (tensorRight W) (assocNat u (𝟙 A) (𝟙 S)) (assocInvNat u (𝟙 A) (𝟙 S)))
  have hθ : ∀ Z : B, (((tensorRight W).mapId ((Z ⊗ A) ⊗ S)).inv ≫ (tensorRight W).map₂ (assocUnit Z A S).hom) ≫
      ((tensorRight W).mapComp (assoc Z A S) (assocInv Z A S)).hom = (auLiftCell Z A S W).inv := by
    intro Z
    rw [tensorRight_mapId]
    rfl
  rw [hθ, hθ] at h
  have E := IsModif.inv_eq (IsModif.symm (θ := (auLiftCell Bx' A S W).symm) (θ' := (auLiftCell Bx A S W).symm) h)
  simp only [Iso.symm_inv, tensorRight_map] at E
  rw [assocNat_eq_assocNatFirst, assocInvNat_eq_k6Gen_symm u A S, ← postNat_whiskerLeft, ← postNat_whiskerRight,
    ← rightStrandLift_eq_postNat, ← rightStrandLift_eq_postNat, ← rightStrandLift_symm] at E
  have E' : (auLiftCell Bx A S W).hom ▷ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (idNat (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)).inv = 𝟙 (((assoc Bx A S ⊗ₘ 𝟙 W) ≫ (assocInv Bx A S ⊗ₘ 𝟙 W)) ≫ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ⊗≫
      (assoc Bx A S ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen u A S) W).hom ⊗≫
      ((assoc Bx A S ⊗ₘ 𝟙 W) ◁ (((tensorFun B).map₂ ((tensorIdRight u A S).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorFun B).map₂ ((tensorIdRight u A S).hom ×ₘ 𝟙 (𝟙 W))) ▷ (assocInv Bx' A S ⊗ₘ 𝟙 W))) ⊗≫
      (rightStrandLift (assocNatFirst u A S) W).inv ▷ (assocInv Bx' A S ⊗ₘ 𝟙 W) ⊗≫
      (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ (auLiftCell Bx' A S W).hom := by
    refine E.trans ?_
    show (compNat (rightStrandLift (assocNatFirst u A S) W ≪≫
        whiskerLeftIso (assoc Bx A S ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S).symm (Iso.refl (𝟙 W)) :
          ((u ⊗ₘ 𝟙 (A ⊗ S)) ×ₘ 𝟙 W) ≅ ((u ⊗ₘ (𝟙 A ⊗ₘ 𝟙 S)) ×ₘ 𝟙 W))))
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)) :
          ((u ⊗ₘ (𝟙 A ⊗ₘ 𝟙 S)) ×ₘ 𝟙 W) ≅ ((u ⊗ₘ 𝟙 (A ⊗ S)) ×ₘ 𝟙 W))) (assocInv Bx' A S ⊗ₘ 𝟙 W) ≪≫
        (rightStrandLift (k6Gen u A S) W).symm)).inv ≫ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ (auLiftCell Bx' A S W).hom = _
    simp only [compNat_inv', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_inv, Iso.refl_inv]
    bicategory
  have hc : (tensorFun B).map₂ ((tensorIdRight u A S).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorFun B).map₂ ((tensorIdRight u A S).hom ×ₘ 𝟙 (𝟙 W)) =
      𝟙 ((u ⊗ₘ 𝟙 (A ⊗ S)) ⊗ₘ 𝟙 W) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [← rightStrandLift_symm]
  calc _ = (α_ _ _ _).inv ≫ ((auLiftCell Bx A S W).hom ▷ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (idNat (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)).inv) ≫ (ρ_ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)).hom := by
        simp only [idNat_inv]
        bicategory
    _ = (α_ _ _ _).inv ≫ (𝟙 (((assoc Bx A S ⊗ₘ 𝟙 W) ≫ (assocInv Bx A S ⊗ₘ 𝟙 W)) ≫ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ⊗≫
      (assoc Bx A S ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen u A S) W).hom ⊗≫
      ((assoc Bx A S ⊗ₘ 𝟙 W) ◁ (((tensorFun B).map₂ ((tensorIdRight u A S).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorFun B).map₂ ((tensorIdRight u A S).hom ×ₘ 𝟙 (𝟙 W))) ▷ (assocInv Bx' A S ⊗ₘ 𝟙 W))) ⊗≫
      (rightStrandLift (assocNatFirst u A S) W).inv ▷ (assocInv Bx' A S ⊗ₘ 𝟙 W) ⊗≫
      (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ (auLiftCell Bx' A S W).hom) ≫ (ρ_ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)).hom := by
        rw [E']
    _ = 𝟙 ((assoc Bx A S ⊗ₘ 𝟙 W) ≫ (assocInv Bx A S ⊗ₘ 𝟙 W) ≫ (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ⊗≫
      (assoc Bx A S ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen u A S) W).hom ⊗≫
      (rightStrandLift (assocNatFirst u A S) W).inv ▷ (assocInv Bx' A S ⊗ₘ 𝟙 W) ⊗≫
      (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ (auLiftCell Bx' A S W).hom ⊗≫
      𝟙 (((u ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) := by
        rw [hc, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        simp only [Iso.symm_hom]

/-- **The slot cube**: `slotCloseSplitGen` is natural in `Bx` along `u` (`blockInterchange_comp_right`, `blockInterchange_natural_right`). -/
theorem slotCloseSplitGen_cube :
    𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R'))) ◁ (blockInterchange u (runit P ⊗ₘ 𝟙 R')).hom ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁
        ((blockInterchange u ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')).hom ▷ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷
        ((𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) =
    𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (blockInterchange u (blockCloseGen eS P ⊗ₘ 𝟙 R')).hom ⊗≫
      (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ (slotCloseSplitGen (Bx := Bx') (R' := R') eS).hom ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
  simp only [slotCloseSplitGen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  have hN1 := blockInterchange_natural_right u (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv
  have hC1 := blockInterchange_comp_right u (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')
  have hN2 := blockInterchange_natural_right u (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv
  have hC2 := blockInterchange_comp_right u ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')
  symm
  calc _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      ((blockInterchange u (blockCloseGen eS P ⊗ₘ 𝟙 R')).hom ≫ (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv)) ⊗≫
      (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ ((tensorLeftComp Bx' (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      ((tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ≫ (blockInterchange u ((assoc P S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R'))).hom) ⊗≫
      (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ ((tensorLeftComp Bx' (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          rw [← hN1]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      ((tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ≫ (α_ _ _ _).hom ≫ (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ (blockInterchange u (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ (𝟙 Bx' ⊗ₘ (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ (tensorLeftComp Bx' (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom) ⊗≫
      (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ ((tensorLeftComp Bx' (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          rw [← hC1]
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ (blockInterchange u (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom ⊗≫
      (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ (𝟙 Bx' ⊗ₘ (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')) ⊗≫
      (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ ((tensorLeftComp Bx' (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom ≫ (tensorLeftComp Bx' (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv) ⊗≫
      (u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ◁ ((𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ (blockInterchange u (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom ⊗≫
      ((blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ (𝟙 Bx' ⊗ₘ (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')) ≫ ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R'))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          rw [Iso.hom_inv_id, whiskerLeft_id]
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ (blockInterchange u (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom ⊗≫
      (((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R'))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv) ≫ (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ ((𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R')))) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ (((blockInterchange u (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).hom ≫ (u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R')) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Bx') ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv)) ≫ (u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R')) ◁ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv) ⊗≫
      (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ ((𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ≫ (blockInterchange u (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))).hom) ≫ (u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R')) ◁ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv) ⊗≫
      (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ ((𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          rw [← hN2]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ≫ ((tensorLeftComp Bx ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ≫ (α_ _ _ _).hom ≫ (𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ (blockInterchange u (runit P ⊗ₘ 𝟙 R')).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange u ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')).hom ▷ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R')) ◁ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).hom) ≫ (u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R')) ◁ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv) ⊗≫
      (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ ((𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          rw [← hC2]
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R')) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Bx) ×ₘ (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').inv) ▷ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((tensorLeftComp Bx ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv ▷ (u ⊗ₘ 𝟙 (P ⊗ R'))) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ (blockInterchange u (runit P ⊗ₘ 𝟙 R')).hom) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((blockInterchange u ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')).hom ▷ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((u ⊗ₘ 𝟙 ((P ⊗ (S' ⊗ S)) ⊗ R')) ◁ ((tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).hom ≫ (tensorLeftComp Bx' ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ⊗≫
      (blockInterchange u (assoc P S' S ⊗ₘ 𝟙 R')).hom ▷ ((𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 (((P ⊗ S') ⊗ S) ⊗ R')) ≫ (𝟙 Bx' ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx' ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) := by
          bicategory
    _ = _ := by
          rw [Iso.hom_inv_id, whiskerLeft_id]
          bicategory

end Cubes

end Cattrace.MonoidalBicategory
