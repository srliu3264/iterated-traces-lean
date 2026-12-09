import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotCompFirst

/-!
# S2 toolkit (8): the box-moving cells of `κ` with the factor free, and their decomposition at a composite

The cells (k9)-(k12) of `def_shadow_rearrangement_either_side_lower` (`ShadowRearrangement.k9`-`k12`; their output-free forms
`ShadowThreeBlockOpeningCells.w9`-`w12`) move the box `N ⊗ 1` of the opened pair before its evaluation: `R` past the box (`k9`), the
interchange of the box with `E'` (`k10`), `a` past the box with the unit constraint (`k11`), `a•` past the box (`k12`). Written
for a box `N : S ⟶ R` whose SOURCE is the 0-cell of the datum `dS` (the strand `S` the evaluation `E'_S` consumes), they cannot be
taken at a factor of a COMPOSITE box `G = N ⊙ (T_P ⊙ Q)` other than the first: the later factors start at `P`, `(P ⊗ P') ⊗ P`, … So
this module states them with the factor `f : X ⟶ Y` free (source and target), the block `E : V ⟶ V'` free and the passive strand a
free 0-cell `W`, exactly as G3's hand MS states `k2Gen`, `k3Gen`, `k8Gen` for the coevaluation moves (CELL_ORDER.md): `k9Gen f W`,
`k10Gen E f W`, `k11Gen A' A f W`, `k12Gen A' A f W`, with `w9 dX N = k9Gen N dX.dual`, `w10 dX dY N = k10Gen dY.ev N dX.dual`,
`w11 dX dY N = k11Gen dY.dual Y N dX.dual`, `w12 dX dY N = k12Gen dY.dual Y N dX.dual` by `rfl` (the same bodies; the bridges are stated
in `Weak/ThreeBlockOpenings/LowerCellsComp`). Then the S2 lemmas of `lem_three_block_openings_sort_bot` step S2: each cell at a
composite `g₁ ⊙ g₂` is the pasting of the cells at `g₁` and `g₂`, the box split and merged by `tensorRightComp` —
`k9Gen_comp` (`UnitNatComp.runitNat_comp_hom` + `TensorSlotPasting.tensorRight_slot_pasting`), `k10Gen_comp`
(`BlockInterchangeCompFirst.blockInterchange_comp_hom` + the pasting), `k11Gen_comp` (`AssocSlotComp.assocNat_comp_id_id_hom` + the
pasting, with the unit constraint carried by the naturality of `a` in 2-cells), `k12Gen_comp`
(`AssocInvSlotCompFirst.assocInvNat_comp_id_id` + the naturality of `a•` in 2-cells). Order of the factor cells: `R`, `E'`, `a`, `a•`
move RIGHT past the box, so the cell at the FIRST factor comes first (`cell at g₁ ▷ …` then `… ◁ cell at g₂`) — the opposite of
MS's last-factor-first for `L•` moving left. Source: Campbell–Ponto, proof of Proposition 6.11 (`iterated_traces.tex` l. 1111),
`lem_strong_trans_naturality_composite` (1).

G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- (k9) with the factor free: `(R_X ⊗ U_W) ⊙ (f ⊗ U_W) ≅ ((f ⊗ U_I) ⊗ U_W) ⊙ (R_Y ⊗ U_W)`, the naturality of `R` at `f` under `− ⊗ U_W`
(`w9 dX N = k9Gen N dX.dual`). -/
def k9Gen {X Y : B} (f : X ⟶ Y) (W : B) :
    (runit X ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W) ≅ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) :=
  tensorRightComp _ _ W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (runitNat f).symm (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp _ _ W).symm

/-- (k11) with the factor free: `(a_{X,A',A} ⊗ U_W) ⊙ ((f ⊗ U_{A'⊗A}) ⊗ U_W) ≅ (((f ⊗ U_{A'}) ⊗ U_A) ⊗ U_W) ⊙ (a_{Y,A',A} ⊗ U_W)`: the unit
constraint `tensorIdRight` and the naturality of `a` at `(f, U_{A'}, U_A)`, under `− ⊗ U_W` (`w11 dX dY N = k11Gen dY.dual Y N dX.dual`). -/
def k11Gen (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    (assoc X A' A ⊗ₘ 𝟙 W) ≫ ((f ⊗ₘ 𝟙 (A' ⊗ A)) ⊗ₘ 𝟙 W) ≅
      (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (assoc Y A' A ⊗ₘ 𝟙 W) :=
  tensorRightComp _ _ W ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod (whiskerLeftIso _ (tensorIdRight f A' A).symm ≪≫ (assocNat f (𝟙 A') (𝟙 A)).symm) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp _ _ W).symm

/-- (k12) with the factor free: `a•_{X⊗A',A,W} ⊙ (((f ⊗ U_{A'}) ⊗ U_A) ⊗ U_W) ≅ ((f ⊗ U_{A'}) ⊗ U_{A⊗W}) ⊙ a•_{Y⊗A',A,W}`, the naturality of
`a•` at `(f ⊗ U_{A'}, U_A, U_W)` and the unit constraint `tensorIdRight` (`w12 dX dY N = k12Gen dY.dual Y N dX.dual`). -/
def k12Gen (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    assocInv (X ⊗ A') A W ≫ (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≅
      ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv (Y ⊗ A') A W :=
  (assocInvNat (f ⊗ₘ 𝟙 A') (𝟙 A) (𝟙 W)).symm ≪≫
    whiskerRightIso (tensorIdRight (f ⊗ₘ 𝟙 A') A W) _

/-- The inverse form of `runitNat_comp_hom`: `R⁻¹_{(f ⊙ g)}` as the pasting of `R⁻¹_{(f)}`, `R⁻¹_{(g)}` with the tensorator
`tensorRightComp f g I` merging the box behind. -/
theorem runitNat_comp_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (runitNat (f ≫ g)).inv =
      (α_ _ _ _).inv ≫ (runitNat f).inv ▷ g ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat g).inv ≫
        (α_ _ _ _).inv ≫ (tensorRightComp f g (unitObj B)).hom ▷ runit Z := by
  rw [← cancel_epi (runitNat (f ≫ g)).hom, Iso.hom_inv_id, runitNat_comp_hom]
  simp

/-- **S2 for (k9) at a composite box**: `k9Gen (g₁ ⊙ g₂) W` is the pasting of `k9Gen g₁ W` and `k9Gen g₂ W`, the box split in front by
`tensorRightComp g₁ g₂ W` and merged behind by `tensorRightComp (g₁ ⊗ U_I) (g₂ ⊗ U_I) W` and the slot lift of `tensorRightComp g₁ g₂ I`.
By `runitNat_comp_inv` and `tensorRight_slot_pasting`. -/
theorem k9Gen_comp {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k9Gen (g₁ ≫ g₂) W).hom =
      (runit X ⊗ₘ 𝟙 W) ◁ (tensorRightComp g₁ g₂ W).inv ≫ (α_ _ _ _).inv ≫
        (k9Gen g₁ W).hom ▷ (g₂ ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (k9Gen g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (tensorRightComp (g₁ ⊗ₘ 𝟙 (unitObj B)) (g₂ ⊗ₘ 𝟙 (unitObj B)) W).hom ▷ (runit Z ⊗ₘ 𝟙 W) ≫
        (tensorFun B).map₂ ((tensorRightComp g₁ g₂ (unitObj B)).hom ×ₘ 𝟙 (𝟙 W)) ▷ (runit Z ⊗ₘ 𝟙 W) := by
  have P := tensorRight_slot_pasting (runit X) (runit Y) (runit Z) g₁ g₂ (g₁ ⊗ₘ 𝟙 (unitObj B))
    (g₂ ⊗ₘ 𝟙 (unitObj B)) (𝟙 (g₁ ≫ g₂)) (tensorRightComp g₁ g₂ (unitObj B)).hom (runitNat g₁).inv
    (runitNat g₂).inv W
  have e0 : (𝟙 (g₁ ≫ g₂) ×ₘ 𝟙 (𝟙 W)) = 𝟙 ((g₁ ≫ g₂) ×ₘ 𝟙 W) := rfl
  rw [e0, PrelaxFunctor.map₂_id] at P
  simp only [whiskerLeft_id, Category.id_comp] at P
  simp only [k9Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [runitNat_comp_inv]
  simpa only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] using P

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (k10) with the factor and the block free: `((U_X ⊗ E) ⊗ U_W) ⊙ ((f ⊗ U_{V'}) ⊗ U_W) ≅ ((f ⊗ U_V) ⊗ U_W) ⊙ ((U_Y ⊗ E) ⊗ U_W)`, the
interchange of the blocks `f` and `E` under `− ⊗ U_W` (`w10 dX dY N = k10Gen dY.ev N dX.dual`). -/
def k10Gen {V V' : B} (E : V ⟶ V') {X Y : B} (f : X ⟶ Y) (W : B) :
    ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ ((f ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W) ≅ ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) :=
  tensorRightComp _ _ W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (blockInterchange f E) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp _ _ W).symm

/-- **S2 for (k10) at a composite box**: `k10Gen E (g₁ ⊙ g₂) W` is the pasting of `k10Gen E g₁ W` and `k10Gen E g₂ W`, the box
`(g₁ ⊙ g₂) ⊗ U_{V'}` split in front (the slot lift of `tensorRightComp g₁ g₂ V'`, then `tensorRightComp (g₁ ⊗ U_{V'}) (g₂ ⊗ U_{V'}) W`) and
the box `(g₁ ⊙ g₂) ⊗ U_V` merged behind. By `blockInterchange_comp_hom` and `tensorRight_slot_pasting`. -/
theorem k10Gen_comp {V V' : B} (E : V ⟶ V') {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k10Gen E (g₁ ≫ g₂) W).hom =
      ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ V').inv ×ₘ 𝟙 (𝟙 W)) ≫
        ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (tensorRightComp (g₁ ⊗ₘ 𝟙 V') (g₂ ⊗ₘ 𝟙 V') W).inv ≫
        (α_ _ _ _).inv ≫ (k10Gen E g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (k10Gen E g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (tensorRightComp (g₁ ⊗ₘ 𝟙 V) (g₂ ⊗ₘ 𝟙 V) W).hom ▷ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) ≫
        (tensorFun B).map₂ ((tensorRightComp g₁ g₂ V).hom ×ₘ 𝟙 (𝟙 W)) ▷ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) := by
  have P := tensorRight_slot_pasting (𝟙 X ⊗ₘ E) (𝟙 Y ⊗ₘ E) (𝟙 Z ⊗ₘ E) (g₁ ⊗ₘ 𝟙 V') (g₂ ⊗ₘ 𝟙 V')
    (g₁ ⊗ₘ 𝟙 V) (g₂ ⊗ₘ 𝟙 V) (tensorRightComp g₁ g₂ V').inv (tensorRightComp g₁ g₂ V).hom
    (blockInterchange g₁ E).hom (blockInterchange g₂ E).hom W
  simp only [k10Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [blockInterchange_comp_hom]
  simpa only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] using P

end Weak

end Cattrace.MonoidalBicategory
