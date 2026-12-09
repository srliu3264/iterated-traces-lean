import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes

/-!
# The Boxes identity (H-C), part 6.1a: the slot conversion is natural in the carried block — stage 1a

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). (C1) `convSlotGen_cube_cells`: `convSlotGen eS Bx R'` in cells, then
the letter `u : Bx ⟶ Bx'` passing its target word, equals `u` passing the source word, then the conversion at `Bx'` in cells — the cubes of
`SortBotLevelsBoxesConvCubes` pasted, the passes moved left through the conversion one cell at a time (exchanges of cells on disjoint
factors). This file is stage 1a of 9: the triangle cube.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')
variable (P S S' R' : B) (eS : S' ⊗ S ⟶ unitObj B)

set_option maxHeartbeats 3200000 in
/-- Stage 1a of `convSlotGen_cube_cells`: the triangle cube. -/
theorem convSlotGen_cube_stage1a :
    𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) =
    𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange u (runit P)) R').hom))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (assocNatFirst u P (unitObj B)).symm R').hom ▷ (((𝟙 Bx' ⊗ₘ runit P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx' P R').hom))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
  have hRTU : 𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ (rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ (k9Gen (u ⊗ₘ 𝟙 P) R').hom ⊗≫ 𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) =
      𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ (assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange u (runit P)) R').hom) ⊗≫ (rightStrandLift (assocNatFirst u P (unitObj B)).symm R').hom ▷ (((𝟙 Bx' ⊗ₘ runit P) ⊗ₘ 𝟙 R')) ⊗≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx' P R').hom) ⊗≫ 𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
    refine Eq.trans ?_ (Eq.trans (rtuLiftCell_cube (u := u) (P := P) (R' := R')) ?_) <;> bicategory
  calc _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      ((assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom)) ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ≫ (assocInv Bx (P ⊗ S') (S ⊗ R') ≫ (((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx ⊗ P) ⊗ S') S R'))) ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom)))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      ((assocInv Bx (P ⊗ S') (S ⊗ R') ≫ ((assocInv (Bx ⊗ (P ⊗ S')) S R' ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')))) ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom))) ≫ (assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom)) ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      ((assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom))) ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ≫ (assocInv Bx (P ⊗ S') (S ⊗ R') ≫ assocInv (Bx ⊗ (P ⊗ S')) S R' ≫ (𝟙 _)) ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      ((assocInv Bx (P ⊗ S') (S ⊗ R') ≫ assocInv (Bx ⊗ (P ⊗ S')) S R' ≫ (((assoc Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R')))) ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom)))) ≫ (assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom))) ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (((pentShiftLeft Bx (P ⊗ S') S R').hom) ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((runit (Bx ⊗ P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ≫ ((assocInv Bx (P ⊗ S') (S ⊗ R') ≫ assocInv (Bx ⊗ (P ⊗ S')) S R' ≫ (assoc Bx (P ⊗ S') S ⊗ₘ 𝟙 R'))) ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom)))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      ((((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ assocInv Bx ((P ⊗ S') ⊗ S) R')) ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (u ⊗ₘ 𝟙 P) R').hom))))) ≫ ((pentShiftLeft Bx (P ⊗ S') S R').hom) ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ (rtuLiftCell Bx P R').hom ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ (k9Gen (u ⊗ₘ 𝟙 P) R').hom ⊗≫ 𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          bicategory
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ (assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange u (runit P)) R').hom) ⊗≫ (rightStrandLift (assocNatFirst u P (unitObj B)).symm R').hom ▷ (((𝟙 Bx' ⊗ₘ runit P) ⊗ₘ 𝟙 R')) ⊗≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx' P R').hom) ⊗≫ 𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          rw [hRTU]
    _ = 𝟙 ((𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((slotCloseSplitGen (Bx := Bx) (R' := R') eS).hom ▷ (assocInv Bx P R' ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (runit P) R').inv ▷ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁ ((k8Gen Bx (𝟙 P ⊗ₘ eS) R').inv ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ ((k8Gen Bx (assoc P S' S) R').inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((pentLiftCell Bx P S' S R').hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k16LiftCell Bx P eS R').hom ▷ (((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange u (runit P)) R').hom))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (assocNatFirst u P (unitObj B)).symm R').hom ▷ (((𝟙 Bx' ⊗ₘ runit P) ⊗ₘ 𝟙 R')))))))) ⊗≫
      (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ◁ (assocInv Bx ((P ⊗ S') ⊗ S) R' ◁ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((rtuLiftCell Bx' P R').hom))))))) ⊗≫
      (pentShiftLeft Bx (P ⊗ S') S R').hom ▷ ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ (assocInv (Bx ⊗ (P ⊗ S')) S R' ◁ ((auLiftCell Bx (P ⊗ S') S R').hom ▷ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((k6Gen (assocInv Bx P S') S R').hom ▷ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (u ⊗ₘ 𝟙 P) R').hom ▷ ((runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (assocInv ((Bx ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (u ⊗ₘ 𝟙 P) R').hom ▷ ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv Bx (P ⊗ S') (S ⊗ R') ◁ ((rightStrandLift (k6Gen u P S') (S ⊗ R')).hom ▷ (assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) ⊗≫
      (k6Gen u (P ⊗ S') (S ⊗ R')).hom ▷ ((assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (S ⊗ R'))) ≫ assocInv Bx' (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx' P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx' ⊗ P) ⊗ S') S R' ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
          bicategory

end Cattrace.MonoidalBicategory
