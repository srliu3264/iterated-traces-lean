import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassive
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevClosingUnit
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# The letter brick B1 of the core identity (G1, step (E)): `pext` at a prefix extended by the `S`-closing word

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv; statement frozen, proof by G2 hand cb). `pext Φ C`
(`SortBotLevelsCoevPext`) at the prefix `Φ₁ ⊙ (a_{Y,A₁,A₂} ⊗ U_W) ⊙ ((U_Y ⊗ E) ⊗ U_W) ⊙ (R_Y ⊗ U_W)` in terms of the two-factor front
`pextF₂ C Φ₁` (`SortBotLevelsCoevPeel`): on one side the two front pieces `L•_Y ⊗ U_W` and `(C ⊗ U_Y) ⊗ U_W` pass the three letters one at a
time (`k9Gen`, `k10Gen`, `k11Gen`, as `nestedCoevLHS` does), on the other the letters are read in the slot `U_{A⊗A'} ⊗ (−)` at the carried
block (`Conv`'s `slotToCarriedGen⁻¹`) and merged into the prefix (`tensorLeftComp₃`, `tensorLeftComp`). The letter `R_Y` needs the unit loop
(G3's `UnitLoopWeak`: `runitNat_lunitInv_eq_weak`, `leftTwoUnitor_rightTwoUnitor_loop_weak`, …; the proof imports
`Cattrace.Bicategory.Monoidal.Weak.UnitLoopWeak`). TO BE PROVED.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]


variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Bricks

variable {A A' : B} (C : unitObj B ⟶ A ⊗ A')

/-- **The pass through `h ⊙ k` from the pass through `k`** (`passFront_comp` with `passFront C k` given as a chain `Ψ`, the front
read at `X ⊗ Q` (`frontMerge`) and a slot cell `ψ` under the carried prefix): `h` passes `Ψ`, the front passes `h` (`passFront C h`),
`ψ` is read under `U ⊗ h`, and the two slot letters merge (`tensorLeftComp`). -/
theorem passFront_comp_slot {X₀ X Z Q : B} (h : X₀ ⟶ X ⊗ Q) (k : X ⊗ Q ⟶ Z ⊗ Q)
    {k' : ((A ⊗ A') ⊗ X) ⊗ Q ⟶ ((A ⊗ A') ⊗ Z) ⊗ Q}
    (Ψ : k ≫ (lunitInv Z ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q) ⟶ (lunitInv X ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Q) ≫ k')
    (ψ : assocInv (A ⊗ A') X Q ≫ k' ⟶ (𝟙 (A ⊗ A') ⊗ₘ k) ≫ assocInv (A ⊗ A') Z Q)
    (hk : (passFront C k).hom =
      𝟙 _ ⊗≫ Ψ ⊗≫ (frontMerge C X Q).hom ▷ k' ⊗≫ lunitInv (X ⊗ Q) ◁ ((C ⊗ₘ 𝟙 (X ⊗ Q)) ◁ ψ) ⊗≫ 𝟙 _) :
    (passFront C (h ≫ k)).hom =
      𝟙 _ ⊗≫ h ◁ Ψ ⊗≫ (passFront C h).hom ▷ k' ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ ((𝟙 (A ⊗ A') ⊗ₘ h) ◁ ψ)) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ ((tensorLeftComp (A ⊗ A') h k).hom ▷ assocInv (A ⊗ A') Z Q)) ⊗≫ 𝟙 _ := by
  rw [passFront_comp, hk, passFront_hom C h]
  calc _ = 𝟙 _ ⊗≫ h ◁ Ψ ⊗≫ h ◁ ((frontMerge C X Q).hom ▷ k') ⊗≫
        ((h ≫ lunitInv (X ⊗ Q) ≫ (C ⊗ₘ 𝟙 (X ⊗ Q))) ◁ ψ ≫
          (passCore C h).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ assocInv (A ⊗ A') Z Q)) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ ((tensorLeftComp (A ⊗ A') h k).hom ▷ assocInv (A ⊗ A') Z Q)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ h ◁ Ψ ⊗≫ h ◁ ((frontMerge C X Q).hom ▷ k') ⊗≫
        ((passCore C h).hom ▷ (assocInv (A ⊗ A') X Q ≫ k') ≫
          (lunitInv X₀ ≫ (C ⊗ₘ 𝟙 X₀) ≫ (𝟙 (A ⊗ A') ⊗ₘ h)) ◁ ψ) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ ((tensorLeftComp (A ⊗ A') h k).hom ▷ assocInv (A ⊗ A') Z Q)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end Bricks

section Letters

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (E : A₁ ⊗ A₂ ⟶ unitObj B)

set_option maxHeartbeats 1000000 in
/-- **The front passes the three letters of the `S`-closing word**: `passFront C (a ⊗ U ⊙ (U ⊗ E) ⊗ U ⊙ R ⊗ U)` letter by letter —
per letter `x ⊗ U_W` the naturality of `L•` at `x` in the slot (`k2Gen W x`) and the interchange of `C` with `x` in the slot (`k3Gen C x W`),
then the front read at the block `(Y ⊗ A₁) ⊗ A₂` (`frontMerge`), `a•_{A⊗A',−,W}` past the three slot letters (`k8Gen`) and the slot letters
merged (`tensorLeftComp`). By `passFront_comp_slot` twice and `passFront_tensorRight` at each letter. -/
theorem passFront_closing_letters :
    (passFront C ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom =
      𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom)) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((k2Gen W (assoc Y A₁ A₂)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (k3Gen C (assoc Y A₁ A₂) W).hom) ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ◁ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ◁
          ((k8Gen (A ⊗ A') (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k8Gen (A ⊗ A') (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 (A ⊗ A') ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen (A ⊗ A') (runit Y) W).hom) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((tensorLeftComp (A ⊗ A') ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W) ⊗≫
            (tensorLeftComp (A ⊗ A') (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W)) ⊗≫ 𝟙 _ := by
  -- the letters `R_Y ⊗ U_W` and `(U_Y ⊗ E) ⊗ U_W ⊙ R_Y ⊗ U_W`
  have h23 := passFront_comp_slot C ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W) (𝟙 _ ⊗≫ (k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ 𝟙 _ :
      (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) (k8Gen (A ⊗ A') (runit Y) W).hom (by rw [passFront_tensorRight]; bicategory)
  rw [passFront_tensorRight] at h23
  -- the third letter `a_{Y,A₁,A₂} ⊗ U_W`
  have h123 := passFront_comp_slot C (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) (𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ 𝟙 _ :
      (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 _ ⊗≫ (k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ⊗≫ 𝟙 _ :
      ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ :
      (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) (𝟙 _ ⊗≫ (k8Gen (A ⊗ A') (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ (𝟙 (A ⊗ A') ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen (A ⊗ A') (runit Y) W).hom ⊗≫ (tensorLeftComp (A ⊗ A') ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W ⊗≫ 𝟙 _ :
      assocInv (A ⊗ A') (Y ⊗ (A₁ ⊗ A₂)) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ (𝟙 (A ⊗ A') ⊗ₘ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≫ assocInv (A ⊗ A') Y W) (by rw [h23]; bicategory)
  rw [h123, passFront_tensorRight]
  bicategory

end Letters


section FrontConv

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A')

set_option maxHeartbeats 1000000 in
/-- **`frontConv₂` split into its `L•`-part and its `C`-part**: the two `lunitInvTensor`s (at `(Y, A₁)` under `A₂` and at `(Y ⊗ A₁, A₂)`,
lifted) on the front `L•`, then the two `k6Gen`s (lifted) on the front `C ⊗ U` — the slot `(−) ⊗ U_W` carrying the pasting `frontStep` to the
pasting of the lifts (`tensorRight_map₂_whiskerLeft/Right_weak`, `tensorRight_map₂_associator`). -/
theorem frontConv₂_hom_split :
    (frontConv₂ C (Y := Y) (A₁ := A₁) (A₂ := A₂) (W := W)).hom =
      𝟙 _ ⊗≫ (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) :
          (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  have hraw : (frontConv₂ C (Y := Y) (A₁ := A₁) (A₂ := A₂) (W := W)).hom =
      𝟙 _ ⊗≫ ((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
    simp only [frontConv₂, frontStep, lunitInvTensorLift, rightStrandLift, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.id_comp, Category.comp_id]
    rw [map₂_prod_comp_id, map₂_prod_comp_id, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator,
      tensorRight_map₂_whiskerLeft_weak]
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      whiskerLeft_comp, comp_whiskerRight]
    bicategory
  rw [hraw]
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        (((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ≫ (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ (((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

end FrontConv

section CSide

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (E : A₁ ⊗ A₂ ⟶ unitObj B)

set_option maxHeartbeats 2000000 in
/-- **(C) The slot conversion `σ` is natural along the block `C`**: `C ⊗ U_Y` passing the three slot letters at `I` (`k3Gen`), then `σ⁻¹` at
`A ⊗ A'`, equals `σ⁻¹` at `I`, `C ⊗ U_Y` passing the three closing letters as boxes (`k9Gen`, `k10Gen`, `k11Gen`) and the passed box read in
`pext`'s form (`k6Gen C Y A₁` under `A₂`, `k6Gen C (Y ⊗ A₁) A₂`, both lifted) — the three cubes `rtuLiftCell_cube`, `k16LiftCell_cube`,
`pentLiftCell_cube` at `u = C`, the intermediate `assocNatFirst` lifts cancelling. -/
theorem closing_slot_identity_C :
    (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).inv ⊗≫ 𝟙 _ :
      ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) =
    𝟙 _ ⊗≫ (slotConvCarried (unitObj B) E).inv ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫
        ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫
        ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  have e3 : ∀ {X X' : B} (f : X ⟶ X'), rightStrandLift (blockInterchange C f) W = k3Gen C f W := fun _ => rfl
  have hR : (𝟙 _ ⊗≫ (rtuLiftCell (unitObj B) Y W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ 𝟙 _ :
        (assoc (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (assoc (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (rightStrandLift (assocNatFirst C Y (unitObj B)).symm W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ := by
    have h := rtuLiftCell_cube (u := C) (P := Y) (R' := W)
    rw [e3] at h
    exact h
  have hE : (𝟙 _ ⊗≫ (k16LiftCell (unitObj B) Y E W).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (assocNatFirst C Y (unitObj B)).symm W).hom ⊗≫ (k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (assoc (A ⊗ A') Y (unitObj B) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ :
        (assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ⟶ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (unitObj B) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ⊗≫ (rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ⊗≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k16LiftCell (A ⊗ A') Y E W).hom ⊗≫ 𝟙 _ := by
    have h := k16LiftCell_cube (u := C) (P := Y) (S := A₂) (S' := A₁) (R' := W) (eS := E)
    rw [e3, ← k10Gen_eq_lift] at h
    exact h
  have hP : (𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ⊗≫
        ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (pentLiftCell (A ⊗ A') Y A₁ A₂ W).hom ⊗≫ 𝟙 _ := by
    have h := pentLiftCell_cube (u := C) (P := Y) (S := A₂) (S' := A₁) (R' := W)
    rw [e3, ← k11Gen_eq_lift_first] at h
    exact h
  symm
  simp only [slotConvCarried_inv]
  calc _ = 𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k16LiftCell (unitObj B) Y E W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (rtuLiftCell (unitObj B) Y W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ 𝟙 _ :
            (assoc (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k16LiftCell (unitObj B) Y E W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (assoc (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (rightStrandLift (assocNatFirst C Y (unitObj B)).symm W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ :
            (assoc (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by rw [hR]
    _ = 𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k16LiftCell (unitObj B) Y E W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ ((rightStrandLift (assocNatFirst C Y (unitObj B)).symm W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ≫ (k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (((assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (k3Gen C (runit Y) W).hom ≫ (k16LiftCell (unitObj B) Y E W).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ ((rightStrandLift (assocNatFirst C Y (unitObj B)).symm W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ ((assoc (A ⊗ A') Y (unitObj B) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (rtuLiftCell (A ⊗ A') Y W).hom) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k16LiftCell (unitObj B) Y E W).hom (k3Gen C (runit Y) W).hom, whisker_exchange (k10Gen E (C ⊗ₘ 𝟙 Y) W).hom (rtuLiftCell (A ⊗ A') Y W).hom]
    _ = 𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (((assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (k3Gen C (runit Y) W).hom) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 _ ⊗≫ (k16LiftCell (unitObj B) Y E W).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (assocNatFirst C Y (unitObj B)).symm W).hom ⊗≫ (k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (assoc (A ⊗ A') Y (unitObj B) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ :
            (assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ⟶ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (rtuLiftCell (A ⊗ A') Y W).hom) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (((assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (k3Gen C (runit Y) W).hom) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 _ ⊗≫ (assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ⊗≫ (rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ⊗≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k16LiftCell (A ⊗ A') Y E W).hom ⊗≫ 𝟙 _ :
            (assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ⟶ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (rtuLiftCell (A ⊗ A') Y W).hom) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by rw [hE]
    _ = 𝟙 _ ⊗≫ ((pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ (((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ≫ (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ ((assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫ (((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (pentLiftCell (unitObj B) Y A₁ A₂ W).hom (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)), whisker_exchange (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))]
    _ = 𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ ((assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          (((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ≫ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ ((assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _ := by rw [whisker_exchange (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)))]
    _ = 𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 _ ⊗≫ (pentLiftCell (unitObj B) Y A₁ A₂ W).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (assocNatFirst C Y (A₁ ⊗ A₂)).symm W).hom ⊗≫
            ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W))) ⊗≫
            (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 _ ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (pentLiftCell (A ⊗ A') Y A₁ A₂ W).hom ⊗≫ 𝟙 _ :
            ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (k16LiftCell (A ⊗ A') Y E W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).hom ⊗≫ 𝟙 _ : (assoc (A ⊗ A') Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by rw [hP]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- **(C), solved for `σ`**: `σ` at `I`, then `C ⊗ U_Y` passing the slot letters, equals `C ⊗ U_Y` passing the closing letters as boxes, the
passed box read in `pext`'s form, then `σ` at `A ⊗ A'` (`closing_slot_identity_C` with the two `σ`s moved across). -/
theorem closing_slot_identity_C' :
    (𝟙 _ ⊗≫ (slotConvCarried (unitObj B) E).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) =
    𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).hom ⊗≫ 𝟙 _ := by
  have h := closing_slot_identity_C C E (Y := Y) (W := W)
  calc _ = 𝟙 _ ⊗≫ (slotConvCarried (unitObj B) E).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ ((slotConvCarried (A ⊗ A') E).inv ≫ (slotConvCarried (A ⊗ A') E).hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (slotConvCarried (unitObj B) E).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).inv ⊗≫ 𝟙 _ :
          ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((slotConvCarried (unitObj B) E).hom ≫ (slotConvCarried (unitObj B) E).inv) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).hom ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end CSide

section LSide

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (E : A₁ ⊗ A₂ ⟶ unitObj B)



/-- **The letter `U_Y ⊗ E` on the `L•` side** ((W1) `lunitInvTensor_natural_right`, lifted): `lunitInvTensor Y I` then `k2Gen W (U_Y ⊗ E)` is
`k10Gen E L•_Y W`, `lunitInvTensor Y (A₁ ⊗ A₂)` lifted, and `E` carried through `a•_{I,Y,−}` (lifted). -/
theorem pext_closing_letter_E :
    (𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (lunitInvTensorLift Y (unitObj B) W).hom ⊗≫ (k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ ((lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (k10Gen E (lunitInv Y) W).hom ⊗≫ (lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom ▷ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  have hW := congrArg (fun θ => (tensorRightComp (𝟙 Y ⊗ₘ E) (lunitInv Y ⊗ₘ 𝟙 (unitObj B)) W).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ (A₁ ⊗ A₂))) ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ assocInv (unitObj B) Y (unitObj B)) W).inv ≫
      (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv)
    (lunitInvTensor_natural_right Y E)
  repeat rw [map₂_prod_comp_id] at hW
  repeat rw [tensorRight_map₂_whiskerLeft_weak] at hW
  repeat rw [tensorRight_map₂_whiskerRight_weak] at hW
  repeat rw [tensorRight_map₂_associator] at hW
  repeat rw [tensorRight_map₂_associator_inv] at hW
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id,
    whiskerLeft_hom_inv] at hW
  -- the cells in clean letters (`rfl`), so that the normalizer reads them
  have hk2 : (k2Gen W (𝟙 Y ⊗ₘ E)).hom =
      (tensorRightComp (𝟙 Y ⊗ₘ E) (lunitInv (Y ⊗ (unitObj B))) W).hom ≫
        (tensorFun B).map₂ ((lunitInvNaturalityWeak (𝟙 Y ⊗ₘ E)).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv (Y ⊗ (A₁ ⊗ A₂))) (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) W).inv := rfl
  have hk10 : (k10Gen E (lunitInv Y) W).hom =
      (tensorRightComp (𝟙 Y ⊗ₘ E) (lunitInv Y ⊗ₘ 𝟙 (unitObj B)) W).hom ≫
        (tensorFun B).map₂ ((blockInterchange (lunitInv Y) E).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).inv := rfl
  have hl1 : (lunitInvTensorLift Y (unitObj B) W).hom =
      (tensorFun B).map₂ ((lunitInvTensor Y (unitObj B)).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv (Y ⊗ (unitObj B))) (assocInv (unitObj B) Y (unitObj B)) W).inv := rfl
  have hl2 : (lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom =
      (tensorFun B).map₂ ((lunitInvTensor Y (A₁ ⊗ A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv (Y ⊗ (A₁ ⊗ A₂))) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv := rfl
  rw [hk2, hk10, hl1, hl2]
  refine Eq.trans ?_ (Eq.trans hW ?_) <;> bicategory

/-- **The letter `a_{Y,A₁,A₂}` on the `L•` side, at the block (no strand)**: the naturality of `L•` at `a` after `lunitInvTensor Y (A₁ ⊗ A₂)`
equals the `a`-box move of `L•_Y` through `a` (`k11Gen`'s inner cell), the double conversion of (W2)'s left side, and the `a•`-pentagon
`lunitPentCell` with the counit of `a_{I⊗Y,A₁,A₂}`. From (W2) `lunitInvTensor_tensor_weak` solved for `L•`-nat: its `assocUnit`/`assocInvNat` box
move is the `a•`-mate of `k11Gen`'s (`assocUnit_isModif (lunitInv Y) (𝟙 A₁) (𝟙 A₂)`), the unit and counit of `a_{I⊗Y,A₁,A₂}` cancel by its left
triangle, after whiskering by `a•_{I⊗Y,A₁,A₂}` (`whiskerRight_injective_of_counit`). -/
theorem pext_closing_letter_assoc_core :
    assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom =
      𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ⊗≫ (𝟙 _ ⊗≫ (tensorFun B).map₂ ((lunitInvTensor Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ⊗≫
        (tensorRightComp (lunitInv (Y ⊗ A₁)) (assocInv (unitObj B) Y A₁) A₂).inv ⊗≫
        (lunitInvTensor (Y ⊗ A₁) A₂).hom ▷ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗≫ 𝟙 _ :
      (lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂ ⟶
        lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂)) ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ lunitInv ((Y ⊗ A₁) ⊗ A₂) ◁ (𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
        (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ⊗≫ 𝟙 _ := by
  have h2 := lunitInvTensor_tensor_weak Y A₁ A₂
  have hU := (assocUnit_isModif (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hU
  have hU' : (assocUnit Y A₁ A₂).hom ▷ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) =
      (λ_ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂)).hom ≫ (ρ_ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂)).inv ≫ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ (assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ≫ (α_ _ _ _).hom ≫ assoc Y A₁ A₂ ◁ (assocInvNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫
        (α_ _ _ _).inv := by
    rw [hU]; simp
  -- (K-a-box): the `a•`-box move of `L•_Y` through `a` with the unit of `a_{Y,A₁,A₂}` is the inverse `a`-box move with the unit of `a_{I⊗Y,A₁,A₂}`
  have hKAB : (assocUnit Y A₁ A₂).hom ▷ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ (α_ _ _ _).hom ≫ assoc Y A₁ A₂ ◁ (assocInvNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv ≫
        assoc Y A₁ A₂ ◁ ((tensorIdRight (lunitInv Y) A₁ A₂).hom ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ (assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ≫ (α_ _ _ _).inv ≫
        ((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ≫ (α_ _ _ _).hom := by
    rw [hU']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]
    bicategory
  have hT : (assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
      assoc ((unitObj B) ⊗ Y) A₁ A₂ ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom =
      (λ_ (assoc ((unitObj B) ⊗ Y) A₁ A₂)).hom ≫ (ρ_ (assoc ((unitObj B) ⊗ Y) A₁ A₂)).inv :=
    ((assocEquiv B).app ((unitObj B) ⊗ Y, A₁, A₂)).left_triangle_hom
  apply whiskerRight_injective_of_counit (assocCounit ((unitObj B) ⊗ Y) A₁ A₂)
  symm
  rw [h2]
  calc _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ (((assocUnit Y A₁ A₂).hom ▷ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ (α_ _ _ _).hom ≫ assoc Y A₁ A₂ ◁ (assocInvNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv ≫ assoc Y A₁ A₂ ◁ ((tensorIdRight (lunitInv Y) A₁ A₂).hom ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ⊗≫
          (assoc Y A₁ A₂ ◁ ((lunitInvTensor Y (A₁ ⊗ A₂)).hom ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ ((lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫
          lunitInv ((Y ⊗ A₁) ⊗ A₂) ◁ ((((lunitPentCell Y A₁ A₂).hom ≫ (lunitPentCell Y A₁ A₂).inv) ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ lunitInv ((Y ⊗ A₁) ⊗ A₂) ◁ ((((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ (((λ_ _).hom ≫ (ρ_ _).inv ≫ ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ (assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ≫ (α_ _ _ _).inv ≫ ((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ≫ (α_ _ _ _).hom) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ⊗≫
          (assoc Y A₁ A₂ ◁ ((lunitInvTensor Y (A₁ ⊗ A₂)).hom ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ ((lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫
          lunitInv ((Y ⊗ A₁) ⊗ A₂) ◁ (((𝟙 _) ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ lunitInv ((Y ⊗ A₁) ⊗ A₂) ◁ ((((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ 𝟙 _ := by
        rw [hKAB, Iso.hom_inv_id]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ ((assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂)) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
          (((((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ≫ assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom : ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶ lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ▷ (assocInv ((unitObj B) ⊗ Y) A₁ A₂ ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂) ≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ ((assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂)) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
          (((((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ≫ (((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ≫ assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom : ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶ lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ▷ 𝟙 _) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ≫ assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom : ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶ lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ ((assocUnit ((unitObj B) ⊗ Y) A₁ A₂).hom ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom)) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ ((((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ≫ assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom : ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶ lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ▷ 𝟙 _) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ◁ ((λ_ (assoc ((unitObj B) ⊗ Y) A₁ A₂)).hom ≫ (ρ_ (assoc ((unitObj B) ⊗ Y) A₁ A₂)).inv)) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ ((((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom) ≫ assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom : ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶ lunitInv ((Y ⊗ A₁) ⊗ A₂) ≫ (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ▷ 𝟙 _) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ 𝟙 _ := by
        rw [hT]
    _ = 𝟙 _ ⊗≫ (((assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ≫ ((assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).hom ≫ assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).hom)) ≫ assoc Y A₁ A₂ ◁ (lunitInvTensor Y (A₁ ⊗ A₂)).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ▷ assocInv (unitObj B) Y (A₁ ⊗ A₂) ≫ (α_ _ _ _).hom) ▷ assocInv ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
        bicategory

/-- **The letter `a_{Y,A₁,A₂}` on the `L•` side** ((W2) `lunitInvTensor_tensor_weak`, lifted): `lunitInvTensor Y (A₁ ⊗ A₂)` then
`k2Gen W a` is `k11Gen A₁ A₂ L•_Y W`, the two `lunitInvTensor`s of `frontConv₂` (lifted) and the `a•`-pentagon `lunitPentCell` (lifted). -/
theorem pext_closing_letter_assoc :
    (𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((lunitInv Y ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ⊗≫ (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp₃ (assocInv (unitObj B) (Y ⊗ A₁) A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) (assoc ((unitObj B) ⊗ Y) A₁ A₂) W).hom ≫
      (tensorFun B).map₂ ((𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
        (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv) : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  have h0 := pext_closing_letter_assoc_core (Y := Y) (A₁ := A₁) (A₂ := A₂)
  have hW := congrArg (fun θ => (tensorRightComp (assoc Y A₁ A₂) (lunitInv Y ⊗ₘ 𝟙 (A₁ ⊗ A₂)) W).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv ≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv) h0
  have hk11 : (k11Gen A₁ A₂ (lunitInv Y) W).hom =
      (tensorRightComp (assoc Y A₁ A₂) (lunitInv Y ⊗ₘ 𝟙 (A₁ ⊗ A₂)) W).hom ≫ (tensorFun B).map₂ ((assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (assoc ((unitObj B) ⊗ Y) A₁ A₂) W).inv := rfl
  have hk2 : (k2Gen W (assoc Y A₁ A₂)).hom =
      (tensorRightComp (assoc Y A₁ A₂) (lunitInv (Y ⊗ (A₁ ⊗ A₂))) W).hom ≫ (tensorFun B).map₂ ((lunitInvNaturalityWeak (assoc Y A₁ A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) W).inv := rfl
  have hl1 : (lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom =
      (tensorFun B).map₂ ((lunitInvTensor Y (A₁ ⊗ A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (lunitInv (Y ⊗ (A₁ ⊗ A₂))) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv := rfl
  have hl2 : (lunitInvTensorLift Y A₁ A₂).hom =
      (tensorFun B).map₂ ((lunitInvTensor Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ≫ (tensorRightComp (lunitInv (Y ⊗ A₁)) (assocInv (unitObj B) Y A₁) A₂).inv := rfl
  have hl3 : (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom =
      (tensorFun B).map₂ ((lunitInvTensor (Y ⊗ A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (assocInv (unitObj B) (Y ⊗ A₁) A₂) W).inv := rfl
  rw [hk11, hk2, hl1, hl2, hl3]
  generalize hπ : (𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
        (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) = π at hW ⊢
  generalize hk : (assoc Y A₁ A₂ ◁ (tensorIdRight (lunitInv Y) A₁ A₂).inv ≫ (assocNat (lunitInv Y) (𝟙 A₁) (𝟙 A₂)).inv) = κ at hW ⊢
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc] at hW
  repeat rw [map₂_prod_comp_id] at hW
  repeat rw [tensorRight_map₂_whiskerLeft_weak] at hW
  repeat rw [tensorRight_map₂_whiskerRight_weak] at hW
  repeat rw [tensorRight_map₂_associator] at hW
  repeat rw [tensorRight_map₂_associator_inv] at hW
  repeat rw [map₂_prod_comp_id] at hW
  repeat rw [tensorRight_map₂_whiskerRight_weak] at hW
  repeat rw [tensorRight_map₂_associator] at hW
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id,
    whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv,
    hom_inv_whiskerRight_assoc,
    whiskerLeft_comp, comp_whiskerRight] at hW
  simp only [whisker_assoc, Category.assoc] at hW
  simp only [Iso.inv_hom_id_assoc] at hW
  simp only [← whiskerLeft_comp,
    hom_inv_whiskerRight_assoc] at hW
  rw [map₂_prod_comp_id]
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  refine Eq.trans ?_ (Eq.trans hW ?_) <;> bicategory


/-- **(L) The front `L•_Y ⊗ U_W` passing the three letters**: in the slot (`k2Gen`, the naturality of `L•` at each letter) equals as a box
(`k9Gen`, `k10Gen`, `k11Gen` at `L•_Y`), the passed box read in `pext`'s form (the two `lunitInvTensor`s, lifted) and the letters converted at
the carried block `I ⊗ Y` (`σ` at `I`): the unit loop for `R_Y` (G3's `UnitLoopWeak`), (W1) `lunitInvTensor_natural_right` for `U_Y ⊗ E`, (W2) for
`a_{Y,A₁,A₂}`, each lifted into `(−) ⊗ U_W`, and the `a•`-forms of the slot cells converted to `σ`'s. -/
theorem closing_slot_identity_L :
    (𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k2Gen W (runit Y)).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) =
    𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
      (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (unitObj B) E).hom ⊗≫ 𝟙 _ := by
  rw [pext_closing_letter_R]
  calc _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((lunitInvTensorLift Y (unitObj B) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (lunitInv (Y ⊗ (unitObj B)) ⊗ₘ 𝟙 W)) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫ (k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((lunitInvTensorLift Y (unitObj B) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (k2Gen W (𝟙 Y ⊗ₘ E)).hom (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (lunitInvTensorLift Y (unitObj B) W).hom ⊗≫ (k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ ((lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((𝟙 _ ⊗≫ (k10Gen E (lunitInv Y) W).hom ⊗≫ (lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom ▷ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ ((lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ⟶ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [pext_closing_letter_E]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫
            (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((k2Gen W (assoc Y A₁ A₂)).hom ▷ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ≫
            ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (k2Gen W (assoc Y A₁ A₂)).hom (𝟙 _ ⊗≫ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W))]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          (𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (lunitInvTensorLift Y (A₁ ⊗ A₂) W).hom ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((lunitInv Y ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          (𝟙 _ ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ⊗≫ (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp₃ (assocInv (unitObj B) (Y ⊗ A₁) A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) (assoc ((unitObj B) ⊗ Y) A₁ A₂) W).hom ≫
      (tensorFun B).map₂ ((𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
        (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv) : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((lunitInv Y ⊗ₘ 𝟙 (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ (((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [pext_closing_letter_assoc]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (((tensorRightComp₃ (assocInv (unitObj B) (Y ⊗ A₁) A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) (assoc ((unitObj B) ⊗ Y) A₁ A₂) W).hom ≫
      (tensorFun B).map₂ ((𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
        (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv) : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [slotConvCarried_unit_eq]

end LSide

section Slot

variable {Bx Y A₁ A₂ W : B} (E : A₁ ⊗ A₂ ⟶ unitObj B)

/-- `slotToCarriedGen` read backwards, in the cells of `SortBotLevelsBoxesLiftCubes`: the triangle `rtuLiftCell⁻¹`, `k16LiftCell⁻¹` and the
pentagonator `pentLiftCell⁻¹` in the slot (the slot conversion `σ` at the carried block), then `a•_{Bx,−,W}` past the three slot letters
(`k8Gen`). -/
theorem slotToCarriedGen_inv_eq :
    (slotToCarriedGen (Bx := Bx) (R' := W) E).inv =
      𝟙 _ ⊗≫
        assocInv Bx ((Y ⊗ A₁) ⊗ A₂) W ◁
          (𝟙 _ ⊗≫
            (assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              (((𝟙 (Bx ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell Bx Y W).inv))) ⊗≫
            (assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              ((k16LiftCell Bx Y E W).inv ▷ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫
            (pentLiftCell Bx Y A₁ A₂ W).inv ▷ (((𝟙 Bx ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫
              ((𝟙 (Bx ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit (Bx ⊗ Y) ⊗ₘ 𝟙 W) ⟶
            ((𝟙 Bx ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (k8Gen Bx (assoc Y A₁ A₂) W).hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 Bx ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k8Gen Bx (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 Bx ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 Bx ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen Bx (runit Y) W).hom) ⊗≫ 𝟙 _ := by
  simp only [slotToCarriedGen, rtuLiftCell, k16LiftCell, pentLiftCell, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end Slot

section SlotIdentity

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (E : A₁ ⊗ A₂ ⟶ unitObj B)

/-- **(S) The slot identity**: the two fronts `L•_Y ⊗ U_W`, `(C ⊗ U_Y) ⊗ U_W` passing the three letters in the slot (`k2Gen`, `k3Gen`) and
read at the block `(Y ⊗ A₁) ⊗ A₂` (`frontMerge`) equal the two fronts passing the letters as boxes (`k9Gen`, `k10Gen`, `k11Gen` at `L•_Y`,
then at `C ⊗ U_Y`), the passed front converted (`frontConv₂`, `frontMerge`), and the letters converted at the carried block in the slot
(`σ`: `rtuLiftCell⁻¹`, `k16LiftCell⁻¹`, `pentLiftCell⁻¹`). -/
theorem closing_slot_identity :
    (𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom)) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((k2Gen W (assoc Y A₁ A₂)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (k3Gen C (assoc Y A₁ A₂) W).hom) ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ≫ (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) =
    𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
        (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom)) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (frontConv₂ C).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ◁ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ◁ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ◁
          (𝟙 _ ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).inv))) ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              ((k16LiftCell (A ⊗ A') Y E W).inv ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫
            (pentLiftCell (A ⊗ A') Y A₁ A₂ W).inv ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _ := by
  -- (i) the slot passes of `C ⊗ U_Y` after those of `L•_Y`
  calc _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (lunitInv (Y ⊗ (unitObj B)) ⊗ₘ 𝟙 W)) ◁ (k3Gen C (runit Y) W).hom ≫ (k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (unitObj B))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫ ((lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (k3Gen C (runit Y) W).hom) ⊗≫
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (k2Gen W (𝟙 Y ⊗ₘ E)).hom (k3Gen C (runit Y) W).hom]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
          (((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
          ((k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫ ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (k2Gen W (assoc Y A₁ A₂)).hom (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom ⊗≫ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))]
  -- (ii) the `L•` side (L) and the `C` side (C')
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k2Gen W (runit Y)).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k2Gen W (assoc Y A₁ A₂)).hom ▷ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (lunitInv Y) W).hom) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
      (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (unitObj B) E).hom ⊗≫ 𝟙 _ :
          (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [closing_slot_identity_L]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (slotConvCarried (unitObj B) E).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((k3Gen C (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (k3Gen C (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).hom ⊗≫ 𝟙 _ :
      ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [closing_slot_identity_C']
  -- (iii) the front conversion past the `C` passes, `frontConv₂` reassembled, `σ` past `frontMerge`
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫ ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ (𝟙 _ ⊗≫ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).hom) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ≫ (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ (((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ ((𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (slotConvCarried (A ⊗ A') E).hom) ⊗≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) (𝟙 _ ⊗≫ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))]
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 _ ⊗≫ (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)) ◁ (slotConvCarried (A ⊗ A') E).hom ≫ (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫ (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
          (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ ((assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom ⊗≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 _ ⊗≫ (((tensorFun B).map₂ ((lunitInvTensorLift Y A₁ A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) W).inv ≫
      (lunitInvTensorLift (Y ⊗ A₁) A₂ W).hom ▷ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift (rightStrandLift (k6Gen C Y A₁) A₂) W).hom ⊗≫ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ : (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ≫ (lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ≫ (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ◁ (slotConvCarried (A ⊗ A') E).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom (slotConvCarried (A ⊗ A') E).hom]
    _ = _ := by
        rw [← frontConv₂_hom_split]
        simp only [slotConvCarried, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

end SlotIdentity

section Closing

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (E : A₁ ⊗ A₂ ⟶ unitObj B) (Φ₁ : unitObj B ⟶ ((Y ⊗ A₁) ⊗ A₂) ⊗ W)

/-- **(B1) `pext` at a prefix extended by the `S`-closing word.** The two front pieces pass `R_Y`, `U_Y ⊗ E`, `a_Y` one at a time (`k9Gen`,
`k10Gen`, `k11Gen` at `L•_Y`, then at `C ⊗ U_Y`), the passed front is read in `pext`'s form at `(Y ⊗ A₁) ⊗ A₂` (`frontConv₂`), `pext` at the
shorter prefix, and the closing word is read back in the slot at the carried block (`slotToCarriedGen⁻¹`) and merged into the prefix
(`tensorLeftComp₃`, `tensorLeftComp`). -/
theorem pext_closing :
    pext (Φ₁ ≫ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) C =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso Φ₁ (whiskerLeftIso (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (whiskerLeftIso ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)
          (whiskerRightIso (k9Gen (lunitInv Y) W) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)))) ≪⊗≫
        whiskerLeftIso Φ₁ (whiskerLeftIso (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)
          (whiskerRightIso (k10Gen E (lunitInv Y) W) ((runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)))) ≪⊗≫
        whiskerLeftIso Φ₁ (whiskerRightIso (k11Gen A₁ A₂ (lunitInv Y) W)
          (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ≪⊗≫
        whiskerLeftIso Φ₁ (whiskerLeftIso (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) (whiskerLeftIso (assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)
          (whiskerLeftIso ((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) (k9Gen (C ⊗ₘ 𝟙 Y) W)))) ≪⊗≫
        whiskerLeftIso Φ₁ (whiskerLeftIso (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) (whiskerLeftIso (assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)
          (whiskerRightIso (k10Gen E (C ⊗ₘ 𝟙 Y) W) (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)))) ≪⊗≫
        whiskerLeftIso Φ₁ (whiskerLeftIso (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)
          (whiskerRightIso (k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W)
            (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)))) ≪⊗≫
        whiskerRightIso (pextF₂ C Φ₁)
          ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (C ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso (𝟙 (A ⊗ A') ⊗ₘ Φ₁)
          (slotToCarriedGen (Bx := A ⊗ A') (R' := W) E).symm)) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (C ⊗ₘ 𝟙 (unitObj B))
          (whiskerRightIso
            (whiskerLeftIso (𝟙 (A ⊗ A') ⊗ₘ Φ₁)
              (tensorLeftComp₃ (A ⊗ A') (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)) ≪≫
              tensorLeftComp (A ⊗ A') Φ₁ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)))
            (assocInv (A ⊗ A') Y W))) ≪⊗≫
        Iso.refl _ := by
  apply Iso.ext
  rw [pext_hom_eq_passFront, passFront_comp, passFront_closing_letters]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, pextF₂,
    tensorLeftComp₃, slotToCarriedGen_inv_eq, Category.id_comp, Category.comp_id]
  rw [pext_hom_eq_passFront, passFront_hom]
  calc _ = 𝟙 _ ⊗≫ Φ₁ ◁ (𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom)) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((k2Gen W (assoc Y A₁ A₂)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (k3Gen C (assoc Y A₁ A₂) W).hom) ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ≫ (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((Φ₁ ≫ lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ≫ (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W))) ◁ (𝟙 _ ⊗≫ (k8Gen (A ⊗ A') (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k8Gen (A ⊗ A') (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 (A ⊗ A') ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen (A ⊗ A') (runit Y) W).hom) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((tensorLeftComp (A ⊗ A') ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W) ⊗≫
            (tensorLeftComp (A ⊗ A') (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W ⊗≫ 𝟙 _ :
              assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ (𝟙 (A ⊗ A') ⊗ₘ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≫ assocInv (A ⊗ A') Y W) ≫
            (passCore C Φ₁).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≫ assocInv (A ⊗ A') Y W)) ⊗≫
          lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (A ⊗ A') Φ₁ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Φ₁ ◁ (𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k2Gen W (runit Y)).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁ (k3Gen C (runit Y) W).hom)) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((k2Gen W (𝟙 Y ⊗ₘ E)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (A₁ ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ (k3Gen C (𝟙 Y ⊗ₘ E) W).hom) ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((k2Gen W (assoc Y A₁ A₂)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ (A₁ ⊗ A₂))) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ◁ (k3Gen C (assoc Y A₁ A₂) W).hom) ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ≫ (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((passCore C Φ₁).hom ▷ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫
            (lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ₁)) ◁ (𝟙 _ ⊗≫ (k8Gen (A ⊗ A') (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k8Gen (A ⊗ A') (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 (A ⊗ A') ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen (A ⊗ A') (runit Y) W).hom) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((tensorLeftComp (A ⊗ A') ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W) ⊗≫
            (tensorLeftComp (A ⊗ A') (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W ⊗≫ 𝟙 _ :
              assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ (𝟙 (A ⊗ A') ⊗ₘ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≫ assocInv (A ⊗ A') Y W)) ⊗≫
          lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (A ⊗ A') Φ₁ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Φ₁ ◁ (𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
        (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom)) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (frontConv₂ C).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ◁ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ◁ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ◁
          (𝟙 _ ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).inv))) ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              ((k16LiftCell (A ⊗ A') Y E W).inv ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫
            (pentLiftCell (A ⊗ A') Y A₁ A₂ W).inv ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _) ⊗≫
          ((passCore C Φ₁).hom ▷ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≫
            (lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ₁)) ◁ (𝟙 _ ⊗≫ (k8Gen (A ⊗ A') (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k8Gen (A ⊗ A') (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 (A ⊗ A') ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen (A ⊗ A') (runit Y) W).hom) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((tensorLeftComp (A ⊗ A') ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W) ⊗≫
            (tensorLeftComp (A ⊗ A') (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W ⊗≫ 𝟙 _ :
              assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ (𝟙 (A ⊗ A') ⊗ₘ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≫ assocInv (A ⊗ A') Y W)) ⊗≫
          lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (A ⊗ A') Φ₁ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W)) ⊗≫ 𝟙 _ := by
        rw [closing_slot_identity]
    _ = 𝟙 _ ⊗≫ Φ₁ ◁ (𝟙 _ ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((k9Gen (lunitInv Y) W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
        (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (lunitInv Y) W).hom ▷ ((runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W))) ⊗≫
        (k11Gen A₁ A₂ (lunitInv Y) W).hom ▷ (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ (((𝟙 (unitObj B ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (k9Gen (C ⊗ₘ 𝟙 Y) W).hom)) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc (unitObj B ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁ ((k10Gen E (C ⊗ₘ 𝟙 Y) W).hom ▷ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((k11Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ▷ (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫
        (frontConv₂ C).hom ▷ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        (frontMerge C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
𝟙 _ :
            (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⟶ lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W) ≫ (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
          ((passCore C Φ₁).hom ▷ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W)) ≫
            (lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ₁)) ◁ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ◁ (𝟙 _ ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).inv))) ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              ((k16LiftCell (A ⊗ A') Y E W).inv ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫
            (pentLiftCell (A ⊗ A') Y A₁ A₂ W).inv ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫
          (lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ₁)) ◁ (𝟙 _ ⊗≫ (k8Gen (A ⊗ A') (assoc Y A₁ A₂) W).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k8Gen (A ⊗ A') (𝟙 Y ⊗ₘ E) W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((𝟙 (A ⊗ A') ⊗ₘ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (k8Gen (A ⊗ A') (runit Y) W).hom) ⊗≫
            (𝟙 (A ⊗ A') ⊗ₘ (assoc Y A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((tensorLeftComp (A ⊗ A') ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W) ⊗≫
            (tensorLeftComp (A ⊗ A') (assoc Y A₁ A₂ ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W ⊗≫ 𝟙 _ :
              assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ⟶ (𝟙 (A ⊗ A') ⊗ₘ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≫ assocInv (A ⊗ A') Y W) ⊗≫
          lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (A ⊗ A') Φ₁ ((assoc Y A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).hom ▷ assocInv (A ⊗ A') Y W)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (passCore C Φ₁).hom (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ◁ (𝟙 _ ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              (((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (rtuLiftCell (A ⊗ A') Y W).inv))) ⊗≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁ (((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ ((assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ◁
              ((k16LiftCell (A ⊗ A') Y E W).inv ▷ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ⊗≫
            (pentLiftCell (A ⊗ A') Y A₁ A₂ W).inv ▷ (((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((A ⊗ A') ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((A ⊗ A') ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (A ⊗ A') ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))]
        bicategory
    _ = _ := by bicategory

end Closing

end Cattrace.MonoidalBicategory
