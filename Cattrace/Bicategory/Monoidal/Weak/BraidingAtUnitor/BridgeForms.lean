import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a

/-!
# The bridge between the braiding at `R_X` and at `L_Z`: its form, and the true cells satisfy it (region (BR))

DAG node `lem_braiding_naturality_unitor_bridge_weak` (the bridge of the weak unit leaves of the braiding; customer: G4's direct route for the
weak big square), part `Weak/BraidingAtUnitor/BridgeForms`: G3 hand KT, 2026-12-02. The statements are the agent's; no source states them.

`μ•_{X,Z} = middleTwoUnitorMirror X Z : U_X ⊗ L_Z ≅ a•_{X,I,Z} ⊙ (R_X ⊗ U_Z)` is a 2-cell between 1-cells `X ⊗ (I ⊗ Z) → X ⊗ Z`. The braiding
`b_{−,W}` is natural at it (`braidNat_conj_id_weak`), its cell at the composite `a•_{X,I,Z} ⊙ (R_X ⊗ U_Z)` is the pasting of its cells at the
two factors (`braidNat_comp_id_weak`), and its cells at `R_X ⊗ U_Z` and at `U_X ⊗ L_Z` are opened by the hexagon modification `Ŝ`
(`braidNat_tensor_fst_right`, `braidNat_tensor_fst_left`) into `b_{(R_X,U_W)}` under `− ⊗ U_Z` and `b_{(L_Z,U_W)}` under `U_X ⊗ −`. The resulting
equation, with the two cells of `b` at the unitors as PARAMETERS `n`, `m`, is the relation `UnitBridge X Z W n m`; `unitBridge_braidNat`
says that the true cells satisfy it. The split chains of the two unit leaves satisfy it too (region (BS), `BridgeSplit`), and at `X = I`
(resp. `Z = I`) the relation determines `m` (resp. `n`) (`BridgeUnique`): that is the bridge.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The right side of `braidNat_tensor_fst_right f W Y` with the cell of `b` at `(f, U_Y)` a PARAMETER `n`: `Ŝ_{X',W,Y}`, the square of `a` at
`(f, U_W, U_Y)`, `f ⊗ b_{(U_W,U_Y)}`, the square of `a•` at `(f, U_Y, U_W)`, `n ⊗ U_W`, the square of `a` at `(U_Y, f, U_W)`, `Ŝ_{X,W,Y}⁻¹`. -/
def braidNatFstRightForm {X X' : B} (f : X ⟶ X') (W Y : B) (n : (f ⊗ₘ 𝟙 Y) ≫ braid X' Y ≅ braid X Y ≫ (𝟙 Y ⊗ₘ f)) :
    ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ braid (X' ⊗ W) Y ⟶ braid (X ⊗ W) Y ≫ (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)) :=
  𝟙 (((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ braid (X' ⊗ W) Y) ⊗≫
    ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ◁ (hexSVar₁ X' W Y).hom ⊗≫
    (assocNat f (𝟙 W) (𝟙 Y)).hom ▷
      ((𝟙 X' ⊗ₘ braid W Y) ≫ assocInv X' Y W ≫ (braid X' Y ⊗ₘ 𝟙 W) ≫ assoc Y X' W) ⊗≫
    assoc X W Y ◁ ((whiskerNatLeft f (braidNat (𝟙 W) (𝟙 Y))).hom ▷
      (assocInv X' Y W ≫ (braid X' Y ⊗ₘ 𝟙 W) ≫ assoc Y X' W)) ⊗≫
    assoc X W Y ◁ (𝟙 X ⊗ₘ braid W Y) ◁ ((assocInvNat f (𝟙 Y) (𝟙 W)).hom ▷
      ((braid X' Y ⊗ₘ 𝟙 W) ≫ assoc Y X' W)) ⊗≫
    assoc X W Y ◁ (𝟙 X ⊗ₘ braid W Y) ◁ assocInv X Y W ◁
      ((whiskerNatRight n (𝟙 W)).hom ▷ assoc Y X' W) ⊗≫
    assoc X W Y ◁ (𝟙 X ⊗ₘ braid W Y) ◁ assocInv X Y W ◁ (braid X Y ⊗ₘ 𝟙 W) ◁
      (assocNat (𝟙 Y) f (𝟙 W)).hom ⊗≫
    (hexSVar₁ X W Y).inv ▷ (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)) ⊗≫
    𝟙 (braid (X ⊗ W) Y ≫ (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)))

/-- The right side of `braidNat_tensor_fst_left f W Y` with the cell of `b` at `(f, U_Y)` a PARAMETER `m`: `Ŝ_{W,X',Y}`, the square of `a` at
`(U_W, f, U_Y)`, `U_W ⊗ m`, the square of `a•` at `(U_W, U_Y, f)`, `b_{(U_W,U_Y)} ⊗ f`, the square of `a` at `(U_Y, U_W, f)`, `Ŝ_{W,X,Y}⁻¹`. -/
def braidNatFstLeftForm {X X' : B} (f : X ⟶ X') (W Y : B) (m : (f ⊗ₘ 𝟙 Y) ≫ braid X' Y ≅ braid X Y ≫ (𝟙 Y ⊗ₘ f)) :
    ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ braid (W ⊗ X') Y ⟶ braid (W ⊗ X) Y ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)) :=
  𝟙 (((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ braid (W ⊗ X') Y) ⊗≫
    ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y) ◁ (hexSVar₁ W X' Y).hom ⊗≫
    (assocNat (𝟙 W) f (𝟙 Y)).hom ▷
      ((𝟙 W ⊗ₘ braid X' Y) ≫ assocInv W Y X' ≫ (braid W Y ⊗ₘ 𝟙 X') ≫ assoc Y W X') ⊗≫
    assoc W X Y ◁ ((whiskerNatLeft (𝟙 W) m).hom ▷
      (assocInv W Y X' ≫ (braid W Y ⊗ₘ 𝟙 X') ≫ assoc Y W X')) ⊗≫
    assoc W X Y ◁ (𝟙 W ⊗ₘ braid X Y) ◁ ((assocInvNat (𝟙 W) (𝟙 Y) f).hom ▷
      ((braid W Y ⊗ₘ 𝟙 X') ≫ assoc Y W X')) ⊗≫
    assoc W X Y ◁ (𝟙 W ⊗ₘ braid X Y) ◁ assocInv W Y X ◁
      ((whiskerNatRight (braidNat (𝟙 W) (𝟙 Y)) f).hom ▷ assoc Y W X') ⊗≫
    assoc W X Y ◁ (𝟙 W ⊗ₘ braid X Y) ◁ assocInv W Y X ◁ (braid W Y ⊗ₘ 𝟙 X) ◁
      (assocNat (𝟙 Y) (𝟙 W) f).hom ⊗≫
    (hexSVar₁ W X Y).inv ▷ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)) ⊗≫
    𝟙 (braid (W ⊗ X) Y ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)))

/-- **The bridge**, as a relation between a candidate `n` for `b_{(R_X,U_W)}` and a candidate `m` for `b_{(L_Z,U_W)}`: the two readings of `b` at
`(a•_{X,I,Z} ⊙ (R_X ⊗ U_Z), U_W)` — as a composite (the cell of `b` at `a•_{X,I,Z}`, then `n` under `− ⊗ U_Z` through the hexagons,
`braidNatFstRightForm`) and through `μ•_{X,Z}` (`m` under `U_X ⊗ −` through the hexagons, `braidNatFstLeftForm`). -/
def UnitBridge (X Z W : B)
    (n : (runit X ⊗ₘ 𝟙 W) ≫ braid X W ≅ braid (X ⊗ unitObj B) W ≫ (𝟙 W ⊗ₘ runit X))
    (m : (lunit Z ⊗ₘ 𝟙 W) ≫ braid Z W ≅ braid (unitObj B ⊗ Z) W ≫ (𝟙 W ⊗ₘ lunit Z)) : Prop :=
  (tensorRightComp (assocInv X (unitObj B) Z) (runit X ⊗ₘ 𝟙 Z) W).inv ▷ braid (X ⊗ Z) W ≫
      (α_ _ _ _).hom ≫ (assocInv X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ braidNatFstRightForm (runit X) Z W n ≫ (α_ _ _ _).inv ≫
      (braidNat (assocInv X (unitObj B) Z) (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ (runit X ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
      braid (X ⊗ (unitObj B ⊗ Z)) W ◁ (tensorLeftComp W (assocInv X (unitObj B) Z) (runit X ⊗ₘ 𝟙 Z)).hom =
    (trWhisk (middleTwoUnitorMirror X Z) W).inv ▷ braid (X ⊗ Z) W ≫ braidNatFstLeftForm (lunit Z) X W m ≫
      braid (X ⊗ (unitObj B ⊗ Z)) W ◁ (tlWhisk W (middleTwoUnitorMirror X Z)).hom

/-- **Region (BR): the true cells satisfy the bridge.** `braidNat` at the composite `a•_{X,I,Z} ⊙ (R_X ⊗ U_Z)` (`braidNat_comp_id_weak`) against
`braidNat` at `U_X ⊗ L_Z` through `μ•_{X,Z}` (`braidNat_conj_id_weak`, i.e. `braidNat_natural` at `μ•`), the two tensored cells opened by
`braidNat_tensor_fst_right (runit X) Z W` and `braidNat_tensor_fst_left (lunit Z) X W`. No axiom of the braided structure beyond the
modification axiom of the hexagon `S`. -/
theorem unitBridge_braidNat (X Z W : B) : UnitBridge X Z W (braidNat (runit X) (𝟙 W)) (braidNat (lunit Z) (𝟙 W)) := by
  have h := congrArg Iso.hom ((braidNat_comp_id_weak W (assocInv X (unitObj B) Z) (runit X ⊗ₘ 𝟙 Z)).symm.trans
    (braidNat_conj_id_weak W (middleTwoUnitorMirror X Z)))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc] at h
  rw [braidNat_tensor_fst_right (runit X) Z W, braidNat_tensor_fst_left (lunit Z) X W] at h
  exact h

end Cattrace.BraidedMonoidalBicategory
