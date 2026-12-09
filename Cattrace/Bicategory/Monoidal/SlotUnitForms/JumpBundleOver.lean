import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiSyllepsisRight
import Cattrace.Bicategory.Monoidal.BraidingUnitUTensor

/-!
# The over-side bundle jump (`SlotUnitForms.JumpBundleOver`)

The right-identity mirror of `SlotUnitForms.JumpBundle`'s S1: the jump of a source `S : I → z₁ ⊗ z₂` **over** a bundle
`u ⊗ t` (`jumpOverCell (u ⊗ t) S`, NecklaceMoves/JumpOverNat) is the jump over `u` whiskered by `U_t`, the jump over `t`
whiskered by `U_u`, and the merge `Ŝ(u,t,Z)⁻¹` (`hexSVar₁`), between the inverse 2-unitors `λ•'_{u,t}`, `μ•_{u,t}`,
`ρ•_{u,t}` — `jumpOverCell_tensor : jumpOverCell (u ⊗ t) S = jumpOverCellSplit u t S`. Contents, each the mirror of the
left-side name it cites (mirror = `lunit ↔ runit`, `braid Z W ↔ braid W Z`, `hexS ↔ hexR`, `Ŝ ↔ R̂`, `ζ• ↔ u•`,
`jumpUnderCell ↔ jumpOverCell`):

* **The whiskered over-jumps** `jumpOverCellL`, `jumpOverCellR` with `tlComp₂₃_jumpOverCell`, `trComp₂₃_jumpOverCell`
  (mirrors of `jumpUnderCellL`/`tlComp₂₃_jumpUnderCell` (Jump) and `jumpUnderCellR`/`trComp₂₃_jumpUnderCell`
  (JumpBundle)) and their `jumpOf` forms.
* **The ν-split (L1b in the `R̂`/`Ŝ` form)** `syllepsis_tensor_var₁R : syllepsis Z (u ⊗ t) = syllepsisVar₁SplitR u t Z`
  and `syllepsisVar₁SplitR_eq_nuComp` (mirrors of Jump's `syllepsis_tensor_var₁`, `syllepsisVar₁Split_eq_nuComp`), from
  L1b `syllepsis_tensor_right` (XiSyllepsisRight) by the mirrored derivation (`bundlePrefixR`, `split_theta_eqR`, the
  demates `hexRVarFirst_demate`, `hexRVar₁_demate`, `hexSVar₁_demate`).
* **The n-split** `braidNat_tensor_id_eq`, `braidNat_tensor_id_eq_iso`: `b_{(S,U_{u⊗t})}` through `R̂` (mirrors of
  `braidNat_id_tensor_eq(_iso)`), from `hexRVar₁_isModif`.
* **The z-split** `braidUnitInvUSplit_eq_zComp`: `braidUnitInvUSplit` (BraidingUnitUTensor) in the nested form (mirror
  of `braidUnitInvZetaSplit_eq_zComp`).
* **S1 over** `jumpOverCellSplit`, `jumpOverCell_tensor` (mirrors of `jumpUnderCellSplit`, `jumpUnderCell_tensor`), by
  the generic jump algebra of JumpBundle (`jumpOf_cancel_left/right`, `jumpOf_pull_*`, `jumpOf_comp`,
      `jumpOf_whiskerLeft`,
  `jumpOf_assoc_mate`, `jumpOf_assocInv_mate`).

Consumers: the over-side nested jump `nestedJumpOverTop_eq` (JumpNaturalityOver) and G4's right-side block
`g1eRASq21Blk537` (EqStepsRA21p8, through its helpers module). Imports library modules only.

**Sorries.** None here. Inherited `sorryAx`: `braidUnitInvU_tensor`
(the accepted leaf `lem_braiding_unit_u_tensor`, as `jumpUnderCell_tensor` inherits `braidUnitInvZeta_tensor`).

Author: G1 (statements and proofs); module of G3's `lem_slot_unit_forms`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

/-! ## The whiskered over-jumps -/

section WhiskeredJumpOver

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

variable (W : B)

/-- The jump over `t` whiskered by `U_W ⊗ −`, cell by cell: the inserted syllepsis `whiskerLeftEquivCounit`, the
pseudonaturality `whiskerNatLeft (𝟙 W) (braidNat S (𝟙 t))`, the unit cell `tlComp₂₁ W (braidUnitInvU t)`
(mirror of `jumpUnderCellL`). -/
def jumpOverCellL (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (𝟙 W ⊗ₘ lunitInv t) ≫ (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 t)) ≅
      (𝟙 W ⊗ₘ runitInv t) ≫ (𝟙 W ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ (𝟙 W ⊗ₘ braid t (z₁ ⊗ z₂)) :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso ((𝟙 W ⊗ₘ lunitInv t) ≫ (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 t)))
      (whiskerLeftEquivCounit W (syllepsis (z₁ ⊗ z₂) t)).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ lunitInv t)
      (whiskerRightIso (whiskerNatLeft (𝟙 W) (braidNat S (𝟙 t))) (𝟙 W ⊗ₘ braid t (z₁ ⊗ z₂))) ≪⊗≫
    whiskerRightIso (tlComp₂₁ W (braidUnitInvU t)) ((𝟙 W ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ (𝟙 W ⊗ₘ braid t (z₁ ⊗ z₂))) ≪⊗≫
    Iso.refl _

/-- **The whiskered over-jump distributes (left)**: `U_W ⊗ −` on `jumpOverCell t S` is `jumpOverCellL W t S`
(mirror of `tlComp₂₃_jumpUnderCell`). -/
theorem tlComp₂₃_jumpOverCell (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    tlComp₂₃ W (jumpOverCell t S) = jumpOverCellL W t S := by
  apply Iso.ext
  simp only [tlComp₂₃, tlWhisk, tensorLeftComp₃, jumpOverCell, jumpOverCellL, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc]
  repeat rw [map₂_id_prod_comp]
  repeat (first | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight])
  rw [map₂_id_prod_rightUnitor_inv, map₂_id_prod_counit_inv]
  repeat (first | rw [map₂_id_prod_associator_hom] | rw [map₂_id_prod_associator_inv])
  rw [map₂_id_prod_square, map₂_id_prod_merge]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [iso_rightUnitor_inv_whiskerLeft_cancel, whiskerLeft_assoc_cancel, whiskerLeft_assocInv_exchange_cancel]

/-- The jump over `t` whiskered by `− ⊗ U_W`, cell by cell (mirror of `jumpUnderCellR`). -/
def jumpOverCellR (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (lunitInv t ⊗ₘ 𝟙 W) ≫ ((S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 W) ≅
      (runitInv t ⊗ₘ 𝟙 W) ≫ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 W) ≫ (braid t (z₁ ⊗ z₂) ⊗ₘ 𝟙 W) :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso ((lunitInv t ⊗ₘ 𝟙 W) ≫ ((S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 W))
      (whiskerRightEquivCounit (syllepsis (z₁ ⊗ z₂) t) W).symm ≪⊗≫
    whiskerLeftIso (lunitInv t ⊗ₘ 𝟙 W)
      (whiskerRightIso (whiskerNatRight (braidNat S (𝟙 t)) (𝟙 W)) (braid t (z₁ ⊗ z₂) ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerRightIso (trComp₂₁ (braidUnitInvU t) W) (((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 W) ≫ (braid t (z₁ ⊗ z₂) ⊗ₘ 𝟙 W)) ≪⊗≫
    Iso.refl _

/-- **The whiskered over-jump distributes (right)**: `− ⊗ U_W` on `jumpOverCell t S` is `jumpOverCellR W t S`
(mirror of `trComp₂₃_jumpUnderCell`). -/
theorem trComp₂₃_jumpOverCell (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    trComp₂₃ (jumpOverCell t S) W = jumpOverCellR W t S := by
  apply Iso.ext
  simp only [trComp₂₃, trWhisk, tensorRightComp₃, jumpOverCell, jumpOverCellR, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc]
  repeat rw [map₂_prod_id_comp]
  repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_prod_id_whiskerRight])
  rw [map₂_prod_id_rightUnitor_inv, map₂_prod_id_counit_inv]
  repeat (first | rw [map₂_prod_id_associator_hom] | rw [map₂_prod_id_associator_inv])
  rw [map₂_prod_id_square, map₂_prod_id_merge]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [iso_rightUnitor_inv_whiskerLeft_cancel, whiskerLeft_assoc_cancel, whiskerLeft_assocInv_exchange_cancel]

/-- The whiskered over-jumps in the jump-shape vocabulary (mirrors of `jumpUnderCellL_eq_jumpOf`, `…R_eq_jumpOf`). -/
theorem jumpOverCellL_eq_jumpOf (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpOverCellL W t S =
      jumpOf (whiskerLeftEquivCounit W (syllepsis (z₁ ⊗ z₂) t)) (whiskerNatLeft (𝟙 W) (braidNat S (𝟙 t)))
        (tlComp₂₁ W (braidUnitInvU t)) := rfl

theorem jumpOverCellR_eq_jumpOf (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpOverCellR W t S =
      jumpOf (whiskerRightEquivCounit (syllepsis (z₁ ⊗ z₂) t) W) (whiskerNatRight (braidNat S (𝟙 t)) (𝟙 W))
        (trComp₂₁ (braidUnitInvU t) W) := rfl

end WhiskeredJumpOver

/-! ## The ν-split: L1b in the `R̂`/`Ŝ` form -/

section SyllepsisR

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

section SyllepsisTensorRight

variable (u t Z : B)

/-- L1b inverted: the bundle frame's inverse through the strands' frame and the two hexagons. -/
theorem bundleSyllepsisFrameR_inv_eq :
    (bundleSyllepsisFrameR Z u t).inv =
      (strandsSyllepsisFrameR Z u t).inv ≫ hexRTgt Z u t ◁ (hexS u t Z).inv ≫ (hexR Z u t).inv ▷ hexSSrc u t Z := by
  symm
  apply Iso.inv_ext'
  rw [← syllepsis_tensor_right Z u t]
  simp

/-- The pieces of `bundleSyllepsisFrameR Z u t` around `ν_{Z,u⊗t}`: the four cells before `a_{Z,u,t} ◁ Θ`, as an iso. -/
abbrev bundlePrefixR :
    hexRSrc Z u t ≫ hexSSrc u t Z ≅ assoc Z u t ≫ (braid Z (u ⊗ t) ≫ (braid (u ⊗ t) Z ≫ assocInv Z u t)) :=
  whiskerRightIso (α_ (assoc Z u t) (braid Z (u ⊗ t)) (assoc u t Z)).symm (hexSSrc u t Z) ≪≫
    α_ (assoc Z u t ≫ braid Z (u ⊗ t)) (assoc u t Z) (hexSSrc u t Z) ≪≫
    whiskerLeftIso (assoc Z u t ≫ braid Z (u ⊗ t))
      ((α_ (assoc u t Z) (assocInv u t Z) (braid (u ⊗ t) Z ≫ assocInv Z u t)).symm ≪≫
        whiskerRightIso (assocUnit u t Z).symm (braid (u ⊗ t) Z ≫ assocInv Z u t) ≪≫ λ_ (braid (u ⊗ t) Z ≫
            assocInv Z u t)) ≪≫
    α_ (assoc Z u t) (braid Z (u ⊗ t)) (braid (u ⊗ t) Z ≫ assocInv Z u t)

theorem bundleSyllepsisFrameR_hom_eq :
    (bundleSyllepsisFrameR Z u t).hom =
      (bundlePrefixR u t Z).hom ≫
        assoc Z u t ◁ ((α_ (braid Z (u ⊗ t)) (braid (u ⊗ t) Z) (assocInv Z u t)).inv ≫
          (syllepsis Z (u ⊗ t)).hom ▷ assocInv Z u t ≫ (λ_ (assocInv Z u t)).hom) ≫
        (assocUnit Z u t).inv := by
  simp only [bundleSyllepsisFrameR, compCounit₂, bundlePrefixR, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]

/-- `a_{Z,u,t} ◁ Θ`, the `ν`-bearing factor of the bundle frame, from the frame. -/
theorem assoc_whiskerLeft_thetaR :
    assoc Z u t ◁ ((α_ (braid Z (u ⊗ t)) (braid (u ⊗ t) Z) (assocInv Z u t)).inv ≫
        (syllepsis Z (u ⊗ t)).hom ▷ assocInv Z u t ≫ (λ_ (assocInv Z u t)).hom) =
      (bundlePrefixR u t Z).inv ≫ (bundleSyllepsisFrameR Z u t).hom ≫ (assocUnit Z u t).hom := by
  rw [bundleSyllepsisFrameR_hom_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `ν_{Z,u⊗t}` recovered from the bundle frame by the two cancellations along `a_{Z,u,t}`. -/
theorem syllepsis_tensor_hom_eqR :
    (syllepsis Z (u ⊗ t)).hom =
      Bicategory.rightCancel (assocCounit Z u t).symm
        ((α_ (braid Z (u ⊗ t)) (braid (u ⊗ t) Z) (assocInv Z u t)).hom ≫
          Bicategory.leftCancel (assocCounit Z u t)
            ((bundlePrefixR u t Z).inv ≫ (bundleSyllepsisFrameR Z u t).hom ≫ (assocUnit Z u t).hom) ≫
          (λ_ (assocInv Z u t)).inv) := by
  rw [← assoc_whiskerLeft_thetaR, Bicategory.leftCancel_whiskerLeft]
  simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Bicategory.rightCancel_whiskerRight]

/-- **L1b in the `R̂`/`Ŝ` form**: `ν_{Z,u⊗t}` as the splits `Ŝ(u,t,Z) ▷ b_{Z,u⊗t}`, `Ŝ-target ◁ R̂(Z,u,t)`, then the
cancellations in the split word `a (u ⊗ b_{t,Z}) a• (b_{u,Z} ⊗ t) a a• (b_{Z,u} ⊗ t) a (u ⊗ b_{Z,t}) a•`: the unit of
`a_{Z,u,t}` backwards, `ν_{u,Z} ⊗ U_t`, the counit of `a_{u,Z,t}`, `U_u ⊗ ν_{t,Z}`, the unit of `a_{u,t,Z}`
    backwards. -/
def syllepsisVar₁SplitR : braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≅ 𝟙 (Z ⊗ (u ⊗ t)) :=
  whiskerRightIso (hexRVar₁ Z u t) (braid (u ⊗ t) Z) ≪⊗≫
    whiskerLeftIso (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)
      (hexSVar₁ u t Z) ≪⊗≫
    whiskerLeftIso (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t))
      (whiskerRightIso (assocCounit u t Z)
        ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)) ≪⊗≫
    whiskerLeftIso (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t)
      (whiskerRightIso (whiskerLeftEquivCounit u (syllepsis Z t))
        (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)) ≪⊗≫
    whiskerLeftIso (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t))
      (whiskerRightIso (assocUnit u Z t).symm ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)) ≪⊗≫
    whiskerLeftIso (assocInv Z u t)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis Z u) t) (assoc Z u t)) ≪⊗≫
    (assocCounit Z u t)

/-- Two 2-cells `b_{u⊗t,Z} ⊙ b_{Z,u⊗t} ⇒ U` agree once they agree after `a• ◁ (α⁻¹ ≫ − ▷ a ≫ λ)`. -/
theorem eq_of_assoc_whiskerLeft_eqR {θ₁ θ₂ : braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ⟶ 𝟙 (Z ⊗ (u ⊗ t))}
    (h : assoc Z u t ◁ ((α_ (braid Z (u ⊗ t)) (braid (u ⊗ t) Z) (assocInv Z u t)).inv ≫ θ₁ ▷ assocInv Z u t ≫
        (λ_ (assocInv Z u t)).hom) =
      assoc Z u t ◁ ((α_ (braid Z (u ⊗ t)) (braid (u ⊗ t) Z) (assocInv Z u t)).inv ≫ θ₂ ▷ assocInv Z u t ≫
        (λ_ (assocInv Z u t)).hom)) : θ₁ = θ₂ := by
  have h' := congrArg (Bicategory.leftCancel (assocCounit Z u t)) h
  rw [Bicategory.leftCancel_whiskerLeft, Bicategory.leftCancel_whiskerLeft, cancel_epi, cancel_mono] at h'
  have h'' := congrArg (Bicategory.rightCancel (assocCounit Z u t).symm) h'
  rwa [Bicategory.rightCancel_whiskerRight, Bicategory.rightCancel_whiskerRight] at h''

/-- The outer unit/counit of `a_{u,t,Z}` re-paired: cancelling the inner `a ≫ a•` by `η⁻¹` and the outer `a• ≫ a`
by `ε` equals cancelling the two `a• ≫ a` pairs by `ε`, `ε` (the right triangle of `a`). -/
theorem zigzag_repairR :
    assoc Z u t ◁ ((assocCounit Z u t).hom ▷ assocInv Z u t) ≫ assoc Z u t ◁ (λ_ (assocInv Z u t)).hom ≫
        (assocUnit Z u t).inv =
      (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ assocInv Z u t ≫ (α_ _ _ _).hom ≫
        (assocUnit Z u t).inv ▷ (assoc Z u t ≫ assocInv Z u t) ≫ (λ_ _).hom ≫ (assocUnit Z u t).inv := by
  have R := assoc_left_triangle Z u t
  have hη : assoc Z u t ◁ (assocCounit Z u t).hom =
      (α_ _ _ _).inv ≫ (assocUnit Z u t).inv ▷ assoc Z u t ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← cancel_epi ((assocUnit Z u t).hom ▷ assoc Z u t ≫ (α_ _ _ _).hom), Category.assoc, R]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ (assoc Z u t ◁ (assocCounit Z u t).hom) ▷ assocInv Z u t ⊗≫ (assocUnit Z u t).inv := by
        bicategory
    _ = _ := by rw [hη]; bicategory

/-- `S'_1(u,t,Z)` whiskered by `a•_{u,t,Z}` and closed by `ε_{u,t,Z}` is `S(u,t,Z)`: the (V1) round trip. -/
theorem hexRVarFirst_demate :
    assoc Z u t ◁ (varSrcFirst (assocCounit Z u t) (hexR Z u t)).hom ⊗≫ (assocUnit Z u t).inv ▷ hexRTgt Z u t ⊗≫ 𝟙 _ =
      (hexR Z u t).hom := by
  have H := Cattrace.varSrcFirst_whiskerLeft_cancel (assocUnit Z u t) (assocCounit Z u t)
    (assoc_left_triangle Z u t) (hexR Z u t)
  rw [← H]
  bicategory

/-- The outer counit `ε_{u,t,Z} ▷ −` passes an inner cell `a• ◁ ((a ◁ θ) ▷ a)` (whisker exchange). -/
theorem pass_unit {K K' : (Z ⊗ u) ⊗ t ⟶ Z ⊗ (u ⊗ t)} (θ : K ⟶ K') :
    assoc Z u t ◁ ((assocInv Z u t ◁ θ) ▷ assocInv Z u t) ⊗≫ (assocUnit Z u t).inv ▷ (K' ≫ assocInv Z u t) =
      𝟙 (assoc Z u t ≫ (assocInv Z u t ≫ K) ≫ assocInv Z u t) ⊗≫ (assocUnit Z u t).inv ▷ (K ≫ assocInv Z u t) ⊗≫
        θ ▷ assocInv Z u t ⊗≫ 𝟙 (𝟙 ((Z ⊗ u) ⊗ t) ≫ K' ≫ assocInv Z u t) := by
  calc _ = 𝟙 _ ⊗≫ ((assoc Z u t ≫ assocInv Z u t) ◁ (θ ▷ assocInv Z u t) ≫
        (assocUnit Z u t).inv ▷ (K' ≫ assocInv Z u t)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit Z u t).inv ▷ (K ≫ assocInv Z u t) ≫ 𝟙 _ ◁ (θ ▷ assocInv Z u t)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 1600000 in
/-- The core computation for the ν-split: `a ◁ (α⁻¹ ≫ Split ▷ a• ≫ λ) ≫ η⁻¹` equals the bundle frame's
`pre⁻¹ ≫ (L1b right side)`. -/
theorem split_theta_eqR :
    assoc Z u t ◁ ((α_ (braid Z (u ⊗ t)) (braid (u ⊗ t) Z) (assocInv Z u t)).inv ≫
        (syllepsisVar₁SplitR u t Z).hom ▷ assocInv Z u t ≫ (λ_ (assocInv Z u t)).hom) ≫ (assocUnit Z u t).inv =
      (bundlePrefixR u t Z).inv ≫
        ((hexR Z u t).hom ▷ hexSSrc u t Z ≫ hexRTgt Z u t ◁ (hexS u t Z).hom ≫
          (strandsSyllepsisFrameR Z u t).hom) := by
  calc _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((hexRVar₁ Z u t).hom ▷ braid (u ⊗ t) Z ≫
          (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
              assocInv u t Z) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
              assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ◁
          ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((assocInv Z u t ◁ ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t)) ▷
          assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((assocCounit Z u t).hom ▷ assocInv Z u t) ⊗≫ (assocUnit Z u t).inv := by
        simp only [syllepsisVar₁SplitR, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
              assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
              assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ◁
          ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((assocInv Z u t ◁ ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t)) ▷
          assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((assocCounit Z u t).hom ▷ assocInv Z u t) ⊗≫ (assocUnit Z u t).inv := by
        rw [← whisker_exchange]
    -- step 2: re-pair the outer unit/counit of `a_{u,t,Z}` (zigzag)
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ◁
          ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((assocInv Z u t ◁ ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t)) ▷
          assocInv Z u t) ⊗≫
        (assoc Z u t ◁ ((assocCounit Z u t).hom ▷ assocInv Z u t) ≫ assoc Z u t ◁ (λ_ (assocInv Z u t)).hom ≫
          (assocUnit Z u t).inv) := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ◁
          ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((assocInv Z u t ◁ ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t)) ▷
          assocInv Z u t) ⊗≫
        (assocUnit Z u t).inv ▷ (assoc Z u t ≫ assocInv Z u t) ⊗≫ (assocUnit Z u t).inv := by
        rw [zigzag_repairR]; bicategory
    -- step 3a: the outer counit passes the `U_u ⊗ ν_{t,Z}` cell
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ◁
          ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        (assoc Z u t ◁ ((assocInv Z u t ◁ ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t)) ▷
          assocInv Z u t) ⊗≫
          (assocUnit Z u t).inv ▷ ((𝟙 ((Z ⊗ u) ⊗ t) ≫ assoc Z u t) ≫ assocInv Z u t)) ⊗≫
        (assocUnit Z u t).inv := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ◁
          ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        ((assocUnit Z u t).inv ▷ ((((braid Z u ⊗ₘ 𝟙 t) ≫ (braid u Z ⊗ₘ 𝟙 t)) ≫ assoc Z u t) ≫ assocInv Z u t) ⊗≫
          ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t) ⊗≫
        (assocUnit Z u t).inv := by
        rw [pass_unit]; bicategory
    -- step 3b: the outer counit passes the counit cell of `a_{u,Z,t}`
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        (assoc Z u t ◁ ((assocInv Z u t ◁ ((braid Z u ⊗ₘ 𝟙 t) ◁
            ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)))) ▷ assocInv Z u t) ⊗≫
          (assocUnit Z u t).inv ▷
            (((braid Z u ⊗ₘ 𝟙 t) ≫ (𝟙 ((u ⊗ Z) ⊗ t) ≫ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ≫ assocInv Z u t)) ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
          ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
            (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t) ⊗≫
        (assocUnit Z u t).inv ▷
          (((braid Z u ⊗ₘ 𝟙 t) ≫ ((assoc u Z t ≫ assocInv u Z t) ≫ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ≫
            assocInv Z u t) ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        rw [pass_unit]; bicategory
    -- step 3c: the outer counit passes the `ν_{u,Z} ⊗ U_t` cell
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        (assoc Z u t ◁ ((assocInv Z u t ◁ (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁
            ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)))) ▷ assocInv Z u t) ⊗≫
          (assocUnit Z u t).inv ▷
            ((((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ≫
              (𝟙 (u ⊗ (Z ⊗ t)) ≫ (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ≫ assocInv Z u t)) ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom ≫
          (hexRVar₁ Z u t).hom ▷ (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫
            assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁
          ((assocCounit u t Z).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷
            assocInv Z u t) ⊗≫
        (assocUnit Z u t).inv ▷
          ((((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ≫
            (((𝟙 u ⊗ₘ braid Z t) ≫ (𝟙 u ⊗ₘ braid t Z)) ≫ (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ≫
            assocInv Z u t) ⊗≫
        (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
          (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        rw [pass_unit]; bicategory
    -- step 4a: `Ŝ` and `η_{Z,u,t}⁻¹` demate to `S'_1(u,t,Z)`
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((((hexRVar₁ Z u t).hom ▷ assoc u t Z ⊗≫
            (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁ (assocCounit u t Z).hom ⊗≫
            𝟙 (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t))) ▷
          ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        (assocUnit Z u t).inv ▷ ((((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ≫
            (((𝟙 u ⊗ₘ braid Z t) ≫ (𝟙 u ⊗ₘ braid t Z)) ≫ (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ≫
            assocInv Z u t) ⊗≫
        (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
          (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (((varSrcFirst (assocCounit Z u t) (hexR Z u t)).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫
            (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)) ▷ assocInv Z u t) ⊗≫
        (assocUnit Z u t).inv ▷ ((((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ≫
            (((𝟙 u ⊗ₘ braid Z t) ≫ (𝟙 u ⊗ₘ braid t Z)) ≫ (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ≫
            assocInv Z u t) ⊗≫
        (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
          (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        rw [hexRVar₁_demate]
    -- step 4b: `S'_1(u,t,Z)` and the outer counit demate to `S(u,t,Z)`
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        ((assoc Z u t ◁ (varSrcFirst (assocCounit Z u t) (hexR Z u t)).hom ⊗≫ (assocUnit Z u t).inv ▷ hexRTgt Z u t ⊗≫
            𝟙 (hexRTgt Z u t)) ▷
          ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t ≫ assocInv Z u t)) ⊗≫
        (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
          (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        (hexR Z u t).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t ≫ assocInv Z u t) ⊗≫
        (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
          (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ ((braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t))) ▷ assocInv Z u t ⊗≫
        ((whiskerRightEquivCounit (syllepsis Z u) t).hom ▷ assoc Z u t) ▷ assocInv Z u t ⊗≫
        (assocUnit Z u t).inv := by
        rw [hexRVarFirst_demate]
    -- step 5: the last counit passes the whole prefix (one whisker exchange)
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        (((hexR Z u t).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ⊗≫
            (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
            ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ (braid u Z ⊗ₘ 𝟙 t))) ⊗≫
            (whiskerRightEquivCounit (syllepsis Z u) t).hom) ▷ (assoc Z u t ≫ assocInv Z u t) ≫
                𝟙 ((Z ⊗ u) ⊗ t) ◁ (assocUnit Z u t).inv) ⊗≫
        𝟙 (𝟙 ((Z ⊗ u) ⊗ t)) := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ ((braid Z (u ⊗ t) ◁ (hexSVar₁ u t Z).hom) ▷ assocInv Z u t) ⊗≫
        (((assoc Z u t ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ≫ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫
            (braid u Z ⊗ₘ 𝟙 t))) ◁ (assocUnit Z u t).inv ≫ ((hexR Z u t).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫
            (braid u Z ⊗ₘ 𝟙 t)) ⊗≫
            (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
            ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ (braid u Z ⊗ₘ 𝟙 t))) ⊗≫
            (whiskerRightEquivCounit (syllepsis Z u) t).hom) ▷ 𝟙 ((Z ⊗ u) ⊗ t)) ⊗≫ 𝟙 (𝟙 ((Z ⊗ u) ⊗ t)) := by
        rw [← whisker_exchange]
    -- step 5c: `R̂` and the counit demate to `hexSVarFirst u t Z`
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (braid Z (u ⊗ t) ◁ ((hexSVar₁ u t Z).hom ▷ assocInv Z u t ⊗≫
          (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁ (assocUnit Z u t).inv ⊗≫
          𝟙 (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
        ((hexR Z u t).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ⊗≫
            (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
            ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ (braid u Z ⊗ₘ 𝟙 t))) ⊗≫
            (whiskerRightEquivCounit (syllepsis Z u) t).hom) ▷ 𝟙 ((Z ⊗ u) ⊗ t) ⊗≫ 𝟙 (𝟙 ((Z ⊗ u) ⊗ t)) := by
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (braid Z (u ⊗ t) ◁ (hexSVarFirst u t Z).hom) ⊗≫
        ((hexR Z u t).hom ▷ ((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ⊗≫
            (((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
            ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ (braid u Z ⊗ₘ 𝟙 t))) ⊗≫
            (whiskerRightEquivCounit (syllepsis Z u) t).hom) ▷ 𝟙 ((Z ⊗ u) ⊗ t) ⊗≫ 𝟙 (𝟙 ((Z ⊗ u) ⊗ t)) := by
        rw [hexSVar₁_demate]
    -- step 6: the hexagons in the order of L1b's frame
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (braid Z (u ⊗ t) ◁ ((λ_ (braid (u ⊗ t) Z ≫ assocInv Z u t)).inv ≫
          (assocUnit u t Z).hom ▷ (braid (u ⊗ t) Z ≫ assocInv Z u t) ≫
          (α_ (assoc u t Z) (assocInv u t Z) (braid (u ⊗ t) Z ≫ assocInv Z u t)).hom)) ⊗≫
        ((assoc Z u t ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ◁ (hexS u t Z).hom ≫
          (hexR Z u t).hom ▷ hexSTgt u t Z) ⊗≫
        ((((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
            ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ (braid u Z ⊗ₘ 𝟙 t))) ⊗≫
            (whiskerRightEquivCounit (syllepsis Z u) t).hom) ⊗≫ 𝟙 (𝟙 ((Z ⊗ u) ⊗ t)) := by
        simp only [hexSVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
          whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 (assoc Z u t ≫ braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ⊗≫
        assoc Z u t ◁ (braid Z (u ⊗ t) ◁ ((λ_ (braid (u ⊗ t) Z ≫ assocInv Z u t)).inv ≫
          (assocUnit u t Z).hom ▷ (braid (u ⊗ t) Z ≫ assocInv Z u t) ≫
          (α_ (assoc u t Z) (assocInv u t Z) (braid (u ⊗ t) Z ≫ assocInv Z u t)).hom)) ⊗≫
        ((hexR Z u t).hom ▷ hexSSrc u t Z ≫ hexRTgt Z u t ◁ (hexS u t Z).hom) ⊗≫
        ((((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t) ◁ ((whiskerLeftEquivCounit u (syllepsis Z t)).hom ▷
              (assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)))) ⊗≫
            ((braid Z u ⊗ₘ 𝟙 t) ◁ ((assocUnit u Z t).inv ▷ (braid u Z ⊗ₘ 𝟙 t))) ⊗≫
            (whiskerRightEquivCounit (syllepsis Z u) t).hom) ⊗≫ 𝟙 (𝟙 ((Z ⊗ u) ⊗ t)) := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [bundlePrefixR, strandsSyllepsisFrameR, compCounit₂, Iso.trans_inv, Iso.trans_hom,
            whiskerRightIso_inv,
          whiskerLeftIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
        bicategory

/-- **L1b in the `R̂`/`Ŝ` form**: `ν_{Z,u⊗t} = syllepsisVar₁SplitR u t Z`, from `syllepsis_tensor_right` by
`split_theta_eqR` and the
cancellations along `a_{Z,u,t}`. -/
theorem syllepsis_tensor_var₁R : syllepsis Z (u ⊗ t) = syllepsisVar₁SplitR u t Z := by
  apply Iso.ext
  apply eq_of_assoc_whiskerLeft_eqR
  rw [← cancel_mono (assocUnit Z u t).inv, split_theta_eqR, assoc_whiskerLeft_thetaR, ← syllepsis_tensor_right]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]


end SyllepsisTensorRight

theorem syllepsisVar₁SplitR_eq_nuComp (u t Z : B) :
    syllepsisVar₁SplitR u t Z =
      whiskerRightIso (hexRVar₁ Z u t) (braid (u ⊗ t) Z) ≪≫
      whiskerLeftIso (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)
        (hexSVar₁ u t Z ≪⊗≫ Iso.refl ((((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ≫ assocInv u Z t) ≫
          (braid u Z ⊗ₘ 𝟙 t)) ≫ assoc Z u t)) ≪≫
      nuComp (assocCounit Z u t) (nuComp (whiskerRightEquivCounit (syllepsis Z u) t)
        (nuComp (assocUnit u Z t).symm (nuComp (whiskerLeftEquivCounit u (syllepsis Z t)) (assocCounit u t Z)))) := by
  ext
  simp only [syllepsisVar₁SplitR, nuComp, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end SyllepsisR

/-! ## The n-split: `b_{(S,U_{u⊗t})}` through `R̂` -/

section BraidNatTensorId

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- `b_{(S,U_{u⊗t})}` through the hexagon `R̂`: the mirror of `braidNat_id_tensor_eq`, from `hexRVar₁_isModif S U U`
and the naturality of `braidNat` in its 2-cells (`tensorIdRight`, `tensorIdLeft`). -/
theorem braidNat_tensor_id_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (u t : B) :
    (braidNat S (𝟙 (u ⊗ t))).hom =
      (tensorIdRight S u t).inv ▷ braid (z₁ ⊗ z₂) (u ⊗ t) ≫
        (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ◁ (hexRVar₁ (z₁ ⊗ z₂) u t).hom ≫
        (compNat (assocInvNat S (𝟙 u) (𝟙 t)) (compNat (whiskerNatRight (braidNat S (𝟙 u)) (𝟙 t))
          (compNat (assocNat (𝟙 u) S (𝟙 t)) (compNat (whiskerNatLeft (𝟙 u) (braidNat S (𝟙 t)))
            (assocInvNat (𝟙 u) (𝟙 t) S))))).hom ≫
        (hexRVar₁ (unitObj B) u t).inv ▷ ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ≫
        braid (unitObj B) (u ⊗ t) ◁ (tensorIdLeft u t S).hom := by
  have H := (hexRVar₁_isModif S (𝟙 u) (𝟙 t)).eq
  have N := braidNat_natural (B := B) (𝟙 S) ((tensorFun B).mapId (u, t)).hom
  have hB : (braidNat S (𝟙 u ⊗ₘ 𝟙 t)).hom =
      (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ◁ (hexRVar₁ (z₁ ⊗ z₂) u t).hom ≫
        (compNat (assocInvNat S (𝟙 u) (𝟙 t)) (compNat (whiskerNatRight (braidNat S (𝟙 u)) (𝟙 t))
          (compNat (assocNat (𝟙 u) S (𝟙 t)) (compNat (whiskerNatLeft (𝟙 u) (braidNat S (𝟙 t)))
            (assocInvNat (𝟙 u) (𝟙 t) S))))).hom ≫
        (hexRVar₁ (unitObj B) u t).inv ▷ ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) := by
    rw [← Category.assoc, H, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have N' : (tensorIdRight S u t).hom ▷ braid (z₁ ⊗ z₂) (u ⊗ t) ≫ (braidNat S (𝟙 (u ⊗ t))).hom =
      (braidNat S (𝟙 u ⊗ₘ 𝟙 t)).hom ≫ braid (unitObj B) (u ⊗ t) ◁ (tensorIdLeft u t S).hom := N
  rw [← cancel_epi ((tensorIdRight S u t).hom ▷ braid (z₁ ⊗ z₂) (u ⊗ t)), N', hB]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- `braidNat S (𝟙 (u ⊗ t))` as an isomorphism equation (mirror of `braidNat_id_tensor_eq_iso`, JumpBundle.lean
l.545). -/
theorem braidNat_tensor_id_eq_iso {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (u t : B) :
    braidNat S (𝟙 (u ⊗ t)) =
      whiskerRightIso (tensorIdRight S u t).symm (braid (z₁ ⊗ z₂) (u ⊗ t)) ≪≫
      whiskerLeftIso (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) (hexRVar₁ (z₁ ⊗ z₂) u t) ≪≫
      compNat (assocInvNat S (𝟙 u) (𝟙 t)) (compNat (whiskerNatRight (braidNat S (𝟙 u)) (𝟙 t))
        (compNat (assocNat (𝟙 u) S (𝟙 t)) (compNat (whiskerNatLeft (𝟙 u) (braidNat S (𝟙 t)))
          (assocInvNat (𝟙 u) (𝟙 t) S)))) ≪≫
      whiskerRightIso (hexRVar₁ (unitObj B) u t).symm ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ≪≫
      whiskerLeftIso (braid (unitObj B) (u ⊗ t)) (tensorIdLeft u t S) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  exact braidNat_tensor_id_eq S u t

end BraidNatTensorId

/-! ## The z-split: the bundle unit cell in the nested form -/

section UnitSplit

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- `braidUnitInvUSplit` in the nested form: `λ•' ▷ b`, `_ ◁ R̂_I`, and the nested absorbing cells `zComp` — the letters
`a•_{I,u,t}` and `a_{u,I,t}` with their unit/counit, `u•_u ⊗ U_t`, `U_u ⊗ u•_t`, `ρ•_{u,t}` backwards (mirror of
`braidUnitInvZetaSplit_eq_zComp`); `μ•_{u,t}` enters as `middleTwoUnitorRev` with the counit of `a_{u,I,t}`
(`middleTwoUnitorRev'` unfolded). -/
theorem braidUnitInvUSplit_eq_zComp (u t : B) :
    braidUnitInvUSplit u t =
      whiskerRightIso (lunitInvTensor' u t) (braid (unitObj B) (u ⊗ t)) ≪≫
      whiskerLeftIso ((lunitInv u ⊗ₘ 𝟙 t) ≫ assoc (unitObj B) u t) (hexRVar₁ (unitObj B) u t) ≪≫
      zComp (α_ _ _ _ ≪≫ whiskerLeftIso (lunitInv u ⊗ₘ 𝟙 t) (assocUnit (unitObj B) u t).symm ≪≫ ρ_ _)
        (zComp (trComp₂₁ (braidUnitInvU u) t)
          (zComp (whiskerRightIso (middleTwoUnitorRev u t) (assoc u (unitObj B) t) ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso (𝟙 u ⊗ₘ lunitInv t) (assocCounit u (unitObj B) t) ≪≫ ρ_ _)
            (zComp (tlComp₂₁ u (braidUnitInvU t)) (runitInvOfTensor u t).symm))) := by
  ext
  simp only [braidUnitInvUSplit, middleTwoUnitorRev', varSrcLast, zComp, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end UnitSplit

/-! ## S1 over: the bundle jump `jumpOverCell (u ⊗ t) S` -/

section BundleJumpOver

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- **The split form of the over bundle jump** `jumpOverCell (u ⊗ t) S` (mirror of `jumpUnderCellSplit`): the jump over
`u` whiskered by `U_t` (`jumpOverCellR t u S`), the jump over `t` whiskered by `U_u` (`jumpOverCellL u t S`), the letter
jump of `a•_{u,t,Z}` (`jumpOf (assocCounit u t Z) (assocInvNat (𝟙 u) (𝟙 t) S) (runitInvOfTensor u t).symm`, which
    inserts
`a• ⊙ a`, carries `U_u ⊗ (U_t ⊗ S)` across `a•` and absorbs `(U_u ⊗ R•_t) ⊙ a•_{u,t,I}` into `R•_{u⊗t}`), and the
bookkeeping between: `tensorIdRight`, `lunitInvTensor'`, the mates `assocNat S (𝟙 u) (𝟙 t)`, `assocInvNat (𝟙 u) S (𝟙
    t)` of
the `a`-letters, `middleTwoUnitorRev`, `tensorIdLeft`, and the hexagon `Ŝ(u,t,Z)` last. This is the form the jump
    algebra
produces from the three inputs (`syllepsis_tensor_var₁R`, `braidNat_tensor_id_eq_iso`, `braidUnitInvU_tensor`). -/
def jumpOverCellSplit (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t)) ≅ runitInv (u ⊗ t) ≫ (𝟙 (u ⊗ t) ⊗ₘ S) ≫ braid (u ⊗ t) (z₁ ⊗ z₂) :=
  whiskerLeftIso (lunitInv (u ⊗ t)) (tensorIdRight S u t).symm ≪≫
    whiskerRightIso (lunitInvTensor' u t) (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ≪⊗≫
    whiskerLeftIso (lunitInv u ⊗ₘ 𝟙 t) (assocNat S (𝟙 u) (𝟙 t)).symm ≪⊗≫
    whiskerRightIso (jumpOverCellR t u S) (assoc (z₁ ⊗ z₂) u t) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev u t)
      (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ≪⊗≫
    whiskerLeftIso (𝟙 u ⊗ₘ lunitInv t)
      (whiskerRightIso (assocInvNat (𝟙 u) S (𝟙 t)).symm ((braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ≪⊗≫
    whiskerRightIso (jumpOverCellL u t S)
      (assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ≪⊗≫
    whiskerRightIso (jumpOf (assocCounit u t (z₁ ⊗ z₂)) (assocInvNat (𝟙 u) (𝟙 t) S) (runitInvOfTensor u t).symm)
      ((𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫ assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ≪⊗≫
    whiskerLeftIso (runitInv (u ⊗ t))
      (whiskerRightIso (tensorIdLeft u t S) (assoc u t (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫
        assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ≪⊗≫
    whiskerLeftIso (runitInv (u ⊗ t)) (whiskerLeftIso (𝟙 (u ⊗ t) ⊗ₘ S) (hexSVar₁ u t (z₁ ⊗ z₂)).symm)

/-- **(S1 over) The over bundle jump at the cell level**: `jumpOverCell (u ⊗ t) S` is `jumpOverCellSplit u t S`
(mirror of `jumpUnderCell_tensor`). Proof route: `jumpOverCell_eq_jumpOf` (JumpOverNat), the three inputs
`syllepsis_tensor_var₁R`/`syllepsisVar₁SplitR_eq_nuComp`, `braidNat_tensor_id_eq_iso`,
`braidUnitInvU_tensor`/`braidUnitInvUSplit_eq_zComp`, then the generic jump algebra: `jumpOf_cancel_left`,
`jumpOf_pull_kappa`, `jumpOf_cancel_right`, `jumpOf_pull_nu`, `jumpOf_pull_tau`, `jumpOf_pull_rho`, `jumpOf_comp` ×4,
`jumpOf_whiskerLeft`, `jumpOf_assocInv_mate`, `jumpOf_pull_rho`, `jumpOf_whiskerLeft`, `jumpOf_assoc_mate`,
`jumpOverCellL_eq_jumpOf`, `jumpOverCellR_eq_jumpOf`; then `ext; simp only [jumpOverCellSplit, …]; bicategory`. -/
theorem jumpOverCell_tensor (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpOverCell (u ⊗ t) S = jumpOverCellSplit u t S := by
  rw [jumpOverCell_eq_jumpOf, syllepsis_tensor_var₁R, syllepsisVar₁SplitR_eq_nuComp, braidNat_tensor_id_eq_iso,
    braidUnitInvU_tensor, braidUnitInvUSplit_eq_zComp]
  rw [jumpOf_cancel_left, jumpOf_pull_kappa, jumpOf_cancel_right, jumpOf_pull_nu, jumpOf_pull_tau, jumpOf_pull_rho]
  rw [jumpOf_comp, jumpOf_comp, jumpOf_comp, jumpOf_comp]
  rw [jumpOf_whiskerLeft, jumpOf_assocInv_mate, jumpOf_pull_rho, jumpOf_whiskerLeft, jumpOf_assoc_mate]
  rw [← jumpOverCellL_eq_jumpOf, ← jumpOverCellR_eq_jumpOf]
  ext
  simp only [jumpOverCellSplit, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end BundleJumpOver

end

end BraidedMonoidalBicategory
end Cattrace
