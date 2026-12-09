import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualBraidNat
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HWAt
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# C2, step (c): the spent constituents `b̂_{(L_I,U)}`, `b̂_{(U,L_I)}` at the canonical trivialisations are `0`

DAG node `lem_braiding_unit_agree_weak_unit_residual` (G3, hand NL; BU's PLAN.md §12.9 (δ1)+(δ2), §13.4 (ii)). The two braiding-naturality letters
left in the reduced (M) (`braidUnitAgreeW_iff_M_reduced'`) are constituents of BU's trivialisations: `braidTensorUnitLeftIso` is Stay's (V3) of
`b_{(L_I,U)}⁻¹` along the equivalence `U ⊗ L_I`, `braidTensorUnitRightIso` that of `b_{(U,L_I)}⁻¹` along `L_I ⊗ U`. At BL's canonical
`b₂aTriv β = braidTensorUnitLeftTriv β ≪≫ tauIsoAssoc` and `b₂'āTriv β` (`Shuffle22HWAt`) each letter therefore meets its own inverse:

* `b₂aTriv β` is the right cancellation (`Bicategory.rightCancel`) along `U ⊗ L_I` of `Y_L := b_{(L_I,U)}⁻¹ ; ((L_I ⊗ U) ◁ β) ; ρ_ ; θ₂ ; μ_{I,I}`
  (coherence only, `b₂aTriv_hom_eq`), so `b_{(L_I,U)} ; (b₂aTriv β ▷ (U ⊗ L_I)) = ((L_I ⊗ U) ◁ β) ; ρ_ ; θ₂ ; μ_{I,I}` by `whiskerRight_rightCancel`
  for the adjoint equivalence `mkOfAdjointifyCounit (whiskerLeftEquivUnit I η^L_I) _` — no triangle identity of the whiskered equivalence is
  needed, and no `SlotUnitForms` import (dag/README layout rule 1: this module must stay outside the parent's cone);
* the residue is the loop of stock references `refLU⁻¹ ; θ₂ ; μ ; refAUL = Ω_I ; (a ◁ θ₁⁻¹) ; assocTensorLunit`, the identity by the DEFINITIONS of
  `unitorsAgreeStep₂`, `omegaI`, `assocTensorLunit` (`bHatLU_b₂aTriv`); the mirror residue `θ₁⁻¹ ; (μ solved along a)⁻¹ ; (a• ◁ θ₂⁻¹) ;
  leftTwoUnitorAssocInv` closes by one exchange of `ε^a` with `θ₁` (`bHatUL_b₂'āTriv`), and `bHatUR_b₂'āTriv` follows by the landed `bHatUL_eq_bHatUR`.

So T2(I) is not needed here (BU §12.9 predicted (δ1)+(δ2); only (δ1), the definition of `θ₂`, enters). The reduced (M) at the canonical
trivialisations is `braidUnitAgreeW B ↔ rHatOf β (b₂'āTriv β) − trA (sHatOf β (b₂aTriv β)) − mStock β (b₂aTriv β) (b₂'āTriv β) = 0`
(`braidUnitAgreeW_iff_M_canonical`), and with BL's `H_W_at` the left side is the eight named terms of `Shuffle22HW` (`braidUnitAgreeW_iff_HW`):
what remains of C2 is `mStock` at the canonical trivialisations (step (d)) and BL's eight terms.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory LetterStock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

section Left
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The adjoint equivalence `U ⊗ L_I : I ⊗ (I ⊗ I) ⟶ I ⊗ I` with the unit `whiskerLeftEquivUnit I η^L_I` against which BU's
`braidTensorUnitLeftIso` solves `b_{(L_I,U)}`, its counit adjointified (`mkOfAdjointifyCounit`). -/
def tensorLunitEquivLeft : Bicategory.Equivalence (I ⊗ (I ⊗ I)) (I ⊗ I) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (whiskerLeftEquivUnit I lunitUnitI)
    (whiskerLeftEquivCounit I (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I))

/-- `Y_L : b₂ ⊙ (U ⊗ L_I) ⟶ a ⊙ (U ⊗ L_I)`: `b_{(L_I,U)}⁻¹ ; ((L_I ⊗ U) ◁ β) ; ρ_ ; θ₂ ; μ_{I,I}` — the cell whose right cancellation along
`U ⊗ L_I` is `b₂aTriv β`. -/
def yLeft : braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I) ⟶ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) :=
  (braidNat (lunit I) (𝟙 I)).inv ≫ (lunit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (ρ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫
    unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom

/-- `b₂aTriv β` is the right cancellation of `Y_L` along `U ⊗ L_I` (coherence: the `(V3)` of `braidTensorUnitLeftIso`, the trivialisation
along `β` and `tauIsoAssoc` assemble to `rightCancel`). -/
theorem b₂aTriv_hom_eq :
    (Shuffle22.b₂aTriv β).hom = Bicategory.rightCancel (whiskerLeftEquivUnit I lunitUnitI) (yLeft β) := by
  unfold Shuffle22.b₂aTriv braidTensorUnitLeftTriv braidTensorUnitLeftIso tauIsoAssoc yLeft Bicategory.rightCancel varSrcLast
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, comp_whiskerRight]
  bicategory

/-- The letter against its own inverse inside `b₂aTriv β`: `b_{(L_I,U)} ; (b₂aTriv β ▷ (U ⊗ L_I)) = ((L_I ⊗ U) ◁ β) ; ρ_ ; θ₂ ; μ_{I,I}`
(`whiskerRight_rightCancel`). -/
theorem braidNat_b₂aTriv_whiskerRight :
    (braidNat (lunit I) (𝟙 I)).hom ≫ (Shuffle22.b₂aTriv β).hom ▷ (𝟙 I ⊗ₘ lunit I) =
      (lunit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (ρ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫ unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom := by
  rw [b₂aTriv_hom_eq]
  have h : Bicategory.rightCancel (whiskerLeftEquivUnit I lunitUnitI) (yLeft β) ▷ (𝟙 I ⊗ₘ lunit I) = yLeft β :=
    (tensorLunitEquivLeft (B := B)).whiskerRight_rightCancel (yLeft β)
  rw [h]
  unfold yLeft
  rw [Iso.hom_inv_id_assoc]

/-- **`b̂_{(L_I,U)}` at the canonical `b₂aTriv β` is `0`**: the letter cancels against its inverse inside the trivialisation, and the residue
`refLU⁻¹ ; θ₂ ; μ ; refAUL = Ω_I ; (a ◁ θ₁⁻¹) ; assocTensorLunit` is the identity by the definitions of `θ₂`, `Ω_I` and `assocTensorLunit`. -/
theorem bHatLU_b₂aTriv : bHatLU β (Shuffle22.b₂aTriv β) = Iso.refl (𝟙 ((I ⊗ I) ⊗ I)) := by
  unfold bHatLU relClass
  rw [← autClass_refl runitIICounit]
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, refB₂UL, whiskerRightIso_hom]
  rw [← Category.assoc (braidNat _ _).hom, braidNat_b₂aTriv_whiskerRight]
  simp only [refLUb, refLU, refAL, omegaI, refAUL, assocTensorLunit, unitorsAgreeStep₂, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
    Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc]
  rw [← whiskerLeft_comp_assoc, tensorLeftIso₁₁_hom, tensorLeftIso₁₁_hom, Iso.symm_hom, map₂_left_inv_hom, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

end Left

section Right
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The adjoint equivalence `L_I ⊗ U : (I ⊗ I) ⊗ I ⟶ I ⊗ I` with the unit `whiskerRightEquivUnit η^L_I I` of BU's `braidTensorUnitRightIso`,
its counit adjointified. -/
def tensorLunitEquivRight : Bicategory.Equivalence ((I ⊗ I) ⊗ I) (I ⊗ I) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (whiskerRightEquivUnit lunitUnitI I)
    (whiskerRightEquivCounit (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) I)

/-- `Y_R : b₂' ⊙ (L_I ⊗ U) ⟶ a• ⊙ (L_I ⊗ U)`: `b_{(U,L_I)}⁻¹ ; ((U ⊗ L_I) ◁ β) ; ρ_ ; (μ solved along a)⁻¹ ; (a• ◁ θ₂⁻¹)`. -/
def yRight : braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I) ⟶ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I) :=
  (braidNat (𝟙 I) (lunit I)).inv ≫ (𝟙 I ⊗ₘ lunit I) ◁ β.hom ≫ (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫
    (varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).inv ≫ assocInv I I I ◁ unitorsAgreeStep₂.inv

/-- `b₂'āTriv β` is the right cancellation of `Y_R` along `L_I ⊗ U`. -/
theorem b₂'āTriv_hom_eq :
    (Shuffle22.b₂'āTriv β).hom = Bicategory.rightCancel (whiskerRightEquivUnit lunitUnitI I) (yRight β) := by
  unfold Shuffle22.b₂'āTriv braidTensorUnitRightTriv braidTensorUnitRightIso tauIsoAssocInv yRight Bicategory.rightCancel varSrcLast
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, comp_whiskerRight]
  bicategory

/-- `b_{(U,L_I)} ; (b₂'āTriv β ▷ (L_I ⊗ U)) = ((U ⊗ L_I) ◁ β) ; ρ_ ; (μ solved along a)⁻¹ ; (a• ◁ θ₂⁻¹)`. -/
theorem braidNat_b₂'āTriv_whiskerRight :
    (braidNat (𝟙 I) (lunit I)).hom ≫ (Shuffle22.b₂'āTriv β).hom ▷ (lunit I ⊗ₘ 𝟙 I) =
      (𝟙 I ⊗ₘ lunit I) ◁ β.hom ≫ (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫ (varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).inv ≫
        assocInv I I I ◁ unitorsAgreeStep₂.inv := by
  rw [b₂'āTriv_hom_eq]
  have h : Bicategory.rightCancel (whiskerRightEquivUnit lunitUnitI I) (yRight β) ▷ (lunit I ⊗ₘ 𝟙 I) = yRight β :=
    (tensorLunitEquivRight (B := B)).whiskerRight_rightCancel (yRight β)
  rw [h]
  unfold yRight
  rw [Iso.hom_inv_id_assoc]

/-- **`b̂_{(U,L_I)}` at the canonical `b₂'āTriv β` is `0`**: the letter cancels inside the trivialisation; the residue
`θ₁⁻¹ ; (μ solved along a)⁻¹ ; (a• ◁ θ₂⁻¹) ; leftTwoUnitorAssocInv` is the identity by the definitions and one exchange of `ε^a` with `θ₁`. -/
theorem bHatUL_b₂'āTriv : bHatUL β (Shuffle22.b₂'āTriv β) = Iso.refl (𝟙 (I ⊗ (I ⊗ I))) := by
  unfold bHatUL relClass
  rw [← autClass_refl lunitIICounit]
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, refB₂'LU, whiskerRightIso_hom]
  rw [← Category.assoc (braidNat _ _).hom, braidNat_b₂'āTriv_whiskerRight]
  simp only [refULb, refUL, refAInvLU, leftTwoUnitorAssocInv, varTgtFirst, unitorsAgreeStep₂, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [← comp_whiskerLeft_assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id]

end Right

section Canonical
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- **`b̂_{(U,R_I)}` at the canonical `b₂'āTriv β` is `0`** (`bHatUL_eq_bHatUR` and `bHatUL_b₂'āTriv`). -/
theorem bHatUR_b₂'āTriv : bHatUR β (Shuffle22.b₂'āTriv β) = Iso.refl (𝟙 (I ⊗ (I ⊗ I))) := by
  rw [← bHatUL_eq_bHatUR, bHatUL_b₂'āTriv]

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ (M) at the canonical trivialisations**: `braidUnitAgreeW B ↔ r̂ − tr_a(ŝ) − m = 0` with `r̂ = rHatOf β (b₂'āTriv β)`,
`ŝ = sHatOf β (b₂aTriv β)`, `m = mStock β (b₂aTriv β) (b₂'āTriv β)` — the two braiding letters are gone. -/
theorem braidUnitAgreeW_iff_M_canonical :
    braidUnitAgreeW B ↔
      rHatOf β (Shuffle22.b₂'āTriv β) - trA (sHatOf β (Shuffle22.b₂aTriv β)) -
        mStock β (Shuffle22.b₂aTriv β) (Shuffle22.b₂'āTriv β) = 0 := by
  rw [braidUnitAgreeW_iff_M_reduced' β (Shuffle22.b₂aTriv β) (Shuffle22.b₂'āTriv β), bHatLU_b₂aTriv, bHatUR_b₂'āTriv]
  simp only [AutId.refl_eq_zero, trA_zero]
  refine Iff.of_eq ?_
  congr 1
  abel

open scoped Cattrace.Bicategory.AutId in
open Shuffle22 in
/-- **(W) ⟺ the eight named terms of BL's `H_W_at` equal `m`**: `braidUnitAgreeW B ↔ tr4X₀(jR12 − jR3 + jQ − jP) + tr4R(n̂_{R,tgt} − n̂_{R,src}) −
tr4Y₂(n̂_{S,tgt} − n̂_{S,src}) − mStock = 0`, every class at BL's pinned data (`Shuffle22HWAt`). -/
theorem braidUnitAgreeW_iff_HW :
    braidUnitAgreeW B ↔
      tr4X₀ (jR12 β εW₂) - tr4X₀ (jR3 β εW₁) + tr4X₀ (jQ (b₂'āTriv β) εW₂) - tr4X₀ (jP (b₂aTriv β) εW₁) +
        tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
        tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) -
        mStock β (b₂aTriv β) (b₂'āTriv β) = 0 := by
  rw [braidUnitAgreeW_iff_M_canonical β, H_W_at β]

end Canonical

end Cattrace.BraidedMonoidalBicategory
