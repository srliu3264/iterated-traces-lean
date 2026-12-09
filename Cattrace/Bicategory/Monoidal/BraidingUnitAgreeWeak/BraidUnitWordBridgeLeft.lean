import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivializationMirror
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2LeanMirror
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HWAt
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarCloseRebracketSwap
import Cattrace.Bicategory.EquivalenceCancelTransport

/-!
# The stock bridge at `b_{I⊗I,I}`: the R-built trivialisation is the L-built one

G3 hand PX, 2026-12-02, for Prefix°, Suffix° of the upper swaps residue (Σ°) (instances of DAG node `lem_three_block_cyclic_shift_compat_weak`).
For every `β : b_{I,I} ≅ U`, the trivialisation `Shuffle22.b₂'āTrivMirror β : b_{I⊗I,I} ≅ a` built through `R_I` (`BraidUnitWordTrivializationMirror`)
equals BU's `Shuffle22.b₂aTriv β` built through `L_I` (`Shuffle22HWAt`, `BraidUnitWordTrivialization`). The twin of `BraidUnitWordBridgeRight` in the
other slot; with it the class-zero fact of the lower side at this letter (`hexS_unit_eq_stock`) holds for the R-stock.

**Proof.** Both sides are right cancellations: the L-built one along `U ⊗ L_I` of
`Φ_L = b_{(L_I,U)}⁻¹ ; (L_I ⊗ U) ◁ β ; θ₂ ; μ : b_{I⊗I,I} ⊙ (U ⊗ L_I) ⟶ a ⊙ (U ⊗ L_I)`, the R-built one along `U ⊗ R_I` of
`Φ_R = b_{(R_I,U)}⁻¹ ; (R_I ⊗ U) ◁ β ; μ ; a ◁ θ₂°⁻¹` (unfold; coherence) — here the letter `μ̂` solved along `a•` of `tauIsoAssocInvMirror` is Stay's
`μ_{I,I}` again (the (V2)/(V1) round trip `varTgtFirst_varSrcFirst_cancel` with the inverted right zigzag of `a`). They correspond under
`W = U ⊗ υ_I : U ⊗ L_I ≅ U ⊗ R_I`: the naturality of `b` in the 2-cell `υ_I` (`braidNat_natural`) and `θ₂ = υ_I ⊗ U` (T2 at `I`) give
`b_{I⊗I,I} ◁ W ; b_{(R_I,U)}⁻¹ = b_{(L_I,U)}⁻¹ ; θ₂ ▷ b`; `θ₂` passes `β` by the interchange law and the unitor; `θ₂°⁻¹ = W` (the mirror of T2 at `I`).
Right cancellations of corresponding cells along isomorphic equivalences agree (`rightCancel_eq_of_whiskerLeft_comm`, with the left triangle of
`U ⊗ L_I`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

namespace Shuffle22

/-- **BR1.** The R-built trivialisation of `b_{I⊗I,I}` is the L-built one, for every `β`. -/
theorem b₂'āTrivMirror_eq_b₂aTriv (β : braid I I ≅ 𝟙 (I ⊗ I)) : b₂'āTrivMirror β = b₂aTriv β := by
  -- `W = U ⊗ υ_I : U ⊗ L_I ≅ U ⊗ R_I`; `θ₂° = W⁻¹` (mirror of T2 at `I`), `θ₂ = υ_I ⊗ U` (T2 at `I`)
  let W : (𝟙 I ⊗ₘ lunit I) ≅ (𝟙 I ⊗ₘ runit I) := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) unitorsAgreeIso)
  have hW : (unitorsAgreeStep₂Mirror (B := B)).hom = W.inv := by
    rw [unitorsAgreeStep₂Mirror_hom_eq]; rfl
  have hWi : unitorsAgreeStep₂Mirror (B := B) = W.symm := Iso.ext hW
  have hW' : (unitorsAgreeStep₂Mirror (B := B)).inv = W.hom := by rw [hWi]; rfl
  have hnat : (unitorsAgreeStep₂ (B := B)).hom ▷ braid I I ≫ (braidNat (runit I) (𝟙 I)).hom =
      (braidNat (lunit I) (𝟙 I)).hom ≫ braid (I ⊗ I) I ◁ W.hom := by
    have h := braidNat_natural (B := B) (unitorsAgree (B := B)) (𝟙 (𝟙 I))
    rw [map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom] at h
    exact h
  have key₁ : braid (I ⊗ I) I ◁ W.hom ≫ (braidNat (runit I) (𝟙 I)).inv =
      (braidNat (lunit I) (𝟙 I)).inv ≫ (unitorsAgreeStep₂ (B := B)).hom ▷ braid I I := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  have ex := whisker_exchange (unitorsAgreeStep₂ (B := B)).hom β.hom
  have hρ : (unitorsAgreeStep₂ (B := B)).hom ▷ 𝟙 (I ⊗ I) ≫ (ρ_ (runit I ⊗ₘ 𝟙 I)).hom =
      (ρ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫ (unitorsAgreeStep₂ (B := B)).hom :=
    rightUnitor_naturality (unitorsAgreeStep₂ (B := B)).hom
  -- the left triangle of `U ⊗ L_I`
  have triL := whiskerLeftEquiv_left_triangle I (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I)
  have hLT : leftZigzag (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom (whiskerLeftEquivCounit I (lunitCounit I)).hom =
      (λ_ (𝟙 I ⊗ₘ lunit I)).hom ≫ (ρ_ (𝟙 I ⊗ₘ lunit I)).inv := by
    rw [← triL]
    simp only [leftZigzag]
    bicategory
  -- `μ̂` solved along `a•` is `μ` again
  have hμ : (varTgtFirst (assocUnit I I I).symm (middleTwoUnitorMirror (B := B) I I)).symm = middleTwoUnitor I I := by
    apply Iso.ext_inv
    have h := varTgtFirst_varSrcFirst_cancel (assocUnit I I I) (assocCounit I I I) (assocCounit_inv_assocUnit_inv_right I I I)
      (middleTwoUnitor (B := B) I I).inv
    simpa only [middleTwoUnitorMirror, varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc] using h
  -- both sides as right cancellations
  have hL : (b₂aTriv β).hom = Bicategory.rightCancel (whiskerLeftEquivUnit I (lunitUnitI (B := B)))
      ((braidNat (lunit I) (𝟙 I)).inv ≫ (lunit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (ρ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫
        (unitorsAgreeStep₂ (B := B)).hom ≫ (middleTwoUnitor I I).hom) := by
    simp only [b₂aTriv, braidTensorUnitLeftTriv, braidTensorUnitLeftIso, tauIsoAssoc, varSrcLast, Bicategory.rightCancel,
      bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hR : (b₂'āTrivMirror β).hom = Bicategory.rightCancel (whiskerLeftEquivUnit I (runitUnitI (B := B)))
      ((braidNat (runit I) (𝟙 I)).inv ≫ (runit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (ρ_ (runit I ⊗ₘ 𝟙 I)).hom ≫
        (middleTwoUnitor I I).hom ≫ assoc I I I ◁ (unitorsAgreeStep₂Mirror (B := B)).inv) := by
    simp only [b₂'āTrivMirror, braidTensorUnitRightTrivMirror, braidTensorUnitRightIsoMirror, tauIsoAssocInvMirror, hμ, varSrcLast,
      Bicategory.rightCancel, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  ext
  rw [hL, hR]
  refine (Bicategory.rightCancel_eq_of_whiskerLeft_comm _ (whiskerLeftEquivCounit I (lunitCounit I)) hLT _ W _ _ ?_).symm
  calc ((braidNat (lunit I) (𝟙 I)).inv ≫ (lunit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (ρ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫
          (unitorsAgreeStep₂ (B := B)).hom ≫ (middleTwoUnitor I I).hom) ≫ assoc I I I ◁ W.hom
      = (braidNat (lunit I) (𝟙 I)).inv ≫ (lunit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ ((ρ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫ (unitorsAgreeStep₂ (B := B)).hom) ≫
          (middleTwoUnitor I I).hom ≫ assoc I I I ◁ W.hom := by
        simp only [Category.assoc]
    _ = (braidNat (lunit I) (𝟙 I)).inv ≫ ((lunit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (unitorsAgreeStep₂ (B := B)).hom ▷ 𝟙 (I ⊗ I)) ≫
          (ρ_ (runit I ⊗ₘ 𝟙 I)).hom ≫ (middleTwoUnitor I I).hom ≫ assoc I I I ◁ W.hom := by
        rw [← hρ]; simp only [Category.assoc]
    _ = ((braidNat (lunit I) (𝟙 I)).inv ≫ (unitorsAgreeStep₂ (B := B)).hom ▷ braid I I) ≫ (runit I ⊗ₘ 𝟙 I) ◁ β.hom ≫
          (ρ_ (runit I ⊗ₘ 𝟙 I)).hom ≫ (middleTwoUnitor I I).hom ≫ assoc I I I ◁ W.hom := by
        rw [ex]; simp only [Category.assoc]
    _ = braid (I ⊗ I) I ◁ W.hom ≫ (braidNat (runit I) (𝟙 I)).inv ≫ (runit I ⊗ₘ 𝟙 I) ◁ β.hom ≫ (ρ_ (runit I ⊗ₘ 𝟙 I)).hom ≫
          (middleTwoUnitor I I).hom ≫ assoc I I I ◁ (unitorsAgreeStep₂Mirror (B := B)).inv := by
        rw [← key₁, hW']; simp only [Category.assoc]

end Shuffle22

end Cattrace.BraidedMonoidalBicategory
