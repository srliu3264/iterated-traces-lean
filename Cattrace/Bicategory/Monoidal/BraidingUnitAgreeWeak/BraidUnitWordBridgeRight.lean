import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivializationMirror
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2LeanMirror
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HWAt
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.EquivalenceCancelTransport

/-!
# The stock bridge at `b_{I,I⊗I}`: the R-built trivialisation is the L-built one

G3 hand PX, 2026-12-02, for Prefix°, Suffix° of the upper swaps residue (Σ°) (instances of DAG node `lem_three_block_cyclic_shift_compat_weak`).
For every `β : b_{I,I} ≅ U`, the trivialisation `Shuffle22.b₂aTrivMirror β : b_{I,I⊗I} ≅ a•` built through `R_I` (`BraidUnitWordTrivializationMirror`)
equals BU's `Shuffle22.b₂'āTriv β` built through `L_I` (`Shuffle22HWAt`, `BraidUnitWordTrivialization`). With it the class-zero fact of the lower side
at this letter (`hexR_unit_eq_stock`) holds for the R-stock, which is the stock the unit cells of the Mirror side produce.

**Proof.** Both sides are right cancellations (`Bicategory.rightCancel`): the L-built one along `L_I ⊗ U` of
`Φ_L = b_{(U,L_I)}⁻¹ ; (U ⊗ L_I) ◁ β ; μ̂ ; a• ◁ θ₂⁻¹ : b_{I,I⊗I} ⊙ (L_I ⊗ U) ⟶ a• ⊙ (L_I ⊗ U)`, the R-built one along `R_I ⊗ U` of
`Φ_R = b_{(U,R_I)}⁻¹ ; (U ⊗ R_I) ◁ β ; θ₂° ; μ̂` (unfold; coherence), with `μ̂ = middleTwoUnitorMirror I I`, `θ₂ = unitorsAgreeStep₂`,
`θ₂° = unitorsAgreeStep₂Mirror`. They correspond under `θ₂ : L_I ⊗ U ≅ R_I ⊗ U`: `θ₂ = υ_I ⊗ U` (T2 at `I`) and the naturality of `b` in the 2-cell `υ_I`
(`braidNat_natural`) give `b_{I,I⊗I} ◁ θ₂ ; b_{(U,R_I)}⁻¹ = b_{(U,L_I)}⁻¹ ; (U ⊗ υ_I) ▷ b`; `U ⊗ υ_I` passes `β` by the interchange law and the unitor, and
cancels against `θ₂° = U ⊗ υ_I⁻¹` (the mirror of T2 at `I`, `unitorsAgreeStep₂_eq_map₂Iso_mirror`). Right cancellations of corresponding cells along
isomorphic equivalences agree (`rightCancel_eq_of_whiskerLeft_comm`, with the left triangle of `L_I ⊗ U`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

namespace Shuffle22

/-- **BR2.** The R-built trivialisation of `b_{I,I⊗I}` is the L-built one, for every `β`. -/
theorem b₂aTrivMirror_eq_b₂'āTriv (β : braid I I ≅ 𝟙 (I ⊗ I)) : b₂aTrivMirror β = b₂'āTriv β := by
  -- `W = U ⊗ υ_I : U ⊗ L_I ≅ U ⊗ R_I`; `θ₂° = W⁻¹` (mirror of T2 at `I`), `θ₂ = υ_I ⊗ U` (T2 at `I`)
  let W : (𝟙 I ⊗ₘ lunit I) ≅ (𝟙 I ⊗ₘ runit I) := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) unitorsAgreeIso)
  have hW : (unitorsAgreeStep₂Mirror (B := B)).hom = W.inv := by
    rw [unitorsAgreeStep₂Mirror_hom_eq]; rfl
  have hnat : W.hom ▷ braid I I ≫ (braidNat (𝟙 I) (runit I)).hom =
      (braidNat (𝟙 I) (lunit I)).hom ≫ braid I (I ⊗ I) ◁ (unitorsAgreeStep₂ (B := B)).hom := by
    have h := braidNat_natural (B := B) (𝟙 (𝟙 I)) (unitorsAgree (B := B))
    rw [map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom] at h
    exact h
  have key₁ : braid I (I ⊗ I) ◁ (unitorsAgreeStep₂ (B := B)).hom ≫ (braidNat (𝟙 I) (runit I)).inv =
      (braidNat (𝟙 I) (lunit I)).inv ≫ W.hom ▷ braid I I := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  have ex := whisker_exchange W.hom β.hom
  have hρ : W.hom ▷ 𝟙 (I ⊗ I) ≫ (ρ_ (𝟙 I ⊗ₘ runit I)).hom = (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫ W.hom :=
    rightUnitor_naturality W.hom
  -- the left triangle of `L_I ⊗ U`
  have triL := whiskerRightEquiv_left_triangle (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I) I
  have hLT : leftZigzag (whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom (whiskerRightEquivCounit (lunitCounit I) I).hom =
      (λ_ (lunit I ⊗ₘ 𝟙 I)).hom ≫ (ρ_ (lunit I ⊗ₘ 𝟙 I)).inv := by
    rw [← triL]
    simp only [leftZigzag]
    bicategory
  have hμ : (varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).symm = middleTwoUnitorMirror (B := B) I I := rfl
  -- both sides as right cancellations
  have hL : (b₂'āTriv β).hom = Bicategory.rightCancel (whiskerRightEquivUnit (lunitUnitI (B := B)) I)
      ((braidNat (𝟙 I) (lunit I)).inv ≫ (𝟙 I ⊗ₘ lunit I) ◁ β.hom ≫ (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫
        (middleTwoUnitorMirror I I).hom ≫ assocInv I I I ◁ (unitorsAgreeStep₂ (B := B)).inv) := by
    simp only [b₂'āTriv, braidTensorUnitRightTriv, braidTensorUnitRightIso, tauIsoAssocInv, hμ, varSrcLast, Bicategory.rightCancel,
      bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hR : (b₂aTrivMirror β).hom = Bicategory.rightCancel (whiskerRightEquivUnit (runitUnitI (B := B)) I)
      ((braidNat (𝟙 I) (runit I)).inv ≫ (𝟙 I ⊗ₘ runit I) ◁ β.hom ≫ (ρ_ (𝟙 I ⊗ₘ runit I)).hom ≫
        (unitorsAgreeStep₂Mirror (B := B)).hom ≫ (middleTwoUnitorMirror I I).hom) := by
    simp only [b₂aTrivMirror, braidTensorUnitLeftTrivMirror, braidTensorUnitLeftIsoMirror, tauIsoAssocMirror, varSrcLast,
      Bicategory.rightCancel, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  ext
  rw [hL, hR]
  refine (Bicategory.rightCancel_eq_of_whiskerLeft_comm _ (whiskerRightEquivCounit (lunitCounit I) I) hLT _
    (unitorsAgreeStep₂ (B := B)) _ _ ?_).symm
  calc ((braidNat (𝟙 I) (lunit I)).inv ≫ (𝟙 I ⊗ₘ lunit I) ◁ β.hom ≫ (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫
          (middleTwoUnitorMirror I I).hom ≫ assocInv I I I ◁ (unitorsAgreeStep₂ (B := B)).inv) ≫
        assocInv I I I ◁ (unitorsAgreeStep₂ (B := B)).hom
      = (braidNat (𝟙 I) (lunit I)).inv ≫ (𝟙 I ⊗ₘ lunit I) ◁ β.hom ≫ ((ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫ W.hom) ≫ W.inv ≫
          (middleTwoUnitorMirror I I).hom := by
        simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    _ = (braidNat (𝟙 I) (lunit I)).inv ≫ ((𝟙 I ⊗ₘ lunit I) ◁ β.hom ≫ W.hom ▷ 𝟙 (I ⊗ I)) ≫ (ρ_ (𝟙 I ⊗ₘ runit I)).hom ≫ W.inv ≫
          (middleTwoUnitorMirror I I).hom := by
        rw [← hρ]; simp only [Category.assoc]
    _ = ((braidNat (𝟙 I) (lunit I)).inv ≫ W.hom ▷ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ◁ β.hom ≫ (ρ_ (𝟙 I ⊗ₘ runit I)).hom ≫ W.inv ≫
          (middleTwoUnitorMirror I I).hom := by
        rw [ex]; simp only [Category.assoc]
    _ = braid I (I ⊗ I) ◁ (unitorsAgreeStep₂ (B := B)).hom ≫ (braidNat (𝟙 I) (runit I)).inv ≫ (𝟙 I ⊗ₘ runit I) ◁ β.hom ≫
          (ρ_ (𝟙 I ⊗ₘ runit I)).hom ≫ (unitorsAgreeStep₂Mirror (B := B)).hom ≫ (middleTwoUnitorMirror I I).hom := by
        rw [← key₁, hW]; simp only [Category.assoc]

end Shuffle22

end Cattrace.BraidedMonoidalBicategory
