import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits

/-!
# The rows of `slotTopSinkPast_sinkSrc` (G3; the sibling of `slotPast_sinkSrc`)

`slotTopSinkPast Z E` is the pasting of the slot's pass `slotPast Z E` under the event `U ⊗ (U ⊗ E)` with the unit layer
`slotUnitPast Z` under `U ⊗ R` (`slotTopSinkPast_eq`, FuseLift); at the content `Z = F ⊙ S` the first splits by the landed
`slotPast_sinkSrc` and the second by `slotUnitPast_sinkSrc` here, into the unit forms `topSinkUnit F` (FuseLift) and the source
twin `topSrcUnit S`. The two bricks of the opened side split the same way: `sinkTopEmptyPast_eq` (FuseLift) and
`sinkSrcSwapAbove_eq` here. The square calculus (`squarePaste_conj_left`, `squarePaste_shift_mid`) moves the opening into the
squares, and `topSinkPast_assembly` (one whisker exchange) glues the four pieces. `TopSinkPast` then closes
`slotTopSinkPast_sinkSrc` with these rows.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

section SquareShapes

variable {C : Type u} [Bicategory.{w, v} C]

/-- An iso of the left vertical of a pasted square pulls into the first square. -/
theorem squarePaste_conj_left {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w w₀ : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (ψ : w ≅ w₀) :
    squarePaste σ τ ≪≫ whiskerRightIso ψ (a' ≫ b') = squarePaste (σ ≪≫ whiskerRightIso ψ a') τ := by
  ext
  simp only [squarePaste, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  rw [associator_naturality_left]

/-- An iso of the middle vertical of a pasted square passes from the first square to the second. -/
theorem squarePaste_shift_mid {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' w'₀ : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (φ : w' ≅ w'₀) (σ : a ≫ w'₀ ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a φ ≪≫ σ) τ = squarePaste σ (τ ≪≫ whiskerRightIso φ b') := by
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  rw [associator_inv_naturality_middle_assoc]

/-- **The assembly of a top-sink slot move at a two-event content.** The pasting of the two split layers (the event layer
`σ₁ ; σ₂`, the unit layer `τ₁ ; τ₂`) is the two bricks `(t⁻¹ ; τ₁ ; σ₁) ▷ S` and `k' ◁ (τ₂ ; σ₂ ; t)`: one whisker exchange
(`σ₁` against `τ₂`, on disjoint factors) and coherence. -/
theorem topSinkPast_assembly {X₀ X₁ X₂ I₀ W : C} {E'' : X₀ ⟶ X₁} {RU : X₁ ⟶ X₂} {A : X₀ ⟶ X₂} (t : E'' ≫ RU ≅ A)
    {F : X₂ ⟶ I₀} {S : I₀ ⟶ X₂} {k : X₁ ⟶ I₀} {l : I₀ ⟶ X₁} {k' : X₀ ⟶ W} {l' : W ⟶ X₀} {e : W ⟶ I₀}
    (τ₁ : RU ≫ F ≅ k) (τ₂ : S ≅ l ≫ RU) (σ₁ : E'' ≫ k ≅ k' ≫ e) (σ₂ : e ≫ l ≅ l' ≫ E'') :
    whiskerRightIso t.symm (F ≫ S) ≪≫
      squarePaste ((α_ _ _ _).symm ≪≫ whiskerRightIso σ₁ l ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso k' σ₂ ≪≫ (α_ _ _ _).symm)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso τ₁ S ≪≫ whiskerLeftIso k τ₂ ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso (k' ≫ l') t =
    Iso.refl (A ≫ (F ≫ S)) ≪⊗≫
      whiskerRightIso (whiskerRightIso t.symm F ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E'' τ₁ ≪≫ σ₁) S ≪⊗≫
      whiskerLeftIso k' (whiskerLeftIso e τ₂ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso σ₂ RU ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso l' t) ≪⊗≫
      Iso.refl ((k' ≫ l') ≫ A) := by
  ext
  simp only [squarePaste_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ t.inv ▷ (F ≫ S) ⊗≫ E'' ◁ τ₁.hom ▷ S ⊗≫ ((E'' ≫ k) ◁ τ₂.hom ≫ σ₁.hom ▷ (l ≫ RU)) ⊗≫
        k' ◁ σ₂.hom ▷ RU ⊗≫ (k' ≫ l') ◁ t.hom := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

end SquareShapes

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `R•_I ⊙ R_I ≅ U_I` (the counit of the adjoint equivalence `R` at `I`, with its type written out: the form `rw`/`simp` read). -/
abbrev runitCounitIsoI : runitInv (unitObj B) ≫ runit (unitObj B) ≅ 𝟙 (unitObj B) :=
  Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)

theorem lunitIsoRunitUnit_eq_fullMate :
    (lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)) =
      fullMate (lunitUnitIso' (unitObj B)).symm runitCounitIsoI.symm Swallowtail.lunitInvIsoRunitInv := rfl

theorem lunitInvRunitCounit_eq :
    (lunitInvRunitCounit : lunitInv (unitObj B) ≫ runit (unitObj B) ≅ 𝟙 (unitObj B)) =
      whiskerRightIso Swallowtail.lunitInvIsoRunitInv (runit (unitObj B)) ≪≫ runitCounitIsoI := rfl

/-- The unit-object triangle: `R_I ≅ L_I` (`lunitIsoRunitUnit`) followed by `U_I ≅ L•_I ⊙ R_I` (`lunitInvRunitCounit`) inserted after
`L_I` is the unit `U_{I⊗I} ≅ L_I ⊙ L•_I` inserted before `R_I` (both are built from the same `Swallowtail.lunitInvIsoRunitInv`; a
cancellation). -/
theorem lunitIsoRunitUnit_lunitInvRunitCounit :
    lunitIsoRunitUnit.inv ≫ (ρ_ (lunit (unitObj B))).inv ≫ lunit (unitObj B) ◁ lunitInvRunitCounit.inv ≫
        (α_ (lunit (unitObj B)) (lunitInv (unitObj B)) (runit (unitObj B))).inv =
      (λ_ (runit (unitObj B))).inv ≫ (lunitUnitIso' (unitObj B)).hom ▷ runit (unitObj B) := by
  rw [lunitIsoRunitUnit_eq_fullMate, lunitInvRunitCounit_eq]
  simp only [fullMate, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_hom_inv_assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- `U_I ⊙ U_I ≅ L•_I ⊙ R_I`: the seam square of the source half of the unit layer at the empty rest (the twin of `lruSq`). -/
def lruSqInv : 𝟙 (unitObj B) ≫ 𝟙 (unitObj B) ≅ lunitInv (unitObj B) ≫ runit (unitObj B) :=
  λ_ _ ≪≫ lunitInvRunitCounit.symm

/-- The seam axiom of the unit layer: `lruSq` then `lruSqInv` is the unit swap of `L_I ⊙ L•_I ≅ U` past `R_I` (the form
`compNat_split` needs; `lunitIsoRunitUnit_lunitInvRunitCounit`). -/
theorem lruSq_lruSqInv :
    compNat (lruSq (B := B)) lruSqInv =
      (unitSwapIso (lunitUnitIso' (unitObj B)).symm (λ_ (𝟙 (unitObj B))).symm.symm (runit (unitObj B))).symm := by
  ext
  simp only [compNat_hom, lruSq, lruSqInv, unitSwapIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  calc _ = runit (unitObj B) ◁ (λ_ (𝟙 (unitObj B))).hom ≫ (ρ_ (runit (unitObj B))).hom ≫
        (lunitIsoRunitUnit.inv ≫ (ρ_ (lunit (unitObj B))).inv ≫ lunit (unitObj B) ◁ lunitInvRunitCounit.inv ≫
          (α_ (lunit (unitObj B)) (lunitInv (unitObj B)) (runit (unitObj B))).inv) := by
        bicategory
    _ = _ := by rw [lunitIsoRunitUnit_lunitInvRunitCounit]

/-- The source twin of `topSinkUnit`: the bare source `S` on the pair is the source inserted at the empty rest `I` followed by the
right unitor of the top pair (`L•_I ⊙ R_I ≅ U_I`, the naturality of `R` at `S`, the unit of `a`, Stay's `ρ` solved along `a•`). -/
def topSrcUnit {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : S ≅ srcEv S (unitObj B) ≫ (𝟙 z₁ ⊗ₘ runit z₂) :=
  (λ_ S).symm ≪≫ whiskerRightIso lunitInvRunitCounit.symm S ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv (unitObj B)) ((runitNat S).symm ≪≫
      whiskerLeftIso (S ⊗ₘ 𝟙 (unitObj B)) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit z₁ z₂ (unitObj B)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc z₁ z₂ (unitObj B)) (rightTwoUnitorAssocInv z₁ z₂)) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm

/-- `topSrcUnit` in the square calculus: the seam square, `R`'s naturality at `S` and the `ρ`-square of `a`. -/
theorem topSrcUnit_eq_compNat {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    topSrcUnit S = (λ_ S).symm ≪≫ whiskerLeftIso (𝟙 _) ((λ_ S).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ S).symm) ≪≫
      compNat lruSqInv (compNat (runitNat S).symm (rhoSqAssoc z₁ z₂)) := by
  ext
  simp only [topSrcUnit, lruSqInv, rhoSqAssoc, unitSq₃, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `topSinkUnit` in the square calculus (`tsuSq_eq_compNat` read off `tsuSq`). -/
theorem topSinkUnit_eq_compNat {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    topSinkUnit F = whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂) ((λ_ F).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ F).symm) ≪≫
      compNat (unitSq₁ y₁ y₂) (compNat (runitNat F).symm lruSq) ≪≫ ρ_ _ := by
  have h := tsuSq_eq_compNat F
  simp only [tsuSq] at h
  rw [← Iso.trans_assoc, ← h]
  ext; simp

/-- `runitNat_comp` for the inverse squares, in the form `compNat_split` takes. -/
theorem runitNat_symm_comp {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    (runitNat (E₁ ≫ E₂)).symm =
      whiskerLeftIso (runit R) (Iso.refl (E₁ ≫ E₂)).symm ≪≫ compNat (runitNat E₁).symm (runitNat E₂).symm ≪≫
        whiskerRightIso (tensorRightComp E₁ E₂ (unitObj B)) (runit R'') := by
  rw [runitNat_comp, Iso.trans_symm, compNat_symm_symm]
  ext; simp

/-- **The unit layer at the content `F ⊙ S`**: `slotUnitPast (F ⊙ S)` opened by `slotSinkSrc F S I` is `topSinkUnit F` then
`topSrcUnit S` (the twin of `slotPast_sinkSrc`: `runitNat_comp`, `compNat_split` with the seam axiom `lruSq_lruSqInv`). -/
theorem slotUnitPast_sinkSrc {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) :
    slotUnitPast (F ≫ S) ≪≫ whiskerRightIso (slotSinkSrc F S (unitObj B)) (𝟙 y₁ ⊗ₘ runit y₂) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (topSinkUnit F) S ≪≫
        whiskerLeftIso (sinkEv F (unitObj B)) (topSrcUnit S) ≪≫ (α_ _ _ _).symm := by
  rw [slotUnitPast_eq_clean, Iso.trans_assoc, slotSinkSrc_eq_splitSq, runitNat_symm_comp,
    compNat_split _ _ _ _ lruSq lruSqInv _ _ _ (λ_ (𝟙 (unitObj B))).symm lruSq_lruSqInv,
    topSinkUnit_eq_compNat, topSrcUnit_eq_compNat]
  ext
  simp only [splitSq, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left'_iso, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- `sinkSrcSwapAbove F' S` as the 2×3 grid of squares (the twin of `slotTopSinkPast_eq_compNat`): the columns `L•`, `S ⊗ U`, `a`
each pasted from the event layer (`lunitInvNaturality F'`, `blockInterchange S F'`, `slotKappa`) and the unit layer (`lruSqInv`,
`runitNat S`⁻¹, `unitSq₃`); the unit of `a` at `W` against `κ⁻` is `assocUnit_slotKappa`, and `R`'s naturality at `S` passes `L•`'s
at `F'` by one whisker exchange. -/
theorem sinkSrcSwapAbove_eq_compNat {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    sinkSrcSwapAbove F' S =
      whiskerRightIso (ρ_ F').symm S ≪≫
        whiskerLeftIso (F' ≫ 𝟙 (unitObj B)) ((λ_ S).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ S).symm) ≪≫
        compNat (squarePaste (lunitInvNaturality F') lruSqInv)
          (compNat (squarePaste (blockInterchange S F') (runitNat S).symm)
            (squarePaste (slotKappa z₁ z₂ F') (unitSq₃ z₁ z₂))) ≪≫
        whiskerLeftIso (srcEv S W) (whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ F')) (rightTwoUnitorAssocInv z₁ z₂) ≪≫
          tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ F') (runit z₂)) := by
  ext
  simp only [sinkSrcSwapAbove, topPairUnnest_eq, lruSqInv, unitSq₃, compNat_hom, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ F' ◁ lunitInvRunitCounit.inv ▷ S ⊗≫
        ((F' ≫ lunitInv (unitObj B)) ◁ (runitNat S).inv ≫
          (lunitInvNaturality F').hom ▷ ((S ⊗ₘ 𝟙 (unitObj B)) ≫ runit (z₁ ⊗ z₂))) ⊗≫
        lunitInv W ◁ (blockInterchange S F').hom ▷ runit (z₁ ⊗ z₂) ⊗≫
        lunitInv W ◁ (S ⊗ₘ 𝟙 W) ◁ (((assocUnit z₁ z₂ W).hom ▷ (𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ (α_ _ _ _).hom ≫
          assoc z₁ z₂ W ◁ (slotKappaInv z₁ z₂ F').inv) ▷ runit (z₁ ⊗ z₂)) ⊗≫
        (lunitInv W ≫ (S ⊗ₘ 𝟙 W) ≫ assoc z₁ z₂ W) ◁ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ F')) ◁ (rightTwoUnitorAssocInv z₁ z₂).hom ⊗≫
        (lunitInv W ≫ (S ⊗ₘ 𝟙 W) ≫ assoc z₁ z₂ W) ◁ (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ F') (runit z₂)).hom := by
        bicategory
    _ = _ := by
        rw [whisker_exchange, assocUnit_slotKappa]
        bicategory

/-- The unit layer of `sinkSrcSwapAbove` as one square under the empty event `U_I` (the twin of `slotUnitPast`'s compNat form). -/
def topSrcUnitSq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    𝟙 (unitObj B) ≫ S ≅ srcEv S (unitObj B) ≫ (𝟙 z₁ ⊗ₘ runit z₂) :=
  whiskerLeftIso (𝟙 _) ((λ_ S).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ S).symm) ≪≫
    compNat lruSqInv (compNat (runitNat S).symm (unitSq₃ z₁ z₂)) ≪≫
    whiskerLeftIso (srcEv S (unitObj B)) (rightTwoUnitorAssocInv z₁ z₂)

/-- `sinkSrcSwapAbove F' S` as the pasting of its two rows, `srcBottomPast S F'` and the unit layer (the twin of `slotTopSinkPast_eq`). -/
theorem sinkSrcSwapAbove_eq_squarePaste {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    sinkSrcSwapAbove F' S =
      whiskerRightIso (ρ_ F').symm S ≪≫ squarePaste (srcBottomPast S F') (topSrcUnitSq S) ≪≫
        whiskerLeftIso (srcEv S W) (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ F') (runit z₂)) := by
  rw [sinkSrcSwapAbove_eq_compNat, srcBottomPast_eq_compNat, topSrcUnitSq, squarePaste_whiskerLeft_mid,
    squarePaste_whiskerLeft_second', ← compNat_squarePaste, ← compNat_squarePaste]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]

/-- **The source brick split**: `sinkSrcSwapAbove F' S` is the unit form `topSrcUnit S` under `F'` followed by `srcBottomPast S F'`
(the twin of `sinkTopEmptyPast_eq`). -/
theorem sinkSrcSwapAbove_eq {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    sinkSrcSwapAbove F' S =
      whiskerLeftIso F' (topSrcUnit S) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPast S F') (𝟙 z₁ ⊗ₘ runit z₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcEv S W) (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ F') (runit z₂)) := by
  rw [sinkSrcSwapAbove_eq_squarePaste]
  ext
  simp only [squarePaste_hom, topSrcUnit, topSrcUnitSq, lruSqInv, unitSq₃, compNat_hom, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end MonoidalBicategory

end Cattrace
