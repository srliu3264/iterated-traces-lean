import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotCarryPentagon

/-!
# The carry of a right insertion through the regroup nest (block (25, 1) of `gamma1Slot_eq`, side A, the primed regroup end)

Generic lemmas of G3 worker a0426 for E5' (`τ25c'_eq`, DAG node `lem_gamma1_slot_eq_block_25_ref_prime`). Namespace
`Cattrace.MonoidalBicategory`.

* Section `IsoTools` (`[BraidedMonoidalBicategory C]`): `whiskerLeftIso_whiskerRightIso_cancel_assoc`,
  `whiskerRightIso_whiskerLeftIso_cancel_assoc` (an iso and its inverse, whiskered the two ways round, cancel across the
  associator), `whiskerLeftIso_exchange_whiskerRightIso_core`, `_assoc` (whisker exchange of a square on the right part of a
  word with an iso of its left part, written with the separating associators).
* Section `NestCarry` (`[SyllepticMonoidalBicategory B]`): `unnestTower X Y Z S` (the tower of two single un-nestings, the
  right-hand side of `srcNestRightIns_symm_eq` for any inserted word), `srcNestRightIns' z₁ z₂ r S` (the nested right insertion of
  any inserted word `S : I ⟶ V₁ ⊗ V₂`; `Hex25Unit`'s is restricted to `V = z₁ ⊗ z₂`) with (SR') `srcNestRightIns'_symm_eq`,
  `srcNestRightIns'_eq`; **(C1)** `slotKappa_srcAt_unnest_eq X Y Z S`: the slot carry of the right insertion
  `runitInv Z ≫ (𝟙 Z ⊗ₘ S)` across `assoc X Y Z`, between the un-nesting at the top and the two-level un-nesting read backwards,
  is the top carry `srcBottomPastR S (assoc X Y Z)` conjugated by the pentagonator (from `slotKappa_comp`, (a-id)
  `slotKappa_runitInv_eq`, (b-id) `slotKappa_whiskerLeft_pentagonator_eq`); `slotKappa_srcAt_unnest_step1` (its first step),
  `slotKappa_srcAt_eq` ((C1) solved for the slot carry); `tlComp₂₂_srcBottomPastR_eq` (`topInsertUnnest_conj` solved for the
  whiskered top carry); `unnestStep X h` (one level of the un-nesting tower), `unnestTower_eq_unnestStep`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section IsoTools

variable {C : Type u} [Bicategory.{w, v} C] [BraidedMonoidalBicategory C]

omit [BraidedMonoidalBicategory C] in
/-- A right-whiskered iso inside a left whiskering cancels its inverse, whiskered the other way round, across the
associator. -/
theorem whiskerLeftIso_whiskerRightIso_cancel_assoc {a b c d : C} (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ≅ g') (h : c ⟶ d)
    {k : a ⟶ d} (κ : (f ≫ g) ≫ h ≅ k) :
    whiskerLeftIso f (whiskerRightIso θ h) ≪≫ (α_ f g' h).symm ≪≫ whiskerRightIso (whiskerLeftIso f θ.symm) h ≪≫ κ =
      (α_ f g h).symm ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_hom_inv, id_whiskerRight,
    Category.id_comp]

omit [BraidedMonoidalBicategory C] in
/-- The mirror: a left-whiskered iso inside a right whiskering cancels its inverse across the associator. -/
theorem whiskerRightIso_whiskerLeftIso_cancel_assoc {a b c d : C} (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ≅ g') (h : c ⟶ d)
    {k : a ⟶ d} (κ : f ≫ (g ≫ h) ≅ k) :
    whiskerRightIso (whiskerLeftIso f θ) h ≪≫ α_ f g' h ≪≫ whiskerLeftIso f (whiskerRightIso θ.symm h) ≪≫ κ =
      α_ f g h ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight, whiskerLeft_id,
    Category.id_comp]

/-- Whisker exchange of a square `M` on the right part of a word with an iso `φ` of its left part, written with the
associators that separate them (core form). -/
theorem whiskerLeftIso_exchange_whiskerRightIso_core {a₀ a₁ a₁' a₂ a₃ a₃' a₄ : C} {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂}
    {f' : a₀ ⟶ a₁'} {g' : a₁' ⟶ a₂} (φ : f ≫ g ≅ f' ≫ g') {u : a₂ ⟶ a₃} {v : a₃ ⟶ a₄} {s : a₂ ⟶ a₃'} {b : a₃' ⟶ a₄}
    (M : u ≫ v ≅ s ≫ b) :
    whiskerLeftIso f (whiskerLeftIso g M) ≪≫ whiskerLeftIso f (α_ g s b).symm ≪≫ (α_ f (g ≫ s) b).symm ≪≫
        whiskerRightIso (α_ f g s).symm b ≪≫ whiskerRightIso (whiskerRightIso φ s) b ≪≫
        whiskerRightIso (α_ f' g' s) b ≪≫ α_ f' (g' ≫ s) b ≪≫ whiskerLeftIso f' (α_ g' s b) =
      whiskerLeftIso f (α_ g u v).symm ≪≫ (α_ f (g ≫ u) v).symm ≪≫ whiskerRightIso (α_ f g u).symm v ≪≫
        whiskerRightIso (whiskerRightIso φ u) v ≪≫ whiskerRightIso (α_ f' g' u) v ≪≫ α_ f' (g' ≫ u) v ≪≫
        whiskerLeftIso f' (α_ g' u v) ≪≫ whiskerLeftIso f' (whiskerLeftIso g' M) := by
  have h1 : whiskerLeftIso f (whiskerLeftIso g M) ≪≫ whiskerLeftIso f (α_ g s b).symm ≪≫ (α_ f (g ≫ s) b).symm ≪≫
        whiskerRightIso (α_ f g s).symm b ≪≫ whiskerRightIso (whiskerRightIso φ s) b ≪≫
        whiskerRightIso (α_ f' g' s) b ≪≫ α_ f' (g' ≫ s) b ≪≫ whiskerLeftIso f' (α_ g' s b) =
      (α_ f g (u ≫ v)).symm ≪≫ whiskerLeftIso (f ≫ g) M ≪≫ whiskerRightIso φ (s ≫ b) ≪≫ α_ f' g' (s ≫ b) := by
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have h2 : whiskerLeftIso f (α_ g u v).symm ≪≫ (α_ f (g ≫ u) v).symm ≪≫ whiskerRightIso (α_ f g u).symm v ≪≫
        whiskerRightIso (whiskerRightIso φ u) v ≪≫ whiskerRightIso (α_ f' g' u) v ≪≫ α_ f' (g' ≫ u) v ≪≫
        whiskerLeftIso f' (α_ g' u v) ≪≫ whiskerLeftIso f' (whiskerLeftIso g' M) =
      (α_ f g (u ≫ v)).symm ≪≫ whiskerRightIso φ (u ≫ v) ≪≫ whiskerLeftIso (f' ≫ g') M ≪≫ α_ f' g' (s ≫ b) := by
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  rw [h1, h2, whiskerLeftIso_whiskerRightIso_exchange_assoc]

/-- `whiskerLeftIso_exchange_whiskerRightIso_core` with a continuation. -/
theorem whiskerLeftIso_exchange_whiskerRightIso_assoc {a₀ a₁ a₁' a₂ a₃ a₃' a₄ : C} {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂}
    {f' : a₀ ⟶ a₁'} {g' : a₁' ⟶ a₂} (φ : f ≫ g ≅ f' ≫ g') {u : a₂ ⟶ a₃} {v : a₃ ⟶ a₄} {s : a₂ ⟶ a₃'} {b : a₃' ⟶ a₄}
    (M : u ≫ v ≅ s ≫ b) {k : a₀ ⟶ a₄} (κ : f' ≫ (g' ≫ (s ≫ b)) ≅ k) :
    whiskerLeftIso f (whiskerLeftIso g M) ≪≫ whiskerLeftIso f (α_ g s b).symm ≪≫ (α_ f (g ≫ s) b).symm ≪≫
        whiskerRightIso (α_ f g s).symm b ≪≫ whiskerRightIso (whiskerRightIso φ s) b ≪≫
        whiskerRightIso (α_ f' g' s) b ≪≫ α_ f' (g' ≫ s) b ≪≫ whiskerLeftIso f' (α_ g' s b) ≪≫ κ =
      whiskerLeftIso f (α_ g u v).symm ≪≫ (α_ f (g ≫ u) v).symm ≪≫ whiskerRightIso (α_ f g u).symm v ≪≫
        whiskerRightIso (whiskerRightIso φ u) v ≪≫ whiskerRightIso (α_ f' g' u) v ≪≫ α_ f' (g' ≫ u) v ≪≫
        whiskerLeftIso f' (α_ g' u v) ≪≫ whiskerLeftIso f' (whiskerLeftIso g' M) ≪≫ κ := by
  simpa only [Iso.trans_assoc] using congrArg (· ≪≫ κ) (whiskerLeftIso_exchange_whiskerRightIso_core φ M)

end IsoTools

section NestCarry

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The tower of two single un-nestings (the right-hand side of `srcNestRightIns_symm_eq`, for any inserted word). -/
abbrev unnestTower (X Y Z : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (runitInv Z ≫ (𝟙 Z ⊗ₘ S))) ≅
      runitInv (X ⊗ (Y ⊗ Z)) ≫ ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ S) ≫ srcNest X Y Z (V₁ ⊗ V₂)) :=
  tlWhisk X (topInsertUnnest' Y Z S) ≪≫
    tlComp₁₂ X (α_ (runitInv (Y ⊗ Z)) (𝟙 (Y ⊗ Z) ⊗ₘ S) (assoc Y Z (V₁ ⊗ V₂))).symm ≪≫
    whiskerRightIso (topInsertUnnest' X (Y ⊗ Z) S) (𝟙 X ⊗ₘ assoc Y Z (V₁ ⊗ V₂)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (X ⊗ (Y ⊗ Z))) (α_ _ _ _)

/-- The nested right insertion of any inserted word `S : I ⟶ V₁ ⊗ V₂` through the nest `(z₁, z₂, r)` (the body of
`srcNestRightIns`, freed from `V = z₁ ⊗ z₂`). -/
def srcNestRightIns' (z₁ z₂ r : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    (runitInv (z₁ ⊗ (z₂ ⊗ r)) ≫ (𝟙 (z₁ ⊗ (z₂ ⊗ r)) ⊗ₘ S)) ≫ srcNest z₁ z₂ r (V₁ ⊗ V₂) ≅
      𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (runitInv r ≫ (𝟙 r ⊗ₘ S))) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (z₁ ⊗ (z₂ ⊗ r)))
      (compNat (slotKappa z₁ (z₂ ⊗ r) S) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r S))) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcNestRunitInv z₁ z₂ r) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 r ⊗ₘ S))) ≪≫
    tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ runitInv r) (𝟙 z₂ ⊗ₘ (𝟙 r ⊗ₘ S)) ≪≫
    tlWhisk z₁ (tensorLeftComp z₂ (runitInv r) (𝟙 r ⊗ₘ S))

/-- (SR') `srcNestRightIns_symm_eq` for any inserted word. -/
theorem srcNestRightIns'_symm_eq (z₁ z₂ r : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    (srcNestRightIns' z₁ z₂ r S).symm = unnestTower z₁ z₂ r S ≪≫ (α_ _ _ _).symm := by
  unfold unnestTower
  rw [topInsertUnnest'_eq_slotKappa, topInsertUnnest'_eq_slotKappa]
  unfold srcNestRightIns' srcNestRunitInv tlComp₁₂
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  unfold tlComp₂₂
  ext
  simp only [tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerRightIso, tlWhisk_whiskerLeftIso, tlWhisk_associator, compNat,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  conv_rhs => rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]
  bicategory

/-- Step 1 of (C1): the un-nesting at the top and the split of the carried insertion, regrouped so that the two slot
carries of `S` form the left-hand side of (b-id). -/
theorem slotKappa_srcAt_unnest_step1 (X Y Z : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    whiskerRightIso (topInsertUnnest' (X ⊗ Y) Z S).symm (assoc X Y (Z ⊗ (V₁ ⊗ V₂))) ≪≫
        slotKappa X Y (runitInv Z ≫ (𝟙 Z ⊗ₘ S)) ≪≫
        whiskerLeftIso (assoc X Y Z) (srcNestRightIns' X Y Z S).symm =
      α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv ((X ⊗ Y) ⊗ Z))
          (α_ _ _ _ ≪≫ compNat (slotKappa (X ⊗ Y) Z S) (slotKappa X Y (𝟙 Z ⊗ₘ S))) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫
            whiskerRightIso (runitInvTensor (X ⊗ Y) Z).symm (assoc X Y (Z ⊗ unitObj B)) ≪≫
            slotKappa X Y (runitInv Z)) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ S))) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assoc X Y Z)
          (tlComp₂₁ X (tensorLeftComp Y (runitInv Z) (𝟙 Z ⊗ₘ S)) ≪≫ (srcNestRightIns' X Y Z S).symm) := by
  rw [topInsertUnnest'_eq_slotKappa, slotKappa_comp]
  ext
  simp only [compNat, squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  bicategory

/-- **(C1)** -/
theorem slotKappa_srcAt_unnest_eq (X Y Z : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    whiskerRightIso (topInsertUnnest' (X ⊗ Y) Z S).symm (assoc X Y (Z ⊗ (V₁ ⊗ V₂))) ≪≫
        slotKappa X Y (runitInv Z ≫ (𝟙 Z ⊗ₘ S)) ≪≫
        whiskerLeftIso (assoc X Y Z) (srcNestRightIns' X Y Z S).symm =
      α_ _ _ _ ≪≫ whiskerLeftIso (runitInv ((X ⊗ Y) ⊗ Z)) (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerLeftIso (runitInv ((X ⊗ Y) ⊗ Z) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ S)) (pentagonator X Y Z (V₁ ⊗ V₂)).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPastR S (assoc X Y Z)).symm (srcNest X Y Z (V₁ ⊗ V₂)) ≪≫ α_ _ _ _ := by
  rw [slotKappa_srcAt_unnest_step1, ← slotKappa_whiskerLeft_pentagonator_eq, slotKappa_runitInv_eq]
  unfold srcNestRightIns' tlComp₂₁ srcBottomPastR
  set M := compNat (slotKappa X (Y ⊗ Z) S) (whiskerNatLeft (𝟙 X) (slotKappa Y Z S)) with hM
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm'', whiskerRightIso_symm'', Iso.trans_assoc,
    Iso.self_symm_id_assoc, Iso.symm_self_id_assoc, whiskerRightIso_symm_self_assoc,
    whiskerLeftIso_trans', whiskerRightIso_trans',
    compNat]
  rw [whiskerLeftIso_whiskerRightIso_cancel_assoc, whiskerRightIso_whiskerLeftIso_cancel_assoc,
    whiskerLeftIso_exchange_whiskerRightIso_assoc, ← whiskerLeftIso_symm'' (runitInv (X ⊗ (Y ⊗ Z))) M,
    whiskerLeftIso_self_symm_assoc (assoc X Y Z) (whiskerLeftIso (runitInv (X ⊗ (Y ⊗ Z))) M)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- (C1) solved for the slot carry. -/
theorem slotKappa_srcAt_eq (X Y Z : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    slotKappa X Y (runitInv Z ≫ (𝟙 Z ⊗ₘ S)) =
      whiskerRightIso (topInsertUnnest' (X ⊗ Y) Z S) (assoc X Y (Z ⊗ (V₁ ⊗ V₂))) ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv ((X ⊗ Y) ⊗ Z)) (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerLeftIso (runitInv ((X ⊗ Y) ⊗ Z) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ S)) (pentagonator X Y Z (V₁ ⊗ V₂)).symm ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (srcBottomPastR S (assoc X Y Z)).symm (srcNest X Y Z (V₁ ⊗ V₂)) ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (assoc X Y Z) (srcNestRightIns' X Y Z S) := by
  rw [← slotKappa_srcAt_unnest_eq]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

theorem srcNestRightIns'_eq (z₁ z₂ r : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    srcNestRightIns' z₁ z₂ r S = α_ _ _ _ ≪≫ (unnestTower z₁ z₂ r S).symm := by
  rw [← Iso.symm_symm_eq (srcNestRightIns' z₁ z₂ r S), srcNestRightIns'_symm_eq, Iso.trans_symm, Iso.symm_symm_eq]

/-- `topInsertUnnest_conj` solved for the whiskered top carry. -/
theorem tlComp₂₂_srcBottomPastR_eq (X : B) {Y Y' V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) (g : Y ⟶ Y') :
    tlComp₂₂ X (srcBottomPastR S g) =
      whiskerLeftIso (𝟙 X ⊗ₘ g) (α_ _ _ _ ≪≫ (topInsertUnnest' X Y' S).symm).symm ≪≫
        compNat (srcBottomPastR S (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (V₁ ⊗ V₂))) ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' X Y S).symm) (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (V₁ ⊗ V₂))) := by
  rw [← topInsertUnnest_conj]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc,
    inv_hom_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- One level of the un-nesting tower: the un-nesting `h` of the letter under `Y₀`, whiskered by `X`, then the un-nesting of
the insertion from `Y₀ ⊗ Y` to `X ⊗ (Y₀ ⊗ Y)`. -/
def unnestStep (X : B) {Y₀ Y Y' : B} {V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G : Y ⟶ Y'} {L : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'}
    (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) :
    𝟙 X ⊗ₘ (𝟙 Y₀ ⊗ₘ G) ≅
      runitInv (X ⊗ (Y₀ ⊗ Y)) ≫ ((𝟙 (X ⊗ (Y₀ ⊗ Y)) ⊗ₘ S) ≫ (assoc X (Y₀ ⊗ Y) (V₁ ⊗ V₂) ≫ (𝟙 X ⊗ₘ L))) :=
  tlWhisk X h ≪≫ tlComp₁₂ X (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest' X (Y₀ ⊗ Y) S) (𝟙 X ⊗ₘ L) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (runitInv _) (α_ _ _ _)

theorem unnestTower_eq_unnestStep (X Y Z : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    unnestTower X Y Z S = unnestStep X (topInsertUnnest' Y Z S) := rfl

end NestCarry

end Cattrace.MonoidalBicategory
