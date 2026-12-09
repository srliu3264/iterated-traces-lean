import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs

/-! # `XiCoreL_S1Id_TailGlue`: the generic glue of the Tail assembly (G2 worker ad5f, 2026-10-27)

The shape of `xcLS1_tail`'s two sides over abstract 1-cells: the three Transport pieces (T), (U) (`xcLS1_tSegOf₃₉/₄₅`), the stage-4
bridges `gamma1S4Step51/52`, the bridges `xcLS1_bridge1/2` and the whisker shape `xcLS1_whiskerOf`, all unfolded to their
`whiskerLeftIso`/regrouping forms. One theorem, `xcLS1_tailG_main`, with three hypotheses `hΦ`, `hθ`, `hcore` that the concrete modules
prove (XiCoreL_S1Id_TailCells, TailTheta, TailCore); `xcLS1_tail` is its instance. Proof: bookkeeping over abstract 1-cells
(`whisker_exchange`, the naturality of the associators, the regroupings). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section Generic
variable {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ e : B}

omit [SymmetricMonoidalBicategory B] in
/-- The three-fold whisker regrouping of `xcLS1_whiskerOf`: a letter `f` moves out of the regroupings and the whiskered cell. -/
private theorem xcLS1_tailG_wlReg {a b c e : B} (f : a ⟶ b) {X X' : b ⟶ e} {Y Y' : b ⟶ c} {k : c ⟶ e} (ρ : X ≅ Y ≫ k) (η : Y ≅ Y')
    (ρ' : X' ≅ Y' ≫ k) :
    (whiskerLeftIso f ρ ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (whiskerLeftIso f η) k ≪≫ (whiskerLeftIso f ρ' ≪≫ (α_ _ _ _).symm).symm =
      whiskerLeftIso f (ρ ≪≫ whiskerRightIso η k ≪≫ ρ'.symm) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- Regrouping six factors, then whiskering by them, is whiskering by their composite ("plain-first" form). -/
private theorem xcLS1_tailG_regw₆ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    {R R' : a₆ ⟶ e} (η : R ≅ R') {l : a₀ ⟶ e} (m : (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))))) ≫ R' ≅ l) :
    xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ R ≪≫ (whiskerLeftIso (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))))) η ≪≫ m) =
      whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ η))))) ≪≫
        (xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ R' ≪≫ m) := by
  ext
  simp only [xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← cancel_mono m.inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- Whiskering by six factors, expanded through the regroupings ("expand" form). -/
private theorem xcLS1_tailG_regwE₆ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    {R R' : a₆ ⟶ e} (η : R ≅ R') {l : a₀ ⟶ e} (m : f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ R'))))) ≅ l) :
    whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆ η))))) ≪≫ m =
      xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ R ≪≫ (whiskerLeftIso (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))))) η ≪≫
        ((xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ R').symm ≪≫ m)) := by
  ext
  simp only [xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
  rw [← cancel_mono m.inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- The inverse regrouping of seven factors, then whiskering by them ("symm-first" form). -/
private theorem xcLS1_tailG_regwS₇ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (f₇ : a₆ ⟶ a₇) {R R' : a₇ ⟶ e} (η : R ≅ R') {l : a₀ ⟶ e} (m : f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (f₇ ≫ R')))))) ≅ l) :
    (xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ R).symm ≪≫
        (whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆
          (whiskerLeftIso f₇ η)))))) ≪≫ m) =
      whiskerLeftIso (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))))) η ≪≫ ((xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ R').symm ≪≫ m) := by
  ext
  simp only [xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
  rw [← cancel_mono m.inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- `xcLS1_tReg₇` with a last factor `Z` is `xcLS1_tReg₆` on `Z ≫ R` followed by the re-bracketing of `Z`. -/
private theorem xcLS1_tailG_split₇ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (Z : a₆ ⟶ a₇) (R : a₇ ⟶ e) :
    xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ Z R =
      xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ (Z ≫ R) ≪≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ Z).symm R) := by
  ext
  simp only [xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory_coherence

omit [SymmetricMonoidalBicategory B] in
/-- `xcLS1_tReg₈` with a last factor `Z` is `xcLS1_tReg₇` on `Z ≫ R` followed by the re-bracketing of `Z`. -/
private theorem xcLS1_tailG_split₈ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (f₇ : a₆ ⟶ a₇) (Z : a₇ ⟶ a₈) (R : a₈ ⟶ e) :
    xcLS1_tReg₈ f₁ f₂ f₃ f₄ f₅ f₆ f₇ Z R =
      xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ (Z ≫ R) ≪≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ Z).symm R) := by
  ext
  simp only [xcLS1_tReg₈, xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory_coherence

omit [SymmetricMonoidalBicategory B] in
/-- The associator against a nested whisker (inverse first). -/
private theorem xcLS1_tailG_assocNat {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') {l : a ⟶ d}
    (m : (f ≫ g) ≫ h' ≅ l) :
    (α_ f g h).symm ≪≫ (whiskerLeftIso (f ≫ g) η ≪≫ m) = whiskerLeftIso f (whiskerLeftIso g η) ≪≫ ((α_ f g h').symm ≪≫ m) := by
  ext; simp

omit [SymmetricMonoidalBicategory B] in
/-- The associator against a nested whisker (associator first). -/
private theorem xcLS1_tailG_assocNat' {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') {l : a ⟶ d}
    (m : f ≫ (g ≫ h') ≅ l) :
    α_ f g h ≪≫ (whiskerLeftIso f (whiskerLeftIso g η) ≪≫ m) = whiskerLeftIso (f ≫ g) η ≪≫ (α_ f g h' ≪≫ m) := by
  ext; simp

omit [SymmetricMonoidalBicategory B] in
/-- The exchange of a right-whiskered and a left-whiskered cell, in the right-nested form. -/
private theorem xcLS1_tailG_exch {a b c : B} {Y Y' : a ⟶ b} {T T' : b ⟶ c} (Φ : Y ≅ Y') (η : T ≅ T') {l : a ⟶ c}
    (m : Y' ≫ T' ≅ l) :
    whiskerRightIso Φ T ≪≫ (whiskerLeftIso Y' η ≪≫ m) = whiskerLeftIso Y η ≪≫ (whiskerRightIso Φ T' ≪≫ m) := by
  ext; simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whisker_exchange_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- The inverse regrouping of seven factors, then whiskering by them (no rest). -/
private theorem xcLS1_tailG_regwS₇' (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (f₇ : a₆ ⟶ a₇) {R R' : a₇ ⟶ e} (η : R ≅ R') :
    (xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ R).symm ≪≫
        whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ (whiskerLeftIso f₆
          (whiskerLeftIso f₇ η)))))) =
      whiskerLeftIso (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))))) η ≪≫ (xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ R').symm := by
  ext
  simp only [xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- The inverse of `xcLS1_tReg₈` with a last factor `Z`: the re-bracketing of `Z` back, then the inverse of `xcLS1_tReg₇` on `Z ≫ R`. -/
private theorem xcLS1_tailG_split₈' (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (f₇ : a₆ ⟶ a₇) (Z : a₇ ⟶ a₈) (R : a₈ ⟶ e) :
    (xcLS1_tReg₈ f₁ f₂ f₃ f₄ f₅ f₆ f₇ Z R).symm =
      whiskerRightIso (xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ Z) R ≪≫ (α_ _ _ _ ≪≫ (xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ f₇ (Z ≫ R)).symm) := by
  ext
  simp only [xcLS1_tReg₈, xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv, whiskerRightIso_hom]
  bicategory_coherence

omit [SymmetricMonoidalBicategory B] in
/-- A right-whiskered iso cancels its inverse in a right-nested chain. -/
private theorem xcLS1_tailG_wrCancel {a b c : B} {f g : a ⟶ b} (e : f ≅ g) (k : b ⟶ c) {l : a ⟶ c} (m : g ≫ k ≅ l) :
    whiskerRightIso e.symm k ≪≫ (whiskerRightIso e k ≪≫ m) = m := by
  ext; simp

omit [SymmetricMonoidalBicategory B] in
/-- The regrouping nest of `xcLS1_whiskerOf` on seven factors is `xcLS1_tReg₇`. -/
private theorem xcLS1_tailG_nest₇ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (Z : a₆ ⟶ a₇) (R : a₇ ⟶ e) :
    ((whiskerLeftIso f₁ ((whiskerLeftIso f₂ ((whiskerLeftIso f₃ ((whiskerLeftIso f₄ ((whiskerLeftIso f₅ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm) : f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (Z ≫ R)))))) ≅ _) = xcLS1_tReg₇ f₁ f₂ f₃ f₄ f₅ f₆ Z R := rfl

omit [SymmetricMonoidalBicategory B] in
/-- The regrouping nest of `xcLS1_whiskerOf` on eight factors is `xcLS1_tReg₈`. -/
private theorem xcLS1_tailG_nest₈ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (f₇ : a₆ ⟶ a₇) (Z : a₇ ⟶ a₈) (R : a₈ ⟶ e) :
    ((whiskerLeftIso f₁ ((whiskerLeftIso f₂ ((whiskerLeftIso f₃ ((whiskerLeftIso f₄ ((whiskerLeftIso f₅ ((whiskerLeftIso f₆ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm) : f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (f₇ ≫ (Z ≫ R))))))) ≅ _) = xcLS1_tReg₈ f₁ f₂ f₃ f₄ f₅ f₆ f₇ Z R := rfl

end Generic

/-- The segment-level core: the segment cell `Ψ` whiskered by the sink, followed by the carry of `s8` past the sink under the segment,
equals the carry under the old segment followed by `θ₁` (the cell with `s8^Z`) whiskered by the new sink. -/
private theorem xcLS1_tailG_seg {a₀ y₁ y₂ R R' e : B} {l : a₀ ⟶ e} (W W' : a₀ ⟶ y₁ ⊗ (y₂ ⊗ R)) (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R')
    (T : R' ⟶ e) (Ψ : W ≫ assocInv y₁ y₂ R ≅ W' ≫ assocInv y₁ y₂ R)
    (θ₁ : W ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≅ W' ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)))
    (hcore : whiskerRightIso θ₁ (assocInv y₁ y₂ R') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E)) ≪≫
        (α_ _ _ _).symm =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Ψ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E))
    (m : W' ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (sinkAtF F R' ≫ T)) ≅ l) :
    (α_ _ _ _).symm ≪≫ (whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso Ψ ((F ⊗ₘ 𝟙 R) ≫ lunit R) ≪≫ α_ _ _ _) (E ≫ T) ≪≫
      (α_ _ _ _ ≪≫ (whiskerLeftIso W' ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E).symm T ≪≫ α_ _ _ _) ≪≫ m))) =
    whiskerLeftIso W ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E).symm T ≪≫ α_ _ _ _) ≪≫
      ((α_ _ _ _).symm ≪≫ (whiskerRightIso θ₁ (sinkAtF F R' ≫ T) ≪≫ (α_ _ _ _ ≪≫ m))) := by
  have hc := congrArg Iso.hom hcore
  clear hcore
  simp only [sinkAtF] at m
  rw [sinkBottomPast_eq_compNat]
  change ((whiskerRightIso θ₁ (assocInv y₁ y₂ R') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (slotKappaInv y₁ y₂ E) ≪≫ (α_ _ _ _).symm).hom =
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (slotKappaInv y₁ y₂ E) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso Ψ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)).hom) at hc
  generalize slotKappaInv y₁ y₂ E = ν at hc ⊢
  generalize compNat (blockInterchange F E) (lunitNat E) = σ
  unfold compNat
  ext
  simp only [sinkAtF, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc] at hc ⊢
  revert Ψ θ₁ ν σ hc m
  generalize (F ⊗ₘ 𝟙 R) ≫ lunit R = K
  generalize (F ⊗ₘ 𝟙 R') ≫ lunit R' = K'
  generalize 𝟙 (y₁ ⊗ y₂) ⊗ₘ E = U
  generalize assocInv y₁ y₂ R = a
  generalize assocInv y₁ y₂ R' = a'
  generalize 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E) = Zc
  intro Ψ θ₁ m ν σ hc
  have h2 : θ₁.hom ▷ a' = (α_ _ _ _).hom ≫ W ◁ ν.hom ≫ (α_ _ _ _).inv ≫ Ψ.hom ▷ U ≫ (α_ _ _ _).hom ≫ W' ◁ ν.inv ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono ((α_ _ _ _).hom ≫ W' ◁ ν.hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, Category.comp_id]
    exact hc
  have h3 : (α_ W a U).hom ≫ W ◁ ν.inv ≫ (α_ W Zc a').inv ≫ θ₁.hom ▷ a' =
      Ψ.hom ▷ U ≫ (α_ W' a U).hom ≫ W' ◁ ν.inv ≫ (α_ W' Zc a').inv := by
    rw [h2]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  calc _ = 𝟙 (W ≫ (a ≫ K) ≫ (E ≫ T)) ⊗≫ (Ψ.hom ▷ ((K ≫ E) ≫ T) ≫ (W' ≫ a) ◁ (σ.inv ▷ T)) ⊗≫ W' ◁ (ν.inv ▷ (K' ≫ T)) ⊗≫ m.hom := by
        bicategory
    _ = 𝟙 (W ≫ (a ≫ K) ≫ (E ≫ T)) ⊗≫ ((W ≫ a) ◁ (σ.inv ▷ T) ≫ Ψ.hom ▷ ((U ≫ K') ≫ T)) ⊗≫ W' ◁ (ν.inv ▷ (K' ≫ T)) ⊗≫ m.hom := by
        rw [← whisker_exchange]
    _ = 𝟙 (W ≫ (a ≫ K) ≫ (E ≫ T)) ⊗≫ (W ≫ a) ◁ (σ.inv ▷ T) ⊗≫
          (Ψ.hom ▷ U ≫ (α_ W' a U).hom ≫ W' ◁ ν.inv ≫ (α_ W' Zc a').inv) ▷ (K' ≫ T) ⊗≫ m.hom := by
        bicategory
    _ = 𝟙 (W ≫ (a ≫ K) ≫ (E ≫ T)) ⊗≫ (W ≫ a) ◁ (σ.inv ▷ T) ⊗≫
          ((α_ W a U).hom ≫ W ◁ ν.inv ≫ (α_ W Zc a').inv ≫ θ₁.hom ▷ a') ▷ (K' ≫ T) ⊗≫ m.hom := by
        rw [h3]
    _ = _ := by bicategory

/-- The glue under the eleven whiskers (the eight prefix factors and the three letters). -/
private theorem xcLS1_tailG_main11 {a₀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ b₆ c₁ c₂ c₃ c₄ c₅ c₆ : B} {y₁ y₂ R R' a₈ a₉ e : B}
    (s₁ : a₀ ⟶ a₁) (s₂ : a₁ ⟶ a₂) (s₃ : a₂ ⟶ a₃) (s₄ : a₃ ⟶ a₄) (s₅ : a₄ ⟶ a₅) (s₆ : a₅ ⟶ y₁ ⊗ (y₂ ⊗ R))
    (t₁ : a₀ ⟶ b₁) (t₂ : b₁ ⟶ b₂) (t₃ : b₂ ⟶ b₃) (t₄ : b₃ ⟶ b₄) (t₅ : b₄ ⟶ b₅) (t₆ : b₅ ⟶ b₆) (t₇ : b₆ ⟶ y₁ ⊗ (y₂ ⊗ R))
    (u₁ : a₀ ⟶ c₁) (u₂ : c₁ ⟶ c₂) (u₃ : c₂ ⟶ c₃) (u₄ : c₃ ⟶ c₄) (u₅ : c₄ ⟶ c₅) (u₆ : c₅ ⟶ c₆) (u₇ : c₆ ⟶ R)
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') (Eb : R ⟶ a₈) (S : a₈ ⟶ a₉) (E' : R' ⟶ a₉) (Rr : a₉ ⟶ e)
    (βE : Eb ≫ S ≅ E ≫ E')
    (φ₁ : (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆)))))) ≫ sinkAtF F R ≅ u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇)))))))
    (φ₂ : u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇)))))) ≅ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))) ≫ sinkAtF F R)
    (Ψ : (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆)))))) ≫ assocInv y₁ y₂ R ≅ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))) ≫ assocInv y₁ y₂ R)
    (θ₁ : (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆)))))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≅ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)))
    (hΦ : φ₁ ≪≫ φ₂ = (α_ _ _ _).symm ≪≫ whiskerRightIso Ψ ((F ⊗ₘ 𝟙 R) ≫ lunit R) ≪≫ α_ _ _ _)
    (hcore : whiskerRightIso θ₁ (assocInv y₁ y₂ R') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E)) ≪≫
        (α_ _ _ _).symm =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Ψ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)) :
    ((xcLS1_tReg₆ s₁ s₂ s₃ s₄ s₅ s₆ _ ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso φ₁ _ ≪≫ (xcLS1_tReg₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇ _).symm) ≪≫
      (xcLS1_tReg₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇ _ ≪≫ whiskerRightIso φ₂ _ ≪≫ (xcLS1_tReg₇ t₁ t₂ t₃ t₄ t₅ t₆ t₇ _ ≪≫ (α_ _ _ _).symm).symm) ≪≫
      whiskerLeftIso t₁ (whiskerLeftIso t₂ (whiskerLeftIso t₃ (whiskerLeftIso t₄ (whiskerLeftIso t₅ (whiskerLeftIso t₆ (whiskerLeftIso t₇ (whiskerLeftIso (sinkAtF F R) ((α_ _ _ _).symm ≪≫ whiskerRightIso βE Rr ≪≫ α_ _ _ _) ≪≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E).symm (E' ≫ Rr) ≪≫ α_ _ _ _)))))))) =
    whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃ (whiskerLeftIso s₄ (whiskerLeftIso s₅ (whiskerLeftIso s₆ (whiskerLeftIso (sinkAtF F R) (((α_ _ _ _).symm ≪≫ whiskerRightIso βE Rr ≪≫ α_ _ _ _)))))))) ≪≫
      whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃ (whiskerLeftIso s₄ (whiskerLeftIso s₅ (whiskerLeftIso s₆ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E).symm (E' ≫ Rr) ≪≫ α_ _ _ _))))))) ≪≫
      ((whiskerLeftIso s₁ ((whiskerLeftIso s₂ ((whiskerLeftIso s₃ ((whiskerLeftIso s₄ ((whiskerLeftIso s₅ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerRightIso (xcLS1_tReg₆ s₁ s₂ s₃ s₄ s₅ s₆ _ ≪≫ θ₁ ≪≫ (xcLS1_tReg₇ t₁ t₂ t₃ t₄ t₅ t₆ t₇ _).symm) _ ≪≫
        ((whiskerLeftIso t₁ ((whiskerLeftIso t₂ ((whiskerLeftIso t₃ ((whiskerLeftIso t₄ ((whiskerLeftIso t₅ ((whiskerLeftIso t₆ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)).symm) := by
  rw [xcLS1_tailG_nest₇, xcLS1_tailG_nest₈]
  simp only [Iso.trans_assoc]
  rw [Iso.symm_self_id_assoc, whiskerRightIso_trans_assoc, hΦ]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  rw [xcLS1_tailG_regwS₇', whiskerLeftIso_trans' (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))), Iso.trans_assoc, xcLS1_tailG_assocNat', xcLS1_tailG_exch,
    xcLS1_tailG_assocNat, xcLS1_tailG_regw₆]
  congr 1
  rw [xcLS1_tailG_regwE₆, xcLS1_tailG_split₇ s₁ s₂ s₃ s₄ s₅ s₆, xcLS1_tailG_split₈' t₁ t₂ t₃ t₄ t₅ t₆ t₇]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [whiskerRightIso_trans' (xcLS1_tReg₆ s₁ s₂ s₃ s₄ s₅ s₆ _) (θ₁ ≪≫ (xcLS1_tReg₇ t₁ t₂ t₃ t₄ t₅ t₆ t₇ _).symm),
    whiskerRightIso_trans' θ₁ (xcLS1_tReg₇ t₁ t₂ t₃ t₄ t₅ t₆ t₇ _).symm]
  simp only [Iso.trans_assoc]
  rw [xcLS1_tailG_wrCancel, xcLS1_tailG_wrCancel]
  congr 1
  exact xcLS1_tailG_seg _ _ F E (E' ≫ Rr) Ψ θ₁ hcore _

set_option linter.unusedVariables false in
/-- **The generic glue of the Tail assembly** (shape lemma; `xcLS1_tail` is its instance). After the eight prefix factors `p` and the
three letters `g`, word 39 is `s₁ … s₆ ≫ sinkAtF F R ≫ Eb ≫ S ≫ Rr` (the carried segment, the sink `C7`, `E6`, `s8`, the rest), word 45
is `u₁ … u₇ ≫ Eb ≫ S ≫ Rr`, word 50 is `t₁ … t₇ ≫ sinkAtF F R ≫ Eb ≫ S ≫ Rr`. `φ₁`, `φ₂` are the two segment cells ((T), (U)), `βE`
the `s8`-past-`E6` bridge, `sinkBottomPast F E` the `s8`-past-`C7` bridge, `θ` the braid-level cell on `g ⊙ s ⊙ Z` and `g ⊙ t ⊙ Z`
(`Z = 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)` the lifted `s8`). Hypotheses: `hΦ` — the segment cells compose to a braid-word cell `Ψ` whiskered by the
sink `(F ⊗ₘ 𝟙 R) ≫ lunit R` ((F) and (L)); `hθ` — `θ` is `θ₁` on `s ⊙ Z`, `t ⊙ Z` under the three letters and the regroupings; `hcore` —
`θ₁` is `Ψ` conjugated by the naturality of `assocInv` in its third slot (`Cell.assocInvNatR`). Conclusion: the carries 40–52 with
the stage-4 bridges equal the bridges at word 39 followed by `θ` whiskered as `xcLS1_whiskerOf` whiskers it. Source: the Tail's proof plan
(XiCoreL_S1Id_Tail, a652/ad5f), Mathlib's bicategory calculus.
Proof. (1) Every term is `whiskerLeftIso p₁ (… (whiskerLeftIso p₈ _))`; `whiskerLeftIso_trans'` eight times on both sides and `congrArg`
reduce to the equation under the prefix. The right side's regroupings are `whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ _ ≪≫ α⁻¹)
≪≫ α⁻¹) ≪≫ α⁻¹`, `θ` is `whiskerLeftIso g₁ (… θ₁' …)` by `hθ` (`θ₁' := xcLS1_tReg₆ s _ ≪≫ θ₁ ≪≫ (xcLS1_tReg₇ t _).symm`), and
`whisker_assoc` (`(f ◁ η) ▷ h = α ≫ f ◁ (η ▷ h) ≫ α⁻¹`) three times moves the three letters outward; `whiskerLeftIso_trans'` three more times
reduces to the equation under `g₁ g₂ g₃`. (2) Under them (`Iso.ext`, `simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
Iso.symm_hom, Category.assoc]`, the regroupings unfolded to associators): `(xcLS1_tReg₇ u _).symm ≪≫ xcLS1_tReg₇ u _` cancels and
`whiskerRightIso_trans` merges (T) and (U) into `(φ₁ ≪≫ φ₂) ▷ T`; substitute `hΦ`: the segment cell is `Ψ ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R) ▷ T` up to
associators, acting on the factors `s ≫ assocInv`. (3) The bridge `βE` acts on `Eb ≫ S`, after the sink: by `whisker_exchange` (and the
naturality of the associators, `associator_naturality_left/middle/right`) it commutes with the segment cell, so the left side's
`t ◁ (C ◁ BE)` becomes `s ◁ (C ◁ BE)` before the segment cell, matching the right side's first bridge. (4) The bridge `(sinkBottomPast F E).symm`
is, by the definition of `sinkBottomPast` (`≪⊗≫` of `assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ wl (tensorIdLeft)`, `blockInterchange F E`, `lunitNat E`),
the naturality `ν` of `assocInv y₁ y₂ _` in its third slot on `assocInv ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)` followed by the naturality of the sink
`(𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R' ≅ ((F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E` (`blockInterchange`, `lunitNat`), glued by associators and unitors
(`bicategory_coherence`). The sink part acts on `K ≫ E` and commutes with `Ψ ▷ _` by `whisker_exchange`; for the `ν` part, `hcore` says
`θ₁ ▷ assocInv y₁ y₂ R'` conjugated by `t ◁ ν`, `s ◁ ν` is `Ψ ▷ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)`, so the left side's `Ψ ▷ _ ≫ t ◁ BC` equals `s ◁ BC ≫ θ₁ ▷ _`;
`whisker_assoc` turns `θ₁ ▷ assocInv ▷ K'` into `θ₁ ▷ (assocInv ≫ K') = θ₁ ▷ sinkAtF F R'` and `θ₁' ▷ T'` with the regroupings is the right
side's `θ ▷ (sinkAtF F R' ≫ T')` under the letters. (5) The remaining structural 2-cells (associators, the regroupings) cancel by the
coherence theorem (`bicategory_coherence`/`bicategory`). -/
theorem xcLS1_tailG_main {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ q₁ q₂ a₀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ b₆ c₁ c₂ c₃ c₄ c₅ c₆ : B}
    {y₁ y₂ R R' a₈ a₉ e : B}
    (p₁ : o₀ ⟶ o₁) (p₂ : o₁ ⟶ o₂) (p₃ : o₂ ⟶ o₃) (p₄ : o₃ ⟶ o₄) (p₅ : o₄ ⟶ o₅) (p₆ : o₅ ⟶ o₆) (p₇ : o₆ ⟶ o₇) (p₈ : o₇ ⟶ o₈)
    (g₁ : o₈ ⟶ q₁) (g₂ : q₁ ⟶ q₂) (g₃ : q₂ ⟶ a₀)
    (s₁ : a₀ ⟶ a₁) (s₂ : a₁ ⟶ a₂) (s₃ : a₂ ⟶ a₃) (s₄ : a₃ ⟶ a₄) (s₅ : a₄ ⟶ a₅) (s₆ : a₅ ⟶ y₁ ⊗ (y₂ ⊗ R))
    (t₁ : a₀ ⟶ b₁) (t₂ : b₁ ⟶ b₂) (t₃ : b₂ ⟶ b₃) (t₄ : b₃ ⟶ b₄) (t₅ : b₄ ⟶ b₅) (t₆ : b₅ ⟶ b₆) (t₇ : b₆ ⟶ y₁ ⊗ (y₂ ⊗ R))
    (u₁ : a₀ ⟶ c₁) (u₂ : c₁ ⟶ c₂) (u₃ : c₂ ⟶ c₃) (u₄ : c₃ ⟶ c₄) (u₅ : c₄ ⟶ c₅) (u₆ : c₅ ⟶ c₆) (u₇ : c₆ ⟶ R)
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') (Eb : R ⟶ a₈) (S : a₈ ⟶ a₉) (E' : R' ⟶ a₉) (Rr : a₉ ⟶ e)
    (βE : Eb ≫ S ≅ E ≫ E')
    (φ₁ : (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆)))))) ≫ sinkAtF F R ≅ u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇)))))))
    (φ₂ : u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇)))))) ≅ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))) ≫ sinkAtF F R)
    (θ : g₁ ≫ (g₂ ≫ (g₃ ≫ (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆ ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))))))))))) ≅ g₁ ≫ (g₂ ≫ (g₃ ≫ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇ ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)))))))))))))
    (Ψ : (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆)))))) ≫ assocInv y₁ y₂ R ≅ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))) ≫ assocInv y₁ y₂ R)
    (θ₁ : (s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ (s₅ ≫ (s₆)))))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≅ (t₁ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ (t₅ ≫ (t₆ ≫ (t₇))))))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)))
    (hΦ : φ₁ ≪≫ φ₂ = (α_ _ _ _).symm ≪≫ whiskerRightIso Ψ ((F ⊗ₘ 𝟙 R) ≫ lunit R) ≪≫ α_ _ _ _)
    (hθ : θ = whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃
      (xcLS1_tReg₆ s₁ s₂ s₃ s₄ s₅ s₆ _ ≪≫ θ₁ ≪≫ (xcLS1_tReg₇ t₁ t₂ t₃ t₄ t₅ t₆ t₇ _).symm))))
    (hcore : whiskerRightIso θ₁ (assocInv y₁ y₂ R') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E)) ≪≫
        (α_ _ _ _).symm =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Ψ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)) :
    whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ (whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ ((xcLS1_tReg₆ s₁ s₂ s₃ s₄ s₅ s₆ _ ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso φ₁ _ ≪≫ (xcLS1_tReg₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇ _).symm))))))))))) ≪≫
      whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ (whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ (xcLS1_tReg₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇ _ ≪≫ whiskerRightIso φ₂ _ ≪≫ (xcLS1_tReg₇ t₁ t₂ t₃ t₄ t₅ t₆ t₇ _ ≪≫ (α_ _ _ _).symm).symm))))))))))) ≪≫
      whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ (whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ (whiskerLeftIso t₁ (whiskerLeftIso t₂ (whiskerLeftIso t₃ (whiskerLeftIso t₄ (whiskerLeftIso t₅ (whiskerLeftIso t₆ (whiskerLeftIso t₇ (whiskerLeftIso (sinkAtF F R) (((α_ _ _ _).symm ≪≫ whiskerRightIso βE Rr ≪≫ α_ _ _ _)))))))))))))))))))) ≪≫
      whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ (whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ (whiskerLeftIso t₁ (whiskerLeftIso t₂ (whiskerLeftIso t₃ (whiskerLeftIso t₄ (whiskerLeftIso t₅ (whiskerLeftIso t₆ (whiskerLeftIso t₇ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E).symm (E' ≫ Rr) ≪≫ α_ _ _ _))))))))))))))))))) =
    whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ (whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ (whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃ (whiskerLeftIso s₄ (whiskerLeftIso s₅ (whiskerLeftIso s₆ (whiskerLeftIso (sinkAtF F R) (((α_ _ _ _).symm ≪≫ whiskerRightIso βE Rr ≪≫ α_ _ _ _))))))))))))))))))) ≪≫
      whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ (whiskerLeftIso g₁ (whiskerLeftIso g₂ (whiskerLeftIso g₃ (whiskerLeftIso s₁ (whiskerLeftIso s₂ (whiskerLeftIso s₃ (whiskerLeftIso s₄ (whiskerLeftIso s₅ (whiskerLeftIso s₆ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E).symm (E' ≫ Rr) ≪≫ α_ _ _ _)))))))))))))))))) ≪≫
      whiskerLeftIso p₁ (whiskerLeftIso p₂ (whiskerLeftIso p₃ (whiskerLeftIso p₄ (whiskerLeftIso p₅ (whiskerLeftIso p₆ (whiskerLeftIso p₇ (whiskerLeftIso p₈ ((whiskerLeftIso g₁ ((whiskerLeftIso g₂ ((whiskerLeftIso g₃ ((whiskerLeftIso s₁ ((whiskerLeftIso s₂ ((whiskerLeftIso s₃ ((whiskerLeftIso s₄ ((whiskerLeftIso s₅ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso θ _ ≪≫ ((whiskerLeftIso g₁ ((whiskerLeftIso g₂ ((whiskerLeftIso g₃ ((whiskerLeftIso t₁ ((whiskerLeftIso t₂ ((whiskerLeftIso t₃ ((whiskerLeftIso t₄ ((whiskerLeftIso t₅ ((whiskerLeftIso t₆ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)) ≪≫ (α_ _ _ _).symm)).symm)))))))) := by
  rw [hθ, xcLS1_tailG_wlReg, xcLS1_tailG_wlReg, xcLS1_tailG_wlReg]
  simp only [← whiskerLeftIso_trans']
  iterate 11 (congr 1)
  have h := xcLS1_tailG_main11 s₁ s₂ s₃ s₄ s₅ s₆ t₁ t₂ t₃ t₄ t₅ t₆ t₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇ F E Eb S E' Rr βE φ₁ φ₂ Ψ θ₁ hΦ hcore
  simp only [Iso.trans_assoc] at h ⊢
  exact h

end

end TwoDualizableData

end Cattrace
