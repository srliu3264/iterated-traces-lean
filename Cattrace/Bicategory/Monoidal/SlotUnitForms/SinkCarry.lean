import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.WhiskerNatLean

/-!
# The composition law of the sink carry (`SlotUnitForms.SinkCarry`)

The sink twins of `SlotUnitForms.SrcCarry`'s carry laws: the carry `sinkBottomPast F E` of a bottom sink past a
composite `E₁ ⊙ E₂` is the pasting of the two carries, up to the tensorator of `U_{y₁} ⊗ (U_{y₂} ⊗ −)` on the entering
event (`sinkBottomPast_comp`), from the composition laws of its three squares (`slotKappaInv_comp`,
`blockInterchange_comp_right`, `lunitNat_comp`); the splitting and swapping forms `sinkBottomPast_split`,
`sinkBottomPast_swap` (with `sinkBottomPast_natural_right`). Helpers: `squarePaste_whiskerLeft_right` (a pasting whose
lower edges are conjugated), `tensorIdLeft_trans_tensorLeftComp` (the inverse of `tensorIdLeft_symm_trans_tensorLeftComp`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- A pasting of two squares whose lower edges are conjugated: the conjugations come out at the end (the twin of
`squarePaste_whiskerRight_left`). -/
theorem squarePaste_whiskerLeft_right {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' a₀' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b')
    (e₁ : a' ≅ a₀') (e₂ : b' ≅ b₀') :
    squarePaste (σ ≪≫ whiskerLeftIso w e₁) (τ ≪≫ whiskerLeftIso w' e₂) =
      squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' e₂ ≪≫ whiskerRightIso e₁ b₀') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right, associator_naturality_middle_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    whisker_exchange]

end Generic

section MonoWeak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

end MonoWeak

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The inverse of `tensorIdLeft_symm_trans_tensorLeftComp`: the tensorator on the right edge of
`transport_comp_assocInv` at the atoms, through `tensorIdLeft`, is `tensorLeftComp (y₁ ⊗ y₂)` with the two
`tensorIdLeft`s. -/
theorem tensorIdLeft_trans_tensorLeftComp (y₁ y₂ : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₁)).symm (λ_ (𝟙 y₂)).symm) ≪≫
            (tensorFun B).mapComp (𝟙 y₁ ×ₘ 𝟙 y₂) (𝟙 y₁ ×ₘ 𝟙 y₂)) (Iso.refl (G₁ ≫ G₂))) ≪≫
          (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G₁) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G₂)).symm ≪≫
        tensorIdLeft y₁ y₂ (G₁ ≫ G₂) =
      whiskerLeftIso ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G₁) (tensorIdLeft y₁ y₂ G₂) ≪≫
        whiskerRightIso (tensorIdLeft y₁ y₂ G₁) (𝟙 (y₁ ⊗ y₂) ⊗ₘ G₂) ≪≫ tensorLeftComp (y₁ ⊗ y₂) G₁ G₂ := by
  have k := congrArg Iso.inv (tensorIdLeft_symm_trans_tensorLeftComp y₁ y₂ G₁ G₂)
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at k ⊢
  exact k

end Mono

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The square `κ⁻` at a composite is the pasting of its two components (the twin of `slotKappa_comp`). -/
theorem slotKappaInv_comp (y₁ y₂ : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    slotKappaInv y₁ y₂ (G₁ ≫ G₂) =
      whiskerRightIso (tlComp₂₁ y₁ (tensorLeftComp y₂ G₁ G₂)).symm (assocInv y₁ y₂ R'') ≪≫
        squarePaste (slotKappaInv y₁ y₂ G₁) (slotKappaInv y₁ y₂ G₂) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ R) (tensorLeftComp (y₁ ⊗ y₂) G₁ G₂) := by
  have h : assocInvNat (𝟙 y₁) (𝟙 y₂) (G₁ ≫ G₂) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₁)).symm
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₂)).symm (Iso.refl (G₁ ≫ G₂))) ≪≫
            (tensorFun B).mapComp (𝟙 y₂ ×ₘ G₁) (𝟙 y₂ ×ₘ G₂))) ≪≫
          (tensorFun B).mapComp (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G₁)) (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G₂))) (assocInv y₁ y₂ R'') ≪≫
        squarePaste (assocInvNat (𝟙 y₁) (𝟙 y₂) G₁) (assocInvNat (𝟙 y₁) (𝟙 y₂) G₂) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ R) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₁)).symm
            (λ_ (𝟙 y₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 y₁ ×ₘ 𝟙 y₂) (𝟙 y₁ ×ₘ 𝟙 y₂)) (Iso.refl (G₁ ≫ G₂))) ≪≫
          (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G₁) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G₂)).symm :=
    transport_comp_assocInv G₁ G₂ (.atom (some y₁)) (.atom (some y₂)) (.atom none)
  rw [← tlComp₂₁_tensorLeftComp_symm] at h
  have k := congrArg Iso.hom (tensorIdLeft_trans_tensorLeftComp y₁ y₂ G₁ G₂)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at k
  unfold slotKappaInv
  rw [h, squarePaste_whiskerLeft_right]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, k]
  simp only [Category.assoc]

/-- **The composition law of the sink carry**: the carry of a bottom sink past `E₁ ⊙ E₂` is the pasting of the two
carries, the entering event `U ⊗ (U ⊗ (E₁ ⊙ E₂))` split by the tensorator (`tlComp₂₁`; the twin of `srcBottomPast_comp`,
from `slotKappaInv_comp`, `blockInterchange_comp_right`, `lunitNat_comp` via `sinkBottomPast_eq_compNat`). -/
theorem sinkBottomPast_comp {R R' R'' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    sinkBottomPast F (E₁ ≫ E₂) =
      whiskerRightIso (tlComp₂₁ y₁ (tensorLeftComp y₂ E₁ E₂)).symm (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'') ≪≫
        squarePaste (sinkBottomPast F E₁) (sinkBottomPast F E₂) := by
  rw [sinkBottomPast_eq_compNat, sinkBottomPast_eq_compNat, sinkBottomPast_eq_compNat, slotKappaInv_comp,
    blockInterchange_comp_right, lunitNat_comp,
    ← Iso.trans_assoc (whiskerRightIso (tensorLeftComp (y₁ ⊗ y₂) E₁ E₂).symm (F ⊗ₘ 𝟙 R'')), compNat_conj_middle,
    whiskerRightIso_symm_cancel, compNat_conj_first (tensorLeftComp (y₁ ⊗ y₂) E₁ E₂).symm, compNat_squarePaste,
    ← Iso.trans_assoc (whiskerRightIso (tlComp₂₁ y₁ (tensorLeftComp y₂ E₁ E₂)).symm (assocInv y₁ y₂ R'')),
    compNat_conj_middle, whiskerRightIso_symm_cancel, compNat_conj_first, compNat_squarePaste]

/-- The carry past `E` and the carries past the two factors of `E ≅ E₁ ⊙ E₂`: the splitting `h` of the entering event
(through `tlComp₁₂` twice) commutes with the carry (naturality of `sinkBottomPast` in `E` and its composition law). -/
theorem sinkBottomPast_split {R R' R'' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E : R ⟶ R''} {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} (h : E ≅ E₁ ≫ E₂) :
    (tlComp₁₂ y₁ (tlComp₁₂ y₂ h)).hom ▷ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'') ≫
        (squarePaste (sinkBottomPast F E₁) (sinkBottomPast F E₂)).hom =
      (sinkBottomPast F E).hom ≫ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ h.hom := by
  have n := sinkBottomPast_natural_right F h.hom
  rw [sinkBottomPast_comp] at n
  simp only [Iso.trans_hom, whiskerRightIso_hom] at n
  rw [← n, ← Category.assoc, ← comp_whiskerRight]
  congr 2
  show (tlComp₁₂ y₁ (tlComp₁₂ y₂ h)).hom =
    (tlWhisk y₁ (tlWhisk y₂ h) ≪≫ (tlComp₂₁ y₁ (tensorLeftComp y₂ E₁ E₂)).symm).hom
  congr 1
  simp only [tlComp₁₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]

/-- The carries past the two factors of `E₁ ⊙ E₂ ≅ E₁' ⊙ E₂'`: the swap `g` of the factors (through `tlComp₂₂` twice)
commutes with the pasted carries. -/
theorem sinkBottomPast_swap {R R' R'' R₁ y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (g : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    (tlComp₂₂ y₁ (tlComp₂₂ y₂ g)).hom ▷ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'') ≫
        (squarePaste (sinkBottomPast F E₁') (sinkBottomPast F E₂')).hom =
      (squarePaste (sinkBottomPast F E₁) (sinkBottomPast F E₂)).hom ≫
        (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ g.hom := by
  have n := sinkBottomPast_natural_right F g.hom
  rw [sinkBottomPast_comp, sinkBottomPast_comp] at n
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc] at n
  have e : (tlComp₂₂ y₁ (tlComp₂₂ y₂ g)).hom =
      (tlComp₂₁ y₁ (tensorLeftComp y₂ E₁ E₂) ≪≫ tlWhisk y₁ (tlWhisk y₂ g) ≪≫
        (tlComp₂₁ y₁ (tensorLeftComp y₂ E₁' E₂')).symm).hom := by
    congr 1
    simp only [tlComp₂₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]
  rw [e]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, tlWhisk, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  simp only [Iso.symm_hom] at n
  rw [n, hom_inv_whiskerRight_assoc]

end Braided

end Cattrace
