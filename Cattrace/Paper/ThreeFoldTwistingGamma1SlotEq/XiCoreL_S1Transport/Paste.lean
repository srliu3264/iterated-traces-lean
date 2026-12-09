import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift

/-! # `XiCoreL_S1Transport.Paste`: pasting two letter skeletons

G3 worker a450e, 2026-10-27 10:00Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Paste`; no `sorry`; prefix `xcLS1_t`.
Step (ii) of the assembly of (T): the staircase `xcLS1_tStair` is `squarePaste` of the six letter bricks, each a letter skeleton
(`xcLS1_tlift_skel`, Lift) by the letter statements; **`xcLS1_t_skel_paste`** pastes two consecutive skeletons into the skeleton of the composite
letter: the shared merge `M₁` and sink form `σ₁` of the middle station cancel, the pair-grouping bookkeeping cells paste (`squarePaste r₁ r₂`), the
transport and erase squares compose (`compNat`), the fired bookkeeping cells compose (`whiskerRightIso rE₁ _ ≪≫ whiskerLeftIso _ rE₂`).

Tools: `xcLS1_t_skel_eq_compNat` writes a skeleton as `wl c Mend⁻¹ ≪≫ compNat r X ≪≫ wr Mstart c'`; the `squarePaste` moves `xcLS1_t_sp_pullL`
(a left whiskering of the second square moves out in front), `xcLS1_t_sp_pullR` (a right whiskering of the first square moves out behind),
`xcLS1_t_sp_cancel` (an iso of the middle edge, inverted in the first square and direct in the second, cancels), `xcLS1_t_sp_rE` (isos of the
lower edges move out as one whiskering; whisker exchange), `xcLS1_t_sp_symm₂` (`squarePaste` of two inverted squares), and `compNat_squarePaste`
(SrcCarry, the 2×2 interchange). All pure coherence. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

section SquarePaste

variable {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''}

/-- A left whiskering in front of the second square moves out in front of the pasting (naturality of `α`). -/
theorem xcLS1_t_sp_pullL (σ : a ≫ w' ≅ w ≫ a') {w₀'' : X'' ⟶ Y''} (e : w₀'' ≅ w'') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (whiskerLeftIso b e ≪≫ τ) = whiskerLeftIso (a ≫ b) e ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- A right whiskering behind the first square moves out behind the pasting (naturality of `α`). -/
theorem xcLS1_t_sp_pullR (σ : a ≫ w' ≅ w ≫ a') {w₀ : X ⟶ Y} (e : w ≅ w₀) (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (σ ≪≫ whiskerRightIso e a') τ = squarePaste σ τ ≪≫ whiskerRightIso e (a' ≫ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  bicategory

/-- An iso of the middle edge, inverted at the end of the first square's upper side and direct at the end of the second square's lower
side, cancels in the pasting. -/
theorem xcLS1_t_sp_cancel {w₀' : X' ⟶ Y'} (e : w' ≅ w₀') (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a e.symm ≪≫ σ) (τ ≪≫ whiskerRightIso e b') = squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_hom_inv, id_whiskerRight, Category.id_comp]

/-- Isos of the lower edges of the two squares move out as one left whiskering of the pasting (whisker exchange twice). -/
theorem xcLS1_t_sp_rE (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') {a₁' : Y ⟶ Y'} {b₁' : Y' ⟶ Y''} (ρ₁ : a' ≅ a₁') (ρ₂ : b' ≅ b₁') :
    squarePaste (σ ≪≫ whiskerLeftIso w ρ₁) (τ ≪≫ whiskerLeftIso w' ρ₂) =
      squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerRightIso ρ₁ b' ≪≫ whiskerLeftIso a₁' ρ₂) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  bicategory

end SquarePaste

section Symm

variable {X X' X'' Y Y' Y'' Z Z' Z'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {a'' : Z ⟶ Z'} {b'' : Z' ⟶ Z''}
  {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {v : Y ⟶ Z} {v' : Y' ⟶ Z'} {v'' : Y'' ⟶ Z''}

/-- `squarePaste n.symm m.symm = (compNat n m).symm`. -/
theorem xcLS1_t_squarePaste_symm' {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U}
    {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) : squarePaste n.symm m.symm = (compNat n m).symm := by
  rw [← Iso.symm_symm_eq (squarePaste n.symm m.symm), xcLS1_t_squarePaste_symm, Iso.symm_symm_eq, Iso.symm_symm_eq]

/-- `squarePaste` of two inverted transport-and-erase squares is the inverted square of the composed transports and erases. -/
theorem xcLS1_t_sp_symm₂ (𝕋₁ : a ≫ w' ≅ w ≫ a') (𝔼₁ : b ≫ w'' ≅ w' ≫ b') (𝕋₂ : a' ≫ v' ≅ v ≫ a'') (𝔼₂ : b' ≫ v'' ≅ v' ≫ b'') :
    squarePaste (squarePaste 𝕋₁ 𝔼₁).symm (squarePaste 𝕋₂ 𝔼₂).symm = (squarePaste (compNat 𝕋₁ 𝕋₂) (compNat 𝔼₁ 𝔼₂)).symm := by
  rw [xcLS1_t_squarePaste_symm, xcLS1_t_squarePaste_symm, xcLS1_t_squarePaste_symm, ← compNat_squarePaste,
    xcLS1_t_squarePaste_symm', xcLS1_t_squarePaste_symm']

end Symm

section Skel

/-- A letter skeleton as `wl c Mend⁻¹ ≪≫ compNat r X ≪≫ wr Mstart c'`, `X` the inner part. -/
theorem xcLS1_t_skel_eq_compNat {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B} (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y}
    (Mend : AIn₁ ≫ s' ≅ Cend) (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ) (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y)
    (σend : hE₁ ≫ hE₂ ≅ s') (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y) (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁)
    (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂) (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c') {Cstart : X₀ ⟶ X₀'}
    (Mstart : AIn₀ ≫ S ≅ Cstart) :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart =
      whiskerLeftIso c Mend.symm ≪≫
        compNat r (whiskerLeftIso tσ σend.symm ≪≫ (squarePaste 𝕋 𝔼).symm ≪≫ whiskerRightIso σstart tE ≪≫ whiskerLeftIso S rE) ≪≫
        whiskerRightIso Mstart c' := by
  simp only [xcLS1_tlift_skel, compNat, Iso.trans_assoc]

/-- **Pasting two letter skeletons.** The skeleton of letter 1 (stations 0 → 1) pasted (`squarePaste`) with the skeleton of letter 2
(stations 1 → 2), sharing the merge `M₁` and the sink form `σ₁` of station 1, is the skeleton of the composite letter: G4's letters compose,
the pair-grouping bookkeeping cells paste, the transports and the erases compose (`compNat`), the fired bookkeeping cells compose. -/
theorem xcLS1_t_skel_paste {X₀ X₁ X₂ X₀'' X₁' X₂' S₁ E₁ E₂ X₀' Y₁ Y₂ : B}
    (c₁ : X₀ ⟶ X₁) (c₂ : X₁ ⟶ X₂) (AIn₀ : X₀ ⟶ X₀'') (AIn₁ : X₁ ⟶ X₁') (AIn₂ : X₂ ⟶ X₂') (tσ₁ : X₀'' ⟶ X₁') (tσ₂ : X₁' ⟶ X₂')
    (r₁ : c₁ ≫ AIn₁ ≅ AIn₀ ≫ tσ₁) (r₂ : c₂ ≫ AIn₂ ≅ AIn₁ ≫ tσ₂)
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y₁) (hE'₁ : X₂' ⟶ E₂) (hE'₂ : E₂ ⟶ Y₂)
    (tI₁ : S₁ ⟶ E₁) (tE₁ : X₀' ⟶ Y₁) (tI₂ : E₁ ⟶ E₂) (tE₂ : Y₁ ⟶ Y₂)
    (𝕋₁ : hS₁ ≫ tI₁ ≅ tσ₁ ≫ hE₁) (𝔼₁ : hS₂ ≫ tE₁ ≅ tI₁ ≫ hE₂) (𝕋₂ : hE₁ ≫ tI₂ ≅ tσ₂ ≫ hE'₁) (𝔼₂ : hE₂ ≫ tE₂ ≅ tI₂ ≫ hE'₂)
    (S₀ : X₀'' ⟶ X₀') (s₁' : X₁' ⟶ Y₁) (s₂' : X₂' ⟶ Y₂) (σ₀ : hS₁ ≫ hS₂ ≅ S₀) (σ₁ : hE₁ ≫ hE₂ ≅ s₁') (σ₂ : hE'₁ ≫ hE'₂ ≅ s₂')
    (c₁' : X₀' ⟶ Y₁) (c₂' : Y₁ ⟶ Y₂) (rE₁ : tE₁ ≅ c₁') (rE₂ : tE₂ ≅ c₂')
    {C₀ : X₀ ⟶ X₀'} {C₁ : X₁ ⟶ Y₁} {C₂ : X₂ ⟶ Y₂} (M₀ : AIn₀ ≫ S₀ ≅ C₀) (M₁ : AIn₁ ≫ s₁' ≅ C₁) (M₂ : AIn₂ ≫ s₂' ≅ C₂) :
    squarePaste (xcLS1_tlift_skel c₁ AIn₁ s₁' M₁ AIn₀ tσ₁ r₁ hE₁ hE₂ σ₁ hS₁ hS₂ tI₁ tE₁ 𝕋₁ 𝔼₁ S₀ σ₀ c₁' rE₁ M₀)
        (xcLS1_tlift_skel c₂ AIn₂ s₂' M₂ AIn₁ tσ₂ r₂ hE'₁ hE'₂ σ₂ hE₁ hE₂ tI₂ tE₂ 𝕋₂ 𝔼₂ s₁' σ₁ c₂' rE₂ M₁) =
      xcLS1_tlift_skel (c₁ ≫ c₂) AIn₂ s₂' M₂ AIn₀ (tσ₁ ≫ tσ₂) (squarePaste r₁ r₂) hE'₁ hE'₂ σ₂ hS₁ hS₂ (tI₁ ≫ tI₂) (tE₁ ≫ tE₂)
        (compNat 𝕋₁ 𝕋₂) (compNat 𝔼₁ 𝔼₂) S₀ σ₀ (c₁' ≫ c₂') (whiskerRightIso rE₁ tE₂ ≪≫ whiskerLeftIso c₁' rE₂) M₀ := by
  rw [xcLS1_t_skel_eq_compNat, xcLS1_t_skel_eq_compNat, xcLS1_t_skel_eq_compNat]
  simp only [← Iso.trans_assoc]
  rw [xcLS1_t_sp_pullR, xcLS1_t_sp_cancel, xcLS1_t_sp_pullL, ← compNat_squarePaste, xcLS1_t_sp_rE, xcLS1_t_sp_pullR,
    xcLS1_t_sp_cancel, xcLS1_t_sp_pullL, xcLS1_t_sp_symm₂]

end Skel

end TwoDualizableData

end Cattrace
