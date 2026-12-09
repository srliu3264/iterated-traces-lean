import Cattrace.Bicategory.Monoidal.Basic

/-! # `XiCoreL_S1Transport.ShapeW_B7_Frame`: the frame of the last end of the W brick (abstract 1-cells)

HELPER MODULE (G1 worker, B7 taker, 2026-10-27/30; prefix `xcLS1_tw_B7_`; no `sorry`). The equation `xcLS1_tw_B7_sq` (ShapeW_B7_iface), after
`sinkAcrossB7g` is unfolded and `sbp`, `sinkRegroup_eq`, `core_eq`, `c_eq` and Lemma I (`mate`) are rewritten in, is an identity between two
pastings of the same two squares `S₁⁻¹`, `S₇` with bookkeeping cells around them. This module proves that identity for ABSTRACT 1-cells and
2-cells (`xcLS1_tw_B7_frame`), from three hypotheses on the bookkeeping cells only: the tensorator identity `hT` (ShapeW_B7_Tens), the middle
identity `hM` (the sink forms, ShapeW_B7_Tens) and the pentagon identity `hP` (ShapeW_B7_Pent). Both sides are brought to a common core
`xcLS1_tw_B7_coreF` (the head `γ`, `χ₃⁻¹`, `τℓ⁻¹`, one side of `hP`, the shared tail `xcLS1_tw_B7_ΦF`, then `κ⁻¹`, `χL`):
`xcLS1_tw_B7_frameL` (two whisker exchanges, moving `χ₃⁻¹`, `τℓ⁻¹` past `π` and `ν⁻¹`) and `xcLS1_tw_B7_frameR` (`hT`, `hM`, three whisker
exchanges, moving `γ'` past the middle, `cL⁻¹` past `η` and `ϖ` past the tail); the glue is coherence (`bicategory`). -/

universe w v u

open CategoryTheory Bicategory Cattrace.MonoidalBicategory

namespace Cattrace
namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B]

section Frame

variable {a₀ a₁ a₁' a₂ a₂' a₃ a₄ j wy wr : B}
  {sE s : a₀ ⟶ wy} {m : wy ⟶ wr} {n₁ : a₀ ⟶ a₁'} {n₂ : a₁' ⟶ a₁} {n₁' : a₁ ⟶ a₁'} {n₂' : a₁' ⟶ a₀}
  {p pE : a₀ ⟶ a₃} {b₁ b₁E : a₃ ⟶ j} {b₂ b₂' b₂E : j ⟶ wy} {u : a₁ ⟶ a₂} {v : a₂ ⟶ a₃} {v' : a₃ ⟶ a₂}
  {k₀ kE k : a₂ ⟶ wy} {t : a₂ ⟶ a₂'} {kR k' : a₂' ⟶ wr} {t' : a₁ ⟶ a₄} {u' : a₄ ⟶ a₂'} {w₂ : a₁' ⟶ a₄}

/-- The bookkeeping `ψ` of the statement, on abstract 1-cells. -/
def xcLS1_tw_B7_ψF (γ' : pE ≅ p) (ϖ : p ≫ v' ≅ n₁ ≫ (n₂ ≫ u)) (κ : t' ≫ u' ≅ u ≫ t) (χL : n₂ ≫ t' ≅ w₂) :
    pE ≫ (v' ≫ t) ≅ (n₁ ≫ w₂) ≫ u' :=
  whiskerRightIso γ' (v' ≫ t) ≪≫ (α_ p v' t).symm ≪≫ whiskerRightIso ϖ t ≪≫ α_ n₁ (n₂ ≫ u) t ≪≫
    whiskerLeftIso n₁ (α_ n₂ u t) ≪≫ (α_ n₁ n₂ (u ≫ t)).symm ≪≫ whiskerLeftIso (n₁ ≫ n₂) κ.symm ≪≫
    (α_ (n₁ ≫ n₂) t' u').symm ≪≫ whiskerRightIso (α_ n₁ n₂ t' ≪≫ whiskerLeftIso n₁ χL) u'

/-- The two end cells of G4's `sinkRegroup` (rewritten by `xcLS1_tw_sinkRegroup_eq`, `xcLS1_tw_core_eq`) on abstract 1-cells:
the core (sink form, `ρ`, `S₁`, the conversion `τℓ`), the pentagon `π`, the merge `χ₃`. -/
def xcLS1_tw_B7_regroupF (χ₃ : p ≫ (b₁ ≫ b₂) ≅ s) (π : n₁' ≫ (n₂' ≫ p) ≅ u ≫ v) (τℓ : b₂' ≅ b₂)
    (S₁ : k₀ ≫ 𝟙 wy ≅ v ≫ (b₁ ≫ b₂')) (σ₀ : k₀ ≅ k) :
    u ≫ k ≅ (n₁' ≫ n₂') ≫ s :=
  whiskerLeftIso u (σ₀.symm ≪≫ (ρ_ k₀).symm ≪≫ S₁ ≪≫ whiskerLeftIso v (whiskerLeftIso b₁ τℓ)) ≪≫
    (α_ u v (b₁ ≫ b₂)).symm ≪≫ whiskerRightIso π.symm (b₁ ≫ b₂) ≪≫ α_ n₁' (n₂' ≫ p) (b₁ ≫ b₂) ≪≫
    whiskerLeftIso n₁' (α_ n₂' p (b₁ ≫ b₂)) ≪≫ (α_ n₁' n₂' (p ≫ (b₁ ≫ b₂))).symm ≪≫
    whiskerLeftIso (n₁' ≫ n₂') χ₃

/-- G4's `sinkBottomPast` at the idle letter (rewritten by `xcLS1_tw_B7_sbp`) on abstract 1-cells. -/
def xcLS1_tw_B7_sbpF (σ₆ : kE ≅ k) (S₇ : kE ≫ m ≅ t ≫ kR) (σ₇ : kR ≅ k') (κ : t' ≫ u' ≅ u ≫ t) :
    t' ≫ (u' ≫ k') ≅ (u ≫ k) ≫ m :=
  (α_ t' u' k').symm ≪≫ whiskerRightIso κ k' ≪≫ α_ u t k' ≪≫
    whiskerLeftIso u (whiskerLeftIso t σ₇.symm ≪≫ S₇.symm ≪≫ whiskerRightIso σ₆ m) ≪≫ (α_ u k m).symm

/-- Lemma I's right-hand side on abstract 1-cells. -/
def xcLS1_tw_B7_mateF (S₁ : k₀ ≫ 𝟙 wy ≅ v ≫ (b₁ ≫ b₂')) (η : 𝟙 a₃ ≅ v' ≫ v) (cL : b₁E ≫ b₂E ≅ b₁ ≫ b₂') (cR : k₀ ≅ kE) :
    (b₁E ≫ b₂E) ≫ 𝟙 wy ≅ v' ≫ kE :=
  ρ_ (b₁E ≫ b₂E) ≪≫ (λ_ (b₁E ≫ b₂E)).symm ≪≫ whiskerRightIso η (b₁E ≫ b₂E) ≪≫ α_ v' v (b₁E ≫ b₂E) ≪≫
    whiskerLeftIso v' (whiskerLeftIso v cL ≪≫ S₁.symm ≪≫ ρ_ k₀ ≪≫ cR)

/-- The tail of the frame: the pasted squares `S₁⁻¹` then `S₇` with the conversions `σ₀`, `σ₆⁻¹`, `σ₇` (the part the two sides share
verbatim). -/
def xcLS1_tw_B7_ΦF (S₁ : k₀ ≫ 𝟙 wy ≅ v ≫ (b₁ ≫ b₂')) (σ₀ : k₀ ≅ k) (σ₆ : kE ≅ k) (S₇ : kE ≫ m ≅ t ≫ kR) (σ₇ : kR ≅ k') :
    (v ≫ (b₁ ≫ b₂')) ≫ m ⟶ t ≫ k' :=
  S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom

/-- The common core of the two sides of the frame: the head `γ`, `χ₃⁻¹`, `τℓ⁻¹`, a pentagon cell `P` (one side of `hP`), the tail `Φ`,
then `κ⁻¹` and `χL`. -/
def xcLS1_tw_B7_coreF (γ : sE ≅ s) (χ₃ : p ≫ (b₁ ≫ b₂) ≅ s) (τℓ : b₂' ≅ b₂)
    (P : p ≫ (b₁ ≫ b₂') ⟶ (n₁ ≫ n₂) ≫ (u ≫ (v ≫ (b₁ ≫ b₂')))) (Φ : (v ≫ (b₁ ≫ b₂')) ≫ m ⟶ t ≫ k')
    (κ : t' ≫ u' ≅ u ≫ t) (χL : n₂ ≫ t' ≅ w₂) : sE ≫ m ⟶ (n₁ ≫ w₂) ≫ (u' ≫ k') :=
  γ.hom ▷ m ≫ χ₃.inv ▷ m ≫ (p ◁ b₁ ◁ τℓ.inv) ▷ m ≫ P ▷ m ≫ (α_ (n₁ ≫ n₂) (u ≫ (v ≫ (b₁ ≫ b₂'))) m).hom ≫
    (n₁ ≫ n₂) ◁ ((α_ u (v ≫ (b₁ ≫ b₂')) m).hom ≫ u ◁ Φ ≫ (α_ u t k').inv ≫ κ.inv ▷ k' ≫ (α_ t' u' k').hom) ≫
    (α_ (n₁ ≫ n₂) t' (u' ≫ k')).inv ≫ (α_ n₁ n₂ t').hom ▷ (u' ≫ k') ≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k')

/-- **The left-hand side of the frame is the core at the `ν⁻¹`/`π` pentagon cell**: `χ₃⁻¹` and `τℓ⁻¹` move to the front by whisker
exchange past `π` and past `ν⁻¹`; the rest is coherence. -/
theorem xcLS1_tw_B7_frameL (γ : sE ≅ s) (ν : (n₁ ≫ n₂) ≫ (n₁' ≫ n₂') ≅ 𝟙 a₀) (χ₃ : p ≫ (b₁ ≫ b₂) ≅ s)
    (π : n₁' ≫ (n₂' ≫ p) ≅ u ≫ v) (τℓ : b₂' ≅ b₂) (S₁ : k₀ ≫ 𝟙 wy ≅ v ≫ (b₁ ≫ b₂')) (σ₀ : k₀ ≅ k) (σ₆ : kE ≅ k)
    (S₇ : kE ≫ m ≅ t ≫ kR) (σ₇ : kR ≅ k') (κ : t' ≫ u' ≅ u ≫ t) (χL : n₂ ≫ t' ≅ w₂) :
    (whiskerRightIso γ m ≪≫ (λ_ (s ≫ m)).symm ≪≫ whiskerRightIso ν.symm (s ≫ m) ≪≫
      α_ (n₁ ≫ n₂) (n₁' ≫ n₂') (s ≫ m) ≪≫
      whiskerLeftIso (n₁ ≫ n₂)
        ((α_ (n₁' ≫ n₂') s m).symm ≪≫ whiskerRightIso (xcLS1_tw_B7_regroupF χ₃ π τℓ S₁ σ₀).symm m ≪≫
          (xcLS1_tw_B7_sbpF σ₆ S₇ σ₇ κ).symm) ≪≫
      (α_ (n₁ ≫ n₂) t' (u' ≫ k')).symm ≪≫
      whiskerRightIso (α_ n₁ n₂ t' ≪≫ whiskerLeftIso n₁ χL) (u' ≫ k')).hom =
    xcLS1_tw_B7_coreF γ χ₃ τℓ
      ((λ_ (p ≫ (b₁ ≫ b₂'))).symm ≪≫ whiskerRightIso ν.symm (p ≫ (b₁ ≫ b₂')) ≪≫
        α_ (n₁ ≫ n₂) (n₁' ≫ n₂') (p ≫ (b₁ ≫ b₂')) ≪≫
        whiskerLeftIso (n₁ ≫ n₂) ((α_ (n₁' ≫ n₂') p (b₁ ≫ b₂')).symm ≪≫
          whiskerRightIso (α_ n₁' n₂' p ≪≫ π) (b₁ ≫ b₂') ≪≫ α_ u v (b₁ ≫ b₂'))).hom
      (xcLS1_tw_B7_ΦF S₁ σ₀ σ₆ S₇ σ₇) κ χL := by
  simp only [xcLS1_tw_B7_regroupF, xcLS1_tw_B7_sbpF, xcLS1_tw_B7_coreF, xcLS1_tw_B7_ΦF, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = γ.hom ▷ m ⊗≫ ν.inv ▷ (s ≫ m) ⊗≫ ((n₁ ≫ n₂) ≫ (n₁' ≫ n₂')) ◁ (χ₃.inv ▷ m) ⊗≫
        (n₁ ≫ n₂) ◁ (π.hom ▷ ((b₁ ≫ b₂) ≫ m) ≫ (u ≫ v) ◁ ((b₁ ◁ τℓ.inv) ▷ m)) ⊗≫
        (n₁ ≫ n₂) ◁ (u ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        bicategory
    _ = γ.hom ▷ m ⊗≫ ν.inv ▷ (s ≫ m) ⊗≫ ((n₁ ≫ n₂) ≫ (n₁' ≫ n₂')) ◁ (χ₃.inv ▷ m) ⊗≫
        (n₁ ≫ n₂) ◁ ((n₁' ≫ (n₂' ≫ p)) ◁ ((b₁ ◁ τℓ.inv) ▷ m) ≫ π.hom ▷ ((b₁ ≫ b₂') ≫ m)) ⊗≫
        (n₁ ≫ n₂) ◁ (u ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange π.hom ((b₁ ◁ τℓ.inv) ▷ m)]
    _ = γ.hom ▷ m ⊗≫ (ν.inv ▷ (s ≫ m) ≫ ((n₁ ≫ n₂) ≫ (n₁' ≫ n₂')) ◁ (χ₃.inv ▷ m ≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m)) ⊗≫
        (n₁ ≫ n₂) ◁ (π.hom ▷ ((b₁ ≫ b₂') ≫ m)) ⊗≫
        (n₁ ≫ n₂) ◁ (u ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        bicategory
    _ = γ.hom ▷ m ⊗≫ (𝟙 a₀ ◁ (χ₃.inv ▷ m ≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m) ≫ ν.inv ▷ ((p ≫ (b₁ ≫ b₂')) ≫ m)) ⊗≫
        (n₁ ≫ n₂) ◁ (π.hom ▷ ((b₁ ≫ b₂') ≫ m)) ⊗≫
        (n₁ ≫ n₂) ◁ (u ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ν.inv (χ₃.inv ▷ m ≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m)]
    _ = _ := by
        bicategory

/-- **The right-hand side of the frame is the core at the `η`/`ϖ` pentagon cell**: `γ'` cancels (whisker exchange past the middle, then
`hT`), `cL` cancels (whisker exchange past `η`), `cR = σ₀ ≫ σ₆⁻¹` (`hM`), `ϖ` moves up past the tail by whisker exchange; the rest is
coherence. -/
theorem xcLS1_tw_B7_frameR (γ : sE ≅ s) (χ₃ : p ≫ (b₁ ≫ b₂) ≅ s) (τℓ : b₂' ≅ b₂) (S₁ : k₀ ≫ 𝟙 wy ≅ v ≫ (b₁ ≫ b₂'))
    (σ₀ : k₀ ≅ k) (σ₆ : kE ≅ k) (S₇ : kE ≫ m ≅ t ≫ kR) (σ₇ : kR ≅ k') (κ : t' ≫ u' ≅ u ≫ t) (χL : n₂ ≫ t' ≅ w₂)
    (ξ : sE ≅ pE ≫ (b₁E ≫ b₂E)) (η : 𝟙 a₃ ≅ v' ≫ v) (cL : b₁E ≫ b₂E ≅ b₁ ≫ b₂') (cR : k₀ ≅ kE) (γ' : pE ≅ p)
    (ϖ : p ≫ v' ≅ n₁ ≫ (n₂ ≫ u))
    (hT : ξ ≪≫ whiskerRightIso γ' (b₁E ≫ b₂E) ≪≫ whiskerLeftIso p cL =
      γ ≪≫ χ₃.symm ≪≫ whiskerLeftIso p (whiskerLeftIso b₁ τℓ.symm))
    (hM : σ₀ ≪≫ σ₆.symm = cR) :
    (whiskerRightIso ξ m ≪≫ α_ pE (b₁E ≫ b₂E) m ≪≫
      whiskerLeftIso pE
        (whiskerLeftIso (b₁E ≫ b₂E) (λ_ m).symm ≪≫ compNat (xcLS1_tw_B7_mateF S₁ η cL cR) S₇ ≪≫
          whiskerLeftIso (v' ≫ t) σ₇) ≪≫
      (α_ pE (v' ≫ t) k').symm ≪≫ whiskerRightIso (xcLS1_tw_B7_ψF γ' ϖ κ χL) k' ≪≫ α_ (n₁ ≫ w₂) u' k').hom =
    xcLS1_tw_B7_coreF γ χ₃ τℓ
      (whiskerLeftIso p ((λ_ (b₁ ≫ b₂')).symm ≪≫ whiskerRightIso η (b₁ ≫ b₂') ≪≫ α_ v' v (b₁ ≫ b₂')) ≪≫
        (α_ p v' (v ≫ (b₁ ≫ b₂'))).symm ≪≫ whiskerRightIso ϖ (v ≫ (b₁ ≫ b₂')) ≪≫ α_ n₁ (n₂ ≫ u) (v ≫ (b₁ ≫ b₂')) ≪≫
        whiskerLeftIso n₁ (α_ n₂ u (v ≫ (b₁ ≫ b₂'))) ≪≫ (α_ n₁ n₂ (u ≫ (v ≫ (b₁ ≫ b₂')))).symm).hom
      (xcLS1_tw_B7_ΦF S₁ σ₀ σ₆ S₇ σ₇) κ χL := by
  subst hM
  have hξ : ξ ≪≫ whiskerRightIso γ' (b₁E ≫ b₂E) =
      (γ ≪≫ χ₃.symm ≪≫ whiskerLeftIso p (whiskerLeftIso b₁ τℓ.symm)) ≪≫ (whiskerLeftIso p cL).symm := by
    rw [← hT]; ext; simp
  have hξ' := congrArg Iso.hom hξ
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc] at hξ'
  simp only [xcLS1_tw_B7_mateF, xcLS1_tw_B7_ψF, xcLS1_tw_B7_coreF, xcLS1_tw_B7_ΦF, compNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = ξ.hom ▷ m ⊗≫
        (pE ◁ ((λ_ (b₁E ≫ b₂E)).inv ▷ m ≫ η.hom ▷ (b₁E ≫ b₂E) ▷ m ⊗≫ (v' ≫ v) ◁ (cL.hom ▷ m) ⊗≫
          v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ≫
          γ'.hom ▷ (v' ≫ (t ≫ k'))) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        bicategory
    _ = ξ.hom ▷ m ⊗≫
        (γ'.hom ▷ ((b₁E ≫ b₂E) ≫ m) ≫
          p ◁ ((λ_ (b₁E ≫ b₂E)).inv ▷ m ≫ η.hom ▷ (b₁E ≫ b₂E) ▷ m ⊗≫ (v' ≫ v) ◁ (cL.hom ▷ m) ⊗≫
            v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom))) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange γ'.hom]
    _ = (ξ.hom ≫ γ'.hom ▷ (b₁E ≫ b₂E)) ▷ m ⊗≫
        p ◁ ((λ_ (b₁E ≫ b₂E)).inv ▷ m ≫ η.hom ▷ (b₁E ≫ b₂E) ▷ m ⊗≫ (v' ≫ v) ◁ (cL.hom ▷ m) ⊗≫
          v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        bicategory
    _ = (γ.hom ≫ χ₃.inv ≫ p ◁ b₁ ◁ τℓ.inv ≫ p ◁ cL.inv) ▷ m ⊗≫
        p ◁ ((λ_ (b₁E ≫ b₂E)).inv ▷ m ≫ η.hom ▷ (b₁E ≫ b₂E) ▷ m ⊗≫ (v' ≫ v) ◁ (cL.hom ▷ m) ⊗≫
          v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [hξ']
    _ = γ.hom ▷ m ⊗≫ χ₃.inv ▷ m ⊗≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m ⊗≫
        p ◁ ((𝟙 a₃ ◁ (cL.inv ▷ m) ≫ η.hom ▷ ((b₁E ≫ b₂E) ≫ m)) ⊗≫ (v' ≫ v) ◁ (cL.hom ▷ m) ⊗≫
          v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        bicategory
    _ = γ.hom ▷ m ⊗≫ χ₃.inv ▷ m ⊗≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m ⊗≫
        p ◁ ((η.hom ▷ ((b₁ ≫ b₂') ≫ m) ≫ (v' ≫ v) ◁ (cL.inv ▷ m)) ⊗≫ (v' ≫ v) ◁ (cL.hom ▷ m) ⊗≫
          v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange η.hom (cL.inv ▷ m)]
    _ = γ.hom ▷ m ⊗≫ χ₃.inv ▷ m ⊗≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m ⊗≫
        p ◁ (η.hom ▷ ((b₁ ≫ b₂') ≫ m) ⊗≫ (v' ≫ v) ◁ ((cL.inv ≫ cL.hom) ▷ m) ⊗≫
          v' ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        ϖ.hom ▷ (t ≫ k') ⊗≫ (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        bicategory
    _ = γ.hom ▷ m ⊗≫ χ₃.inv ▷ m ⊗≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m ⊗≫ p ◁ (η.hom ▷ ((b₁ ≫ b₂') ≫ m)) ⊗≫
        ((p ≫ v') ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom) ≫
          ϖ.hom ▷ (t ≫ k')) ⊗≫
        (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = γ.hom ▷ m ⊗≫ χ₃.inv ▷ m ⊗≫ (p ◁ (b₁ ◁ τℓ.inv)) ▷ m ⊗≫ p ◁ (η.hom ▷ ((b₁ ≫ b₂') ≫ m)) ⊗≫
        (ϖ.hom ▷ ((v ≫ (b₁ ≫ b₂')) ≫ m) ≫
          (n₁ ≫ (n₂ ≫ u)) ◁ (S₁.inv ▷ m ≫ (ρ_ k₀).hom ▷ m ≫ σ₀.hom ▷ m ≫ σ₆.inv ▷ m ≫ S₇.hom ≫ t ◁ σ₇.hom)) ⊗≫
        (n₁ ≫ n₂) ◁ (κ.inv ▷ k') ⊗≫ (n₁ ◁ χL.hom) ▷ (u' ≫ k') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange ϖ.hom]
    _ = _ := by
        bicategory

/-- **The frame of the last end.** The left-hand side is `sinkAcrossB7g` unfolded with `sbp`, `sinkRegroup_eq`, `core_eq` and `c_eq`
rewritten in; the right-hand side is the statement of `xcLS1_tw_B7_sq` with Lemma I rewritten in. -/
theorem xcLS1_tw_B7_frame (γ : sE ≅ s) (ν : (n₁ ≫ n₂) ≫ (n₁' ≫ n₂') ≅ 𝟙 a₀) (χ₃ : p ≫ (b₁ ≫ b₂) ≅ s)
    (π : n₁' ≫ (n₂' ≫ p) ≅ u ≫ v) (τℓ : b₂' ≅ b₂) (S₁ : k₀ ≫ 𝟙 wy ≅ v ≫ (b₁ ≫ b₂')) (σ₀ : k₀ ≅ k) (σ₆ : kE ≅ k)
    (S₇ : kE ≫ m ≅ t ≫ kR) (σ₇ : kR ≅ k') (κ : t' ≫ u' ≅ u ≫ t) (χL : n₂ ≫ t' ≅ w₂)
    (ξ : sE ≅ pE ≫ (b₁E ≫ b₂E)) (η : 𝟙 a₃ ≅ v' ≫ v) (cL : b₁E ≫ b₂E ≅ b₁ ≫ b₂') (cR : k₀ ≅ kE) (γ' : pE ≅ p)
    (ϖ : p ≫ v' ≅ n₁ ≫ (n₂ ≫ u))
    (hT : ξ ≪≫ whiskerRightIso γ' (b₁E ≫ b₂E) ≪≫ whiskerLeftIso p cL =
      γ ≪≫ χ₃.symm ≪≫ whiskerLeftIso p (whiskerLeftIso b₁ τℓ.symm))
    (hM : σ₀ ≪≫ σ₆.symm = cR)
    (hP : (λ_ (p ≫ (b₁ ≫ b₂'))).symm ≪≫ whiskerRightIso ν.symm (p ≫ (b₁ ≫ b₂')) ≪≫
        α_ (n₁ ≫ n₂) (n₁' ≫ n₂') (p ≫ (b₁ ≫ b₂')) ≪≫
        whiskerLeftIso (n₁ ≫ n₂) ((α_ (n₁' ≫ n₂') p (b₁ ≫ b₂')).symm ≪≫
          whiskerRightIso (α_ n₁' n₂' p ≪≫ π) (b₁ ≫ b₂') ≪≫ α_ u v (b₁ ≫ b₂')) =
      whiskerLeftIso p ((λ_ (b₁ ≫ b₂')).symm ≪≫ whiskerRightIso η (b₁ ≫ b₂') ≪≫ α_ v' v (b₁ ≫ b₂')) ≪≫
        (α_ p v' (v ≫ (b₁ ≫ b₂'))).symm ≪≫ whiskerRightIso ϖ (v ≫ (b₁ ≫ b₂')) ≪≫ α_ n₁ (n₂ ≫ u) (v ≫ (b₁ ≫ b₂')) ≪≫
        whiskerLeftIso n₁ (α_ n₂ u (v ≫ (b₁ ≫ b₂'))) ≪≫ (α_ n₁ n₂ (u ≫ (v ≫ (b₁ ≫ b₂')))).symm) :
    whiskerRightIso γ m ≪≫ (λ_ (s ≫ m)).symm ≪≫ whiskerRightIso ν.symm (s ≫ m) ≪≫
      α_ (n₁ ≫ n₂) (n₁' ≫ n₂') (s ≫ m) ≪≫
      whiskerLeftIso (n₁ ≫ n₂)
        ((α_ (n₁' ≫ n₂') s m).symm ≪≫ whiskerRightIso (xcLS1_tw_B7_regroupF χ₃ π τℓ S₁ σ₀).symm m ≪≫
          (xcLS1_tw_B7_sbpF σ₆ S₇ σ₇ κ).symm) ≪≫
      (α_ (n₁ ≫ n₂) t' (u' ≫ k')).symm ≪≫
      whiskerRightIso (α_ n₁ n₂ t' ≪≫ whiskerLeftIso n₁ χL) (u' ≫ k') =
    whiskerRightIso ξ m ≪≫ α_ pE (b₁E ≫ b₂E) m ≪≫
      whiskerLeftIso pE
        (whiskerLeftIso (b₁E ≫ b₂E) (λ_ m).symm ≪≫ compNat (xcLS1_tw_B7_mateF S₁ η cL cR) S₇ ≪≫
          whiskerLeftIso (v' ≫ t) σ₇) ≪≫
      (α_ pE (v' ≫ t) k').symm ≪≫ whiskerRightIso (xcLS1_tw_B7_ψF γ' ϖ κ χL) k' ≪≫ α_ (n₁ ≫ w₂) u' k' := by
  ext
  rw [xcLS1_tw_B7_frameL, xcLS1_tw_B7_frameR γ χ₃ τℓ S₁ σ₀ σ₆ S₇ σ₇ κ χL ξ η cL cR γ' ϖ hT hM, hP]

end Frame

end TwoDualizableData
end Cattrace
