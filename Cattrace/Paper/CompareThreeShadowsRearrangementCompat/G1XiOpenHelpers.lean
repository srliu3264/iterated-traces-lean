import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# G1 helpers for the `openF`/Ξ exchanges of the two pentagon residues: tail-naturality of whiskered chains
(`lem_compare_3_shadows_rearrangement_compat` and `…_right`, G3; pieces `rcL_xiSlot_exchange`, `rcL_xiPent_exchange`,
`rcR_openSlot_Xi`, `rcR_openPent_Xi`; G1 hand B, 2026-10-31)

Pure bicategory. The Ξ's of both residues are whiskered chains `pre ◁ (R(t) ≪≫ X ▷ t ≪≫ Q(t)⁻¹)`: a re-association chain `R(t)`
of the right-nested braid block onto `Π ⊙ t`, the braid comparison `X` on the block, and the inverse chain `Q(t)⁻¹` of the other
block. Each part is natural in the tail `t` (`associator_inv_naturality_right` for the chains; the middle by the landed
`whiskerLeftIso_whiskerRightIso_exchange` of `SlotUnitForms.UnitCarry`), so a 2-cell `θ : t ≅ t'` acting in the tail (the opening
`openF`) passes the whole Ξ. The lemmas are stated at the `Iso` level in exactly the shapes the frozen definitions use
(`whiskerLeftIso _ (… ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm`), so that the frozen theorems are closed by `exact` after unfolding,
without any rewriting on the ten-strand words. `rcLg1_detour` folds the `assoc`/`assoc'` detours that `BicategoricalCoherence`
resolution makes at a composite event (`Iso.refl _ ≪⊗≫ Iso.refl _` of the left slot's openings).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B]

section Lift

variable {a b c : B}

/-- Lifting an equation of two-step composites through one `whiskerLeftIso` layer (`Iso` level). -/
theorem rcLg1_wL_trans_eq {f : a ⟶ b} {g₁ g₂ g₃ g₄ : b ⟶ c} {x : g₁ ≅ g₂} {y : g₂ ≅ g₃} {z : g₁ ≅ g₄} {w : g₄ ≅ g₃}
    (h : x ≪≫ y = z ≪≫ w) :
    whiskerLeftIso f x ≪≫ whiskerLeftIso f y = whiskerLeftIso f z ≪≫ whiskerLeftIso f w := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom] at h'
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, ← whiskerLeft_comp]
  exact congrArg _ h'

/-- The same at the level of `hom`s (the right residue's statements are hom-level). -/
theorem rcLg1_wL_hom_eq {f : a ⟶ b} {g₁ g₂ g₃ g₄ : b ⟶ c} {x : g₁ ≅ g₂} {y : g₂ ≅ g₃} {z : g₁ ≅ g₄} {w : g₄ ≅ g₃}
    (h : x.hom ≫ y.hom = z.hom ≫ w.hom) :
    (whiskerLeftIso f x).hom ≫ (whiskerLeftIso f y).hom = (whiskerLeftIso f z).hom ≫ (whiskerLeftIso f w).hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp]
  exact congrArg _ h

/-- Hom-level lifting when both Ξ sides are two-step `Iso.trans` (the right slot's `gamma1SlotRXi`). -/
theorem rcLg1_wL_hom_trans_eq {f : a ⟶ b} {g₁ g₂ g₃ g₄ g₅ g₆ : b ⟶ c} {x : g₁ ≅ g₂} {y₁ : g₂ ≅ g₅} {y₂ : g₅ ≅ g₃}
    {z₁ : g₁ ≅ g₆} {z₂ : g₆ ≅ g₄} {w : g₄ ≅ g₃}
    (h : x.hom ≫ (y₁ ≪≫ y₂).hom = (z₁ ≪≫ z₂).hom ≫ w.hom) :
    (whiskerLeftIso f x).hom ≫ (whiskerLeftIso f y₁ ≪≫ whiskerLeftIso f y₂).hom =
      (whiskerLeftIso f z₁ ≪≫ whiskerLeftIso f z₂).hom ≫ (whiskerLeftIso f w).hom := by
  simp only [Iso.trans_hom] at h
  simp only [Iso.trans_hom, whiskerLeftIso_hom, ← whiskerLeft_comp]
  exact congrArg _ h

end Lift

section Chain

variable {a b c e : B}

/-- Base of a re-association chain: `(α_ f₁ f₂ t)⁻¹` is natural in `t`. -/
theorem rcLg1_reassocInv_base {f₁ : a ⟶ b} {f₂ : b ⟶ e} {t t' : e ⟶ c} (θ : t ≅ t') :
    whiskerLeftIso f₁ (whiskerLeftIso f₂ θ) ≪≫ (α_ f₁ f₂ t').symm =
      (α_ f₁ f₂ t).symm ≪≫ whiskerLeftIso (f₁ ≫ f₂) θ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, associator_inv_naturality_right]

/-- Step: one more factor `f` in front of a chain `R : g ≅ blk ≫ t` that is natural in `t`. -/
theorem rcLg1_reassocInv_step {f : a ⟶ b} {g g' : b ⟶ c} {blk : b ⟶ e} {t t' : e ⟶ c}
    {W : g ≅ g'} {R : g ≅ blk ≫ t} {R' : g' ≅ blk ≫ t'} {θ : t ≅ t'}
    (h : W ≪≫ R' = R ≪≫ whiskerLeftIso blk θ) :
    whiskerLeftIso f W ≪≫ (whiskerLeftIso f R' ≪≫ (α_ f blk t').symm) =
      (whiskerLeftIso f R ≪≫ (α_ f blk t).symm) ≪≫ whiskerLeftIso (f ≫ blk) θ := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerLeftIso_hom] at h'
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, h', whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- Naturality of the inverse of a chain: from `W ≪≫ Q' = Q ≪≫ V` get `V ≪≫ Q'⁻¹ = Q⁻¹ ≪≫ W`. -/
theorem rcLg1_symm_nat {g g' p p' : a ⟶ b} {W : g ≅ g'} {Q : g ≅ p} {Q' : g' ≅ p'} {V : p ≅ p'}
    (h : W ≪≫ Q' = Q ≪≫ V) : V ≪≫ Q'.symm = Q.symm ≪≫ W := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom] at h'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h']

end Chain

section Assemble

variable {a b : B}

/-- Two blocks in a row, each passing `θ`. -/
theorem rcLg1_assemble2 {g g' p p' u u' : a ⟶ b} {W : g ≅ g'} {R : g ≅ p} {R' : g' ≅ p'} {V : p ≅ p'}
    {S : p ≅ u} {S' : p' ≅ u'} {W' : u ≅ u'}
    (hR : W ≪≫ R' = R ≪≫ V) (hS : V ≪≫ S' = S ≪≫ W') :
    W ≪≫ (R' ≪≫ S') = (R ≪≫ S) ≪≫ W' := by
  rw [← Iso.trans_assoc, hR, Iso.trans_assoc, hS, Iso.trans_assoc]

/-- An `Iso`-level square gives the hom-level one. -/
theorem rcLg1_hom_of_iso_eq {g g' p u : a ⟶ b} {x : g ≅ g'} {y : g' ≅ u} {z : g ≅ p} {w : p ≅ u}
    (h : x ≪≫ y = z ≪≫ w) : x.hom ≫ y.hom = z.hom ≫ w.hom := by
  simpa only [Iso.trans_hom] using congrArg Iso.hom h

/-- Three blocks in a row, each passing `θ` (`W` in, `W'` out). -/
theorem rcLg1_assemble3 {g g' p p' q q' u u' : a ⟶ b} {W : g ≅ g'} {R : g ≅ p} {R' : g' ≅ p'} {V : p ≅ p'}
    {M : p ≅ q} {M' : p' ≅ q'} {V' : q ≅ q'} {S : q ≅ u} {S' : q' ≅ u'} {W' : u ≅ u'}
    (hR : W ≪≫ R' = R ≪≫ V) (hM : V ≪≫ M' = M ≪≫ V') (hS : V' ≪≫ S' = S ≪≫ W') :
    W ≪≫ (R' ≪≫ (M' ≪≫ S')) = (R ≪≫ (M ≪≫ S)) ≪≫ W' := by
  rw [← Iso.trans_assoc, hR, Iso.trans_assoc, ← Iso.trans_assoc V, hM, Iso.trans_assoc, hS]
  simp only [Iso.trans_assoc]

/-- Four blocks, the first two grouped as the chain lemma delivers them. -/
theorem rcLg1_assemble4 {g g' p₀ p₀' p p' q q' u u' : a ⟶ b} {W : g ≅ g'} {R₁ : g ≅ p₀} {R₂ : p₀ ≅ p}
    {R₁' : g' ≅ p₀'} {R₂' : p₀' ≅ p'} {V : p ≅ p'}
    {M : p ≅ q} {M' : p' ≅ q'} {V' : q ≅ q'} {S : q ≅ u} {S' : q' ≅ u'} {W' : u ≅ u'}
    (hR : W ≪≫ (R₁' ≪≫ R₂') = (R₁ ≪≫ R₂) ≪≫ V) (hM : V ≪≫ M' = M ≪≫ V') (hS : V' ≪≫ S' = S ≪≫ W') :
    W ≪≫ (R₁' ≪≫ (R₂' ≪≫ (M' ≪≫ S'))) = (R₁ ≪≫ (R₂ ≪≫ (M ≪≫ S))) ≪≫ W' := by
  simpa only [Iso.trans_assoc] using rcLg1_assemble3 hR hM hS

end Assemble

section Detour

variable {a b c e : B}

/-- A coherence detour at a composite event `f ≫ g` folds to one whisker layer (`comp_whiskerLeft`). -/
theorem rcLg1_detour {f : a ⟶ b} {g : b ⟶ e} {h h' : e ⟶ c} (θ : h ≅ h') :
    α_ f g h ≪≫ (whiskerLeftIso f (whiskerLeftIso g θ) ≪≫ (α_ f g h').symm) = whiskerLeftIso (f ≫ g) θ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, comp_whiskerLeft]

/-- The detour with a continuation after it. -/
theorem rcLg1_detour_assoc {f : a ⟶ b} {g : b ⟶ e} {h h' : e ⟶ c} (θ : h ≅ h') {m : a ⟶ c} (κ : (f ≫ g) ≫ h' ≅ m) :
    α_ f g h ≪≫ (whiskerLeftIso f (whiskerLeftIso g θ) ≪≫ ((α_ f g h').symm ≪≫ κ)) =
      whiskerLeftIso (f ≫ g) θ ≪≫ κ := by
  rw [← rcLg1_detour θ]
  simp only [Iso.trans_assoc]

end Detour

end Cattrace
