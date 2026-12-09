import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Steps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# The core-instance encoding kit, layer W (module 4a): Σ-cells under casts, composites and braid words (W4Core)

The per-kind lemmas of layer W relate a landed Σ brick to the carrier's `standardSwap`, i.e. to `blockInterchange (I.cell e₁) (placed I e₂ ρ)`
at the window's standard layout. Everything that separates the two is bookkeeping of the two arguments of `blockInterchange`: casts at their
ends, a composite argument (GM2: `blockInterchange_comp_right_hom`/`_left_hom`), and braid words of the other strands (QS.3: `Σ_{f,γ}` is a cast
for a braid word `γ`, the carrier's `isCast_blockInterchange_of_isBraidWord`; its mirror for the first argument is proved here). All of it is
stated in the cast-conjugation calculus `Cattrace.CastConj W θ` (`θ = eqToHom p ≫ W ≫ eqToHom q`, NecklaceSigma/Tensorator). Node
`lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Equal and cast-conjugated arguments -/

/-- Σ at an equal second argument. -/
theorem blockInterchange_castConj_of_eq_snd {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (hg : g' = g) :
    CastConj (blockInterchange f g).hom (blockInterchange f g').hom := by
  subst hg; exact CastConj.refl _

/-- Σ at an equal first argument. -/
theorem blockInterchange_castConj_of_eq_fst {X X' Y Y' : B} {f f' : X ⟶ X'} (hf : f' = f) (g : Y ⟶ Y') :
    CastConj (blockInterchange f g).hom (blockInterchange f' g).hom := by
  subst hf; exact CastConj.refl _

/-- A 2-cell whiskered by the identity 1-cells on both sides is itself, up to casts. -/
theorem castConj_id_whisker {X Y : B} {s t : X ⟶ Y} (W : s ⟶ t) : CastConj ((𝟙 X ◁ W) ▷ 𝟙 Y) W :=
  ⟨by simp, by simp, by
    simp [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToHom_trans_assoc, eqToHom_trans]⟩

/-- Σ with the second argument conjugated by casts at its ends: the object casts come out as whiskers. -/
theorem blockInterchange_castConj_cast_snd {X X' Y Y' Y₀ Y₀' : B} (f : X ⟶ X') (g : Y ⟶ Y') (p : Y₀ = Y) (q : Y' = Y₀') :
    CastConj ((eqToHom (congrArg (X ⊗ ·) p) ◁ (blockInterchange f g).hom) ▷ eqToHom (congrArg (X' ⊗ ·) q))
      (blockInterchange f (eqToHom p ≫ g ≫ eqToHom q)).hom := by
  subst p q
  simp only [eqToHom_refl]
  exact (blockInterchange_castConj_of_eq_snd f (by simp)).trans (castConj_id_whisker _)

/-- Σ with the first argument conjugated by casts at its ends: the object casts come out as whiskers. -/
theorem blockInterchange_castConj_cast_fst {X X' Y Y' X₀ X₀' : B} (f : X ⟶ X') (g : Y ⟶ Y') (p : X₀ = X) (q : X' = X₀') :
    CastConj ((eqToHom (congrArg (· ⊗ Y) p) ◁ (blockInterchange f g).hom) ▷ eqToHom (congrArg (· ⊗ Y') q))
      (blockInterchange (eqToHom p ≫ f ≫ eqToHom q) g).hom := by
  subst p q
  simp only [eqToHom_refl]
  exact (blockInterchange_castConj_of_eq_fst (by simp) g).trans (castConj_id_whisker _)

/-! ### Composite arguments with a cast factor (GM2 with the cast factors absorbed) -/

/-- `Σ_{f, g₁ ≫ g₂}` is `Σ_{f, g₂}` under `𝟙 X ⊗ₘ g₁` when `Σ_{f, g₁}` is a cast. -/
theorem blockInterchange_castConj_comp_snd_right {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'')
    (h₁ : IsCastIso (blockInterchange f g₁)) :
    CastConj ((𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom) (blockInterchange f (g₁ ≫ g₂)).hom := by
  rw [blockInterchange_comp_right_hom]
  exact CastConj.comp_left ((isCast_tensorLeftComp X g₁ g₂).inv.whiskerRight _)
    (CastConj.comp_left (IsCastIso.associator _ _ _)
      (CastConj.comp_right (CastConj.refl _)
        ((IsCastIso.associator _ _ _).inv.comp ((h₁.whiskerRight _).comp
          ((IsCastIso.associator _ _ _).comp (IsCast.whiskerLeft _ (isCast_tensorLeftComp X' g₁ g₂)))))))

/-- `Σ_{f, g₁ ≫ g₂}` is `Σ_{f, g₁}` whiskered by `𝟙 X' ⊗ₘ g₂` when `Σ_{f, g₂}` is a cast. -/
theorem blockInterchange_castConj_comp_snd_left {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'')
    (h₂ : IsCastIso (blockInterchange f g₂)) :
    CastConj ((blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂)) (blockInterchange f (g₁ ≫ g₂)).hom := by
  rw [blockInterchange_comp_right_hom]
  exact CastConj.comp_left ((isCast_tensorLeftComp X g₁ g₂).inv.whiskerRight _)
    (CastConj.comp_left (IsCastIso.associator _ _ _)
      (CastConj.comp_left (IsCast.whiskerLeft _ h₂)
        (CastConj.comp_left (IsCastIso.associator _ _ _).inv
          (CastConj.comp_right (CastConj.refl _)
            ((IsCastIso.associator _ _ _).comp (IsCast.whiskerLeft _ (isCast_tensorLeftComp X' g₁ g₂)))))))

/-- `Σ_{u ≫ v, G}` is `Σ_{u, G}` whiskered by `v ⊗ₘ 𝟙 Y'` when `Σ_{v, G}` is a cast. -/
theorem blockInterchange_castConj_comp_fst_left {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hv : IsCastIso (blockInterchange v G)) :
    CastConj ((blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y')) (blockInterchange (u ≫ v) G).hom := by
  rw [blockInterchange_comp_left_hom]
  exact CastConj.comp_left (IsCast.whiskerLeft _ (isCast_tensorRightComp u v Y').inv)
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_right (CastConj.refl _)
        ((IsCastIso.associator _ _ _).comp ((IsCast.whiskerLeft _ hv).comp
          ((IsCastIso.associator _ _ _).inv.comp ((isCast_tensorRightComp u v Y).whiskerRight _))))))

/-- `Σ_{u ≫ v, G}` is `Σ_{v, G}` under `u ⊗ₘ 𝟙 Y` when `Σ_{u, G}` is a cast. -/
theorem blockInterchange_castConj_comp_fst_right {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hu : IsCastIso (blockInterchange u G)) :
    CastConj ((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).hom) (blockInterchange (u ≫ v) G).hom := by
  rw [blockInterchange_comp_left_hom]
  exact CastConj.comp_left (IsCast.whiskerLeft _ (isCast_tensorRightComp u v Y').inv)
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_left (hu.whiskerRight _)
        (CastConj.comp_left (IsCastIso.associator _ _ _)
          (CastConj.comp_right (CastConj.refl _)
            ((IsCastIso.associator _ _ _).inv.comp ((isCast_tensorRightComp u v Y).whiskerRight _))))))

/-! ### Braid words in the first argument are cast partners (the mirror of the carrier's `isCast_interchanger_of_isBraidWord`) -/

/-- The interchanger with a composite first argument is a cast when it is one for both factors (`interchanger_comp_left_eqToHom`). -/
theorem isCast_interchanger_comp_fst {X X' X'' Y Y' : B} {f : X ⟶ X'} {f' : X' ⟶ X''} (k : Y ⟶ Y')
    (h : IsCastIso (interchanger f k)) (h' : IsCastIso (interchanger f' k)) : IsCastIso (interchanger (f ≫ f') k) := by
  show IsCast (interchanger (f ≫ f') k).hom
  rw [interchanger_comp_left_eqToHom]
  exact (IsCast.eqToHom _).comp ((IsCast.whiskerLeft _ h').comp ((IsCast.eqToHom _).comp
    ((h.whiskerRight _).comp (IsCast.eqToHom _))))

/-- `Σ_{letter, g}` is a cast: the bottom letter is `assocInv ≫ (braid ⊗ₘ 𝟙) ≫ assoc` (casts and a braid whiskered on the right, moved
onto `g` by `isCast_interchanger_tensorHom_id_middle_iff`, QS.3 `isCast_interchanger_braid_fst`); a letter under a strand is `𝟙 ⊗ₘ -` of a
letter (`isCast_interchanger_id_tensorHom_left_of`). -/
theorem isCast_interchanger_letterCell_fst (obj : Strand m → B) :
    ∀ (k : ℕ) (σ : List (Strand m)) {Y Y' : B} (g : Y ⟶ Y'), IsCastIso (interchanger (letterCell obj k σ) g)
  | 0, [], _, _, g => isCast_interchanger_id_fst _ g
  | 0, [_], _, _, g => isCast_interchanger_id_fst _ g
  | 0, a :: b :: τ, _, _, g => by
    show IsCastIso (interchanger (assocInv (obj a) (obj b) (tensorStrands obj τ) ≫
      (braid (obj a) (obj b) ⊗ₘ 𝟙 (tensorStrands obj τ)) ≫ assoc (obj b) (obj a) (tensorStrands obj τ)) g)
    rw [assocInv_eqToHom, assoc_eqToHom]
    exact isCast_interchanger_comp_fst g (isCast_interchanger_eqToHom_fst _ g)
      (isCast_interchanger_comp_fst g
        ((isCast_interchanger_tensorHom_id_middle_iff (braid (obj a) (obj b)) _ g).mpr (isCast_interchanger_braid_fst _))
        (isCast_interchanger_eqToHom_fst _ g))
  | _ + 1, [], _, _, g => isCast_interchanger_id_fst _ g
  | k + 1, a :: τ, _, _, g =>
    isCast_interchanger_id_tensorHom_left_of (obj a) (isCast_interchanger_letterCell_fst obj k τ g)

/-- `Σ_{word, g}` is a cast (letters composed). -/
theorem isCast_interchanger_arrWordCell_fst (obj : Strand m → B) (σ : List (Strand m)) (w : List ℕ) {Y Y' : B} (g : Y ⟶ Y') :
    IsCastIso (interchanger (arrWordCell obj σ w) g) := by
  induction w generalizing σ with
  | nil => exact isCast_interchanger_id_fst _ g
  | cons k w ih =>
    show IsCastIso (interchanger (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) g)
    exact isCast_interchanger_comp_fst g (isCast_interchanger_letterCell_fst obj k σ g) (ih _)

/-- `Σ_{γ, g}` is a cast for every braid word `γ`. -/
theorem isCast_interchanger_of_isBraidWord_fst {obj : Strand m → B} {σ τ : List (Strand m)}
    {γ : tensorStrands obj σ ⟶ tensorStrands obj τ} (hγ : IsBraidWord obj γ) {Y Y' : B} (g : Y ⟶ Y') :
    IsCastIso (interchanger γ g) := by
  obtain ⟨w, h, rfl⟩ := hγ
  exact isCast_interchanger_comp_fst g (isCast_interchanger_arrWordCell_fst obj σ w g) (isCast_interchanger_eqToHom_fst _ g)

/-- A braid word is a cast partner in the FIRST argument of `blockInterchange` (the mirror of the carrier's
`isCast_blockInterchange_of_isBraidWord`). -/
theorem isCast_blockInterchange_of_isBraidWord_fst {obj : Strand m → B} {σ τ : List (Strand m)}
    {γ : tensorStrands obj σ ⟶ tensorStrands obj τ} (hγ : IsBraidWord obj γ) {Y Y' : B} (g : Y ⟶ Y') :
    IsCastIso (blockInterchange γ g) := by
  rw [blockInterchange_eq_interchanger_symm]
  exact (isCast_interchanger_of_isBraidWord_fst hγ g).symm

/-! ### The sandwich: braid words around an argument move out as whiskers -/

/-- **Σ-sandwich (second argument).** `Σ_{f, β ≫ g ≫ β'}` with braid words `β`, `β'` is `Σ_{f, g}` under `𝟙 X ⊗ₘ β` and whiskered by
`𝟙 X' ⊗ₘ β'`, up to casts. -/
theorem blockInterchange_castConj_braidWord_snd {X X' : B} (f : X ⟶ X') {obj : Strand m → B} {σ τ σ' τ' : List (Strand m)}
    {β : tensorStrands obj σ ⟶ tensorStrands obj τ} (hβ : IsBraidWord obj β) (g : tensorStrands obj τ ⟶ tensorStrands obj σ')
    {β' : tensorStrands obj σ' ⟶ tensorStrands obj τ'} (hβ' : IsBraidWord obj β') :
    CastConj ((𝟙 X ⊗ₘ β) ◁ ((blockInterchange f g).hom ▷ (𝟙 X' ⊗ₘ β'))) (blockInterchange f (β ≫ g ≫ β')).hom :=
  (blockInterchange_castConj_comp_snd_right f β (g ≫ β') (isCast_blockInterchange_of_isBraidWord f hβ)).trans
    ((blockInterchange_castConj_comp_snd_left f g β' (isCast_blockInterchange_of_isBraidWord f hβ')).whiskerLeft _)

/-- **Σ-sandwich (first argument).** `Σ_{α ≫ f ≫ α', G}` with braid words `α`, `α'` is `Σ_{f, G}` under `α ⊗ₘ 𝟙 Y` and whiskered by
`α' ⊗ₘ 𝟙 Y'`, up to casts. -/
theorem blockInterchange_castConj_braidWord_fst {obj : Strand m → B} {σ τ σ' τ' : List (Strand m)}
    {α : tensorStrands obj σ ⟶ tensorStrands obj τ} (hα : IsBraidWord obj α) (f : tensorStrands obj τ ⟶ tensorStrands obj σ')
    {α' : tensorStrands obj σ' ⟶ tensorStrands obj τ'} (hα' : IsBraidWord obj α') {Y Y' : B} (G : Y ⟶ Y') :
    CastConj ((α ⊗ₘ 𝟙 Y) ◁ ((blockInterchange f G).hom ▷ (α' ⊗ₘ 𝟙 Y'))) (blockInterchange (α ≫ f ≫ α') G).hom :=
  (blockInterchange_castConj_comp_fst_right α (f ≫ α') G (isCast_blockInterchange_of_isBraidWord_fst hα G)).trans
    ((blockInterchange_castConj_comp_fst_left f α' G (isCast_blockInterchange_of_isBraidWord_fst hα' G)).whiskerLeft _)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
