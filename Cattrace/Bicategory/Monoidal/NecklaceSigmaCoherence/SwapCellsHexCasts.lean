import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCellsKit
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator

/-!
# Coherence of Σ-galleries, hexagon kit: cast calculus, the flat core, the letters and blocks of the six windows

PART module of `Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence` (G2 hand et, 2026-11-17), between `SwapCellsKit` and `SwapCells`:
the cast calculus for the hexagon (`CastConj` utilities, N4 `blockInterchange_inv_eqToHom_conj`, the windows in Gray form,
`castConj_standardSwap`), the flat core `hexagon_core_flat` (`sigma_hexagon_rest_back` at `θ = blockInterchange g h` as a cast-conjugacy
of the six flat cells), and the FROZEN definitions of the six window normalizations (`HEXAGON_PLAN.md`): the block braids `blockLetter`,
`bottomLetter`, `moveToBottom`, `moveToTop`, the event-under-blocks chains `deepBlock`, `deepBlock₂`, the six Gray cells `hexCellW₁ … hexCellV₃`
and the ambient casts `hexP`, `hexQ`. The three normalizations W₃, V₁, V₃ are lv's (text protocol, `stubs/HexWindows.lean`); W₁, W₂, V₂,
the layouts and the assembly are et's (`SwapCells`).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section HexCasts

/-! ### Cast calculus for the hexagon: congruences, cast-conjugates (`CastConj`), the windows in Gray form -/

/-! ### Cast calculus for the window cells -/

/-- `f ⊗ 𝟙` of equal 0-cells, through the casts. -/
theorem tensorHom_id_congr {X X' Z Z' : B} (f : X ⟶ X') (p : Z = Z') :
    f ⊗ₘ 𝟙 Z = eqToHom (congrArg (X ⊗ ·) p) ≫ (f ⊗ₘ 𝟙 Z') ≫ eqToHom (congrArg (X' ⊗ ·) p).symm := by
  subst p; simp

/-- Left whiskering by equal 1-cells agrees up to casts. -/
theorem whiskerLeft_eq_cast {a b c : B} {u u' : a ⟶ b} (hu : u = u') {f g : b ⟶ c} (θ : f ⟶ g) :
    u ◁ θ = eqToHom (by rw [hu]) ≫ u' ◁ θ ≫ eqToHom (by rw [hu]) := by
  subst hu; simp

/-- Right whiskering by equal 1-cells agrees up to casts. -/
theorem whiskerRight_eq_cast {a b c : B} {f g : a ⟶ b} (θ : f ⟶ g) {v v' : b ⟶ c} (hv : v = v') :
    θ ▷ v = eqToHom (by rw [hv]) ≫ θ ▷ v' ≫ eqToHom (by rw [hv]) := by
  subst hv; simp

/-- The source 1-cells of N4. -/
theorem blockInterchange_eqToHom_conj_src_eq {X X' Y₀ Y Y' Y₁ : B} (f : X ⟶ X') (p : Y₀ = Y) (k : Y ⟶ Y') (q : Y' = Y₁) :
    (f ⊗ₘ 𝟙 Y₀) ≫ (𝟙 X' ⊗ₘ (eqToHom p ≫ k ≫ eqToHom q)) =
      eqToHom (congrArg (X ⊗ ·) p) ≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ eqToHom (congrArg (X' ⊗ ·) q) := by
  subst p q; simp

/-- The target 1-cells of N4. -/
theorem blockInterchange_eqToHom_conj_tgt_eq {X X' Y₀ Y Y' Y₁ : B} (f : X ⟶ X') (p : Y₀ = Y) (k : Y ⟶ Y') (q : Y' = Y₁) :
    (𝟙 X ⊗ₘ (eqToHom p ≫ k ≫ eqToHom q)) ≫ (f ⊗ₘ 𝟙 Y₁) =
      eqToHom (congrArg (X ⊗ ·) p) ≫ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ eqToHom (congrArg (X' ⊗ ·) q) := by
  subst p q; simp

/-- **N4**: the swap cell of `f` with a cast-conjugated block is the swap cell of `f` with the block, whiskered by the casts. -/
theorem blockInterchange_inv_eqToHom_conj {X X' Y₀ Y Y' Y₁ : B} (f : X ⟶ X') (p : Y₀ = Y) (k : Y ⟶ Y') (q : Y' = Y₁) :
    (blockInterchange f (eqToHom p ≫ k ≫ eqToHom q)).inv =
      eqToHom (blockInterchange_eqToHom_conj_src_eq f p k q) ≫
        (eqToHom (congrArg (X ⊗ ·) p) ◁ ((blockInterchange f k).inv ▷ eqToHom (congrArg (X' ⊗ ·) q))) ≫
        eqToHom (blockInterchange_eqToHom_conj_tgt_eq f p k q).symm := by
  have h := swap_conj_cast_partners f k (isCast_blockInterchange_eqToHom_snd f p) (isCast_blockInterchange_eqToHom_snd f q)
  rw [whiskerLeft_eq_cast (id_tensorHom_eqToHom X p), whiskerRight_eq_cast _ (id_tensorHom_eqToHom X' q)] at h
  simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  calc (blockInterchange f (eqToHom p ≫ k ≫ eqToHom q)).inv
      = eqToHom (swap_conj_src_eq f (isCast_blockInterchange_eqToHom_snd f p)).symm ≫
          (eqToHom (swap_conj_src_eq f (isCast_blockInterchange_eqToHom_snd f p)) ≫ (blockInterchange f (eqToHom p ≫ k ≫ eqToHom q)).inv ≫
            eqToHom (swap_conj_tgt_eq f (isCast_blockInterchange_eqToHom_snd f q)).symm) ≫
          eqToHom (swap_conj_tgt_eq f (isCast_blockInterchange_eqToHom_snd f q)) := by
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    _ = _ := by
        rw [← h]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two cast layers on the left merge. -/
theorem eqToHom_whiskerLeft_eqToHom_whiskerLeft {a a' a'' b : B} (p : a = a') (q : a' = a'') {f g : a'' ⟶ b} (θ : f ⟶ g) :
    eqToHom p ◁ (eqToHom q ◁ θ) =
      eqToHom (eqToHom_trans_assoc p q f) ≫ (eqToHom (p.trans q) ◁ θ) ≫ eqToHom (eqToHom_trans_assoc p q g).symm := by
  rw [whiskerLeft_eq_cast (eqToHom_trans p q).symm θ, Bicategory.comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two cast layers on the right merge. -/
theorem whiskerRight_eqToHom_whiskerRight_eqToHom {a b b' b'' : B} {f g : a ⟶ b} (θ : f ⟶ g) (p : b = b') (q : b' = b'') :
    (θ ▷ eqToHom p) ▷ eqToHom q =
      eqToHom ((Bicategory.Strict.assoc f (eqToHom p) (eqToHom q)).trans (congrArg (f ≫ ·) (eqToHom_trans p q))) ≫
        (θ ▷ eqToHom (p.trans q)) ≫
        eqToHom ((Bicategory.Strict.assoc g (eqToHom p) (eqToHom q)).trans (congrArg (g ≫ ·) (eqToHom_trans p q))).symm := by
  rw [whiskerRight_eq_cast θ (eqToHom_trans p q).symm, Bicategory.whiskerRight_comp]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-! ### The standard window and swap in Gray form -/

/-- The casts of a standard window's arrangements. -/
theorem windowIn_eq (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ) =
      tensorStrands I.obj (r.inputs e₁) ⊗ (tensorStrands I.obj (r.inputs e₂) ⊗ tensorStrands I.obj ρ) :=
  (tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj (r.inputs e₁) ⊗ ·) (tensorStrands_append I.obj _ _))

theorem windowOut_eq (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ) =
      tensorStrands I.obj (r.outputs e₁) ⊗ (tensorStrands I.obj (r.outputs e₂) ⊗ tensorStrands I.obj ρ) :=
  (tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj (r.outputs e₁) ⊗ ·) (tensorStrands_append I.obj _ _))

/-- `windowFirst` in Gray form: `(f ⊗ 𝟙) ≫ (𝟙 ⊗ (h ⊗ 𝟙))` between the arrangement casts. -/
theorem windowFirst_eq_gray (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    windowFirst I e₁ e₂ ρ =
      eqToHom (windowIn_eq I e₁ e₂ ρ) ≫
        ((I.cell e₁ ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs e₂) ⊗ tensorStrands I.obj ρ)) ≫
          (𝟙 (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))) ≫
        eqToHom (windowOut_eq I e₁ e₂ ρ).symm := by
  unfold windowFirst placed
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom,
    tensorHom_id_congr (I.cell e₁) (tensorStrands_append I.obj (r.inputs e₂) ρ)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `windowSecond` in Gray form. -/
theorem windowSecond_eq_gray (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    windowSecond I e₁ e₂ ρ =
      eqToHom (windowIn_eq I e₁ e₂ ρ) ≫
        ((𝟙 (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
          (I.cell e₁ ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs e₂) ⊗ tensorStrands I.obj ρ))) ≫
        eqToHom (windowOut_eq I e₁ e₂ ρ).symm := by
  unfold windowSecond placed
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom,
    tensorHom_id_congr (I.cell e₁) (tensorStrands_append I.obj (r.outputs e₂) ρ)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Composition of cast-conjugates: the conjugating casts between the two factors fuse into one cast between the cores. -/
theorem castConj_comp {X Y : B} {s₁ t₁ s₂ t₂ s₁' m t₂' : X ⟶ Y} {W₁ : s₁ ⟶ t₁} {W₂ : s₂ ⟶ t₂} {θ₁ : s₁' ⟶ m} {θ₂ : m ⟶ t₂'}
    (h₁ : CastConj W₁ θ₁) (h₂ : CastConj W₂ θ₂) (c : t₁ = s₂) : CastConj (W₁ ≫ eqToHom c ≫ W₂) (θ₁ ≫ θ₂) := by
  obtain ⟨p₁, q₁, rfl⟩ := h₁; obtain ⟨p₂, q₂, rfl⟩ := h₂
  exact ⟨p₁, q₂, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A cast-conjugate, read as an equation with the casts of one's choice. -/
theorem eq_of_castConj {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) (p : s' = s) (q : t = t') :
    θ = eqToHom p ≫ W ≫ eqToHom q := by
  obtain ⟨p', q', rfl⟩ := h; rfl

/-- Whiskering by equal 1-cells: cast-conjugate. -/
theorem castConj_whiskerLeft_of_eq {a b c : B} {u u' : a ⟶ b} (hu : u = u') {f g : b ⟶ c} (θ : f ⟶ g) : CastConj (u' ◁ θ) (u ◁ θ) := by
  subst hu; exact CastConj.refl _

theorem castConj_whiskerRight_of_eq {a b c : B} {f g : a ⟶ b} (θ : f ⟶ g) {v v' : b ⟶ c} (hv : v = v') : CastConj (θ ▷ v') (θ ▷ v) := by
  subst hv; exact CastConj.refl _

/-- Two cast layers on the left, as a cast-conjugacy. -/
theorem castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft {a a' a'' b : B} (p : a = a') (q : a' = a'') {f g : a'' ⟶ b} (θ : f ⟶ g) :
    CastConj (eqToHom (p.trans q) ◁ θ) (eqToHom p ◁ (eqToHom q ◁ θ)) :=
  CastConj.congr_eqToHom (CastConj.refl _) (eqToHom_whiskerLeft_eqToHom_whiskerLeft p q θ)

/-- Two cast layers on the right, as a cast-conjugacy. -/
theorem castConj_whiskerRight_eqToHom_whiskerRight_eqToHom {a b b' b'' : B} {f g : a ⟶ b} (θ : f ⟶ g) (p : b = b') (q : b' = b'') :
    CastConj (θ ▷ eqToHom (p.trans q)) ((θ ▷ eqToHom p) ▷ eqToHom q) :=
  CastConj.congr_eqToHom (CastConj.refl _) (whiskerRight_eqToHom_whiskerRight_eqToHom θ p q)

/-- **The standard swap is the Gray interchanger of the two boxes, whiskered by the arrangement casts** (as a cast-conjugacy). -/
theorem castConj_standardSwap (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    CastConj
      (eqToHom (windowIn_eq I e₁ e₂ ρ) ◁
        ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv ▷ eqToHom (windowOut_eq I e₁ e₂ ρ).symm))
      (standardSwap I e₁ e₂ ρ) := by
  have h1 : CastConj (eqToHom (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)) ◁
      ((blockInterchange (I.cell e₁) (placed I e₂ ρ)).inv ▷ eqToHom (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)).symm))
      (standardSwap I e₁ e₂ ρ) :=
    CastConj.congr_eqToHom (CastConj.refl _) rfl
  have h2 : (blockInterchange (I.cell e₁) (placed I e₂ ρ)).inv =
      eqToHom (blockInterchange_eqToHom_conj_src_eq (I.cell e₁) (tensorStrands_append I.obj (r.inputs e₂) ρ)
          (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) (tensorStrands_append I.obj (r.outputs e₂) ρ).symm) ≫
        (eqToHom (congrArg (tensorStrands I.obj (r.inputs e₁) ⊗ ·) (tensorStrands_append I.obj (r.inputs e₂) ρ)) ◁
          ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv ▷
            eqToHom (congrArg (tensorStrands I.obj (r.outputs e₁) ⊗ ·) (tensorStrands_append I.obj (r.outputs e₂) ρ).symm))) ≫
        eqToHom (blockInterchange_eqToHom_conj_tgt_eq (I.cell e₁) (tensorStrands_append I.obj (r.inputs e₂) ρ)
          (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) (tensorStrands_append I.obj (r.outputs e₂) ρ).symm).symm :=
    blockInterchange_inv_eqToHom_conj (I.cell e₁) _ _ _
  have h3 := CastConj.congr_eqToHom (CastConj.refl _) h2
  have h4 := (h3.whiskerRight (eqToHom (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)).symm)).whiskerLeft
    (eqToHom (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)))
  have h5 : CastConj
      (eqToHom (windowIn_eq I e₁ e₂ ρ) ◁
        ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv ▷ eqToHom (windowOut_eq I e₁ e₂ ρ).symm))
      (eqToHom (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)) ◁
        ((eqToHom (congrArg (tensorStrands I.obj (r.inputs e₁) ⊗ ·) (tensorStrands_append I.obj (r.inputs e₂) ρ)) ◁
          ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv ▷
            eqToHom (congrArg (tensorStrands I.obj (r.outputs e₁) ⊗ ·) (tensorStrands_append I.obj (r.outputs e₂) ρ).symm))) ▷
          eqToHom (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)).symm)) :=
    ((castConj_whisker_assoc _ _ _).symm).trans
      (((castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft _ _ _).whiskerRight _).trans
        ((castConj_whisker_assoc _ _ _).trans
          ((castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerLeft _)))
  exact h1.trans (h4.trans h5)

end HexCasts

section HexCore

/-! ### The core of the hexagon: the three boxes' Coxeter relation in flat form -/

/-- **The hexagon of the three boxes, flat form** (`sigma_hexagon_rest_back` at `θ = blockInterchange g h`, the associators and the trailing
identity as casts): the W side — (a,b) with the c-box after, (a,c) with c under out b, (b,c) under in a with the a-box after — is a
cast-conjugate of the V side — (b,c) under out a after the a-box, (a,c) with c under in b, (a,b) after the c-box under in a, in b. -/
theorem hexagon_core_flat {A A' Bo B' Z Z' : B} (f : A ⟶ A') (g : Bo ⟶ B') (h : Z ⟶ Z') :
    CastConj
      (((f ⊗ₘ 𝟙 (Bo ⊗ Z)) ◁ (tlComp₂₂ A' (blockInterchange g h)).inv) ≫ eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
        ((blockInterchange f (𝟙 Bo ⊗ₘ h)).inv ▷ (𝟙 A' ⊗ₘ (g ⊗ₘ 𝟙 Z'))) ≫ eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
        ((𝟙 A ⊗ₘ (𝟙 Bo ⊗ₘ h)) ◁ (blockInterchange f (g ⊗ₘ 𝟙 Z')).inv))
      (((blockInterchange f (g ⊗ₘ 𝟙 Z)).inv ▷ (𝟙 A' ⊗ₘ (𝟙 B' ⊗ₘ h))) ≫ eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
        ((𝟙 A ⊗ₘ (g ⊗ₘ 𝟙 Z)) ◁ (blockInterchange f (𝟙 B' ⊗ₘ h)).inv) ≫ eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
        ((tlComp₂₂ A (blockInterchange g h)).inv ▷ (f ⊗ₘ 𝟙 (B' ⊗ Z')))) := by
  have H := sigma_hexagon_rest_back f (blockInterchange g h) (𝟙 (A' ⊗ (B' ⊗ Z')))
  simp only [whiskerRight_eq_cast _ (Bicategory.Strict.comp_id _), Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_comp,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] at H
  have H' := H.symm
  rw [eqToHom_comp_iff] at H'
  simp only [← Category.assoc] at H'
  rw [comp_eqToHom_iff] at H'
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at H'
  exact CastConj.congr_eqToHom (CastConj.refl _) (by simpa only [Category.assoc] using H')

end HexCore

section HexLetters

/-! ### The letters and blocks of the six windows (FROZEN 2026-11-17 22:xxZ: the statements of the normalizations use them) -/

variable (obj : Strand m → B)

/-- The arrangement `ρ₀ ++ (σ₁ ++ (σ₂ ++ ρ))` as the tensor `ρ₀ ⊗ ((σ₁ ⊗ σ₂) ⊗ ρ)`. -/
theorem blockLetter_eq (ρ₀ σ₁ σ₂ ρ : List (Strand m)) :
    tensorStrands obj (ρ₀ ++ (σ₁ ++ (σ₂ ++ ρ))) =
      tensorStrands obj ρ₀ ⊗ ((tensorStrands obj σ₁ ⊗ tensorStrands obj σ₂) ⊗ tensorStrands obj ρ) := by
  rw [tensorStrands_append, tensorStrands_append, tensorStrands_append, tensorObj_assoc]

/-- **The block braid letter**: the blocks `σ₁`, `σ₂` exchanged under the strands `ρ₀` and over `ρ`, `𝟙 ⊗ (b_{σ₁,σ₂} ⊗ 𝟙)` between the
arrangement casts — the cell of `IsBraidWord.blockBraid`. -/
def blockLetter (ρ₀ σ₁ σ₂ ρ : List (Strand m)) :
    tensorStrands obj (ρ₀ ++ (σ₁ ++ (σ₂ ++ ρ))) ⟶ tensorStrands obj (ρ₀ ++ (σ₂ ++ (σ₁ ++ ρ))) :=
  eqToHom (blockLetter_eq obj ρ₀ σ₁ σ₂ ρ) ≫
    (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj ρ))) ≫
    eqToHom (blockLetter_eq obj ρ₀ σ₂ σ₁ ρ).symm

/-- The block letter is a braid word (the carrier's `IsBraidWord.blockBraid`). -/
theorem isBraidWord_blockLetter (ρ₀ σ₁ σ₂ ρ : List (Strand m)) : IsBraidWord obj (blockLetter obj ρ₀ σ₁ σ₂ ρ) :=
  IsBraidWord.blockBraid obj ρ₀ σ₁ σ₂ ρ _ _

/-- **The bottom letter**: the block `σ` moved below the block `τ`, `b_{σ,τ}` between the arrangement casts. -/
def bottomLetter (σ τ : List (Strand m)) : tensorStrands obj (σ ++ τ) ⟶ tensorStrands obj (τ ++ σ) :=
  eqToHom (tensorStrands_append obj σ τ) ≫ braid (tensorStrands obj σ) (tensorStrands obj τ) ≫ eqToHom (tensorStrands_append obj τ σ).symm

/-- The top block `σ` moved to the bottom, below three blocks. -/
def moveToBottom (σ τ₁ τ₂ τ₃ : List (Strand m)) :
    tensorStrands obj (σ ++ (τ₁ ++ (τ₂ ++ τ₃))) ⟶ tensorStrands obj (τ₁ ++ (τ₂ ++ (τ₃ ++ σ))) :=
  bottomLetter obj σ (τ₁ ++ (τ₂ ++ τ₃)) ≫ eqToHom (congrArg (tensorStrands obj) (by simp only [List.append_assoc]))

/-- The bottom block `σ` moved to the top, above three blocks. -/
def moveToTop (τ₁ τ₂ τ₃ σ : List (Strand m)) :
    tensorStrands obj (τ₁ ++ (τ₂ ++ (τ₃ ++ σ))) ⟶ tensorStrands obj (σ ++ (τ₁ ++ (τ₂ ++ τ₃))) :=
  eqToHom (congrArg (tensorStrands obj) (by simp only [List.append_assoc])) ≫ bottomLetter obj (τ₁ ++ (τ₂ ++ τ₃)) σ

variable (I : Interp r B)

/-- **An event under a block**: `e` acting under the strands `υ` as a chain — `υ` moved below its inputs, `placed`, `υ` moved back above
its outputs (spelled by `[e]`; equal to `𝟙 υ ⊗ placed e ρ'` by G1 `box_under_block`). -/
def deepBlock (e : Ev n) (υ ρ' : List (Strand m)) :
    tensorStrands I.obj (υ ++ (r.inputs e ++ ρ')) ⟶ tensorStrands I.obj (υ ++ (r.outputs e ++ ρ')) :=
  blockLetter I.obj [] υ (r.inputs e) ρ' ≫ placed I e (υ ++ ρ') ≫ blockLetter I.obj [] (r.outputs e) υ ρ'

/-- **An event under two blocks** `υ₁`, `υ₂`: the inputs brought to the top by two letters, `placed`, the outputs sent back by two. -/
def deepBlock₂ (e : Ev n) (υ₁ υ₂ ρ' : List (Strand m)) :
    tensorStrands I.obj (υ₁ ++ (υ₂ ++ (r.inputs e ++ ρ'))) ⟶ tensorStrands I.obj (υ₁ ++ (υ₂ ++ (r.outputs e ++ ρ'))) :=
  blockLetter I.obj υ₁ υ₂ (r.inputs e) ρ' ≫ blockLetter I.obj [] υ₁ (r.inputs e) (υ₂ ++ ρ') ≫ placed I e (υ₁ ++ (υ₂ ++ ρ')) ≫
    blockLetter I.obj [] (r.outputs e) υ₁ (υ₂ ++ ρ') ≫ blockLetter I.obj υ₁ (r.outputs e) υ₂ ρ'

/-! The six Gray cells of the hexagon (`hexagon_core_flat` at `f = cell a`, `g = cell b`, `h = placed c ρ`) and the ambient casts
`hexP : ts(in a ++ (in b ++ (in c ++ ρ))) = A ⊗ (Bo ⊗ Z)`, `hexQ : A' ⊗ (B' ⊗ Z') = ts(out a ++ (out b ++ (out c ++ ρ)))`. -/

/-- The ambient cast at the source of the hexagon. -/
abbrev hexP (a b c : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (r.inputs a ++ (r.inputs b ++ (r.inputs c ++ ρ))) =
      tensorStrands I.obj (r.inputs a) ⊗ (tensorStrands I.obj (r.inputs b) ⊗ tensorStrands I.obj (r.inputs c ++ ρ)) :=
  windowIn_eq I a b (r.inputs c ++ ρ)

/-- The ambient cast at the target of the hexagon. -/
abbrev hexQ (a b c : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (r.outputs a) ⊗ (tensorStrands I.obj (r.outputs b) ⊗ tensorStrands I.obj (r.outputs c ++ ρ)) =
      tensorStrands I.obj (r.outputs a ++ (r.outputs b ++ (r.outputs c ++ ρ))) :=
  (windowOut_eq I a b (r.outputs c ++ ρ)).symm

/-- W₁: the (a,b)-swap with the c-box after, under out a, out b. -/
abbrev hexCellW₁ (a b c : Ev n) (ρ : List (Strand m)) :=
  (blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs c ++ ρ)))).inv ▷
    (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ placed I c ρ))

/-- W₂: the (a,c)-swap with c under out b, after the b-box under in a. -/
abbrev hexCellW₂ (a b c : Ev n) (ρ : List (Strand m)) :=
  (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs c ++ ρ)))) ◁
    (blockInterchange (I.cell a) (𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ placed I c ρ)).inv

/-- W₃: the (b,c)-swap under in a, with the a-box after. -/
abbrev hexCellW₃ (a b c : Ev n) (ρ : List (Strand m)) :=
  (tlComp₂₂ (tensorStrands I.obj (r.inputs a)) (blockInterchange (I.cell b) (placed I c ρ))).inv ▷
    (I.cell a ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs b) ⊗ tensorStrands I.obj (r.outputs c ++ ρ)))

/-- V₁: the (b,c)-swap under out a, after the a-box. -/
abbrev hexCellV₁ (a b c : Ev n) (ρ : List (Strand m)) :=
  (I.cell a ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs b) ⊗ tensorStrands I.obj (r.inputs c ++ ρ))) ◁
    (tlComp₂₂ (tensorStrands I.obj (r.outputs a)) (blockInterchange (I.cell b) (placed I c ρ))).inv

/-- V₂: the (a,c)-swap with c under in b, with the b-box after under out a. -/
abbrev hexCellV₂ (a b c : Ev n) (ρ : List (Strand m)) :=
  (blockInterchange (I.cell a) (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ)).inv ▷
    (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ))))

/-- V₃: the (a,b)-swap after the c-box under in a, in b. -/
abbrev hexCellV₃ (a b c : Ev n) (ρ : List (Strand m)) :=
  (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ)) ◁
    (blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv

end HexLetters

end Cattrace.MonoidalBicategory.NecklaceSigma
