import Cattrace.Paper.PairSwapWordEquationCastsB

/-! # `PairSwapCastWordAlgebra`: the algebra of cast words (G2, shared by the two pair-swap assemblies)

A 2-cell of a bicategory is a *cast word* `CastWord₁ θ L`, `CastWord₂ θ L₁ L₂`, … (`Cattrace.Paper.PairSwapWordEquationCastsB`) when it is
the letters `L₁, …, Lₙ` with casts `eqToHom` between them. This module collects the generic rules of this calculus, valid in any bicategory
(or any strict bicategory for the frame transports), used by both pair-swap word-equation assemblies (lower and mirror):

* `CastWord₄` and the structural rules: composing words (`CastWord₂.of_comp`, `CastWord₄.of_comp`), rewriting a letter as a word
  (`CastWord₁.trans`, `CastWord₂.congr_left/right`, `CastWord₄.congr₁..₄`, `CastWord₁.trans_castWord₂`), dropping a cast letter
  (`CastWord₂.castWord₁_of_isCast_left/right`), inverting (`CastWord₁.inv_of_hom`, `CastWord₂.inv_of_hom`);
* whiskering a word (`CastWord₁.whiskerLeft/whiskerRight`, `CastWord₂.whiskerLeft/whiskerRight`);
* the interchange of two letters acting on disjoint factors (`CastWord₄.exchange_mid`, `whisker_exchange`) and the cancellation of a letter
  against its inverse in one frame (`CastWord₂.isCast_of_inv`, `CastWord₄.isCast_of_inv_inv`, `CastWord₁.isCast`);
* frame transports in a strict bicategory: `comp_whiskerLeft_eq`, `whiskerRight_comp_eq`, `whiskerRight_eq_id_eq`, and their `CastWord₁`
  forms `CastWord₁.whiskerLeft_congr/whiskerRight_congr/comp_whiskerLeft(')/whiskerRight_comp(')/whiskerLeft_whiskerRight(')/whiskerLeft_id/whiskerRight_id`.

Everything is `namespace Cattrace`, generic in `B`, no monoidal structure. -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section CastWordAlgebra

variable {B : Type u} [Bicategory.{w, v} B]

/-- A one-letter word whose letter is itself a one-letter word. -/
theorem CastWord₁.trans {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} {a' b' : X ⟶ Y} {L' : a' ⟶ b'}
    (h : CastWord₁ θ L) (h' : CastWord₁ L L') : CastWord₁ θ L' := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h'
  exact ⟨p.trans p', q'.trans q, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A two-letter word, the first letter rewritten as a one-letter word. -/
theorem CastWord₂.congr_left {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {a₁' b₁' : X ⟶ Y} {L₁' : a₁' ⟶ b₁'} (h : CastWord₂ θ L₁ L₂) (h₁ : CastWord₁ L₁ L₁') : CastWord₂ θ L₁' L₂ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₁
  exact ⟨p.trans p', q'.trans q, r, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A two-letter word, the second letter rewritten as a one-letter word. -/
theorem CastWord₂.congr_right {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {a₂' b₂' : X ⟶ Y} {L₂' : a₂' ⟶ b₂'} (h : CastWord₂ θ L₁ L₂) (h₂ : CastWord₁ L₂ L₂') : CastWord₂ θ L₁ L₂' := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₂
  exact ⟨p, q.trans p', q'.trans r, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- Two one-letter words compose to a two-letter word. -/
theorem CastWord₂.of_comp {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₁ θ L₁) (h' : CastWord₁ θ' L₂) : CastWord₂ (θ ≫ θ') L₁ L₂ := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h'
  exact ⟨p, q.trans p', q', by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A two-letter word is a one-letter word (the first letter) followed by a one-letter word (the second): the split. -/
theorem CastWord₂.exists_split {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) : ∃ (p : f = a₁) (q : b₁ = a₂) (r : b₂ = g), θ = (eqToHom p ≫ L₁ ≫ eqToHom q) ≫ (L₂ ≫ eqToHom r) := by
  obtain ⟨p, q, r, rfl⟩ := h
  exact ⟨p, q, r, by simp only [Category.assoc]⟩

/-- A one-letter word whose letter is a cast is a cast. -/
theorem CastWord₁.isCast {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} (h : CastWord₁ θ L) (hL : IsCast L) :
    IsCast θ := by
  obtain ⟨p, q, rfl⟩ := h
  exact (IsCast.eqToHom p).comp (hL.comp (IsCast.eqToHom q))

/-- A two-letter word whose letters are inverse to each other in the same frame is a cast. -/
theorem CastWord₂.isCast_of_inv {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {e : a ≅ b}
    (h : CastWord₂ θ e.hom e.inv) : IsCast θ := by
  obtain ⟨p, q, r, rfl⟩ := h
  exact ⟨p.trans r, by rw [eqToHom_refl b q, Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans]⟩

/-- `θ` is the four-letter word `L₁ ; L₂ ; L₃ ; L₄` up to casts. -/
def CastWord₄ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y} (L₁ : a₁ ⟶ b₁) (L₂ : a₂ ⟶ b₂) (L₃ : a₃ ⟶ b₃)
    (L₄ : a₄ ⟶ b₄) : Prop :=
  ∃ (p : f = a₁) (q : b₁ = a₂) (r : b₂ = a₃) (s : b₃ = a₄) (u : b₄ = g),
    θ = eqToHom p ≫ L₁ ≫ eqToHom q ≫ L₂ ≫ eqToHom r ≫ L₃ ≫ eqToHom s ≫ L₄ ≫ eqToHom u

/-- Two two-letter words compose to a four-letter word. -/
theorem CastWord₄.of_comp {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₂ θ L₁ L₂) (h' : CastWord₂ θ' L₃ L₄) :
    CastWord₄ (θ ≫ θ') L₁ L₂ L₃ L₄ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h'
  exact ⟨p, q, r.trans p', q', r', by simp only [Category.assoc, eqToHom_trans_assoc]⟩

theorem CastWord₄.congr₁ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} {a₁' b₁' : X ⟶ Y} {L₁' : a₁' ⟶ b₁'}
    (h : CastWord₄ θ L₁ L₂ L₃ L₄) (h₁ : CastWord₁ L₁ L₁') : CastWord₄ θ L₁' L₂ L₃ L₄ := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₁
  exact ⟨p.trans p', q'.trans q, r, s, u, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

theorem CastWord₄.congr₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} {a₂' b₂' : X ⟶ Y} {L₂' : a₂' ⟶ b₂'}
    (h : CastWord₄ θ L₁ L₂ L₃ L₄) (h₂ : CastWord₁ L₂ L₂') : CastWord₄ θ L₁ L₂' L₃ L₄ := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₂
  exact ⟨p, q.trans p', q'.trans r, s, u, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

theorem CastWord₄.congr₃ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} {a₃' b₃' : X ⟶ Y} {L₃' : a₃' ⟶ b₃'}
    (h : CastWord₄ θ L₁ L₂ L₃ L₄) (h₃ : CastWord₁ L₃ L₃') : CastWord₄ θ L₁ L₂ L₃' L₄ := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₃
  exact ⟨p, q, r.trans p', q'.trans s, u, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

theorem CastWord₄.congr₄ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} {a₄' b₄' : X ⟶ Y} {L₄' : a₄' ⟶ b₄'}
    (h : CastWord₄ θ L₁ L₂ L₃ L₄) (h₄ : CastWord₁ L₄ L₄') : CastWord₄ θ L₁ L₂ L₃ L₄' := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₄
  exact ⟨p, q, r, s.trans p', q'.trans u, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- The interchange of the middle two letters of a four-letter word when they act on disjoint factors (`whisker_exchange`). -/
theorem CastWord₄.exchange_mid {X Y Z : B} {φ ψ : X ⟶ Z} {ω : φ ⟶ ψ} {a₁ b₁ a₄ b₄ : X ⟶ Z} {L₁ : a₁ ⟶ b₁} {L₄ : a₄ ⟶ b₄}
    {f g : X ⟶ Y} {θ : f ⟶ g} {h i : Y ⟶ Z} {η : h ⟶ i} (hw : CastWord₄ ω L₁ (f ◁ η) (θ ▷ i) L₄) :
    CastWord₄ ω L₁ (θ ▷ h) (g ◁ η) L₄ := by
  obtain ⟨p, q, r, s, u, rfl⟩ := hw
  refine ⟨p, q, rfl, s, u, ?_⟩
  rw [eqToHom_refl _ r, eqToHom_refl, Category.id_comp, Category.id_comp, ← Category.assoc (f ◁ η), whisker_exchange,
    Category.assoc]

/-- A four-letter word `e₁.hom ; e₁.inv ; e₂.hom ; e₂.inv` (each pair in one frame) is a cast. -/
theorem CastWord₄.isCast_of_inv_inv {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b c d : X ⟶ Y} {e₁ : a ≅ b} {e₂ : c ≅ d}
    (h : CastWord₄ θ e₁.hom e₁.inv e₂.hom e₂.inv) : IsCast θ := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  rw [eqToHom_refl b q, eqToHom_refl d s, Category.id_comp, Category.id_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  exact (IsCast.eqToHom p).comp ((IsCast.eqToHom r).comp (IsCast.eqToHom u))

/-- A one-letter word whiskered on the left is a one-letter word. -/
theorem CastWord₁.whiskerLeft {X Y Z : B} (e : X ⟶ Y) {f g : Y ⟶ Z} {θ : f ⟶ g} {a b : Y ⟶ Z} {L : a ⟶ b} (h : CastWord₁ θ L) :
    CastWord₁ (e ◁ θ) (e ◁ L) := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by simp only [Bicategory.whiskerLeft_comp, MonoidalBicategory.DualPair.whiskerLeft_eqToHom']⟩

/-- A one-letter word whiskered on the right is a one-letter word. -/
theorem CastWord₁.whiskerRight {X Y Z : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} (h : CastWord₁ θ L) (e : Y ⟶ Z) :
    CastWord₁ (θ ▷ e) (L ▷ e) := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by simp only [Bicategory.comp_whiskerRight, MonoidalBicategory.DualPair.eqToHom_whiskerRight']⟩

theorem CastWord₁.refl {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) : CastWord₁ θ θ :=
  ⟨rfl, rfl, by simp⟩

theorem CastWord₁.of_eq {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} {p : f = a} {q : b = g}
    (h : θ = eqToHom p ≫ L ≫ eqToHom q) : CastWord₁ θ L := ⟨p, q, h⟩

/-- A two-letter word whose first letter is a cast is a one-letter word (the second letter). -/
theorem CastWord₂.castWord₁_of_isCast_left {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) (h₁ : IsCast L₁) : CastWord₁ θ L₂ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p₁, rfl⟩ := h₁
  exact ⟨p.trans (p₁.trans q), r, by simp only [eqToHom_trans_assoc]⟩

/-- A two-letter word whose second letter is a cast is a one-letter word (the first letter). -/
theorem CastWord₂.castWord₁_of_isCast_right {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) (h₂ : IsCast L₂) : CastWord₁ θ L₁ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p₂, rfl⟩ := h₂
  exact ⟨p, q.trans (p₂.trans r), by simp only [eqToHom_trans]⟩

/-- A one-letter word whose letter is a two-letter word is a two-letter word. -/
theorem CastWord₁.trans_castWord₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} {a₁ b₁ a₂ b₂ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} (h : CastWord₁ θ L) (h' : CastWord₂ L L₁ L₂) : CastWord₂ θ L₁ L₂ := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h'
  exact ⟨p.trans p', q', r'.trans q, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A two-letter word whiskered on the left. -/
theorem CastWord₂.whiskerLeft {X Y Z : B} (e : X ⟶ Y) {f g : Y ⟶ Z} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : Y ⟶ Z} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) : CastWord₂ (e ◁ θ) (e ◁ L₁) (e ◁ L₂) := by
  obtain ⟨p, q, r, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by rw [r], by
    simp only [Bicategory.whiskerLeft_comp, MonoidalBicategory.DualPair.whiskerLeft_eqToHom']⟩

/-- A two-letter word whiskered on the right. -/
theorem CastWord₂.whiskerRight {X Y Z : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) (e : Y ⟶ Z) : CastWord₂ (θ ▷ e) (L₁ ▷ e) (L₂ ▷ e) := by
  obtain ⟨p, q, r, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by rw [r], by
    simp only [Bicategory.comp_whiskerRight, MonoidalBicategory.DualPair.eqToHom_whiskerRight']⟩

/-- The inverse of a one-letter word of isomorphisms is the one-letter word of the inverse letter. -/
theorem CastWord₁.inv_of_hom {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} {a b : X ⟶ Y} {e₁ : a ≅ b} (h : CastWord₁ e.hom e₁.hom) :
    CastWord₁ e.inv e₁.inv := by
  obtain ⟨p, q, hq⟩ := h
  refine ⟨q.symm, p.symm, ?_⟩
  have he : e = eqToIso p ≪≫ e₁ ≪≫ eqToIso q := Iso.ext (by simpa using hq)
  rw [he]
  simp

/-- The inverse of a two-letter word of isomorphisms is the two-letter word of the inverse letters, in the other order. -/
theorem CastWord₂.inv_of_hom {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {e₁ : a₁ ≅ b₁} {e₂ : a₂ ≅ b₂}
    (h : CastWord₂ e.hom e₁.hom e₂.hom) : CastWord₂ e.inv e₂.inv e₁.inv := by
  obtain ⟨p, q, r, hq⟩ := h
  refine ⟨r.symm, q.symm, p.symm, ?_⟩
  have he : e = eqToIso p ≪≫ e₁ ≪≫ eqToIso q ≪≫ e₂ ≪≫ eqToIso r := Iso.ext (by simpa using hq)
  rw [he]
  simp

/-- Changing the 1-cell of a left whisker along an equation (`CastWord₁` form). -/
theorem CastWord₁.whiskerLeft_congr {X Y Z : B} {e e' : X ⟶ Y} (he : e = e') {f g : Y ⟶ Z} (θ : f ⟶ g) :
    CastWord₁ (e ◁ θ) (e' ◁ θ) := by
  subst he; exact CastWord₁.refl _

/-- Changing the 1-cell of a right whisker along an equation (`CastWord₁` form). -/
theorem CastWord₁.whiskerRight_congr {X Y Z : B} {f g : X ⟶ Y} (θ : f ⟶ g) {e e' : Y ⟶ Z} (he : e = e') :
    CastWord₁ (θ ▷ e) (θ ▷ e') := by
  subst he; exact CastWord₁.refl _

end CastWordAlgebra

section Frames

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- A left whiskering by a composite is the nested whiskering, up to casts (`comp_whiskerLeft`, `B` strict). -/
theorem comp_whiskerLeft_eq {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) {h h' : Z ⟶ W} (η : h ⟶ h') :
    (f ≫ g) ◁ η = eqToHom (Category.assoc f g h) ≫ f ◁ (g ◁ η) ≫ eqToHom (Category.assoc f g h').symm := by
  rw [Bicategory.comp_whiskerLeft]
  simp [Bicategory.Strict.associator_eqToIso]

/-- A right whiskering by a composite is the nested whiskering, up to casts (`whiskerRight_comp`, `B` strict). -/
theorem whiskerRight_comp_eq {X Y Z W : B} {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (h : Z ⟶ W) :
    η ▷ (g ≫ h) = eqToHom (Category.assoc f g h).symm ≫ (η ▷ g) ▷ h ≫ eqToHom (Category.assoc f' g h) := by
  rw [Bicategory.whiskerRight_comp]
  simp [Bicategory.Strict.associator_eqToIso]

/-- Right whiskering by a 1-cell equal to an identity is a cast conjugation. -/
theorem whiskerRight_eq_id_eq {X Z : B} {f g : X ⟶ Z} (θ : f ⟶ g) {e : Z ⟶ Z} (he : e = 𝟙 Z) :
    θ ▷ e = eqToHom (by rw [he, Category.comp_id]) ≫ θ ≫ eqToHom (by rw [he, Category.comp_id]) := by
  subst he
  simp [Bicategory.Strict.rightUnitor_eqToIso]


theorem CastWord₁.comp_whiskerLeft {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) {h h' : Z ⟶ W} (η : h ⟶ h') :
    CastWord₁ ((f ≫ g) ◁ η) (f ◁ (g ◁ η)) := ⟨_, _, comp_whiskerLeft_eq f g η⟩

theorem CastWord₁.comp_whiskerLeft' {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) {h h' : Z ⟶ W} (η : h ⟶ h') :
    CastWord₁ (f ◁ (g ◁ η)) ((f ≫ g) ◁ η) := by
  refine ⟨(Category.assoc f g h).symm, Category.assoc f g h', ?_⟩
  rw [comp_whiskerLeft_eq]; simp

theorem CastWord₁.whiskerRight_comp {X Y Z W : B} {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (h : Z ⟶ W) :
    CastWord₁ (η ▷ (g ≫ h)) ((η ▷ g) ▷ h) := ⟨_, _, whiskerRight_comp_eq η g h⟩

theorem CastWord₁.whiskerRight_comp' {X Y Z W : B} {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (h : Z ⟶ W) :
    CastWord₁ ((η ▷ g) ▷ h) (η ▷ (g ≫ h)) := by
  refine ⟨Category.assoc f g h, (Category.assoc f' g h).symm, ?_⟩
  rw [whiskerRight_comp_eq]; simp

theorem CastWord₁.whiskerLeft_whiskerRight {X Y Z W : B} (e : X ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (h : Z ⟶ W) :
    CastWord₁ ((e ◁ θ) ▷ h) (e ◁ (θ ▷ h)) := by
  refine ⟨Category.assoc e f h, (Category.assoc e g h).symm, ?_⟩
  rw [whisker_assoc]; simp [Bicategory.Strict.associator_eqToIso]

theorem CastWord₁.whiskerLeft_whiskerRight' {X Y Z W : B} (e : X ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (h : Z ⟶ W) :
    CastWord₁ (e ◁ (θ ▷ h)) ((e ◁ θ) ▷ h) := by
  refine ⟨(Category.assoc e f h).symm, Category.assoc e g h, ?_⟩
  rw [whisker_assoc]; simp [Bicategory.Strict.associator_eqToIso]

theorem CastWord₁.whiskerLeft_id {X Z : B} {e : X ⟶ X} (he : e = 𝟙 X) {f g : X ⟶ Z} (θ : f ⟶ g) : CastWord₁ (e ◁ θ) θ := by
  subst he; exact ⟨Category.id_comp f, (Category.id_comp g).symm, by simp [Bicategory.Strict.leftUnitor_eqToIso]⟩

theorem CastWord₁.whiskerRight_id {X Z : B} {f g : X ⟶ Z} (θ : f ⟶ g) {e : Z ⟶ Z} (he : e = 𝟙 Z) : CastWord₁ (θ ▷ e) θ := by
  subst he; exact ⟨Category.comp_id f, (Category.comp_id g).symm, by simp [Bicategory.Strict.rightUnitor_eqToIso]⟩

end Frames

end Cattrace
