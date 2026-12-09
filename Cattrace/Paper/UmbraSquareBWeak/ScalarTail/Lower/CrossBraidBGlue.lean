import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The swap of a box read behind the unitor, and the second half of the crossing: the abstract core (any bicategory)

One cell and six theorems over an arbitrary bicategory (one of them over a pseudofunctor), one letter per cell, proved, no `sorry`
(proved by SHEAF G4 hand S1W, 2026-12-02). They are the formal core of the second half of the proof that the right scalar box
crosses the braiding (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge`): the helper cell of the first half, followed
by the swap at the tensor object, is the swap at one factor followed by the reading of the left box at the tensor object — the
statement the declaration docstrings call (B-w). Nothing of a monoidal structure is used here.

THE SWAP. For 1-cells `L : y ⟶ x`, `R : z ⟶ x` with adjoint inverses `L'`, `R'`, a crossing `b : y ⟶ z` with a trivialization
`u : b ⊙ R ≅ L`, blocks `F` on `y`, `G` on `z` and a square `n : F ⊙ b ≅ b ⊙ G`, the swap text `swapCore ε (swapMid L' ηR n) u`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent`) is a 2-cell from the box `R' ⊙ (G ⊙ R)` to the box `L' ⊙ (F ⊙ L)`.

* `boxBehind η G : G ⊙ R ≅ R ⊙ (R' ⊙ (G ⊙ R))` — a block next to `R` read as a box behind `R`, by the unit `η : 𝟙 ≅ R ⊙ R'`.
* `swapCore_behind` — THE SWAP READ BEHIND `L` (the square the declaration docstrings call (□)): for the unit `ηL` and the counit `ε`
  of `L ⊣ L'` with their left triangle identity `tri`,
  `u ▷ (R' ⊙ (G ⊙ R)) ; L ◁ swap = b ◁ (boxBehind ηR G)⁻¹ ; n⁻¹ ▷ R ; F ◁ u ; boxBehind ηL F`, 2-cells `(b ⊙ R) ⊙ (R' ⊙ (G ⊙ R)) ⟹ L ⊙ (L' ⊙ (F ⊙ L))`,
  the associators of the bicategory between.
* `swapBehind_transport` — the square (□), stated for arbitrary boxes `β : G ⊙ R ≅ R ⊙ S`, `βL : F ⊙ L ≅ L ⊙ SL` and a 2-cell `ℓ : S ⟶ SL`, is
  carried along an isomorphism `φ : b ≅ b'` of the crossing 1-cell (`u = φ ▷ R ; Θ`, `n = F ◁ φ ; N ; φ⁻¹ ▷ G`).
* `swapBehind_map` — a pseudofunctor `P` carries the square (□) to the square (□) of the images `uP`, `βP`, `nP`, `βLP` (the images
  under `P` conjugated by its composition constraints) and of `P.map₂ ℓ`.
* `crossB_left` — the left side of (B-w): `P ◁ (crossKRw β₀ β₁ K σₛ ; r ◁ ℓ₁)` is `P ◁ β₀⁻¹ ; M⁻¹ ▷ r ; F₁ ◁ θ ; βL₁ ; θ⁻¹ ▷ SL₁`, from the square
  (□) of `ℓ₁` at the crossing `P ⊙ σ` (`hℓ`), where `θ : P ⊙ r ≅ L₁` is `P ◁ K ; Θ` and `N` is the pasting of `M : F₁ ⊙ P ≅ P ⊙ G₀` with `σₛ`.
* `crossB_right` — the right side of (B-w): `(p₁ ⊙ p₂) ◁ (r ◁ (ℓ₀ ; LTR))` is
  `(p₁ ⊙ p₂) ◁ β₀⁻¹ ; p₁ ◁ (nA⁻¹ ▷ r) ; aS ▷ (p₂ ⊙ r) ; F₁ ◁ (p₁ ◁ w) ; F₁ ◁ lam ; βL₁ ; lam⁻¹ ▷ SL₁ ; p₁ ◁ (w⁻¹ ▷ SL₁)`, from the square (□) of `ℓ₀`
  at the crossing `p₂` (`hℓ₀`) and from `hLTR` (the reading `LTR : BxL ≅ SL₁` of the left box against `βL₀`, `βL₁`).
* `crossB_applied` — (B-w):
  `(p₁ ⊙ p₂) ◁ (crossKRw β₀ β₁ (crossK μ k₂ k₃i⁻¹) (crossSigmaS e₁ e₂ e₃ t₁) ; r ◁ ℓ₁) = (p₁ ⊙ p₂) ◁ (r ◁ (ℓ₀ ; LTR))`, from: `hu₁`, the
  trivialization `u₁` at the tensor object is a chain `Rh`, `k₃i`, `k₂i`, `μ⁻¹`, `w`, `lam` (its second to fourth cells are the block
  `K` of `crossK`, inverted); `hR`, `hn₁`, `haS`, the square of the bare block along `b₁` is `Rh`, five squares along
  `p₁ ⊙ p₂ ⊙ a₁ ⊙ x₁ ⊙ a₂`, `Rh⁻¹`, up to the cells `tR`, `t₁`; the squares (□) `hℓ₁` at `b₁` and `hℓ₀` at `p₂`; `hLTR`.
  (`crossK`, `crossSigmaS`, `crossKRw` are the cells of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue`. The
  declaration docstring's (IND) is the independence of the swap of its trivialization, `swapCore_independent` of
  `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent`: it is why `u₁` may be any trivialization with such a chain.)

**The class.** Any bicategory; `swapBehind_map` is over a pseudofunctor between two bicategories.

**Proof.** `swapCore_behind`: the triangle identity `tri` solved for `L ◁ ε⁻¹`, one interchange (`whisker_exchange`), the
cancellation `u ; u⁻¹`. `swapBehind_map`: the laws of a pseudofunctor on whiskerings and associators
(`Pseudofunctor.map₂_whisker_left`, `map₂_whisker_right`, `map₂_associator` of Mathlib). `crossB_applied`: `swapBehind_transport`
along the isomorphism `Rh` of the crossing, then `crossB_left`, `crossB_right`, and coherence. No landed fact of the library is
used besides the swap text of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent` and the three cells of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue`.

**Source.** No document states them; they are formal pastings.

**The consumer.** `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBMain`: `bigSqBoxSwapOf_behind` is `swapCore_behind` at the
unitors, and `crossBraidB` is one application of `crossB_applied`, with `swapBehind_map` at the pseudofunctor `− ⊗ A'`.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

section

variable {C : Type u} [Bicategory.{w, v} C]

/-- A block `G` next to `R` read as a box behind `R`, by the unit `η` of `R ⊣ R'` (the text of `boxOfRunit`). -/
def boxBehind {y z : C} {R : z ⟶ y} {R' : y ⟶ z} (η : 𝟙 z ≅ R ≫ R') (G : z ⟶ z) : G ≫ R ≅ R ≫ (R' ≫ (G ≫ R)) :=
  (λ_ _).symm ≪≫ whiskerRightIso η (G ≫ R) ≪≫ α_ _ _ _

/-- **The swap read behind `L`** (the square (□)). -/
theorem swapCore_behind {x y z : C} {L : y ⟶ x} {L' : x ⟶ y} {R : z ⟶ x} {R' : x ⟶ z} {b : y ⟶ z} {F : y ⟶ y}
    {G : z ⟶ z} (ηL : 𝟙 y ≅ L ≫ L') (ε : L' ≫ L ≅ 𝟙 x)
    (tri : ηL.hom ▷ L ≫ (α_ L L' L).hom ≫ L ◁ ε.hom = (λ_ L).hom ≫ (ρ_ L).inv)
    (ηR : 𝟙 z ≅ R ≫ R') (n : F ≫ b ≅ b ≫ G) (u : b ≫ R ≅ L) :
    u.hom ▷ (R' ≫ (G ≫ R)) ≫ L ◁ swapCore ε (swapMid L' ηR n) u =
      (α_ b R (R' ≫ (G ≫ R))).hom ≫ b ◁ (boxBehind ηR G).inv ≫ (α_ b G R).inv ≫ n.inv ▷ R ≫ (α_ F b R).hom ≫
        F ◁ u.hom ≫ (boxBehind ηL F).hom := by
  have h1 : L ◁ ε.inv = (ρ_ L).hom ≫ (λ_ L).inv ≫ ηL.hom ▷ L ≫ (α_ L L' L).hom := by
    rw [← cancel_mono (L ◁ ε.hom), whiskerLeft_inv_hom]
    simp only [Category.assoc]
    rw [tri]
    simp
  have mid : ∀ X : L ≫ (R' ≫ (G ≫ R)) ⟶ F ≫ L,
      (𝟙 (L ≫ (R' ≫ (G ≫ R))) ⊗≫ (L ◁ ε.inv) ▷ (R' ≫ (G ≫ R)) ⊗≫ (L ≫ L') ◁ X ⊗≫ 𝟙 (L ≫ (L' ≫ (F ≫ L))) :
        L ≫ (R' ≫ (G ≫ R)) ⟶ L ≫ (L' ≫ (F ≫ L))) =
      X ⊗≫ ηL.hom ▷ (F ≫ L) ⊗≫ 𝟙 (L ≫ (L' ≫ (F ≫ L))) := by
    intro X
    calc _ = 𝟙 (L ≫ (R' ≫ (G ≫ R))) ⊗≫ (ηL.hom ▷ (L ≫ (R' ≫ (G ≫ R))) ≫ (L ≫ L') ◁ X) ⊗≫
            𝟙 (L ≫ (L' ≫ (F ≫ L))) := by
          rw [h1]
          bicategory
      _ = 𝟙 (L ≫ (R' ≫ (G ≫ R))) ⊗≫ (𝟙 y ◁ X ≫ ηL.hom ▷ (F ≫ L)) ⊗≫ 𝟙 (L ≫ (L' ≫ (F ≫ L))) := by
          rw [← whisker_exchange]
      _ = _ := by
          bicategory
  simp only [swapCore, swapMid, boxBehind, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 ((b ≫ R) ≫ (R' ≫ (G ≫ R))) ⊗≫ u.hom ▷ (R' ≫ (G ≫ R)) ⊗≫
          (𝟙 (L ≫ (R' ≫ (G ≫ R))) ⊗≫ (L ◁ ε.inv) ▷ (R' ≫ (G ≫ R)) ⊗≫
            (L ≫ L') ◁ (𝟙 (L ≫ (R' ≫ (G ≫ R))) ⊗≫ u.inv ▷ (R' ≫ (G ≫ R)) ⊗≫ b ◁ (ηR.inv ▷ (G ≫ R)) ⊗≫ n.inv ▷ R ⊗≫
              F ◁ u.hom ⊗≫ 𝟙 (F ≫ L) : L ≫ (R' ≫ (G ≫ R)) ⟶ F ≫ L) ⊗≫ 𝟙 (L ≫ (L' ≫ (F ≫ L))) :
            L ≫ (R' ≫ (G ≫ R)) ⟶ L ≫ (L' ≫ (F ≫ L))) := by
        bicategory
    _ = 𝟙 ((b ≫ R) ≫ (R' ≫ (G ≫ R))) ⊗≫ u.hom ▷ (R' ≫ (G ≫ R)) ⊗≫
          ((𝟙 (L ≫ (R' ≫ (G ≫ R))) ⊗≫ u.inv ▷ (R' ≫ (G ≫ R)) ⊗≫ b ◁ (ηR.inv ▷ (G ≫ R)) ⊗≫ n.inv ▷ R ⊗≫
              F ◁ u.hom ⊗≫ 𝟙 (F ≫ L) : L ≫ (R' ≫ (G ≫ R)) ⟶ F ≫ L) ⊗≫ ηL.hom ▷ (F ≫ L) ⊗≫
            𝟙 (L ≫ (L' ≫ (F ≫ L)))) := by
        rw [mid]
    _ = 𝟙 ((b ≫ R) ≫ (R' ≫ (G ≫ R))) ⊗≫ (u.hom ≫ u.inv) ▷ (R' ≫ (G ≫ R)) ⊗≫ b ◁ (ηR.inv ▷ (G ≫ R)) ⊗≫ n.inv ▷ R ⊗≫
          F ◁ u.hom ⊗≫ ηL.hom ▷ (F ≫ L) ⊗≫ 𝟙 (L ≫ (L' ≫ (F ≫ L))) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- **The square (□) transported along an isomorphism `φ : b ≅ b'` of the crossing 1-cell.** -/
theorem swapBehind_transport {x y z : C} {L : y ⟶ x} {R : z ⟶ x} {b b' : y ⟶ z} {F : y ⟶ y} {G : z ⟶ z}
    {S SL : x ⟶ x} (φ : b ≅ b') (u : b ≫ R ≅ L) (Θ : b' ≫ R ≅ L) (n : F ≫ b ≅ b ≫ G) (N : F ≫ b' ≅ b' ≫ G)
    (β : G ≫ R ≅ R ≫ S) (βL : F ≫ L ≅ L ≫ SL) (ℓ : S ⟶ SL)
    (hu : u = whiskerRightIso φ R ≪≫ Θ)
    (hn : n = whiskerLeftIso F φ ≪≫ N ≪≫ whiskerRightIso φ.symm G)
    (E : u.hom ▷ S ≫ L ◁ ℓ =
      (α_ b R S).hom ≫ b ◁ β.inv ≫ (α_ b G R).inv ≫ n.inv ▷ R ≫ (α_ F b R).hom ≫ F ◁ u.hom ≫ βL.hom) :
    Θ.hom ▷ S ≫ L ◁ ℓ =
      (α_ b' R S).hom ≫ b' ◁ β.inv ≫ (α_ b' G R).inv ≫ N.inv ▷ R ≫ (α_ F b' R).hom ≫ F ◁ Θ.hom ≫ βL.hom := by
  subst hu hn
  have E' : (φ.hom ▷ R ≫ Θ.hom) ▷ S ≫ L ◁ ℓ =
      (α_ b R S).hom ≫ b ◁ β.inv ≫ (α_ b G R).inv ≫ ((φ.hom ▷ G ≫ N.inv) ≫ F ◁ φ.inv) ▷ R ≫ (α_ F b R).hom ≫
        F ◁ (φ.hom ▷ R ≫ Θ.hom) ≫ βL.hom := E
  rw [← cancel_epi ((φ.hom ▷ R) ▷ S)]
  have E'' : (φ.hom ▷ R) ▷ S ≫ Θ.hom ▷ S ≫ L ◁ ℓ = (φ.hom ▷ R ≫ Θ.hom) ▷ S ≫ L ◁ ℓ := by
    simp
  rw [E'', E']
  calc _ = 𝟙 ((b ≫ R) ≫ S) ⊗≫ (b ◁ β.inv ≫ φ.hom ▷ (G ≫ R)) ⊗≫ N.inv ▷ R ⊗≫ F ◁ ((φ.inv ≫ φ.hom) ▷ R) ⊗≫ F ◁ Θ.hom ⊗≫
          βL.hom := by
        bicategory
    _ = 𝟙 ((b ≫ R) ≫ S) ⊗≫ (φ.hom ▷ (R ≫ S) ≫ b' ◁ β.inv) ⊗≫ N.inv ▷ R ⊗≫ F ◁ ((𝟙 b') ▷ R) ⊗≫ F ◁ Θ.hom ⊗≫
          βL.hom := by
        rw [whisker_exchange, Iso.inv_hom_id]
    _ = _ := by
        bicategory

/-- **The left side of (B-w)**, evaluated: `P ◁ (KRw ≫ r ◁ ℓ₁)` through the transported square (□) at the tensor object. -/
theorem crossB_left {o x a x3 : C} {P : o ⟶ x} {r : x ⟶ a} {σ : x ⟶ x3} {R₁ : x3 ⟶ a} {L₁ : o ⟶ a}
    {F₁ : o ⟶ o} {G₀ : x ⟶ x} {G₁ : x3 ⟶ x3} {Bx S₁ SL₁ : a ⟶ a}
    (β₀ : G₀ ≫ r ≅ r ≫ Bx) (β₁ : G₁ ≫ R₁ ≅ R₁ ≫ S₁) (K : r ≅ σ ≫ R₁) (σₛ : G₀ ≫ σ ≅ σ ≫ G₁)
    (M : F₁ ≫ P ≅ P ≫ G₀) (θ : P ≫ r ≅ L₁) (Θ : (P ≫ σ) ≫ R₁ ≅ L₁) (N : F₁ ≫ (P ≫ σ) ≅ (P ≫ σ) ≫ G₁)
    (βL₁ : F₁ ≫ L₁ ≅ L₁ ≫ SL₁) (ℓ₁ : S₁ ⟶ SL₁)
    (hθh : θ.hom = P ◁ K.hom ≫ (α_ P σ R₁).inv ≫ Θ.hom)
    (hNh : N.hom = (α_ F₁ P σ).inv ≫ M.hom ▷ σ ≫ (α_ P G₀ σ).hom ≫ P ◁ σₛ.hom ≫ (α_ P σ G₁).inv)
    (hℓ : Θ.hom ▷ S₁ ≫ L₁ ◁ ℓ₁ =
      (α_ (P ≫ σ) R₁ S₁).hom ≫ (P ≫ σ) ◁ β₁.inv ≫ (α_ (P ≫ σ) G₁ R₁).inv ≫ N.inv ▷ R₁ ≫ (α_ F₁ (P ≫ σ) R₁).hom ≫
        F₁ ◁ Θ.hom ≫ βL₁.hom) :
    P ◁ ((crossKRw β₀ β₁ K σₛ).hom ≫ r ◁ ℓ₁) =
      (𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ M.inv ▷ r ⊗≫ F₁ ◁ θ.hom ⊗≫ βL₁.hom ⊗≫ θ.inv ▷ SL₁ ⊗≫ 𝟙 (P ≫ (r ≫ SL₁)) :
        P ≫ (r ≫ Bx) ⟶ P ≫ (r ≫ SL₁)) := by
  have hθ : θ = whiskerLeftIso P K ≪⊗≫ Θ := by
    apply Iso.ext
    rw [hθh]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
    bicategory
  have hN : N = Iso.refl (F₁ ≫ (P ≫ σ)) ≪⊗≫ whiskerRightIso M σ ≪⊗≫ whiskerLeftIso P σₛ ≪⊗≫
      Iso.refl ((P ≫ σ) ≫ G₁) := by
    apply Iso.ext
    rw [hNh]
    simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  have hW : (𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ (crossKRw β₀ β₁ K σₛ).hom ⊗≫ (θ.hom ▷ S₁ ≫ L₁ ◁ ℓ₁) :
        P ≫ (r ≫ Bx) ⟶ L₁ ≫ SL₁) =
      𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ M.inv ▷ r ⊗≫ F₁ ◁ θ.hom ⊗≫ βL₁.hom := by
    subst hN
    rw [hθ]
    simp only [crossKRw, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp] at hℓ ⊢
    calc _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ P ◁ (G₀ ◁ K.hom) ⊗≫ P ◁ (σₛ.hom ▷ R₁) ⊗≫ (P ≫ σ) ◁ β₁.hom ⊗≫
            P ◁ ((K.inv ≫ K.hom) ▷ S₁) ⊗≫ (Θ.hom ▷ S₁ ≫ L₁ ◁ ℓ₁) := by
          bicategory
      _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ P ◁ (G₀ ◁ K.hom) ⊗≫ P ◁ (σₛ.hom ▷ R₁) ⊗≫
            (P ≫ σ) ◁ (β₁.hom ≫ β₁.inv) ⊗≫ P ◁ (σₛ.inv ▷ R₁) ⊗≫ M.inv ▷ (σ ≫ R₁) ⊗≫ F₁ ◁ Θ.hom ⊗≫ βL₁.hom := by
          rw [Iso.inv_hom_id, hℓ]
          bicategory
      _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ P ◁ (G₀ ◁ K.hom) ⊗≫ P ◁ ((σₛ.hom ≫ σₛ.inv) ▷ R₁) ⊗≫
            M.inv ▷ (σ ≫ R₁) ⊗≫ F₁ ◁ Θ.hom ⊗≫ βL₁.hom := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ ((P ≫ G₀) ◁ K.hom ≫ M.inv ▷ (σ ≫ R₁)) ⊗≫ F₁ ◁ Θ.hom ⊗≫ βL₁.hom := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ β₀.inv ⊗≫ (M.inv ▷ r ≫ (F₁ ≫ P) ◁ K.hom) ⊗≫ F₁ ◁ Θ.hom ⊗≫ βL₁.hom := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  calc _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ (crossKRw β₀ β₁ K σₛ).hom ⊗≫ ((P ≫ r) ◁ ℓ₁ ≫ (θ.hom ≫ θ.inv) ▷ SL₁) ⊗≫
          𝟙 (P ≫ (r ≫ SL₁)) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ (crossKRw β₀ β₁ K σₛ).hom ⊗≫ ((P ≫ r) ◁ ℓ₁ ≫ θ.hom ▷ SL₁) ⊗≫ θ.inv ▷ SL₁ ⊗≫
          𝟙 (P ≫ (r ≫ SL₁)) := by
        bicategory
    _ = 𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ (crossKRw β₀ β₁ K σₛ).hom ⊗≫ (θ.hom ▷ S₁ ≫ L₁ ◁ ℓ₁) ⊗≫ θ.inv ▷ SL₁ ⊗≫
          𝟙 (P ≫ (r ≫ SL₁)) := by
        rw [whisker_exchange]
    _ = (𝟙 (P ≫ (r ≫ Bx)) ⊗≫ P ◁ (crossKRw β₀ β₁ K σₛ).hom ⊗≫ (θ.hom ▷ S₁ ≫ L₁ ◁ ℓ₁) : P ≫ (r ≫ Bx) ⟶ L₁ ≫ SL₁) ⊗≫
          θ.inv ▷ SL₁ ⊗≫ 𝟙 (P ≫ (r ≫ SL₁)) := by
        bicategory
    _ = _ := by
        rw [hW]
        bicategory

/-- **The right side of (B-w)**, evaluated: the swap at `A` under `− ⊗ U_{A'}` through its lifted square (□) (`hℓ₀`), then the
left box's tensor cell through the left twin of the mate square (`hLTR`). -/
theorem crossB_right {o₀ o₁ x a : C} {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ x} {r : x ⟶ a} {q : o₁ ⟶ a} {L₁ : o₀ ⟶ a}
    {F₁ : o₀ ⟶ o₀} {F₀ : o₁ ⟶ o₁} {G₀ : x ⟶ x} {Bx BxL SL₁ : a ⟶ a}
    (β₀ : G₀ ≫ r ≅ r ≫ Bx) (w : p₂ ≫ r ≅ q) (lam : p₁ ≫ q ≅ L₁) (aS : p₁ ≫ F₀ ≅ F₁ ≫ p₁) (nA : F₀ ≫ p₂ ≅ p₂ ≫ G₀)
    (βL₁ : F₁ ≫ L₁ ≅ L₁ ≫ SL₁) (βL₀ : F₀ ≫ q ≅ q ≫ BxL) (ℓ₀ : Bx ⟶ BxL) (LTR : BxL ≅ SL₁)
    (hℓ₀ : w.hom ▷ Bx ≫ q ◁ ℓ₀ =
      (α_ p₂ r Bx).hom ≫ p₂ ◁ β₀.inv ≫ (α_ p₂ G₀ r).inv ≫ nA.inv ▷ r ≫ (α_ F₀ p₂ r).hom ≫ F₀ ◁ w.hom ≫ βL₀.hom)
    (hLTR : (aS.hom ▷ q ≫ (α_ F₁ p₁ q).hom ≫ F₁ ◁ lam.hom) ≫ βL₁.hom =
      (α_ p₁ F₀ q).hom ≫ p₁ ◁ βL₀.hom ≫ (α_ p₁ q BxL).inv ≫ (p₁ ≫ q) ◁ LTR.hom ≫ lam.hom ▷ SL₁) :
    (p₁ ≫ p₂) ◁ (r ◁ (ℓ₀ ≫ LTR.hom)) =
      (𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ (p₁ ≫ p₂) ◁ β₀.inv ⊗≫ p₁ ◁ (nA.inv ▷ r) ⊗≫ aS.hom ▷ (p₂ ≫ r) ⊗≫
        F₁ ◁ (p₁ ◁ w.hom) ⊗≫ F₁ ◁ lam.hom ⊗≫ βL₁.hom ⊗≫ lam.inv ▷ SL₁ ⊗≫ p₁ ◁ (w.inv ▷ SL₁) ⊗≫
        𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) : (p₁ ≫ p₂) ≫ (r ≫ Bx) ⟶ (p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
  calc _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ p₁ ◁ ((p₂ ≫ r) ◁ ℓ₀ ≫ (w.hom ≫ w.inv) ▷ BxL) ⊗≫
          p₁ ◁ ((p₂ ≫ r) ◁ LTR.hom) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ p₁ ◁ ((p₂ ≫ r) ◁ ℓ₀ ≫ w.hom ▷ BxL) ⊗≫
          p₁ ◁ (w.inv ▷ BxL ≫ (p₂ ≫ r) ◁ LTR.hom) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        bicategory
    _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ p₁ ◁ (w.hom ▷ Bx ≫ q ◁ ℓ₀) ⊗≫
          p₁ ◁ (q ◁ LTR.hom ≫ w.inv ▷ SL₁) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        rw [whisker_exchange w.hom ℓ₀, ← whisker_exchange w.inv LTR.hom]
    _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ (p₁ ≫ p₂) ◁ β₀.inv ⊗≫ p₁ ◁ (nA.inv ▷ r) ⊗≫ (p₁ ≫ F₀) ◁ w.hom ⊗≫
          ((α_ p₁ F₀ q).hom ≫ p₁ ◁ βL₀.hom ≫ (α_ p₁ q BxL).inv ≫ (p₁ ≫ q) ◁ LTR.hom ≫ (lam.hom ≫ lam.inv) ▷ SL₁) ⊗≫
          p₁ ◁ (w.inv ▷ SL₁) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        rw [hℓ₀, Iso.hom_inv_id]
        bicategory
    _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ (p₁ ≫ p₂) ◁ β₀.inv ⊗≫ p₁ ◁ (nA.inv ▷ r) ⊗≫ (p₁ ≫ F₀) ◁ w.hom ⊗≫
          ((α_ p₁ F₀ q).hom ≫ p₁ ◁ βL₀.hom ≫ (α_ p₁ q BxL).inv ≫ (p₁ ≫ q) ◁ LTR.hom ≫ lam.hom ▷ SL₁) ⊗≫
          lam.inv ▷ SL₁ ⊗≫ p₁ ◁ (w.inv ▷ SL₁) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        bicategory
    _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ (p₁ ≫ p₂) ◁ β₀.inv ⊗≫ p₁ ◁ (nA.inv ▷ r) ⊗≫
          ((p₁ ≫ F₀) ◁ w.hom ≫ aS.hom ▷ q) ⊗≫ F₁ ◁ lam.hom ⊗≫ βL₁.hom ⊗≫ lam.inv ▷ SL₁ ⊗≫ p₁ ◁ (w.inv ▷ SL₁) ⊗≫
          𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        rw [← hLTR]
        bicategory
    _ = 𝟙 ((p₁ ≫ p₂) ≫ (r ≫ Bx)) ⊗≫ (p₁ ≫ p₂) ◁ β₀.inv ⊗≫ p₁ ◁ (nA.inv ▷ r) ⊗≫
          (aS.hom ▷ (p₂ ≫ r) ≫ (F₁ ≫ p₁) ◁ w.hom) ⊗≫ F₁ ◁ lam.hom ⊗≫ βL₁.hom ⊗≫ lam.inv ▷ SL₁ ⊗≫ p₁ ◁ (w.inv ▷ SL₁) ⊗≫
          𝟙 ((p₁ ≫ p₂) ≫ (r ≫ SL₁)) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(B-w) from the landed forms**, abstractly: the split chain `hu₁` of the unit cell at the tensor object (by (IND) any
trivialization serves), the modification axiom of `R̂` at `(s, 𝟙, 𝟙)` (`hR`, with `hn₁`: the unit constraint), the square (□) at the
tensor object (`hℓ₁`) and its lift at `A` (`hℓ₀`), the left twin of the mate square (`hLTR`). -/
theorem crossB_applied {o₀ o₁ x p1 p2 x3 a : C}
    {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ x} {r : x ⟶ a} {a₁ : x ⟶ p1} {x₁ : p1 ⟶ p2} {a₂ : p2 ⟶ x3} {l : p1 ⟶ a} {d : p2 ⟶ a}
    {R₁ : x3 ⟶ a} {q : o₁ ⟶ a} {L₁ : o₀ ⟶ a} {b₁ : o₀ ⟶ x3}
    {F₁' F₁ : o₀ ⟶ o₀} {F₀ : o₁ ⟶ o₁} {G₀ : x ⟶ x} {H₁ : p1 ⟶ p1} {H₂ : p2 ⟶ p2} {G₁' G₁ : x3 ⟶ x3}
    {Bx BxL S₁ SL₁ : a ⟶ a}
    (β₀ : G₀ ≫ r ≅ r ≫ Bx) (β₁ : G₁ ≫ R₁ ≅ R₁ ≫ S₁)
    (μ : r ≅ a₁ ≫ l) (k₂ : l ≅ x₁ ≫ d) (k₂i : x₁ ≫ d ≅ l) (k₃i : a₂ ≫ R₁ ≅ d)
    (e₁ : G₀ ≫ a₁ ≅ a₁ ≫ H₁) (e₂ : H₁ ≫ x₁ ≅ x₁ ≫ H₂) (e₃ : H₂ ≫ a₂ ≅ a₂ ≫ G₁') (t₁ : G₁' ≅ G₁)
    (w : p₂ ≫ r ≅ q) (lam : p₁ ≫ q ≅ L₁) (Rh : b₁ ≅ p₁ ≫ p₂ ≫ a₁ ≫ x₁ ≫ a₂)
    (u₁ : b₁ ≫ R₁ ≅ L₁) (n₁ : F₁ ≫ b₁ ≅ b₁ ≫ G₁) (n₁' : F₁' ≫ b₁ ≅ b₁ ≫ G₁') (tR : F₁' ≅ F₁)
    (f₁ : F₁' ≫ p₁ ≅ p₁ ≫ F₀) (aS : p₁ ≫ F₀ ≅ F₁ ≫ p₁) (nA : F₀ ≫ p₂ ≅ p₂ ≫ G₀)
    (βL₁ : F₁ ≫ L₁ ≅ L₁ ≫ SL₁) (βL₀ : F₀ ≫ q ≅ q ≫ BxL) (ℓ₁ : S₁ ⟶ SL₁) (ℓ₀ : Bx ⟶ BxL) (LTR : BxL ≅ SL₁)
    (hk : k₂ = k₂i.symm)
    (hu₁ : u₁ = whiskerRightIso Rh R₁ ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ x₁) k₃i ≪⊗≫
      whiskerLeftIso (p₁ ≫ p₂ ≫ a₁) k₂i ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂) μ.symm ≪⊗≫ whiskerLeftIso p₁ w ≪⊗≫ lam)
    (hR : n₁'.hom = 𝟙 (F₁' ≫ b₁) ⊗≫ F₁' ◁ Rh.hom ⊗≫ f₁.hom ▷ (p₂ ≫ a₁ ≫ x₁ ≫ a₂) ⊗≫
      p₁ ◁ (nA.hom ▷ (a₁ ≫ x₁ ≫ a₂)) ⊗≫ p₁ ◁ p₂ ◁ (e₁.hom ▷ (x₁ ≫ a₂)) ⊗≫ p₁ ◁ p₂ ◁ a₁ ◁ (e₂.hom ▷ a₂) ⊗≫
      p₁ ◁ p₂ ◁ a₁ ◁ x₁ ◁ e₃.hom ⊗≫ Rh.inv ▷ G₁' ⊗≫ 𝟙 (b₁ ≫ G₁'))
    (hn₁ : tR.hom ▷ b₁ ≫ n₁.hom = n₁'.hom ≫ b₁ ◁ t₁.hom)
    (haS : aS = f₁.symm ≪≫ whiskerRightIso tR p₁)
    (hℓ₁ : u₁.hom ▷ S₁ ≫ L₁ ◁ ℓ₁ =
      (α_ b₁ R₁ S₁).hom ≫ b₁ ◁ β₁.inv ≫ (α_ b₁ G₁ R₁).inv ≫ n₁.inv ▷ R₁ ≫ (α_ F₁ b₁ R₁).hom ≫ F₁ ◁ u₁.hom ≫ βL₁.hom)
    (hℓ₀ : w.hom ▷ Bx ≫ q ◁ ℓ₀ =
      (α_ p₂ r Bx).hom ≫ p₂ ◁ β₀.inv ≫ (α_ p₂ G₀ r).inv ≫ nA.inv ▷ r ≫ (α_ F₀ p₂ r).hom ≫ F₀ ◁ w.hom ≫ βL₀.hom)
    (hLTR : (aS.hom ▷ q ≫ (α_ F₁ p₁ q).hom ≫ F₁ ◁ lam.hom) ≫ βL₁.hom =
      (α_ p₁ F₀ q).hom ≫ p₁ ◁ βL₀.hom ≫ (α_ p₁ q BxL).inv ≫ (p₁ ≫ q) ◁ LTR.hom ≫ lam.hom ▷ SL₁) :
    (p₁ ≫ p₂) ◁ ((crossKRw β₀ β₁ (crossK μ k₂ k₃i.symm) (crossSigmaS e₁ e₂ e₃ t₁)).hom ≫ r ◁ ℓ₁) =
      (p₁ ≫ p₂) ◁ (r ◁ (ℓ₀ ≫ LTR.hom)) := by
  subst hk
  obtain ⟨K, hK⟩ : ∃ K : r ≅ (a₁ ≫ x₁ ≫ a₂) ≫ R₁, K = crossK μ k₂i.symm k₃i.symm := ⟨_, rfl⟩
  obtain ⟨σₛ, hσₛ⟩ : ∃ σₛ : G₀ ≫ (a₁ ≫ x₁ ≫ a₂) ≅ (a₁ ≫ x₁ ≫ a₂) ≫ G₁, σₛ = crossSigmaS e₁ e₂ e₃ t₁ := ⟨_, rfl⟩
  obtain ⟨θ, hθd⟩ : ∃ θ : (p₁ ≫ p₂) ≫ r ≅ L₁,
      θ = Iso.refl ((p₁ ≫ p₂) ≫ r) ≪⊗≫ whiskerLeftIso p₁ w ≪⊗≫ lam := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂)) ≫ R₁ ≅ L₁,
      Θ = Iso.refl (((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂)) ≫ R₁) ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂) K.symm ≪⊗≫ θ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : F₁ ≫ (p₁ ≫ p₂) ≅ (p₁ ≫ p₂) ≫ G₀,
      M = Iso.refl (F₁ ≫ (p₁ ≫ p₂)) ≪⊗≫ whiskerRightIso aS.symm p₂ ≪⊗≫ whiskerLeftIso p₁ nA ≪⊗≫
        Iso.refl ((p₁ ≫ p₂) ≫ G₀) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : F₁ ≫ ((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂)) ≅ ((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂)) ≫ G₁,
      N = Iso.refl (F₁ ≫ ((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂))) ≪⊗≫ whiskerRightIso M (a₁ ≫ x₁ ≫ a₂) ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂) σₛ ≪⊗≫ Iso.refl (((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂)) ≫ G₁) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : b₁ ≅ (p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂),
      φ = Rh ≪⊗≫ Iso.refl ((p₁ ≫ p₂) ≫ (a₁ ≫ x₁ ≫ a₂)) := ⟨_, rfl⟩
  have hu : u₁ = whiskerRightIso φ R₁ ≪≫ Θ := by
    rw [hu₁, hφ, hΘ, hθd, hK]
    apply Iso.ext
    simp only [crossK, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
    bicategory
  have hn : n₁ = whiskerLeftIso F₁ φ ≪≫ N ≪≫ whiskerRightIso φ.symm G₁ := by
    apply Iso.ext
    have h0 : n₁.hom = tR.inv ▷ b₁ ≫ n₁'.hom ≫ b₁ ◁ t₁.hom := by
      rw [← hn₁]
      simp
    rw [h0, hR]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    calc _ = 𝟙 (F₁ ≫ b₁) ⊗≫ (tR.inv ▷ b₁ ≫ F₁' ◁ Rh.hom) ⊗≫ f₁.hom ▷ (p₂ ≫ a₁ ≫ x₁ ≫ a₂) ⊗≫
            p₁ ◁ (nA.hom ▷ (a₁ ≫ x₁ ≫ a₂)) ⊗≫ p₁ ◁ p₂ ◁ (e₁.hom ▷ (x₁ ≫ a₂)) ⊗≫ p₁ ◁ p₂ ◁ a₁ ◁ (e₂.hom ▷ a₂) ⊗≫
            p₁ ◁ p₂ ◁ a₁ ◁ x₁ ◁ e₃.hom ⊗≫ (Rh.inv ▷ G₁' ≫ b₁ ◁ t₁.hom) ⊗≫ 𝟙 (b₁ ≫ G₁) := by
          bicategory
      _ = 𝟙 (F₁ ≫ b₁) ⊗≫ (F₁ ◁ Rh.hom ≫ tR.inv ▷ (p₁ ≫ p₂ ≫ a₁ ≫ x₁ ≫ a₂)) ⊗≫ f₁.hom ▷ (p₂ ≫ a₁ ≫ x₁ ≫ a₂) ⊗≫
            p₁ ◁ (nA.hom ▷ (a₁ ≫ x₁ ≫ a₂)) ⊗≫ p₁ ◁ p₂ ◁ (e₁.hom ▷ (x₁ ≫ a₂)) ⊗≫ p₁ ◁ p₂ ◁ a₁ ◁ (e₂.hom ▷ a₂) ⊗≫
            p₁ ◁ p₂ ◁ a₁ ◁ x₁ ◁ e₃.hom ⊗≫ ((p₁ ≫ p₂ ≫ a₁ ≫ x₁ ≫ a₂) ◁ t₁.hom ≫ Rh.inv ▷ G₁) ⊗≫ 𝟙 (b₁ ≫ G₁) := by
          rw [← whisker_exchange tR.inv Rh.hom, ← whisker_exchange Rh.inv t₁.hom]
      _ = _ := by
          rw [hφ, hN, hM, hσₛ, haS]
          simp only [crossSigmaS, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
            whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
          bicategory
  have hℓT := swapBehind_transport φ u₁ Θ n₁ N β₁ βL₁ ℓ₁ hu hn hℓ₁
  have hθ : θ.hom = (p₁ ≫ p₂) ◁ K.hom ≫ (α_ (p₁ ≫ p₂) (a₁ ≫ x₁ ≫ a₂) R₁).inv ≫ Θ.hom := by
    rw [hΘ]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
    symm
    calc _ = 𝟙 ((p₁ ≫ p₂) ≫ r) ⊗≫ (p₁ ≫ p₂) ◁ (K.hom ≫ K.inv) ⊗≫ θ.hom := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  have hNh : N.hom = (α_ F₁ (p₁ ≫ p₂) (a₁ ≫ x₁ ≫ a₂)).inv ≫ M.hom ▷ (a₁ ≫ x₁ ≫ a₂) ≫
      (α_ (p₁ ≫ p₂) G₀ (a₁ ≫ x₁ ≫ a₂)).hom ≫ (p₁ ≫ p₂) ◁ σₛ.hom ≫ (α_ (p₁ ≫ p₂) (a₁ ≫ x₁ ≫ a₂) G₁).inv := by
    rw [hN]
    simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  have hL := crossB_left β₀ β₁ K σₛ M θ Θ N βL₁ ℓ₁ hθ hNh hℓT
  have hRt := crossB_right β₀ w lam aS nA βL₁ βL₀ ℓ₀ LTR hℓ₀ hLTR
  rw [← hK, ← hσₛ, hL, hRt, hM, hθd]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
  bicategory

end

/-- **A pseudofunctor carries the square (□) to the square (□) of the lifted cells** (`uP`, `βP`, `nP`, `βLP`: the images conjugated by
the composition constraints). -/
theorem swapBehind_map {C : Type u} [Bicategory.{w, v} C] {D : Type u₁} [Bicategory.{w₁, v₁} D] (P : C ⥤ᵖ D)
    {x y z : C} {L : y ⟶ x} {R : z ⟶ x} {b : y ⟶ z} {F : y ⟶ y} {G : z ⟶ z} {S SL : x ⟶ x}
    (u : b ≫ R ≅ L) (ℓ : S ⟶ SL) (β : G ≫ R ≅ R ≫ S) (n : F ≫ b ≅ b ≫ G) (βL : F ≫ L ≅ L ≫ SL)
    (E : u.hom ▷ S ≫ L ◁ ℓ =
      (α_ b R S).hom ≫ b ◁ β.inv ≫ (α_ b G R).inv ≫ n.inv ▷ R ≫ (α_ F b R).hom ≫ F ◁ u.hom ≫ βL.hom)
    (uP : P.map b ≫ P.map R ≅ P.map L) (βP : P.map G ≫ P.map R ≅ P.map R ≫ P.map S)
    (nP : P.map F ≫ P.map b ≅ P.map b ≫ P.map G) (βLP : P.map F ≫ P.map L ≅ P.map L ≫ P.map SL)
    (huP : uP.hom = (P.mapComp b R).inv ≫ P.map₂ u.hom)
    (hβP : βP.hom = (P.mapComp G R).inv ≫ P.map₂ β.hom ≫ (P.mapComp R S).hom)
    (hnP : nP.hom = (P.mapComp F b).inv ≫ P.map₂ n.hom ≫ (P.mapComp b G).hom)
    (hβLP : βLP.hom = (P.mapComp F L).inv ≫ P.map₂ βL.hom ≫ (P.mapComp L SL).hom) :
    uP.hom ▷ P.map S ≫ P.map L ◁ P.map₂ ℓ =
      (α_ (P.map b) (P.map R) (P.map S)).hom ≫ P.map b ◁ βP.inv ≫ (α_ (P.map b) (P.map G) (P.map R)).inv ≫
        nP.inv ▷ P.map R ≫ (α_ (P.map F) (P.map b) (P.map R)).hom ≫ P.map F ◁ uP.hom ≫ βLP.hom := by
  have hβi : βP.inv = (P.mapComp R S).inv ≫ P.map₂ β.inv ≫ (P.mapComp G R).hom := by
    have hc : P.map₂ β.hom ≫ P.map₂ β.inv = 𝟙 _ := by rw [← P.map₂_comp, Iso.hom_inv_id, P.map₂_id]
    rw [← cancel_epi βP.hom, Iso.hom_inv_id, hβP]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hc, Iso.inv_hom_id]
  have hni : nP.inv = (P.mapComp b G).inv ≫ P.map₂ n.inv ≫ (P.mapComp F b).hom := by
    have hc : P.map₂ n.hom ≫ P.map₂ n.inv = 𝟙 _ := by rw [← P.map₂_comp, Iso.hom_inv_id, P.map₂_id]
    rw [← cancel_epi nP.hom, Iso.hom_inv_id, hnP]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hc, Iso.inv_hom_id]
  have hαi : P.map₂ (α_ b G R).inv =
      (P.mapComp b (G ≫ R)).hom ≫ P.map b ◁ (P.mapComp G R).hom ≫ (α_ (P.map b) (P.map G) (P.map R)).inv ≫
        (P.mapComp b G).inv ▷ P.map R ≫ (P.mapComp (b ≫ G) R).inv := by
    rw [← cancel_epi (P.map₂ (α_ b G R).hom), ← P.map₂_comp, Iso.hom_inv_id, P.map₂_id]
    simp
  have hL : P.map₂ (u.hom ▷ S ≫ L ◁ ℓ) ≫ (P.mapComp L SL).hom =
      ((P.mapComp (b ≫ R) S).hom ≫ (P.mapComp b R).hom ▷ P.map S) ≫ uP.hom ▷ P.map S ≫ P.map L ◁ P.map₂ ℓ := by
    rw [huP]
    simp
  have hR : P.map₂ ((α_ b R S).hom ≫ b ◁ β.inv ≫ (α_ b G R).inv ≫ n.inv ▷ R ≫ (α_ F b R).hom ≫ F ◁ u.hom ≫ βL.hom) ≫
        (P.mapComp L SL).hom =
      ((P.mapComp (b ≫ R) S).hom ≫ (P.mapComp b R).hom ▷ P.map S) ≫
        (α_ (P.map b) (P.map R) (P.map S)).hom ≫ P.map b ◁ βP.inv ≫ (α_ (P.map b) (P.map G) (P.map R)).inv ≫
        nP.inv ▷ P.map R ≫ (α_ (P.map F) (P.map b) (P.map R)).hom ≫ P.map F ◁ uP.hom ≫ βLP.hom := by
    rw [huP, hβi, hni, hβLP]
    simp only [PrelaxFunctor.map₂_comp, hαi, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [E] at hL
  have hc := hL.symm.trans hR
  simp only [Category.assoc] at hc
  exact (cancel_epi ((P.mapComp b R).hom ▷ P.map S)).mp ((cancel_epi (P.mapComp (b ≫ R) S).hom).mp hc)

end Cattrace
