import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# A box carried across a crossing through the chain of the square at the unitor: the abstract core (any bicategory)

Two theorems over an arbitrary bicategory, one letter per cell, proved, no `sorry` (proved by SHEAF G4 hand S1V, 2026-12-02). They
are the formal core of the first half of the proof that the right scalar box crosses the braiding
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge`); nothing of a monoidal structure is used here.

THE LETTERS. 1-cells `r : x ⟶ a`, `b : a ⟶ y`, `Bb : x ⟶ t2`, `g : t2 ⟶ y`, `σ : x ⟶ x3`, `R₁ : x3 ⟶ a`, `bU : x3 ⟶ t3`, `R₂ : t3 ⟶ y`,
`a₃ : t3 ⟶ t2`; endo-1-cells `G₀`, `G₁`, `G₂`, `G₃` (the bare blocks, on `x`, `x3`, `t3`, `t2`) and `Bx`, `S₁` (on `a`), `S₂`, `Q` (on `y`:
the boxes). 2-isomorphisms: the square `n : r ⊙ b ≅ Bb ⊙ g` and the square of the bare block `nₛ : G₀ ⊙ Bb ≅ Bb ⊙ G₃`; the cells
`K : r ≅ σ ⊙ R₁`, `ν : bU ⊙ R₂ ≅ R₁ ⊙ b`, `ρ' : R₂ ≅ a₃ ⊙ g`, `Sh : Bb ≅ σ ⊙ bU ⊙ a₃` of the two chains; the bare block carried through
`σ`, `bU`, `a₃` (`σₛ`, `bI`, `a₃ₛ`); "a bare block next to a 1-cell is a box behind it" `β₀ : G₀ ⊙ r ≅ r ⊙ Bx`, `β₁ : G₁ ⊙ R₁ ≅ R₁ ⊙ S₁`,
`β₂ : G₂ ⊙ R₂ ≅ R₂ ⊙ S₂`, `β₃ : G₃ ⊙ g ≅ g ⊙ Q`; the box across the crossing `bn : Bx ⊙ b ≅ b ⊙ Q`, the centrality `cR : S₁ ⊙ b ≅ b ⊙ S₂`
and `TL : Q ≅ S₂`.

THE HYPOTHESES. `hΞ`: `n` is the chain `K ▷ b ; σ ◁ ν⁻¹ ; (σ ⊙ bU) ◁ ρ' ; Sh⁻¹ ▷ g`. `hS`: `nₛ` is
`G₀ ◁ Sh ; σₛ ▷ (bU ⊙ a₃) ; σ ◁ (bI ▷ a₃) ; (σ ⊙ bU) ◁ a₃ₛ ; Sh⁻¹ ▷ G₃`. `hcR`: `G₁ ◁ ν⁻¹ ; bI ▷ R₂ ; bU ◁ β₂ = β₁ ▷ b ; R₁ ◁ cR ; ν⁻¹ ▷ S₂` (the box
behind `R₁` passes `b` as the bare block does). `hTL`: `G₂ ◁ ρ' ; a₃ₛ ▷ g ; a₃ ◁ β₃ ; (a₃ ⊙ g) ◁ TL = β₂ ; ρ' ▷ S₂`. `hN` (second theorem
only): `G₀ ◁ n ; nₛ ▷ g ; Bb ◁ β₃ = β₀ ▷ b ; r ◁ bn ; n ▷ Q` (the square `n` is natural at the 2-cell `β`).

* `crossA_star` — the identity the declaration docstrings call (★), from `hΞ`, `hS`, `hcR`, `hTL`:
  `G₀ ◁ n ; nₛ ▷ g ; Bb ◁ β₃ ; (Bb ⊙ g) ◁ TL = G₀ ◁ (K ▷ b) ; σₛ ▷ (R₁ ⊙ b) ; σ ◁ (β₁ ▷ b) ; K⁻¹ ▷ (S₁ ⊙ b) ; r ◁ cR ; n ▷ S₂`,
  2-cells `G₀ ⊙ (r ⊙ b) ⟹ Bb ⊙ (g ⊙ S₂)`, the associators of the bicategory between.
* `crossA_whiskered` — the statement the declaration docstrings call (A-w), from (★) and `hN`: the box across the crossing, then
  `TL`, is a helper cell followed by the centrality, everything whiskered by `r`:
  `r ◁ bn ; (r ⊙ b) ◁ TL = (β₀⁻¹ ; G₀ ◁ K ; σₛ ▷ R₁ ; σ ◁ β₁ ; K⁻¹ ▷ S₁) ▷ b ; r ◁ cR`, 2-cells `r ⊙ (Bx ⊙ b) ⟹ r ⊙ (b ⊙ S₂)`.

**The class.** Any bicategory.

**Proof.** Interchanges of 2-cells on disjoint 1-cells (`whisker_exchange`), cancellations of an isomorphism against its inverse,
and coherence of the bicategory. No landed fact of the library is used.

**Source.** No document states them; they are formal pastings.

**The consumer.** `crossA_applied` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue`) derives the five hypotheses from
the forms in which the library holds them, and `crossBraidA` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAMain`) applies
it at `r = R_A ⊗ U_{A'}`, `b = b_{A,A'}`, `Bb = b_{A⊗I,A'}`, `g = U_{A'} ⊗ R_A`, with the right scalar box `[s]_R` of a scalar `s` in the
places `Bx = [s]_R^A ⊗ U_{A'}`, `Q = U_{A'} ⊗ [s]_R^A`, `S₁ = [s]_R^{A⊗A'}`, `S₂ = [s]_R^{A'⊗A}` and the pseudonaturality square of the braiding at
`(R_A, U_{A'})` in the place of `n`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {C : Type u} [Bicategory.{w, v} C] {x a y x3 t3 t2 : C}

/-- **(★)**, abstractly. -/
theorem crossA_star {r : x ⟶ a} {b : a ⟶ y} {Bb : x ⟶ t2} {g : t2 ⟶ y} {σ : x ⟶ x3} {R₁ : x3 ⟶ a} {bU : x3 ⟶ t3}
    {R₂ : t3 ⟶ y} {a₃ : t3 ⟶ t2} {G₀ : x ⟶ x} {G₁ : x3 ⟶ x3} {G₂ : t3 ⟶ t3} {G₃ : t2 ⟶ t2} {S₁ : a ⟶ a} {S₂ Q : y ⟶ y}
    (β₁ : G₁ ≫ R₁ ≅ R₁ ≫ S₁) (β₂ : G₂ ≫ R₂ ≅ R₂ ≫ S₂) (β₃ : G₃ ≫ g ≅ g ≫ Q)
    (n : r ≫ b ≅ Bb ≫ g) (nₛ : G₀ ≫ Bb ≅ Bb ≫ G₃) (K : r ≅ σ ≫ R₁) (ν : bU ≫ R₂ ≅ R₁ ≫ b) (ρ' : R₂ ≅ a₃ ≫ g)
    (Sh : Bb ≅ σ ≫ bU ≫ a₃) (σₛ : G₀ ≫ σ ≅ σ ≫ G₁) (bI : G₁ ≫ bU ≅ bU ≫ G₂) (a₃ₛ : G₂ ≫ a₃ ≅ a₃ ≫ G₃)
    (cR : S₁ ≫ b ≅ b ≫ S₂) (TL : Q ≅ S₂)
    (hΞ : n.hom = K.hom ▷ b ⊗≫ σ ◁ ν.inv ⊗≫ (σ ≫ bU) ◁ ρ'.hom ⊗≫ Sh.inv ▷ g)
    (hS : nₛ.hom = G₀ ◁ Sh.hom ⊗≫ σₛ.hom ▷ (bU ≫ a₃) ⊗≫ σ ◁ (bI.hom ▷ a₃) ⊗≫ (σ ≫ bU) ◁ a₃ₛ.hom ⊗≫ Sh.inv ▷ G₃)
    (hcR : (𝟙 ((G₁ ≫ R₁) ≫ b) ⊗≫ G₁ ◁ ν.inv ⊗≫ bI.hom ▷ R₂ ⊗≫ bU ◁ β₂.hom ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂)) :
        (G₁ ≫ R₁) ≫ b ⟶ bU ≫ (R₂ ≫ S₂)) =
      β₁.hom ▷ b ⊗≫ R₁ ◁ cR.hom ⊗≫ ν.inv ▷ S₂ ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂)))
    (hTL : (𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ a₃ₛ.hom ▷ g ⊗≫ a₃ ◁ β₃.hom ⊗≫ (a₃ ≫ g) ◁ TL.hom ⊗≫ 𝟙 ((a₃ ≫ g) ≫ S₂) :
        G₂ ≫ R₂ ⟶ (a₃ ≫ g) ≫ S₂) =
      β₂.hom ≫ ρ'.hom ▷ S₂) :
    (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ n.hom ⊗≫ nₛ.hom ▷ g ⊗≫ Bb ◁ β₃.hom ⊗≫ (Bb ≫ g) ◁ TL.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) :
        G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ S₂)) =
      𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫ K.inv ▷ (S₁ ≫ b) ⊗≫ r ◁ cR.hom ⊗≫
        n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
  -- the common value: `K`, `σₛ`, `β₁`, `cR`, then the tail `ν⁻¹`, `ρ'`, `Sh⁻¹` behind the box `S₂`
  have hmid : ∀ T : σ ≫ (R₁ ≫ (b ≫ S₂)) ⟶ Bb ≫ (g ≫ S₂),
      T = 𝟙 _ ⊗≫ σ ◁ (ν.inv ▷ S₂) ⊗≫ (σ ≫ bU) ◁ (ρ'.hom ▷ S₂) ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 _ →
      (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫ σ ◁ (R₁ ◁ cR.hom) ⊗≫ T :
        G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ S₂)) =
      𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫ K.inv ▷ (S₁ ≫ b) ⊗≫ r ◁ cR.hom ⊗≫
        n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
    intro T hT
    subst hT
    rw [hΞ]
    symm
    calc _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫
            (K.inv ▷ (S₁ ≫ b) ≫ r ◁ cR.hom) ⊗≫ K.hom ▷ (b ≫ S₂) ⊗≫ σ ◁ (ν.inv ▷ S₂) ⊗≫ (σ ≫ bU) ◁ (ρ'.hom ▷ S₂) ⊗≫
            Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          bicategory
      _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫
            ((σ ≫ R₁) ◁ cR.hom ≫ K.inv ▷ (b ≫ S₂)) ⊗≫ K.hom ▷ (b ≫ S₂) ⊗≫ σ ◁ (ν.inv ▷ S₂) ⊗≫ (σ ≫ bU) ◁ (ρ'.hom ▷ S₂) ⊗≫
            Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          rw [← whisker_exchange]
      _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫
            (σ ≫ R₁) ◁ cR.hom ⊗≫ (K.inv ≫ K.hom) ▷ (b ≫ S₂) ⊗≫ σ ◁ (ν.inv ▷ S₂) ⊗≫ (σ ≫ bU) ◁ (ρ'.hom ▷ S₂) ⊗≫
            Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  rw [← hmid _ rfl, hΞ, hS]
  calc _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ G₀ ◁ (σ ◁ ν.inv) ⊗≫ G₀ ◁ ((σ ≫ bU) ◁ ρ'.hom) ⊗≫
          G₀ ◁ ((Sh.inv ≫ Sh.hom) ▷ g) ⊗≫ σₛ.hom ▷ (bU ≫ (a₃ ≫ g)) ⊗≫ σ ◁ (bI.hom ▷ (a₃ ≫ g)) ⊗≫
          (σ ≫ bU) ◁ (a₃ₛ.hom ▷ g) ⊗≫ (Sh.inv ▷ (G₃ ≫ g) ≫ Bb ◁ β₃.hom) ⊗≫ (Bb ≫ g) ◁ TL.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
        bicategory
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ G₀ ◁ (σ ◁ ν.inv) ⊗≫ G₀ ◁ ((σ ≫ bU) ◁ ρ'.hom) ⊗≫
          σₛ.hom ▷ (bU ≫ (a₃ ≫ g)) ⊗≫ σ ◁ (bI.hom ▷ (a₃ ≫ g)) ⊗≫
          (σ ≫ bU) ◁ (a₃ₛ.hom ▷ g) ⊗≫ (σ ≫ bU ≫ a₃) ◁ β₃.hom ⊗≫ (Sh.inv ▷ g ▷ Q ≫ (Bb ≫ g) ◁ TL.hom) ⊗≫
          𝟙 (Bb ≫ (g ≫ S₂)) := by
        rw [Iso.inv_hom_id, ← whisker_exchange]
        bicategory
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ G₀ ◁ (σ ◁ ν.inv) ⊗≫
          (((G₀ ≫ σ) ≫ bU) ◁ ρ'.hom ≫ (σₛ.hom ▷ bU ⊗≫ σ ◁ bI.hom ⊗≫ 𝟙 ((σ ≫ bU) ≫ G₂)) ▷ (a₃ ≫ g)) ⊗≫
          (σ ≫ bU) ◁ (a₃ₛ.hom ▷ g) ⊗≫ (σ ≫ bU ≫ a₃) ◁ β₃.hom ⊗≫ ((σ ≫ bU ≫ a₃) ≫ g) ◁ TL.hom ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫
          𝟙 (Bb ≫ (g ≫ S₂)) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ G₀ ◁ (σ ◁ ν.inv) ⊗≫
          ((σₛ.hom ▷ bU ⊗≫ σ ◁ bI.hom ⊗≫ 𝟙 ((σ ≫ bU) ≫ G₂)) ▷ R₂ ≫ ((σ ≫ bU) ≫ G₂) ◁ ρ'.hom) ⊗≫
          (σ ≫ bU) ◁ (a₃ₛ.hom ▷ g) ⊗≫ (σ ≫ bU ≫ a₃) ◁ β₃.hom ⊗≫ ((σ ≫ bU ≫ a₃) ≫ g) ◁ TL.hom ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫
          𝟙 (Bb ≫ (g ≫ S₂)) := by
        rw [whisker_exchange]
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ ((G₀ ≫ σ) ◁ ν.inv ≫ σₛ.hom ▷ (bU ≫ R₂)) ⊗≫ σ ◁ (bI.hom ▷ R₂) ⊗≫
          (σ ≫ bU) ◁ (𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ a₃ₛ.hom ▷ g ⊗≫ a₃ ◁ β₃.hom ⊗≫ (a₃ ≫ g) ◁ TL.hom ⊗≫
            𝟙 ((a₃ ≫ g) ≫ S₂)) ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
        bicategory
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ (σₛ.hom ▷ (R₁ ≫ b) ≫ (σ ≫ G₁) ◁ ν.inv) ⊗≫ σ ◁ (bI.hom ▷ R₂) ⊗≫
          (σ ≫ bU) ◁ (β₂.hom ≫ ρ'.hom ▷ S₂) ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
        rw [whisker_exchange, hTL]
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫
          σ ◁ (𝟙 ((G₁ ≫ R₁) ≫ b) ⊗≫ G₁ ◁ ν.inv ⊗≫ bI.hom ▷ R₂ ⊗≫ bU ◁ β₂.hom ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂))) ⊗≫
          (σ ≫ bU) ◁ (ρ'.hom ▷ S₂) ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
        bicategory
    _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫
          σ ◁ (β₁.hom ▷ b ⊗≫ R₁ ◁ cR.hom ⊗≫ ν.inv ▷ S₂ ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂))) ⊗≫
          (σ ≫ bU) ◁ (ρ'.hom ▷ S₂) ⊗≫ Sh.inv ▷ (g ≫ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
        rw [hcR]
    _ = _ := by
        bicategory

/-- **(A-w)**, abstractly: the box riding across the braiding, read to the right of both strands, is the helper cell
`KRw = β₀⁻¹ ≫ G₀ ◁ K ≫ σₛ ▷ R₁ ≫ σ ◁ β₁ ≫ K⁻¹ ▷ S₁` followed by the centrality `cR` — everything whiskered by `r`. From (★) and `hN`. -/
theorem crossA_whiskered {r : x ⟶ a} {b : a ⟶ y} {Bb : x ⟶ t2} {g : t2 ⟶ y} {σ : x ⟶ x3} {R₁ : x3 ⟶ a} {bU : x3 ⟶ t3}
    {R₂ : t3 ⟶ y} {a₃ : t3 ⟶ t2} {G₀ : x ⟶ x} {G₁ : x3 ⟶ x3} {G₂ : t3 ⟶ t3} {G₃ : t2 ⟶ t2} {Bx S₁ : a ⟶ a} {S₂ Q : y ⟶ y}
    (β₀ : G₀ ≫ r ≅ r ≫ Bx) (bn : Bx ≫ b ≅ b ≫ Q)
    (β₁ : G₁ ≫ R₁ ≅ R₁ ≫ S₁) (β₂ : G₂ ≫ R₂ ≅ R₂ ≫ S₂) (β₃ : G₃ ≫ g ≅ g ≫ Q)
    (n : r ≫ b ≅ Bb ≫ g) (nₛ : G₀ ≫ Bb ≅ Bb ≫ G₃) (K : r ≅ σ ≫ R₁) (ν : bU ≫ R₂ ≅ R₁ ≫ b) (ρ' : R₂ ≅ a₃ ≫ g)
    (Sh : Bb ≅ σ ≫ bU ≫ a₃) (σₛ : G₀ ≫ σ ≅ σ ≫ G₁) (bI : G₁ ≫ bU ≅ bU ≫ G₂) (a₃ₛ : G₂ ≫ a₃ ≅ a₃ ≫ G₃)
    (cR : S₁ ≫ b ≅ b ≫ S₂) (TL : Q ≅ S₂)
    (hN : (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ n.hom ⊗≫ nₛ.hom ▷ g ⊗≫ Bb ◁ β₃.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ Q)) :
        G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ Q)) =
      𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ r ◁ bn.hom ⊗≫ n.hom ▷ Q ⊗≫ 𝟙 (Bb ≫ (g ≫ Q)))
    (hΞ : n.hom = K.hom ▷ b ⊗≫ σ ◁ ν.inv ⊗≫ (σ ≫ bU) ◁ ρ'.hom ⊗≫ Sh.inv ▷ g)
    (hS : nₛ.hom = G₀ ◁ Sh.hom ⊗≫ σₛ.hom ▷ (bU ≫ a₃) ⊗≫ σ ◁ (bI.hom ▷ a₃) ⊗≫ (σ ≫ bU) ◁ a₃ₛ.hom ⊗≫ Sh.inv ▷ G₃)
    (hcR : (𝟙 ((G₁ ≫ R₁) ≫ b) ⊗≫ G₁ ◁ ν.inv ⊗≫ bI.hom ▷ R₂ ⊗≫ bU ◁ β₂.hom ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂)) :
        (G₁ ≫ R₁) ≫ b ⟶ bU ≫ (R₂ ≫ S₂)) =
      β₁.hom ▷ b ⊗≫ R₁ ◁ cR.hom ⊗≫ ν.inv ▷ S₂ ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂)))
    (hTL : (𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ a₃ₛ.hom ▷ g ⊗≫ a₃ ◁ β₃.hom ⊗≫ (a₃ ≫ g) ◁ TL.hom ⊗≫ 𝟙 ((a₃ ≫ g) ≫ S₂) :
        G₂ ≫ R₂ ⟶ (a₃ ≫ g) ≫ S₂) =
      β₂.hom ≫ ρ'.hom ▷ S₂) :
    (r ◁ bn.hom ⊗≫ (r ≫ b) ◁ TL.hom ⊗≫ 𝟙 (r ≫ (b ≫ S₂)) : r ≫ (Bx ≫ b) ⟶ r ≫ (b ≫ S₂)) =
      𝟙 (r ≫ (Bx ≫ b)) ⊗≫ (β₀.inv ⊗≫ G₀ ◁ K.hom ⊗≫ σₛ.hom ▷ R₁ ⊗≫ σ ◁ β₁.hom ⊗≫ K.inv ▷ S₁) ▷ b ⊗≫ r ◁ cR.hom ⊗≫
        𝟙 (r ≫ (b ≫ S₂)) := by
  have key : ∀ X : r ≫ (Bx ≫ b) ⟶ r ≫ (b ≫ S₂),
      𝟙 (r ≫ (Bx ≫ b)) ⊗≫ β₀.inv ▷ b ⊗≫
          (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ X ⊗≫ n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) : G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ S₂)) ⊗≫
          n.inv ▷ S₂ ⊗≫ 𝟙 (r ≫ (b ≫ S₂)) = X := by
    intro X
    calc _ = 𝟙 (r ≫ (Bx ≫ b)) ⊗≫ (β₀.inv ≫ β₀.hom) ▷ b ⊗≫ X ⊗≫ (n.hom ≫ n.inv) ▷ S₂ ⊗≫ 𝟙 (r ≫ (b ≫ S₂)) := by
          bicategory
      _ = X := by
          rw [Iso.inv_hom_id, Iso.hom_inv_id]
          bicategory
  have hinner :
      (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ (r ◁ bn.hom ⊗≫ (r ≫ b) ◁ TL.hom ⊗≫ 𝟙 (r ≫ (b ≫ S₂)) :
            r ≫ (Bx ≫ b) ⟶ r ≫ (b ≫ S₂)) ⊗≫ n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) : G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ S₂)) =
        𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫
          (𝟙 (r ≫ (Bx ≫ b)) ⊗≫ (β₀.inv ⊗≫ G₀ ◁ K.hom ⊗≫ σₛ.hom ▷ R₁ ⊗≫ σ ◁ β₁.hom ⊗≫ K.inv ▷ S₁) ▷ b ⊗≫ r ◁ cR.hom ⊗≫
            𝟙 (r ≫ (b ≫ S₂)) : r ≫ (Bx ≫ b) ⟶ r ≫ (b ≫ S₂)) ⊗≫ n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
    calc _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ r ◁ bn.hom ⊗≫ ((r ≫ b) ◁ TL.hom ≫ n.hom ▷ S₂) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          bicategory
      _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ r ◁ bn.hom ⊗≫ (n.hom ▷ Q ≫ (Bb ≫ g) ◁ TL.hom) ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          rw [whisker_exchange]
      _ = (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ r ◁ bn.hom ⊗≫ n.hom ▷ Q ⊗≫ 𝟙 (Bb ≫ (g ≫ Q)) :
              G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ Q)) ⊗≫ (Bb ≫ g) ◁ TL.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          bicategory
      _ = (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ n.hom ⊗≫ nₛ.hom ▷ g ⊗≫ Bb ◁ β₃.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ Q)) :
              G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ Q)) ⊗≫ (Bb ≫ g) ◁ TL.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          rw [hN]
      _ = (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ n.hom ⊗≫ nₛ.hom ▷ g ⊗≫ Bb ◁ β₃.hom ⊗≫ (Bb ≫ g) ◁ TL.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) :
              G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ S₂)) := by
          bicategory
      _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫ K.inv ▷ (S₁ ≫ b) ⊗≫
            r ◁ cR.hom ⊗≫ n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) :=
          crossA_star β₁ β₂ β₃ n nₛ K ν ρ' Sh σₛ bI a₃ₛ cR TL hΞ hS hcR hTL
      _ = 𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ (β₀.hom ≫ β₀.inv) ▷ b ⊗≫ G₀ ◁ (K.hom ▷ b) ⊗≫ σₛ.hom ▷ (R₁ ≫ b) ⊗≫ σ ◁ (β₁.hom ▷ b) ⊗≫
            K.inv ▷ (S₁ ≫ b) ⊗≫ r ◁ cR.hom ⊗≫ n.hom ▷ S₂ ⊗≫ 𝟙 (Bb ≫ (g ≫ S₂)) := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = _ := by
          bicategory
  rw [← key (r ◁ bn.hom ⊗≫ (r ≫ b) ◁ TL.hom ⊗≫ 𝟙 (r ≫ (b ≫ S₂))), hinner, key]

end Cattrace
