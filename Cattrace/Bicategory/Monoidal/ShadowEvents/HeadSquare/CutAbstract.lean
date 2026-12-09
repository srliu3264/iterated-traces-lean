import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The two side squares of the head square from their block squares, as pastings in any bicategory

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02), over an ARBITRARY bicategory, with Mathlib only. The
1-cells are letters, one letter per word of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame` and
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`; the 2-cells are arbitrary 2-cells between the words; the hypotheses are
the block squares of the head square. Every cell below stands whiskered at its place in the word `c ⊙ b ⊙ X' ⊙ e`.

* `leftSide_abs` — from three hypotheses, `hA` (the transport square: `LAc ; μ = n1 ; m1`), `hB` (the square of the source cells:
  `LBc = μ ; sc ; σ`, with `σ` an isomorphism) and `hC` (the absorption square: `ρ = σ⁻¹ ; ab ; sp`): the chain
  `LAc ; LBc ; τ2 ; ν ; hex ; Bf ; ρ ; nbh` equals the chain `n1 ; τ2 ; ν ; m1 ; sc ; hex ; ab ; Bf ; sp ; nbh`.
  Three rewritings by the interchange law `whisker_exchange` and one cancellation (`σ ; σ⁻¹`).
* `rightSide_abs` — from two hypotheses, `hRA` (the zigzag square: `ζb ; bc = bx ; τ2 ; l1 ; θ`, with `θ` an isomorphism) and `hRB`
  (the square of the lower source cells: `RBc = βM ; θ⁻¹ ; scL ; fin ; Bf ; sp ; nbh`): the chain `ζb ; ν ; bc ; RBc` equals the chain
  `bx ; βM ; τ2 ; ν ; l1 ; scL ; fin ; Bf ; sp ; nbh`. Three rewritings by `whisker_exchange` and one cancellation (`θ ; θ⁻¹`).

**Use.** `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut` applies the two theorems to the cells of the head square, in
`kappaHeadLeftSide_of_blocks` and `kappaHeadRightSide_of_blocks`; the dictionary of the letters is the list of the arguments of the
two applications there.

**The class.** Any bicategory; no monoidal structure.

**Proof.** A `calc` chain of whiskered pastings for each theorem; a step is a rewriting by a hypothesis, by `whisker_exchange` or by
the cancellation of an isomorphism with its inverse, followed by the tactic `bicategory`.

**Source.** No document states them; they are the abstract forms of two pastings of this formalization.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.KappaHeadCutAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The left side square, abstractly.** -/
theorem leftSide_abs {o p q₀ q z p' r r₂ s t t₂ s' u₁ : C}
    {c : o ⟶ p} {b : p ⟶ q₀} {X' : q₀ ⟶ q} {e ee : q ⟶ z} {M' : p ⟶ p'} {PB : p' ⟶ r₂} {F'' : p' ⟶ r} {b' : r ⟶ r₂}
    {T : r₂ ⟶ q}
    {F : p ⟶ r} {H0 Hn : o ⟶ s} {a : s ⟶ r} {D1 : r₂ ⟶ t} {D2 : t ⟶ t₂} {G3 : t₂ ⟶ q} {β : s ⟶ s'} {E : s' ⟶ t}
    {pb : s' ⟶ u₁} {ai : u₁ ⟶ t₂} {H' Hn' : o ⟶ s'} {Hh : o ⟶ u₁}
    (LAc : b ≫ X' ⟶ F ≫ b' ≫ T) (n1 : b ≫ X' ⟶ M' ≫ PB ≫ T) (m1 : PB ⟶ F'' ≫ b') (μ : F ⟶ M' ≫ F'')
    (LBc : c ≫ F ⟶ H0 ≫ a) (sc : (c ≫ M') ≫ F'' ⟶ Hn ≫ a) (σ : Hn ≅ H0)
    (τ2 : T ⟶ D1 ≫ D2 ≫ G3) (ν : e ⟶ ee) (hex : a ≫ b' ≫ D1 ⟶ β ≫ E) (Bf : E ≫ D2 ⟶ pb ≫ ai)
    (ρ : H0 ≫ β ⟶ H') (ab : Hn ≫ β ⟶ Hn') (sp : Hn' ⟶ H') (nbh : H' ≫ pb ⟶ Hh)
    (hA : LAc ⊗≫ μ ▷ (b' ≫ T) ⊗≫ 𝟙 (M' ≫ F'' ≫ b' ≫ T) = n1 ⊗≫ M' ◁ m1 ▷ T ⊗≫ 𝟙 (M' ≫ F'' ≫ b' ≫ T))
    (hB : LBc = 𝟙 _ ⊗≫ c ◁ μ ⊗≫ sc ⊗≫ σ.hom ▷ a ⊗≫ 𝟙 (H0 ≫ a))
    (hC : ρ = 𝟙 _ ⊗≫ σ.inv ▷ β ⊗≫ ab ⊗≫ sp) :
    𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ LAc ▷ e ⊗≫ LBc ▷ (b' ≫ T ≫ e) ⊗≫ (H0 ≫ a ≫ b') ◁ τ2 ▷ e ⊗≫
        (H0 ≫ a ≫ b' ≫ D1 ≫ D2 ≫ G3) ◁ ν ⊗≫ H0 ◁ hex ▷ (D2 ≫ G3 ≫ ee) ⊗≫ (H0 ≫ β) ◁ Bf ▷ (G3 ≫ ee) ⊗≫
        ρ ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 (Hh ≫ ai ≫ G3 ≫ ee) =
      𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ n1 ▷ e ⊗≫ (c ≫ M' ≫ PB) ◁ τ2 ▷ e ⊗≫ (c ≫ M' ≫ PB ≫ D1 ≫ D2 ≫ G3) ◁ ν ⊗≫
        (c ≫ M') ◁ m1 ▷ (D1 ≫ D2 ≫ G3 ≫ ee) ⊗≫ sc ▷ (b' ≫ D1 ≫ D2 ≫ G3 ≫ ee) ⊗≫ Hn ◁ hex ▷ (D2 ≫ G3 ≫ ee) ⊗≫
        ab ▷ (E ≫ D2 ≫ G3 ≫ ee) ⊗≫ Hn' ◁ Bf ▷ (G3 ≫ ee) ⊗≫ sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫
        𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
  obtain ⟨Tn, hTn⟩ : ∃ Tn : T ≫ e ⟶ D1 ≫ D2 ≫ G3 ≫ ee,
      Tn = 𝟙 _ ⊗≫ τ2 ▷ e ⊗≫ (D1 ≫ D2 ≫ G3) ◁ ν ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Mid, hMid⟩ : ∃ Mid : a ≫ b' ≫ T ≫ e ⟶ β ≫ pb ≫ ai ≫ G3 ≫ ee,
      Mid = 𝟙 _ ⊗≫ (a ≫ b') ◁ Tn ⊗≫ hex ▷ (D2 ≫ G3 ≫ ee) ⊗≫ β ◁ Bf ▷ (G3 ≫ ee) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : c ≫ M' ≫ PB ⟶ Hn ≫ a ≫ b', V = 𝟙 _ ⊗≫ (c ≫ M') ◁ m1 ⊗≫ sc ▷ b' ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Bg, hBg⟩ : ∃ Bg : E ≫ D2 ≫ G3 ≫ ee ⟶ pb ≫ ai ≫ G3 ≫ ee, Bg = 𝟙 _ ⊗≫ Bf ▷ (G3 ≫ ee) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  calc _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ (LAc ⊗≫ μ ▷ (b' ≫ T) ⊗≫ 𝟙 (M' ≫ F'' ≫ b' ≫ T)) ▷ e ⊗≫ sc ▷ (b' ≫ T ≫ e) ⊗≫
          (σ.hom ▷ (a ≫ b' ≫ T ≫ e) ≫ H0 ◁ Mid) ⊗≫ σ.inv ▷ (β ≫ pb ≫ ai ≫ G3 ≫ ee) ⊗≫ ab ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫
          sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        rw [hB, hC, hMid, hTn]
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ (n1 ⊗≫ M' ◁ m1 ▷ T ⊗≫ 𝟙 (M' ≫ F'' ≫ b' ≫ T)) ▷ e ⊗≫ sc ▷ (b' ≫ T ≫ e) ⊗≫
          (Hn ◁ Mid ≫ σ.hom ▷ (β ≫ pb ≫ ai ≫ G3 ≫ ee)) ⊗≫ σ.inv ▷ (β ≫ pb ≫ ai ≫ G3 ≫ ee) ⊗≫ ab ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫
          sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        rw [hA, ← whisker_exchange]
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ (n1 ⊗≫ M' ◁ m1 ▷ T ⊗≫ 𝟙 (M' ≫ F'' ≫ b' ≫ T)) ▷ e ⊗≫ sc ▷ (b' ≫ T ≫ e) ⊗≫
          Hn ◁ Mid ⊗≫ (σ.hom ≫ σ.inv) ▷ (β ≫ pb ≫ ai ≫ G3 ≫ ee) ⊗≫ ab ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫
          sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ n1 ▷ e ⊗≫ (V ▷ (T ≫ e) ≫ (Hn ≫ a ≫ b') ◁ Tn) ⊗≫ Hn ◁ hex ▷ (D2 ≫ G3 ≫ ee) ⊗≫
          ((Hn ≫ β) ◁ Bg ≫ ab ▷ (pb ≫ ai ≫ G3 ≫ ee)) ⊗≫
          sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        rw [σ.hom_inv_id, hMid, hV, hBg]
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ n1 ▷ e ⊗≫ ((c ≫ M' ≫ PB) ◁ Tn ≫ V ▷ (D1 ≫ D2 ≫ G3 ≫ ee)) ⊗≫
          Hn ◁ hex ▷ (D2 ≫ G3 ≫ ee) ⊗≫ (ab ▷ (E ≫ D2 ≫ G3 ≫ ee) ≫ Hn' ◁ Bg) ⊗≫
          sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        rw [← whisker_exchange V Tn, whisker_exchange ab Bg]
    _ = _ := by
        rw [hTn, hV, hBg]
        bicategory

/-- **The right side square, abstractly.** -/
theorem rightSide_abs {o p q₀ q z q₁ p' r₂ t t₂ sL s' u₁ : C}
    {c : o ⟶ p} {b : p ⟶ q₀} {X' : q₀ ⟶ q} {e ee : q ⟶ z} {M1 : q₀ ⟶ q₁} {J1 : q₁ ⟶ t₂} {G3 : t₂ ⟶ q}
    {PB0 : q₁ ⟶ r₂} {T : r₂ ⟶ q} {D1 : r₂ ⟶ t} {D2 : t ⟶ t₂} {M' : p ⟶ p'} {b'' : p' ⟶ q₁} {J0 : q₁ ⟶ t}
    {HL : o ⟶ sL} {aZ : sL ⟶ t} {Hn' : o ⟶ s'} {E1 : s' ⟶ sL} {pb : s' ⟶ u₁} {ai : u₁ ⟶ t₂} {H' : o ⟶ s'} {Hh : o ⟶ u₁}
    {Xh : q₀ ⟶ q} (ζb : X' ⟶ Xh) (bc : Xh ⟶ M1 ≫ J1 ≫ G3)
    (bx : X' ⟶ M1 ≫ PB0 ≫ T) (τ2 : T ⟶ D1 ≫ D2 ≫ G3) (ν : e ⟶ ee)
    (l1 : PB0 ≫ D1 ⟶ J0) (θ : J0 ≫ D2 ≅ J1) (βM : b ≫ M1 ⟶ M' ≫ b'')
    (RBc : c ≫ b ≫ M1 ≫ J1 ⟶ Hh ≫ ai) (scL : (c ≫ M' ≫ b'') ≫ J0 ⟶ HL ≫ aZ) (fin : HL ⟶ Hn' ≫ E1)
    (Bf : (E1 ≫ aZ) ≫ D2 ⟶ pb ≫ ai) (sp : Hn' ⟶ H') (nbh : H' ≫ pb ⟶ Hh)
    (hRA : ζb ≫ bc = bx ⊗≫ (M1 ≫ PB0) ◁ τ2 ⊗≫ M1 ◁ l1 ▷ (D2 ≫ G3) ⊗≫ M1 ◁ θ.hom ▷ G3 ⊗≫ 𝟙 (M1 ≫ J1 ≫ G3))
    (hRB : RBc = 𝟙 _ ⊗≫ c ◁ βM ▷ J1 ⊗≫ (c ≫ M' ≫ b'') ◁ θ.inv ⊗≫ scL ▷ D2 ⊗≫ fin ▷ (aZ ≫ D2) ⊗≫ Hn' ◁ Bf ⊗≫
      sp ▷ (pb ≫ ai) ⊗≫ nbh ▷ ai ⊗≫ 𝟙 (Hh ≫ ai)) :
    𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ ζb ▷ e ⊗≫ (c ≫ b ≫ Xh) ◁ ν ⊗≫ (c ≫ b) ◁ bc ▷ ee ⊗≫ RBc ▷ (G3 ≫ ee) ⊗≫
        𝟙 (Hh ≫ ai ≫ G3 ≫ ee) =
      𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ bx ▷ e ⊗≫ c ◁ βM ▷ (PB0 ≫ T ≫ e) ⊗≫ (c ≫ M' ≫ b'' ≫ PB0) ◁ τ2 ▷ e ⊗≫
        (c ≫ M' ≫ b'' ≫ PB0 ≫ D1 ≫ D2 ≫ G3) ◁ ν ⊗≫ (c ≫ M' ≫ b'') ◁ l1 ▷ (D2 ≫ G3 ≫ ee) ⊗≫ scL ▷ (D2 ≫ G3 ≫ ee) ⊗≫
        fin ▷ (aZ ≫ D2 ≫ G3 ≫ ee) ⊗≫ Hn' ◁ Bf ▷ (G3 ≫ ee) ⊗≫ sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫
        𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
  obtain ⟨Kb, hKb⟩ : ∃ Kb : PB0 ≫ D1 ≫ D2 ≫ G3 ⟶ J1 ≫ G3,
      Kb = 𝟙 _ ⊗≫ l1 ▷ (D2 ≫ G3) ⊗≫ θ.hom ▷ G3 ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Kn, hKn⟩ : ∃ Kn : PB0 ≫ T ≫ e ⟶ J1 ≫ G3 ≫ ee,
      Kn = 𝟙 _ ⊗≫ PB0 ◁ τ2 ▷ e ⊗≫ (PB0 ≫ D1 ≫ D2 ≫ G3) ◁ ν ⊗≫ Kb ▷ ee ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Rst, hRst⟩ : ∃ Rst : (c ≫ M' ≫ b'') ≫ J0 ≫ D2 ≫ G3 ≫ ee ⟶ Hh ≫ ai ≫ G3 ≫ ee,
      Rst = 𝟙 _ ⊗≫ scL ▷ (D2 ≫ G3 ≫ ee) ⊗≫ fin ▷ (aZ ≫ D2 ≫ G3 ≫ ee) ⊗≫ Hn' ◁ Bf ▷ (G3 ≫ ee) ⊗≫
        sp ▷ (pb ≫ ai ≫ G3 ≫ ee) ⊗≫ nbh ▷ (ai ≫ G3 ≫ ee) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  calc _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ ζb ▷ e ⊗≫ (c ≫ b) ◁ (Xh ◁ ν ≫ bc ▷ ee) ⊗≫ RBc ▷ (G3 ≫ ee) ⊗≫
          𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ ζb ▷ e ⊗≫ (c ≫ b) ◁ (bc ▷ e ≫ (M1 ≫ J1 ≫ G3) ◁ ν) ⊗≫ RBc ▷ (G3 ≫ ee) ⊗≫
          𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        rw [whisker_exchange]
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ (ζb ≫ bc) ▷ e ⊗≫ (c ≫ b ≫ M1 ≫ J1 ≫ G3) ◁ ν ⊗≫ RBc ▷ (G3 ≫ ee) ⊗≫
          𝟙 (Hh ≫ ai ≫ G3 ≫ ee) := by
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ bx ▷ e ⊗≫ (c ≫ b ≫ M1 ≫ PB0) ◁ τ2 ▷ e ⊗≫
          (c ≫ b ≫ M1) ◁ (Kb ▷ e ≫ (J1 ≫ G3) ◁ ν) ⊗≫ c ◁ βM ▷ (J1 ≫ G3 ≫ ee) ⊗≫
          (c ≫ M' ≫ b'') ◁ θ.inv ▷ (G3 ≫ ee) ⊗≫ Rst := by
        rw [hRA, hRB, hKb, hRst]
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ bx ▷ e ⊗≫ (c ≫ b ≫ M1 ≫ PB0) ◁ τ2 ▷ e ⊗≫
          (c ≫ b ≫ M1) ◁ ((PB0 ≫ D1 ≫ D2 ≫ G3) ◁ ν ≫ Kb ▷ ee) ⊗≫ c ◁ βM ▷ (J1 ≫ G3 ≫ ee) ⊗≫
          (c ≫ M' ≫ b'') ◁ θ.inv ▷ (G3 ≫ ee) ⊗≫ Rst := by
        rw [← whisker_exchange]
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ bx ▷ e ⊗≫ c ◁ ((b ≫ M1) ◁ Kn ≫ βM ▷ (J1 ≫ G3 ≫ ee)) ⊗≫
          (c ≫ M' ≫ b'') ◁ θ.inv ▷ (G3 ≫ ee) ⊗≫ Rst := by
        rw [hKn]
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ bx ▷ e ⊗≫ c ◁ (βM ▷ (PB0 ≫ T ≫ e) ≫ (M' ≫ b'') ◁ Kn) ⊗≫
          (c ≫ M' ≫ b'') ◁ θ.inv ▷ (G3 ≫ ee) ⊗≫ Rst := by
        rw [whisker_exchange]
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ (c ≫ b) ◁ bx ▷ e ⊗≫ c ◁ βM ▷ (PB0 ≫ T ≫ e) ⊗≫ (c ≫ M' ≫ b'' ≫ PB0) ◁ τ2 ▷ e ⊗≫
          (c ≫ M' ≫ b'' ≫ PB0 ≫ D1 ≫ D2 ≫ G3) ◁ ν ⊗≫ (c ≫ M' ≫ b'') ◁ l1 ▷ (D2 ≫ G3 ≫ ee) ⊗≫
          (c ≫ M' ≫ b'') ◁ (θ.hom ≫ θ.inv) ▷ (G3 ≫ ee) ⊗≫ Rst := by
        rw [hKn, hKb]
        bicategory
    _ = _ := by
        rw [θ.hom_inv_id, hRst]
        bicategory

end Cattrace.KappaHeadCutAbstract
