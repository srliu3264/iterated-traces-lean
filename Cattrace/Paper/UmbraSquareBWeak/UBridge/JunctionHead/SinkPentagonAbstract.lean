import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The sink pentagon square, abstractly: a pentagon pair opened before and closed after a chain of cells behind it

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UF,
2026-12-02). One letter per 1-cell and per cell; the one fact of the monoidal bicategory that the application needs enters as a
hypothesis.

Letters: `π : p ≅ q₁ ≫ q₂ ≫ q₃ ≫ s` (the pentagon pair); `η : 𝟙 ≅ g ≫ s`, `ε : s ≫ g ≅ 𝟙`, the unit and the counit of an adjoint
equivalence between `g` and `s`, with the hypothesis `tri`, its triangle identity at `s` (`s ◁ η` followed by `ε ▷ s` is the identity
of `s`, up to the unitors); `υ : l ≅ r`; two cells `X₁ : s ≫ t ⟶ m ≫ l` and `X₂ : m ≫ l ⟶ y` behind `s`.

`sinkPentagon_abs π η ε υ X₁ X₂ tri` — the chain

`π ▷ t`, then `X₁`, `υ`, `υ⁻¹`, `X₂` behind `q₁ ≫ q₂ ≫ q₃`, then `ε⁻¹ ▷ y` behind `q₁ ≫ q₂ ≫ q₃` (it inserts `s ≫ g`), then `π⁻¹ ▷ (g ≫ y)`

from `p ≫ t` to `p ≫ g ≫ y` equals the chain

`η ▷ t` behind `p` (it inserts `g ≫ s`), then `X₁` and `X₂` behind `p ≫ g`.

**Proof.** A `calc` of nine steps on the composite `X = X₁ ≫ X₂`: `υ ≫ υ⁻¹ = 𝟙`; the interchange of `ε⁻¹` with `X` (`whisker_exchange`);
the triangle identity `tri`, solved for `s ◁ η`; the interchange of `π` with the cell `η ▷ t` followed by `g ◁ X`; `π ≫ π⁻¹ = 𝟙`. The
tactic `bicategory` proves the re-bracketings.

**The application.** `sinkPentagonSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagon`), the sink pentagon
square of the junction of two raw upper events with sinks `e_S`, `e_R`. There, with `V = S ⊗ S'`, `a`, `a•` the associator and its
adjoint inverse and `L`, `R` the unitors: `π = pentagonInvPairMirror S S' R R'`, so `p = a•_{S,S',R} ⊗ U_{R'}`, `q₁ = a_{S,S'⊗R,R'}`,
`q₂ = U_S ⊗ a_{S',R,R'}`, `q₃ = a•_{S,S',R⊗R'}`, `s = a•_{V,R,R'}`; `g = a_{V,R,R'}` with `η = assocUnit V R R'`, `ε = assocCounit V R R'`
and `tri` the landed `assocUnit_assocCounit_right V R R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`);
`υ = unitorsAgreeIso`, from `l = L_I` to `r = R_I`; `m = e_S ⊗ e_R`; `X₁` the four cells that carry the two sinks behind `a•_{V,R,R'}`
into `(e_S ⊗ e_R) ⊙ L_I`; `X₂` the two cells that carry them past the block crossing `b_{V,R⊗R'}`.

**Source.** No document states it; it is the bookkeeping of the sink pentagon square, separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SinkPentagonAbstract

theorem sinkPentagon_abs {C : Type u} [Bicategory.{w, v} C] {a b c d x c₁ c₂ : C}
    {p : a ⟶ b} {q₁ : a ⟶ c₁} {q₂ : c₁ ⟶ c₂} {q₃ : c₂ ⟶ c} {s : c ⟶ b} {g : b ⟶ c} {t : b ⟶ d} {y : c ⟶ d}
    {m : c ⟶ x} {l r : x ⟶ d}
    (π : p ≅ q₁ ≫ q₂ ≫ q₃ ≫ s) (η : 𝟙 b ≅ g ≫ s) (ε : s ≫ g ≅ 𝟙 c) (υ : l ≅ r)
    (X₁ : s ≫ t ⟶ m ≫ l) (X₂ : m ≫ l ⟶ y)
    (tri : s ◁ η.hom ≫ (α_ s g s).inv ≫ ε.hom ▷ s = (ρ_ s).hom ≫ (λ_ s).inv) :
    𝟙 (p ≫ t) ⊗≫ π.hom ▷ t ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ X₁ ⊗≫ (q₁ ≫ q₂ ≫ q₃ ≫ m) ◁ υ.hom ⊗≫ (q₁ ≫ q₂ ≫ q₃ ≫ m) ◁ υ.inv ⊗≫
        (q₁ ≫ q₂ ≫ q₃) ◁ X₂ ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.inv ▷ y) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) =
      𝟙 (p ≫ t) ⊗≫ p ◁ (η.hom ▷ t) ⊗≫ p ◁ (g ◁ X₁) ⊗≫ p ◁ (g ◁ X₂) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
  have tri' : s ◁ η.hom = ((ρ_ s).hom ≫ (λ_ s).inv) ≫ ε.inv ▷ s ≫ (α_ s g s).hom := by
    rw [← tri]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨X, hX⟩ : ∃ X : s ≫ t ⟶ y, X = X₁ ≫ X₂ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝟙 b ≫ t ⟶ g ≫ y, θ = η.hom ▷ t ≫ (α_ g s t).hom ≫ g ◁ X := ⟨_, rfl⟩
  calc _ = 𝟙 (p ≫ t) ⊗≫ π.hom ▷ t ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ X₁ ⊗≫ (q₁ ≫ q₂ ≫ q₃ ≫ m) ◁ (υ.hom ≫ υ.inv) ⊗≫
          (q₁ ≫ q₂ ≫ q₃) ◁ X₂ ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.inv ▷ y) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        bicategory
    _ = 𝟙 (p ≫ t) ⊗≫ π.hom ▷ t ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (𝟙 c ◁ X ≫ ε.inv ▷ y) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        rw [Iso.hom_inv_id, hX]
        bicategory
    _ = 𝟙 (p ≫ t) ⊗≫ π.hom ▷ t ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.inv ▷ (s ≫ t) ≫ (s ≫ g) ◁ X) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫
          𝟙 (p ≫ g ≫ y) := by
        rw [whisker_exchange ε.inv X]
    _ = 𝟙 (p ≫ t) ⊗≫ π.hom ▷ t ⊗≫
          (q₁ ≫ q₂ ≫ q₃) ◁ ((((ρ_ s).hom ≫ (λ_ s).inv) ≫ ε.inv ▷ s ≫ (α_ s g s).hom) ▷ t) ⊗≫
          (q₁ ≫ q₂ ≫ q₃ ≫ s) ◁ (g ◁ X) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        bicategory
    _ = 𝟙 (p ≫ t) ⊗≫ π.hom ▷ t ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ ((s ◁ η.hom) ▷ t) ⊗≫
          (q₁ ≫ q₂ ≫ q₃ ≫ s) ◁ (g ◁ X) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        rw [← tri']
    _ = 𝟙 (p ≫ t) ⊗≫ (π.hom ▷ (𝟙 b ≫ t) ≫ (q₁ ≫ q₂ ≫ q₃ ≫ s) ◁ θ) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        rw [hθ]
        bicategory
    _ = 𝟙 (p ≫ t) ⊗≫ (p ◁ θ ≫ π.hom ▷ (g ≫ y)) ⊗≫ π.inv ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        rw [← whisker_exchange π.hom θ]
    _ = 𝟙 (p ≫ t) ⊗≫ p ◁ θ ⊗≫ (π.hom ≫ π.inv) ▷ (g ≫ y) ⊗≫ 𝟙 (p ≫ g ≫ y) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id, hθ, hX]
        bicategory

end Cattrace.SinkPentagonAbstract
