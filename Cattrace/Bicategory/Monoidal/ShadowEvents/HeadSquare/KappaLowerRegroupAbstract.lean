import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The regrouping of an opening of thirteen cells, as a pasting in any bicategory

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02), over an ARBITRARY bicategory, with Mathlib only. The
regrouping — marked (R0) in the declaration docstring — is the proposition `ShadowEvents.KappaLowerRegroup` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`.

`lowerRegroup_abs` (namespace `Cattrace.KappaHeadRegroupAbstract`). One letter `k1`, …, `k13` per cell of the lower opening, each a
2-cell between its own local words; `c` is the source, `X` the box, `be` the word behind the box. The theorem says: the chain

`k1 ; k2 ; k3 ; k4 ; k5 ; k6 ; k7 ; k8 ; k9 ; k10 ; k11 ; k12 ; k13`,

each cell whiskered at its place — the order of the opening — equals the chain

`k1 ; k9 ; k10 ; k11 ; k2 ; k3 ; k4 ; k5 ; k6 ; k7 ; k8 ; k12 ; k13`,

the box cells first and the source cells after them. The block `k9 ; k10 ; k11` acts on the last factors `g4`, …, `g7` of the box
word, the block `k2 ; … ; k8` on the source `c` and the first factors `g1`, `g2`, `g3`: the two blocks are disjoint.

**Use.** `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.KappaLowerRegroup` applies it to the cells of the lower opening, and
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.LeftRegroup` to the cells of the mirror opening, which has the same shape.

**The class.** Any bicategory; no monoidal structure.

**Proof.** The two blocks are named as single 2-cells; one rewriting by the interchange law `whisker_exchange`; the tactic
`bicategory`.

**Source.** No document states it; it is the abstract form of a pasting of this formalization.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.KappaHeadRegroupAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **(R0), abstractly.** -/
theorem lowerRegroup_abs {o p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ z q₂ q₃ q₄ q₅ q₆ p₅' p₄' p₃' i₁ j₂ : C}
    {c : o ⟶ p₀} {X : p₀ ⟶ p₇} {be : p₇ ⟶ z}
    {g1 : p₀ ⟶ p₁} {g2 : p₁ ⟶ p₂} {g3 : p₂ ⟶ p₃} {g4 : p₃ ⟶ p₄} {g5 : p₄ ⟶ p₅} {g6 : p₅ ⟶ p₆} {g7 : p₆ ⟶ p₇}
    {h6 : p₅ ⟶ p₅'} {s3 : p₅' ⟶ p₇} {h5 : p₄ ⟶ p₄'} {s2 : p₄' ⟶ p₅'} {g8 : p₃ ⟶ p₃'} {s1 : p₃' ⟶ p₄'}
    {l2 : p₀ ⟶ q₂} {m2 : q₂ ⟶ p₂} {c3 : q₂ ⟶ q₃} {m3 : q₃ ⟶ p₃} {l4 : p₀ ⟶ q₄} {a4 : q₄ ⟶ q₂}
    {l5 : o ⟶ i₁} {c5 : i₁ ⟶ q₄} {c6 : q₄ ⟶ q₅} {a6 : q₅ ⟶ q₃} {cc : i₁ ⟶ q₅} {m8 : q₅ ⟶ q₆} {a8 : q₆ ⟶ p₃}
    {n12 : q₆ ⟶ j₂} {ai : j₂ ⟶ p₃'} {bx : q₅ ⟶ j₂}
    (k1 : X ⟶ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7)
    (k2 : g1 ≫ g2 ⟶ l2 ≫ m2) (k3 : m2 ≫ g3 ⟶ c3 ≫ m3) (k4 : l2 ⟶ l4 ≫ a4) (k5 : c ≫ l4 ⟶ l5 ≫ c5)
    (k6 : a4 ≫ c3 ⟶ c6 ≫ a6) (k7 : c5 ≫ c6 ⟶ cc) (k8 : a6 ≫ m3 ⟶ m8 ≫ a8)
    (k9 : g6 ≫ g7 ⟶ h6 ≫ s3) (k10 : g5 ≫ h6 ⟶ h5 ≫ s2) (k11 : g4 ≫ h5 ⟶ g8 ≫ s1)
    (k12 : a8 ≫ g8 ⟶ n12 ≫ ai) (k13 : m8 ≫ n12 ⟶ bx) :
    𝟙 (c ≫ X ≫ be) ⊗≫ c ◁ k1 ▷ be ⊗≫
        c ◁ k2 ▷ (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫ (c ≫ l2) ◁ k3 ▷ (g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫
        c ◁ k4 ▷ (c3 ≫ m3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫ k5 ▷ (a4 ≫ c3 ≫ m3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫
        (l5 ≫ c5) ◁ k6 ▷ (m3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫ l5 ◁ k7 ▷ (a6 ≫ m3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫
        (l5 ≫ cc) ◁ k8 ▷ (g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ⊗≫
        (l5 ≫ cc ≫ m8 ≫ a8 ≫ g4 ≫ g5) ◁ k9 ▷ be ⊗≫ (l5 ≫ cc ≫ m8 ≫ a8 ≫ g4) ◁ k10 ▷ (s3 ≫ be) ⊗≫
        (l5 ≫ cc ≫ m8 ≫ a8) ◁ k11 ▷ (s2 ≫ s3 ≫ be) ⊗≫
        (l5 ≫ cc ≫ m8) ◁ k12 ▷ (s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ (l5 ≫ cc) ◁ k13 ▷ (ai ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
        𝟙 (l5 ≫ cc ≫ bx ≫ ai ≫ s1 ≫ s2 ≫ s3 ≫ be) =
      𝟙 (c ≫ X ≫ be) ⊗≫ c ◁ k1 ▷ be ⊗≫
        (c ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5) ◁ k9 ▷ be ⊗≫ (c ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ k10 ▷ (s3 ≫ be) ⊗≫
        (c ≫ g1 ≫ g2 ≫ g3) ◁ k11 ▷ (s2 ≫ s3 ≫ be) ⊗≫
        c ◁ k2 ▷ (g3 ≫ g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ (c ≫ l2) ◁ k3 ▷ (g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
        c ◁ k4 ▷ (c3 ≫ m3 ≫ g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ k5 ▷ (a4 ≫ c3 ≫ m3 ≫ g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
        (l5 ≫ c5) ◁ k6 ▷ (m3 ≫ g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ l5 ◁ k7 ▷ (a6 ≫ m3 ≫ g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
        (l5 ≫ cc) ◁ k8 ▷ (g8 ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
        (l5 ≫ cc ≫ m8) ◁ k12 ▷ (s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ (l5 ≫ cc) ◁ k13 ▷ (ai ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
        𝟙 (l5 ≫ cc ≫ bx ≫ ai ≫ s1 ≫ s2 ≫ s3 ≫ be) := by
  obtain ⟨K28, hK28⟩ : ∃ K28 : c ≫ g1 ≫ g2 ≫ g3 ⟶ l5 ≫ cc ≫ m8 ≫ a8,
      K28 = 𝟙 _ ⊗≫ c ◁ k2 ▷ g3 ⊗≫ (c ≫ l2) ◁ k3 ⊗≫ c ◁ k4 ▷ (c3 ≫ m3) ⊗≫ k5 ▷ (a4 ≫ c3 ≫ m3) ⊗≫
        (l5 ≫ c5) ◁ k6 ▷ m3 ⊗≫ l5 ◁ k7 ▷ (a6 ≫ m3) ⊗≫ (l5 ≫ cc) ◁ k8 ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨K911, hK911⟩ : ∃ K911 : g4 ≫ g5 ≫ g6 ≫ g7 ≫ be ⟶ g8 ≫ s1 ≫ s2 ≫ s3 ≫ be,
      K911 = 𝟙 _ ⊗≫ (g4 ≫ g5) ◁ k9 ▷ be ⊗≫ g4 ◁ k10 ▷ (s3 ≫ be) ⊗≫ k11 ▷ (s2 ≫ s3 ≫ be) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  calc _ = 𝟙 (c ≫ X ≫ be) ⊗≫ c ◁ k1 ▷ be ⊗≫
          (K28 ▷ (g4 ≫ g5 ≫ g6 ≫ g7 ≫ be) ≫ (l5 ≫ cc ≫ m8 ≫ a8) ◁ K911) ⊗≫
          (l5 ≫ cc ≫ m8) ◁ k12 ▷ (s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ (l5 ≫ cc) ◁ k13 ▷ (ai ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
          𝟙 (l5 ≫ cc ≫ bx ≫ ai ≫ s1 ≫ s2 ≫ s3 ≫ be) := by
        rw [hK28, hK911]
        bicategory
    _ = 𝟙 (c ≫ X ≫ be) ⊗≫ c ◁ k1 ▷ be ⊗≫
          ((c ≫ g1 ≫ g2 ≫ g3) ◁ K911 ≫ K28 ▷ (g8 ≫ s1 ≫ s2 ≫ s3 ≫ be)) ⊗≫
          (l5 ≫ cc ≫ m8) ◁ k12 ▷ (s1 ≫ s2 ≫ s3 ≫ be) ⊗≫ (l5 ≫ cc) ◁ k13 ▷ (ai ≫ s1 ≫ s2 ≫ s3 ≫ be) ⊗≫
          𝟙 (l5 ≫ cc ≫ bx ≫ ai ≫ s1 ≫ s2 ≫ s3 ≫ be) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hK28, hK911]
        bicategory

end Cattrace.KappaHeadRegroupAbstract
