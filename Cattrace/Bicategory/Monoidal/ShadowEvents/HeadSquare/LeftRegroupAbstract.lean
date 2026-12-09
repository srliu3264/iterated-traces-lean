import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# One interchange of the regrouping of the left side of the head square, as a pasting in any bicategory

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02), over an ARBITRARY bicategory, with Mathlib only. The
regrouping of the left side — marked (L0) in the declaration docstring — is the proposition `ShadowEventsUpper.HeadLeftRegroup` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`; its proof uses two interchanges, and this is the second.

`leftRegroup_exch_abs` (namespace `Cattrace.KappaHeadRegroupAbstract`). The letters: a word `c ⊙ b ⊙ X' ⊙ e` and three 2-cells,
`LA0 : b ⊙ X' ⟶ F ⊙ t ⊙ b₀`, `LBc : c ⊙ F ⟶ H0 ⊙ a` and `k14 : t ⊙ b₀ ⟶ b' ⊙ T`. The theorem says: after `LA0`, the cells `LBc` and `k14`
commute,

`LA0 ; LBc ; k14 = LA0 ; k14 ; LBc`,

each cell whiskered at its place: `LBc` acts on `c ⊙ F` and `k14` on `t ⊙ b₀`, which are disjoint.

In the application (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.LeftRegroup`) `LA0` is the transport chain before its
last cell, `headTransportChain₀`; `LBc` is the chain of the source cells of the mirror opening, `headSourceChain`; `k14` is the last
cell `k14Mirror` of the transport chain, on the sink half of the box and the crossing behind it.

**The class.** Any bicategory; no monoidal structure.

**Proof.** One rewriting by the interchange law `whisker_exchange`; the tactic `bicategory`.

**Source.** No document states it; it is the abstract form of a pasting of this formalization.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.KappaHeadRegroupAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The second interchange of (L0), abstractly.** -/
theorem leftRegroup_exch_abs {o p q₀ q z r r₁ r₂ s : C} {c : o ⟶ p} {b : p ⟶ q₀} {X' : q₀ ⟶ q} {e : q ⟶ z}
    {F : p ⟶ r} {t : r ⟶ r₁} {b₀ : r₁ ⟶ q} {b' : r ⟶ r₂} {T : r₂ ⟶ q} {H0 : o ⟶ s} {a : s ⟶ r}
    (LA0 : b ≫ X' ⟶ F ≫ t ≫ b₀) (LBc : c ≫ F ⟶ H0 ≫ a) (k14 : t ≫ b₀ ⟶ b' ≫ T) :
    𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ LA0 ▷ e ⊗≫ LBc ▷ (t ≫ b₀ ≫ e) ⊗≫ (H0 ≫ a) ◁ k14 ▷ e ⊗≫ 𝟙 (H0 ≫ a ≫ b' ≫ T ≫ e) =
      𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ LA0 ▷ e ⊗≫ (c ≫ F) ◁ k14 ▷ e ⊗≫ LBc ▷ (b' ≫ T ≫ e) ⊗≫
        𝟙 (H0 ≫ a ≫ b' ≫ T ≫ e) := by
  obtain ⟨K, hK⟩ : ∃ K : t ≫ b₀ ≫ e ⟶ b' ≫ T ≫ e, K = 𝟙 _ ⊗≫ k14 ▷ e ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  calc _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ LA0 ▷ e ⊗≫ (LBc ▷ (t ≫ b₀ ≫ e) ≫ (H0 ≫ a) ◁ K) ⊗≫
          𝟙 (H0 ≫ a ≫ b' ≫ T ≫ e) := by
        rw [hK]
        bicategory
    _ = 𝟙 (c ≫ b ≫ X' ≫ e) ⊗≫ c ◁ LA0 ▷ e ⊗≫ ((c ≫ F) ◁ K ≫ LBc ▷ (b' ≫ T ≫ e)) ⊗≫
          𝟙 (H0 ≫ a ≫ b' ≫ T ≫ e) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hK]
        bicategory

end Cattrace.KappaHeadRegroupAbstract
