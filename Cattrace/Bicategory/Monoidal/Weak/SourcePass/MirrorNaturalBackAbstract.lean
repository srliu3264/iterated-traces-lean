import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The first block of the mirror route of the source pass along its second source, abstractly

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand fc for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G2/faceC_fc/g4loan_uc/gen/gen_s1_back.py`). One letter per 1-cell and
per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses. The only application is `sourcePassBackNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalBack`). There `b` is the braiding, `R•` the adjoint inverse
of the right unitor, `U_W` the identity 1-cell, `I` the unit 0-cell, `c' : I ⟶ Z` the second source, and the letters are (read off the
types of the cells that the application passes):

`b = b_{R',A}`, `ρr = R•_A ⊗ U_{R'}`, `l = (U_A ⊗ c') ⊗ U_{R'}` (the source word `b ≫ ρr ≫ l`), `l₀ = (U_A ⊗ U_I) ⊗ U_{R'}`,
`ρl = U_{R'} ⊗ R•_A`, `h = U_{R'} ⊗ (U_A ⊗ c')`, `h₀ = U_{R'} ⊗ (U_A ⊗ U_I)`, `bZ = b_{R',A⊗Z}`, `bI = b_{R',A⊗I}`,
`ρrl = (R•_A ⊙ (U_A ⊗ c')) ⊗ U_{R'}`, `ρlh = U_{R'} ⊗ (R•_A ⊙ (U_A ⊗ c'))`, and `ρrl₀`, `ρlh₀` the same at `𝟙 I`;

the tensorators `tRC : ρr ≫ l ≅ ρrl`, `tLC : ρl ≫ h ≅ ρlh` (and `tRC₀`, `tLC₀` at `𝟙 I`), `Nb`, `Nb₀` the pseudonaturality cells of the
braiding at `(U_{R'}, R•_A ⊙ (U_A ⊗ c'))` and at `𝟙 I`, `β₁`, `θ`, `θ₀` those at `(U_{R'}, R•_A)`, `(U_{R'}, U_A ⊗ c')`,
`(U_{R'}, U_A ⊗ U_I)`, the unit constraints `u : l₀ ≅ 𝟙`, `u₂ : h₀ ≅ 𝟙` of the two identity letters.

* `back_abs`: the chain `tRC`, `Nb⁻¹`, `tLC⁻¹` (the cell `sourcePassBack` at `c'`), then the identity letter `h₀` inserted by `u₂⁻¹` and
  `θ`, equals the identity letter `l₀` inserted by `u⁻¹`, then the chain `tRC₀`, `Nb₀⁻¹`, `tLC₀⁻¹` (the cell at `𝟙 I`) — given `hNb`,
  `hNb₀` (the inverse of the cell at the composite is the paste of `β₁⁻¹` and `θ⁻¹`, respectively `θ₀⁻¹`, between the tensorators) and
  `hθ₀` (`θ₀⁻¹` is `u` followed by `u₂⁻¹`). Both sides are brought to the common chain `β₁⁻¹`, `u₂⁻¹`: three replacements by a hypothesis,
  two interchanges and six inverse pairs.

Every step replaces a slice of a chain by ONE fact, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states it; it is the bookkeeping of `sourcePassBackNatural`, separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SourcePassMirrorNaturalAbstract

theorem back_abs {C : Type u} [Bicategory.{w, v} C] {V W X X₁ Y₁ Y₂ : C}
    {b : X ⟶ X₁} {ρr : X₁ ⟶ Y₁} {l : Y₁ ⟶ W} {l₀ : Y₁ ⟶ Y₁} {ρl : X ⟶ Y₂} {h : Y₂ ⟶ V} {h₀ : Y₂ ⟶ Y₂} {bZ : V ⟶ W} {bI : Y₂ ⟶ Y₁}
    {ρrl : X₁ ⟶ W} {ρlh : X ⟶ V} {ρrl₀ : X₁ ⟶ Y₁} {ρlh₀ : X ⟶ Y₂}
    (tRC : ρr ≫ l ≅ ρrl) (Nb : ρlh ≫ bZ ≅ b ≫ ρrl) (tLC : ρl ≫ h ≅ ρlh) (tRC₀ : ρr ≫ l₀ ≅ ρrl₀) (Nb₀ : ρlh₀ ≫ bI ≅ b ≫ ρrl₀)
    (tLC₀ : ρl ≫ h₀ ≅ ρlh₀) (β₁ : ρl ≫ bI ≅ b ≫ ρr) (θ : h ≫ bZ ≅ bI ≫ l) (θ₀ : h₀ ≫ bI ≅ bI ≫ l₀) (u : l₀ ≅ 𝟙 Y₁) (u₂ : h₀ ≅ 𝟙 Y₂)
    (hNb : 𝟙 (b ≫ ρrl) ⊗≫ Nb.inv ⊗≫ 𝟙 (ρlh ≫ bZ) = 𝟙 (b ≫ ρrl) ⊗≫ b ◁ tRC.inv ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ θ.inv ⊗≫ tLC.hom ▷ bZ ⊗≫ 𝟙 (ρlh ≫ bZ))
    (hNb₀ : 𝟙 (b ≫ ρrl₀) ⊗≫ Nb₀.inv ⊗≫ 𝟙 (ρlh₀ ≫ bI) = 𝟙 (b ≫ ρrl₀) ⊗≫ b ◁ tRC₀.inv ⊗≫ β₁.inv ▷ l₀ ⊗≫ ρl ◁ θ₀.inv ⊗≫ tLC₀.hom ▷ bI ⊗≫ 𝟙 (ρlh₀ ≫ bI))
    (hθ₀ : 𝟙 (bI ≫ l₀) ⊗≫ θ₀.inv ⊗≫ 𝟙 (h₀ ≫ bI) = 𝟙 (bI ≫ l₀) ⊗≫ bI ◁ u.hom ⊗≫ u₂.inv ▷ bI ⊗≫ 𝟙 (h₀ ≫ bI)) :
    𝟙 (b ≫ ρr ≫ l) ⊗≫ b ◁ tRC.hom ⊗≫ Nb.inv ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) =
      𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ b ◁ (tRC₀.hom ▷ l) ⊗≫ Nb₀.inv ▷ l ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by
  have hL : 𝟙 (b ≫ ρr ≫ l) ⊗≫ b ◁ tRC.hom ⊗≫ Nb.inv ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) =
      𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by
    calc 𝟙 (b ≫ ρr ≫ l) ⊗≫ b ◁ tRC.hom ⊗≫ Nb.inv ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l)
        = 𝟙 (b ≫ ρr ≫ l) ⊗≫ b ◁ tRC.hom ⊗≫ Nb.inv ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := rfl
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ b ◁ tRC.hom ⊗≫ ((𝟙 (b ≫ ρrl) ⊗≫ Nb.inv ⊗≫ 𝟙 (ρlh ≫ bZ))) ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ b ◁ tRC.hom ⊗≫ ((𝟙 (b ≫ ρrl) ⊗≫ b ◁ tRC.inv ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ θ.inv ⊗≫ tLC.hom ▷ bZ ⊗≫ 𝟙 (ρlh ≫ bZ))) ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [hNb]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ◁ (tRC.hom ≫ tRC.inv)) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ θ.inv ⊗≫ tLC.hom ▷ bZ ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ◁ 𝟙 (ρr ≫ l)) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ θ.inv ⊗≫ tLC.hom ▷ bZ ⊗≫ tLC.inv ▷ bZ ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ θ.inv ⊗≫ ((tLC.hom ≫ tLC.inv) ▷ bZ) ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ θ.inv ⊗≫ (𝟙 (ρl ≫ h) ▷ bZ) ⊗≫ ρl ◁ (u₂.inv ▷ (h ≫ bZ)) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ (ρl ◁ ((𝟙 Y₂) ◁ (θ.inv) ≫ (u₂.inv) ▷ (h ≫ bZ))) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ (ρl ◁ ((u₂.inv) ▷ (bI ≫ l) ≫ (h₀) ◁ (θ.inv))) ⊗≫ (ρl ≫ h₀) ◁ θ.hom ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [whisker_exchange]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ ((ρl ≫ h₀) ◁ (θ.inv ≫ θ.hom)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ ((ρl ≫ h₀) ◁ 𝟙 (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
  have hR : 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ b ◁ (tRC₀.hom ▷ l) ⊗≫ Nb₀.inv ▷ l ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) =
      𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by
    calc 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ b ◁ (tRC₀.hom ▷ l) ⊗≫ Nb₀.inv ▷ l ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l)
        = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ b ◁ (tRC₀.hom ▷ l) ⊗≫ Nb₀.inv ▷ l ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := rfl
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ b ◁ (tRC₀.hom ▷ l) ⊗≫ ((𝟙 (b ≫ ρrl₀) ⊗≫ Nb₀.inv ⊗≫ 𝟙 (ρlh₀ ≫ bI)) ▷ l) ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ b ◁ (tRC₀.hom ▷ l) ⊗≫ ((𝟙 (b ≫ ρrl₀) ⊗≫ b ◁ tRC₀.inv ⊗≫ β₁.inv ▷ l₀ ⊗≫ ρl ◁ θ₀.inv ⊗≫ tLC₀.hom ▷ bI ⊗≫ 𝟙 (ρlh₀ ≫ bI)) ▷ l) ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [hNb₀]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ (b ◁ ((tRC₀.hom ≫ tRC₀.inv) ▷ l)) ⊗≫ β₁.inv ▷ (l₀ ≫ l) ⊗≫ ρl ◁ (θ₀.inv ▷ l) ⊗≫ tLC₀.hom ▷ (bI ≫ l) ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ (b ◁ (𝟙 (ρr ≫ l₀) ▷ l)) ⊗≫ β₁.inv ▷ (l₀ ≫ l) ⊗≫ ρl ◁ (θ₀.inv ▷ l) ⊗≫ tLC₀.hom ▷ (bI ≫ l) ⊗≫ tLC₀.inv ▷ (bI ≫ l) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ β₁.inv ▷ (l₀ ≫ l) ⊗≫ ρl ◁ (θ₀.inv ▷ l) ⊗≫ ((tLC₀.hom ≫ tLC₀.inv) ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ β₁.inv ▷ (l₀ ≫ l) ⊗≫ ρl ◁ (θ₀.inv ▷ l) ⊗≫ (𝟙 (ρl ≫ h₀) ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ β₁.inv ▷ (l₀ ≫ l) ⊗≫ (ρl ◁ ((𝟙 (bI ≫ l₀) ⊗≫ θ₀.inv ⊗≫ 𝟙 (h₀ ≫ bI)) ▷ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ (b ≫ ρr) ◁ (u.inv ▷ l) ⊗≫ β₁.inv ▷ (l₀ ≫ l) ⊗≫ (ρl ◁ ((𝟙 (bI ≫ l₀) ⊗≫ bI ◁ u.hom ⊗≫ u₂.inv ▷ bI ⊗≫ 𝟙 (h₀ ≫ bI)) ▷ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [hθ₀]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ ((((b ≫ ρr) ◁ (u.inv) ≫ (β₁.inv) ▷ (l₀)) ▷ l)) ⊗≫ (ρl ≫ bI) ◁ (u.hom ▷ l) ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ ((((β₁.inv) ▷ (𝟙 Y₁) ≫ (ρl ≫ bI) ◁ (u.inv)) ▷ l)) ⊗≫ (ρl ≫ bI) ◁ (u.hom ▷ l) ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [whisker_exchange]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ((ρl ≫ bI) ◁ ((u.inv ≫ u.hom) ▷ l)) ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ((ρl ≫ bI) ◁ (𝟙 (𝟙 Y₁) ▷ l)) ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (b ≫ ρr ≫ l) ⊗≫ β₁.inv ▷ l ⊗≫ ρl ◁ (u₂.inv ▷ (bI ≫ l)) ⊗≫ 𝟙 (ρl ≫ h₀ ≫ bI ≫ l) := by bicategory
  exact hL.trans hR.symm

end Cattrace.SourcePassMirrorNaturalAbstract
