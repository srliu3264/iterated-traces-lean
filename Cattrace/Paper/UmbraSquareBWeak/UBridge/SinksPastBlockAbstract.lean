import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The passenger square (P), abstractly: the two sinks carried past the block crossing, in an arbitrary bicategory

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD,
2026-12-02): `Cattrace.SinksPastBlockAbstract.sinksPastBlock_abs`. One letter per 1-cell and per 2-isomorphism; the one hypothesis `hcomp` is
the shape of the composition axiom of the braiding at two braided sinks. Its application is `sinksPastBlockSquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.SinksPastBlockProof`, the proof of (P), the proposition
`ShadowEventsUpper.SinksPastBlockSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`.

## The letters (read off the cells that the application passes)

`I` is the unit 0-cell, `b` the braiding, `L`, `R` the unitors; `R' = dR.dual`, `S' = dS.dual`; sinks `e_R`, `e_S`, braided sinks
`ê_R = b_{R',R} ⊙ e_R`, `ê_S = b_{S',S} ⊙ e_S`. 2-isomorphisms: `π = cyclicShiftMirrorAsBraided R R' S S' : M ≅ bb ⊙ c ⊙ D`;
`T₁ = neckSnk dR dS : D ⊙ E ≅ Eh`, `T₂ = neckSnk dS dR : D' ⊙ E' ≅ Eh'` (the tensorators merging the pair braidings into the sinks);
`υ = unitorsAgreeIso : l ≅ r`; `βl = braidUnitLunitIso : β ⊙ l ≅ l`; `nEh`, `nE`, `nD` the pseudonaturality squares of the braiding at
`(ê_S, ê_R)`, `(e_S, e_R)`, `(b_{S',S}, b_{R',R})`; `Θ = cyclicShiftBraid R R' S S' : B2 ⊙ c' ≅ c ⊙ B3`. The 1-cells are the sources and
targets of these cells: `E`, `E'` the two pairs of sinks, `Eh`, `Eh'` the two pairs of braided sinks, `D`, `D'`, `bb` pairs of pair
braidings, `B1`, `B2`, `B3` block braidings, `β = b_{I,I}`, `l = L_I`, `r = R_I`.

## The theorem

`π` before `E ⊙ r`, then `T₁`, `υ⁻¹`, `βl⁻¹`, `nEh`, `Θ⁻¹` (whiskered, in this order) is `υ⁻¹`, `βl⁻¹`, `nE` behind `M`, then `π`, `nD`, `Θ⁻¹`,
`T₂` — 2-cells `M ⊙ E ⊙ r ⟹ bb ⊙ B2 ⊙ c' ⊙ Eh' ⊙ l`. The hypothesis `hcomp` opens `nEh` into `T₁⁻¹`, `nE`, `nD`, `T₂`; the tensorator `T₁`
cancels against its inverse after one interchange with the unit cells; `T₂` passes `Θ⁻¹` and `π` passes the unit cells and `nE` by one
interchange each. Three interchanges.

**Source.** No document states it; it is the bookkeeping of the passenger square, separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SinksPastBlockAbstract

/-- **(P), abstractly.** Three interchanges and the composition axiom of the braiding at the two braided sinks (`hcomp`). -/
theorem sinksPastBlock_abs {C : Type u} [Bicategory.{w, v} C] {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ : C}
    {M : p₀ ⟶ p₁} {bb : p₀ ⟶ p₂} {c : p₂ ⟶ p₃} {D : p₃ ⟶ p₁} {E : p₁ ⟶ p₄} {Eh : p₃ ⟶ p₄} {r l : p₄ ⟶ p₅}
    {β : p₄ ⟶ p₄} {B1 : p₁ ⟶ p₈} {E' : p₈ ⟶ p₄} {B3 : p₃ ⟶ p₇} {D' : p₇ ⟶ p₈} {Eh' : p₇ ⟶ p₄} {B2 : p₂ ⟶ p₆}
    {c' : p₆ ⟶ p₇}
    (π : M ≅ bb ≫ c ≫ D) (T₁ : D ≫ E ≅ Eh) (T₂ : D' ≫ E' ≅ Eh') (υ : l ≅ r) (βl : β ≫ l ≅ l)
    (nEh : Eh ≫ β ≅ B3 ≫ Eh') (nE : E ≫ β ≅ B1 ≫ E') (nD : D ≫ B1 ≅ B3 ≫ D') (Θ : B2 ≫ c' ≅ c ≫ B3)
    (hcomp : nEh.hom = 𝟙 _ ⊗≫ T₁.inv ▷ β ⊗≫ D ◁ nE.hom ⊗≫ nD.hom ▷ E' ⊗≫ B3 ◁ T₂.hom ⊗≫ 𝟙 (B3 ≫ Eh')) :
    𝟙 (M ≫ E ≫ r) ⊗≫ π.hom ▷ (E ≫ r) ⊗≫ (bb ≫ c) ◁ (T₁.hom ▷ r) ⊗≫ (bb ≫ c ≫ Eh) ◁ υ.inv ⊗≫
        (bb ≫ c ≫ Eh) ◁ βl.inv ⊗≫ (bb ≫ c) ◁ (nEh.hom ▷ l) ⊗≫ bb ◁ (Θ.inv ▷ (Eh' ≫ l)) ⊗≫
        𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) =
      𝟙 (M ≫ E ≫ r) ⊗≫ (M ≫ E) ◁ υ.inv ⊗≫ (M ≫ E) ◁ βl.inv ⊗≫ M ◁ (nE.hom ▷ l) ⊗≫ π.hom ▷ (B1 ≫ E' ≫ l) ⊗≫
        (bb ≫ c) ◁ (nD.hom ▷ (E' ≫ l)) ⊗≫ bb ◁ (Θ.inv ▷ (D' ≫ E' ≫ l)) ⊗≫ (bb ≫ B2 ≫ c') ◁ (T₂.hom ▷ l) ⊗≫
        𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) := by
  obtain ⟨V, hV⟩ : ∃ V : E ≫ r ⟶ B1 ≫ E' ≫ l,
      V = 𝟙 _ ⊗≫ E ◁ υ.inv ⊗≫ E ◁ βl.inv ⊗≫ nE.hom ▷ l ⊗≫ 𝟙 (B1 ≫ E' ≫ l) := ⟨_, rfl⟩
  calc _ = 𝟙 (M ≫ E ≫ r) ⊗≫ π.hom ▷ (E ≫ r) ⊗≫ (bb ≫ c) ◁ (T₁.hom ▷ r ≫ Eh ◁ (υ.inv ≫ βl.inv)) ⊗≫
        (bb ≫ c) ◁ (T₁.inv ▷ (β ≫ l)) ⊗≫ (bb ≫ c ≫ D) ◁ (nE.hom ▷ l) ⊗≫ (bb ≫ c) ◁ (nD.hom ▷ (E' ≫ l)) ⊗≫
        bb ◁ ((c ≫ B3) ◁ (T₂.hom ▷ l) ≫ Θ.inv ▷ (Eh' ≫ l)) ⊗≫ 𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) := by
        rw [hcomp]
        bicategory
    _ = 𝟙 (M ≫ E ≫ r) ⊗≫ π.hom ▷ (E ≫ r) ⊗≫ (bb ≫ c) ◁ ((D ≫ E) ◁ (υ.inv ≫ βl.inv) ≫ T₁.hom ▷ (β ≫ l)) ⊗≫
        (bb ≫ c) ◁ (T₁.inv ▷ (β ≫ l)) ⊗≫ (bb ≫ c ≫ D) ◁ (nE.hom ▷ l) ⊗≫ (bb ≫ c) ◁ (nD.hom ▷ (E' ≫ l)) ⊗≫
        bb ◁ (Θ.inv ▷ ((D' ≫ E') ≫ l) ≫ (B2 ≫ c') ◁ (T₂.hom ▷ l)) ⊗≫ 𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) := by
        rw [← whisker_exchange T₁.hom (υ.inv ≫ βl.inv), whisker_exchange Θ.inv (T₂.hom ▷ l)]
    _ = 𝟙 (M ≫ E ≫ r) ⊗≫ π.hom ▷ (E ≫ r) ⊗≫ (bb ≫ c ≫ D) ◁ (E ◁ (υ.inv ≫ βl.inv)) ⊗≫
        (bb ≫ c) ◁ ((T₁.hom ≫ T₁.inv) ▷ (β ≫ l)) ⊗≫ (bb ≫ c ≫ D) ◁ (nE.hom ▷ l) ⊗≫
        (bb ≫ c) ◁ (nD.hom ▷ (E' ≫ l)) ⊗≫ bb ◁ (Θ.inv ▷ ((D' ≫ E') ≫ l)) ⊗≫ (bb ≫ B2 ≫ c') ◁ (T₂.hom ▷ l) ⊗≫
        𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) := by
        simp only [comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = 𝟙 (M ≫ E ≫ r) ⊗≫ (π.hom ▷ (E ≫ r) ≫ (bb ≫ c ≫ D) ◁ V) ⊗≫ (bb ≫ c) ◁ (nD.hom ▷ (E' ≫ l)) ⊗≫
        bb ◁ (Θ.inv ▷ ((D' ≫ E') ≫ l)) ⊗≫ (bb ≫ B2 ≫ c') ◁ (T₂.hom ▷ l) ⊗≫ 𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) := by
        rw [Iso.hom_inv_id, hV]
        bicategory
    _ = 𝟙 (M ≫ E ≫ r) ⊗≫ (M ◁ V ≫ π.hom ▷ (B1 ≫ E' ≫ l)) ⊗≫ (bb ≫ c) ◁ (nD.hom ▷ (E' ≫ l)) ⊗≫
        bb ◁ (Θ.inv ▷ ((D' ≫ E') ≫ l)) ⊗≫ (bb ≫ B2 ≫ c') ◁ (T₂.hom ▷ l) ⊗≫ 𝟙 (bb ≫ B2 ≫ c' ≫ Eh' ≫ l) := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [hV]
        bicategory

end Cattrace.SinksPastBlockAbstract
