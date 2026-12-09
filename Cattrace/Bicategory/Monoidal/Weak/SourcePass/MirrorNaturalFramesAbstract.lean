import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The two frames of the mirror route of the source pass against its pasted squares, abstractly

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand fc for
G4, 2026-12-02; the text is generated, by the script `lean/.sandbox/G2/faceC_fc/g4loan_uc/gen/gen_s1_frames.py`). One letter per
1-cell and per 2-cell; the facts of the monoidal bicategory enter as hypotheses. The only application is `sourcePassMirrorNatural_of_blocks`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAssembly`), at its first and its last joint. There `b` is
the braiding, `a•` the adjoint inverse of the associator, `R•` that of the right unitor, `U_W` the identity 1-cell, `I` the unit 0-cell,
`c : I ⟶ R' ⊗ A` and `c' : I ⟶ Z` the two sources, and the letters are (read off the types of the cells that the application passes):

* in `frameP_abs`: `pre = c ⊙ b_{R',A} ⊙ (R•_A ⊗ U_{R'})`, `l = (U_A ⊗ c') ⊗ U_{R'}`, `t = b_{A,Z} ⊗ U_{R'}`, `l₀ = (U_A ⊗ U_I) ⊗ U_{R'}` (the
  identity letter), `t₀ = b_{A,I} ⊗ U_{R'}`, `bx = (c' ⊗ U_A) ⊗ U_{R'}` (the box); `u` the unit constraint that inserts the identity
  letter, `n` the pseudonaturality cell of `b_{A,–} ⊗ U_{R'}` at `c'`;
* in `frameQ_abs`: `r = R•_I`, `cc' = c' ⊗ c`, `ic = U_I ⊗ c`, `k₁ = c' ⊗ U_{R'⊗A}`, `k₂ = c' ⊗ (U_{R'} ⊗ U_A)`, `zb = U_Z ⊗ b_{R',A}`,
  `ib = U_I ⊗ b_{R',A}`, `k₃' = c' ⊗ U_{A⊗R'}`, `k₃ = c' ⊗ (U_A ⊗ U_{R'})`, `az = a•_{Z,A,R'}`, `ai = a•_{I,A,R'}`, `bx` the box; `uBMi` the
  inverse of the merge `(U_I ⊗ c) ⊙ (c' ⊗ U) ≅ c' ⊗ c`, `bIi` the inverse interchange of `c'` with `b_{R',A}`, `τ`, `τ'` the unit
  constraints `U ⊗ U ≅ U` in the second factor, `W` the square of `U ⊗ b_{R',A}` at `c'` built from the pseudonaturality cell of the
  braiding at two identities, `aN` the pseudonaturality cell of `a•` at `(c', U_A, U_{R'})`.

* `frameP_abs`: inserting the identity letter in front of `l` and then sliding `c'` by `n` is sliding first and inserting behind
  `pre` — one interchange.
* `frameQ_abs`: the chain `uBMi`, `τ⁻¹`, `W`, `aN` is the chain `uBMi`, `bIi`, `τ'⁻¹`, `aN`, given `hW` (`W` is `τ`, `bIi`, `τ'⁻¹`) — one
  replacement and one inverse pair.

Every step replaces a slice of a chain by ONE fact, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states them; they are bookkeeping of `sourcePassMirrorNatural_of_blocks`, separated from the monoidal
bicategory so that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SourcePassMirrorNaturalAbstract

/-- The identity letter `u : 𝟙 ⟶ l₀` inserted in front of `l` before the slide `n : l ≫ t ⟶ t₀ ≫ bx`, or behind `pre` after it:
one interchange. -/
theorem frameP_abs {C : Type u} [Bicategory.{w, v} C] {V V' W X Y : C}
    {pre : X ⟶ Y} {l : Y ⟶ W} {t : W ⟶ V} {l₀ : Y ⟶ Y} {t₀ : Y ⟶ V'} {bx : V' ⟶ V}
    (u : 𝟙 Y ⟶ l₀) (n : l ≫ t ⟶ t₀ ≫ bx) :
    𝟙 (pre ≫ l ≫ t) ⊗≫ pre ◁ (u ▷ (l ≫ t)) ⊗≫ (pre ≫ l₀) ◁ n ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx) =
      𝟙 (pre ≫ l ≫ t) ⊗≫ pre ◁ n ⊗≫ pre ◁ (u ▷ (t₀ ≫ bx)) ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx) := by
  calc 𝟙 (pre ≫ l ≫ t) ⊗≫ pre ◁ (u ▷ (l ≫ t)) ⊗≫ (pre ≫ l₀) ◁ n ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx)
      = 𝟙 (pre ≫ l ≫ t) ⊗≫ pre ◁ (u ▷ (l ≫ t)) ⊗≫ (pre ≫ l₀) ◁ n ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx) := rfl
    _ = 𝟙 (pre ≫ l ≫ t) ⊗≫ (pre ◁ ((u) ▷ (l ≫ t) ≫ (l₀) ◁ (n))) ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx) := by bicategory
    _ = 𝟙 (pre ≫ l ≫ t) ⊗≫ (pre ◁ ((𝟙 Y) ◁ (n) ≫ (u) ▷ (t₀ ≫ bx))) ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx) := by rw [← whisker_exchange]
    _ = 𝟙 (pre ≫ l ≫ t) ⊗≫ pre ◁ n ⊗≫ pre ◁ (u ▷ (t₀ ≫ bx)) ⊗≫ 𝟙 (pre ≫ l₀ ≫ t₀ ≫ bx) := by bicategory

/-- The square `W` of `U ⊗ b` at identities is the interchange `bIi` between the unit constraints `τ`, `τ'` (`hW`): the squares of the
target word with `W` between `τ⁻¹` and `aN` are those of the frame, `bIi`, `τ'⁻¹`, `aN`. One inverse pair. -/
theorem frameQ_abs {C : Type u} [Bicategory.{w, v} C] {T T' V V₂ X X₁ Y Y₂ : C}
    {r : X ⟶ X₁} {cc' : X₁ ⟶ V} {ic : X₁ ⟶ Y} {k₁ : Y ⟶ V} {k₂ : Y ⟶ V} {zb : V ⟶ V₂} {ib : Y ⟶ Y₂} {k₃' : Y₂ ⟶ V₂} {k₃ : Y₂ ⟶ V₂}
    {az : V₂ ⟶ T} {ai : Y₂ ⟶ T'} {bx : T' ⟶ T}
    (uBMi : cc' ⟶ ic ≫ k₁) (bIi : k₁ ≫ zb ⟶ ib ≫ k₃') (τ : k₂ ≅ k₁) (τ' : k₃ ≅ k₃') (W : k₂ ≫ zb ≅ ib ≫ k₃) (aN : k₃ ≫ az ≅ ai ≫ bx)
    (hW : 𝟙 (k₂ ≫ zb) ⊗≫ W.hom ⊗≫ 𝟙 (ib ≫ k₃) = 𝟙 (k₂ ≫ zb) ⊗≫ τ.hom ▷ zb ⊗≫ bIi ⊗≫ ib ◁ τ'.inv ⊗≫ 𝟙 (ib ≫ k₃)) :
    𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (τ.inv ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (W.hom ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) =
      𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (bIi ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ (τ'.inv ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := by
  calc 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (τ.inv ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (W.hom ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx)
      = 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (τ.inv ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (W.hom ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := rfl
    _ = 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (τ.inv ▷ (zb ≫ az)) ⊗≫ ((r ≫ ic) ◁ ((𝟙 (k₂ ≫ zb) ⊗≫ W.hom ⊗≫ 𝟙 (ib ≫ k₃)) ▷ az)) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := by bicategory
    _ = 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (τ.inv ▷ (zb ≫ az)) ⊗≫ ((r ≫ ic) ◁ ((𝟙 (k₂ ≫ zb) ⊗≫ τ.hom ▷ zb ⊗≫ bIi ⊗≫ ib ◁ τ'.inv ⊗≫ 𝟙 (ib ≫ k₃)) ▷ az)) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := by rw [hW]
    _ = 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ ((r ≫ ic) ◁ ((τ.inv ≫ τ.hom) ▷ (zb ≫ az))) ⊗≫ (r ≫ ic) ◁ (bIi ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ (τ'.inv ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := by bicategory
    _ = 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ ((r ≫ ic) ◁ (𝟙 (k₁) ▷ (zb ≫ az))) ⊗≫ (r ≫ ic) ◁ (bIi ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ (τ'.inv ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (r ≫ cc' ≫ zb ≫ az) ⊗≫ r ◁ (uBMi ▷ (zb ≫ az)) ⊗≫ (r ≫ ic) ◁ (bIi ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ (τ'.inv ▷ az) ⊗≫ (r ≫ ic ≫ ib) ◁ aN.hom ⊗≫ 𝟙 (r ≫ ic ≫ ib ≫ ai ≫ bx) := by bicategory

end Cattrace.SourcePassMirrorNaturalAbstract
