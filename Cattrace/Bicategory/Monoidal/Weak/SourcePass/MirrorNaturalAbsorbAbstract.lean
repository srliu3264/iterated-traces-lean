import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The absorption block of the mirror route of the source pass along its second source, abstractly

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand fc for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G2/faceC_fc/g4loan_uc/gen/gen_s1_absorb.py`). One letter per 1-cell
and per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses. The only application is `sourcePassAbsorbNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAbsorb`). There `b` is the braiding, `R•` the adjoint
inverse of the right unitor, `U_W` the identity 1-cell, `I` the unit 0-cell, `c : I ⟶ R' ⊗ A` and `c' : I ⟶ Z` the two sources, and the
letters are (read off the types of the cells that the application passes):

`r = R•_I`, `cc = c ⊗ c'`, `bz = b_{R'⊗A,Z}` (the source word `r ≫ cc ≫ bz`), `bII = b_{I,I}`, `c'c = c' ⊗ c`, `ic = U_I ⊗ c`, `ci = c ⊗ U_I`,
`k₁ = c' ⊗ U_{R'⊗A}`, `k₂ = c' ⊗ (U_{R'} ⊗ U_A)`, `j₁ = U_{R'⊗A} ⊗ c'`, `j₂ = (U_{R'} ⊗ U_A) ⊗ c'`, `bI' = b_{R'⊗A,I}` (the target word
`r ≫ ic ≫ k₂`);

`Nc'`, `N1`, `Nid`, `bN` the pseudonaturality cells of the braiding at `(c, c')`, `(c, U_I)`, `(U_{R'⊗A}, c')`, `(U_{R'} ⊗ U_A, c')`, `β` the
cell `R•_I ⊙ b_{I,I} ≅ R•_I`, the merges `uBM : (U_I ⊗ c) ⊙ (c' ⊗ U) ≅ c' ⊗ c` and `bUM : (c ⊗ U_I) ⊙ (U ⊗ c') ≅ c ⊗ c'`, the unit
constraints `τ : k₂ ≅ k₁`, `σ : j₂ ≅ j₁`.

* `absorb_abs`: `Nc'`, `β`, then `uBM⁻¹`, `τ⁻¹` equals `bUM⁻¹`, `σ⁻¹`, `bN`, then `N1`, `β` — given `hN` (the cell at `(c, c')` is the paste of
  the cells at `(c, U_I)` and `(U_{R'⊗A}, c')` between `bUM⁻¹` and `uBM`) and `hNat` (the cell at `(U_{R'⊗A}, c')` is the cell at
  `(U_{R'} ⊗ U_A, c')` between `σ⁻¹` and `τ`). Seven steps: two replacements by a hypothesis, three interchanges (`β` and `τ` past the
  cells beside them) and two inverse pairs (`uBM`, `τ`).

Every step replaces a slice of a chain by ONE fact, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states it; it is the bookkeeping of `sourcePassAbsorbNatural`, separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SourcePassMirrorNaturalAbstract

theorem absorb_abs {C : Type u} [Bicategory.{w, v} C] {V₁ V₂ X₀ X₁ Y₁ Y₂ : C}
    {r : X₀ ⟶ X₁} {cc : X₁ ⟶ V₁} {bz : V₁ ⟶ V₂} {bII : X₁ ⟶ X₁} {c'c : X₁ ⟶ V₂} {ic : X₁ ⟶ Y₂} {k₁ : Y₂ ⟶ V₂} {k₂ : Y₂ ⟶ V₂} {ci : X₁ ⟶ Y₁}
    {j₁ : Y₁ ⟶ V₁} {j₂ : Y₁ ⟶ V₁} {bI' : Y₁ ⟶ Y₂}
    (Nc' : cc ≫ bz ≅ bII ≫ c'c) (β : r ≫ bII ≅ r) (uBM : ic ≫ k₁ ≅ c'c) (τ : k₂ ≅ k₁) (bUM : ci ≫ j₁ ≅ cc) (σ : j₂ ≅ j₁)
    (bN : j₂ ≫ bz ≅ bI' ≫ k₂) (N1 : ci ≫ bI' ≅ bII ≫ ic) (Nid : j₁ ≫ bz ≅ bI' ≫ k₁)
    (hN : 𝟙 (cc ≫ bz) ⊗≫ Nc'.hom ⊗≫ 𝟙 (bII ≫ c'c) = 𝟙 (cc ≫ bz) ⊗≫ bUM.inv ▷ bz ⊗≫ ci ◁ Nid.hom ⊗≫ N1.hom ▷ k₁ ⊗≫ bII ◁ uBM.hom ⊗≫ 𝟙 (bII ≫ c'c))
    (hNat : 𝟙 (j₁ ≫ bz) ⊗≫ Nid.hom ⊗≫ 𝟙 (bI' ≫ k₁) = 𝟙 (j₁ ≫ bz) ⊗≫ σ.inv ▷ bz ⊗≫ bN.hom ⊗≫ bI' ◁ τ.hom ⊗≫ 𝟙 (bI' ≫ k₁)) :
    𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ Nc'.hom ⊗≫ β.hom ▷ c'c ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) =
      𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ r ◁ (N1.hom ▷ k₂) ⊗≫ β.hom ▷ (ic ≫ k₂) ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by
  calc 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ Nc'.hom ⊗≫ β.hom ▷ c'c ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂)
      = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ Nc'.hom ⊗≫ β.hom ▷ c'c ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := rfl
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ (r ◁ (𝟙 (cc ≫ bz) ⊗≫ Nc'.hom ⊗≫ 𝟙 (bII ≫ c'c))) ⊗≫ β.hom ▷ c'c ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ (r ◁ (𝟙 (cc ≫ bz) ⊗≫ bUM.inv ▷ bz ⊗≫ ci ◁ Nid.hom ⊗≫ N1.hom ▷ k₁ ⊗≫ bII ◁ uBM.hom ⊗≫ 𝟙 (bII ≫ c'c))) ⊗≫ β.hom ▷ c'c ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [hN]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ Nid.hom ⊗≫ r ◁ (N1.hom ▷ k₁) ⊗≫ (((r ≫ bII) ◁ (uBM.hom) ≫ (β.hom) ▷ (c'c))) ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ Nid.hom ⊗≫ r ◁ (N1.hom ▷ k₁) ⊗≫ (((β.hom) ▷ (ic ≫ k₁) ≫ (r) ◁ (uBM.hom))) ⊗≫ r ◁ uBM.inv ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [whisker_exchange]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ Nid.hom ⊗≫ r ◁ (N1.hom ▷ k₁) ⊗≫ β.hom ▷ (ic ≫ k₁) ⊗≫ (r ◁ (uBM.hom ≫ uBM.inv)) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ Nid.hom ⊗≫ r ◁ (N1.hom ▷ k₁) ⊗≫ β.hom ▷ (ic ≫ k₁) ⊗≫ (r ◁ 𝟙 (ic ≫ k₁)) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ ((r ≫ ci) ◁ (𝟙 (j₁ ≫ bz) ⊗≫ Nid.hom ⊗≫ 𝟙 (bI' ≫ k₁))) ⊗≫ r ◁ (N1.hom ▷ k₁) ⊗≫ β.hom ▷ (ic ≫ k₁) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ ((r ≫ ci) ◁ (𝟙 (j₁ ≫ bz) ⊗≫ σ.inv ▷ bz ⊗≫ bN.hom ⊗≫ bI' ◁ τ.hom ⊗≫ 𝟙 (bI' ≫ k₁))) ⊗≫ r ◁ (N1.hom ▷ k₁) ⊗≫ β.hom ▷ (ic ≫ k₁) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [hNat]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ (r ◁ ((ci ≫ bI') ◁ (τ.hom) ≫ (N1.hom) ▷ (k₁))) ⊗≫ β.hom ▷ (ic ≫ k₁) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ (r ◁ ((N1.hom) ▷ (k₂) ≫ (bII ≫ ic) ◁ (τ.hom))) ⊗≫ β.hom ▷ (ic ≫ k₁) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [whisker_exchange]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ r ◁ (N1.hom ▷ k₂) ⊗≫ ((((r ≫ bII) ≫ ic) ◁ (τ.hom) ≫ (β.hom ▷ ic) ▷ (k₁))) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ r ◁ (N1.hom ▷ k₂) ⊗≫ (((β.hom ▷ ic) ▷ (k₂) ≫ ((r) ≫ ic) ◁ (τ.hom))) ⊗≫ (r ≫ ic) ◁ τ.inv ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [whisker_exchange]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ r ◁ (N1.hom ▷ k₂) ⊗≫ β.hom ▷ (ic ≫ k₂) ⊗≫ ((r ≫ ic) ◁ (τ.hom ≫ τ.inv)) ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ r ◁ (N1.hom ▷ k₂) ⊗≫ β.hom ▷ (ic ≫ k₂) ⊗≫ ((r ≫ ic) ◁ 𝟙 (k₂)) ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (r ≫ cc ≫ bz) ⊗≫ r ◁ (bUM.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ (σ.inv ▷ bz) ⊗≫ (r ≫ ci) ◁ bN.hom ⊗≫ r ◁ (N1.hom ▷ k₂) ⊗≫ β.hom ▷ (ic ≫ k₂) ⊗≫ 𝟙 (r ≫ ic ≫ k₂) := by bicategory

end Cattrace.SourcePassMirrorNaturalAbstract
