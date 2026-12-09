import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The cell `Ψ` is the three-block braiding cell `Ξ`, abstractly: two chains on one word

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand fc for
G4, 2026-12-02; the text is generated, by the script `lean/.sandbox/G2/faceC_fc/g4loan/gen/gen_q1a.py`). One letter per 1-cell and
per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses. The only application is `psiEqXi`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.PsiEqXi`). There `b` is the braiding, `a`, `a•` the associator and its
adjoint inverse, `U_W` the identity 1-cell, `ν` the syllepsis, and at three 0-cells `(X, V, Z)` the letters are (read off the types of
the cells that the application passes):

`bX = b_{X,V⊗Z}`, `k = a_{V,Z,X}`, `bV = b_{V,Z⊗X}` (the common source word `bX ≫ k ≫ bV`), `a' = a•_{X,V,Z}`, `g1 = b_{X,V} ⊗ U_Z`,
`g2 = a_{V,X,Z}`, `g2' = a•_{V,X,Z}`, `g3 = U_V ⊗ b_{X,Z}`, `k' = a•_{V,Z,X}`, `h1 = b_{V,Z} ⊗ U_X`, `h2 = a_{Z,V,X}`, `h2' = a•_{Z,V,X}`,
`h3 = U_Z ⊗ b_{V,X}`, `m' = a•_{Z,X,V}`, `bVX = b_{V⊗X,Z}`, `bXV = b_{X⊗V,Z}`, `g1v = b_{V,X} ⊗ U_Z`, `h3x = U_Z ⊗ b_{X,V}` (the common target
word `a' ≫ bXV ≫ m'`);

`vs1` the first hexagon `R` at `(X, V, Z)` with its first factor reversed, `x1` the same with its last factor reversed as well, `(uk, ek)`
the unit and the counit of `k ⊣ k'`, `r4` the hexagon `R` at `(V, Z, X)` with both ends reversed, `s` the hexagon `S` at `(V, X, Z)`, `u2` a
unit and `c2` a counit of the associator, `n4`, `n6` the pseudonaturality cells of the braiding at `(b_{X,V}, U_Z)` and at
`(b_{V,X}, U_Z)`, `C7`, `L5` the counits `ν_{X,V} ⊗ U_Z` and `U_Z ⊗ ν_{X,V}`.

* `psiEqXi_tail_abs`: the two tails agree — on the word `g1 ≫ bVX ≫ h3`, `n6⁻¹` followed by `C7` is `n4` followed by `L5` — given the
  hypothesis `hLand`, a relation between `n4⁻¹`, `n6⁻¹`, `L5` and `C7⁻¹` on the word `bXV ≫ h3x ≫ h3`. Two inverse pairs (`n4`, `C7`).
* `psiEqXi_abs`: the chain of seven cells on the left (`vs1`, `r4`, `s⁻¹`, `u2⁻¹`, `c2`, `n6⁻¹`, `C7`) equals the chain of eight cells on
  the right (`x1`, `ek`, `r4`, `s⁻¹`, `u2⁻¹`, `c2`, `n4`, `L5`), given `hx1` (`x1` is `uk` followed by `vs1`), `tri` (the left triangle
  identity of `k ⊣ k'`) and `hLand`. Four steps: `hx1`; one interchange brings `ek` next to `uk`; the triangle identity removes the
  pair; the tails agree.

Every step replaces a slice of a chain by ONE fact, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states it; it is the bookkeeping of `psiEqXi`, separated from the monoidal bicategory so that each step
elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.PsiEqXiAbstract

/-- The tails of `Ψ` and of `Ξ` agree: on the word `g1 ≫ bVX ≫ h3`, the cell `n6⁻¹` followed by the counit `C7` is the cell `n4` followed
by the counit `L5`, given the relation `hLand` between the two naturality cells and the two units on the word `bXV ≫ h3x ≫ h3`. -/
theorem psiEqXi_tail_abs {C : Type u} [Bicategory.{w, v} C] {A4 A5 A8 A9 : C}
    {g1 : A4 ⟶ A5} {h3 : A8 ⟶ A9} {bVX : A5 ⟶ A8} {g1v : A5 ⟶ A4} {bXV : A4 ⟶ A9} {h3x : A9 ⟶ A8}
    (n6 : g1v ≫ bXV ≅ bVX ≫ h3) (C7 : g1 ≫ g1v ≅ 𝟙 A4) (n4 : g1 ≫ bVX ≅ bXV ≫ h3x) (L5 : h3x ≫ h3 ≅ 𝟙 A9)
    (hLand : 𝟙 (bXV ≫ h3x ≫ h3) ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ 𝟙 (g1 ≫ g1v ≫ bXV) = 𝟙 (bXV ≫ h3x ≫ h3) ⊗≫ bXV ◁ L5.hom ⊗≫ C7.inv ▷ bXV ⊗≫ 𝟙 (g1 ≫ g1v ≫ bXV)) :
    𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) =
      𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ bXV ◁ L5.hom ⊗≫ 𝟙 (bXV) := by
  have hA : 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) =
      𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ bXV ◁ L5.hom ⊗≫ 𝟙 (bXV) := by
    calc 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV)
        = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := rfl
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ ((𝟙 (bXV ≫ h3x ≫ h3) ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ 𝟙 (g1 ≫ g1v ≫ bXV))) ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := by bicategory
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ ((𝟙 (bXV ≫ h3x ≫ h3) ⊗≫ bXV ◁ L5.hom ⊗≫ C7.inv ▷ bXV ⊗≫ 𝟙 (g1 ≫ g1v ≫ bXV))) ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := by rw [hLand]
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ bXV ◁ L5.hom ⊗≫ ((C7.inv ≫ C7.hom) ▷ bXV) ⊗≫ 𝟙 (bXV) := by bicategory
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ bXV ◁ L5.hom ⊗≫ (𝟙 (𝟙 A4) ▷ bXV) ⊗≫ 𝟙 (bXV) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ bXV ◁ L5.hom ⊗≫ 𝟙 (bXV) := by bicategory
  have hB : 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) =
      𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := by
    calc 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV)
        = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := rfl
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ ((n4.hom ≫ n4.inv) ▷ h3) ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := by bicategory
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ (𝟙 (g1 ≫ bVX) ▷ h3) ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV) := by bicategory
  exact hB.symm.trans hA

/-- The chain of `Ψ` is the chain of `Ξ` (see the module docstring). -/
theorem psiEqXi_abs {C : Type u} [Bicategory.{w, v} C] {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 : C}
    {bX : A0 ⟶ A1} {k : A1 ⟶ A2} {bV : A2 ⟶ A3} {a' : A0 ⟶ A4} {g1 : A4 ⟶ A5} {g2 : A5 ⟶ A6} {g2' : A6 ⟶ A5} {g3 : A6 ⟶ A2} {k' : A2 ⟶ A1}
    {h1 : A1 ⟶ A7} {h2 : A7 ⟶ A8} {h2' : A8 ⟶ A7} {h3 : A8 ⟶ A9} {m' : A9 ⟶ A3} {bVX : A5 ⟶ A8} {g1v : A5 ⟶ A4} {bXV : A4 ⟶ A9}
    {h3x : A9 ⟶ A8}
    (vs1 : bX ≫ k ≅ a' ≫ g1 ≫ g2 ≫ g3) (x1 : bX ≅ (a' ≫ g1 ≫ g2 ≫ g3) ≫ k') (uk : 𝟙 A1 ≅ k ≫ k') (ek : k' ≫ k ≅ 𝟙 A2)
    (r4 : bV ≅ (k' ≫ h1 ≫ h2 ≫ h3) ≫ m') (s : g2' ≫ bVX ≫ h2' ≅ g3 ≫ k' ≫ h1) (u2 : 𝟙 A5 ≅ g2 ≫ g2') (c2 : h2' ≫ h2 ≅ 𝟙 A8)
    (n6 : g1v ≫ bXV ≅ bVX ≫ h3) (C7 : g1 ≫ g1v ≅ 𝟙 A4) (n4 : g1 ≫ bVX ≅ bXV ≫ h3x) (L5 : h3x ≫ h3 ≅ 𝟙 A9)
    (hx1 : 𝟙 (bX) ⊗≫ x1.hom ⊗≫ 𝟙 (a' ≫ g1 ≫ g2 ≫ g3 ≫ k') = 𝟙 (bX) ⊗≫ bX ◁ uk.hom ⊗≫ vs1.hom ▷ k' ⊗≫ 𝟙 (a' ≫ g1 ≫ g2 ≫ g3 ≫ k'))
    (tri : uk.hom ▷ k ≫ (α_ k k' k).hom ≫ k ◁ ek.hom = (λ_ k).hom ≫ (ρ_ k).inv)
    (hLand : 𝟙 (bXV ≫ h3x ≫ h3) ⊗≫ n4.inv ▷ h3 ⊗≫ g1 ◁ n6.inv ⊗≫ 𝟙 (g1 ≫ g1v ≫ bXV) = 𝟙 (bXV ≫ h3x ≫ h3) ⊗≫ bXV ◁ L5.hom ⊗≫ C7.inv ▷ bXV ⊗≫ 𝟙 (g1 ≫ g1v ≫ bXV)) :
    𝟙 (bX ≫ k ≫ bV) ⊗≫ vs1.hom ▷ bV ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (n6.inv ▷ m') ⊗≫ a' ◁ (C7.hom ▷ (bXV ≫ m')) ⊗≫ 𝟙 (a' ≫ bXV ≫ m') =
      𝟙 (bX ≫ k ≫ bV) ⊗≫ x1.hom ▷ (k ≫ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ (ek.hom ▷ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by
  have triLk : 𝟙 (k) ⊗≫ uk.hom ▷ k ⊗≫ k ◁ ek.hom ⊗≫ 𝟙 (k) = 𝟙 (k) := by
    calc 𝟙 (k) ⊗≫ uk.hom ▷ k ⊗≫ k ◁ ek.hom ⊗≫ 𝟙 (k)
        = (λ_ k).inv ≫ (uk.hom ▷ k ≫ (α_ k k' k).hom ≫ k ◁ ek.hom) ≫ (ρ_ k).hom := by bicategory
      _ = 𝟙 (k) := by rw [tri]; bicategory
  have hTail := psiEqXi_tail_abs n6 C7 n4 L5 hLand
  refine Eq.symm ?_
  calc 𝟙 (bX ≫ k ≫ bV) ⊗≫ x1.hom ▷ (k ≫ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ (ek.hom ▷ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m')
      = 𝟙 (bX ≫ k ≫ bV) ⊗≫ x1.hom ▷ (k ≫ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ (ek.hom ▷ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := rfl
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ ((𝟙 (bX) ⊗≫ x1.hom ⊗≫ 𝟙 (a' ≫ g1 ≫ g2 ≫ g3 ≫ k')) ▷ (k ≫ bV)) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ (ek.hom ▷ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by bicategory
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ ((𝟙 (bX) ⊗≫ bX ◁ uk.hom ⊗≫ vs1.hom ▷ k' ⊗≫ 𝟙 (a' ≫ g1 ≫ g2 ≫ g3 ≫ k')) ▷ (k ≫ bV)) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ (ek.hom ▷ bV) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by rw [hx1]
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ bX ◁ (uk.hom ▷ (k ≫ bV)) ⊗≫ ((((vs1.hom) ▷ (k' ≫ k) ≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ (ek.hom)) ▷ bV)) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by bicategory
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ bX ◁ (uk.hom ▷ (k ≫ bV)) ⊗≫ ((((bX ≫ k) ◁ (ek.hom) ≫ (vs1.hom) ▷ (𝟙 A2)) ▷ bV)) ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by rw [← whisker_exchange]
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ (bX ◁ ((𝟙 (k) ⊗≫ uk.hom ▷ k ⊗≫ k ◁ ek.hom ⊗≫ 𝟙 (k)) ▷ bV)) ⊗≫ vs1.hom ▷ bV ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by bicategory
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ (bX ◁ ((𝟙 (k)) ▷ bV)) ⊗≫ vs1.hom ▷ bV ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ a' ◁ (n4.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ bXV) ◁ (L5.hom ▷ m') ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by rw [triLk]
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ vs1.hom ▷ bV ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ (a' ◁ ((𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ n4.hom ▷ h3 ⊗≫ bXV ◁ L5.hom ⊗≫ 𝟙 (bXV)) ▷ m')) ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by bicategory
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ vs1.hom ▷ bV ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ (a' ◁ ((𝟙 (g1 ≫ bVX ≫ h3) ⊗≫ g1 ◁ n6.inv ⊗≫ C7.hom ▷ bXV ⊗≫ 𝟙 (bXV)) ▷ m')) ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by rw [← hTail]
    _ = 𝟙 (bX ≫ k ≫ bV) ⊗≫ vs1.hom ▷ bV ⊗≫ (a' ≫ g1 ≫ g2 ≫ g3) ◁ r4.hom ⊗≫ (a' ≫ g1 ≫ g2) ◁ (s.inv ▷ (h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (u2.inv ▷ (bVX ≫ h2' ≫ h2 ≫ h3 ≫ m')) ⊗≫ (a' ≫ g1 ≫ bVX) ◁ (c2.hom ▷ (h3 ≫ m')) ⊗≫ (a' ≫ g1) ◁ (n6.inv ▷ m') ⊗≫ a' ◁ (C7.hom ▷ (bXV ≫ m')) ⊗≫ 𝟙 (a' ≫ bXV ≫ m') := by bicategory

end Cattrace.PsiEqXiAbstract
