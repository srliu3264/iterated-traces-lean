import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A cell opened by a unit and closed by the counit behind a chain of cells, abstractly

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand pb for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G2/peelback_pb/g4loan/gen/gen_thetaL.py`, every step of the proof
being two `calc` lines). One letter per 1-cell and per 2-isomorphism. The only application is `thetaL_eq_psi`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThetaLPsi`). There, for four
0-cells `R`, `R'`, `S`, `S'` and `Z = R' ⊗ S`, with `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `U_W` the identity
1-cell and `ν` the syllepsis, the letters are (read off the types of the cells that the application passes):

`bQ = b_{Z,S'⊗R}`, `a₁ = a_{S',R,Z}`, `f = b_{S',R⊗Z}`, `a = a_{R,Z,S'}`, `a' = a•_{R,Z,S'}`, `t = (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',S⊗S'}`,
`i₁ = a•_{Z,S',R}`, `x₁ = b_{Z,S'} ⊗ U_R`, `a₂ = a_{S',Z,R}`, `x₂ = U_{S'} ⊗ b_{Z,R}`, `i₃ = a•_{S',R,Z}`, `x₃ = b_{S',R} ⊗ U_Z`,
`a₃ = a_{R,S',Z}`, `x₄ = U_R ⊗ b_{S',Z}`, `i₂ = a•_{S',Z,R}`, `y = b_{S'⊗Z,R}`, `i₄ = a•_{R,S',Z}`, `x₅ = b_{S',Z} ⊗ U_R`, `y₂ = b_{Z⊗S',R}`;

* `c₁ : bQ ⊙ a₁ ≅ i₁ ⊙ x₁ ⊙ a₂ ⊙ x₂` and `θ : f ⊙ a ≅ i₃ ⊙ x₃ ⊙ a₃ ⊙ x₄` — the hexagon modification `R` with its first letter carried to the
  target (`varSrcFirst (assocCounit …) (hexR …)`, at `(Z, S', R)` and at `(S', R, Z)`);
* `ψ : f ≅ i₃ ⊙ x₃ ⊙ a₃ ⊙ x₄ ⊙ a'` — the cell `θ` with its last source letter `a` carried to the target as `a'`
  (`varSrcLast (assocUnit R Z S') θ`);
* `h : x₂ ⊙ i₃ ⊙ x₃ ≅ i₂ ⊙ y ⊙ i₄` — the inverse of the hexagon modification `S` at `(S', Z, R)`; `u : a₂ ⊙ i₂ ≅ 𝟙` — the inverse of the
  unit of `a_{S',Z,R}`; `k : i₄ ⊙ a₃ ≅ 𝟙` — the counit of `a_{R,S',Z}`;
* `n : y ⊙ x₄ ≅ x₅ ⊙ y₂` — the inverse of the pseudonaturality square of `b` at `(b_{S',Z}, U_R)`; `s : x₁ ⊙ x₅ ≅ 𝟙` — the syllepsis
  `ν_{Z,S'}` under `− ⊗ U_R`; `ε : a' ⊙ a ≅ 𝟙` — the counit of `a_{R,Z,S'}`.

The theorem:

* `thetaLPsi_abs`: on the word `bQ ⊙ a₁ ⊙ f ⊙ a ⊙ t`, the chain `c₁, ψ, h, u, k, n, s` (each cell whiskered by the letters around it; `ψ`
  acts on `f` and leaves `a'` in front of `a ⊙ t`) followed by `ε` is the chain `c₁, θ, h, u, k, n, s`, in which `θ` acts on `f ⊙ a` — given
  the hypothesis `hV`: on the word `f ⊙ a`, the cell `ψ ▷ a` followed by `ε` behind `i₃ ⊙ x₃ ⊙ a₃ ⊙ x₄` is `θ`. Proof: the five cells
  `h, u, k, n, s` act on letters in front of `a'`, so `ε` passes before them (one interchange); then `hV`.

The hypothesis and the two sides are chains `𝟙 ⊗≫ … ⊗≫ 𝟙` of whiskered cells; the tactic `bicategory` proves the re-bracketings.

**Source.** No document states it; it is the bookkeeping of `thetaL_eq_psi`, separated from the monoidal bicategory so that each step
elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ThetaLPsiAbstract

theorem thetaLPsi_abs {C : Type u} [Bicategory.{w, v} C]
    {A₀ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ C₁ C₂ : C}
    {bQ : A₀ ⟶ A₁}
    {a₁ : A₁ ⟶ A₂}
    {f : A₂ ⟶ A₃}
    {a : A₃ ⟶ A₄}
    {t : A₄ ⟶ A₅}
    {i₁ : A₀ ⟶ B₁}
    {x₁ : B₁ ⟶ B₂}
    {a₂ : B₂ ⟶ B₃}
    {x₂ : B₃ ⟶ A₂}
    {i₃ : A₂ ⟶ A₁}
    {x₃ : A₁ ⟶ C₁}
    {a₃ : C₁ ⟶ C₂}
    {x₄ : C₂ ⟶ A₄}
    {a' : A₄ ⟶ A₃}
    {i₂ : B₃ ⟶ B₂}
    {y : B₂ ⟶ C₂}
    {i₄ : C₂ ⟶ C₁}
    {x₅ : B₂ ⟶ B₁}
    {y₂ : B₁ ⟶ A₄}
    (c₁ : bQ ≫ a₁ ≅ i₁ ≫ x₁ ≫ a₂ ≫ x₂)
    (θ : f ≫ a ≅ i₃ ≫ x₃ ≫ a₃ ≫ x₄)
    (ψ : f ≅ i₃ ≫ x₃ ≫ a₃ ≫ x₄ ≫ a')
    (h : x₂ ≫ i₃ ≫ x₃ ≅ i₂ ≫ y ≫ i₄)
    (u : a₂ ≫ i₂ ≅ 𝟙 B₂)
    (k : i₄ ≫ a₃ ≅ 𝟙 C₂)
    (n : y ≫ x₄ ≅ x₅ ≫ y₂)
    (s : x₁ ≫ x₅ ≅ 𝟙 B₁)
    (ε : a' ≫ a ≅ 𝟙 A₄)
    (hV : (𝟙 (f ≫ a) ⊗≫ ψ.hom ▷ (a) ⊗≫ (i₃ ≫ x₃ ≫ a₃ ≫ x₄) ◁ ε.hom ⊗≫ 𝟙 (i₃ ≫ x₃ ≫ a₃ ≫ x₄) : f ≫ a ⟶ i₃ ≫ x₃ ≫ a₃ ≫ x₄) = 𝟙 (f ≫ a) ⊗≫ θ.hom ⊗≫ 𝟙 (i₃ ≫ x₃ ≫ a₃ ≫ x₄)) :
    (𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ (ψ.hom ▷ (a ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ y) ◁ (k.hom ▷ (x₄ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (n.hom ▷ (a' ≫ a ≫ t)) ⊗≫ (i₁) ◁ (s.hom ▷ (y₂ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ y₂) ◁ (ε.hom ▷ (t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) : bQ ≫ a₁ ≫ f ≫ a ≫ t ⟶ i₁ ≫ y₂ ≫ t) =
      𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ (θ.hom ▷ (t)) ⊗≫ (i₁ ≫ x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ y) ◁ (k.hom ▷ (x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (n.hom ▷ (t)) ⊗≫ (i₁) ◁ (s.hom ▷ (y₂ ≫ t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) := by
  calc 𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ (ψ.hom ▷ (a ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ y) ◁ (k.hom ▷ (x₄ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (n.hom ▷ (a' ≫ a ≫ t)) ⊗≫ (i₁) ◁ (s.hom ▷ (y₂ ≫ a' ≫ a ≫ t)) ⊗≫ (i₁ ≫ y₂) ◁ (ε.hom ▷ (t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t)
      = 𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ (ψ.hom ▷ (a ≫ t)) ⊗≫ (i₁) ◁ (((𝟙 (x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄) ⊗≫ (x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄)) ⊗≫ (x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄)) ⊗≫ (x₁ ≫ y) ◁ (k.hom ▷ (x₄)) ⊗≫ (x₁) ◁ n.hom ⊗≫ s.hom ▷ (y₂) ⊗≫ 𝟙 (y₂) : x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄ ⟶ y₂) ▷ (a' ≫ a) ≫ (y₂) ◁ ε.hom) ▷ (t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) := by bicategory
    _ = 𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ (ψ.hom ▷ (a ≫ t)) ⊗≫ (i₁) ◁ (((x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄) ◁ ε.hom ≫ (𝟙 (x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄) ⊗≫ (x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄)) ⊗≫ (x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄)) ⊗≫ (x₁ ≫ y) ◁ (k.hom ▷ (x₄)) ⊗≫ (x₁) ◁ n.hom ⊗≫ s.hom ▷ (y₂) ⊗≫ 𝟙 (y₂) : x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄ ⟶ y₂) ▷ (𝟙 A₄)) ▷ (t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) := by rw [← whisker_exchange (𝟙 (x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄) ⊗≫ (x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄)) ⊗≫ (x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄)) ⊗≫ (x₁ ≫ y) ◁ (k.hom ▷ (x₄)) ⊗≫ (x₁) ◁ n.hom ⊗≫ s.hom ▷ (y₂) ⊗≫ 𝟙 (y₂) : x₁ ≫ a₂ ≫ x₂ ≫ i₃ ≫ x₃ ≫ a₃ ≫ x₄ ⟶ y₂) ε.hom]
    _ = 𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ ((𝟙 (f ≫ a) ⊗≫ ψ.hom ▷ (a) ⊗≫ (i₃ ≫ x₃ ≫ a₃ ≫ x₄) ◁ ε.hom ⊗≫ 𝟙 (i₃ ≫ x₃ ≫ a₃ ≫ x₄)) ▷ (t)) ⊗≫ (i₁ ≫ x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ y) ◁ (k.hom ▷ (x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (n.hom ▷ (t)) ⊗≫ (i₁) ◁ (s.hom ▷ (y₂ ≫ t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) := by bicategory
    _ = 𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ ((𝟙 (f ≫ a) ⊗≫ θ.hom ⊗≫ 𝟙 (i₃ ≫ x₃ ≫ a₃ ≫ x₄)) ▷ (t)) ⊗≫ (i₁ ≫ x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ y) ◁ (k.hom ▷ (x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (n.hom ▷ (t)) ⊗≫ (i₁) ◁ (s.hom ▷ (y₂ ≫ t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) := by rw [hV]
    _ = 𝟙 (bQ ≫ a₁ ≫ f ≫ a ≫ t) ⊗≫ c₁.hom ▷ (f ≫ a ≫ t) ⊗≫ (i₁ ≫ x₁ ≫ a₂ ≫ x₂) ◁ (θ.hom ▷ (t)) ⊗≫ (i₁ ≫ x₁ ≫ a₂) ◁ (h.hom ▷ (a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (u.hom ▷ (y ≫ i₄ ≫ a₃ ≫ x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁ ≫ y) ◁ (k.hom ▷ (x₄ ≫ t)) ⊗≫ (i₁ ≫ x₁) ◁ (n.hom ▷ (t)) ⊗≫ (i₁) ◁ (s.hom ▷ (y₂ ≫ t)) ⊗≫ 𝟙 (i₁ ≫ y₂ ≫ t) := by bicategory

end Cattrace.ThetaLPsiAbstract
