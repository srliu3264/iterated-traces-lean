import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A pentagon pair and its variation along the last letter; the block square of the junction — abstractly

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G1 hand JP for G4,
2026-12-02). One letter per 1-cell and per 2-cell; the facts of the monoidal bicategory enter as hypotheses. `⊙` is the composition of
1-cells in diagrammatic order, `a°`, `l°`, `r°` are the associator and the unitors of the bicategory. Letters common to both theorems:
1-cells `F`, `q₁`, `q₂`, `q₃`, `s`, `g`; a 2-isomorphism `π : F ≅ q₁ ⊙ q₂ ⊙ q₃ ⊙ s` (a "pentagon pair": one letter opened into four); and
`η : 𝟙 ≅ g ⊙ s`, `ε : s ⊙ g ≅ 𝟙`, the unit and the counit of an adjoint equivalence `g ⊣ s`.

* `pentagonUnit_abs π η ε tri` — `π` equals the composite of three cells `F ⟹ q₁ ⊙ q₂ ⊙ q₃ ⊙ s`: the unit `η` behind `F`; then `π` whiskered
  by `g` and by `s`; then the counit `ε` behind `q₁ ⊙ q₂ ⊙ q₃` and before `s`. The last two are the variation of `π` that carries its last
  letter `s` to the source as `g` — the cell `(π ▷ g) ; ((q₁ ⊙ q₂ ⊙ q₃) ◁ ε) : F ⊙ g ⟹ q₁ ⊙ q₂ ⊙ q₃` — whiskered by `s`. Hypothesis `tri`: the
  right triangle identity `(s ◁ η) ; a°⁻¹ ; (ε ▷ s) = r° ; l°⁻¹` of `g ⊣ s`. Proof: one interchange (`whisker_exchange`: `π` past `η`), then
  `tri`.
* `blockSquare_abs N P₀ π η ε X hπ tri` — further letters: 1-cells `f`, `b₁`, `t`, `y`; 2-cells `N : f ⟹ b₁ ⊙ F` and `X : g ⊙ t ⟹ y`; a
  2-isomorphism `P₀ : F ⊙ g ≅ q₁ ⊙ q₂ ⊙ q₃`. Hypotheses: `hπ`, an equation of isomorphisms — `π` is the unit `η` behind `F` followed by `P₀`
  before `s` (the conclusion of `pentagonUnit_abs`, with `P₀` for the variation of `π`); and `tri`, the triangle identity
  `(g ◁ ε⁻¹) ; a°⁻¹ ; (η⁻¹ ▷ g) = r° ; l°⁻¹` (that of the adjunction `s ⊣ g` with unit `ε⁻¹` and counit `η⁻¹`). Conclusion, an equation of
  2-cells `f ⊙ g ⊙ t ⟹ b₁ ⊙ F ⊙ y`: the five cells `N` (before `g ⊙ t`), `P₀` (behind `b₁`, before `t`), `ε⁻¹` (behind `b₁ ⊙ q₁ ⊙ q₂ ⊙ q₃`,
  before `t`), `π⁻¹` (behind `b₁`, before `g ⊙ t`), `X` (behind `b₁ ⊙ F`) compose to the two cells `X` (behind `f`), `N` (before `y`).
  Proof: `π` is replaced by its text `hπ`; `P₀` passes `ε⁻¹` (interchange) and cancels `P₀⁻¹`; `tri` removes `ε⁻¹`, `η⁻¹`; `N` passes `X`
  (interchange).

In both proofs the re-bracketings between the steps are proved by the tactic `bicategory`.

**The applications.** Four 0-cells `S`, `S'`, `R`, `R'` of a braided weak monoidal bicategory, `V = S ⊗ S'`; `a`, `a•` the associator and its
adjoint inverse, `U_X` the identity 1-cell, `b` the braiding. In both applications `F = a•_{S,S',R} ⊗ U_{R'}`, `q₁ = a_{S,S'⊗R,R'}`,
`q₂ = U_S ⊗ a_{S',R,R'}`, `q₃ = a•_{S,S',R⊗R'}`, `s = a•_{V,R,R'}`, `g = a_{V,R,R'}`, `π = pentagonInvPairMirror S S' R R'`,
`η = assocUnit V R R'`, `ε = assocCounit V R R'`.
* `jPrimePentagonUnit` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnitProof`) takes `pentagonUnit_abs` with `tri` the
  landed `assocUnit_assocCounit_right V R R'`.
* `jPrimeBlockSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockSquareProof`) takes `blockSquare_abs` at
  `f = (U_{R'} ⊗ a•_{S,S',R}) ⊙ b_{R',V⊗R}`, `b₁ = b_{R',S⊗(S'⊗R)}`, `t = b_{V,R⊗R'}`,
  `y = (b_{V,R} ⊗ U_{R'}) ⊙ b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`, `N = braidNat (𝟙 R') (assocInv S S' R)`,
  `P₀ = cyclicShiftMirrorPentR0 S S' R R'`, `X = chiStep V R R'`, with `hπ` the theorem `jPrimePentagonUnit S S' R R'` and `tri` the landed
  `assocCounit_inv_assocUnit_inv_right V R R'`.

**Source.** No document states them; they are the bookkeeping of the two applications, separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.JPrimeBlockAbstract

/-- A cell `π : F ≅ q₁ ≫ q₂ ≫ q₃ ≫ s` is the unit `η` of `g ⊣ s` behind `F`, then `π` carried along its last letter (`π ▷ g` and the
counit `ε` behind `q₁ ≫ q₂ ≫ q₃`) before `s`. One interchange and the right triangle identity `tri`. -/
theorem pentagonUnit_abs {C : Type u} [Bicategory.{w, v} C] {x y z c₁ c₂ : C}
    {F : x ⟶ y} {q₁ : x ⟶ c₁} {q₂ : c₁ ⟶ c₂} {q₃ : c₂ ⟶ z} {s : z ⟶ y} {g : y ⟶ z}
    (π : F ≅ q₁ ≫ q₂ ≫ q₃ ≫ s) (η : 𝟙 y ≅ g ≫ s) (ε : s ≫ g ≅ 𝟙 z)
    (tri : s ◁ η.hom ≫ (α_ s g s).inv ≫ ε.hom ▷ s = (ρ_ s).hom ≫ (λ_ s).inv) :
    π.hom =
      𝟙 F ⊗≫ F ◁ η.hom ⊗≫ (π.hom ▷ g) ▷ s ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.hom ▷ s) ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ q₃ ≫ s) := by
  symm
  calc 𝟙 F ⊗≫ F ◁ η.hom ⊗≫ (π.hom ▷ g) ▷ s ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.hom ▷ s) ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ q₃ ≫ s)
      = 𝟙 F ⊗≫ (F ◁ η.hom ≫ π.hom ▷ (g ≫ s)) ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.hom ▷ s) ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ q₃ ≫ s) := by
        bicategory
    _ = 𝟙 F ⊗≫ (π.hom ▷ 𝟙 y ≫ (q₁ ≫ q₂ ≫ q₃ ≫ s) ◁ η.hom) ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.hom ▷ s) ⊗≫
          𝟙 (q₁ ≫ q₂ ≫ q₃ ≫ s) := by
        rw [whisker_exchange π.hom η.hom]
    _ = 𝟙 F ⊗≫ π.hom ⊗≫ (q₁ ≫ q₂ ≫ q₃) ◁ (s ◁ η.hom ≫ (α_ s g s).inv ≫ ε.hom ▷ s) ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ q₃ ≫ s) := by
        bicategory
    _ = π.hom := by
        rw [tri]
        bicategory

/-- If `π` is the unit `η` behind `F` followed by `P₀` before `s` (`hπ`), then behind `b₁` the cells `P₀`, `ε⁻¹`, `π⁻¹` cancel (the
triangle identity `tri` of `s ⊣ g`), and a cell `X` behind `b₁ ≫ F` passes the cell `N` into `b₁ ≫ F` by one interchange. -/
theorem blockSquare_abs {C : Type u} [Bicategory.{w, v} C] {p p' q r z c₁ c₂ : C}
    {f : p ⟶ q} {b₁ : p ⟶ p'} {F : p' ⟶ q} {q₁ : p' ⟶ c₁} {q₂ : c₁ ⟶ c₂} {q₃ : c₂ ⟶ r} {s : r ⟶ q} {g : q ⟶ r}
    {t : r ⟶ z} {y : q ⟶ z}
    (N : f ⟶ b₁ ≫ F) (P₀ : F ≫ g ≅ q₁ ≫ q₂ ≫ q₃) (π : F ≅ q₁ ≫ q₂ ≫ q₃ ≫ s) (η : 𝟙 q ≅ g ≫ s) (ε : s ≫ g ≅ 𝟙 r)
    (X : g ≫ t ⟶ y)
    (hπ : π = (Iso.refl _ ≪⊗≫ whiskerLeftIso F η ≪⊗≫ whiskerRightIso P₀ s ≪⊗≫ Iso.refl _ : F ≅ q₁ ≫ q₂ ≫ q₃ ≫ s))
    (tri : g ◁ ε.inv ≫ (α_ g s g).inv ≫ η.inv ▷ g = (ρ_ g).hom ≫ (λ_ g).inv) :
    𝟙 (f ≫ g ≫ t) ⊗≫ N ▷ (g ≫ t) ⊗≫ b₁ ◁ (P₀.hom ▷ t) ⊗≫ (b₁ ≫ q₁ ≫ q₂ ≫ q₃) ◁ (ε.inv ▷ t) ⊗≫
        b₁ ◁ (π.inv ▷ (g ≫ t)) ⊗≫ (b₁ ≫ F) ◁ X ⊗≫ 𝟙 (b₁ ≫ F ≫ y) =
      𝟙 (f ≫ g ≫ t) ⊗≫ f ◁ X ⊗≫ N ▷ y ⊗≫ 𝟙 (b₁ ≫ F ≫ y) := by
  subst hπ
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (f ≫ g ≫ t) ⊗≫ N ▷ (g ≫ t) ⊗≫
          b₁ ◁ (P₀.hom ▷ (𝟙 r ≫ t) ≫ (q₁ ≫ q₂ ≫ q₃) ◁ (ε.inv ▷ t)) ⊗≫
          b₁ ◁ ((P₀.inv ▷ s) ▷ (g ≫ t)) ⊗≫ b₁ ◁ ((F ◁ η.inv) ▷ (g ≫ t)) ⊗≫ (b₁ ≫ F) ◁ X ⊗≫ 𝟙 (b₁ ≫ F ≫ y) := by
        bicategory
    _ = 𝟙 (f ≫ g ≫ t) ⊗≫ N ▷ (g ≫ t) ⊗≫
          b₁ ◁ ((F ≫ g) ◁ (ε.inv ▷ t) ≫ P₀.hom ▷ ((s ≫ g) ≫ t)) ⊗≫
          b₁ ◁ ((P₀.inv ▷ s) ▷ (g ≫ t)) ⊗≫ b₁ ◁ ((F ◁ η.inv) ▷ (g ≫ t)) ⊗≫ (b₁ ≫ F) ◁ X ⊗≫ 𝟙 (b₁ ≫ F ≫ y) := by
        rw [whisker_exchange P₀.hom (ε.inv ▷ t)]
    _ = 𝟙 (f ≫ g ≫ t) ⊗≫ N ▷ (g ≫ t) ⊗≫ (b₁ ≫ F ≫ g) ◁ (ε.inv ▷ t) ⊗≫
          b₁ ◁ ((P₀.hom ≫ P₀.inv) ▷ ((s ≫ g) ≫ t)) ⊗≫ b₁ ◁ ((F ◁ η.inv) ▷ (g ≫ t)) ⊗≫ (b₁ ≫ F) ◁ X ⊗≫
          𝟙 (b₁ ≫ F ≫ y) := by
        bicategory
    _ = 𝟙 (f ≫ g ≫ t) ⊗≫ N ▷ (g ≫ t) ⊗≫
          (b₁ ≫ F) ◁ ((g ◁ ε.inv ≫ (α_ g s g).inv ≫ η.inv ▷ g) ▷ t) ⊗≫ (b₁ ≫ F) ◁ X ⊗≫ 𝟙 (b₁ ≫ F ≫ y) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (f ≫ g ≫ t) ⊗≫ (N ▷ (g ≫ t) ≫ (b₁ ≫ F) ◁ X) ⊗≫ 𝟙 (b₁ ≫ F ≫ y) := by
        rw [tri]
        bicategory
    _ = 𝟙 (f ≫ g ≫ t) ⊗≫ (f ◁ X ≫ N ▷ y) ⊗≫ 𝟙 (b₁ ≫ F ≫ y) := by
        rw [whisker_exchange N X]
    _ = _ := by
        bicategory

end Cattrace.JPrimeBlockAbstract
