import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Interchange of two 2-cells out of, or into, the unit 1-cell

DAG node `lem_unit_cell_interchange`. In a bicategory, two 2-cells whose source is the unit 1-cell
`𝟙 a`, say `η₁ : 𝟙 a ⟶ f ≫ g` and `η₂ : 𝟙 a ⟶ h ≫ k`, can be applied in either order: the composite
"first `η₂`, then `η₁` whiskered onto the left" equals "first `η₁`, then `η₂` whiskered into the
middle", up to the unitors and associators that the typing requires (`unitCells_interchange`).
Dually, two 2-cells into the unit 1-cell, `ε₁ : k ≫ h ⟶ 𝟙 a` and `ε₂ : g ≫ f ⟶ 𝟙 a`, can be applied
in either order (`counitCells_interchange`). Both are the interchange law
`CategoryTheory.Bicategory.whisker_exchange` (`η ▷ h ≫ g ◁ θ = f ◁ θ ≫ η ▷ i`, the paper's
"conditions on the bicategory", DAG node `mathlib_whisker_exchange`) applied to the two 2-cells,
conjugated by coherence isomorphisms, together with `l_{U_a} = r_{U_a}`.

## Source

Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Theorem 5.5, lines 942-951, and
Figure 5.6 (`II-main_umbra_diagram.tex`): the two regions of the diagram that the text does not
single out, with vertices `⟨⟨U_A⟩, ⟨⟨N ⊙ N*⟩, ⟨⟨*M ⊙ M⟩, ⟨⟨*M ⊙ M ⊙ N ⊙ N*⟩` (two 2-cells out of
`U_A`, the units `η_M`, `η_N`) and `⟨N* ⊙ N ⊙ M ⊙ *M⟩⟩, ⟨N* ⊙ N⟩⟩, ⟨M ⊙ *M⟩⟩, ⟨U_A⟩⟩` (two 2-cells into
`U_A`, the counits `ε_N`, `ε_M`); DAG node `thm_main_umbra`, steps 8 and 12, which prove them by
"naturality of `a`, `l`, `r`, the interchange law, `l_{U_A} = r_{U_A}` and coherence". Here the
coherence bookkeeping is Mathlib's `bicategory` tactic (coherence plus naturality of the structural
2-cells); the one step it cannot do, the interchange of the two atoms, is `whisker_exchange`.

## Translation

The paper's `M ⊙ N` ("`M` then `N`") is `M ≫ N`, `U_a` is `𝟙 a`, `a`, `l`, `r` are `α_`, `λ_`,
`ρ_`, whiskerings are `◁`, `▷`, and composition is diagrammatic, `f ≫ g` = "`f` then `g`". In
Theorem 5.5 the 1-cells are `f = *M`, `g = M`, `h = N`, `k = N*` with `η₁ = η_M`, `η₂ = η_N`,
`ε₁ = ε_N`, `ε₂ = ε_M`, all in `B(A, A)`; the lemmas are stated for arbitrary 0-cells.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Two 2-cells out of the unit 1-cell interchange (DAG node `lem_unit_cell_interchange`, part (a);
Campbell–Ponto, Figure 5.6, the region with vertices `⟨⟨U_A⟩, ⟨⟨N ⊙ N*⟩, ⟨⟨*M ⊙ M⟩,
⟨⟨*M ⊙ M ⊙ N ⊙ N*⟩`, DAG node `thm_main_umbra` step 8): for `η₁ : 𝟙 a ⟶ f ≫ g` and
`η₂ : 𝟙 a ⟶ h ≫ k`, as 2-cells `𝟙 a ⟶ f ≫ ((g ≫ h) ≫ k)`,

`η₂ ; (l_h⁻¹ ▷ k) ; ((η₁ ▷ h) ▷ k) ; (a_{f,g,h} ▷ k) ; a_{f, g ⊙ h, k} = η₁ ; (f ◁ r_g⁻¹) ; (f ◁ (g ◁ η₂)) ; (f ◁ a_{g,h,k}⁻¹)`.

Proof: both sides are `l_{U_a}⁻¹ = r_{U_a}⁻¹` followed by the two 2-cells applied to disjoint
factors of `U_a ⊙ U_a`, then coherence; the left side has `U_a ◁ η₂` then `η₁ ▷ (h ⊙ k)`, the right
side `η₁ ▷ U_a` then `(f ⊙ g) ◁ η₂`, and these agree by the interchange law `whisker_exchange`. The
structural isomorphisms are moved by naturality and compared by coherence (`bicategory`). -/
@[reassoc]
theorem unitCells_interchange {f : a ⟶ b} {g : b ⟶ a} {h : a ⟶ c} {k : c ⟶ a}
    (η₁ : 𝟙 a ⟶ f ≫ g) (η₂ : 𝟙 a ⟶ h ≫ k) :
    η₂ ≫ (λ_ h).inv ▷ k ≫ (η₁ ▷ h) ▷ k ≫ (α_ f g h).hom ▷ k ≫ (α_ f (g ≫ h) k).hom =
      η₁ ≫ f ◁ (ρ_ g).inv ≫ f ◁ (g ◁ η₂) ≫ f ◁ (α_ g h k).inv := by
  calc
    _ = (λ_ (𝟙 a)).inv ≫ (𝟙 a ◁ η₂ ≫ η₁ ▷ (h ≫ k)) ≫ (α_ f g (h ≫ k)).hom ≫
          f ◁ (α_ g h k).inv := by
      bicategory
    _ = (λ_ (𝟙 a)).inv ≫ (η₁ ▷ 𝟙 a ≫ (f ≫ g) ◁ η₂) ≫ (α_ f g (h ≫ k)).hom ≫
          f ◁ (α_ g h k).inv := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

/-- Two 2-cells into the unit 1-cell interchange (DAG node `lem_unit_cell_interchange`, part (b);
Campbell–Ponto, Figure 5.6, the region with vertices `⟨N* ⊙ N ⊙ M ⊙ *M⟩⟩, ⟨N* ⊙ N⟩⟩, ⟨M ⊙ *M⟩⟩,
⟨U_A⟩⟩`, DAG node `thm_main_umbra` step 12): for `ε₁ : k ≫ h ⟶ 𝟙 a` and `ε₂ : g ≫ f ⟶ 𝟙 a`, as
2-cells `(k ≫ (h ≫ g)) ≫ f ⟶ 𝟙 a`,

`a_{k, h ⊙ g, f} ; (k ◁ a_{h,g,f}) ; (k ◁ (h ◁ ε₂)) ; (k ◁ r_h) ; ε₁ = (a_{k,h,g}⁻¹ ▷ f) ; ((ε₁ ▷ g) ▷ f) ; (l_g ▷ f) ; ε₂`.

Proof: the mirror image of `unitCells_interchange`: both sides are coherence, then the two 2-cells
applied to disjoint factors, then `l_{U_a} = r_{U_a}`; the left side has `(k ⊙ h) ◁ ε₂` then
`ε₁ ▷ U_a`, the right side `ε₁ ▷ (g ⊙ f)` then `U_a ◁ ε₂`, which agree by `whisker_exchange`; the
structural isomorphisms are handled by `bicategory`. -/
@[reassoc]
theorem counitCells_interchange {f : b ⟶ a} {g : a ⟶ b} {h : c ⟶ a} {k : a ⟶ c}
    (ε₁ : k ≫ h ⟶ 𝟙 a) (ε₂ : g ≫ f ⟶ 𝟙 a) :
    (α_ k (h ≫ g) f).hom ≫ k ◁ (α_ h g f).hom ≫ k ◁ (h ◁ ε₂) ≫ k ◁ (ρ_ h).hom ≫ ε₁ =
      (α_ k h g).inv ▷ f ≫ (ε₁ ▷ g) ▷ f ≫ (λ_ g).hom ▷ f ≫ ε₂ := by
  calc
    _ = (α_ k (h ≫ g) f).hom ≫ k ◁ (α_ h g f).hom ≫ (α_ k h (g ≫ f)).inv ≫
          ((k ≫ h) ◁ ε₂ ≫ ε₁ ▷ 𝟙 a) ≫ (λ_ (𝟙 a)).hom := by
      bicategory
    _ = (α_ k (h ≫ g) f).hom ≫ k ◁ (α_ h g f).hom ≫ (α_ k h (g ≫ f)).inv ≫
          (ε₁ ▷ (g ≫ f) ≫ 𝟙 a ◁ ε₂) ≫ (λ_ (𝟙 a)).hom := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

end CategoryTheory.Bicategory
