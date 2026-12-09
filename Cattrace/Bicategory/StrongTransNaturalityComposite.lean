import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# The naturality 2-cell of a strong transformation at a composite 1-cell

DAG node `lem_strong_trans_naturality_composite` (not in the paper: a standard consequence of the
axioms of a pseudonatural transformation, used wherever Campbell–Ponto "move a block past a strand"
for a block that is a composite of boxes; `def_shadow_rearrangement_either_side` (k1)-(k5),
`lem_shadow_three_block_openings_agree` S2, S5, S6).

For a strong transformation `σ : F ⟶ G` between pseudofunctors `F, G : A ⥤ᵖ C`
(`CategoryTheory.Pseudofunctor.StrongTrans`, with `σ.naturality f : F.map f ≫ σ.app b ≅ σ.app a ≫ G.map f`)
and a bracketed composite `w` of 1-cells `f₁ ⊙ ⋯ ⊙ fₙ`, the *iterated naturality 2-cell* `σ^{(w)}` is
defined recursively: `σ_{f}` for a single factor, and for `w = w₁ ⊙ w₂` the pasting of `σ^{(w₁)}` and
`σ^{(w₂)}` with the composition constraints of `F` and `G`,
`(F.mapComp ▷ σ) ; a° ; (F w₁ ◁ σ^{(w₂)}) ; a°⁻¹ ; (σ^{(w₁)} ▷ G w₂) ; a° ; (σ ◁ G.mapComp⁻¹)` —
the right-hand side of Mathlib's axiom `StrongTrans.naturality_comp`. The claims: (1) `σ^{(w)}` is the
naturality 2-cell of `σ` at the composite 1-cell `w` itself, for every bracketing; hence (1') two
bracketings of one word are related through the rebracketing isomorphism, and (2) `σ^{(w)}` is natural in
each factor.

## Lean form

Bracketings are the binary trees `Cattrace.Pseudofunctor.StrongTrans.Word a b` of composable 1-cells,
with evaluation `Word.eval` (the composite 1-cell, bracketed as the tree says) and the iterated cell
`StrongTrans.iterNat σ w`. The three claims are `iterNat_eq` (claim (1), by induction on the tree with
`naturality_comp_hom`), and `iterNat_naturality` (claims (1') and (2) together: for *any* 2-cell
`η : w.eval ⟶ w'.eval` of `A`, `F.map₂ η ▷ σ ≫ σ^{(w')} = σ^{(w)} ≫ σ ◁ G.map₂ η`, by `iterNat_eq` and
`naturality_naturality`); the rebracketing isomorphism of (1') and the whiskered factor 2-cell of (2)
are instances of `η`. The binary and ternary cases the users meet are spelled out as corollaries
(`iterNat_comp_of_of`, `iterNat_assoc`, `iterNat_whiskerRight_factor`, `iterNat_whiskerLeft_factor`).
The node's alternative route for (1'), through `Pseudofunctor.map₂_associator`, is not needed.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor.StrongTrans

open CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A bracketed composite (binary tree) of composable 1-cells of `A` from `a` to `b`: the node's
"bracketing `w` of the word `f₁ ⊙ ⋯ ⊙ fₙ`" (`n ≥ 1`). -/
inductive Word : A → A → Type (max u₁ v₁)
  /-- A single 1-cell. -/
  | of {a b : A} (f : a ⟶ b) : Word a b
  /-- The composite `w₁ ⊙ w₂` of two bracketed words. -/
  | comp {a b c : A} (w₁ : Word a b) (w₂ : Word b c) : Word a c

namespace Word

variable {a b c : A}

/-- The composite 1-cell of a bracketed word, bracketed as the tree says. -/
def eval : ∀ {a b : A}, Word a b → (a ⟶ b)
  | _, _, of f => f
  | _, _, comp w₁ w₂ => w₁.eval ≫ w₂.eval

@[simp] theorem eval_of (f : a ⟶ b) : (of f).eval = f := rfl

@[simp] theorem eval_comp (w₁ : Word a b) (w₂ : Word b c) : (comp w₁ w₂).eval = w₁.eval ≫ w₂.eval :=
  rfl

end Word

variable {F G : A ⥤ᵖ C} (σ : StrongTrans F G)

/-- The iterated naturality 2-cell `σ^{(w)} : F(w) ⊙ σ_{b} ⟶ σ_{a} ⊙ G(w)` of the node: `σ_f` at a single
factor, and at `w₁ ⊙ w₂` the pasting
`(F.mapComp ▷ σ) ; a° ; (F w₁ ◁ σ^{(w₂)}) ; a°⁻¹ ; (σ^{(w₁)} ▷ G w₂) ; a° ; (σ ◁ G.mapComp⁻¹)`
of the cells at the two halves with the composition constraints of `F` and `G` (the right-hand side of
`StrongTrans.naturality_comp_hom`). -/
def iterNat : ∀ {a b : A} (w : Word a b), F.map w.eval ≫ σ.app b ⟶ σ.app a ≫ G.map w.eval
  | _, _, .of f => (σ.naturality f).hom
  | _, _, .comp w₁ w₂ =>
      (F.mapComp w₁.eval w₂.eval).hom ▷ σ.app _ ≫ (α_ _ _ _).hom ≫
        F.map w₁.eval ◁ iterNat w₂ ≫ (α_ _ _ _).inv ≫ iterNat w₁ ▷ G.map w₂.eval ≫
        (α_ _ _ _).hom ≫ σ.app _ ◁ (G.mapComp w₁.eval w₂.eval).inv

variable {a b c d : A}

@[simp] theorem iterNat_of (f : a ⟶ b) : iterNat σ (.of f) = (σ.naturality f).hom := rfl

theorem iterNat_comp (w₁ : Word a b) (w₂ : Word b c) :
    iterNat σ (.comp w₁ w₂) =
      (F.mapComp w₁.eval w₂.eval).hom ▷ σ.app c ≫ (α_ _ _ _).hom ≫
        F.map w₁.eval ◁ iterNat σ w₂ ≫ (α_ _ _ _).inv ≫ iterNat σ w₁ ▷ G.map w₂.eval ≫
        (α_ _ _ _).hom ≫ σ.app a ◁ (G.mapComp w₁.eval w₂.eval).inv := rfl

/-- Claim (1) of the node: the iterated naturality 2-cell at any bracketing `w` is the naturality
2-cell of `σ` at the composite 1-cell `w.eval` itself. Induction on `w`: at a single factor by
definition; at `w₁ ⊙ w₂` by Mathlib's axiom `StrongTrans.naturality_comp` (in the form
`naturality_comp_hom`) and the two induction hypotheses. -/
@[simp] theorem iterNat_eq : ∀ {a b : A} (w : Word a b), iterNat σ w = (σ.naturality w.eval).hom
  | _, _, .of _ => rfl
  | _, _, .comp w₁ w₂ => by
      rw [iterNat_comp, iterNat_eq w₁, iterNat_eq w₂]
      exact (σ.naturality_comp_hom w₁.eval w₂.eval).symm

/-- Claims (1') and (2) of the node at once: for any 2-cell `η : w.eval ⟶ w'.eval` between the
composites of two bracketed words (the rebracketing isomorphism `ā`, a composite of associators of
`A`, for (1'); the whiskered 2-cell `1 ⊙ ⋯ ⊙ αᵢ ⊙ ⋯ ⊙ 1` of one factor for (2)),
`(F(η) ▷ σ) ; σ^{(w')} = σ^{(w)} ; (σ ◁ G(η))`. By `iterNat_eq` and Mathlib's axiom
`StrongTrans.naturality_naturality`. -/
theorem iterNat_naturality {w w' : Word a b} (η : w.eval ⟶ w'.eval) :
    F.map₂ η ▷ σ.app b ≫ iterNat σ w' = iterNat σ w ≫ σ.app a ◁ G.map₂ η := by
  rw [iterNat_eq, iterNat_eq]
  exact σ.naturality_naturality η

/-- The iterated cell of the inverse 2-cell direction is not needed: `iterNat` is invertible, being
the `hom` of `σ.naturality w.eval`. -/
instance iterNat_isIso (w : Word a b) : IsIso (iterNat σ w) := by
  rw [iterNat_eq]; infer_instance

/-! ### The cases the users meet -/

/-- The binary case, the pasting form of `StrongTrans.naturality_comp`: `σ_{f ⊙ g}` equals the pasting
of `σ_f` and `σ_g` with the composition constraints. -/
theorem iterNat_comp_of_of (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapComp f g).hom ▷ σ.app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (σ.naturality g).hom ≫
        (α_ _ _ _).inv ≫ (σ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom ≫
        σ.app a ◁ (G.mapComp f g).inv =
      (σ.naturality (f ≫ g)).hom :=
  iterNat_eq σ (.comp (.of f) (.of g))

/-- The ternary case, independence of the bracketing (claim (1')): the pastings for `(f ⊙ g) ⊙ h` and
`f ⊙ (g ⊙ h)` are related through the associator `a°_{f,g,h}` of `A`, carried by `F` and `G`. -/
theorem iterNat_assoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).hom ▷ σ.app d ≫ iterNat σ (.comp (.of f) (.comp (.of g) (.of h))) =
      iterNat σ (.comp (.comp (.of f) (.of g)) (.of h)) ≫ σ.app a ◁ G.map₂ (α_ f g h).hom :=
  iterNat_naturality σ (w := .comp (.comp (.of f) (.of g)) (.of h))
    (w' := .comp (.of f) (.comp (.of g) (.of h))) (α_ f g h).hom

/-- Claim (2) for a 2-cell in the first factor of a binary composite. -/
theorem iterNat_whiskerRight_factor {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    F.map₂ (η ▷ g) ▷ σ.app c ≫ iterNat σ (.comp (.of f') (.of g)) =
      iterNat σ (.comp (.of f) (.of g)) ≫ σ.app a ◁ G.map₂ (η ▷ g) :=
  iterNat_naturality σ (w := .comp (.of f) (.of g)) (w' := .comp (.of f') (.of g)) (η ▷ g)

/-- Claim (2) for a 2-cell in the second factor of a binary composite. -/
theorem iterNat_whiskerLeft_factor (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    F.map₂ (f ◁ η) ▷ σ.app c ≫ iterNat σ (.comp (.of f) (.of g')) =
      iterNat σ (.comp (.of f) (.of g)) ≫ σ.app a ◁ G.map₂ (f ◁ η) :=
  iterNat_naturality σ (w := .comp (.of f) (.of g)) (w' := .comp (.of f) (.of g')) (f ◁ η)

end Cattrace.Pseudofunctor.StrongTrans
