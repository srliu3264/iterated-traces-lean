import Cattrace.Monoidal.Multiplication
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Joyal–Street's Proposition 3: a multiplication induces a braiding

Let `(φ, φ_2, φ_0, λ, ρ)` be a multiplication on a monoidal category `(M, ⊗, 1, a, l, r)`
(`Cattrace.Multiplication`, DAG node `cheng_gurski_defn_2`). For objects `A, B` the *Joyal–Street
braiding of `φ`* is the six-factor composite

`c^φ_{A,B} : A ⊗ B --ρ_A⁻¹ ⊗ λ_B⁻¹--> φ(A, 1) ⊗ φ(1, B) --φ_{2,(A,1),(1,B)}--> φ(A ⊗ 1, 1 ⊗ B)
--φ(r_A, l_B)--> φ(A, B) --φ(l_A⁻¹, r_B⁻¹)--> φ(1 ⊗ A, B ⊗ 1) --φ_{2,(1,B),(A,1)}⁻¹-->
φ(1, B) ⊗ φ(A, 1) --λ_B ⊗ ρ_A--> B ⊗ A`,

and the proposition says that `c^φ` is a braiding on `M`: it is natural in `A` and `B` (N) and
satisfies the two hexagon identities (H1), (H2). DAG node `joyal_street_prop_3`.

Source: Joyal–Street, *Braided monoidal categories*, Macquarie Math. Reports 860081 (1986), §3
"Multiplications on monoidal categories", Proposition 3, printed p. 14 (PDF p. 23;
`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` lines 979-996), proof on
pp. 14-15: "Since each arrow in the definition of c is a natural isomorphism, it remains to prove
B1, B2. The following diagram proves B1 for V strict monoidal. We leave it to the reader to modify
the diagram in the general case" (a pasting of the axioms MF3 and P1 and of naturality squares;
"B2 similar"). Restated without proof as Cheng–Gurski, *The periodic table of n-categories for low
dimensions II*, Proposition labeled `jsprop` (`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex`
lines 751-759; 0706.2307.pdf p. 22).

## Conventions (the node's, kept deliberately)

Maps compose diagrammatically, `f ≫ g` = "`f` then `g`". `λ_A = m.lambda.hom.app A : φ(1, A) ⟶ A`
and `ρ_A = m.rho.hom.app A : φ(A, 1) ⟶ A` point towards the identity (Cheng–Gurski's direction);
Joyal–Street's `λ_A : A ≅ φ(I, A)`, `ρ_A : A ≅ φ(A, I)` are their inverses. `φ_2 = μ m.φ`,
`φ_2⁻¹ = δ m.φ`, `φ_0 = ε m.φ`; `M × M` carries the componentwise monoidal structure
(`prodMonoidal`), so `(A, 1) ⊗ (1, B) = (A ⊗ 1, 1 ⊗ B)`, and a morphism of `M × M` is written
`f ×ₘ g`. Joyal–Street's own diagram passes through `φ(B, A)`: in these conventions it is
`c^{JS}_{A,B} = (λ_A⁻¹ ⊗ ρ_B⁻¹) ≫ φ_{2,(1,A),(B,1)} ≫ φ(l_B, r_A) ≫ φ(r_B⁻¹, l_A⁻¹) ≫
φ_{2,(B,1),(1,A)}⁻¹ ≫ (ρ_B ⊗ λ_A)`, the Joyal–Street braiding of the opposite multiplication
`φ^op(A, B) = φ(B, A)` (DAG node `lem_opposite_multiplication_braiding`). The composite `c^φ` of
this module passes through `φ(A, B)` instead: it is Joyal–Street's braiding of `φ^op`, and the
proof is Joyal–Street's diagram with the two arguments of `φ` exchanged. It is kept because
`def_unit_endomorphism_symmetry` (2) defines the symmetry `γ` of `B(I, I)` by it (with `⊗ := ⊙`,
`c^φ_{X,Y}` is literally `γ_{X,Y}`). Each of `c^φ`, `c^{JS}` is the reverse of the other,
`c^{JS}_{A,B} = (c^φ_{B,A})⁻¹`; Cheng–Gurski's `jsprop` writes Joyal–Street's composite verbatim
(read with `ab = b ⊗ a` it is `c^φ`).

## Main declarations

* `Cattrace.Multiplication.jsBraiding m A B : A ⊗ B ⟶ B ⊗ A`, the composite `c^φ_{A,B}` (data);
  `Cattrace.Multiplication.jsBraidingIso m A B : A ⊗ B ≅ B ⊗ A`, the same composite of
  isomorphisms, with `(jsBraidingIso m A B).hom = jsBraiding m A B` by definition
  (`jsBraidingIso_hom`), hence `IsIso (jsBraiding m A B)`.
* `Cattrace.Multiplication.jsBraiding_naturality` (N), with its whiskered forms
  `jsBraiding_naturality_left`, `jsBraiding_naturality_right` (Mathlib's
  `BraidedCategory.braiding_naturality_left/right`); `jsBraiding_hexagon_forward` (H1) and
  `jsBraiding_hexagon_reverse` (H2) (Mathlib's `hexagon_forward`, `hexagon_reverse`), proved by the
  pasting of the node's steps 3-9, whose pieces are the private lemmas `step3`-`step8` of the
  section `HexagonAux` (their docstrings name the axioms each piece uses).
* `Cattrace.Multiplication.braidedCategory m : BraidedCategory M`, the braided structure built from
  `jsBraidingIso` and the theorems above (a `def`, not an instance: `M` may carry other braidings).
* Naturality of the unit constraints in the form the proofs use: `lambda_hom_naturality`,
  `lambda_inv_naturality`, `rho_hom_naturality`, `rho_inv_naturality`.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Cattrace

namespace Multiplication

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (m : Multiplication M)

section UnitNaturality

/-- Naturality of `λ`: `φ(id_1, g) ≫ λ_{B'} = λ_B ≫ g` for `g : B ⟶ B'`; the naturality of
`m.lambda.hom : φ ∘ (1, id) ⇒ id_M` with the composite functor unfolded. -/
@[reassoc]
theorem lambda_hom_naturality {B B' : M} (g : B ⟶ B') :
    m.φ.map (𝟙 (𝟙_ M) ×ₘ g) ≫ m.lambda.hom.app B' = m.lambda.hom.app B ≫ g :=
  m.lambda.hom.naturality g

/-- Naturality of `λ⁻¹`: `g ≫ λ_{B'}⁻¹ = λ_B⁻¹ ≫ φ(id_1, g)` for `g : B ⟶ B'`. -/
@[reassoc]
theorem lambda_inv_naturality {B B' : M} (g : B ⟶ B') :
    g ≫ m.lambda.inv.app B' = m.lambda.inv.app B ≫ m.φ.map (𝟙 (𝟙_ M) ×ₘ g) :=
  m.lambda.inv.naturality g

/-- Naturality of `ρ`: `φ(f, id_1) ≫ ρ_{A'} = ρ_A ≫ f` for `f : A ⟶ A'`; the naturality of
`m.rho.hom : φ ∘ (id, 1) ⇒ id_M` with the composite functor unfolded. -/
@[reassoc]
theorem rho_hom_naturality {A A' : M} (f : A ⟶ A') :
    m.φ.map (f ×ₘ 𝟙 (𝟙_ M)) ≫ m.rho.hom.app A' = m.rho.hom.app A ≫ f :=
  m.rho.hom.naturality f

/-- Naturality of `ρ⁻¹`: `f ≫ ρ_{A'}⁻¹ = ρ_A⁻¹ ≫ φ(f, id_1)` for `f : A ⟶ A'`. -/
@[reassoc]
theorem rho_inv_naturality {A A' : M} (f : A ⟶ A') :
    f ≫ m.rho.inv.app A' = m.rho.inv.app A ≫ m.φ.map (f ×ₘ 𝟙 (𝟙_ M)) :=
  m.rho.inv.naturality f

end UnitNaturality

/-- The Joyal–Street braiding `c^φ_{A,B} : A ⊗ B ⟶ B ⊗ A` of the multiplication `m` (DAG node
`joyal_street_prop_3`, the composite of the statement; Joyal–Street Proposition 3 with the two
arguments of `φ` exchanged, see the module docstring): the six-factor composite

`A ⊗ B --ρ_A⁻¹ ⊗ λ_B⁻¹--> φ(A, 1) ⊗ φ(1, B) --φ_2--> φ(A ⊗ 1, 1 ⊗ B) --φ(r_A, l_B)--> φ(A, B)
--φ(l_A⁻¹, r_B⁻¹)--> φ(1 ⊗ A, B ⊗ 1) --φ_2⁻¹--> φ(1, B) ⊗ φ(A, 1) --λ_B ⊗ ρ_A--> B ⊗ A`,

with `φ_2 = μ m.φ (A, 1) (1, B)`, `φ_2⁻¹ = δ m.φ (1, B) (A, 1)`, `λ = m.lambda.hom`,
`ρ = m.rho.hom`. Every factor is an isomorphism (`jsBraidingIso`). -/
def jsBraiding (A B : M) : A ⊗ B ⟶ B ⊗ A :=
  (m.rho.inv.app A ⊗ₘ m.lambda.inv.app B) ≫ μ m.φ (A, 𝟙_ M) (𝟙_ M, B) ≫
    m.φ.map ((ρ_ A).hom ×ₘ (λ_ B).hom) ≫ m.φ.map ((λ_ A).inv ×ₘ (ρ_ B).inv) ≫
    δ m.φ (𝟙_ M, B) (A, 𝟙_ M) ≫ (m.lambda.hom.app B ⊗ₘ m.rho.hom.app A)

/-- The Joyal–Street braiding as an isomorphism `A ⊗ B ≅ B ⊗ A`: the composite `jsBraiding` written
as a composite of isomorphisms (`ρ⁻¹ ⊗ λ⁻¹`, the tensor constraint `μIso`, `φ` applied to the
unitor isomorphisms, the inverse tensor constraint, `λ ⊗ ρ`), so that its inverse is the reversed
composite of the inverse factors (DAG node `joyal_street_prop_3`, step 1: "`c_{A,B}` is an
isomorphism as a composite of isomorphisms"). Its `hom` is `jsBraiding m A B` by definition
(`jsBraidingIso_hom`). -/
def jsBraidingIso (A B : M) : A ⊗ B ≅ B ⊗ A :=
  (m.rho.symm.app A ⊗ᵢ m.lambda.symm.app B) ≪≫ Functor.Monoidal.μIso m.φ (A, 𝟙_ M) (𝟙_ M, B) ≪≫
    m.φ.mapIso ((ρ_ A).prod (λ_ B)) ≪≫ m.φ.mapIso ((λ_ A).prod (ρ_ B)).symm ≪≫
    (Functor.Monoidal.μIso m.φ (𝟙_ M, B) (A, 𝟙_ M)).symm ≪≫ (m.lambda.app B ⊗ᵢ m.rho.app A)

/-- The forward map of `jsBraidingIso` is the composite `jsBraiding`, by definition. -/
@[simp]
theorem jsBraidingIso_hom (A B : M) : (m.jsBraidingIso A B).hom = m.jsBraiding A B :=
  rfl

/-- `c^φ_{A,B}` is an isomorphism (DAG node `joyal_street_prop_3`, step 1), with inverse
`(jsBraidingIso m A B).inv`. -/
instance jsBraiding_isIso (A B : M) : IsIso (m.jsBraiding A B) :=
  ⟨⟨(m.jsBraidingIso A B).inv, (m.jsBraidingIso A B).hom_inv_id, (m.jsBraidingIso A B).inv_hom_id⟩⟩

/-- (N) Naturality of the Joyal–Street braiding (DAG node `joyal_street_prop_3`, step 2;
Joyal–Street: "each arrow in the definition of c is a natural isomorphism"): for `f : A ⟶ A'` and
`g : B ⟶ B'`, `(f ⊗ g) ≫ c_{A',B'} = c_{A,B} ≫ (g ⊗ f)`.

**Proof** (step 2 of the node). Each of the six factors is natural: `(f ⊗ g) ≫ (ρ_{A'}⁻¹ ⊗ λ_{B'}⁻¹)
= (ρ_A⁻¹ ⊗ λ_B⁻¹) ≫ (φ(f, id_1) ⊗ φ(id_1, g))` (naturality of `ρ⁻¹`, `λ⁻¹` and functoriality of `⊗`,
`tensor_comp`); `(φ(f, id_1) ⊗ φ(id_1, g)) ≫ φ_{2,(A',1),(1,B')} = φ_{2,(A,1),(1,B)} ≫
φ((f, id_1) ⊗ (id_1, g))` (naturality of `φ_2`, `μ_natural`); `φ((f, id_1) ⊗ (id_1, g)) ≫
φ(r_{A'}, l_{B'}) = φ(r_A, l_B) ≫ φ(f, g)` (naturality of `r`, `l`; `φ` a functor);
`φ(f, g) ≫ φ(l_{A'}⁻¹, r_{B'}⁻¹) = φ(l_A⁻¹, r_B⁻¹) ≫ φ((id_1, g) ⊗ (f, id_1))` (naturality of `l⁻¹`,
`r⁻¹`); `φ((id_1, g) ⊗ (f, id_1)) ≫ φ_{2,(1,B'),(A',1)}⁻¹ = φ_{2,(1,B),(A,1)}⁻¹ ≫ (φ(id_1, g) ⊗
φ(f, id_1))` (`δ_natural`); `(φ(id_1, g) ⊗ φ(f, id_1)) ≫ (λ_{B'} ⊗ ρ_{A'}) = (λ_B ⊗ ρ_A) ≫ (g ⊗ f)`
(naturality of `λ`, `ρ`). Chaining the six squares gives the claim; in the node's words, with
`u_{A,B} := (ρ_A⁻¹ ⊗ λ_B⁻¹) ≫ φ_2 ≫ φ(r_A, l_B)` and `v_{A,B} := (λ_B⁻¹ ⊗ ρ_A⁻¹) ≫ φ_2 ≫ φ(l_A, r_B)`,
`c = u ≫ v⁻¹`, `(f ⊗ g) ≫ u_{A',B'} = u_{A,B} ≫ φ(f, g)` and `φ(f, g) ≫ v_{A',B'}⁻¹ = v_{A,B}⁻¹ ≫
(g ⊗ f)`. ∎ -/
@[reassoc]
theorem jsBraiding_naturality {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ m.jsBraiding A' B' = m.jsBraiding A B ≫ (g ⊗ₘ f) := by
  -- the two squares inside `M × M`: naturality of the unitors, componentwise
  have h₁ : ((f ×ₘ 𝟙 (𝟙_ M)) ⊗ₘ (𝟙 (𝟙_ M) ×ₘ g)) ≫ ((ρ_ A').hom ×ₘ (λ_ B').hom) =
      ((ρ_ A).hom ×ₘ (λ_ B).hom) ≫ (f ×ₘ g) := by
    ext <;> dsimp only [prodMonoidal, Prod.mkHom] <;> simp
  have h₂ : (f ×ₘ g) ≫ ((λ_ A').inv ×ₘ (ρ_ B').inv) =
      ((λ_ A).inv ×ₘ (ρ_ B).inv) ≫ ((𝟙 (𝟙_ M) ×ₘ g) ⊗ₘ (f ×ₘ 𝟙 (𝟙_ M))) := by
    ext <;> dsimp only [prodMonoidal, Prod.mkHom] <;> simp
  dsimp only [jsBraiding]
  repeat erw [Category.assoc]
  -- square 1: `(f ⊗ g) ≫ (ρ⁻¹ ⊗ λ⁻¹) = (ρ⁻¹ ⊗ λ⁻¹) ≫ (φ(f, 1) ⊗ φ(1, g))`
  erw [tensorHom_comp_tensorHom_assoc f g (m.rho.inv.app A') (m.lambda.inv.app B'),
    rho_inv_naturality, lambda_inv_naturality, ← tensorHom_comp_tensorHom_assoc]
  -- square 2: naturality of `φ_2`
  erw [μ_natural_assoc]
  -- square 3: naturality of the unitors inside `φ`
  erw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc]
  -- square 4: naturality of the inverse unitors inside `φ`
  erw [← Functor.map_comp_assoc m.φ (f ×ₘ g) ((λ_ A').inv ×ₘ (ρ_ B').inv), h₂,
    Functor.map_comp_assoc]
  -- square 5: naturality of `φ_2⁻¹`
  erw [← δ_natural_assoc]
  -- square 6: `(φ(1, g) ⊗ φ(f, 1)) ≫ (λ ⊗ ρ) = (λ ⊗ ρ) ≫ (g ⊗ f)`
  erw [tensorHom_comp_tensorHom (m.φ.map (𝟙 (𝟙_ M) ×ₘ g)) (m.φ.map (f ×ₘ 𝟙 (𝟙_ M)))
    (m.lambda.hom.app B') (m.rho.hom.app A'), lambda_hom_naturality, rho_hom_naturality,
    ← tensorHom_comp_tensorHom]
  -- the two sides now agree up to `(Prod.sectL M 1).obj A = (A, 1)`, `(Prod.sectR 1 M).obj B = (1, B)`
  rfl

/-- (N), left whiskered form (Mathlib's `BraidedCategory.braiding_naturality_left`):
`f ▷ B ≫ c_{A',B} = c_{A,B} ≫ B ◁ f`; the case `g = id_B` of `jsBraiding_naturality`. -/
@[reassoc]
theorem jsBraiding_naturality_left {A A' : M} (f : A ⟶ A') (B : M) :
    f ▷ B ≫ m.jsBraiding A' B = m.jsBraiding A B ≫ B ◁ f := by
  simpa only [tensorHom_id, id_tensorHom] using m.jsBraiding_naturality f (𝟙 B)

/-- (N), right whiskered form (Mathlib's `BraidedCategory.braiding_naturality_right`):
`A ◁ g ≫ c_{A,B'} = c_{A,B} ≫ g ▷ A`; the case `f = id_A` of `jsBraiding_naturality`. -/
@[reassoc]
theorem jsBraiding_naturality_right (A : M) {B B' : M} (g : B ⟶ B') :
    A ◁ g ≫ m.jsBraiding A B' = m.jsBraiding A B ≫ g ▷ A := by
  simpa only [tensorHom_id, id_tensorHom] using m.jsBraiding_naturality (𝟙 A) g

section HexagonAux

/-! Private scaffolding for the hexagon proofs: the unit constraints with their types written out
(`ρ_A⁻¹ : A ⟶ φ(A, 1)` rather than `(𝟭 M).obj A ⟶ (Prod.sectL M 1 ⋙ φ).obj A`, so that `rw` sees
them), the two halves `u`, `v` of `c = u ≫ v⁻¹` (step 1 of the node), and the axioms (P1⁻¹), (P2⁻¹),
(MF3) in the forms the pasting uses. -/

private def ri (A : M) : A ⟶ m.φ.obj (A, 𝟙_ M) := m.rho.inv.app A
private def li (B : M) : B ⟶ m.φ.obj (𝟙_ M, B) := m.lambda.inv.app B
private def rh (A : M) : m.φ.obj (A, 𝟙_ M) ⟶ A := m.rho.hom.app A
private def lh (B : M) : m.φ.obj (𝟙_ M, B) ⟶ B := m.lambda.hom.app B

private theorem ri_rh (A : M) : ri m A ≫ rh m A = 𝟙 A := m.rho.inv_hom_id_app A
private theorem rh_ri (A : M) : rh m A ≫ ri m A = 𝟙 _ := m.rho.hom_inv_id_app A
private theorem li_lh (B : M) : li m B ≫ lh m B = 𝟙 B := m.lambda.inv_hom_id_app B
private theorem lh_li (B : M) : lh m B ≫ li m B = 𝟙 _ := m.lambda.hom_inv_id_app B

/-- (P1) with the types written out. -/
private theorem lh_tensor (B C : M) :
    μ m.φ (𝟙_ M, B) (𝟙_ M, C) ≫ m.φ.map ((λ_ (𝟙_ M)).hom ×ₘ 𝟙 (B ⊗ C)) ≫ lh m (B ⊗ C) =
      lh m B ⊗ₘ lh m C :=
  m.lambda_tensor B C

/-- (P2) with the types written out. -/
private theorem rh_tensor (A B : M) :
    μ m.φ (A, 𝟙_ M) (B, 𝟙_ M) ≫ m.φ.map (𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom) ≫ rh m (A ⊗ B) =
      rh m A ⊗ₘ rh m B :=
  m.rho_tensor A B

/-- (P1⁻¹): `λ_{B⊗C}⁻¹ = (λ_B⁻¹ ⊗ λ_C⁻¹) ≫ φ̃_{(1,B),(1,C)} ≫ φ(l_1, id)`. -/
private theorem li_tensor (B C : M) :
    li m (B ⊗ C) = (li m B ⊗ₘ li m C) ≫ μ m.φ (𝟙_ M, B) (𝟙_ M, C) ≫
      m.φ.map ((λ_ (𝟙_ M)).hom ×ₘ 𝟙 (B ⊗ C)) := by
  have h : ((li m B ⊗ₘ li m C) ≫ μ m.φ (𝟙_ M, B) (𝟙_ M, C) ≫
      m.φ.map ((λ_ (𝟙_ M)).hom ×ₘ 𝟙 (B ⊗ C))) ≫ lh m (B ⊗ C) = 𝟙 (B ⊗ C) := by
    rw [Category.assoc, Category.assoc, lh_tensor, tensorHom_comp_tensorHom, li_lh, li_lh, id_tensorHom_id]
  conv_lhs => rw [← Category.id_comp (li m (B ⊗ C)), ← h]
  rw [Category.assoc, lh_li, Category.comp_id]

/-- (P2⁻¹): `ρ_{A⊗B}⁻¹ = (ρ_A⁻¹ ⊗ ρ_B⁻¹) ≫ φ̃_{(A,1),(B,1)} ≫ φ(id, l_1)`. -/
private theorem ri_tensor (A B : M) :
    ri m (A ⊗ B) = (ri m A ⊗ₘ ri m B) ≫ μ m.φ (A, 𝟙_ M) (B, 𝟙_ M) ≫
      m.φ.map (𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom) := by
  have h : ((ri m A ⊗ₘ ri m B) ≫ μ m.φ (A, 𝟙_ M) (B, 𝟙_ M) ≫
      m.φ.map (𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom)) ≫ rh m (A ⊗ B) = 𝟙 (A ⊗ B) := by
    rw [Category.assoc, Category.assoc, rh_tensor, tensorHom_comp_tensorHom, ri_rh, ri_rh, id_tensorHom_id]
  conv_lhs => rw [← Category.id_comp (ri m (A ⊗ B)), ← h]
  rw [Category.assoc, rh_ri, Category.comp_id]

/-- `u_{A,B} := (ρ_A⁻¹ ⊗ λ_B⁻¹) ≫ φ̃_{(A,1),(1,B)} ≫ φ(r_A, l_B) : A ⊗ B ⟶ φ(A, B)`. -/
private def u (A B : M) : A ⊗ B ⟶ m.φ.obj (A, B) :=
  (ri m A ⊗ₘ li m B) ≫ μ m.φ (A, 𝟙_ M) (𝟙_ M, B) ≫ m.φ.map ((ρ_ A).hom ×ₘ (λ_ B).hom)

/-- `v_{A,B} := (λ_B⁻¹ ⊗ ρ_A⁻¹) ≫ φ̃_{(1,B),(A,1)} ≫ φ(l_A, r_B) : B ⊗ A ⟶ φ(A, B)`. -/
private def v (A B : M) : B ⊗ A ⟶ m.φ.obj (A, B) :=
  (li m B ⊗ₘ ri m A) ≫ μ m.φ (𝟙_ M, B) (A, 𝟙_ M) ≫ m.φ.map ((λ_ A).hom ×ₘ (ρ_ B).hom)

/-- `v_{A,B}⁻¹ = φ(l_A⁻¹, r_B⁻¹) ≫ φ̃⁻¹ ≫ (λ_B ⊗ ρ_A)`, the second half of `c_{A,B}`. -/
private def vinv (A B : M) : m.φ.obj (A, B) ⟶ B ⊗ A :=
  m.φ.map ((λ_ A).inv ×ₘ (ρ_ B).inv) ≫ δ m.φ (𝟙_ M, B) (A, 𝟙_ M) ≫ (lh m B ⊗ₘ rh m A)

/-- (DEF) `c_{A,B} = u_{A,B} ≫ v_{A,B}⁻¹`. -/
private theorem jsBraiding_eq (A B : M) : m.jsBraiding A B = u m A B ≫ vinv m A B := by
  dsimp only [jsBraiding, u, vinv, ri, li, rh, lh]
  simp only [Category.assoc]
  rfl

private theorem v_vinv (A B : M) : v m A B ≫ vinv m A B = 𝟙 (B ⊗ A) := by
  dsimp only [v, vinv]
  have h : ((λ_ A).hom ×ₘ (ρ_ B).hom) ≫ ((λ_ A).inv ×ₘ (ρ_ B).inv) = 𝟙 _ := by
    ext <;> simp
  rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, h]
  erw [Functor.map_id]
  rw [Category.id_comp, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, li_lh, ri_rh, id_tensorHom_id]

private theorem vinv_v (A B : M) : vinv m A B ≫ v m A B = 𝟙 (m.φ.obj (A, B)) := by
  dsimp only [v, vinv]
  have h : ((λ_ A).inv ×ₘ (ρ_ B).inv) ≫ ((λ_ A).hom ×ₘ (ρ_ B).hom) = 𝟙 _ := by
    ext <;> simp
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, lh_li, rh_ri, id_tensorHom_id,
    Category.id_comp, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp, h]
  erw [Functor.map_id]

/-- `c_{A,B} ≫ v_{A,B} = u_{A,B}`. -/
private theorem jsBraiding_comp_v (A B : M) : m.jsBraiding A B ≫ v m A B = u m A B := by
  rw [jsBraiding_eq, Category.assoc, vinv_v, Category.comp_id]


/-- `f ⊗ (g ≫ h ≫ k) = (f ⊗ g) ≫ (Y ◁ h) ≫ (Y ◁ k)` (functoriality of `⊗`). -/
private theorem tensorHom_comp₃ {X Y Z₁ Z₂ Z₃ Z₄ : M} (f : X ⟶ Y) (g : Z₁ ⟶ Z₂) (h : Z₂ ⟶ Z₃)
    (k : Z₃ ⟶ Z₄) : f ⊗ₘ (g ≫ h ≫ k) = (f ⊗ₘ g) ≫ Y ◁ h ≫ Y ◁ k := by
  simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]

/-- `(f ≫ g ≫ h) ⊗ k = (f ⊗ k) ≫ (g ▷ Y) ≫ (h ▷ Y)` (functoriality of `⊗`). -/
private theorem comp₃_tensorHom {X Y Z₁ Z₂ Z₃ Z₄ : M} (f : Z₁ ⟶ Z₂) (g : Z₂ ⟶ Z₃) (h : Z₃ ⟶ Z₄)
    (k : X ⟶ Y) : (f ≫ g ≫ h) ⊗ₘ k = (f ⊗ₘ k) ≫ g ▷ Y ≫ h ▷ Y := by
  simp only [tensorHom_def', comp_whiskerRight, Category.assoc]

/-- (MF3) as `φX ◁ φ̃_{Y,Z} ≫ φ̃_{X,Y⊗Z} = a⁻¹ ≫ φ̃_{X,Y} ▷ φZ ≫ φ̃_{X⊗Y,Z} ≫ φ(a)`. -/
@[reassoc]
private theorem μ_assoc_left (X Y Z : M × M) :
    m.φ.obj X ◁ μ m.φ Y Z ≫ μ m.φ X (Y ⊗ Z) =
      (α_ (m.φ.obj X) (m.φ.obj Y) (m.φ.obj Z)).inv ≫ μ m.φ X Y ▷ m.φ.obj Z ≫
        μ m.φ (X ⊗ Y) Z ≫ m.φ.map (α_ X Y Z).hom := by
  rw [Functor.LaxMonoidal.associativity, Iso.inv_hom_id_assoc]

/-- (MF3) as `φ̃_{X,Y} ▷ φZ ≫ φ̃_{X⊗Y,Z} = a ≫ φX ◁ φ̃_{Y,Z} ≫ φ̃_{X,Y⊗Z} ≫ φ(a⁻¹)`. -/
@[reassoc]
private theorem μ_assoc_right (X Y Z : M × M) :
    μ m.φ X Y ▷ m.φ.obj Z ≫ μ m.φ (X ⊗ Y) Z =
      (α_ (m.φ.obj X) (m.φ.obj Y) (m.φ.obj Z)).hom ≫ m.φ.obj X ◁ μ m.φ Y Z ≫
        μ m.φ X (Y ⊗ Z) ≫ m.φ.map (α_ X Y Z).inv := by
  rw [Functor.LaxMonoidal.associativity_inv, Iso.hom_inv_id_assoc]

/-- Step 3 of the node: `a_{A,B,C} ≫ u_{A,B⊗C} = (u_{A,B} ⊗ λ_C⁻¹) ≫ φ̃_{(A,B),(1,C)} ≫ φ(r_A, id)`,
by (P1⁻¹), (Nφ̃), (MF3) at `(A,1), (1,B), (1,C)`, the naturality of `a`, and (RR), (LT). -/
private theorem step3 (A B C : M) :
    (α_ A B C).hom ≫ u m A (B ⊗ C) =
      (u m A B ⊗ₘ li m C) ≫ μ m.φ (A, B) (𝟙_ M, C) ≫ m.φ.map ((ρ_ A).hom ×ₘ 𝟙 (B ⊗ C)) := by
  -- the `φ`-factors after (MF3): componentwise (RR) and (LT), coherence in `M`
  have hpair : (α_ (A, 𝟙_ M) (𝟙_ M, B) (𝟙_ M, C)).hom ≫
      ((A, 𝟙_ M) ◁ ((λ_ (𝟙_ M)).hom ×ₘ 𝟙 (B ⊗ C))) ≫ ((ρ_ A).hom ×ₘ (λ_ (B ⊗ C)).hom) =
      (((ρ_ A).hom ×ₘ (λ_ B).hom) ▷ (𝟙_ M, C)) ≫ ((ρ_ A).hom ×ₘ 𝟙 (B ⊗ C)) :=
    Prod.hom_ext
      (by -- (RR)
        show (α_ A (𝟙_ M) (𝟙_ M)).hom ≫ A ◁ (λ_ (𝟙_ M)).hom ≫ (ρ_ A).hom =
          (ρ_ A).hom ▷ 𝟙_ M ≫ (ρ_ A).hom
        monoidal)
      (by -- (LT)
        show (α_ (𝟙_ M) B C).hom ≫ 𝟙_ M ◁ 𝟙 (B ⊗ C) ≫ (λ_ (B ⊗ C)).hom =
          (λ_ B).hom ▷ C ≫ 𝟙 (B ⊗ C)
        monoidal)
  dsimp only [u]
  rw [li_tensor m B C, tensorHom_comp₃, comp₃_tensorHom]
  simp only [Category.assoc]
  rw [μ_natural_right_assoc, μ_assoc_left_assoc, associator_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, μ_natural_left_assoc]
  simp only [← Functor.map_comp]
  rw [hpair]

/-- Step 4 of the node: `a_{B,C,A}⁻¹ ≫ v_{A,B⊗C} = (λ_B⁻¹ ⊗ v_{A,C}) ≫ φ̃_{(1,B),(A,C)} ≫ φ(l_A, id)`,
by (P1⁻¹), (Nφ̃), (MF3) at `(1,B), (1,C), (A,1)`, the naturality of `a`, and (LL), (RT). -/
private theorem step4 (A B C : M) :
    (α_ B C A).inv ≫ v m A (B ⊗ C) =
      (li m B ⊗ₘ v m A C) ≫ μ m.φ (𝟙_ M, B) (A, C) ≫ m.φ.map ((λ_ A).hom ×ₘ 𝟙 (B ⊗ C)) := by
  have hpair : (α_ (𝟙_ M, B) (𝟙_ M, C) (A, 𝟙_ M)).inv ≫
      (((λ_ (𝟙_ M)).hom ×ₘ 𝟙 (B ⊗ C)) ▷ (A, 𝟙_ M)) ≫ ((λ_ A).hom ×ₘ (ρ_ (B ⊗ C)).hom) =
      ((𝟙_ M, B) ◁ ((λ_ A).hom ×ₘ (ρ_ C).hom)) ≫ ((λ_ A).hom ×ₘ 𝟙 (B ⊗ C)) :=
    Prod.hom_ext
      (by -- (LL)
        show (α_ (𝟙_ M) (𝟙_ M) A).inv ≫ (λ_ (𝟙_ M)).hom ▷ A ≫ (λ_ A).hom =
          𝟙_ M ◁ (λ_ A).hom ≫ (λ_ A).hom
        monoidal)
      (by -- (RT)
        show (α_ B C (𝟙_ M)).inv ≫ 𝟙 (B ⊗ C) ▷ 𝟙_ M ≫ (ρ_ (B ⊗ C)).hom =
          B ◁ (ρ_ C).hom ≫ 𝟙 (B ⊗ C)
        monoidal)
  dsimp only [v]
  rw [li_tensor m B C, comp₃_tensorHom, tensorHom_comp₃]
  simp only [Category.assoc]
  rw [μ_natural_left_assoc, μ_assoc_right_assoc, associator_naturality_assoc,
    Iso.inv_hom_id_assoc, μ_natural_right_assoc]
  simp only [← Functor.map_comp]
  rw [hpair]

/-- Step 5 of the node: `(v_{A,B} ⊗ λ_C⁻¹) ≫ φ̃_{(A,B),(1,C)} ≫ φ(r_A, id) = a_{B,A,C} ≫
(λ_B⁻¹ ⊗ u_{A,C}) ≫ φ̃_{(1,B),(A,C)} ≫ φ(l_A, id)`, by (Nφ̃), (MF3) at `(1,B), (A,1), (1,C)`, the
naturality of `a`, and (LR), (T). -/
private theorem step5 (A B C : M) :
    (v m A B ⊗ₘ li m C) ≫ μ m.φ (A, B) (𝟙_ M, C) ≫ m.φ.map ((ρ_ A).hom ×ₘ 𝟙 (B ⊗ C)) =
      (α_ B A C).hom ≫ (li m B ⊗ₘ u m A C) ≫ μ m.φ (𝟙_ M, B) (A, C) ≫
        m.φ.map ((λ_ A).hom ×ₘ 𝟙 (B ⊗ C)) := by
  have hpair : (α_ (𝟙_ M, B) (A, 𝟙_ M) (𝟙_ M, C)).inv ≫
      (((λ_ A).hom ×ₘ (ρ_ B).hom) ▷ (𝟙_ M, C)) ≫ ((ρ_ A).hom ×ₘ 𝟙 (B ⊗ C)) =
      ((𝟙_ M, B) ◁ ((ρ_ A).hom ×ₘ (λ_ C).hom)) ≫ ((λ_ A).hom ×ₘ 𝟙 (B ⊗ C)) :=
    Prod.hom_ext
      (by -- (LR)
        show (α_ (𝟙_ M) A (𝟙_ M)).inv ≫ (λ_ A).hom ▷ 𝟙_ M ≫ (ρ_ A).hom =
          𝟙_ M ◁ (ρ_ A).hom ≫ (λ_ A).hom
        monoidal)
      (by -- (T)
        show (α_ B (𝟙_ M) C).inv ≫ (ρ_ B).hom ▷ C ≫ 𝟙 (B ⊗ C) = B ◁ (λ_ C).hom ≫ 𝟙 (B ⊗ C)
        monoidal)
  dsimp only [u, v]
  rw [comp₃_tensorHom, tensorHom_comp₃]
  simp only [Category.assoc]
  rw [μ_natural_left_assoc, μ_assoc_right_assoc, associator_naturality_assoc,
    μ_natural_right_assoc]
  simp only [← Functor.map_comp]
  rw [hpair]

/-- Step 7 (E1') of the node: `a_{A,B,C}⁻¹ ≫ u_{A⊗B,C} = (ρ_A⁻¹ ⊗ u_{B,C}) ≫ φ̃_{(A,1),(B,C)} ≫
φ(id, l_C)`, by (P2⁻¹), (Nφ̃), (MF3) at `(A,1), (B,1), (1,C)`, the naturality of `a`, and (RT), (LL). -/
private theorem step7a (A B C : M) :
    (α_ A B C).inv ≫ u m (A ⊗ B) C =
      (ri m A ⊗ₘ u m B C) ≫ μ m.φ (A, 𝟙_ M) (B, C) ≫ m.φ.map (𝟙 (A ⊗ B) ×ₘ (λ_ C).hom) := by
  have hpair : (α_ (A, 𝟙_ M) (B, 𝟙_ M) (𝟙_ M, C)).inv ≫
      ((𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom) ▷ (𝟙_ M, C)) ≫ ((ρ_ (A ⊗ B)).hom ×ₘ (λ_ C).hom) =
      ((A, 𝟙_ M) ◁ ((ρ_ B).hom ×ₘ (λ_ C).hom)) ≫ (𝟙 (A ⊗ B) ×ₘ (λ_ C).hom) :=
    Prod.hom_ext
      (by -- (RT)
        show (α_ A B (𝟙_ M)).inv ≫ 𝟙 (A ⊗ B) ▷ 𝟙_ M ≫ (ρ_ (A ⊗ B)).hom =
          A ◁ (ρ_ B).hom ≫ 𝟙 (A ⊗ B)
        monoidal)
      (by -- (LL)
        show (α_ (𝟙_ M) (𝟙_ M) C).inv ≫ (λ_ (𝟙_ M)).hom ▷ C ≫ (λ_ C).hom =
          𝟙_ M ◁ (λ_ C).hom ≫ (λ_ C).hom
        monoidal)
  dsimp only [u]
  rw [ri_tensor m A B, comp₃_tensorHom, tensorHom_comp₃]
  simp only [Category.assoc]
  rw [μ_natural_left_assoc, μ_assoc_right_assoc, associator_naturality_assoc,
    Iso.inv_hom_id_assoc, μ_natural_right_assoc]
  simp only [← Functor.map_comp]
  rw [hpair]

/-- Step 7 (E3') of the node: `a_{C,A,B} ≫ v_{A⊗B,C} = (v_{A,C} ⊗ ρ_B⁻¹) ≫ φ̃_{(A,C),(B,1)} ≫
φ(id, r_C)`, by (P2⁻¹), (Nφ̃), (MF3) at `(1,C), (A,1), (B,1)`, the naturality of `a`, and (LT), (RR). -/
private theorem step7b (A B C : M) :
    (α_ C A B).hom ≫ v m (A ⊗ B) C =
      (v m A C ⊗ₘ ri m B) ≫ μ m.φ (A, C) (B, 𝟙_ M) ≫ m.φ.map (𝟙 (A ⊗ B) ×ₘ (ρ_ C).hom) := by
  have hpair : (α_ (𝟙_ M, C) (A, 𝟙_ M) (B, 𝟙_ M)).hom ≫
      ((𝟙_ M, C) ◁ (𝟙 (A ⊗ B) ×ₘ (λ_ (𝟙_ M)).hom)) ≫ ((λ_ (A ⊗ B)).hom ×ₘ (ρ_ C).hom) =
      (((λ_ A).hom ×ₘ (ρ_ C).hom) ▷ (B, 𝟙_ M)) ≫ (𝟙 (A ⊗ B) ×ₘ (ρ_ C).hom) :=
    Prod.hom_ext
      (by -- (LT)
        show (α_ (𝟙_ M) A B).hom ≫ 𝟙_ M ◁ 𝟙 (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom =
          (λ_ A).hom ▷ B ≫ 𝟙 (A ⊗ B)
        monoidal)
      (by -- (RR)
        show (α_ C (𝟙_ M) (𝟙_ M)).hom ≫ C ◁ (λ_ (𝟙_ M)).hom ≫ (ρ_ C).hom =
          (ρ_ C).hom ▷ 𝟙_ M ≫ (ρ_ C).hom
        monoidal)
  dsimp only [v]
  rw [ri_tensor m A B, tensorHom_comp₃, comp₃_tensorHom]
  simp only [Category.assoc]
  rw [μ_natural_right_assoc, μ_assoc_left_assoc, associator_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, μ_natural_left_assoc]
  simp only [← Functor.map_comp]
  rw [hpair]

/-- Step 8 (E2') of the node: `(ρ_A⁻¹ ⊗ v_{B,C}) ≫ φ̃_{(A,1),(B,C)} ≫ φ(id, l_C) = a_{A,C,B}⁻¹ ≫
(u_{A,C} ⊗ ρ_B⁻¹) ≫ φ̃_{(A,C),(B,1)} ≫ φ(id, r_C)`, by (Nφ̃), (MF3) at `(A,1), (1,C), (B,1)`, the
naturality of `a`, and (T), (LR). -/
private theorem step8 (A B C : M) :
    (ri m A ⊗ₘ v m B C) ≫ μ m.φ (A, 𝟙_ M) (B, C) ≫ m.φ.map (𝟙 (A ⊗ B) ×ₘ (λ_ C).hom) =
      (α_ A C B).inv ≫ (u m A C ⊗ₘ ri m B) ≫ μ m.φ (A, C) (B, 𝟙_ M) ≫
        m.φ.map (𝟙 (A ⊗ B) ×ₘ (ρ_ C).hom) := by
  have hpair : (α_ (A, 𝟙_ M) (𝟙_ M, C) (B, 𝟙_ M)).hom ≫
      ((A, 𝟙_ M) ◁ ((λ_ B).hom ×ₘ (ρ_ C).hom)) ≫ (𝟙 (A ⊗ B) ×ₘ (λ_ C).hom) =
      (((ρ_ A).hom ×ₘ (λ_ C).hom) ▷ (B, 𝟙_ M)) ≫ (𝟙 (A ⊗ B) ×ₘ (ρ_ C).hom) :=
    Prod.hom_ext
      (by -- (T)
        show (α_ A (𝟙_ M) B).hom ≫ A ◁ (λ_ B).hom ≫ 𝟙 (A ⊗ B) = (ρ_ A).hom ▷ B ≫ 𝟙 (A ⊗ B)
        monoidal)
      (by -- (LR)
        show (α_ (𝟙_ M) C (𝟙_ M)).hom ≫ 𝟙_ M ◁ (ρ_ C).hom ≫ (λ_ C).hom =
          (λ_ C).hom ▷ 𝟙_ M ≫ (ρ_ C).hom
        monoidal)
  dsimp only [u, v]
  rw [tensorHom_comp₃, comp₃_tensorHom]
  simp only [Category.assoc]
  rw [μ_natural_right_assoc, μ_assoc_left_assoc, associator_inv_naturality_assoc,
    μ_natural_left_assoc]
  simp only [← Functor.map_comp]
  rw [hpair]
end HexagonAux

/-- (H1) The first hexagon identity for the Joyal–Street braiding (DAG node `joyal_street_prop_3`,
steps 3-6; Joyal–Street's axiom B1 and their diagram on p. 15, read with the two arguments of `φ`
exchanged, with the associators and unitors of `M` inserted for the general case):
`a_{A,B,C} ≫ c_{A,B⊗C} ≫ a_{B,C,A} = (c_{A,B} ▷ C) ≫ a_{B,A,C} ≫ (B ◁ c_{A,C})` as maps
`(A ⊗ B) ⊗ C ⟶ B ⊗ (C ⊗ A)` (Mathlib's `BraidedCategory.hexagon_forward`).

**Proof** (steps 1 and 3-6 of the node). Notation: `φ̃ := φ_2 = μ m.φ`; the two halves
`u_{A,B} := (ρ_A⁻¹ ⊗ λ_B⁻¹) ≫ φ̃_{(A,1),(1,B)} ≫ φ(r_A, l_B) : A ⊗ B ⟶ φ(A, B)` and
`v_{A,B} := (λ_B⁻¹ ⊗ ρ_A⁻¹) ≫ φ̃_{(1,B),(A,1)} ≫ φ(l_A, r_B) : B ⊗ A ⟶ φ(A, B)`, both isomorphisms,
with (DEF) `c_{A,B} = u_{A,B} ≫ v_{A,B}⁻¹`. Axioms used: (P1⁻¹) `λ_{B⊗C}⁻¹ = (λ_B⁻¹ ⊗ λ_C⁻¹) ≫
φ̃_{(1,B),(1,C)} ≫ φ(l_1, id)` (the inverse of `Multiplication.lambda_tensor`); (MF3) the
associativity of `φ̃` (`Functor.LaxMonoidal.associativity` for `φ : M × M ⥤ M`):
`(φ̃_{X,Y} ▷ φZ) ≫ φ̃_{X⊗Y,Z} ≫ φ(a_{X,Y,Z}) = a ≫ (φX ◁ φ̃_{Y,Z}) ≫ φ̃_{X,Y⊗Z}`; (Nφ̃) the naturality
of `φ̃` (`μ_natural_left/right`); the naturality of `a, l, r`; and the coherence identities of `M`
(T) `a_{X,1,Y} ≫ (X ◁ l_Y) = r_X ▷ Y`, (LT) `a_{1,X,Y} ≫ l_{X⊗Y} = l_X ▷ Y`, (RT) `a_{X,Y,1} ≫
(X ◁ r_Y) = r_{X⊗Y}`, (RR) `a_{X,1,1} ≫ (X ◁ l_1) ≫ r_X = (r_X ▷ 1) ≫ r_X`, (LL) `a_{1,1,X}⁻¹ ≫
(l_1 ▷ X) ≫ l_X = (1 ◁ l_X) ≫ l_X`, (LR) `a_{1,X,1}⁻¹ ≫ (l_X ▷ 1) ≫ r_X = (1 ◁ r_X) ≫ l_X`
(Mathlib `triangle`, `leftUnitor_whiskerRight`, `whiskerLeft_rightUnitor`, naturality of the
unitors; all closed by the `monoidal` coherence tactic).

* Step 3 (left side of the diagram): `a_{A,B,C} ≫ u_{A,B⊗C} = (u_{A,B} ⊗ λ_C⁻¹) ≫ φ̃_{(A,B),(1,C)}
  ≫ φ(r_A, id_{B⊗C})`. Expand `λ_{B⊗C}⁻¹` by (P1⁻¹); move `φ(A, 1) ◁ φ(l_1, id)` across `φ̃` by
  (Nφ̃); apply (MF3) at `X = (A, 1), Y = (1, B), Z = (1, C)` and the naturality of `a` at
  `ρ_A⁻¹, λ_B⁻¹, λ_C⁻¹`; the last factor becomes `φ(a_{A,1,1} ≫ (A ◁ l_1) ≫ r_A, a_{1,B,C} ≫ l_{B⊗C})
  = φ(r_A ▷ 1, l_B ▷ C) ≫ φ(r_A, id)` by (RR), (LT); move `φ(r_A ▷ 1, l_B ▷ C)` back across `φ̃` by
  (Nφ̃); collect `u_{A,B} ⊗ λ_C⁻¹`.
* Step 4 (right side): `a_{B,C,A}⁻¹ ≫ v_{A,B⊗C} = (λ_B⁻¹ ⊗ v_{A,C}) ≫ φ̃_{(1,B),(A,C)} ≫
  φ(l_A, id_{B⊗C})`: the same with (P1⁻¹) on `λ_{B⊗C}⁻¹`, (MF3) at `X = (1, B), Y = (1, C),
  Z = (A, 1)`, and (LL), (RT) for the last factor `φ(a_{1,1,A}⁻¹ ≫ (l_1 ▷ A) ≫ l_A, a_{B,C,1}⁻¹ ≫
  r_{B⊗C}) = φ(1 ◁ l_A, B ◁ r_C) ≫ φ(l_A, id)`.
* Step 5 (middle): `(v_{A,B} ⊗ λ_C⁻¹) ≫ φ̃_{(A,B),(1,C)} ≫ φ(r_A, id_{B⊗C}) = a_{B,A,C} ≫
  (λ_B⁻¹ ⊗ u_{A,C}) ≫ φ̃_{(1,B),(A,C)} ≫ φ(l_A, id_{B⊗C})`: (Nφ̃) on `φ(l_A, r_B) ▷ φ(1, C)`, (MF3)
  at `X = (1, B), Y = (A, 1), Z = (1, C)`, naturality of `a`, and (LR), (T) for the last factor
  `φ(a_{1,A,1}⁻¹ ≫ (l_A ▷ 1) ≫ r_A, a_{B,1,C}⁻¹ ≫ (r_B ▷ C)) = φ(1 ◁ r_A, B ◁ l_C) ≫ φ(l_A, id)`.
* Step 6 (assembly): let `P := (c_{A,B} ▷ C) ≫ a_{B,A,C} ≫ (B ◁ c_{A,C}) ≫ a_{B,C,A}⁻¹ ≫ v_{A,B⊗C}`.
  Expanding (DEF), step 4 turns `(B ◁ v_{A,C}⁻¹) ≫ a_{B,C,A}⁻¹ ≫ v_{A,B⊗C}` into `(λ_B⁻¹ ▷ φ(A, C))
  ≫ φ̃_{(1,B),(A,C)} ≫ φ(l_A, id)`; step 5 turns `a_{B,A,C} ≫ (λ_B⁻¹ ⊗ u_{A,C}) ≫ φ̃ ≫ φ(l_A, id)`
  into `(v_{A,B} ⊗ λ_C⁻¹) ≫ φ̃_{(A,B),(1,C)} ≫ φ(r_A, id)`; the pair `v_{A,B}⁻¹ ▷ C`, `v_{A,B} ⊗ λ_C⁻¹`
  cancels to `u_{A,B} ⊗ λ_C⁻¹`, and step 3 gives `P = a_{A,B,C} ≫ u_{A,B⊗C}`. Composing on the right
  with `v_{A,B⊗C}⁻¹ ≫ a_{B,C,A}` and using (DEF) for `c_{A,B⊗C}` gives (H1). For `M` strict these
  are exactly the regions DEF (twice), PI (twice), MF3 (three times) and the naturality squares of
  Joyal–Street's diagram. ∎ -/
theorem jsBraiding_hexagon_forward (A B C : M) :
    (α_ A B C).hom ≫ m.jsBraiding A (B ⊗ C) ≫ (α_ B C A).hom =
      m.jsBraiding A B ▷ C ≫ (α_ B A C).hom ≫ B ◁ m.jsBraiding A C := by
  -- step 6: compose both sides with the isomorphism `a_{B,C,A}⁻¹ ≫ v_{A,B⊗C}`
  have : IsIso (v m A (B ⊗ C)) :=
    ⟨vinv m A (B ⊗ C), v_vinv m A (B ⊗ C), vinv_v m A (B ⊗ C)⟩
  rw [← cancel_mono ((α_ B C A).inv ≫ v m A (B ⊗ C))]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- left side: (DEF) `c_{A,B⊗C} ≫ v_{A,B⊗C} = u_{A,B⊗C}`, then step 3
  rw [jsBraiding_comp_v, step3]
  -- right side: step 4, (DEF) at `(A, C)`, step 5, (DEF) at `(A, B)`
  rw [step4, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, jsBraiding_comp_v,
    ← step5, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, jsBraiding_comp_v]

/-- (H2) The second hexagon identity for the Joyal–Street braiding (DAG node `joyal_street_prop_3`,
steps 7-9; Joyal–Street's axiom B2, "B2 similar": the mirror image of the proof of (H1), with the
two arguments of `φ` exchanged, `λ ↔ ρ`, `P1 ↔ P2`, `a ↔ a⁻¹`):
`a_{A,B,C}⁻¹ ≫ c_{A⊗B,C} ≫ a_{C,A,B}⁻¹ = (A ◁ c_{B,C}) ≫ a_{A,C,B}⁻¹ ≫ (c_{A,C} ▷ B)` as maps
`A ⊗ (B ⊗ C) ⟶ (C ⊗ A) ⊗ B` (Mathlib's `BraidedCategory.hexagon_reverse`).

**Proof** (steps 7-9 of the node), with `u`, `v`, (DEF), (MF3), (Nφ̃) and the coherence identities
as in `jsBraiding_hexagon_forward`, and (P2⁻¹) `ρ_{A⊗B}⁻¹ = (ρ_A⁻¹ ⊗ ρ_B⁻¹) ≫ φ̃_{(A,1),(B,1)} ≫
φ(id, l_1)` (the inverse of `Multiplication.rho_tensor`).

* Step 7 (E1'): `a_{A,B,C}⁻¹ ≫ u_{A⊗B,C} = (ρ_A⁻¹ ⊗ u_{B,C}) ≫ φ̃_{(A,1),(B,C)} ≫ φ(id_{A⊗B}, l_C)`:
  (P2⁻¹) on `ρ_{A⊗B}⁻¹`, (Nφ̃), (MF3) at `X = (A, 1), Y = (B, 1), Z = (1, C)`, naturality of `a`,
  and (RT), (LL) for the last factor `φ(a_{A,B,1}⁻¹ ≫ r_{A⊗B}, a_{1,1,C}⁻¹ ≫ (l_1 ▷ C) ≫ l_C) =
  φ(A ◁ r_B, 1 ◁ l_C) ≫ φ(id, l_C)`.
  (E3'): `a_{C,A,B} ≫ v_{A⊗B,C} = (v_{A,C} ⊗ ρ_B⁻¹) ≫ φ̃_{(A,C),(B,1)} ≫ φ(id_{A⊗B}, r_C)`: (P2⁻¹),
  (Nφ̃), (MF3) at `X = (1, C), Y = (A, 1), Z = (B, 1)`, naturality of `a`, and (LT), (RR) for
  `φ(a_{1,A,B} ≫ l_{A⊗B}, a_{C,1,1} ≫ (C ◁ l_1) ≫ r_C) = φ(l_A ▷ B, r_C ▷ 1) ≫ φ(id, r_C)`.
* Step 8 (E2'): `(ρ_A⁻¹ ⊗ v_{B,C}) ≫ φ̃_{(A,1),(B,C)} ≫ φ(id_{A⊗B}, l_C) = a_{A,C,B}⁻¹ ≫
  (u_{A,C} ⊗ ρ_B⁻¹) ≫ φ̃_{(A,C),(B,1)} ≫ φ(id_{A⊗B}, r_C)`: (Nφ̃), (MF3) at `X = (A, 1), Y = (1, C),
  Z = (B, 1)`, naturality of `a`, and (T), (LR) for `φ(a_{A,1,B} ≫ (A ◁ l_B), a_{1,C,1} ≫ (1 ◁ r_C)
  ≫ l_C) = φ(r_A ▷ B, l_C ▷ 1) ≫ φ(id, r_C)`.
* Step 9 (assembly): let `P' := (A ◁ c_{B,C}) ≫ a_{A,C,B}⁻¹ ≫ (c_{A,C} ▷ B) ≫ a_{C,A,B} ≫
  v_{A⊗B,C}`. Expanding (DEF), (E3') turns `(v_{A,C}⁻¹ ▷ B) ≫ a_{C,A,B} ≫ v_{A⊗B,C}` into
  `(φ(A, C) ◁ ρ_B⁻¹) ≫ φ̃_{(A,C),(B,1)} ≫ φ(id, r_C)`; (E2') turns `a_{A,C,B}⁻¹ ≫ (u_{A,C} ⊗ ρ_B⁻¹)
  ≫ φ̃ ≫ φ(id, r_C)` into `(ρ_A⁻¹ ⊗ v_{B,C}) ≫ φ̃_{(A,1),(B,C)} ≫ φ(id, l_C)`; the pair
  `A ◁ v_{B,C}⁻¹`, `ρ_A⁻¹ ⊗ v_{B,C}` cancels to `ρ_A⁻¹ ⊗ u_{B,C}`, and (E1') gives
  `P' = a_{A,B,C}⁻¹ ≫ u_{A⊗B,C}`. Composing on the right with `v_{A⊗B,C}⁻¹ ≫ a_{C,A,B}⁻¹` and using
  (DEF) for `c_{A⊗B,C}` gives (H2). ∎ -/
theorem jsBraiding_hexagon_reverse (A B C : M) :
    (α_ A B C).inv ≫ m.jsBraiding (A ⊗ B) C ≫ (α_ C A B).inv =
      A ◁ m.jsBraiding B C ≫ (α_ A C B).inv ≫ m.jsBraiding A C ▷ B := by
  -- step 9: compose both sides with the isomorphism `a_{C,A,B} ≫ v_{A⊗B,C}`
  have : IsIso (v m (A ⊗ B) C) :=
    ⟨vinv m (A ⊗ B) C, v_vinv m (A ⊗ B) C, vinv_v m (A ⊗ B) C⟩
  rw [← cancel_mono ((α_ C A B).hom ≫ v m (A ⊗ B) C)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- left side: (DEF) `c_{A⊗B,C} ≫ v_{A⊗B,C} = u_{A⊗B,C}`, then (E1')
  rw [jsBraiding_comp_v, step7a]
  -- right side: (E3'), (DEF) at `(A, C)`, (E2'), (DEF) at `(B, C)`
  rw [step7b, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, jsBraiding_comp_v,
    ← step8, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, jsBraiding_comp_v]

/-- **Joyal–Street, Proposition 3** (DAG node `joyal_street_prop_3`; Cheng–Gurski Proposition
`jsprop`): the Joyal–Street braiding `c^φ` of the multiplication `m` makes `M` a braided monoidal
category (Mathlib's `BraidedCategory M`, DAG node `mathlib_braided_monoidal_category`): the
braiding is `jsBraidingIso m`, its naturality is `jsBraiding_naturality_left/right` (N), and the
hexagons are `jsBraiding_hexagon_forward` (H1) and `jsBraiding_hexagon_reverse` (H2) (step 10 of
the node). A `def`, not an instance, since `M` may carry other braidings (for `B(I, I)` of a
monoidal bicategory this is the symmetry `γ` of `def_unit_endomorphism_symmetry`). -/
@[instance_reducible]
def braidedCategory : BraidedCategory M where
  braiding := m.jsBraidingIso
  braiding_naturality_right X _ _ f := m.jsBraiding_naturality_right X f
  braiding_naturality_left f Z := m.jsBraiding_naturality_left f Z
  hexagon_forward := m.jsBraiding_hexagon_forward
  hexagon_reverse := m.jsBraiding_hexagon_reverse

/-- The braiding of `braidedCategory m` at `A, B` is `jsBraiding m A B`, by definition. -/
@[simp]
theorem braidedCategory_braiding_hom (A B : M) :
    ((braidedCategory m).braiding A B).hom = m.jsBraiding A B :=
  rfl

end Multiplication

end Cattrace
