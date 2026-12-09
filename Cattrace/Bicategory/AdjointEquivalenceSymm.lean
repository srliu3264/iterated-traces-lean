import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The inverse of an adjoint equivalence is an adjoint equivalence

DAG node `lem_adjoint_equivalence_symm`. Let `B` be a bicategory and `(f, g, u, c)` an adjoint
equivalence between 0-cells `X` and `Y`: 1-cells `f ∈ B(X, Y)`, `g ∈ B(Y, X)` and invertible 2-cells
`u : U_X ≅ f ⊙ g`, `c : g ⊙ f ≅ U_Y` such that `(f, g, u, c)` is a dual pair `f ⊣ g` (Definition 2.9
of Campbell–Ponto, DAG node `def_dual_pair`; Mathlib's `CategoryTheory.Bicategory.Equivalence`), i.e.
satisfying the triangle identities
(T1) `l⁻¹ ; (u ▷ f) ; a ; (f ◁ c) ; r = id_f` and (T2) `r⁻¹ ; (g ◁ u) ; a⁻¹ ; (c ▷ g) ; l = id_g`.
Then `(g, f, c⁻¹, u⁻¹)` is an adjoint equivalence between `Y` and `X`: `g ⊣ f` with unit
`c⁻¹ : U_Y ≅ g ⊙ f` and counit `u⁻¹ : f ⊙ g ≅ U_X`, satisfying
(T1') `l⁻¹ ; (c⁻¹ ▷ g) ; a ; (g ◁ u⁻¹) ; r = id_g` and (T2') `r⁻¹ ; (f ◁ c⁻¹) ; a⁻¹ ; (u⁻¹ ▷ f) ; l = id_f`.
So the adjoint inverse `g = f^•` of an adjoint equivalence 1-cell is itself an adjoint equivalence
1-cell with adjoint inverse `f`.

## Source

Stay, *Compact closed bicategories* (`literature/stay-compact-closed-bicategories/src/ccb.tex`,
lines 626-629): "An adjoint equivalence is one in which the 2-morphisms `e` and `i⁻¹` exhibit that `g`
is left adjoint to `f`", for an equivalence `(f : A → B, g : B → A, e : g ∘ f ⇒ 1_A, i : f ∘ g ⇒ 1_B)`
written in function order; so Stay's adjoint equivalence of `f` is the adjunction `g ⊣ f`.
Johnson–Yau, *2-Dimensional Categories* (`literature/johnson-yau-2-dimensional-categories/src/adjunctions.tex`,
Definition `definition:internal-equivalence`, line 1019: an adjunction `(f, g, η, ε)` whose `η`, `ε` are
isomorphisms) and Mathlib (`CategoryTheory.Bicategory.Equivalence`, `e.hom ⊣ e.inv`) take `f ⊣ g`.
This lemma is the standard fact that the two readings are the same, which neither source states
separately (Johnson–Yau line 1058, "each of the 1-cells in an adjoint equivalence is an equivalence",
with Proposition `proposition:equiv-via-isos`, gives only that `g` is a member of *some* adjoint
equivalence). It is used for the unit equivalences `L_A`, `R_A` of a monoidal bicategory
(Campbell–Ponto Definition 6.3, DAG node `def_monoidal_bicategory` (D5), (D6)): the adjoint inverse
`L^•_A` (the paper's `L_A⁻¹` of Definition 6.4) is the left member of the dual pair `L^•_A ⊣ L_A`.

## Proof (the node's)

(T1') is (T2) for `(f, g, u, c)` with both sides inverted and the order reversed: every factor of
`r⁻¹ ; (g ◁ u) ; a⁻¹ ; (c ▷ g) ; l = id_g` is invertible, whiskering preserves inverses, and the
inverses of the structural 2-cells are again structural 2-cells. In Mathlib this is
`Equivalence.right_triangle` read through `rightZigzagIso_symm`
(`(rightZigzagIso η ε).symm = leftZigzagIso ε.symm η.symm`). Likewise (T2') is (T1) inverted,
which Mathlib derives from (T1') (`Equivalence.right_triangle` of the inverse equivalence).

## Translation

The paper's `B(X, Y)` is `X ⟶ Y`, `f ⊙ g` ("`f` then `g`") is `f ≫ g`, `U_X` is `𝟙 X`, `a`, `l`, `r`
are `α_`, `λ_`, `ρ_`, whiskering is `◁`, `▷`. An adjoint equivalence `(f, g, u, c)` is
`e : X ≌ Y` (`CategoryTheory.Bicategory.Equivalence X Y`, scoped notation) with `e.hom = f`,
`e.inv = g`, `e.unit = u`, `e.counit = c` and `e.left_triangle` the identity (T1) in the form
`leftZigzagIso e.unit e.counit = λ_ e.hom ≪≫ (ρ_ e.hom).symm`; (T2) is `e.right_triangle`.
The inverse adjoint equivalence `(g, f, c⁻¹, u⁻¹)` is `e.symm : Y ≌ X` below, and the dual pair
`g ⊣ f` it carries is `e.symm.adj : e.inv ⊣ e.hom`.

## Main declarations

* `CategoryTheory.Bicategory.Equivalence.symm_left_triangle`: the identity (T1') for
  `(g, f, c⁻¹, u⁻¹)`, `leftZigzagIso e.counit.symm e.unit.symm = λ_ e.inv ≪≫ (ρ_ e.inv).symm`.
* `CategoryTheory.Bicategory.Equivalence.symm`: the inverse adjoint equivalence `e.symm : b ≌ a`,
  with `hom := e.inv`, `inv := e.hom`, `unit := e.counit.symm`, `counit := e.unit.symm`.
* `symm_hom`, `symm_inv`, `symm_unit`, `symm_counit`, `symm_symm`: its components, and that
  inverting twice gives back `e`.

Mathlib v4.35.0 has no `Bicategory.Equivalence.symm` (checked 2026-10-25 with `rg` over
`Mathlib/CategoryTheory/Bicategory/`); the declarations are placed in Mathlib's namespace
`CategoryTheory.Bicategory.Equivalence` so that `e.symm` is available by dot notation.
-/

universe w v u

namespace CategoryTheory.Bicategory.Equivalence

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- The triangle identity (T1') for the inverse adjoint equivalence `(g, f, c⁻¹, u⁻¹)` of
`e = (f, g, u, c)`: `l⁻¹ ; (c⁻¹ ▷ g) ; a ; (g ◁ u⁻¹) ; r = id_g`, as an equation of isomorphisms
`𝟙 b ≫ e.inv ≅ e.inv ≫ 𝟙 a`. It is the identity (T2) of `e` (`Equivalence.right_triangle`,
`r⁻¹ ; (g ◁ u) ; a⁻¹ ; (c ▷ g) ; l = id_g`) with both sides inverted, the inverse of the right zigzag
of `(u, c)` being the left zigzag of `(c⁻¹, u⁻¹)` (`rightZigzagIso_symm`). DAG node
`lem_adjoint_equivalence_symm`, proof step 1. -/
theorem symm_left_triangle (e : a ≌ b) :
    leftZigzagIso e.counit.symm e.unit.symm = λ_ e.inv ≪≫ (ρ_ e.inv).symm := by
  rw [← rightZigzagIso_symm e.unit e.counit, e.right_triangle]
  ext
  simp

/-- The inverse of an adjoint equivalence `e = (f, g, u, c) : a ≌ b` is the adjoint equivalence
`e.symm = (g, f, c⁻¹, u⁻¹) : b ≌ a`: the 1-cells are exchanged, the unit is the inverse of the
counit and the counit the inverse of the unit; its triangle identity is `symm_left_triangle`. Stay's
adjoint equivalence of `f` (`g ⊣ f`, ccb.tex lines 626-629) is `e.symm.adj : e.inv ⊣ e.hom`.
DAG node `lem_adjoint_equivalence_symm`. -/
def symm (e : a ≌ b) : b ≌ a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm
  left_triangle := symm_left_triangle e

@[simp]
theorem symm_hom (e : a ≌ b) : e.symm.hom = e.inv :=
  rfl

@[simp]
theorem symm_inv (e : a ≌ b) : e.symm.inv = e.hom :=
  rfl

@[simp]
theorem symm_unit (e : a ≌ b) : e.symm.unit = e.counit.symm :=
  rfl

@[simp]
theorem symm_counit (e : a ≌ b) : e.symm.counit = e.unit.symm :=
  rfl

/-- Inverting an adjoint equivalence twice gives it back. -/
@[simp]
theorem symm_symm (e : a ≌ b) : e.symm.symm = e :=
  rfl

end CategoryTheory.Bicategory.Equivalence
