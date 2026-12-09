import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Transport of an adjunction along an isomorphism of its left adjoint

DAG node `lem_adjunction_of_iso_left`. Let `B` be a bicategory and `(f, g, η, ε)` a dual pair
(Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, Definition 2.9,
`literature/iterated_traces-src/iterated_traces.tex` lines 287-294; DAG node `def_dual_pair`;
Mathlib's `CategoryTheory.Bicategory.Adjunction`, `f ⊣ g`): 1-cells `f ∈ B(X, Y)`, `g ∈ B(Y, X)`
and 2-cells `η : U_X ⇒ f ⊙ g`, `ε : g ⊙ f ⇒ U_Y` satisfying the triangle identities
(T1) `l_f⁻¹ ; (η ▷ f) ; a ; (f ◁ ε) ; r_f = id_f` and (T2) `r_g⁻¹ ; (g ◁ η) ; a⁻¹ ; (ε ▷ g) ; l_g = id_g`.
Let `e : f ⇒ f'` be an invertible 2-cell to another 1-cell `f' ∈ B(X, Y)`. Then
`(f', g, η', ε')` with `η' := η ; (e ▷ g) : U_X ⇒ f ⊙ g ⇒ f' ⊙ g` and
`ε' := (g ◁ e⁻¹) ; ε : g ⊙ f' ⇒ g ⊙ f ⇒ U_Y` is a dual pair `f' ⊣ g`: the triangle identities
(T1') `l_{f'}⁻¹ ; (η' ▷ f') ; a ; (f' ◁ ε') ; r_{f'} = id_{f'}` and
(T2') `r_g⁻¹ ; (g ◁ η') ; a⁻¹ ; (ε' ▷ g) ; l_g = id_g` hold. In words: an adjunction is transported
along an isomorphism of its left adjoint. If moreover `η` and `ε` are invertible, i.e. `(f, g, η, ε)`
is an adjoint equivalence (DAG node `mathlib_bicategory_equivalence`, Mathlib's
`CategoryTheory.Bicategory.Equivalence`), so are `η'` and `ε'`, and `(f', g, η', ε')` is an adjoint
equivalence.

## Source

Johnson–Yau, *2-Dimensional Categories*
(`literature/johnson-yau-2-dimensional-categories/src/adjunctions.tex`, Lemma
`lemma:bicat-adj-unique`, line 290: "adjoints are unique up to canonical isomorphism", two
adjunctions with a common left adjoint have canonically isomorphic right adjoints) state the
companion of this lemma; the transport along an isomorphism of the left adjoint is the standard
converse and is not stated there. The 1-categorical form is Mathlib's
`CategoryTheory.Adjunction.ofNatIsoLeft` (`Mathlib/CategoryTheory/Adjunction/Basic.lean`); Mathlib
v4.35.0 has no bicategorical form (checked 2026-10-25 with `rg` over
`Mathlib/CategoryTheory/Bicategory/Adjunction/`: only `Adjunction.ofIsLeftAdjoint`,
`ofIsRightAdjoint`, `ofCat`, and `Adj.rIso`, the uniqueness statement).

The instance used in the paper's formalization (DAG node `lem_unit_endomorphism_multiplication`):
for the unit equivalences `L_I, R_I : I ⊗ I → I` of a monoidal bicategory (Campbell–Ponto
Definition 6.3, DAG node `def_monoidal_bicategory`) with adjoint inverse `L_I^•` of `L_I` (unit
`η_L : U_{I⊗I} ⇒ L_I ⊙ L_I^•`, counit `ε_L : L_I^• ⊙ L_I ⇒ U_I`) and the invertible 2-cell
`υ : L_I ⇒ R_I` (DAG node `lem_unit_equivalences_agree`), one gets `R_I ⊣ L_I^•` with unit
`η_L ; (υ ▷ L_I^•)` and counit `(L_I^• ◁ υ⁻¹) ; ε_L`, an adjoint equivalence since `L_I ⊣ L_I^•` is.

## Translation

The paper's `B(X, Y)` is `X ⟶ Y`, `f ⊙ g` ("`f` then `g`") is `f ≫ g`, `U_X` is `𝟙 X`, `a`, `l`, `r`
are `α_`, `λ_`, `ρ_`, whiskering is `◁`, `▷`, and `α ; β` ("`α` then `β`") is `α ≫ β`. A dual pair
`(f, g, η, ε)` is `adj : f ⊣ g` with `adj.unit = η`, `adj.counit = ε`; its triangle identities are
`adj.left_triangle : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv` (T1) and
`adj.right_triangle : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv` (T2), where `leftZigzag η ε =
η ▷ f ⊗≫ f ◁ ε` and `rightZigzag η ε = g ◁ η ⊗≫ ε ▷ g` with the associator inserted by `⊗≫`.
The invertible 2-cell `e : f ⇒ f'` is `e : f ≅ f'`, and `η' = adj.unit ≫ e.hom ▷ g`,
`ε' = g ◁ e.inv ≫ adj.counit`. An adjoint equivalence is `E : a ≌ b` with `E.hom = f`,
`E.inv = g`, `E.unit = η`, `E.counit = ε` as isomorphisms.

## Main declarations

* `CategoryTheory.Bicategory.Adjunction.ofIsoLeft_left_triangle`,
  `CategoryTheory.Bicategory.Adjunction.ofIsoLeft_right_triangle`: the identities (T1'), (T2').
* `CategoryTheory.Bicategory.Adjunction.ofIsoLeft (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g`, the
  transported adjunction, with `ofIsoLeft_unit`, `ofIsoLeft_counit`.
* `CategoryTheory.Bicategory.Equivalence.ofIsoHom (E : a ≌ b) (e : E.hom ≅ f') : a ≌ b`, the
  transported adjoint equivalence, with `ofIsoHom_hom`, `ofIsoHom_inv`, `ofIsoHom_unit`,
  `ofIsoHom_counit`, `ofIsoHom_adj`.

The declarations are placed in Mathlib's namespaces `CategoryTheory.Bicategory.Adjunction` and
`CategoryTheory.Bicategory.Equivalence`, so that `adj.ofIsoLeft e` and `E.ofIsoHom e` are available
by dot notation.
-/

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g : b ⟶ a}

/-- The triangle identity (T1') for the transported data `(f', g, η', ε')`,
`η' = η ; (e ▷ g)`, `ε' = (g ◁ e⁻¹) ; ε`: `leftZigzag η' ε' = l_{f'} ; r_{f'}⁻¹`, i.e.
`l_{f'}⁻¹ ; (η' ▷ f') ; a ; (f' ◁ ε') ; r_{f'} = id_{f'}`. DAG node `lem_adjunction_of_iso_left`,
step 1.

**Proof.** Expand: `(η' ▷ f') ; a ; (f' ◁ ε') = (η ▷ f') ; ((e ▷ g) ▷ f') ; a ; (f' ◁ (g ◁ e⁻¹)) ; (f' ◁ ε)`.
The 2-cells `e` (on the first factor of `(f ⊙ g) ⊙ f'`) and `e⁻¹` (on the third) act on disjoint
factors, so by the interchange law and the naturality of the associator
`((e ▷ g) ▷ f') ; a ; (f' ◁ (g ◁ e⁻¹)) = a ; ((f ⊙ g) ◁ e⁻¹) ; (e ▷ (g ⊙ f))`; again by the interchange
law `(e ▷ (g ⊙ f)) ; (f' ◁ ε) = (f ◁ ε) ; (e ▷ U_Y)` and `(η ▷ f') ; a ; ((f ⊙ g) ◁ e⁻¹) =
(U_X ◁ e⁻¹) ; (η ▷ f) ; a`. Hence `(η' ▷ f') ; a ; (f' ◁ ε') = (U_X ◁ e⁻¹) ; [(η ▷ f) ; a ; (f ◁ ε)] ;
(e ▷ U_Y) = (U_X ◁ e⁻¹) ; l_f ; r_f⁻¹ ; (e ▷ U_Y)` by (T1) of `(f, g, η, ε)`, `= l_{f'} ; e⁻¹ ; e ;
r_{f'}⁻¹` by the naturality of `l` and `r`, `= l_{f'} ; r_{f'}⁻¹`. In Lean the interchange law is
`whisker_exchange` and the structural bookkeeping is the `bicategory` tactic. ∎ -/
theorem ofIsoLeft_left_triangle (adj : f ⊣ g) (e : f ≅ f') :
    leftZigzag (adj.unit ≫ e.hom ▷ g) (g ◁ e.inv ≫ adj.counit) = (λ_ f').hom ≫ (ρ_ f').inv := by
  calc
    _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (e.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ e.inv)) ⊗≫
          f' ◁ adj.counit ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (f ◁ (g ◁ e.inv) ≫ e.hom ▷ (g ≫ f)) ⊗≫
          f' ◁ adj.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange e.hom (g ◁ e.inv)]
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ e.inv) ⊗≫ (e.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫
          𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ e.inv ≫ adj.unit ▷ f) ⊗≫ (f ◁ adj.counit ≫ e.hom ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange adj.unit e.inv, ← whisker_exchange e.hom adj.counit]
    _ = 𝟙 _ ⊗≫ 𝟙 a ◁ e.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e.hom ▷ 𝟙 b ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 a ◁ e.inv ⊗≫ ((λ_ f).hom ≫ (ρ_ f).inv) ⊗≫ e.hom ▷ 𝟙 b ⊗≫ 𝟙 _ := by
      rw [adj.left_triangle]
    _ = (λ_ f').hom ≫ (e.inv ≫ e.hom) ≫ (ρ_ f').inv := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, Category.id_comp]

/-- The triangle identity (T2') for the transported data `(f', g, η', ε')`:
`rightZigzag η' ε' = r_g ; l_g⁻¹`, i.e. `r_g⁻¹ ; (g ◁ η') ; a⁻¹ ; (ε' ▷ g) ; l_g = id_g`. DAG node
`lem_adjunction_of_iso_left`, step 2.

**Proof.** Expand: `(g ◁ η') ; a⁻¹ ; (ε' ▷ g) = (g ◁ η) ; (g ◁ (e ▷ g)) ; a⁻¹ ; ((g ◁ e⁻¹) ▷ g) ; (ε ▷ g)`.
Here `e` and `e⁻¹` act on the same (middle) factor `f` of `g ⊙ f ⊙ g`, so by the naturality of the
associator `(g ◁ (e ▷ g)) ; a⁻¹ ; ((g ◁ e⁻¹) ▷ g) = a⁻¹ ; ((g ◁ e) ▷ g) ; ((g ◁ e⁻¹) ▷ g) =
a⁻¹ ; ((g ◁ (e ; e⁻¹)) ▷ g) = a⁻¹`; hence `(g ◁ η') ; a⁻¹ ; (ε' ▷ g) = (g ◁ η) ; a⁻¹ ; (ε ▷ g) =
r_g ; l_g⁻¹` by (T2) of `(f, g, η, ε)`. ∎ -/
theorem ofIsoLeft_right_triangle (adj : f ⊣ g) (e : f ≅ f') :
    rightZigzag (adj.unit ≫ e.hom ▷ g) (g ◁ e.inv ≫ adj.counit) = (ρ_ g).hom ≫ (λ_ g).inv := by
  calc
    _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ (g ◁ (e.hom ≫ e.inv)) ▷ g ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ (g ◁ 𝟙 f) ▷ g ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
    _ = rightZigzag adj.unit adj.counit := by
      bicategory
    _ = _ := adj.right_triangle

/-- Transport of an adjunction along an isomorphism of its left adjoint: from `adj : f ⊣ g` and
`e : f ≅ f'`, the adjunction `f' ⊣ g` with unit `η' = adj.unit ≫ e.hom ▷ g : 𝟙 a ⟶ f' ≫ g` and
counit `ε' = g ◁ e.inv ≫ adj.counit : g ≫ f' ⟶ 𝟙 b`; its triangle identities are
`ofIsoLeft_left_triangle` and `ofIsoLeft_right_triangle`. The bicategorical form of Mathlib's
`CategoryTheory.Adjunction.ofNatIsoLeft`. DAG node `lem_adjunction_of_iso_left`. -/
def ofIsoLeft (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := ofIsoLeft_left_triangle adj e
  right_triangle := ofIsoLeft_right_triangle adj e

@[simp]
theorem ofIsoLeft_unit (adj : f ⊣ g) (e : f ≅ f') :
    (adj.ofIsoLeft e).unit = adj.unit ≫ e.hom ▷ g :=
  rfl

@[simp]
theorem ofIsoLeft_counit (adj : f ⊣ g) (e : f ≅ f') :
    (adj.ofIsoLeft e).counit = g ◁ e.inv ≫ adj.counit :=
  rfl

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory.Equivalence

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f' : a ⟶ b}

/-- Transport of an adjoint equivalence along an isomorphism of its forward 1-cell: from
`E : a ≌ b` and `e : E.hom ≅ f'`, the adjoint equivalence `a ≌ b` with `hom := f'`,
`inv := E.inv`, unit `E.unit ≪≫ whiskerRightIso e E.inv : 𝟙 a ≅ f' ≫ E.inv` and counit
`whiskerLeftIso E.inv e.symm ≪≫ E.counit : E.inv ≫ f' ≅ 𝟙 b`, whose underlying adjunction is
`E.adj.ofIsoLeft e` (`ofIsoHom_adj`); the unit and counit are invertible as composites of invertible
2-cells. The instance of the paper's formalization: `R_I ⊣ L_I^•` as an adjoint equivalence, from
`L_I ⊣ L_I^•` and `υ : L_I ≅ R_I` (DAG nodes `lem_unit_equivalences_agree`,
`lem_unit_endomorphism_multiplication`). DAG node `lem_adjunction_of_iso_left`, last sentence. -/
def ofIsoHom (E : a ≌ b) (e : E.hom ≅ f') : a ≌ b where
  hom := f'
  inv := E.inv
  unit := E.unit ≪≫ whiskerRightIso e E.inv
  counit := whiskerLeftIso E.inv e.symm ≪≫ E.counit
  left_triangle := Iso.ext (Adjunction.ofIsoLeft_left_triangle E.adj e)

@[simp]
theorem ofIsoHom_hom (E : a ≌ b) (e : E.hom ≅ f') : (E.ofIsoHom e).hom = f' :=
  rfl

@[simp]
theorem ofIsoHom_inv (E : a ≌ b) (e : E.hom ≅ f') : (E.ofIsoHom e).inv = E.inv :=
  rfl

@[simp]
theorem ofIsoHom_unit (E : a ≌ b) (e : E.hom ≅ f') :
    (E.ofIsoHom e).unit = E.unit ≪≫ whiskerRightIso e E.inv :=
  rfl

@[simp]
theorem ofIsoHom_counit (E : a ≌ b) (e : E.hom ≅ f') :
    (E.ofIsoHom e).counit = whiskerLeftIso E.inv e.symm ≪≫ E.counit :=
  rfl

/-- The adjunction underlying the transported adjoint equivalence is the transported adjunction. -/
@[simp]
theorem ofIsoHom_adj (E : a ≌ b) (e : E.hom ≅ f') : (E.ofIsoHom e).adj = E.adj.ofIsoLeft e :=
  rfl

end CategoryTheory.Bicategory.Equivalence
