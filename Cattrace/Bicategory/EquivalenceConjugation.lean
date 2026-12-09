import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.AdjunctionOfIsoLeft

/-!
# Conjugation by an adjoint equivalence is monoidal

DAG node `lem_equivalence_conjugation_monoidal`. Let `e = (f, g, η, ε) : a ≌ b` be an adjoint
equivalence in a bicategory (Mathlib's `CategoryTheory.Bicategory.Equivalence`; the paper's dual pairs
with invertible unit and counit, Campbell–Ponto Definition 2.9, DAG nodes `def_dual_pair`,
`mathlib_bicategory_equivalence`): `f : a → b`, `g : b → a`, `η : U_a ≅ f ⊙ g`, `ε : g ⊙ f ≅ U_b`.
**Conjugation by `e`** is the functor `B(a, a) ⥤ B(b, b)`, `A ↦ g ⊙ A ⊙ f`, `θ ↦ g ◁ θ ▷ f`
(`Equivalence.conj`). This module proves, in the language of 2-cells of `B` (no monoidal-category
instance on the endomorphism categories is used or assumed):

* **(1) conjugation is a strong monoidal functor** `End(a) → End(b)` for the monoidal structures
  `(⊙, U, a, l, r)` of the endomorphism categories (`mathlib_endomorphism_monoidal_category`): its
  tensor constraint `conjMul e A A' : (g A f) ⊙ (g A' f) ≅ g (A ⊙ A') f` contracts the middle `f ⊙ g`
  by `η⁻¹`, its unit constraint `conjUnit e : U_b ≅ g ⊙ U_a ⊙ f` is `ε⁻¹` followed by `l⁻¹`, and the five
  axioms hold: naturality in each argument (`conjMul_natural_left`, `conjMul_natural_right`: the
  interchange law), associativity MF3 (`conjMul_assoc`: the two `η⁻¹` act on disjoint factors,
  interchange law and coherence), and the unit axioms MF1, MF2 (`conjMul_left_unit`,
  `conjMul_right_unit`: the right, resp. left, triangle identity of `e`).
* **(2) transport along an isomorphism of `f`**: for `υ : f ≅ f'` and `e' = e.ofIsoHom υ`
  (`Cattrace.Bicategory.AdjunctionOfIsoLeft`, DAG node `lem_adjunction_of_iso_left`), the comparison
  `ν_A := g ◁ (A ◁ υ⁻¹) : g A f' ⟶ g A f` is a monoidal natural isomorphism from conjugation by `e'`
  to conjugation by `e` (`conj_map_ofIsoHom`, `conjUnit_ofIsoHom`, `conjMul_ofIsoHom`).
* **(3) conjugated pseudonaturality cells are monoidal**: for pseudofunctors `F, G : B ⥤ᵖ C`, a 0-cell
  `a`, an adjoint equivalence `e : F a ≌ G a` and naturality 2-cells `n_h : F h ⊙ e ≅ e ⊙ G h` for the
  endomorphisms `h` of `a`, the cells `Λ_h := (e^• ◁ n_h) ; a⁻¹ ; (ε ▷ G h) ; l : e^• ⊙ F h ⊙ e ⟶ G h`
  (`conjNat`) satisfy: naturality in `h` when the `n_h` are natural in 2-cells
  (`conjNat_naturality`, from the axiom `naturality_naturality` of a strong transformation), the unit
  equation `conjUnit ; conj(ι_F⁻¹) ; Λ_{U} = ι_G⁻¹` when the `n_h` satisfy the unit axiom
  (`conjNat_unit`, from `naturality_id`), and the tensor equation
  `conjMul ; conj(χ_F⁻¹) ; Λ_{h ⊙ k} = (Λ_h ▷ _) ; (_ ◁ Λ_k) ; χ_G⁻¹` when they satisfy the composition
  axiom (`conjNat_tensor`, from `naturality_comp` and the left triangle identity of `e`). So
  `Λ : conj(e) ∘ F ⇒ G` is a monoidal natural transformation between the composite monoidal functors
  `End(a) → End(F a) → End(G a)` and `End(a) → End(G a)` when `n = σ.naturality` for a strong
  transformation `σ : F ⟶ G` with `σ_a = e.hom` (`mathlib_pseudonatural_transformation`).
* **(0)** the pseudofunctor axioms with the constraints inverted, `Pseudofunctor.mapComp_inv_associativity`,
  `mapComp_inv_left_unitality`, `mapComp_inv_right_unitality`: the axioms MF3, MF1, MF2 of
  `(F.mapFunctor a a, χ⁻¹, ι⁻¹)` as a strong monoidal functor `End(a) → End(F a)`
  (`mathlib_pseudofunctor`; the naturality axioms in this form are
  `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, `whiskerLeft_map₂_comp_mapComp_inv` of
  `Cattrace.Bicategory.Monoidal.TensorInterchange`).

## Source and use

This is the structure behind Cheng–Gurski's multiplication `φ(X, Y) = R ⊗ ((X ⊠ Y) ⊗ L^·)` on
`End(I)` of a monoidal bicategory (*The periodic table of n-categories for low dimensions II*,
`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex`, Theorem `degenmults` line 761,
whose proof is omitted there, with the list of ingredients at lines 576-584: "naturality constraints
for `l_I` and `r_I`, constraints for weak interchange of 2-cells, isomorphisms showing that
`l_I ≅ r_I`"): `φ` is the composite of the action of `⊗` on the hom-category `(B × B)((I, I), (I, I))`
with conjugation by the adjoint equivalence `(R_I, L^•_I)`, and the unit isomorphisms `λ^φ`, `ρ^φ` are
the conjugated pseudonaturality cells of the unitors `L`, `R`. DAG node
`lem_unit_endomorphism_multiplication` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`)
is proved from this module and the pseudofunctor axioms of `⊗`. The general statements are the
agent's; Mathlib v4.35.0 has neither the conjugation functor nor its monoidal structure (checked
2026-10-25, `rg` for `conj` and `postcomp.*precomp` in `Mathlib/CategoryTheory/Bicategory/`).

## Conventions

Composition is diagrammatic: `f ≫ g` is "`f` then `g`" (the paper's `f ⊙ g`), `≫` of 2-cells is vertical
composition, `◁`, `▷` the whiskerings, `α_`, `λ_`, `ρ_` the associator and unitors of `B`, `⊗≫` the
composition up to the structural isomorphisms (`bicategoricalComp`). For `e : a ≌ b`, `e.hom = f`,
`e.inv = g`, `e.unit = η`, `e.counit = ε`; `e.conj.obj A = e.inv ≫ (A ≫ e.hom)` is bracketed as the
node's `L^• ⊙ ((X ⊗ Y) ⊙ R)`. The declarations live in Mathlib's namespace
`CategoryTheory.Bicategory.Equivalence` (dot notation `e.conj`, `e.conjMul`) and
`CategoryTheory.Pseudofunctor`.
-/

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.Equivalence

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Conjugation by the adjoint equivalence `e : a ≌ b`: the functor `B(a, a) ⥤ B(b, b)`,
`A ↦ e^• ⊙ A ⊙ e = e.inv ≫ (A ≫ e.hom)` on 1-cells and `θ ↦ e.inv ◁ (θ ▷ e.hom)` on 2-cells (Mathlib's
`Bicategory.postcomp` followed by `Bicategory.precomp`). -/
def conj (e : a ≌ b) : (a ⟶ a) ⥤ (b ⟶ b) :=
  Bicategory.postcomp a e.hom ⋙ Bicategory.precomp b e.inv

@[simp] theorem conj_obj (e : a ≌ b) (A : a ⟶ a) : e.conj.obj A = e.inv ≫ (A ≫ e.hom) := rfl

@[simp] theorem conj_map (e : a ≌ b) {A A' : a ⟶ a} (θ : A ⟶ A') :
    e.conj.map θ = e.inv ◁ (θ ▷ e.hom) := rfl

/-- The unit constraint `conjUnit e : U_b ≅ e^• ⊙ U_a ⊙ e` of conjugation: `ε⁻¹ : U_b ≅ e^• ⊙ e`
followed by `e^• ◁ l⁻¹`. -/
def conjUnit (e : a ≌ b) : 𝟙 b ≅ e.conj.obj (𝟙 a) :=
  e.counit.symm ≪≫ whiskerLeftIso e.inv (λ_ e.hom).symm

/-- The tensor constraint `conjMul e A A' : (e^• A e) ⊙ (e^• A' e) ≅ e^• (A ⊙ A') e` of conjugation:
the associators of `B` carry the left side to `e^• ⊙ (A ⊙ ((e ⊙ e^•) ⊙ (A' ⊙ e)))`, `η⁻¹` contracts
`e ⊙ e^•`, the left unitor removes the unit 1-cell, and the inverse associator regroups to
`e^• ⊙ ((A ⊙ A') ⊙ e)`. -/
def conjMul (e : a ≌ b) (A A' : a ⟶ a) : e.conj.obj A ≫ e.conj.obj A' ≅ e.conj.obj (A ≫ A') :=
  α_ e.inv (A ≫ e.hom) (e.inv ≫ (A' ≫ e.hom)) ≪≫
    whiskerLeftIso e.inv (α_ A e.hom (e.inv ≫ (A' ≫ e.hom))) ≪≫
    whiskerLeftIso e.inv (whiskerLeftIso A (α_ e.hom e.inv (A' ≫ e.hom)).symm) ≪≫
    whiskerLeftIso e.inv (whiskerLeftIso A (whiskerRightIso e.unit.symm (A' ≫ e.hom))) ≪≫
    whiskerLeftIso e.inv (whiskerLeftIso A (λ_ (A' ≫ e.hom))) ≪≫
    whiskerLeftIso e.inv (α_ A A' e.hom).symm

/-- `conjUnit` written out. -/
theorem conjUnit_hom (e : a ≌ b) :
    e.conjUnit.hom = e.counit.inv ≫ e.inv ◁ (λ_ e.hom).inv := rfl

/-- `conjMul` written out as a composite of 2-cells. -/
theorem conjMul_hom (e : a ≌ b) (A A' : a ⟶ a) :
    (e.conjMul A A').hom =
      (α_ e.inv (A ≫ e.hom) (e.inv ≫ (A' ≫ e.hom))).hom ≫
        e.inv ◁ (α_ A e.hom (e.inv ≫ (A' ≫ e.hom))).hom ≫
        e.inv ◁ (A ◁ (α_ e.hom e.inv (A' ≫ e.hom)).inv) ≫
        e.inv ◁ (A ◁ (e.unit.inv ▷ (A' ≫ e.hom))) ≫
        e.inv ◁ (A ◁ (λ_ (A' ≫ e.hom)).hom) ≫
        e.inv ◁ (α_ A A' e.hom).inv := rfl

/-- The left triangle identity, inverted. -/
theorem left_triangle_inv (e : a ≌ b) :
    e.hom ◁ e.counit.inv ≫ (α_ e.hom e.inv e.hom).inv ≫ e.unit.inv ▷ e.hom =
      (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
  have h := congrArg Iso.inv e.left_triangle
  rw [leftZigzagIso_inv] at h
  simpa [rightZigzag, bicategoricalComp] using h

/-- The right triangle identity, inverted. -/
theorem right_triangle_inv (e : a ≌ b) :
    e.counit.inv ▷ e.inv ≫ (α_ e.inv e.hom e.inv).hom ≫ e.inv ◁ e.unit.inv =
      (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
  have h := congrArg Iso.inv e.right_triangle
  rw [rightZigzagIso_inv] at h
  simpa [leftZigzag, bicategoricalComp] using h

/-- Naturality of `conjMul` in the first argument (the axiom `μ_natural_left` of a lax monoidal
functor): the interchange law for `θ` and `η⁻¹`, which act on disjoint factors. -/
theorem conjMul_natural_left (e : a ≌ b) {A A₁ : a ⟶ a} (θ : A ⟶ A₁) (A' : a ⟶ a) :
    e.conj.map θ ▷ e.conj.obj A' ≫ (e.conjMul A₁ A').hom =
      (e.conjMul A A').hom ≫ e.conj.map (θ ▷ A') := by
  simp only [conjMul_hom, conj_map, conj_obj]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (θ ▷ ((e.hom ≫ e.inv) ≫ (A' ≫ e.hom)) ≫
          A₁ ◁ (e.unit.inv ▷ (A' ≫ e.hom))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ (e.unit.inv ▷ (A' ≫ e.hom)) ≫
          θ ▷ (𝟙 a ≫ (A' ≫ e.hom))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

/-- Naturality of `conjMul` in the second argument (`μ_natural_right`): the interchange law. -/
theorem conjMul_natural_right (e : a ≌ b) (A : a ⟶ a) {A' A₁' : a ⟶ a} (θ : A' ⟶ A₁') :
    e.conj.obj A ◁ e.conj.map θ ≫ (e.conjMul A A₁').hom =
      (e.conjMul A A').hom ≫ e.conj.map (A ◁ θ) := by
  simp only [conjMul_hom, conj_map, conj_obj]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ ((e.hom ≫ e.inv) ◁ (θ ▷ e.hom) ≫
          e.unit.inv ▷ (A₁' ≫ e.hom))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ (e.unit.inv ▷ (A' ≫ e.hom) ≫ 𝟙 a ◁ (θ ▷ e.hom))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

/-- Associativity of `conjMul` (MF3, the axiom `associativity` of a lax monoidal functor, with the
associator of the endomorphism category `A ⊙ A' ⊙ A''` being that of `B`): the two contractions `η⁻¹`
act on disjoint factors (interchange law), the rest is coherence of `B`. -/
theorem conjMul_assoc (e : a ≌ b) (A A' A'' : a ⟶ a) :
    (e.conjMul A A').hom ▷ e.conj.obj A'' ≫ (e.conjMul (A ≫ A') A'').hom ≫
        e.conj.map (α_ A A' A'').hom =
      (α_ (e.conj.obj A) (e.conj.obj A') (e.conj.obj A'')).hom ≫
        e.conj.obj A ◁ (e.conjMul A' A'').hom ≫ (e.conjMul A (A' ≫ A'')).hom := by
  simp only [conjMul_hom, conj_map, conj_obj]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ (e.unit.inv ▷ (A' ≫ ((e.hom ≫ e.inv) ≫ (A'' ≫ e.hom))) ≫
          𝟙 a ◁ (A' ◁ (e.unit.inv ▷ (A'' ≫ e.hom))))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ ((e.hom ≫ e.inv) ◁ (A' ◁ (e.unit.inv ▷ (A'' ≫ e.hom))) ≫
          e.unit.inv ▷ (A' ≫ (𝟙 a ≫ (A'' ≫ e.hom))))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

/-- Left unitality of `(conj e, conjMul e, conjUnit e)` (MF1, `left_unitality`): on the strand of
`e^•` the cells `(ε⁻¹ ▷ e^•) ; a ; (e^• ◁ η⁻¹)` compose to `l ; r⁻¹` by the right triangle identity of
`e` (`right_triangle_inv`). -/
theorem conjMul_left_unit (e : a ≌ b) (A : a ⟶ a) :
    (λ_ (e.conj.obj A)).hom =
      e.conjUnit.hom ▷ e.conj.obj A ≫ (e.conjMul (𝟙 a) A).hom ≫ e.conj.map (λ_ A).hom := by
  simp only [conjMul_hom, conjUnit_hom, conj_map, conj_obj]
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ e.inv).hom ≫ (ρ_ e.inv).inv) ▷ (A ≫ e.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (e.counit.inv ▷ e.inv ≫ (α_ e.inv e.hom e.inv).hom ≫ e.inv ◁ e.unit.inv) ▷
          (A ≫ e.hom) ⊗≫ 𝟙 _ := by
      rw [right_triangle_inv]
    _ = _ := by
      bicategory

/-- Right unitality (MF2, `right_unitality`): on the strand of `e` the cells
`(e ◁ ε⁻¹) ; a⁻¹ ; (η⁻¹ ▷ e)` compose to `r ; l⁻¹` by the left triangle identity of `e`
(`left_triangle_inv`). -/
theorem conjMul_right_unit (e : a ≌ b) (A : a ⟶ a) :
    (ρ_ (e.conj.obj A)).hom =
      e.conj.obj A ◁ e.conjUnit.hom ≫ (e.conjMul A (𝟙 a)).hom ≫ e.conj.map (ρ_ A).hom := by
  simp only [conjMul_hom, conjUnit_hom, conj_map, conj_obj]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ ((ρ_ e.hom).hom ≫ (λ_ e.hom).inv)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ (e.hom ◁ e.counit.inv ≫ (α_ e.hom e.inv e.hom).inv ≫
          e.unit.inv ▷ e.hom)) ⊗≫ 𝟙 _ := by
      rw [left_triangle_inv]
    _ = _ := by
      bicategory

/-- The left triangle identity in the form `a⁻¹ ; (η⁻¹ ▷ e) ; l_e = (e ◁ ε) ; r_e`. -/
theorem left_triangle_hom' (e : a ≌ b) :
    (α_ e.hom e.inv e.hom).inv ≫ e.unit.inv ▷ e.hom ≫ (λ_ e.hom).hom =
      e.hom ◁ e.counit.hom ≫ (ρ_ e.hom).hom := by
  calc
    _ = 𝟙 _ ⊗≫ e.unit.inv ▷ e.hom ⊗≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ⊗≫ (ρ_ e.hom).hom := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.unit.inv ▷ e.hom ⊗≫ leftZigzag e.unit.hom e.counit.hom ⊗≫ (ρ_ e.hom).hom := by
      rw [e.left_triangle_hom]
    _ = 𝟙 _ ⊗≫ (e.unit.inv ≫ e.unit.hom) ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom ⊗≫ (ρ_ e.hom).hom := by
      dsimp only [leftZigzag]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- The right triangle identity in the form `a ; (e^• ◁ η⁻¹) ; r = (ε ▷ e^•) ; l`. -/
theorem right_triangle_hom' (e : a ≌ b) :
    (α_ e.inv e.hom e.inv).hom ≫ e.inv ◁ e.unit.inv ≫ (ρ_ e.inv).hom =
      e.counit.hom ▷ e.inv ≫ (λ_ e.inv).hom := by
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.inv ⊗≫ ((ρ_ e.inv).hom ≫ (λ_ e.inv).inv) ⊗≫ (λ_ e.inv).hom := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.inv ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ (λ_ e.inv).hom := by
      rw [e.right_triangle_hom]
    _ = 𝟙 _ ⊗≫ e.inv ◁ (e.unit.inv ≫ e.unit.hom) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ (λ_ e.inv).hom := by
      dsimp only [rightZigzag]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

section OfIsoHom

variable (e : a ≌ b) {f' : a ⟶ b} (υ : e.hom ≅ f')

/-- The comparison `ν_A := e^• ◁ (A ◁ υ⁻¹) : e^• ⊙ A ⊙ f' ⟶ e^• ⊙ A ⊙ e` between conjugation by
`e' = e.ofIsoHom υ` and by `e` is natural. -/
theorem conj_map_ofIsoHom {A A' : a ⟶ a} (θ : A ⟶ A') :
    (e.ofIsoHom υ).conj.map θ ≫ e.inv ◁ (A' ◁ υ.inv) = e.inv ◁ (A ◁ υ.inv) ≫ e.conj.map θ := by
  simp only [conj_map, conj_obj, ofIsoHom_inv, ofIsoHom_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (θ ▷ f' ≫ A' ◁ υ.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ υ.inv ≫ θ ▷ e.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by
      bicategory

/-- `ν` is compatible with the unit constraints. -/
theorem conjUnit_ofIsoHom :
    (e.ofIsoHom υ).conjUnit.hom ≫ e.inv ◁ (𝟙 a ◁ υ.inv) = e.conjUnit.hom := by
  simp only [conjUnit_hom, ofIsoHom_inv, ofIsoHom_hom, ofIsoHom_counit, Iso.trans_inv,
    whiskerLeftIso_inv, Iso.symm_inv]
  calc
    _ = 𝟙 _ ⊗≫ e.counit.inv ⊗≫ e.inv ◁ (υ.hom ≫ υ.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

/-- `ν` is compatible with the tensor constraints. -/
theorem conjMul_ofIsoHom (A A' : a ⟶ a) :
    ((e.ofIsoHom υ).conjMul A A').hom ≫ e.inv ◁ ((A ≫ A') ◁ υ.inv) =
      (e.inv ◁ (A ◁ υ.inv)) ▷ (e.ofIsoHom υ).conj.obj A' ≫
        e.conj.obj A ◁ (e.inv ◁ (A' ◁ υ.inv)) ≫ (e.conjMul A A').hom := by
  simp only [conjMul_hom, conj_obj, ofIsoHom_inv, ofIsoHom_hom, ofIsoHom_unit, Iso.trans_inv,
    whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ (υ.inv ▷ (e.inv ≫ (A' ≫ f')))) ⊗≫
          e.inv ◁ (A ◁ (e.unit.inv ▷ (A' ≫ f') ≫ 𝟙 a ◁ (A' ◁ υ.inv))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (A ◁ (υ.inv ▷ (e.inv ≫ (A' ≫ f')))) ⊗≫
          e.inv ◁ (A ◁ ((e.hom ≫ e.inv) ◁ (A' ◁ υ.inv) ≫ e.unit.inv ▷ (A' ≫ e.hom))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange e.unit.inv (A' ◁ υ.inv)]
    _ = _ := by
      bicategory

end OfIsoHom

section Nat

variable {C : Type u'} [Bicategory.{w', v'} C] {F G : B ⥤ᵖ C} {a : B}
  (e : F.obj a ≌ G.obj a) (n : ∀ f : a ⟶ a, F.map f ≫ e.hom ≅ e.hom ≫ G.map f)

/-- The conjugated naturality cell `Λ_f : e^• ⊙ F f ⊙ e ⟶ G f`. -/
def conjNat (f : a ⟶ a) : e.conj.obj (F.map f) ⟶ G.map f :=
  e.inv ◁ (n f).hom ≫ (α_ e.inv e.hom (G.map f)).inv ≫ e.counit.hom ▷ G.map f ≫
    (λ_ (G.map f)).hom

theorem conjNat_naturality {f g : a ⟶ a} (η : f ⟶ g)
    (hn : F.map₂ η ▷ e.hom ≫ (n g).hom = (n f).hom ≫ e.hom ◁ G.map₂ η) :
    e.conj.map (F.map₂ η) ≫ conjNat e n g = conjNat e n f ≫ G.map₂ η := by
  simp only [conjNat, conj_map, conj_obj]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (F.map₂ η ▷ e.hom ≫ (n g).hom) ⊗≫ e.counit.hom ▷ G.map g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ ((n f).hom ≫ e.hom ◁ G.map₂ η) ⊗≫ e.counit.hom ▷ G.map g ⊗≫ 𝟙 _ := by
      rw [hn]
    _ = 𝟙 _ ⊗≫ e.inv ◁ (n f).hom ⊗≫
          ((e.inv ≫ e.hom) ◁ G.map₂ η ≫ e.counit.hom ▷ G.map g) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (n f).hom ⊗≫
          (e.counit.hom ▷ G.map f ≫ 𝟙 (G.obj a) ◁ G.map₂ η) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange e.counit.hom (G.map₂ η)]
    _ = _ := by
      bicategory

theorem conjNat_unit
    (hid : (n (𝟙 a)).hom ≫ e.hom ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ e.hom ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv) :
    e.conjUnit.hom ≫ e.conj.map (F.mapId a).inv ≫ conjNat e n (𝟙 a) = (G.mapId a).inv := by
  have hid' : (n (𝟙 a)).hom = ((F.mapId a).hom ▷ e.hom ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ≫
      e.hom ◁ (G.mapId a).inv := by
    rw [← hid, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  simp only [conjNat, conjUnit_hom, conj_map, conj_obj, hid']
  calc
    _ = 𝟙 _ ⊗≫ e.counit.inv ⊗≫
          e.inv ◁ (((F.mapId a).inv ▷ e.hom ≫ (F.mapId a).hom ▷ e.hom) ≫ (λ_ e.hom).hom) ⊗≫
          ((e.inv ≫ e.hom) ◁ (G.mapId a).inv ≫ e.counit.hom ▷ G.map (𝟙 a)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ⊗≫ e.inv ◁ (λ_ e.hom).hom ⊗≫
          (e.counit.hom ▷ 𝟙 (G.obj a) ≫ 𝟙 (G.obj a) ◁ (G.mapId a).inv) ⊗≫ 𝟙 _ := by
      rw [inv_hom_whiskerRight, Category.id_comp, whisker_exchange e.counit.hom (G.mapId a).inv]
    _ = 𝟙 _ ⊗≫ (e.counit.inv ≫ e.counit.hom) ⊗≫ (G.mapId a).inv := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

theorem conjNat_tensor (f g : a ⟶ a)
    (hcomp : (n (f ≫ g)).hom ≫ e.hom ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ e.hom ≫ (α_ _ _ _).hom ≫ F.map f ◁ (n g).hom ≫ (α_ _ _ _).inv ≫
        (n f).hom ▷ G.map g ≫ (α_ _ _ _).hom) :
    (e.conjMul (F.map f) (F.map g)).hom ≫ e.conj.map (F.mapComp f g).inv ≫ conjNat e n (f ≫ g) =
      conjNat e n f ▷ e.conj.obj (F.map g) ≫ G.map f ◁ conjNat e n g ≫ (G.mapComp f g).inv := by
  have hcomp' : (n (f ≫ g)).hom = ((F.mapComp f g).hom ▷ e.hom ≫ (α_ _ _ _).hom ≫
      F.map f ◁ (n g).hom ≫ (α_ _ _ _).inv ≫ (n f).hom ▷ G.map g ≫ (α_ _ _ _).hom) ≫
      e.hom ◁ (G.mapComp f g).inv := by
    rw [← hcomp, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  simp only [conjMul_hom, conjNat, conj_map, conj_obj, hcomp']
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (F.map f ◁ (e.unit.inv ▷ (F.map g ≫ e.hom))) ⊗≫
          e.inv ◁ (((F.mapComp f g).inv ≫ (F.mapComp f g).hom) ▷ e.hom) ⊗≫
          e.inv ◁ (F.map f ◁ (n g).hom) ⊗≫ e.inv ◁ ((n f).hom ▷ G.map g) ⊗≫
          e.inv ◁ (e.hom ◁ (G.mapComp f g).inv) ⊗≫ e.counit.hom ▷ G.map (f ≫ g) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (F.map f ◁ (e.unit.inv ▷ (F.map g ≫ e.hom) ≫ 𝟙 (F.obj a) ◁ (n g).hom)) ⊗≫
          e.inv ◁ ((n f).hom ▷ G.map g) ⊗≫
          ((e.inv ≫ e.hom) ◁ (G.mapComp f g).inv ≫ e.counit.hom ▷ G.map (f ≫ g)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (F.map f ◁ ((e.hom ≫ e.inv) ◁ (n g).hom ≫
          e.unit.inv ▷ (e.hom ≫ G.map g))) ⊗≫
          e.inv ◁ ((n f).hom ▷ G.map g) ⊗≫
          (e.counit.hom ▷ (G.map f ≫ G.map g) ≫ 𝟙 (G.obj a) ◁ (G.mapComp f g).inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange e.unit.inv (n g).hom,
        whisker_exchange e.counit.hom (G.mapComp f g).inv]
    _ = 𝟙 _ ⊗≫ e.inv ◁ (F.map f ◁ ((e.hom ≫ e.inv) ◁ (n g).hom)) ⊗≫
          e.inv ◁ (F.map f ◁ (((α_ e.hom e.inv e.hom).inv ≫ e.unit.inv ▷ e.hom ≫
            (λ_ e.hom).hom) ▷ G.map g)) ⊗≫
          e.inv ◁ ((n f).hom ▷ G.map g) ⊗≫ e.counit.hom ▷ (G.map f ≫ G.map g) ⊗≫
          (G.mapComp f g).inv := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (F.map f ◁ ((e.hom ≫ e.inv) ◁ (n g).hom)) ⊗≫
          e.inv ◁ (F.map f ◁ ((e.hom ◁ e.counit.hom ≫ (ρ_ e.hom).hom) ▷ G.map g)) ⊗≫
          e.inv ◁ ((n f).hom ▷ G.map g) ⊗≫ e.counit.hom ▷ (G.map f ≫ G.map g) ⊗≫
          (G.mapComp f g).inv := by
      rw [left_triangle_hom']
    _ = 𝟙 _ ⊗≫ ((e.inv ≫ (F.map f ≫ e.hom)) ◁
            (e.inv ◁ (n g).hom ≫ (α_ e.inv e.hom (G.map g)).inv ≫ e.counit.hom ▷ G.map g ≫
              (λ_ (G.map g)).hom) ≫
          (e.inv ◁ (n f).hom ≫ (α_ e.inv e.hom (G.map f)).inv ≫ e.counit.hom ▷ G.map f ≫
              (λ_ (G.map f)).hom) ▷ G.map g) ⊗≫ (G.mapComp f g).inv := by
      bicategory
    _ = _ := by
      rw [whisker_exchange
        (e.inv ◁ (n f).hom ≫ (α_ e.inv e.hom (G.map f)).inv ≫ e.counit.hom ▷ G.map f ≫
          (λ_ (G.map f)).hom)
        (e.inv ◁ (n g).hom ≫ (α_ e.inv e.hom (G.map g)).inv ≫ e.counit.hom ▷ G.map g ≫
          (λ_ (G.map g)).hom)]
      bicategory

end Nat

end CategoryTheory.Bicategory.Equivalence

namespace CategoryTheory.Pseudofunctor

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C)

/-- The associativity axiom of a pseudofunctor with its composition constraints inverted: the
associativity (MF3) of `(F.mapFunctor a a, χ⁻¹, ι⁻¹)` as a monoidal functor `End(a) ⥤ End(F a)`,
written for any composable `f, g, h`. -/
theorem mapComp_inv_associativity {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫ F.map₂ (α_ f g h).hom =
      (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ (F.mapComp g h).inv ≫
        (F.mapComp f (g ≫ h)).inv := by
  rw [F.map₂_associator]
  simp

/-- The left unit axiom of a pseudofunctor with its constraints inverted (MF1 of
`(F.mapFunctor a a, χ⁻¹, ι⁻¹)`). -/
theorem mapComp_inv_left_unitality {a b : B} (f : a ⟶ b) :
    (λ_ (F.map f)).hom =
      (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv ≫ F.map₂ (λ_ f).hom := by
  rw [F.map₂_left_unitor]
  simp

/-- The right unit axiom of a pseudofunctor with its constraints inverted (MF2 of
`(F.mapFunctor a a, χ⁻¹, ι⁻¹)`). -/
theorem mapComp_inv_right_unitality {a b : B} (f : a ⟶ b) :
    (ρ_ (F.map f)).hom =
      F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv ≫ F.map₂ (ρ_ f).hom := by
  rw [F.map₂_right_unitor]
  simp

end CategoryTheory.Pseudofunctor
