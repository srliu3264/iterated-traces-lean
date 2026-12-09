import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.Braided

/-!
# Variations of an invertible modification along a pseudonatural adjoint equivalence

DAG node `lem_variation_of_modification` (created by the G2 split of `lem_braiding_naturality_tensor_factor`).
Let `J, C` be bicategories and `Bicat_ps(J, C)` the bicategory of pseudofunctors `J → C`, pseudonatural
transformations and modifications (Mathlib's scoped `CategoryTheory.Pseudofunctor.StrongTrans.instBicategory`
on `J ⥤ᵖ C`; node `mathlib_pseudofunctor_bicategory`). Let `e : F ⇒ F'` be a pseudonatural adjoint
equivalence with inverse `e^•`, unit `η : 1_F ⇛ e ⊙ e^•` and counit `ε : e^• ⊙ e ⇛ 1_{F'}`
(`Cattrace.Pseudofunctor.AdjEquiv F F'`, node `def_pseudonatural_adjoint_equivalence`: `e.hom`, `e.inv`,
`e.unit`, `e.counit`, with components `e.homApp X`, `e.invApp X`, `e.unitApp X`, `e.counitApp X`).

CLAIM. The variations (V1)-(V4) of `def_braided_monoidal_bicategory` (0) (Stay, *Compact closed
bicategories*, `ccb.tex` lines 666-688, "reversing an edge"), applied componentwise to an invertible
modification `Γ`, give invertible modifications; likewise the full reversal `Γ^•` and the composite units
and counits of vertical composites of pseudonatural adjoint equivalences.

## How it is stated

The four variations, the full reversal and the composite unit and counit are generic constructions in any
bicategory: `Cattrace.varSrcFirst` (V1), `varTgtFirst` (V2), `varSrcLast` (V3), `varTgtLast` (V4),
`fullMate` (`Γ^•`), `compUnit₂`, `compCounit₂` of `Cattrace.Bicategory.Monoidal.Basic` (section
"Variations", the Lean form of `def_braided_monoidal_bicategory` (0)). Applied *in the bicategory*
`Bicat_ps(J, C)` they produce the invertible modifications the node asks for, with the fields built as the
composite 2-cell of the node's step 2: for `Γ : e.hom ≫ σ' ≅ τ`, `Cattrace.varSrcFirst e.counit Γ : σ' ≅ e.inv ≫ τ`
is an isomorphism in the hom-category of `Bicat_ps(J, C)`, i.e. an invertible modification `σ' ⇛ e^• ⊙ τ`
(`mathlib_invertible_modification`), whose `.hom.as` is a `Modification` with the modification axiom as its
`naturality` field. So the modification axiom is automatic (the node's note), nothing is `sorry`, and the
node's content is the **componentwise formula**: the component at `X` of the variation taken in
`Bicat_ps(J, C)` is the variation, in `C`, of the components (the node's step 1: the whiskerings, associator
and unitors of `Bicat_ps(J, C)` are those of `C` componentwise, Mathlib's `whiskerLeft_as_app`,
`whiskerRight_as_app`, `associator_hom_as_app`, `leftUnitor_hom_as_app`, `rightUnitor_hom_as_app` and their
inverses, `Modification.vcomp_app`).

* Generic component lemmas, for arbitrary invertible modifications `ε`, `η`, `Γ` in `Bicat_ps(J, C)`:
  `isoApp_varSrcFirst : isoApp (varSrcFirst ε Γ) X = varSrcFirst (isoApp ε X) (isoApp Γ X)`, and likewise
  `isoApp_varTgtFirst`, `isoApp_varSrcLast`, `isoApp_varTgtLast`, `isoApp_fullMate`, `isoApp_compUnit₂`,
  `isoApp_compCounit₂`; each holding by `rfl`, the structure of `Bicat_ps(J, C)` being componentwise by definition.
* The node's variations along a pseudonatural adjoint equivalence `e`, named for the users
  (`lem_braiding_naturality_tensor_factor`, `lem_braiding_unit`): `AdjEquiv.varSrcFirst e Γ` (V1),
  `AdjEquiv.varTgtFirst e Γ` (V2), `AdjEquiv.varSrcLast e Γ` (V3), `AdjEquiv.varTgtLast e Γ` (V4), each the
  generic construction at `e.counit`, resp. `e.unit`, and `AdjEquiv.fullMate e₁ e₂ Γ` (`Γ^•`, for
  `Γ : e₁.hom ≅ e₂.hom`); with the component lemmas `AdjEquiv.varSrcFirst_app`,
  `(e.varSrcFirst Γ).hom.as.app X = (Cattrace.varSrcFirst (e.counitApp X) (isoApp Γ X)).hom` (and `_inv_app`),
  so that the components are G2's cells on the nose, and the modification axiom in componentwise form,
  `AdjEquiv.varSrcFirst_naturality`: for `f : X ⟶ Y`,
  `F'.map f ◁ (varSrcFirst (e.counitApp Y) (isoApp Γ Y)).hom ≫ ((e.inv ≫ τ).naturality f).hom =
  (σ'.naturality f).hom ≫ (varSrcFirst (e.counitApp X) (isoApp Γ X)).hom ▷ G.map f`, where
  `((e.inv ≫ τ).naturality f).hom` is the naturality 2-cell of the vertical composite (Mathlib
  `StrongTrans.comp_naturality_hom`, the node's `compNat`); likewise for the other three. This is the form
  in which `lem_braiding_naturality_tensor_factor` reads the axiom of the varied hexagon modifications
  `Ŝ` (V1 then V3 of `S`), `R̂` (its steps 3, 5, 6).
* Composite units and counits (the node's step 3) are `compUnit₂ η₁ η₂`, `compCounit₂ ε₁ ε₂` in
  `Bicat_ps(J, C)`, with components the composite units and counits of the components
  (`isoApp_compUnit₂`, `isoApp_compCounit₂`); the full reversal between composites is the generic `fullMate`
  with them, `isoApp_fullMate` giving its components.

## Conventions

Composition is diagrammatic (`f ≫ g` is "`f` then `g`"), as in the DAG nodes `mathlib_bicategory` and
`mathlib_pseudofunctor_bicategory`; in `Bicat_ps(J, C)`, `σ ≫ τ` is `StrongTrans.vcomp` with components
`σ.app X ≫ τ.app X`, `𝟙 F` has components `𝟙 (F.obj X)`, the whiskerings, associator and unitors are those
of `C` componentwise. Mathlib's naturality 2-cell of a transformation points from `F f ⊙ σ_Y` to `σ_X ⊙ G f`
(`mathlib_pseudonatural_transformation`). The letters of the node: `e = e.hom`, `e^• = e.inv`, `Γ^{[e]}`
for (V1) is `e.varSrcFirst Γ`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Pseudofunctor

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-! ### The componentwise formulas, for arbitrary invertible modifications -/

section Generic

variable {F F' G : CategoryTheory.Pseudofunctor J C} {e : F ⟶ F'} {e' : F' ⟶ F}

/-- (V1) componentwise. For a pseudonatural transformation `e : F ⇒ F'` with an inverse `e'` and an
invertible modification `ε : e' ⊙ e ⇛ 1_{F'}`, and an invertible modification `Γ : e ⊙ σ' ⇛ τ`, the
variation `varSrcFirst ε Γ : σ' ⇛ e' ⊙ τ` taken in `Bicat_ps(J, C)` has component at `X` the variation
(V1) in `C` of `Γ_X` along `e_X` with `ε_X`: `(l°_{σ'_X})⁻¹ ; (ε_X⁻¹ ▷ σ'_X) ; a° ; (e'_X ◁ Γ_X)` (the node's
`Γ^{[e]}_X`). The node's step 1: the whiskerings, associator and unitors of `Bicat_ps(J, C)` are those of
`C` componentwise. -/
theorem isoApp_varSrcFirst (ε : e' ≫ e ≅ 𝟙 F') {σ' : F' ⟶ G} {τ : F ⟶ G} (Γ : e ≫ σ' ≅ τ) (X : J) :
    isoApp (varSrcFirst ε Γ) X = varSrcFirst (isoApp ε X) (isoApp Γ X) :=
  rfl

/-- (V2) componentwise: for `Γ : τ ⇛ e ⊙ σ'`, the variation `varTgtFirst ε Γ : e' ⊙ τ ⇛ σ'` in
`Bicat_ps(J, C)` has component at `X` the variation (V2) of `Γ_X`: `(e'_X ◁ Γ_X) ; a°⁻¹ ; (ε_X ▷ σ'_X) ; l°`. -/
theorem isoApp_varTgtFirst (ε : e' ≫ e ≅ 𝟙 F') {τ : F ⟶ G} {σ' : F' ⟶ G} (Γ : τ ≅ e ≫ σ') (X : J) :
    isoApp (varTgtFirst ε Γ) X = varTgtFirst (isoApp ε X) (isoApp Γ X) :=
  rfl

/-- (V3) componentwise: for an invertible modification `η : 1_F ⇛ e ⊙ e'`, `σ : G ⇒ F`, `τ' : G ⇒ F'` and
`Γ : σ ⊙ e ⇛ τ'`, the variation `varSrcLast η Γ : σ ⇛ τ' ⊙ e'` in `Bicat_ps(J, C)` has component at `X` the
variation (V3) of `Γ_X`: `(r°)⁻¹ ; (σ_X ◁ η_X) ; a°⁻¹ ; (Γ_X ▷ e'_X)`. -/
theorem isoApp_varSrcLast (η : 𝟙 F ≅ e ≫ e') {σ : G ⟶ F} {τ' : G ⟶ F'} (Γ : σ ≫ e ≅ τ') (X : J) :
    isoApp (varSrcLast η Γ) X = varSrcLast (isoApp η X) (isoApp Γ X) :=
  rfl

/-- (V4) componentwise: for `Γ : τ' ⇛ σ ⊙ e`, the variation `varTgtLast η Γ : τ' ⊙ e' ⇛ σ` in
`Bicat_ps(J, C)` has component at `X` the variation (V4) of `Γ_X`: `(Γ_X ▷ e'_X) ; a° ; (σ_X ◁ η_X⁻¹) ; r°`. -/
theorem isoApp_varTgtLast (η : 𝟙 F ≅ e ≫ e') {τ' : G ⟶ F'} {σ : G ⟶ F} (Γ : τ' ≅ σ ≫ e) (X : J) :
    isoApp (varTgtLast η Γ) X = varTgtLast (isoApp η X) (isoApp Γ X) :=
  rfl

end Generic

section GenericComposites

variable {P Q R : CategoryTheory.Pseudofunctor J C}

/-- The full reversal `Γ^•` componentwise (the node's last clause): for pseudonatural transformations
`E₁, E₂ : P ⇒ Q` with inverses `E₁', E₂' : Q ⇒ P`, invertible modifications `ε₁ : E₁' ⊙ E₁ ⇛ 1_Q` (the
counit of `E₁`, `compCounit₂` for a composite), `η₂ : 1_P ⇛ E₂ ⊙ E₂'` (the unit of `E₂`, `compUnit₂` for a
composite) and `Γ : E₁ ⇛ E₂`, the full reversal `fullMate ε₁ η₂ Γ : E₁' ⇛ E₂'` taken in `Bicat_ps(J, C)` has
component at `X` the full reversal in `C` of the components,
`(E₁'_X ◁ (η₂)_X) ; ((E₁'_X ◁ Γ_X⁻¹) ▷ E₂'_X) ; ((ε₁)_X ▷ E₂'_X)` with the unitors and associators of `C`. -/
theorem isoApp_fullMate {E₁ E₂ : P ⟶ Q} {E₁' E₂' : Q ⟶ P} (ε₁ : E₁' ≫ E₁ ≅ 𝟙 Q) (η₂ : 𝟙 P ≅ E₂ ≫ E₂')
    (Γ : E₁ ≅ E₂) (X : J) :
    isoApp (fullMate ε₁ η₂ Γ) X = fullMate (isoApp ε₁ X) (isoApp η₂ X) (isoApp Γ X) :=
  rfl

/-- The composite unit componentwise (the node's step 3): for `s₁ : P ⇒ Q`, `s₂ : Q ⇒ R` with inverses
`t₁`, `t₂` and units `η₁ : 1_P ⇛ s₁ ⊙ t₁`, `η₂ : 1_Q ⇛ s₂ ⊙ t₂`, the unit `compUnit₂ η₁ η₂ : 1_P ⇛ (s₁ ⊙ s₂) ⊙ (t₂ ⊙ t₁)`
of the vertical composite, taken in `Bicat_ps(J, C)`, has component at `X` the composite unit in `C` of
`(η₁)_X`, `(η₂)_X`. -/
theorem isoApp_compUnit₂ {s₁ : P ⟶ Q} {t₁ : Q ⟶ P} {s₂ : Q ⟶ R} {t₂ : R ⟶ Q}
    (η₁ : 𝟙 P ≅ s₁ ≫ t₁) (η₂ : 𝟙 Q ≅ s₂ ≫ t₂) (X : J) :
    isoApp (compUnit₂ η₁ η₂) X = compUnit₂ (isoApp η₁ X) (isoApp η₂ X) :=
  rfl

/-- The composite counit componentwise (the node's step 3): for counits `ε₁ : t₁ ⊙ s₁ ⇛ 1_Q`,
`ε₂ : t₂ ⊙ s₂ ⇛ 1_R`, the counit `compCounit₂ ε₁ ε₂ : (t₂ ⊙ t₁) ⊙ (s₁ ⊙ s₂) ⇛ 1_R` of the vertical composite,
taken in `Bicat_ps(J, C)`, has component at `X` the composite counit in `C` of `(ε₁)_X`, `(ε₂)_X`. -/
theorem isoApp_compCounit₂ {s₁ : P ⟶ Q} {t₁ : Q ⟶ P} {s₂ : Q ⟶ R} {t₂ : R ⟶ Q}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 Q) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 R) (X : J) :
    isoApp (compCounit₂ ε₁ ε₂) X = compCounit₂ (isoApp ε₁ X) (isoApp ε₂ X) :=
  rfl

end GenericComposites

/-! ### The variations along a pseudonatural adjoint equivalence -/

namespace AdjEquiv

variable {F F' G : CategoryTheory.Pseudofunctor J C} (e : AdjEquiv F F')

section V1

variable {σ' : F' ⟶ G} {τ : F ⟶ G} (Γ : e.hom ≫ σ' ≅ τ)

/-- (V1): for the pseudonatural adjoint equivalence `e : F ⇒ F'` and an invertible modification
`Γ : e ⊙ σ' ⇛ τ`, the invertible modification `Γ^{[e]} : σ' ⇛ e^• ⊙ τ`, built in `Bicat_ps(J, C)` as the
composite `(l°_{σ'})⁻¹ · (ε⁻¹ ▷ σ') · a° · (e^• ◁ Γ)` (the node's step 2; `Cattrace.varSrcFirst` at the
counit `e.counit`). Its component at `X` is the variation (V1) of `Γ_X` along `e_X`
(`varSrcFirst_app`), and its modification axiom is `varSrcFirst_naturality`. -/
def varSrcFirst : σ' ≅ e.inv ≫ τ :=
  Cattrace.varSrcFirst e.counit Γ

/-- The component of `Γ^{[e]}` (V1) at `X` is the variation (V1) in `C` of `Γ_X` along `e_X` with the
counit `ε_X`: `(l°_{σ'_X})⁻¹ ; (ε_X⁻¹ ▷ σ'_X) ; a° ; (e^•_X ◁ Γ_X)`. -/
@[simp]
theorem varSrcFirst_app (X : J) :
    (e.varSrcFirst Γ).hom.as.app X = (Cattrace.varSrcFirst (e.counitApp X) (isoApp Γ X)).hom :=
  rfl

/-- The component of the inverse of `Γ^{[e]}` (V1) at `X`. -/
@[simp]
theorem varSrcFirst_inv_app (X : J) :
    (e.varSrcFirst Γ).inv.as.app X = (Cattrace.varSrcFirst (e.counitApp X) (isoApp Γ X)).inv :=
  rfl

/-- The modification axiom of `Γ^{[e]}` (V1) in componentwise form (the node's "consequently"): for
`f : X ⟶ Y`, `(F'(f) ◁ Γ^{[e]}_Y) ; (e^• ⊙ τ)_f = σ'_f ; (Γ^{[e]}_X ▷ G(f))`, with `(e^• ⊙ τ)_f` the naturality
2-cell of the vertical composite (`StrongTrans.comp_naturality_hom`, the node's `compNat`). It is the
`naturality` field of the modification `(e.varSrcFirst Γ).hom.as`, read through `varSrcFirst_app`. -/
theorem varSrcFirst_naturality {X Y : J} (f : X ⟶ Y) :
    F'.map f ◁ (Cattrace.varSrcFirst (e.counitApp Y) (isoApp Γ Y)).hom ≫ ((e.inv ≫ τ).naturality f).hom =
      (σ'.naturality f).hom ≫ (Cattrace.varSrcFirst (e.counitApp X) (isoApp Γ X)).hom ▷ G.map f :=
  (e.varSrcFirst Γ).hom.as.naturality f

end V1

section V2

variable {τ : F ⟶ G} {σ' : F' ⟶ G} (Γ : τ ≅ e.hom ≫ σ')

/-- (V2): for `Γ : τ ⇛ e ⊙ σ'`, the invertible modification `e^• ⊙ τ ⇛ σ'`, built in `Bicat_ps(J, C)` as
`(e^• ◁ Γ) · a°⁻¹ · (ε ▷ σ') · l°` (`Cattrace.varTgtFirst` at `e.counit`). -/
def varTgtFirst : e.inv ≫ τ ≅ σ' :=
  Cattrace.varTgtFirst e.counit Γ

/-- The component of the variation (V2) at `X` is the variation (V2) in `C` of `Γ_X`:
`(e^•_X ◁ Γ_X) ; a°⁻¹ ; (ε_X ▷ σ'_X) ; l°`. -/
@[simp]
theorem varTgtFirst_app (X : J) :
    (e.varTgtFirst Γ).hom.as.app X = (Cattrace.varTgtFirst (e.counitApp X) (isoApp Γ X)).hom :=
  rfl

/-- The component of the inverse of the variation (V2) at `X`. -/
@[simp]
theorem varTgtFirst_inv_app (X : J) :
    (e.varTgtFirst Γ).inv.as.app X = (Cattrace.varTgtFirst (e.counitApp X) (isoApp Γ X)).inv :=
  rfl

/-- The modification axiom of the variation (V2) in componentwise form, for the transformations
`e^• ⊙ τ` and `σ'`. -/
theorem varTgtFirst_naturality {X Y : J} (f : X ⟶ Y) :
    F'.map f ◁ (Cattrace.varTgtFirst (e.counitApp Y) (isoApp Γ Y)).hom ≫ (σ'.naturality f).hom =
      ((e.inv ≫ τ).naturality f).hom ≫
        (Cattrace.varTgtFirst (e.counitApp X) (isoApp Γ X)).hom ▷ G.map f :=
  (e.varTgtFirst Γ).hom.as.naturality f

end V2

section V3

variable {σ : G ⟶ F} {τ' : G ⟶ F'} (Γ : σ ≫ e.hom ≅ τ')

/-- (V3): for `σ : G ⇒ F`, `τ' : G ⇒ F'` and `Γ : σ ⊙ e ⇛ τ'`, the invertible modification `σ ⇛ τ' ⊙ e^•`,
built in `Bicat_ps(J, C)` as `(r°)⁻¹ · (σ ◁ η) · a°⁻¹ · (Γ ▷ e^•)` (`Cattrace.varSrcLast` at the unit
`e.unit`). -/
def varSrcLast : σ ≅ τ' ≫ e.inv :=
  Cattrace.varSrcLast e.unit Γ

/-- The component of the variation (V3) at `X` is the variation (V3) in `C` of `Γ_X`:
`(r°)⁻¹ ; (σ_X ◁ η_X) ; a°⁻¹ ; (Γ_X ▷ e^•_X)`. -/
@[simp]
theorem varSrcLast_app (X : J) :
    (e.varSrcLast Γ).hom.as.app X = (Cattrace.varSrcLast (e.unitApp X) (isoApp Γ X)).hom :=
  rfl

/-- The component of the inverse of the variation (V3) at `X`. -/
@[simp]
theorem varSrcLast_inv_app (X : J) :
    (e.varSrcLast Γ).inv.as.app X = (Cattrace.varSrcLast (e.unitApp X) (isoApp Γ X)).inv :=
  rfl

/-- The modification axiom of the variation (V3) in componentwise form, for the transformations `σ` and
`τ' ⊙ e^•`. -/
theorem varSrcLast_naturality {X Y : J} (f : X ⟶ Y) :
    G.map f ◁ (Cattrace.varSrcLast (e.unitApp Y) (isoApp Γ Y)).hom ≫ ((τ' ≫ e.inv).naturality f).hom =
      (σ.naturality f).hom ≫ (Cattrace.varSrcLast (e.unitApp X) (isoApp Γ X)).hom ▷ F.map f :=
  (e.varSrcLast Γ).hom.as.naturality f

end V3

section V4

variable {τ' : G ⟶ F'} {σ : G ⟶ F} (Γ : τ' ≅ σ ≫ e.hom)

/-- (V4): for `Γ : τ' ⇛ σ ⊙ e`, the invertible modification `τ' ⊙ e^• ⇛ σ`, built in `Bicat_ps(J, C)` as
`(Γ ▷ e^•) · a° · (σ ◁ η⁻¹) · r°` (`Cattrace.varTgtLast` at `e.unit`). -/
def varTgtLast : τ' ≫ e.inv ≅ σ :=
  Cattrace.varTgtLast e.unit Γ

/-- The component of the variation (V4) at `X` is the variation (V4) in `C` of `Γ_X`:
`(Γ_X ▷ e^•_X) ; a° ; (σ_X ◁ η_X⁻¹) ; r°`. -/
@[simp]
theorem varTgtLast_app (X : J) :
    (e.varTgtLast Γ).hom.as.app X = (Cattrace.varTgtLast (e.unitApp X) (isoApp Γ X)).hom :=
  rfl

/-- The component of the inverse of the variation (V4) at `X`. -/
@[simp]
theorem varTgtLast_inv_app (X : J) :
    (e.varTgtLast Γ).inv.as.app X = (Cattrace.varTgtLast (e.unitApp X) (isoApp Γ X)).inv :=
  rfl

/-- The modification axiom of the variation (V4) in componentwise form, for the transformations
`τ' ⊙ e^•` and `σ`. -/
theorem varTgtLast_naturality {X Y : J} (f : X ⟶ Y) :
    G.map f ◁ (Cattrace.varTgtLast (e.unitApp Y) (isoApp Γ Y)).hom ≫ (σ.naturality f).hom =
      ((τ' ≫ e.inv).naturality f).hom ≫
        (Cattrace.varTgtLast (e.unitApp X) (isoApp Γ X)).hom ▷ F.map f :=
  (e.varTgtLast Γ).hom.as.naturality f

end V4

section FullReversal

variable {P Q : CategoryTheory.Pseudofunctor J C} (e₁ e₂ : AdjEquiv P Q) (Γ : e₁.hom ≅ e₂.hom)

/-- The full reversal `Γ^• : e₁^• ⇛ e₂^•` of an invertible modification `Γ : e₁ ⇛ e₂` between two
pseudonatural adjoint equivalences `P ⇒ Q` (the node's last clause), built in `Bicat_ps(J, C)` as
`(e₁^• ◁ η₂) · ((e₁^• ◁ Γ⁻¹) ▷ e₂^•) · (ε₁ ▷ e₂^•)` with the unitors and associator
(`Cattrace.fullMate` at `e₁.counit`, `e₂.unit`). For `e₁`, `e₂` vertical composites of pseudonatural adjoint
equivalences, use the generic `fullMate` with the composite unit and counit `compUnit₂`, `compCounit₂`
(`isoApp_fullMate`, `isoApp_compUnit₂`, `isoApp_compCounit₂`). -/
def fullMate : e₁.inv ≅ e₂.inv :=
  Cattrace.fullMate e₁.counit e₂.unit Γ

/-- The component of the full reversal at `X` is the full reversal in `C` of `Γ_X` with `(ε₁)_X`, `(η₂)_X`. -/
@[simp]
theorem fullMate_app (X : J) :
    (fullMate e₁ e₂ Γ).hom.as.app X =
      (Cattrace.fullMate (e₁.counitApp X) (e₂.unitApp X) (isoApp Γ X)).hom :=
  rfl

/-- The component of the inverse of the full reversal at `X`. -/
@[simp]
theorem fullMate_inv_app (X : J) :
    (fullMate e₁ e₂ Γ).inv.as.app X =
      (Cattrace.fullMate (e₁.counitApp X) (e₂.unitApp X) (isoApp Γ X)).inv :=
  rfl

/-- The modification axiom of the full reversal in componentwise form, for the transformations `e₁^•`
and `e₂^•`. -/
theorem fullMate_naturality {X Y : J} (f : X ⟶ Y) :
    Q.map f ◁ (Cattrace.fullMate (e₁.counitApp Y) (e₂.unitApp Y) (isoApp Γ Y)).hom ≫
        (e₂.inv.naturality f).hom =
      (e₁.inv.naturality f).hom ≫
        (Cattrace.fullMate (e₁.counitApp X) (e₂.unitApp X) (isoApp Γ X)).hom ▷ P.map f :=
  (fullMate e₁ e₂ Γ).hom.as.naturality f

end FullReversal

end AdjEquiv

end Cattrace.Pseudofunctor
