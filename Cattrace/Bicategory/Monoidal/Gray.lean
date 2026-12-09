import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Cattrace.Bicategory.Monoidal.Dualizable

/-!
# Gray monoids (semistrict monoidal bicategories)

DAG node `def_gray_monoid`. A *Gray monoid* is a monoidal bicategory (`Cattrace.MonoidalBicategory`,
DAG node `def_monoidal_bicategory`) in which the tensor product is strictly associative and unital
on 0-cells and 1-cells and the associator `a`, the unit equivalences `L`, `R` and the modifications
`π`, `λ`, `μ`, `ρ` are identities, while the tensorator `χ = tensor.mapComp` stays an invertible
2-cell subject to the pseudofunctor axioms: the interchanger of a Gray tensor product. Sources:
Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the Cobordism
Hypothesis* (`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
Conventions lines 201-226: the definition of monoidal bicategory is Gurski's, "fully algebraic";
Gray monoids with the convention "first the maps on the left" and the interchange isomorphism
`Σ_{f,g} : (1 ⊗ g)(f ⊗ 1) ⇒ (f ⊗ 1)(1 ⊗ g)`, lines 207-209; the coherence theorem "any monoidal
bicategory is equivalent to a Gray monoid", lines 219-224, DAG node `gurski_thm_coherence_gray_monoid`);
Gurski, *Coherence in Three-Dimensional Category Theory* (CUP 2013), where a Gray monoid is a monoid in
the category `Gray` of 2-categories with the Gray tensor product, equivalently a one-object tricategory
whose underlying bicategory is a 2-category, whose `a`, `l`, `r`, `π`, `λ`, `μ`, `ρ` are identities and
whose composition is a cubical functor; Gordon–Power–Street, *Coherence for tricategories* (1995).

## Design

`Cattrace.IsGrayMonoid B` is a `Prop`-valued class on a given `MonoidalBicategory B` instance, in the
style of Mathlib's `CategoryTheory.Bicategory.Strict`: "identities" are expressed through equalities and
`eqToHom` casts, since the types of 1-cells and 2-cells depend on the 0-cells and 1-cells they connect.
Its fields:

* `strict : Bicategory.Strict B`: the underlying bicategory is a 2-category (Gurski: a Gray monoid is a
  monoid in `Gray`, whose objects are 2-categories; Pstrągowski's proofs in a Gray monoid name no
  constraint 2-cell of the bicategory, lines 229-231).
* `tensor_map_id`, `tensor_mapId_eqToIso`: the tensor product is strictly unitary,
  `U_X ⊗ U_Y = U_{X ⊗ Y}` with the unit constraint `ι = tensor.mapId` the corresponding cast (Gurski's
  cubical functor condition `⊗(1, 1) = 1`; it is what makes "`π` is the identity" meaningful, see below).
* `assocSource_eq : ⊗ ∘ (⊗ × 1) = ⊗ ∘ (1 × ⊗)`, `leftUnitSource_eq : ⊗ ∘ (I, 1) = 1`,
  `rightUnitSource_eq : ⊗ ∘ (1, I) = 1`, equalities of pseudofunctors. These *are* the strict
  associativity and unitality of `⊗`: on 0-cells (`(X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)`, `I ⊗ X = X`, `X ⊗ I = X`,
  the derived `tensorObj_assoc`, `unit_tensorObj`, `tensorObj_unit`), on 1-cells up to the induced casts
  (`tensorHom_assoc`, `id_tensorHom`, `tensorHom_id`), on 2-cells, and for the constraint cells
  (`Cattrace.Pseudofunctor.mapComp_congr_heq`: the tensorator is compatible with the associativity, the
  Gray tensor product axiom). An identity pseudonatural transformation exists only between equal
  pseudofunctors, so these equalities are part of "`a`, `L`, `R` are identities".
* `assocEquiv_eq`, `lunitEquiv_eq`, `runitEquiv_eq`: the associator and the unitors are the identity
  adjoint equivalences transported along those equalities (`Cattrace.Pseudofunctor.AdjEquiv.castId`);
  this fixes their components (`assoc_eqToHom`, `assocInv_eqToHom`, ...), their naturality 2-cells and
  their units and counits (`assocEquiv_unitApp_hom`, ...), all casts.
* `pentagonator_eqToIso`, `leftTwoUnitor_eqToIso`, `middleTwoUnitor_eqToIso`, `rightTwoUnitor_eqToIso`:
  `π`, `λ`, `μ`, `ρ` are the identity modifications. With `a`, `L`, `R` casts and `⊗` strictly unitary,
  the source and target 1-cells of each component are equal casts (`pentSrc_eqToHom`, ...), and the
  identity modification between them is `eqToIso` of that equality (Mathlib's `Strict` pattern
  `λ_ f = eqToIso (id_comp f)`); the field says `∃ h, π = eqToIso h`, `h` being unique.

The other design, a self-contained structure (a 2-category with a strict monoid on 0-cells and 1-cells
and an interchanger `Σ` with the Gray-tensor-product axioms) together with a construction of the
monoidal bicategory it defines, was weighed and not taken: the construction must prove the
pseudofunctor axioms of `⊗` from the Gray axioms, the equality of the composite pseudofunctors, and the
associahedron and unit equations for casts, which is a proof task of stage 3 size, not a definition;
and the node's "is a monoidal bicategory in which ..." is matched literally by the predicate. The
derived simp lemmas below (`assoc_eqToHom`, `lunit_eqToHom`, `pentagonator_eqToIso`, ...) erase `a`,
`L`, `R`, `π`, `λ`, `μ`, `ρ` to casts, so that `pstragowski_thm_strictification_gray_case` can reason
with only the interchanger `Σ_{f,g}` (`Cattrace.MonoidalBicategory.interchanger`, defined from the
tensorator in any monoidal bicategory, Pstrągowski line 208) around.

## The quasistrict change (2026-10-30)

By the human's ruling on `coord/HUMAN.md` question 1 (`coord/changes/quasistrict.md`), every monoidal bicategory of the
project is a Gray monoid: the fields of this class are now also fields of `Cattrace.MonoidalBicategory`, and
`Cattrace.MonoidalBicategory.isGrayMonoid : IsGrayMonoid B` (a theorem, in `Cattrace.Bicategory.Monoidal.Quasistrict`,
activated on demand) derives this class from them. This class and its kit are unchanged, so that the modules assuming
`[IsGrayMonoid B]` compile as before and the kit's simp lemmas stay gated by the instance argument; the congruence
lemmas and `AdjEquiv.castId`, and the four 0-cell equations, moved to `Basic` (names unchanged).

## Conventions

Composition is diagrammatic, `f ≫ g` = "`f` then `g`"; Pstrągowski writes `g ∘ f`. His
`Σ_{f,g} : (1 ⊗ g) ∘ (f ⊗ 1) ⇒ (f ⊗ 1) ∘ (1 ⊗ g)` is `interchanger f g : (f ⊗ₘ 𝟙) ≫ (𝟙 ⊗ₘ g) ≅ (𝟙 ⊗ₘ g) ≫ (f ⊗ₘ 𝟙)`
here. His convention "first the maps on the left", `f ⊗ g := (f ⊗ 1) ∘ ... `, i.e. `(f ⊗ₘ 𝟙) ≫ (𝟙 ⊗ₘ g)`
diagrammatically, holds in this formalization only up to the canonical isomorphism built from the
tensorator (`tensor.mapComp (f ×ₘ 𝟙) (𝟙 ×ₘ g)` and the unitors), because the node keeps `χ` general
rather than imposing Gurski's strict functoriality of `− ⊗ Y` and `X ⊗ −` in each variable separately.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

/-! The congruence lemmas `Cattrace.Pseudofunctor.obj_congr`, ..., and `Cattrace.Pseudofunctor.AdjEquiv.castId` with its lemmas,
formerly declared here, live in `Cattrace.Bicategory.Monoidal.Basic` since the quasistrict change (`coord/changes/quasistrict.md`):
the fields of `Cattrace.MonoidalBicategory` are stated with them. Their simp attributes are attached here, as before, so that
the importers of this module see the simp set they saw and the importers of `Basic` see no new simp lemma. -/
attribute [simp] Cattrace.Pseudofunctor.AdjEquiv.castId_rfl Cattrace.Pseudofunctor.AdjEquiv.castId_homApp
  Cattrace.Pseudofunctor.AdjEquiv.castId_invApp

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- Pstrągowski's interchange isomorphism `Σ_{f,g} : (1 ⊗ g)(f ⊗ 1) ⇒ (f ⊗ 1)(1 ⊗ g)` (line 208; in
diagrammatic order from `(f ⊗ 1) ≫ (1 ⊗ g)` to `(1 ⊗ g) ≫ (f ⊗ 1)`), built from the tensorator of
`⊗` in any monoidal bicategory: the inverse tensorator `(f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g) ≅ (f ≫ 𝟙 X') ⊗ₘ (𝟙 Y ≫ g)`,
then `⊗` applied to the unitors `(ρ_ f ≪≫ (λ_ f).symm, λ_ g ≪≫ (ρ_ g).symm)`, then the tensorator
`(𝟙 X ≫ f) ⊗ₘ (g ≫ 𝟙 Y') ≅ (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y')`. In a Gray monoid it is the only non-identity
constraint cell. -/
def interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g) ≅ (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') :=
  ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm)) ≪≫
    (tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')

/-- `⊗` applied to the pair of an identity 2-cell and a cast is a cast (any monoidal bicategory). -/
theorem tensor_map₂_id_eqToHom {X X' Y Y' : B} (a : X ⟶ X') {k k' : Y ⟶ Y'} (q : k = k') :
    (tensorFun B).map₂ (𝟙 a ×ₘ eqToHom q) = eqToHom (congrArg (fun k => a ⊗ₘ k) q) := by
  subst q
  change (tensorFun B).map₂ (𝟙 (a ×ₘ k)) = _
  rw [(tensorFun B).map₂_id]
  rfl

/-- `⊗` applied to the pair of a cast and an identity 2-cell is a cast (any monoidal bicategory). -/
theorem tensor_map₂_eqToHom_id {X X' Y Y' : B} {a a' : X ⟶ X'} (p : a = a') (k : Y ⟶ Y') :
    (tensorFun B).map₂ (eqToHom p ×ₘ 𝟙 k) = eqToHom (congrArg (fun a => a ⊗ₘ k) p) := by
  subst p
  change (tensorFun B).map₂ (𝟙 (a ×ₘ k)) = _
  rw [(tensorFun B).map₂_id]
  rfl

end MonoidalBicategory

open MonoidalBicategory in
/-- A monoidal bicategory is a *Gray monoid* (semistrict monoidal bicategory; DAG node
`def_gray_monoid`; Pstrągowski, Conventions lines 201-226; Gurski, *Coherence in Three-Dimensional
Category Theory*, a monoid in `Gray`) when its underlying bicategory is a 2-category, its tensor
product is strictly unitary and strictly associative and unital on 0-cells, 1-cells and 2-cells (as
equalities of the pseudofunctors `⊗ ∘ (⊗ × 1) = ⊗ ∘ (1 × ⊗)`, `⊗ ∘ (I, 1) = 1`, `⊗ ∘ (1, I) = 1`), its
associator and unitors are the identity adjoint equivalences transported along those equalities, and
its pentagonator and 2-unitors are the identity modifications, i.e. casts. Only the tensorator
`tensor.mapComp` (the interchanger) remains an invertible 2-cell. -/
class IsGrayMonoid (B : Type u) [Bicategory.{w, v} B] [MonoidalBicategory B] : Prop where
  /-- The underlying bicategory is a 2-category (Gurski: a Gray monoid is a monoid in the category of
  2-categories with the Gray tensor product). -/
  strict : Bicategory.Strict B
  /-- The tensor product is strictly unitary: `U_X ⊗ U_Y = U_{X ⊗ Y}` (the cubical functor condition
  `⊗(1, 1) = 1`). -/
  tensor_map_id (P : B × B) : (tensorFun B).map (𝟙 P) = 𝟙 ((tensorFun B).obj P)
  /-- The unit constraint `ι = tensor.mapId` is the corresponding cast. -/
  tensor_mapId_eqToIso (P : B × B) : (tensorFun B).mapId P = eqToIso (tensor_map_id P)
  /-- Cubical strictness (GM0), right: `− ⊗ Z` is strictly functorial,
  `⊗((f, U_Z) ⊙ (f', U_Z)) = (f ⊗ U_Z) ⊙ (f' ⊗ U_Z)` (Gurski's cubical functor: the composition constraint
  at two pairs whose second components are identities is an identity). -/
  tensorHom_id_comp {X X' X'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (Z : B) :
    (tensorFun B).map ((f ×ₘ 𝟙 Z) ≫ (f' ×ₘ 𝟙 Z)) = (f ⊗ₘ 𝟙 Z) ≫ (f' ⊗ₘ 𝟙 Z)
  /-- Cubical strictness, right: the tensorator at `(f, U_Z), (f', U_Z)` is the cast. -/
  tensor_mapComp_id_right {X X' X'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (Z : B) :
    (tensorFun B).mapComp (f ×ₘ 𝟙 Z) (f' ×ₘ 𝟙 Z) = eqToIso (tensorHom_id_comp f f' Z)
  /-- Cubical strictness (GM0), left: `Z ⊗ −` is strictly functorial,
  `⊗((U_Z, g) ⊙ (U_Z, g')) = (U_Z ⊗ g) ⊙ (U_Z ⊗ g')`. -/
  tensorHom_comp_id (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (tensorFun B).map ((𝟙 Z ×ₘ g) ≫ (𝟙 Z ×ₘ g')) = (𝟙 Z ⊗ₘ g) ≫ (𝟙 Z ⊗ₘ g')
  /-- Cubical strictness, left: the tensorator at `(U_Z, g), (U_Z, g')` is the cast. -/
  tensor_mapComp_id_left (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (tensorFun B).mapComp (𝟙 Z ×ₘ g) (𝟙 Z ×ₘ g') = eqToIso (tensorHom_comp_id Z g g')
  /-- Strict associativity of `⊗`: the pseudofunctors `⊗ ∘ (⊗ × 1)` and `⊗ ∘ (1 × ⊗)` on `B × B × B` are
  equal (on 0-cells, 1-cells, 2-cells and constraint cells). -/
  assocSource_eq : assocSource B (tensorFun B) = assocTarget B (tensorFun B)
  /-- Strict left unitality of `⊗`: the pseudofunctor `X ↦ I ⊗ X` is the identity. -/
  leftUnitSource_eq : leftUnitSource B (tensorFun B) (unitObj B) = CategoryTheory.Pseudofunctor.id B
  /-- Strict right unitality of `⊗`: the pseudofunctor `X ↦ X ⊗ I` is the identity. -/
  rightUnitSource_eq : rightUnitSource B (tensorFun B) (unitObj B) = CategoryTheory.Pseudofunctor.id B
  /-- The associator `a` is the identity adjoint equivalence (transported along `assocSource_eq`). -/
  assocEquiv_eq : assocEquiv B = Pseudofunctor.AdjEquiv.castId assocSource_eq
  /-- The left unitor `L` is the identity adjoint equivalence (transported along `leftUnitSource_eq`). -/
  lunitEquiv_eq : lunitEquiv B = Pseudofunctor.AdjEquiv.castId leftUnitSource_eq
  /-- The right unitor `R` is the identity adjoint equivalence (transported along
  `rightUnitSource_eq`). -/
  runitEquiv_eq : runitEquiv B = Pseudofunctor.AdjEquiv.castId rightUnitSource_eq
  /-- The pentagonator `π` is the identity modification: its components are the casts between the
  (equal) 1-cells `pentSrc` and `pentTgt`. -/
  pentagonator_eqToIso (X Y Z W : B) :
    ∃ h : pentSrc X Y Z W = pentTgt X Y Z W, pentagonator X Y Z W = eqToIso h
  /-- The left 2-unitor `λ` is the identity modification. -/
  leftTwoUnitor_eqToIso (X Y : B) :
    ∃ h : leftTwoUnitorSrc X Y = leftTwoUnitorTgt X Y, leftTwoUnitor X Y = eqToIso h
  /-- The middle 2-unitor `μ` is the identity modification. -/
  middleTwoUnitor_eqToIso (X Y : B) :
    ∃ h : middleTwoUnitorSrc X Y = middleTwoUnitorTgt X Y, middleTwoUnitor X Y = eqToIso h
  /-- The right 2-unitor `ρ` is the identity modification. -/
  rightTwoUnitor_eqToIso (X Y : B) :
    ∃ h : rightTwoUnitorSrc X Y = rightTwoUnitorTgt X Y, rightTwoUnitor X Y = eqToIso h

/-- The underlying bicategory of a Gray monoid is a 2-category. -/
instance (priority := 100) IsGrayMonoid.toStrict {B : Type u} [Bicategory.{w, v} B]
    [MonoidalBicategory B] [IsGrayMonoid B] : Bicategory.Strict B :=
  IsGrayMonoid.strict

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]

/-! ### Strictness on 1-cells (the 0-cell equations `tensorObj_assoc`, `unit_tensorObj`, `tensorObj_unit`, `tensorObj_assoc₄`
live in `Cattrace.Bicategory.Monoidal.Basic` since the quasistrict change, under `[MonoidalBicategory B]` alone) -/

/-- `(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)` up to the casts along `tensorObj_assoc`. -/
theorem tensorHom_assoc {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ g) ⊗ₘ h =
      eqToHom (tensorObj_assoc X Y Z) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ eqToHom (tensorObj_assoc X' Y' Z').symm :=
  Pseudofunctor.map_congr IsGrayMonoid.assocSource_eq (f ×ₘ (g ×ₘ h))

/-- `U_I ⊗ f = f` up to the casts along `unit_tensorObj`. -/
theorem id_tensorHom {X Y : B} (f : X ⟶ Y) :
    𝟙 (unitObj B) ⊗ₘ f = eqToHom (unit_tensorObj X) ≫ f ≫ eqToHom (unit_tensorObj Y).symm :=
  Pseudofunctor.map_congr IsGrayMonoid.leftUnitSource_eq f

/-- `f ⊗ U_I = f` up to the casts along `tensorObj_unit`. -/
theorem tensorHom_id {X Y : B} (f : X ⟶ Y) :
    f ⊗ₘ 𝟙 (unitObj B) = eqToHom (tensorObj_unit X) ≫ f ≫ eqToHom (tensorObj_unit Y).symm :=
  Pseudofunctor.map_congr IsGrayMonoid.rightUnitSource_eq f

/-- `U_X ⊗ U_Y = U_{X ⊗ Y}` in a Gray monoid. -/
@[simp]
theorem id_tensorHom_id (X Y : B) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  IsGrayMonoid.tensor_map_id (X, Y)

/-- The tensor product of a cast of 1-cells is a cast. -/
theorem tensor_map_eqToHom {P Q : B × B} (q : P = Q) :
    (tensorFun B).map (eqToHom q) = eqToHom (congrArg (tensorFun B).obj q) := by
  subst q; simp [IsGrayMonoid.tensor_map_id]

/-- A cast whiskered on the right by a 0-cell is a cast. -/
@[simp]
theorem eqToHom_tensorHom_id {X X' : B} (p : X = X') (W : B) :
    eqToHom p ⊗ₘ 𝟙 W = eqToHom (congrArg (· ⊗ W) p) := by
  subst p; simp

/-- A cast whiskered on the left by a 0-cell is a cast. -/
@[simp]
theorem id_tensorHom_eqToHom (X : B) {W W' : B} (p : W = W') :
    𝟙 X ⊗ₘ eqToHom p = eqToHom (congrArg (X ⊗ ·) p) := by
  subst p; simp

/-! ### Cubical strictness (GM0): `− ⊗ Z` and `Z ⊗ −` are strict -/

/-- `(f ⊙ f') ⊗ U_Z = (f ⊗ U_Z) ⊙ (f' ⊗ U_Z)` in a Gray monoid. -/
theorem comp_tensorHom_id {X X' X'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (Z : B) :
    (f ≫ f') ⊗ₘ 𝟙 Z = (f ⊗ₘ 𝟙 Z) ≫ (f' ⊗ₘ 𝟙 Z) := by
  rw [← IsGrayMonoid.tensorHom_id_comp]
  exact congrArg (tensorFun B).map (Prod.hom_ext rfl (Bicategory.Strict.id_comp (𝟙 Z)).symm)

/-- `U_Z ⊗ (g ⊙ g') = (U_Z ⊗ g) ⊙ (U_Z ⊗ g')` in a Gray monoid. -/
theorem id_tensorHom_comp (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    𝟙 Z ⊗ₘ (g ≫ g') = (𝟙 Z ⊗ₘ g) ≫ (𝟙 Z ⊗ₘ g') := by
  rw [← IsGrayMonoid.tensorHom_comp_id]
  exact congrArg (tensorFun B).map (Prod.hom_ext (Bicategory.Strict.id_comp (𝟙 Z)).symm rfl)

/-- `(f ⊗ U_Z) ⊗ U_W = f ⊗ U_{Z ⊗ W}` up to the casts along `tensorObj_assoc`. -/
theorem tensorHom_id_id_assoc {X X' : B} (f : X ⟶ X') (Z W : B) :
    (f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W =
      eqToHom (tensorObj_assoc X Z W) ≫ (f ⊗ₘ 𝟙 (Z ⊗ W)) ≫ eqToHom (tensorObj_assoc X' Z W).symm := by
  rw [tensorHom_assoc, id_tensorHom_id]

/-- `(U_Z ⊗ f) ⊗ U_W = U_Z ⊗ (f ⊗ U_W)` up to the casts along `tensorObj_assoc`. -/
theorem id_tensorHom_id_assoc (Z : B) {X X' : B} (f : X ⟶ X') (W : B) :
    (𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W =
      eqToHom (tensorObj_assoc Z X W) ≫ (𝟙 Z ⊗ₘ (f ⊗ₘ 𝟙 W)) ≫ eqToHom (tensorObj_assoc Z X' W).symm :=
  tensorHom_assoc (𝟙 Z) f (𝟙 W)

/-! ### The associator and the unitors are casts -/

@[simp]
theorem assoc_eqToHom (X Y Z : B) : assoc X Y Z = eqToHom (tensorObj_assoc X Y Z) := by
  simp only [assoc, IsGrayMonoid.assocEquiv_eq, Pseudofunctor.AdjEquiv.castId_homApp]; rfl

@[simp]
theorem assocInv_eqToHom (X Y Z : B) : assocInv X Y Z = eqToHom (tensorObj_assoc X Y Z).symm := by
  simp only [assocInv, IsGrayMonoid.assocEquiv_eq, Pseudofunctor.AdjEquiv.castId_invApp]; rfl

@[simp]
theorem lunit_eqToHom (X : B) : lunit X = eqToHom (unit_tensorObj X) := by
  simp only [lunit, IsGrayMonoid.lunitEquiv_eq, Pseudofunctor.AdjEquiv.castId_homApp]; rfl

@[simp]
theorem lunitInv_eqToHom (X : B) : lunitInv X = eqToHom (unit_tensorObj X).symm := by
  simp only [lunitInv, IsGrayMonoid.lunitEquiv_eq, Pseudofunctor.AdjEquiv.castId_invApp]; rfl

@[simp]
theorem runit_eqToHom (X : B) : runit X = eqToHom (tensorObj_unit X) := by
  simp only [runit, IsGrayMonoid.runitEquiv_eq, Pseudofunctor.AdjEquiv.castId_homApp]; rfl

@[simp]
theorem runitInv_eqToHom (X : B) : runitInv X = eqToHom (tensorObj_unit X).symm := by
  simp only [runitInv, IsGrayMonoid.runitEquiv_eq, Pseudofunctor.AdjEquiv.castId_invApp]; rfl

/-- `a ⊙ a^• = U` in a Gray monoid. -/
theorem assoc_comp_assocInv (X Y Z : B) : assoc X Y Z ≫ assocInv X Y Z = 𝟙 ((X ⊗ Y) ⊗ Z) := by
  rw [assoc_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `a^• ⊙ a = U` in a Gray monoid. -/
theorem assocInv_comp_assoc (X Y Z : B) : assocInv X Y Z ≫ assoc X Y Z = 𝟙 (X ⊗ (Y ⊗ Z)) := by
  rw [assoc_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `L ⊙ L^• = U` in a Gray monoid. -/
theorem lunit_comp_lunitInv (X : B) : lunit X ≫ lunitInv X = 𝟙 (unitObj B ⊗ X) := by
  rw [lunit_eqToHom, lunitInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `L^• ⊙ L = U` in a Gray monoid. -/
theorem lunitInv_comp_lunit (X : B) : lunitInv X ≫ lunit X = 𝟙 X := by
  rw [lunit_eqToHom, lunitInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `R ⊙ R^• = U` in a Gray monoid. -/
theorem runit_comp_runitInv (X : B) : runit X ≫ runitInv X = 𝟙 (X ⊗ unitObj B) := by
  rw [runit_eqToHom, runitInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- `R^• ⊙ R = U` in a Gray monoid. -/
theorem runitInv_comp_runit (X : B) : runitInv X ≫ runit X = 𝟙 X := by
  rw [runit_eqToHom, runitInv_eqToHom, eqToHom_trans, eqToHom_refl]

/-- The unit `u_a : U ≅ a ⊙ a^•` of the associator adjoint equivalence is the cast (for any proof `p`
of the equation, e.g. `(assoc_comp_assocInv X Y Z).symm`). -/
theorem assocEquiv_unitApp_hom (X Y Z : B) (p : 𝟙 ((X ⊗ Y) ⊗ Z) = assoc X Y Z ≫ assocInv X Y Z) :
    ((assocEquiv B).unitApp (X, Y, Z)).hom = eqToHom p := by
  revert p
  unfold assoc assocInv
  rw [IsGrayMonoid.assocEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_unitApp_hom _ _

/-- The counit `c_a : a^• ⊙ a ≅ U` of the associator adjoint equivalence is the cast. -/
theorem assocEquiv_counitApp_hom (X Y Z : B) (p : assocInv X Y Z ≫ assoc X Y Z = 𝟙 (X ⊗ (Y ⊗ Z))) :
    ((assocEquiv B).counitApp (X, Y, Z)).hom = eqToHom p := by
  revert p
  unfold assoc assocInv
  rw [IsGrayMonoid.assocEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_counitApp_hom _ _

/-- The unit `u_L : U ≅ L ⊙ L^•` of the left unitor adjoint equivalence is the cast. -/
theorem lunitEquiv_unitApp_hom (X : B) (p : 𝟙 (unitObj B ⊗ X) = lunit X ≫ lunitInv X) :
    ((lunitEquiv B).unitApp X).hom = eqToHom p := by
  revert p
  unfold lunit lunitInv
  rw [IsGrayMonoid.lunitEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_unitApp_hom _ _

/-- The counit `c_L : L^• ⊙ L ≅ U` of the left unitor adjoint equivalence is the cast. -/
theorem lunitEquiv_counitApp_hom (X : B) (p : lunitInv X ≫ lunit X = 𝟙 X) :
    ((lunitEquiv B).counitApp X).hom = eqToHom p := by
  revert p
  unfold lunit lunitInv
  rw [IsGrayMonoid.lunitEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_counitApp_hom _ _

/-- The unit `u_R : U ≅ R ⊙ R^•` of the right unitor adjoint equivalence is the cast. -/
theorem runitEquiv_unitApp_hom (X : B) (p : 𝟙 (X ⊗ unitObj B) = runit X ≫ runitInv X) :
    ((runitEquiv B).unitApp X).hom = eqToHom p := by
  revert p
  unfold runit runitInv
  rw [IsGrayMonoid.runitEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_unitApp_hom _ _

/-- The counit `c_R : R^• ⊙ R ≅ U` of the right unitor adjoint equivalence is the cast. -/
theorem runitEquiv_counitApp_hom (X : B) (p : runitInv X ≫ runit X = 𝟙 X) :
    ((runitEquiv B).counitApp X).hom = eqToHom p := by
  revert p
  unfold runit runitInv
  rw [IsGrayMonoid.runitEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_counitApp_hom _ _

/-- The equation underlying the naturality of `a` in a Gray monoid. -/
theorem tensorHom_assoc_comp_assoc {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' = assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simp [tensorHom_assoc]

/-- The equation underlying the naturality of `L` in a Gray monoid. -/
theorem id_tensorHom_comp_lunit {X X' : B} (f : X ⟶ X') :
    (𝟙 (unitObj B) ⊗ₘ f) ≫ lunit X' = lunit X ≫ f := by
  simp [id_tensorHom]

/-- The equation underlying the naturality of `R` in a Gray monoid. -/
theorem tensorHom_id_comp_runit {X X' : B} (f : X ⟶ X') :
    (f ⊗ₘ 𝟙 (unitObj B)) ≫ runit X' = runit X ≫ f := by
  simp [tensorHom_id]

/-- The naturality 2-cells of the associator are casts (for any proof `p`, e.g.
`tensorHom_assoc_comp_assoc f g h`). -/
theorem assocNat_hom {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (p : ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' = assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) :
    (assocNat f g h).hom = eqToHom p := by
  revert p
  unfold assocNat assoc
  rw [IsGrayMonoid.assocEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_hom_naturality_hom _ _

/-- The naturality 2-cells of the left unitor are casts. -/
theorem lunitNat_hom {X X' : B} (f : X ⟶ X') (p : (𝟙 (unitObj B) ⊗ₘ f) ≫ lunit X' = lunit X ≫ f) :
    (lunitNat f).hom = eqToHom p := by
  revert p
  unfold lunitNat lunit
  rw [IsGrayMonoid.lunitEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_hom_naturality_hom _ _

/-- The naturality 2-cells of the right unitor are casts. -/
theorem runitNat_hom {X X' : B} (f : X ⟶ X') (p : (f ⊗ₘ 𝟙 (unitObj B)) ≫ runit X' = runit X ≫ f) :
    (runitNat f).hom = eqToHom p := by
  revert p
  unfold runitNat runit
  rw [IsGrayMonoid.runitEquiv_eq]
  intro p
  exact Pseudofunctor.AdjEquiv.castId_hom_naturality_hom _ _

/-! ### The pentagonator and the 2-unitors are casts -/

/-- The source 1-cell of the pentagonator is a cast in a Gray monoid. -/
theorem pentSrc_eqToHom (X Y Z W : B) : pentSrc X Y Z W = eqToHom (tensorObj_assoc₄ X Y Z W) := by
  simp [pentSrc]

/-- The target 1-cell of the pentagonator is a cast in a Gray monoid. -/
theorem pentTgt_eqToHom (X Y Z W : B) : pentTgt X Y Z W = eqToHom (tensorObj_assoc₄ X Y Z W) := by
  simp [pentTgt]

theorem pentSrc_eq_pentTgt (X Y Z W : B) : pentSrc X Y Z W = pentTgt X Y Z W := by
  rw [pentSrc_eqToHom, pentTgt_eqToHom]

/-- The pentagonator is the cast (the identity modification). -/
@[simp]
theorem pentagonator_eqToIso (X Y Z W : B) :
    pentagonator X Y Z W = eqToIso (pentSrc_eq_pentTgt X Y Z W) :=
  (IsGrayMonoid.pentagonator_eqToIso X Y Z W).choose_spec

theorem leftTwoUnitorSrc_eq_leftTwoUnitorTgt (X Y : B) :
    leftTwoUnitorSrc X Y = leftTwoUnitorTgt X Y :=
  (IsGrayMonoid.leftTwoUnitor_eqToIso X Y).choose

/-- The left 2-unitor is the cast (the identity modification). -/
@[simp]
theorem leftTwoUnitor_eqToIso (X Y : B) :
    leftTwoUnitor X Y = eqToIso (leftTwoUnitorSrc_eq_leftTwoUnitorTgt X Y) :=
  (IsGrayMonoid.leftTwoUnitor_eqToIso X Y).choose_spec

theorem middleTwoUnitorSrc_eq_middleTwoUnitorTgt (X Y : B) :
    middleTwoUnitorSrc X Y = middleTwoUnitorTgt X Y :=
  (IsGrayMonoid.middleTwoUnitor_eqToIso X Y).choose

/-- The middle 2-unitor is the cast (the identity modification). -/
@[simp]
theorem middleTwoUnitor_eqToIso (X Y : B) :
    middleTwoUnitor X Y = eqToIso (middleTwoUnitorSrc_eq_middleTwoUnitorTgt X Y) :=
  (IsGrayMonoid.middleTwoUnitor_eqToIso X Y).choose_spec

theorem rightTwoUnitorSrc_eq_rightTwoUnitorTgt (X Y : B) :
    rightTwoUnitorSrc X Y = rightTwoUnitorTgt X Y :=
  (IsGrayMonoid.rightTwoUnitor_eqToIso X Y).choose

/-- The right 2-unitor is the cast (the identity modification). -/
@[simp]
theorem rightTwoUnitor_eqToIso (X Y : B) :
    rightTwoUnitor X Y = eqToIso (rightTwoUnitorSrc_eq_rightTwoUnitorTgt X Y) :=
  (IsGrayMonoid.rightTwoUnitor_eqToIso X Y).choose_spec


/-! ### The interchanger `Σ` (GM3; GM1, GM2, GM4 in their own modules)

Pstrągowski's Gray-monoid calculus uses, besides the cubical strictness above, the following facts
about the interchanger `Σ_{f,k} = interchanger f k` (lines 207-209 and his proofs): (GM1) naturality in
`f` and `k`, (GM2) `Σ` of a composite is a pasting of two interchangers, (GM3) `Σ_{U,k}`, `Σ_{f,U}` are
casts, (GM4) compatibility with tensoring by a 0-cell. They follow from the pseudofunctor axioms of `⊗`,
the cubical fields and `assocSource_eq`. GM3 is proved here; GM1, GM2 and GM4 are the modules
`Cattrace.Bicategory.Monoidal.Gray.InterchangerNaturality`, `Gray.InterchangerComp`,
`Gray.InterchangerTensor` (DAG nodes `lem_gray_interchanger_naturality`, `lem_gray_interchanger_comp`,
`lem_gray_interchanger_tensor`), one module per node. -/

/-- (GM3) `Σ_{U_X,k}` is the canonical cast (Pstrągowski: `l ; r⁻¹`): with `U_X ⊗ U_Y = U_{X ⊗ Y}` both
1-cells are `U_X ⊗ k` up to units. Proof: unfold `interchanger`; the two tensorators are the casts
`tensor_mapComp_id_left`, the middle 2-cell is `⊗` applied to a pair of unitor 2-cells, which are casts
in the strict bicategory `B` (`Strict.leftUnitor_eqToIso`, `Strict.rightUnitor_eqToIso`), and
`tensor_map₂_id_eqToHom` turns `⊗` of the pair into a cast. -/
theorem interchanger_id_left_hom {Y Y' : B} (X : B) (k : Y ⟶ Y')
    (p : (𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 X ⊗ₘ k) = (𝟙 X ⊗ₘ k) ≫ (𝟙 X ⊗ₘ 𝟙 Y')) :
    (interchanger (𝟙 X) k).hom = eqToHom p := by
  simp [interchanger, IsGrayMonoid.tensor_mapComp_id_left, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso]
  rw [tensor_map₂_id_eqToHom]
  simp

/-- (GM3) `Σ_{f,U_Y}` is the canonical cast (Pstrągowski: `r ; l⁻¹`); proof as for
`interchanger_id_left_hom`, with `tensor_mapComp_id_right`. -/
theorem interchanger_id_right_hom {X X' : B} (f : X ⟶ X') (Y : B)
    (p : (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ 𝟙 Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ (f ⊗ₘ 𝟙 Y)) :
    (interchanger f (𝟙 Y)).hom = eqToHom p := by
  simp [interchanger, IsGrayMonoid.tensor_mapComp_id_right, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso]
  rw [tensor_map₂_eqToHom_id]
  simp

end MonoidalBicategory

end Cattrace
