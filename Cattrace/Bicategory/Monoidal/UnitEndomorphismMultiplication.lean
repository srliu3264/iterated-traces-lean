import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.AdjunctionOfIsoLeft
import Cattrace.Bicategory.EquivalenceConjugation
import Cattrace.Monoidal.Multiplication

/-!
# The Eckmann–Hilton data on `B(I, I)` form a multiplication

DAG node `lem_unit_endomorphism_multiplication`. Let `B` be a monoidal bicategory (Campbell–Ponto,
Definition 6.3, `literature/iterated_traces-src/iterated_traces.tex` lines 961-983;
`Cattrace.MonoidalBicategory`) with unit 0-cell `I`, and let `T := B(I, I)` be the monoidal category of
endomorphism 1-cells of `I`: `⊗ = ≫` on 1-cells, `𝟙_ T = 𝟙 I`, whiskerings, associator and unitors
those of `B` (DAG node `mathlib_endomorphism_monoidal_category`, Mathlib's
`CategoryTheory.instMonoidalCategoryHom` of `Mathlib/CategoryTheory/Bicategory/End.lean`, restated
here as `Cattrace.EndMonoidal.endMonoidalCategory`, see below). The data
`(φ, φ_2, φ_0, λ^φ, ρ^φ)` of DAG node `def_unit_endomorphism_symmetry` (1), stated in
`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry` as `unitEndMul`, `unitEndMulTensor`,
`unitEndMulUnit`, `unitEndMulLambda`, `unitEndMulRho`, form a **multiplication** on `T` in the sense
of Joyal–Street / Cheng–Gurski (DAG node `cheng_gurski_defn_2`, `Cattrace.Multiplication T`):

* (i) `φ : T × T ⥤ T` is a functor — by construction (`unitEndMul` is a composite of Mathlib
  functors), nothing to prove;
* (ii) `(φ, φ_2, φ_0)` is a strong monoidal functor `T × T ⥤ T` (`Functor.Monoidal`): `φ_2` is natural
  in both arguments (`unitEndMul_μ_natural_left`, `unitEndMul_μ_natural_right`), and satisfies the
  associativity axiom MF3 (`unitEndMul_associativity`) and the unit axioms MF1, MF2
  (`unitEndMul_left_unitality`, `unitEndMul_right_unitality`);
* (iii) `λ^φ : φ ∘ (U, id) ⇒ id_T` and `ρ^φ : φ ∘ (id, U) ⇒ id_T` are natural isomorphisms
  (`unitEndMulLambda_naturality`, `unitEndMulRho_naturality`) and monoidal (`NatTrans.IsMonoidal`),
  which unwinds to (P1) `unitEndLambda_tensor`, `unitEndLambda_unit` and (P2) `unitEndRho_tensor`,
  `unitEndRho_unit`.

The result is `Cattrace.MonoidalBicategory.unitEndMultiplication : Cattrace.Multiplication (I ⟶ I)`.

## Source

Cheng–Gurski, *The periodic table of n-categories for low dimensions II: degenerate tricategories*
(`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex`), Theorem `degenmults`, line 761
(0706.2307.pdf Theorem 2.8, p. 22): `φ(X, Y) = R ⊗ ((X ⊠ Y) ⊗ L^·)` is a multiplication on the
monoidal category of a doubly degenerate tricategory, "a lengthy calculation that requires repeated
use of the coherence theorem for tricategories as well as coherence for bicategories and functors. We
thus omit it"; the ingredients are listed at lines 576-584. The paper takes the result for granted at
line 1214 (Theorem 6.18, the value category of the umbra).

## The proof

The proof is the DAG node's (by agent), organised through two general facts about adjoint
equivalences in a bicategory, `Cattrace.Bicategory.EquivalenceConjugation` (DAG node
`lem_equivalence_conjugation_monoidal`):

* `φ` is the composite `(tensorFun B).mapFunctor (I, I) (I, I) ⋙ E'.conj` of the action of the
  pseudofunctor `⊗` on the hom-category `(B × B)((I, I), (I, I)) = T × T` with the **conjugation**
  `A ↦ L^•_I ⊙ A ⊙ R_I` by the adjoint equivalence `E' = (R_I, L^•_I, θ⁻¹, θ')` (the transport of the
  component `E = (L_I, L^•_I, η_L, ε_L)` of the left unitor along `υ : L_I ≅ R_I`,
  `CategoryTheory.Bicategory.Equivalence.ofIsoHom`, DAG node `lem_adjunction_of_iso_left`). Both
  factors are strong monoidal: the first by the pseudofunctor axioms of `⊗` with the constraints
  inverted (`χ⁻¹`, `ι⁻¹`; `tensorMapFunctorCoreMonoidal`), the second by `Equivalence.conjMul`,
  `Equivalence.conjUnit` and their five axioms (interchange law, coherence of `B`, and the two
  triangle identities of `E'`; `conjCoreMonoidal`). The constraints `φ_2 = unitEndMulTensor` and
  `φ_0 = unitEndMulUnit` are those of the composite monoidal functor (`unitEndMulTensor_hom`,
  `unitEndMulUnit_hom`), so the five axioms (ii) are Mathlib's for `F ⋙ G`.
* `λ^φ_X = ν ; Λ^L_X` and `ρ^φ_Y = Λ^R_Y`, where `Λ^L_X = (L^• ◁ L_X) ; a⁻¹ ; (ε_L ▷ X) ; l_X` and
  `Λ^R_Y = (L^• ◁ R_Y) ; a⁻¹ ; (θ' ▷ Y) ; l_Y` are the pseudonaturality 2-cells of `L`, `R` conjugated
  by `E`, `E'` (`Equivalence.conjNat`), and `ν_A = L^• ◁ (A ◁ υ⁻¹) : E'.conj A ⟶ E.conj A` compares the
  two conjugations (`unitEndNu`; it is monoidal: `Equivalence.conjMul_ofIsoHom`,
  `conjUnit_ofIsoHom`, `conj_map_ofIsoHom`). The naturality of `λ^φ`, `ρ^φ` is the axiom
  `naturality_naturality` of `L`, `R` (`Equivalence.conjNat_naturality`), the unit equations of (P1),
  (P2) are `naturality_id` (`Equivalence.conjNat_unit`), and the tensor equations are
  `naturality_comp` together with the left triangle identity of `E`, resp. `E'`
  (`Equivalence.conjNat_tensor`). The composition constraints of `⊗ ∘ (I, 1_B)` and `⊗ ∘ (1_B, I)` are
  `χ⁻¹` followed by `⊗(r_U, 1)`, resp. `⊗(1, l_U)` (`tensorLeft_mapComp_inv`, `tensorRight_mapComp_inv`
  of `Cattrace.Bicategory.Monoidal.TensorWith`; `l_U = r_U` by `Bicategory.unitors_equal`).

## Conventions and the ambiguity of `◁`, `▷`, `α_`, `λ_`, `ρ_`

Composition is diagrammatic, `f ≫ g` = "`f` then `g`" (the paper's `f ⊙ g`); in the docstrings `;`
is vertical composition of 2-cells and `⊙` horizontal composition, `U := 𝟙 I`, `𝕌 := 𝟙 (I ⊗ I)`,
`L := lunit I`, `R := runit I`, `L^• := lunitInv I`, `η_L := unitApp (lunitEquiv B) I`,
`ε_L := counitApp (lunitEquiv B) I`, `υ := unitorsAgreeIso`, `θ := unitEndTheta`,
`θ' := unitEndTheta'`, `χ := (tensorFun B).mapComp`, `ι := (tensorFun B).mapId` (Mathlib's
directions), `L_f := lunitNat f`, `R_f := runitNat f`.

**The monoidal structure of `T`.** `Cattrace.Multiplication T` needs a `MonoidalCategory (I ⟶ I)`
instance. Mathlib has it, `CategoryTheory.instMonoidalCategoryHom` in
`Mathlib/CategoryTheory/Bicategory/End.lean`, but that module is not imported anywhere in this library
(convention recorded in `Cattrace.Paper.Penumbra` and `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`):
its instance is global and on every `X ⟶ X`, so after the import the notations `◁`, `▷`, `α_`, `λ_`, `ρ_`
of `CategoryTheory.Bicategory` and of `CategoryTheory.MonoidalCategory` both apply to 2-cells of any
`B(X, X)` and are ambiguous in every file that opens both namespaces. This module therefore restates
Mathlib's instance field by field, `Cattrace.EndMonoidal.endMonoidalCategory X : MonoidalCategory (X ⟶ X)`
(`tensorObj f g := f ≫ g`, `whiskerLeft f η := f ◁ η`, `whiskerRight η h := η ▷ h`, `tensorUnit := 𝟙 X`,
`associator := α_`, `leftUnitor := λ_`, `rightUnitor := ρ_`, all of `B`, and the same proof of
`tensorHom_comp_tensorHom`; it is definitionally equal to Mathlib's instance, which the theorem
`Cattrace.EndMonoidal.endMonoidalCategory_eq` of `Cattrace.Bicategory.EndMonoidalCompat`, the one module
that imports `Mathlib.CategoryTheory.Bicategory.End`, records by `rfl` and every global build
re-verifies), as a **scoped**
instance of the namespace `Cattrace.EndMonoidal`: it is active only after `open scoped Cattrace.EndMonoidal`
(or `attribute [local instance] Cattrace.EndMonoidal.endMonoidalCategory`), never for a file that does
not ask for it. The declarations of this module carry the instance in their types, so a user applies
`unitEndMultiplication` without opening anything; to *state* new facts about `T` with monoidal notation
one opens the scope and, if `Bicategory` is open too, qualifies the ambiguous notations.

In this file `MonoidalCategory` and `Bicategory` are never open at the same time: the sections that
state the monoidal-category form (the instance `endMonoidalCategory`, and the section `Axioms`
holding the axioms and the multiplication) open `MonoidalCategory` only, so every `◁`, `▷`, `α_`, `λ_`,
`ρ_`, `⊗`, `⊗ₘ`, `𝟙_` in their statements is the monoidal category's, on `T` or on `T × T`
(`CategoryTheory.MonoidalCategory.prodMonoidal`), exactly as in the fields of `Functor.CoreMonoidal`
and `NatTrans.IsMonoidal`; on `T` they are definitionally the bicategory's `Bicategory.whiskerLeft`,
`Bicategory.whiskerRight`, `Bicategory.associator`, `Bicategory.leftUnitor`, `Bicategory.rightUnitor`
(`Cattrace.EndMonoidal.whiskerLeft_def` etc., all `rfl`). The section `Conjugation`, which carries the
proofs, opens `Bicategory` only, so there every `◁`, `▷`, `α_`, `λ_`, `ρ_` is the bicategory's, and the
monoidal-form theorems are the bicategorical ones read through these definitional equalities. The
cells of `UnitEndomorphismSymmetry` are referred to by name (`unitEndMulTensor`, ...), never
re-spelled with whiskering notation.

## Design

* `Cattrace.Multiplication` is built as its module prescribes: the monoidal structure of `φ` through
  `Functor.CoreMonoidal.toMonoidal` from the isomorphisms `φ_0`, `φ_2` (data) and the five
  axioms as named theorems; `λ^φ`, `ρ^φ` as `NatIso.ofComponents` of the node's components with named
  naturality theorems; the two `IsMonoidal` instances from named theorems in the unwound forms (P1),
  (P2) of `cheng_gurski_defn_2`, the same shapes as `Multiplication.lambda_tensor` etc.
* `unitEndMulMuIso`, `unitEndMulEpsIso` are `abbrev`s restating `unitEndMulTensor`, `unitEndMulUnit`
  with the types of the `CoreMonoidal` fields (`φ P ⊗ φ Q ≅ φ (P ⊗ Q)` for `P Q : T × T`, and
  `𝟙_ T ≅ φ (𝟙_ (T × T))`); they hold by `rfl` since `⊗` on `T` is `≫`, `𝟙_ T` is `𝟙 I`, and `P ⊗ Q`
  on `T × T` is `(P.1 ≫ Q.1, P.2 ≫ Q.2)`.
* The components of `λ^φ`, `ρ^φ` and the five axioms of `φ` are stated with the general names
  `unitEndMul.obj P`, `unitEndMul.map f` for `P : T × T`, `f : P ⟶ P'`, as the Mathlib fields are; for
  `P = (X, Y)` and `f = (Γ, Δ)` these are `unitEndMulObj X Y` and `L^• ◁ ((Γ ⊗ Δ) ▷ R)` by `rfl`
  (`unitEndMul_obj`, `unitEndMul_map`).
-/

universe w v u

open CategoryTheory Functor.LaxMonoidal
open scoped CategoryTheory.Prod

namespace Cattrace.EndMonoidal

open MonoidalCategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- The monoidal category `(B(X, X), ⊙, U_X, a, l, r)` of endomorphism 1-cells of a 0-cell `X` of a
bicategory (DAG node `mathlib_endomorphism_monoidal_category`): Mathlib's
`CategoryTheory.instMonoidalCategoryHom X` (`Mathlib/CategoryTheory/Bicategory/End.lean`) restated field
by field, `tensorObj f g := f ≫ g`, `whiskerLeft f η := f ◁ η`, `whiskerRight η h := η ▷ h`,
`tensorUnit := 𝟙 X`, `associator := α_`, `leftUnitor := λ_`, `rightUnitor := ρ_` (the cells of the
bicategory), with the same proof of `tensorHom_comp_tensorHom` (the interchange law); the remaining
axioms are the bicategory axioms, discharged as in Mathlib. It is definitionally equal to Mathlib's
instance: `Cattrace.EndMonoidal.endMonoidalCategory_eq` in `Cattrace.Bicategory.EndMonoidalCompat`, by `rfl`.
It is a *scoped* instance (`open scoped Cattrace.EndMonoidal`), because a global instance on every
`X ⟶ X` makes `◁`, `▷`, `α_`, `λ_`, `ρ_` ambiguous between the bicategory's and the monoidal category's in
every file that opens both `Bicategory` and `MonoidalCategory`, which is why the library does not import
`Mathlib.CategoryTheory.Bicategory.End`. -/
scoped instance endMonoidalCategory (X : C) : MonoidalCategory (X ⟶ X) where
  tensorObj f g := f ≫ g
  whiskerLeft {f _ _} η := Bicategory.whiskerLeft f η
  whiskerRight {_ _} η h := Bicategory.whiskerRight η h
  tensorUnit := 𝟙 X
  associator f g h := Bicategory.associator f g h
  leftUnitor f := Bicategory.leftUnitor f
  rightUnitor f := Bicategory.rightUnitor f
  tensorHom_comp_tensorHom := by
    intros
    dsimp only
    rw [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc, Category.assoc,
      Bicategory.whisker_exchange_assoc]

variable {X : C}

/-- `f ⊗ g = f ≫ g` on 1-cells, by definition. -/
@[simp] theorem tensorObj_def (f g : X ⟶ X) : f ⊗ g = f ≫ g := rfl

/-- `𝟙_ (X ⟶ X) = 𝟙 X`, by definition. -/
@[simp] theorem tensorUnit_def : 𝟙_ (X ⟶ X) = 𝟙 X := rfl

/-- The monoidal `f ◁ η` is the bicategory's `Bicategory.whiskerLeft f η`, by definition. -/
@[simp] theorem whiskerLeft_def (f : X ⟶ X) {g h : X ⟶ X} (η : g ⟶ h) :
    f ◁ η = Bicategory.whiskerLeft f η := rfl

/-- The monoidal `η ▷ h` is the bicategory's `Bicategory.whiskerRight η h`, by definition. -/
@[simp] theorem whiskerRight_def {f g : X ⟶ X} (η : f ⟶ g) (h : X ⟶ X) :
    η ▷ h = Bicategory.whiskerRight η h := rfl

/-- The monoidal `η ⊗ₘ θ` is `Bicategory.whiskerRight η _ ≫ Bicategory.whiskerLeft _ θ`, by definition
(Mathlib's default `tensorHom`). -/
@[simp] theorem tensorHom_def' {f f' g g' : X ⟶ X} (η : f ⟶ f') (θ : g ⟶ g') :
    η ⊗ₘ θ = Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' θ := rfl

/-- The monoidal associator is the bicategory's `Bicategory.associator`, by definition. -/
@[simp] theorem associator_def (f g h : X ⟶ X) : α_ f g h = Bicategory.associator f g h := rfl

/-- The monoidal left unitor is the bicategory's `Bicategory.leftUnitor`, by definition. -/
@[simp] theorem leftUnitor_def (f : X ⟶ X) : λ_ f = Bicategory.leftUnitor f := rfl

/-- The monoidal right unitor is the bicategory's `Bicategory.rightUnitor`, by definition. -/
@[simp] theorem rightUnitor_def (f : X ⟶ X) : ρ_ f = Bicategory.rightUnitor f := rfl

end Cattrace.EndMonoidal

open scoped Cattrace.EndMonoidal

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-! ### The conjugation by `(R_I, L^•_I)`: `φ` as a composite of two strong monoidal functors

In this section `Bicategory` is open and `MonoidalCategory` is not: every `◁`, `▷`, `α_`, `λ_`, `ρ_`
is the bicategory's. -/

section Conjugation

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/- The bridging lemmas below rewrite `E'.conj.obj A` (a `def`) into `L^• ≫ (A ≫ R)`; the goals they
leave are type-correct only after unfolding, so the motive checks of `rw`/`simp` need the default
transparency (the remedy Mathlib uses in such files, see `Cattrace.Bicategory.Monoidal.TensorWith`). -/
set_option backward.isDefEq.respectTransparency false

/-- `E := (L_I, L^•_I, η_L, ε_L)`, the component at `I` of the left unitor, as an adjoint equivalence
`I ⊗ I ≌ I` of `B` (`Cattrace.Pseudofunctor.AdjEquiv.app`). -/
abbrev lunitEquivApp : I ⊗ I ≌ I := Pseudofunctor.AdjEquiv.app (lunitEquiv B) I

/-- `E' := (R_I, L^•_I, θ⁻¹, θ')`, the adjoint equivalence `I ⊗ I ≌ I` obtained from `E` by transport
along `υ : L_I ≅ R_I` (`CategoryTheory.Bicategory.Equivalence.ofIsoHom`, DAG node
`lem_adjunction_of_iso_left`; step 2 of DAG node `lem_unit_endomorphism_multiplication`): its unit is
`θ⁻¹ = η_L ; (υ ▷ L^•)` and its counit `θ' = (L^• ◁ υ⁻¹) ; ε_L`. -/
abbrev runitLunitInvEquiv : I ⊗ I ≌ I := lunitEquivApp.ofIsoHom unitorsAgreeIso

/-- `θ` is the inverse of the unit of `E'`, as the same cells. -/
theorem unitEndTheta_eq : unitEndTheta (B := B) = runitLunitInvEquiv.unit.symm := rfl

/-- `θ'` is the counit of `E'`, as the same cells. -/
theorem unitEndTheta'_eq : unitEndTheta' (B := B) = runitLunitInvEquiv.counit := rfl

/-- `φ = (⊗ on the hom-category T × T) ⋙ (conjugation by E')`, as the same functor:
`φ(X, Y) = L^• ⊙ ((X ⊗ Y) ⊙ R)`. -/
theorem unitEndMul_eq :
    unitEndMul (B := B) = (tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj := rfl

/-- `φ_2 = (conjMul E') ; E'.conj (χ⁻¹)`: the tensor constraint of `φ` is that of the composite of the
monoidal functors `(⊗, χ⁻¹, ι⁻¹)` and `(E'.conj, conjMul E', conjUnit E')` (steps [1]-[4] of
`unitEndMulTensor` are `conjMul E'`, step [5] is `E'.conj` applied to `χ⁻¹`). -/
theorem unitEndMulTensor_hom (X Y X' Y' : I ⟶ I) :
    (unitEndMulTensor X Y X' Y').hom =
      (runitLunitInvEquiv.conjMul (X ⊗ₘ Y) (X' ⊗ₘ Y')).hom ≫
        runitLunitInvEquiv.conj.map ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv := by
  simp only [unitEndMulTensor, Equivalence.conjMul_hom, Equivalence.conj_map, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rfl

/-- `φ_0 = (conjUnit E') ; E'.conj (ι⁻¹)` (steps [1]-[3] of `unitEndMulUnit` are `conjUnit E'`, step
[4] is `E'.conj` applied to `ι⁻¹`). -/
theorem unitEndMulUnit_hom :
    (unitEndMulUnit (B := B)).hom =
      runitLunitInvEquiv.conjUnit.hom ≫
        runitLunitInvEquiv.conj.map ((tensorFun B).mapId (I, I)).inv := by
  simp only [unitEndMulUnit, Equivalence.conjUnit_hom, Equivalence.conj_map, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Equivalence.ofIsoHom_counit,
    Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- `Λ^L_X := (L^• ◁ L_X) ; a⁻¹ ; (ε_L ▷ X) ; l_X : L^• ⊙ ((U ⊗ X) ⊙ L) ⟶ X`, the pseudonaturality
2-cell of `L` at `X` conjugated by `E` (`Equivalence.conjNat` for the pseudofunctor `⊗ ∘ (I, 1_B)`,
the identity pseudofunctor and the naturality cells `L_f`); steps [2]-[5] of `λ^φ_X`. -/
abbrev lunitConjNat (X : I ⟶ I) : lunitEquivApp.conj.obj (𝟙 I ⊗ₘ X) ⟶ X :=
  Equivalence.conjNat (F := leftUnitSource B (tensorFun B) I) (G := Pseudofunctor.id B)
    lunitEquivApp (fun Z => lunitNat Z) X

/-- `Λ^R_Y := (L^• ◁ R_Y) ; a⁻¹ ; (θ' ▷ Y) ; l_Y : L^• ⊙ ((Y ⊗ U) ⊙ R) ⟶ Y`, the pseudonaturality 2-cell
of `R` at `Y` conjugated by `E'` (`Equivalence.conjNat` for `⊗ ∘ (1_B, I)`, the identity pseudofunctor
and the cells `R_f`); it is `ρ^φ_Y` (`unitEndMulRho_hom`). -/
abbrev runitConjNat (Y : I ⟶ I) : runitLunitInvEquiv.conj.obj (Y ⊗ₘ 𝟙 I) ⟶ Y :=
  Equivalence.conjNat (F := rightUnitSource B (tensorFun B) I) (G := Pseudofunctor.id B)
    runitLunitInvEquiv (fun Z => runitNat Z) Y

/-- `ν_A := L^• ◁ (A ◁ υ⁻¹) : L^• ⊙ (A ⊙ R) ⟶ L^• ⊙ (A ⊙ L)`, the comparison between the conjugations
by `E'` and by `E`; step [1] of `λ^φ_X` at `A = U ⊗ X`. -/
abbrev unitEndNu (A : I ⊗ I ⟶ I ⊗ I) :
    runitLunitInvEquiv.conj.obj A ⟶ lunitEquivApp.conj.obj A :=
  lunitEquivApp.inv ◁ (A ◁ unitorsAgreeIso.inv)

/-- `λ^φ_X = ν_{U ⊗ X} ; Λ^L_X`. -/
theorem unitEndMulLambda_hom (X : I ⟶ I) :
    (unitEndMulLambda X).hom = unitEndNu (𝟙 I ⊗ₘ X) ≫ lunitConjNat X := by
  simp only [unitEndMulLambda, Equivalence.conjNat, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  rfl

/-- `ρ^φ_Y = Λ^R_Y`: steps [2]-[4] of `ρ^φ_Y` are `θ' ▷ Y` up to the associator. -/
theorem unitEndMulRho_hom (Y : I ⟶ I) : (unitEndMulRho Y).hom = runitConjNat Y := by
  show _ = lunitInv I ◁ (runitNat Y).hom ≫ (α_ (lunitInv I) (runit I) Y).inv ≫
    ((lunitInv I ◁ unitorsAgreeIso.inv) ≫ (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom) ▷ Y ≫
      (λ_ Y).hom
  simp only [unitEndMulRho, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `(⊗.mapFunctor (I, I) (I, I), χ⁻¹, ι⁻¹)` is a strong monoidal functor `T × T ⥤ B(I ⊗ I, I ⊗ I)`
(the first factor of `φ`; DAG node `lem_unit_endomorphism_multiplication`, (χ-nat), (χ-assoc),
(χ-unit-l), (χ-unit-r) of step 1): its five axioms are the pseudofunctor axioms of `⊗` with the
constraints inverted (`Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`,
`whiskerLeft_map₂_comp_mapComp_inv`, `mapComp_inv_associativity`, `mapComp_inv_left_unitality`,
`mapComp_inv_right_unitality`), the hom-category `(B × B)((I, I), (I, I))` being `T × T` with its
componentwise monoidal structure (`prodMonoidal`; `mathlib_product_bicategory`). -/
def tensorMapFunctorCoreMonoidal : ((tensorFun B).mapFunctor (I, I) (I, I)).CoreMonoidal where
  εIso := ((tensorFun B).mapId (I, I)).symm
  μIso P Q := ((tensorFun B).mapComp (P.1 ×ₘ P.2) (Q.1 ×ₘ Q.2)).symm
  μIso_hom_natural_left f Q :=
    Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv (tensorFun B) f (Q.1 ×ₘ Q.2)
  μIso_hom_natural_right P g :=
    Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv (tensorFun B) (P.1 ×ₘ P.2) g
  associativity P Q S :=
    (tensorFun B).mapComp_inv_associativity (P.1 ×ₘ P.2) (Q.1 ×ₘ Q.2) (S.1 ×ₘ S.2)
  left_unitality P := (tensorFun B).mapComp_inv_left_unitality (P.1 ×ₘ P.2)
  right_unitality P := (tensorFun B).mapComp_inv_right_unitality (P.1 ×ₘ P.2)

instance tensorMapFunctorMonoidal : ((tensorFun B).mapFunctor (I, I) (I, I)).Monoidal :=
  tensorMapFunctorCoreMonoidal.toMonoidal

/-- Conjugation by `E' = (R_I, L^•_I, θ⁻¹, θ')` is a strong monoidal functor `B(I ⊗ I, I ⊗ I) ⥤ T`
(the second factor of `φ`): `Equivalence.conjMul`, `Equivalence.conjUnit` and their axioms of
`Cattrace.Bicategory.EquivalenceConjugation` (interchange law, coherence of `B`, triangle identities
of `E'`, i.e. (Z1), (Z2) of step 2 of the DAG node). -/
def conjCoreMonoidal : (runitLunitInvEquiv (B := B)).conj.CoreMonoidal where
  εIso := runitLunitInvEquiv.conjUnit
  μIso := runitLunitInvEquiv.conjMul
  μIso_hom_natural_left θ A' := runitLunitInvEquiv.conjMul_natural_left θ A'
  μIso_hom_natural_right A θ := runitLunitInvEquiv.conjMul_natural_right A θ
  associativity := runitLunitInvEquiv.conjMul_assoc
  left_unitality := runitLunitInvEquiv.conjMul_left_unit
  right_unitality := runitLunitInvEquiv.conjMul_right_unit

instance conjMonoidal : (runitLunitInvEquiv (B := B)).conj.Monoidal := conjCoreMonoidal.toMonoidal

/-- `φ_2` is the tensor constraint of the composite monoidal functor
`⊗.mapFunctor ⋙ E'.conj` (Mathlib's `Functor.LaxMonoidal.comp`). -/
theorem unitEndMulTensor_hom_eq_μ (P Q : (I ⟶ I) × (I ⟶ I)) :
    (unitEndMulTensor P.1 P.2 Q.1 Q.2).hom =
      μ ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) P Q :=
  unitEndMulTensor_hom P.1 P.2 Q.1 Q.2

/-- `φ_0` is the unit constraint of the composite monoidal functor `⊗.mapFunctor ⋙ E'.conj`. -/
theorem unitEndMulUnit_hom_eq_ε :
    (unitEndMulUnit (B := B)).hom =
      ε ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) :=
  unitEndMulUnit_hom

/-! #### The axioms (iii) in bicategorical form -/

/-- (iii-a) for `λ^φ`, naturality: `φ(id_U, Γ) ; λ^φ_{X'} = λ^φ_X ; Γ`. By `conj_map_ofIsoHom` (`ν` is
natural) and `Equivalence.conjNat_naturality` for `L` (the axiom `naturality_naturality` of `L` at `Γ`,
DAG node `def_monoidal_bicategory` (D5)). -/
theorem unitEndMulLambda_naturality {X X' : I ⟶ I} (Γ : X ⟶ X') :
    unitEndMul.map (𝟙 (𝟙 I) ×ₘ Γ) ≫ (unitEndMulLambda X').hom = (unitEndMulLambda X).hom ≫ Γ := by
  have h₁ : runitLunitInvEquiv.conj.map ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ Γ)) ≫
      unitEndNu (𝟙 I ⊗ₘ X') =
      unitEndNu (𝟙 I ⊗ₘ X) ≫ lunitEquivApp.conj.map ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ Γ)) :=
    Equivalence.conj_map_ofIsoHom lunitEquivApp unitorsAgreeIso _
  have h₂ : lunitEquivApp.conj.map ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ Γ)) ≫ lunitConjNat X' =
      lunitConjNat X ≫ Γ :=
    Equivalence.conjNat_naturality (F := leftUnitSource B (tensorFun B) I)
      (G := Pseudofunctor.id B) lunitEquivApp (fun Z => lunitNat Z) Γ
      ((lunitEquiv B).hom.naturality_naturality Γ)
  rw [unitEndMulLambda_hom, unitEndMulLambda_hom]
  calc unitEndMul.map (𝟙 (𝟙 I) ×ₘ Γ) ≫ unitEndNu (𝟙 I ⊗ₘ X') ≫ lunitConjNat X'
      = (runitLunitInvEquiv.conj.map ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ Γ)) ≫
          unitEndNu (𝟙 I ⊗ₘ X')) ≫ lunitConjNat X' := (Category.assoc _ _ _).symm
    _ = (unitEndNu (𝟙 I ⊗ₘ X) ≫ lunitEquivApp.conj.map ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ Γ))) ≫
          lunitConjNat X' := by rw [h₁]
    _ = unitEndNu (𝟙 I ⊗ₘ X) ≫ (lunitConjNat X ≫ Γ) := by rw [Category.assoc, h₂]
    _ = _ := by rw [Category.assoc]

/-- (iii-a) for `ρ^φ`, naturality: `φ(Δ, id_U) ; ρ^φ_{Y'} = ρ^φ_Y ; Δ`, by `Equivalence.conjNat_naturality`
for `R` (the axiom `naturality_naturality` of `R` at `Δ`, DAG node `def_monoidal_bicategory` (D6)). -/
theorem unitEndMulRho_naturality {Y Y' : I ⟶ I} (Δ : Y ⟶ Y') :
    unitEndMul.map (Δ ×ₘ 𝟙 (𝟙 I)) ≫ (unitEndMulRho Y').hom = (unitEndMulRho Y).hom ≫ Δ := by
  rw [unitEndMulRho_hom, unitEndMulRho_hom]
  exact Equivalence.conjNat_naturality (F := rightUnitSource B (tensorFun B) I)
    (G := Pseudofunctor.id B) runitLunitInvEquiv (fun Z => runitNat Z) Δ
    ((runitEquiv B).hom.naturality_naturality Δ)

/-- The unit constraint of `⊗ ∘ (I, 1_B)` at `I` is `ι_{I,I}` (`tensorLeft_mapId`). -/
theorem leftUnitSource_mapId_inv :
    ((leftUnitSource B (tensorFun B) I).mapId I).inv = ((tensorFun B).mapId (I, I)).inv :=
  congrArg Iso.inv (tensorLeft_mapId (unitObj B) (unitObj B))

/-- The unit constraint of `⊗ ∘ (1_B, I)` at `I` is `ι_{I,I}` (`tensorRight_mapId`). -/
theorem rightUnitSource_mapId_inv :
    ((rightUnitSource B (tensorFun B) I).mapId I).inv = ((tensorFun B).mapId (I, I)).inv :=
  congrArg Iso.inv (tensorRight_mapId (unitObj B) (unitObj B))

/-- The inverse composition constraint of `⊗ ∘ (I, 1_B)` at `(X, Y)` is `χ⁻¹_{(U,X),(U,Y)} ; (l_U ⊗ 1)`
(`tensorLeft_mapComp_inv`, with `r_U = l_U` by `Bicategory.unitors_equal`). -/
theorem leftUnitSource_mapComp_inv (X Y : I ⟶ I) :
    ((leftUnitSource B (tensorFun B) I).mapComp X Y).inv =
      ((tensorFun B).mapComp (𝟙 I ×ₘ X) (𝟙 I ×ₘ Y)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y)) := by
  have h := tensorLeft_mapComp_inv (unitObj B) X Y
  rw [← unitors_equal] at h
  exact h

/-- The inverse composition constraint of `⊗ ∘ (1_B, I)` at `(X, Y)` is `χ⁻¹_{(X,U),(Y,U)} ; (1 ⊗ l_U)`
(`tensorRight_mapComp_inv`). -/
theorem rightUnitSource_mapComp_inv (X Y : I ⟶ I) :
    ((rightUnitSource B (tensorFun B) I).mapComp X Y).inv =
      ((tensorFun B).mapComp (X ×ₘ 𝟙 I) (Y ×ₘ 𝟙 I)).inv ≫
        (tensorFun B).map₂ (𝟙 (X ≫ Y) ×ₘ (λ_ (𝟙 I)).hom) :=
  tensorRight_mapComp_inv (unitObj B) X Y

/-- (iii-b), (P1) unit part: `φ_0 ; λ^φ_U = id_U`. By `conj_map_ofIsoHom` and `conjUnit_ofIsoHom` (`ν`
is monoidal) and `Equivalence.conjNat_unit` for `L` (the axiom `naturality_id` of `L` at `I`, DAG node
(L-id), step 11 of `lem_unit_endomorphism_multiplication`). -/
theorem unitEndLambda_unit : (unitEndMulUnit (B := B)).hom ≫ (unitEndMulLambda (𝟙 I)).hom = 𝟙 (𝟙 I) := by
  have h₁ : runitLunitInvEquiv.conj.map ((tensorFun B).mapId (I, I)).inv ≫
      unitEndNu (𝟙 I ⊗ₘ 𝟙 I) =
      unitEndNu (𝟙 (I ⊗ I)) ≫ lunitEquivApp.conj.map ((tensorFun B).mapId (I, I)).inv :=
    Equivalence.conj_map_ofIsoHom lunitEquivApp unitorsAgreeIso _
  have h₂ : runitLunitInvEquiv.conjUnit.hom ≫ unitEndNu (𝟙 (I ⊗ I)) = lunitEquivApp.conjUnit.hom :=
    Equivalence.conjUnit_ofIsoHom lunitEquivApp unitorsAgreeIso
  have h₃ : lunitEquivApp.conjUnit.hom ≫
      lunitEquivApp.conj.map ((tensorFun B).mapId (I, I)).inv ≫ lunitConjNat (𝟙 I) = 𝟙 (𝟙 I) := by
    have h := Equivalence.conjNat_unit (F := leftUnitSource B (tensorFun B) I)
      (G := Pseudofunctor.id B) lunitEquivApp (fun Z => lunitNat Z)
      ((lunitEquiv B).hom.naturality_id I)
    rw [leftUnitSource_mapId_inv] at h
    exact h
  rw [unitEndMulUnit_hom, unitEndMulLambda_hom, Category.assoc, ← Category.assoc
    (runitLunitInvEquiv.conj.map _), h₁, ← Category.assoc, ← Category.assoc, h₂, Category.assoc, h₃]

/-- (iii-c), (P2) unit part: `φ_0 ; ρ^φ_U = id_U`, by `Equivalence.conjNat_unit` for `R` (the axiom
`naturality_id` of `R` at `I`, DAG node (R-id), step 13 of `lem_unit_endomorphism_multiplication`). -/
theorem unitEndRho_unit : (unitEndMulUnit (B := B)).hom ≫ (unitEndMulRho (𝟙 I)).hom = 𝟙 (𝟙 I) := by
  have h := Equivalence.conjNat_unit (F := rightUnitSource B (tensorFun B) I)
    (G := Pseudofunctor.id B) runitLunitInvEquiv (fun Z => runitNat Z)
    ((runitEquiv B).hom.naturality_id I)
  rw [rightUnitSource_mapId_inv] at h
  rw [unitEndMulUnit_hom, unitEndMulRho_hom, Category.assoc]
  exact h

/-- (iii-b), (P1) tensor part, in bicategorical form:
`φ_{2,(U,X),(U,Y)} ; φ(l_U, id) ; λ^φ_{X⊙Y} = (λ^φ_X ▷ φ(U,Y)) ; (X ◁ λ^φ_Y)`. By `conjMul_ofIsoHom` and
`conj_map_ofIsoHom` (`ν` is monoidal) and `Equivalence.conjNat_tensor` for `L` (the axiom
`naturality_comp` of `L` at `(X, Y)` and the left triangle identity (T1_L) of `E`; DAG node (L-comp),
step 10 of `lem_unit_endomorphism_multiplication`), the composition constraint of `⊗ ∘ (I, 1_B)`
being `χ⁻¹ ; (l_U ⊗ 1)` (`leftUnitSource_mapComp_inv`). -/
theorem unitEndLambda_tensor' (X Y : I ⟶ I) :
    (unitEndMulTensor (𝟙 I) X (𝟙 I) Y).hom ≫
        unitEndMul.map ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y)) ≫ (unitEndMulLambda (X ≫ Y)).hom =
      (unitEndMulLambda X).hom ▷ unitEndMulObj (𝟙 I) Y ≫ X ◁ (unitEndMulLambda Y).hom := by
  have key : (lunitEquivApp.conjMul (𝟙 I ⊗ₘ X) (𝟙 I ⊗ₘ Y)).hom ≫
      lunitEquivApp.conj.map (((tensorFun B).mapComp (𝟙 I ×ₘ X) (𝟙 I ×ₘ Y)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y))) ≫ lunitConjNat (X ≫ Y) =
      lunitConjNat X ▷ lunitEquivApp.conj.obj (𝟙 I ⊗ₘ Y) ≫ X ◁ lunitConjNat Y := by
    have h := Equivalence.conjNat_tensor (F := leftUnitSource B (tensorFun B) I)
      (G := Pseudofunctor.id B) lunitEquivApp (fun Z => lunitNat Z) X Y
      ((lunitEquiv B).hom.naturality_comp X Y)
    rw [leftUnitSource_mapComp_inv] at h
    simp only [Pseudofunctor.id_mapComp, Iso.refl_inv] at h
    erw [Category.comp_id] at h
    exact h
  have hν₁ : runitLunitInvEquiv.conj.map (((tensorFun B).mapComp (𝟙 I ×ₘ X) (𝟙 I ×ₘ Y)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y))) ≫ unitEndNu (𝟙 I ⊗ₘ (X ≫ Y)) =
      unitEndNu ((𝟙 I ⊗ₘ X) ≫ (𝟙 I ⊗ₘ Y)) ≫
        lunitEquivApp.conj.map (((tensorFun B).mapComp (𝟙 I ×ₘ X) (𝟙 I ×ₘ Y)).inv ≫
          (tensorFun B).map₂ ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y))) :=
    Equivalence.conj_map_ofIsoHom lunitEquivApp unitorsAgreeIso _
  have hν₂ : (runitLunitInvEquiv.conjMul (𝟙 I ⊗ₘ X) (𝟙 I ⊗ₘ Y)).hom ≫
        unitEndNu ((𝟙 I ⊗ₘ X) ≫ (𝟙 I ⊗ₘ Y)) =
      unitEndNu (𝟙 I ⊗ₘ X) ▷ runitLunitInvEquiv.conj.obj (𝟙 I ⊗ₘ Y) ≫
        lunitEquivApp.conj.obj (𝟙 I ⊗ₘ X) ◁ unitEndNu (𝟙 I ⊗ₘ Y) ≫
          (lunitEquivApp.conjMul (𝟙 I ⊗ₘ X) (𝟙 I ⊗ₘ Y)).hom :=
    Equivalence.conjMul_ofIsoHom lunitEquivApp unitorsAgreeIso _ _
  have hmap : unitEndMul.map ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y)) =
      runitLunitInvEquiv.conj.map ((tensorFun B).map₂ ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ≫ Y))) := rfl
  rw [unitEndMulTensor_hom, unitEndMulLambda_hom, unitEndMulLambda_hom, unitEndMulLambda_hom, hmap]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, reassoc_of% hν₁, reassoc_of% hν₂, key, comp_whiskerRight,
    whiskerLeft_comp]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc (lunitConjNat X) (unitEndNu (𝟙 I ⊗ₘ Y))]
  rfl

/-- (iii-c), (P2) tensor part, in bicategorical form:
`φ_{2,(X,U),(Y,U)} ; φ(id, l_U) ; ρ^φ_{X⊙Y} = (ρ^φ_X ▷ φ(Y,U)) ; (X ◁ ρ^φ_Y)`. By
`Equivalence.conjNat_tensor` for `R` and `E'` (the axiom `naturality_comp` of `R` at `(X, Y)` and the
left triangle identity (Z1) of the transported adjoint equivalence `E' = (R, L^•, θ⁻¹, θ')`; DAG node
(R-comp), step 12 of `lem_unit_endomorphism_multiplication`), the composition constraint of
`⊗ ∘ (1_B, I)` being `χ⁻¹ ; (1 ⊗ l_U)` (`rightUnitSource_mapComp_inv`). -/
theorem unitEndRho_tensor' (X Y : I ⟶ I) :
    (unitEndMulTensor X (𝟙 I) Y (𝟙 I)).hom ≫
        unitEndMul.map (𝟙 (X ≫ Y) ×ₘ (λ_ (𝟙 I)).hom) ≫ (unitEndMulRho (X ≫ Y)).hom =
      (unitEndMulRho X).hom ▷ unitEndMulObj Y (𝟙 I) ≫ X ◁ (unitEndMulRho Y).hom := by
  have h := Equivalence.conjNat_tensor (F := rightUnitSource B (tensorFun B) I)
    (G := Pseudofunctor.id B) runitLunitInvEquiv (fun Z => runitNat Z) X Y
    ((runitEquiv B).hom.naturality_comp X Y)
  rw [rightUnitSource_mapComp_inv, Functor.map_comp] at h
  simp only [Pseudofunctor.id_mapComp, Iso.refl_inv, Category.assoc] at h
  erw [Category.comp_id] at h
  have hmap : unitEndMul.map (𝟙 (X ≫ Y) ×ₘ (λ_ (𝟙 I)).hom) =
      runitLunitInvEquiv.conj.map ((tensorFun B).map₂ (𝟙 (X ≫ Y) ×ₘ (λ_ (𝟙 I)).hom)) := rfl
  rw [unitEndMulTensor_hom, unitEndMulRho_hom, unitEndMulRho_hom, unitEndMulRho_hom, hmap]
  simp only [Category.assoc]
  exact h

end Conjugation

/-! ### The monoidal-category form: the axioms and the multiplication

In this section `MonoidalCategory` is open and `Bicategory` is not. -/

section Axioms

open MonoidalCategory

/-! #### (ii) The strong monoidal structure of `φ` -/

/-- The unit constraint `φ_0 : 𝟙_ T ≅ φ(𝟙_ (T × T))` of `φ`, i.e. `unitEndMulUnit : U ≅ φ(U, U)`
(DAG node `def_unit_endomorphism_symmetry` (φ_0); `lem_unit_endomorphism_multiplication` step 1),
with the type of `Functor.CoreMonoidal.εIso`: `𝟙_ T = 𝟙 I` and `𝟙_ (T × T) = (𝟙 I, 𝟙 I)`. -/
abbrev unitEndMulEpsIso : 𝟙_ (I ⟶ I) ≅ unitEndMul.obj (𝟙_ ((I ⟶ I) × (I ⟶ I))) :=
  unitEndMulUnit

/-- The tensor constraint `φ_2 : φ(P) ⊗ φ(Q) ≅ φ(P ⊗ Q)` of `φ` for `P, Q : T × T`, i.e.
`unitEndMulTensor P.1 P.2 Q.1 Q.2 : φ(X, Y) ⊙ φ(X', Y') ≅ φ(X ⊙ X', Y ⊙ Y')` for `P = (X, Y)`,
`Q = (X', Y')` (DAG node `def_unit_endomorphism_symmetry` (φ_2); `lem_unit_endomorphism_multiplication`
step 1), with the type of `Functor.CoreMonoidal.μIso`: `⊗` on `T` is `≫` and `P ⊗ Q = (X ≫ X', Y ≫ Y')`. -/
abbrev unitEndMulMuIso (P Q : (I ⟶ I) × (I ⟶ I)) :
    unitEndMul.obj P ⊗ unitEndMul.obj Q ≅ unitEndMul.obj (P ⊗ Q) :=
  unitEndMulTensor P.1 P.2 Q.1 Q.2

/-- `φ_2` is the tensor constraint `μ` of the composite monoidal functor `⊗.mapFunctor ⋙ E'.conj`. -/
theorem unitEndMulMuIso_hom (P Q : (I ⟶ I) × (I ⟶ I)) :
    (unitEndMulMuIso P Q).hom =
      μ ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) P Q :=
  unitEndMulTensor_hom_eq_μ P Q

/-- `φ_0` is the unit constraint `ε` of the composite monoidal functor `⊗.mapFunctor ⋙ E'.conj`. -/
theorem unitEndMulEpsIso_hom :
    (unitEndMulEpsIso (B := B)).hom =
      ε ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) :=
  unitEndMulUnit_hom_eq_ε

/-- (ii-a), first argument: naturality of `φ_2` in `(X, Y)` (`Functor.CoreMonoidal.μIso_hom_natural_left`
for `φ`). For a 2-cell `f = (Γ, Δ) : (X, Y) ⟶ (X̃, Ỹ)` of `T × T` and `Q = (X', Y')`:
`(φ(Γ, Δ) ▷ φ(X', Y')) ; φ_{2,(X̃,Ỹ),(X',Y')} = φ_{2,(X,Y),(X',Y')} ; φ(Γ ▷ X', Δ ▷ Y')`
(the whiskering `f ▷ Q` of `T × T` is componentwise, `prodMonoidal`).

**Proof** (DAG node `lem_unit_endomorphism_multiplication`, step (ii-a)): the axiom `μ_natural_left`
of the composite monoidal functor `⊗.mapFunctor ⋙ E'.conj` (`unitEndMul_eq`, `unitEndMulMuIso_hom`):
for the first factor it is the naturality of the tensorator `χ` in its first argument
(`Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, from `Pseudofunctor.map₂_whisker_right` of
`tensorFun B`), for the second the interchange law (`Equivalence.conjMul_natural_left`). -/
theorem unitEndMul_μ_natural_left {P P' : (I ⟶ I) × (I ⟶ I)} (f : P ⟶ P') (Q : (I ⟶ I) × (I ⟶ I)) :
    unitEndMul.map f ▷ unitEndMul.obj Q ≫ (unitEndMulMuIso P' Q).hom =
      (unitEndMulMuIso P Q).hom ≫ unitEndMul.map (f ▷ Q) := by
  rw [unitEndMulMuIso_hom, unitEndMulMuIso_hom]
  exact μ_natural_left ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) f Q

/-- (ii-a), second argument: naturality of `φ_2` in `(X', Y')` (`Functor.CoreMonoidal.μIso_hom_natural_right`
for `φ`). For `P = (X, Y)` and a 2-cell `g = (Γ', Δ') : (X', Y') ⟶ (X̃', Ỹ')` of `T × T`:
`(φ(X, Y) ◁ φ(Γ', Δ')) ; φ_{2,(X,Y),(X̃',Ỹ')} = φ_{2,(X,Y),(X',Y')} ; φ(X ◁ Γ', Y ◁ Δ')`.

**Proof** (DAG node `lem_unit_endomorphism_multiplication`, step (ii-a)): the axiom `μ_natural_right`
of the composite monoidal functor; the naturality of `χ` in its second argument
(`Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv`) and the interchange law
(`Equivalence.conjMul_natural_right`). -/
theorem unitEndMul_μ_natural_right {Q Q' : (I ⟶ I) × (I ⟶ I)} (P : (I ⟶ I) × (I ⟶ I)) (g : Q ⟶ Q') :
    unitEndMul.obj P ◁ unitEndMul.map g ≫ (unitEndMulMuIso P Q').hom =
      (unitEndMulMuIso P Q).hom ≫ unitEndMul.map (P ◁ g) := by
  rw [unitEndMulMuIso_hom, unitEndMulMuIso_hom]
  exact μ_natural_right ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) P g

/-- (ii-b) MF3, associativity of `φ_2` (`Functor.CoreMonoidal.associativity` for `φ`; the associator
of `T × T` at `(P, Q, S)` is the pair `(a_{X,X',X''}, a_{Y,Y',Y''})` of associators of `B`). For
`P = (X, Y)`, `Q = (X', Y')`, `S = (X'', Y'')`:
`(φ_{2,P,Q} ▷ φ(S)) ; φ_{2,P⊗Q,S} ; φ(a_X, a_Y) = a_{φ(P),φ(Q),φ(S)} ; (φ(P) ◁ φ_{2,Q,S}) ; φ_{2,P,Q⊗S}`
as 2-cells `(φ(P) ⊙ φ(Q)) ⊙ φ(S) ⇒ φ(X ⊙ (X' ⊙ X''), Y ⊙ (Y' ⊙ Y''))`.

**Proof** (DAG node `lem_unit_endomorphism_multiplication`, step (ii-b)): the axiom `associativity`
of the composite monoidal functor; the hexagon axiom of the pseudofunctor `⊗`
(`Pseudofunctor.mapComp_inv_associativity`, from `Pseudofunctor.map₂_associator` of `tensorFun B` at
the 1-cells `(X,Y), (X',Y'), (X'',Y'')` of `B × B`, whose associator is `(a_X, a_Y)`) and the
associativity of the conjugation, the two `θ`'s acting on disjoint factors
(`Equivalence.conjMul_assoc`: interchange law and coherence of `B`). -/
theorem unitEndMul_associativity (P Q S : (I ⟶ I) × (I ⟶ I)) :
    (unitEndMulMuIso P Q).hom ▷ unitEndMul.obj S ≫ (unitEndMulMuIso (P ⊗ Q) S).hom ≫
        unitEndMul.map (α_ P Q S).hom =
      (α_ (unitEndMul.obj P) (unitEndMul.obj Q) (unitEndMul.obj S)).hom ≫
        unitEndMul.obj P ◁ (unitEndMulMuIso Q S).hom ≫ (unitEndMulMuIso P (Q ⊗ S)).hom := by
  rw [unitEndMulMuIso_hom, unitEndMulMuIso_hom, unitEndMulMuIso_hom, unitEndMulMuIso_hom]
  exact associativity ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) P Q S

/-- (ii-c) MF1, left unit axiom (`Functor.CoreMonoidal.left_unitality` for `φ`; the left unitor of
`T × T` at `P = (X, Y)` is `(l_X, l_Y)`): `l_{φ(X,Y)} = (φ_0 ▷ φ(X,Y)) ; φ_{2,(U,U),(X,Y)} ; φ(l_X, l_Y)`
as 2-cells `U ⊙ φ(X, Y) ⇒ φ(X, Y)`.

**Proof** (DAG node `lem_unit_endomorphism_multiplication`, step (ii-c)): the axiom `left_unitality`
of the composite monoidal functor; the left unit axiom of the pseudofunctor `⊗`
(`Pseudofunctor.mapComp_inv_left_unitality`, from `Pseudofunctor.map₂_left_unitor` of `tensorFun B`
at `(X, Y)`, the left unitor of `B × B` being `(l_X, l_Y)`) and the left unit axiom of the
conjugation (`Equivalence.conjMul_left_unit`: the triangle identity (T2) of `E'`, i.e. (Z2) of step 2
of the node, with `υ ; υ⁻¹` cancelled inside `θ`). -/
theorem unitEndMul_left_unitality (P : (I ⟶ I) × (I ⟶ I)) :
    (λ_ (unitEndMul.obj P)).hom =
      unitEndMulEpsIso.hom ▷ unitEndMul.obj P ≫ (unitEndMulMuIso (𝟙_ _) P).hom ≫
        unitEndMul.map (λ_ P).hom := by
  rw [unitEndMulMuIso_hom, unitEndMulEpsIso_hom]
  exact left_unitality ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) P

/-- (ii-d) MF2, right unit axiom (`Functor.CoreMonoidal.right_unitality` for `φ`; the right unitor of
`T × T` at `P = (X, Y)` is `(r_X, r_Y)`): `r_{φ(X,Y)} = (φ(X,Y) ◁ φ_0) ; φ_{2,(X,Y),(U,U)} ; φ(r_X, r_Y)`
as 2-cells `φ(X, Y) ⊙ U ⇒ φ(X, Y)`.

**Proof** (DAG node `lem_unit_endomorphism_multiplication`, step (ii-d)): the axiom `right_unitality`
of the composite monoidal functor; the right unit axiom of `⊗`
(`Pseudofunctor.mapComp_inv_right_unitality`, from `Pseudofunctor.map₂_right_unitor` of `tensorFun B`
at `(X, Y)`) and the right unit axiom of the conjugation (`Equivalence.conjMul_right_unit`: the
triangle identity (T1) of `E'`, i.e. (Z1) of step 2 of the node). -/
theorem unitEndMul_right_unitality (P : (I ⟶ I) × (I ⟶ I)) :
    (ρ_ (unitEndMul.obj P)).hom =
      unitEndMul.obj P ◁ unitEndMulEpsIso.hom ≫ (unitEndMulMuIso P (𝟙_ _)).hom ≫
        unitEndMul.map (ρ_ P).hom := by
  rw [unitEndMulMuIso_hom, unitEndMulEpsIso_hom]
  exact right_unitality ((tensorFun B).mapFunctor (I, I) (I, I) ⋙ runitLunitInvEquiv.conj) P

/-- The strong monoidal structure of `φ = unitEndMul` in Mathlib's `Functor.CoreMonoidal` form (DAG
node `lem_unit_endomorphism_multiplication` (ii)): the isomorphisms `φ_0 = unitEndMulEpsIso` and
`φ_2 = unitEndMulMuIso` (data) with the five axioms `unitEndMul_μ_natural_left`,
`unitEndMul_μ_natural_right`, `unitEndMul_associativity`, `unitEndMul_left_unitality`,
`unitEndMul_right_unitality`. -/
def unitEndMulCoreMonoidal : (unitEndMul (B := B)).CoreMonoidal where
  εIso := unitEndMulEpsIso
  μIso := unitEndMulMuIso
  μIso_hom_natural_left := unitEndMul_μ_natural_left
  μIso_hom_natural_right := unitEndMul_μ_natural_right
  associativity := unitEndMul_associativity
  left_unitality := unitEndMul_left_unitality
  right_unitality := unitEndMul_right_unitality

/-- `(φ, φ_2, φ_0)` is a strong monoidal functor `T × T ⥤ T` (`Functor.Monoidal`, DAG node
`lem_unit_endomorphism_multiplication` (ii), the `φ`-part of `cheng_gurski_defn_2` (i)): the instance
induced by `unitEndMulCoreMonoidal`; its `ε` is `φ_0` and its `μ P Q` is `φ_2` (`unitEndMul_ε`,
`unitEndMul_μ`). -/
instance unitEndMulMonoidal : (unitEndMul (B := B)).Monoidal :=
  unitEndMulCoreMonoidal.toMonoidal

/-- The unit constraint of the monoidal functor `φ` is `φ_0 = unitEndMulUnit.hom`, by definition. -/
@[simp]
theorem unitEndMul_ε : ε (unitEndMul (B := B)) = unitEndMulUnit.hom :=
  rfl

/-- The tensor constraint of the monoidal functor `φ` at `P, Q` is `φ_2 = (unitEndMulTensor P.1 P.2 Q.1 Q.2).hom`,
by definition. -/
@[simp]
theorem unitEndMul_μ (P Q : (I ⟶ I) × (I ⟶ I)) :
    μ (unitEndMul (B := B)) P Q = (unitEndMulTensor P.1 P.2 Q.1 Q.2).hom :=
  rfl

/-! #### (iii) The unit isomorphisms `λ^φ`, `ρ^φ` -/

/-- The left unit isomorphism `λ^φ : φ ∘ (U, id_T) ≅ id_T` of the multiplication, the natural
isomorphism with components `λ^φ_X = unitEndMulLambda X : φ(U, X) ≅ X` (DAG node
`def_unit_endomorphism_symmetry` (λ^φ)) and naturality `unitEndMulLambda_naturality`; the functor
`(U, id_T)` is Mathlib's `Prod.sectR (𝟙_ T) T`, as in `Cattrace.Multiplication`. -/
def unitEndLambdaIso : Prod.sectR (𝟙_ (I ⟶ I)) (I ⟶ I) ⋙ unitEndMul ≅ 𝟭 (I ⟶ I) :=
  NatIso.ofComponents unitEndMulLambda unitEndMulLambda_naturality

/-- The right unit isomorphism `ρ^φ : φ ∘ (id_T, U) ≅ id_T` of the multiplication, the natural
isomorphism with components `ρ^φ_Y = unitEndMulRho Y : φ(Y, U) ≅ Y` (DAG node
`def_unit_endomorphism_symmetry` (ρ^φ)) and naturality `unitEndMulRho_naturality`; the functor
`(id_T, U)` is Mathlib's `Prod.sectL T (𝟙_ T)`. -/
def unitEndRhoIso : Prod.sectL (I ⟶ I) (𝟙_ (I ⟶ I)) ⋙ unitEndMul ≅ 𝟭 (I ⟶ I) :=
  NatIso.ofComponents unitEndMulRho unitEndMulRho_naturality

@[simp] theorem unitEndLambdaIso_hom_app (X : I ⟶ I) :
    (unitEndLambdaIso (B := B)).hom.app X = (unitEndMulLambda X).hom := rfl

@[simp] theorem unitEndLambdaIso_inv_app (X : I ⟶ I) :
    (unitEndLambdaIso (B := B)).inv.app X = (unitEndMulLambda X).inv := rfl

@[simp] theorem unitEndRhoIso_hom_app (Y : I ⟶ I) :
    (unitEndRhoIso (B := B)).hom.app Y = (unitEndMulRho Y).hom := rfl

@[simp] theorem unitEndRhoIso_inv_app (Y : I ⟶ I) :
    (unitEndRhoIso (B := B)).inv.app Y = (unitEndMulRho Y).inv := rfl

/-- (iii-b), (P1) tensor part: `φ_{2,(U,X),(U,Y)} ; φ(l_U, id_{X⊙Y}) ; λ^φ_{X⊙Y} = λ^φ_X ⊙ λ^φ_Y` as 2-cells
`φ(U, X) ⊙ φ(U, Y) ⇒ X ⊙ Y` (the `tensor` equation of `NatTrans.IsMonoidal` for `λ^φ`, unwound as in
`Cattrace.Multiplication.lambda_tensor`: the lax structure of `φ ∘ (U, id_T)` has
`μ_{X,Y} = φ_{2,(U,X),(U,Y)} ; φ(l_U, id)`, the structure map of `(U, id_T)` being `(l_U, id)`,
`Cattrace.sectRUnit_μ`; `λ^φ_X ⊙ λ^φ_Y` is the tensor product `⊗ₘ` of 2-cells of `T`,
`(λ^φ_X ▷ φ(U,Y)) ; (X ◁ λ^φ_Y)`). It is `unitEndLambda_tensor'` read in `T` (DAG node
`lem_unit_endomorphism_multiplication`, step (iii-b), first equation: the composition axiom of the
pseudonatural transformation `L` at `(X, Y)` and the triangle identity (T1_L) of `L ⊣ L^•`). -/
theorem unitEndLambda_tensor (X Y : I ⟶ I) :
    (unitEndMulTensor (𝟙 I) X (𝟙 I) Y).hom ≫
        unitEndMul.map ((λ_ (𝟙 I)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫ (unitEndMulLambda (X ⊗ Y)).hom =
      (unitEndMulLambda X).hom ⊗ₘ (unitEndMulLambda Y).hom :=
  unitEndLambda_tensor' X Y

/-- (iii-c), (P2) tensor part: `φ_{2,(X,U),(Y,U)} ; φ(id_{X⊙Y}, l_U) ; ρ^φ_{X⊙Y} = ρ^φ_X ⊙ ρ^φ_Y` as
2-cells `φ(X, U) ⊙ φ(Y, U) ⇒ X ⊙ Y` (the `tensor` equation of `NatTrans.IsMonoidal` for `ρ^φ`, unwound
as in `Cattrace.Multiplication.rho_tensor`: `μ` of `φ ∘ (id_T, U)` is `φ_{2,(X,U),(Y,U)} ; φ(id, l_U)`,
`Cattrace.sectLUnit_μ`). It is `unitEndRho_tensor'` read in `T` (DAG node
`lem_unit_endomorphism_multiplication`, step (iii-c), first equation: the composition axiom of the
pseudonatural transformation `R` at `(X, Y)` and (Z1), the left triangle identity of the adjunction
`R ⊣ L^•` transported from `L ⊣ L^•` along `υ`, `Cattrace.Bicategory.AdjunctionOfIsoLeft`; the
asymmetry — `ρ^φ` uses `R_Y` but contracts with `ε_L` through `υ` — is why the transported adjunction,
not `L ⊣ L^•` alone, is needed here). -/
theorem unitEndRho_tensor (X Y : I ⟶ I) :
    (unitEndMulTensor X (𝟙 I) Y (𝟙 I)).hom ≫
        unitEndMul.map (𝟙 (X ⊗ Y) ×ₘ (λ_ (𝟙 I)).hom) ≫ (unitEndMulRho (X ⊗ Y)).hom =
      (unitEndMulRho X).hom ⊗ₘ (unitEndMulRho Y).hom :=
  unitEndRho_tensor' X Y

set_option backward.isDefEq.respectTransparency false in
/-- `λ^φ` is a monoidal natural transformation `φ ∘ (U, id_T) ⇒ id_T` (DAG node
`lem_unit_endomorphism_multiplication` (iii); `cheng_gurski_defn_2` (ii), (P1)): its two equations are
`unitEndLambda_unit` and `unitEndLambda_tensor`, after unfolding the composite lax monoidal structure of
`Prod.sectR (𝟙_ T) T ⋙ φ` (`Functor.LaxMonoidal.comp_ε`, `comp_μ`, `Cattrace.sectRUnit_ε`,
`sectRUnit_μ`) and that of `𝟭 T`. -/
instance unitEndLambda_isMonoidal : NatTrans.IsMonoidal (unitEndLambdaIso (B := B)).hom where
  unit := by
    simp only [comp_ε, id_ε, sectRUnit_ε, unitEndLambdaIso_hom_app]
    erw [Functor.map_id]
    simp only [Category.comp_id]
    exact unitEndLambda_unit
  tensor X Y := by
    simp only [comp_μ, id_μ, sectRUnit_μ, Functor.comp_obj, Functor.id_obj, Category.comp_id,
      unitEndLambdaIso_hom_app]
    erw [Category.assoc]
    exact unitEndLambda_tensor X Y

set_option backward.isDefEq.respectTransparency false in
/-- `ρ^φ` is a monoidal natural transformation `φ ∘ (id_T, U) ⇒ id_T` (DAG node
`lem_unit_endomorphism_multiplication` (iii); `cheng_gurski_defn_2` (ii), (P2)): its two equations are
`unitEndRho_unit` and `unitEndRho_tensor`, after unfolding the composite lax monoidal structure of
`Prod.sectL T (𝟙_ T) ⋙ φ` (`comp_ε`, `comp_μ`, `Cattrace.sectLUnit_ε`, `sectLUnit_μ`) and that of `𝟭 T`. -/
instance unitEndRho_isMonoidal : NatTrans.IsMonoidal (unitEndRhoIso (B := B)).hom where
  unit := by
    simp only [comp_ε, id_ε, sectLUnit_ε, unitEndRhoIso_hom_app]
    erw [Functor.map_id]
    simp only [Category.comp_id]
    exact unitEndRho_unit
  tensor X Y := by
    simp only [comp_μ, id_μ, sectLUnit_μ, Functor.comp_obj, Functor.id_obj, Category.comp_id,
      unitEndRhoIso_hom_app]
    erw [Category.assoc]
    exact unitEndRho_tensor X Y

/-! #### The multiplication -/

/-- **The Eckmann–Hilton data on `B(I, I)` form a multiplication** (DAG node
`lem_unit_endomorphism_multiplication`; Cheng–Gurski, Theorem `degenmults`, degen2.tex line 761,
transcribed to `B(I, I)`): the multiplication `(φ, φ_2, φ_0, λ^φ, ρ^φ)` on `T = B(I, I)` in the sense of
Joyal–Street / Cheng–Gurski (`cheng_gurski_defn_2`, `Cattrace.Multiplication T`), with `φ = unitEndMul`
(`φ(X, Y) = L^•_I ⊙ (X ⊗ Y) ⊙ R_I`), the strong monoidal structure `unitEndMulMonoidal` (`φ_2 =
unitEndMulTensor`, `φ_0 = unitEndMulUnit`), `λ^φ = unitEndLambdaIso` and `ρ^φ = unitEndRhoIso` with
their monoidality `unitEndLambda_isMonoidal`, `unitEndRho_isMonoidal`. Its braiding
`c^φ_{X,Y}` (`joyal_street_prop_3`) is the symmetry `γ_{X,Y} = unitEndSymmetry X Y` of
`def_unit_endomorphism_symmetry` (2), and `lem_unit_endomorphism_symmetric_monoidal` makes `T`
symmetric monoidal through it. The data are those of `UnitEndomorphismSymmetry`; the proofs are the
named theorems of this module (steps (ii-a)-(ii-d), (iii-a)-(iii-c) of the node). -/
def unitEndMultiplication : Multiplication (I ⟶ I) where
  φ := unitEndMul
  lambda := unitEndLambdaIso
  rho := unitEndRhoIso

@[simp] theorem unitEndMultiplication_φ : (unitEndMultiplication (B := B)).φ = unitEndMul := rfl

@[simp] theorem unitEndMultiplication_lambda :
    (unitEndMultiplication (B := B)).lambda = unitEndLambdaIso := rfl

@[simp] theorem unitEndMultiplication_rho :
    (unitEndMultiplication (B := B)).rho = unitEndRhoIso := rfl

end Axioms

end Cattrace.MonoidalBicategory
