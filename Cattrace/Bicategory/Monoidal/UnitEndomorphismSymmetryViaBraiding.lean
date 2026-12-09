import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetricWeak

/-!
# The symmetry of `B(I, I)` is a stacking, a slide by the braiding, and an unstacking

DAG node `lem_unit_endomorphism_symmetry_via_braiding`. Let `B` be a braided monoidal bicategory
(`Cattrace.BraidedMonoidalBicategory`; the node says symmetric, but every ingredient — the comparison
`τ` of `lem_unit_endomorphism_braiding_comparison` and the symmetry axiom (S) of
`lem_unit_endomorphism_symmetric_monoidal`, `unitEndSymmetry_symmetry` — is stated for a braided `B`, so
the paper's symmetric `B` is a case), `T := B(I, I)`, `φ = unitEndMul` with `φ_2 = unitEndMulTensor`,
`λ^φ = unitEndMulLambda`, `ρ^φ = unitEndMulRho` and the symmetry `γ_{X,Y} = unitEndSymmetry X Y`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`, DAG node `def_unit_endomorphism_symmetry`), and
`τ_{X,Y} = unitEndCompTau X Y : φ(X, Y) ⇒ φ(Y, X)` the braiding slide
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison`). For `X, Y ∈ T` the *stacking* 2-cells are

* `ω_{X,Y} : X ⊙ Y ⇒ φ(X, Y)`, `ω_{X,Y} := ((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; φ_{2,(X,U),(U,Y)} ; φ(r_X, l_Y)` (`X` into the
  lower, `Y` into the upper tensor slot; the first half of the Joyal–Street composite `γ_{X,Y}`):
  `unitEndStackIso X Y`, `unitEndStack X Y`;
* `ω'_{X,Y} : X ⊙ Y ⇒ φ(Y, X)`, `ω'_{X,Y} := ((λ^φ_X)⁻¹ ⊙ (ρ^φ_Y)⁻¹) ; φ_{2,(U,X),(Y,U)} ; φ(l_Y, r_X)` (`X` into the
  upper, `Y` into the lower slot): `unitEndStackIso' X Y`, `unitEndStack' X Y`;

so that `γ_{X,Y} = ω_{X,Y} ; (ω'_{Y,X})⁻¹` (`unitEndSymmetry_eq_stack_comp_stack'_inv`, node step 1). The node
claims (i) `ω_{X,Y} ; τ_{X,Y} = ω'_{X,Y}` (`unitEndStack_comp_tau`, step 2); (ii) `γ_{X,Y} = ω_{X,Y} ; (τ_{Y,X})⁻¹ ;
(ω_{Y,X})⁻¹` (`unitEndSymmetry_eq_stack_tauInv_unstack`, step 3); (iii) `τ_{X,Y} ; τ_{Y,X} = id_{φ(X,Y)}`
(`unitEndCompTau_comp_tau`) and hence `γ_{X,Y} = ω_{X,Y} ; τ_{X,Y} ; (ω_{Y,X})⁻¹` (`unitEndSymmetry_eq_stack_tau_unstack`,
step 4). In words: the symmetry `γ` of `T` is "stack `X` below `Y` in the two tensor slots, slide the two
blocks past each other with the braiding `b_{I,I}` (its naturality 2-cell `b_{(X,Y)}` and the unit 2-cell `β`),
unstack", and sliding in either direction gives the same 2-cell. This is the form in which the `γ`-labeled
arrows of the paper's Figures `fig:shadow_isomorphism`, `fig:symmetric_shadow`, `fig:compare_3_shadows`
(local PDF 6.13, 7.1, 7.2) are compared with the pseudonaturality 2-cells of `b` in the nodes of Theorem
6.18 (`def_3_fold_twisting_map`, `lem_left_composite_eq_3_fold_twisting`, `lem_right_composite_eq_3_fold_twisting`).

## What is proved here

Everything is proved **modulo the `sorry`s of the imported modules**: (i) is the rewriting chain of node step 2
with `unitEndCompTau_natural` (C1), `unitEndCompTau_tensor` (C2), `unitEndCompTau_lambda`, `unitEndCompTau_rho`
(C3) of `UnitEndomorphismComparison` (the last three carry `sorry` there) and the interchange law; step 1 is
the interchange law on the last two factors of `γ`; (ii) is (i) at `(Y, X)` and step 1; (iii) is (ii) and the
symmetry axiom `unitEndSymmetry_symmetry` of `UnitEndomorphismSymmetric` (`sorry` there). No `sorry` is
introduced in this module.

## Conventions

As in `UnitEndomorphismSymmetry` and `UnitEndomorphismComparison`: composition is diagrammatic (`f ≫ g` is the
paper's `f ⊙ g`); `I = unitObj B`; the product of 2-cells of `T` is `(Γ ▷ _) ≫ (_ ◁ Δ)` (Mathlib's
`tensorHom`, `Cattrace.EndMonoidal.tensorHom_def'`), which is how `unitEndSymmetryIso` writes
`(ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹`; `φ(e, e') = unitEndMulMapIso e e'` for isomorphisms `e, e'`; `φ(X, Y) = unitEndMulObj X Y`.
The scoped monoidal structure of `T` is not opened (the library's convention).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

section Stack

/-- The stacking `ω_{X,Y} : X ⊙ Y ≅ φ(X, Y)` of the node: `((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; φ_{2,(X,U),(U,Y)} ; φ(r_X, l_Y)`,
the composite `X ⊙ Y ⇒ φ(X, U) ⊙ φ(U, Y) ⇒ φ(X ⊙ U, U ⊙ Y) ⇒ φ(X, Y)` (`X` into the lower, `Y` into the upper
tensor slot): the first four factors of `unitEndSymmetryIso X Y`, with the product of 2-cells written as
`((ρ^φ_X)⁻¹ ▷ Y) ; (φ(X, U) ◁ (λ^φ_Y)⁻¹)`. -/
def unitEndStackIso (X Y : I ⟶ I) : X ≫ Y ≅ unitEndMulObj X Y :=
  whiskerRightIso (unitEndMulRho X).symm Y ≪≫
    whiskerLeftIso (unitEndMulObj X (𝟙 I)) (unitEndMulLambda Y).symm ≪≫
    unitEndMulTensor X (𝟙 I) (𝟙 I) Y ≪≫
    unitEndMulMapIso (Bicategory.rightUnitor X) (Bicategory.leftUnitor Y)

/-- The 2-cell `ω_{X,Y} : X ⊙ Y ⇒ φ(X, Y)`, the `hom` of `unitEndStackIso X Y`. -/
abbrev unitEndStack (X Y : I ⟶ I) : X ≫ Y ⟶ unitEndMulObj X Y :=
  (unitEndStackIso X Y).hom

/-- The other stacking `ω'_{X,Y} : X ⊙ Y ≅ φ(Y, X)` of the node: `((λ^φ_X)⁻¹ ⊙ (ρ^φ_Y)⁻¹) ; φ_{2,(U,X),(Y,U)} ;
φ(l_Y, r_X)`, the composite `X ⊙ Y ⇒ φ(U, X) ⊙ φ(Y, U) ⇒ φ(U ⊙ Y, X ⊙ U) ⇒ φ(Y, X)` (`X` into the upper, `Y` into
the lower slot), with the product of 2-cells written as `((λ^φ_X)⁻¹ ▷ Y) ; (φ(U, X) ◁ (ρ^φ_Y)⁻¹)`. -/
def unitEndStackIso' (X Y : I ⟶ I) : X ≫ Y ≅ unitEndMulObj Y X :=
  whiskerRightIso (unitEndMulLambda X).symm Y ≪≫
    whiskerLeftIso (unitEndMulObj (𝟙 I) X) (unitEndMulRho Y).symm ≪≫
    unitEndMulTensor (𝟙 I) X Y (𝟙 I) ≪≫
    unitEndMulMapIso (Bicategory.leftUnitor Y) (Bicategory.rightUnitor X)

/-- The 2-cell `ω'_{X,Y} : X ⊙ Y ⇒ φ(Y, X)`, the `hom` of `unitEndStackIso' X Y`. -/
abbrev unitEndStack' (X Y : I ⟶ I) : X ≫ Y ⟶ unitEndMulObj Y X :=
  (unitEndStackIso' X Y).hom

/-- Node step 1: `γ_{X,Y} = ω_{X,Y} ; (ω'_{Y,X})⁻¹`. By `def_unit_endomorphism_symmetry` (2) (`unitEndSymmetryIso`),
`γ_{X,Y} = ((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; φ_{2,(X,U),(U,Y)} ; φ(r_X, l_Y) ; φ(l_X⁻¹, r_Y⁻¹) ; φ_{2,(U,Y),(X,U)}⁻¹ ; (λ^φ_Y ⊙ ρ^φ_X)`;
its first three factors are `ω_{X,Y}` and its last three are, in reverse order, the inverses of the three
factors of `ω'_{Y,X} = ((λ^φ_Y)⁻¹ ⊙ (ρ^φ_X)⁻¹) ; φ_{2,(U,Y),(X,U)} ; φ(l_X, r_Y)`: `φ(l_X⁻¹, r_Y⁻¹) = φ(l_X, r_Y)⁻¹`
(`φ` is a functor), `φ_2⁻¹` is the inverse of the middle factor, and `λ^φ_Y ⊙ ρ^φ_X = ((λ^φ_Y)⁻¹ ⊙ (ρ^φ_X)⁻¹)⁻¹`
(`⊙` is a functor on 2-cells). In Lean the only difference between the two sides, after unfolding, is the
order of the two whiskered factors of the last product (`unitEndSymmetryIso` writes `λ^φ_Y ⊙ ρ^φ_X` as
`(λ^φ_Y ▷ _) ; (_ ◁ ρ^φ_X)`, the inverse of `ω'_{Y,X}` as `(_ ◁ ρ^φ_X) ; (λ^φ_Y ▷ _)`), which is the interchange law
`whisker_exchange`. -/
theorem unitEndSymmetry_eq_stack_comp_stack'_inv (X Y : I ⟶ I) :
    unitEndSymmetry X Y = unitEndStack X Y ≫ (unitEndStackIso' Y X).inv := by
  simp only [unitEndSymmetry, unitEndSymmetryIso, unitEndStack, unitEndStackIso, unitEndStackIso',
    unitEndMulMapIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [whisker_exchange]

end Stack

section Claims

/-- (i) of the node (step 2): `ω_{X,Y} ; τ_{X,Y} = ω'_{X,Y}` as 2-cells `X ⊙ Y ⇒ φ(Y, X)`.

**Proof** (node step 2). `ω_{X,Y} ; τ_{X,Y} = ((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; φ_{2,(X,U),(U,Y)} ; φ(r_X, l_Y) ; τ_{X,Y}`.
First, by (C1) of `lem_unit_endomorphism_braiding_comparison` (`unitEndCompTau_natural`, the naturality of
`τ : φ ⇒ φ^op`) at the 2-cells `r_X : X ⊙ U ⇒ X`, `l_Y : U ⊙ Y ⇒ Y`: `φ(r_X, l_Y) ; τ_{X,Y} = τ_{X⊙U,U⊙Y} ; φ(l_Y, r_X)`.
Second, by (C2) (`unitEndCompTau_tensor`) at the pairs `(X, U)`, `(U, Y)`: `φ_{2,(X,U),(U,Y)} ; τ_{X⊙U,U⊙Y} =
(τ_{X,U} ⊙ τ_{U,Y}) ; φ_{2,(U,X),(Y,U)}`. So `ω_{X,Y} ; τ_{X,Y} = ((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; (τ_{X,U} ⊙ τ_{U,Y}) ;
φ_{2,(U,X),(Y,U)} ; φ(l_Y, r_X) = (((ρ^φ_X)⁻¹ ; τ_{X,U}) ⊙ ((λ^φ_Y)⁻¹ ; τ_{U,Y})) ; φ_{2,(U,X),(Y,U)} ; φ(l_Y, r_X)` by the
interchange law of `T` (`whisker_exchange`, `comp_whiskerRight`, `whiskerLeft_comp`). Third, by (C3)
(`unitEndCompTau_rho`: `τ_{X,U} ; λ^φ_X = ρ^φ_X`, so `(ρ^φ_X)⁻¹ ; τ_{X,U} = (λ^φ_X)⁻¹`; `unitEndCompTau_lambda`:
`τ_{U,Y} ; ρ^φ_Y = λ^φ_Y`, so `(λ^φ_Y)⁻¹ ; τ_{U,Y} = (ρ^φ_Y)⁻¹`), this is `((λ^φ_X)⁻¹ ⊙ (ρ^φ_Y)⁻¹) ; φ_{2,(U,X),(Y,U)} ;
φ(l_Y, r_X) = ω'_{X,Y}`. ∎ -/
theorem unitEndStack_comp_tau (X Y : I ⟶ I) :
    unitEndStack X Y ≫ unitEndCompTau X Y = unitEndStack' X Y := by
  have hrho : (unitEndMulRho X).inv ≫ unitEndCompTau X (𝟙 I) = (unitEndMulLambda X).inv := by
    rw [Iso.inv_comp_eq, ← unitEndCompTau_rho X, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hlam : (unitEndMulLambda Y).inv ≫ unitEndCompTau (𝟙 I) Y = (unitEndMulRho Y).inv := by
    rw [Iso.inv_comp_eq, ← unitEndCompTau_lambda Y, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hnat' : (unitEndMulMapIso (Bicategory.rightUnitor X) (Bicategory.leftUnitor Y)).hom ≫
        unitEndCompTau X Y =
      unitEndCompTau (X ≫ 𝟙 I) (𝟙 I ≫ Y) ≫
        (unitEndMulMapIso (Bicategory.leftUnitor Y) (Bicategory.rightUnitor X)).hom :=
    unitEndCompTau_natural (Bicategory.rightUnitor X).hom (Bicategory.leftUnitor Y).hom
  have hten := unitEndCompTau_tensor X (𝟙 I) (𝟙 I) Y
  simp only [unitEndStack, unitEndStack', unitEndStackIso, unitEndStackIso', Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [hnat', ← Category.assoc ((unitEndMulTensor X (𝟙 I) (𝟙 I) Y).hom), ← hten]
  simp only [whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (unitEndMulObj X (𝟙 I) ◁ (unitEndMulLambda Y).inv), whisker_exchange,
    Category.assoc, ← Category.assoc (unitEndMulObj (𝟙 I) X ◁ (unitEndMulLambda Y).inv),
    ← Bicategory.whiskerLeft_comp, hlam, ← Category.assoc ((unitEndMulRho X).inv ▷ Y),
    ← Bicategory.comp_whiskerRight, hrho]

/-- (ii) of the node (step 3): `γ_{X,Y} = ω_{X,Y} ; (τ_{Y,X})⁻¹ ; (ω_{Y,X})⁻¹`.

**Proof** (node step 3). Step 2 at the pair `(Y, X)` gives `ω_{Y,X} ; τ_{Y,X} = ω'_{Y,X}`, i.e. as isomorphisms
`ω'_{Y,X} = ω_{Y,X} ≪≫ τ_{Y,X}`, hence `(ω'_{Y,X})⁻¹ = (τ_{Y,X})⁻¹ ; (ω_{Y,X})⁻¹`; substituting into step 1,
`γ_{X,Y} = ω_{X,Y} ; (ω'_{Y,X})⁻¹ = ω_{X,Y} ; (τ_{Y,X})⁻¹ ; (ω_{Y,X})⁻¹`. ∎ -/
theorem unitEndSymmetry_eq_stack_tauInv_unstack (X Y : I ⟶ I) :
    unitEndSymmetry X Y =
      unitEndStack X Y ≫ (unitEndCompTauIso Y X).inv ≫ (unitEndStackIso Y X).inv := by
  have h : unitEndStackIso' Y X = unitEndStackIso Y X ≪≫ unitEndCompTauIso Y X :=
    Iso.ext (unitEndStack_comp_tau Y X).symm
  rw [unitEndSymmetry_eq_stack_comp_stack'_inv, h, Iso.trans_inv]

/-- (iii) of the node (step 4), first part: `τ_{X,Y} ; τ_{Y,X} = id_{φ(X,Y)}` — sliding in either direction gives
the same 2-cell.

**Proof** (node step 4). By step 3 at `(X, Y)` and at `(Y, X)`, `γ_{X,Y} ; γ_{Y,X} = ω_{X,Y} ; (τ_{Y,X})⁻¹ ;
(ω_{Y,X})⁻¹ ; ω_{Y,X} ; (τ_{X,Y})⁻¹ ; (ω_{X,Y})⁻¹ = ω_{X,Y} ; (τ_{Y,X})⁻¹ ; (τ_{X,Y})⁻¹ ; (ω_{X,Y})⁻¹`. By (S) of
`lem_unit_endomorphism_symmetric_monoidal` (`unitEndSymmetry_symmetry`), `γ_{X,Y} ; γ_{Y,X} = id_{X ⊙ Y}`. Hence
`ω_{X,Y} ; (τ_{Y,X})⁻¹ ; (τ_{X,Y})⁻¹ ; (ω_{X,Y})⁻¹ = id`; composing with `(ω_{X,Y})⁻¹` on the left and `ω_{X,Y}` on
the right, `(τ_{Y,X})⁻¹ ; (τ_{X,Y})⁻¹ = id_{φ(X,Y)}`, and inverting, `τ_{X,Y} ; τ_{Y,X} = id_{φ(X,Y)}`. ∎ -/
theorem unitEndCompTau_comp_tau (X Y : I ⟶ I) :
    unitEndCompTau X Y ≫ unitEndCompTau Y X = 𝟙 (unitEndMulObj X Y) := by
  have hS := unitEndSymmetry_symmetry_weak X Y
  rw [unitEndSymmetry_eq_stack_tauInv_unstack X Y, unitEndSymmetry_eq_stack_tauInv_unstack Y X] at hS
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hS
  have h2 : (unitEndCompTauIso Y X).inv ≫ (unitEndCompTauIso X Y).inv = 𝟙 (unitEndMulObj X Y) := by
    have h2' := (Iso.hom_comp_eq_id (unitEndStackIso X Y)).mp hS
    rw [← Category.assoc] at h2'
    exact (cancel_mono (unitEndStackIso X Y).inv).mp (by rw [h2', Category.id_comp])
  calc (unitEndCompTauIso X Y).hom ≫ (unitEndCompTauIso Y X).hom
      = ((unitEndCompTauIso X Y).hom ≫ (unitEndCompTauIso Y X).hom) ≫
          ((unitEndCompTauIso Y X).inv ≫ (unitEndCompTauIso X Y).inv) := by
        rw [h2, Category.comp_id]
    _ = 𝟙 (unitEndMulObj X Y) := by simp

/-- (iii) of the node (step 4), second part: `γ_{X,Y} = ω_{X,Y} ; τ_{X,Y} ; (ω_{Y,X})⁻¹` — the symmetry of `T` is
"stack `X` below `Y`, slide the two blocks past each other with the braiding `b_{I,I}` (the slide `τ_{X,Y} =
L^• ◁ [r°⁻¹ ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; l°] ▷ R` of `lem_unit_endomorphism_braiding_comparison`
(ii)), unstack". Proof: by `unitEndCompTau_comp_tau`, `(τ_{Y,X})⁻¹ = τ_{X,Y}` (`Iso.comp_hom_eq_id`), and step 3. -/
theorem unitEndSymmetry_eq_stack_tau_unstack (X Y : I ⟶ I) :
    unitEndSymmetry X Y = unitEndStack X Y ≫ unitEndCompTau X Y ≫ (unitEndStackIso Y X).inv := by
  have h : (unitEndCompTauIso Y X).inv = unitEndCompTau X Y :=
    ((Iso.comp_hom_eq_id (unitEndCompTauIso Y X)).mp (unitEndCompTau_comp_tau X Y)).symm
  rw [unitEndSymmetry_eq_stack_tauInv_unstack, h]

end Claims

end Cattrace.BraidedMonoidalBicategory
