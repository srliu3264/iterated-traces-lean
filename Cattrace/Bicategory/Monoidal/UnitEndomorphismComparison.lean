import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnitAgree
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Monoidal.MultiplicationOp
import Cattrace.Monoidal.IsomorphicMultiplications

/-!
# The braiding of `B` compares the multiplication `φ` on `B(I, I)` with its opposite

DAG node `lem_unit_endomorphism_braiding_comparison`. Let `B` be a braided monoidal bicategory
(`Cattrace.BraidedMonoidalBicategory`) with unit `I`, `T := B(I, I)` the monoidal category of endomorphism
1-cells of `I` (`Cattrace.EndMonoidal.endMonoidalCategory I`, scoped: `⊗ = ≫`, `𝟙_ T = 𝟙 I`, whiskerings
`◁`, `▷`, associator and unitors those of `B`), and `(φ, φ_2, φ_0, λ^φ, ρ^φ)` the multiplication of
`def_unit_endomorphism_symmetry` on `T` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`:
`unitEndMul`, `unitEndMulTensor`, `unitEndMulUnit`, `unitEndMulLambda`, `unitEndMulRho`; packaged as
`m := unitEndMultiplication : Cattrace.Multiplication (I ⟶ I)` in
`Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`, DAG node `lem_unit_endomorphism_multiplication`),
with `φ^op = m.op` its opposite (`Cattrace.Monoidal.MultiplicationOp`, DAG node `def_opposite_multiplication`:
`φ^op(X, Y) = φ(Y, X)`, `φ^op_2` is `φ_2` with the pairs swapped, `λ^op = ρ^φ`, `ρ^op = λ^φ`). Let
`b := b_{I,I} : I ⊗ I → I ⊗ I` be the braiding at `(I, I)` with naturality 2-cells
`b_{(X,Y)} = braidNat X Y : (X ⊗ Y) ⊙ b ⇒ b ⊙ (Y ⊗ X)` for `X, Y ∈ T`, `υ := unitorsAgree : L_I ⇒ R_I`
(`lem_unit_equivalences_agree`), `u_I = braidUnitU I : b ⊙ R_I ⇒ L_I` (`lem_braiding_unit` (1), the node's
`ζ'_I`), `β_I = braidUnitBeta : b ⇒ 𝟙 (I ⊗ I)` (`lem_braiding_unit` (2a)), `ζ_I = braidUnitZeta I : b ⊙ L_I ⇒ R_I`
(`lem_braiding_unit_modifications` (D1)) and `u_I ; υ = (b ◁ υ⁻¹) ; ζ_I` (`lem_braiding_unit_2cells_agree`,
`braidUnitZeta_agree`, the node's (D3)).

The node defines

* `β : 𝟙 (I ⊗ I) ⇒ b`, `β := η_R ; ((u_I ; υ)⁻¹ ▷ R^•) ; (b ◁ η_R⁻¹) ; r°_b` (with the structural cells it
  suppresses), which is **the inverse of `β_I`** of `BraidingUnit` (`braidUnitBetaIso.inv`, by definition of
  the right cancellation; `unitEndCompBeta_eq`), so it is not defined anew: `unitEndCompBetaIso :=
  braidUnitBetaIso.symm`;
* `τ_{X,Y} : φ(X, Y) ⇒ φ(Y, X)`, `τ_{X,Y} := L^• ◁ t_{X,Y} ▷ R` with the slide
  `t_{X,Y} := r°⁻¹ ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; l° : X ⊗ Y ⇒ Y ⊗ X` ("insert `b` after `X ⊗ Y`,
  slide it to the front with the naturality 2-cell of the braiding, remove it"): `unitEndCompSlideIso`,
  `unitEndCompTauIso`;

and claims (C1) `τ` is a natural isomorphism `φ ≅ φ^op` of functors `T × T ⥤ T`; (C2)
`(τ_{X,Y} ⊙ τ_{X',Y'}) ; φ_{2,(Y,X),(Y',X')} = φ_{2,(X,Y),(X',Y')} ; τ_{X⊙X',Y⊙Y'}`; (C3) `τ_{U,X} ; ρ^φ_X = λ^φ_X`
and `τ_{X,U} ; λ^φ_X = ρ^φ_X`. These are exactly the hypotheses `τ`, `hτ_tensor`, `hτ_lambda`, `hτ_rho` of
`Cattrace.Multiplication.jsBraiding_eq_of_iso` (DAG node `lem_braiding_of_isomorphic_multiplications`,
`Cattrace.Monoidal.IsomorphicMultiplications`) for the pair `(m, m.op)`, and they are stated in that form
(`unitEndCompTauNatIso`, `unitEndCompTauNatIso_tensor`, `unitEndCompTauNatIso_lambda`,
`unitEndCompTauNatIso_rho`), so that `lem_unit_endomorphism_symmetric_monoidal` (S) can apply
`jsBraiding_eq_of_iso` directly (`unitEndComp_jsBraiding_eq_op` does so). Each is derived from the same
equation written with the bicategory's operations (`unitEndCompTau_natural`, `unitEndCompTau_tensor`,
`unitEndCompTau_lambda`, `unitEndCompTau_rho`), which carry the node's proofs (steps 3-8). Every theorem of
this module is proved; the helper lemmas are listed below.

Only the braided structure of `B` is used (the components and naturality 2-cells of `b`, their naturality in
2-cells and the composition axiom of `b`, and the unit 2-cells `u_I`, `ζ_I` with their compatibility (D3)),
besides the monoidal structure; the syllepsis and the symmetry axiom are not used.

## Main declarations (namespace `Cattrace.BraidedMonoidalBicategory`; `I := unitObj B`)

* `unitEndCompBetaIso : 𝟙 (I ⊗ I) ≅ braid I I`, `unitEndCompBeta` its `hom` (the node's `β`), `unitEndCompBeta_eq`
  (the node's formula, by definition), `unitEndCompBeta_whiskerRight_runit` (`β ▷ R_I = θ_I⁻¹`, the section
  identity of right cancellation), `unitEndCompBeta_runit` (the defining property `(β ▷ R) ; u_I ; υ = l°_R`,
  node step 2), `unitEndCompBeta_runit'` ((β-R): `(β ▷ R) ; u_I = l°_R ; υ⁻¹`) and `unitEndCompBeta_lunit`
  ((β-L): `(β ▷ L) ; ζ_I = l°_L ; υ`), both proved from the former and (D3); `unitEndCompBetaInv_runit`,
  `unitEndCompBetaInv_lunit` are (β-R), (β-L) solved for `β⁻¹ = β_I`: `(β_I ▷ R) ; l°_R = u_I ; υ` and
  `(β_I ▷ L) ; l°_L = ζ_I ; υ⁻¹`.
* `unitEndCompSlideIso X Y : X ⊗ₘ Y ≅ Y ⊗ₘ X` (`t_{X,Y}`; `unitEndCompSlide_eq` writes its `hom` out),
  `unitEndCompTauIso X Y : φ(X, Y) ≅ φ(Y, X)` and `unitEndCompTau X Y` (`τ_{X,Y}`).
* `unitEndCompSlide_natural` (step 3) and `unitEndCompTau_natural` (from it): (C1) componentwise;
  `unitEndCompTauNatIso : m.φ ≅ m.op.φ`, the natural isomorphism `τ`.
* `braidTarget_mapComp_inv` (the composition constraint of `⊗ ∘ swap` is that of `⊗` with the pairs swapped),
  `braidNat_comp_hom` (the composition axiom of `b`, node step 5, in the form (*)), `unitEndMulTensorPre` (steps
  [1]-[4] of `φ_2` for arbitrary 1-cells in place of `X ⊗ Y`, `X' ⊗ Y'`) with `unitEndMulTensor_hom_eq`,
  `unitEndMulTensorPre_whiskerRight`, `unitEndMulTensorPre_whiskerLeft` (node step 4: the first factors of
  `φ_2` commute with 2-cells on the tensor factors), `unitEndCompSlide_tensor` (the node's (I2), step 6),
  `unitEndCompTau_tensor` (steps 4-6) and `unitEndCompTauNatIso_tensor` (from it): (C2).
* `unitEndCompSlide_unit_left`, `unitEndCompSlide_unit_right` (the identities in `B(I ⊗ I, I)` of steps 7 and 8),
  `unitEndCompTau_lambda`, `unitEndCompTau_rho` (steps 7, 8) and `unitEndCompTauNatIso_lambda`,
  `unitEndCompTauNatIso_rho` (from them): (C3).
* `unitEndComp_jsBraiding_eq_op`: `m.jsBraiding X Y = m.op.jsBraiding X Y` (step 9 applied).

## Conventions

As in `UnitEndomorphismSymmetry` and `UnitEndomorphismMultiplication`: composition is diagrammatic (`f ≫ g` is
the paper's `f ⊙ g`, `α ; β` is "`α` then `β`"); `X ⊗ Y`, `f ⊗ₘ g` for the tensor product of 0-cells and 1-cells
of `B`, and `(tensorFun B).map₂ (Γ ×ₘ Δ)` for the node's `Γ ⊗ Δ` on 2-cells; on `T` the scoped instance
`Cattrace.EndMonoidal.endMonoidalCategory` gives `⊗ = ≫`, `𝟙_ T = 𝟙 I`, `Γ ⊗ₘ Δ = (Γ ▷ _) ≫ (_ ◁ Δ)`
(`tensorHom_def'`), all by definition. The structural 2-cells of `B` (`α_`, `λ_`, `ρ_`) are written by name
where the node suppresses them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Cattrace.MonoidalBicategory Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

section Beta

/-- The node's `β : 𝕌 ⇒ b_{I,I}` as an isomorphism: the inverse of `β_I : b_{I,I} ≅ 𝟙 (I ⊗ I)` of
`lem_braiding_unit` (2a) (`braidUnitBetaIso`, the right cancellation of `θ_I = u_I ; υ ; l°⁻¹_{R_I}` along
`R_I`). The node's formula `β := η_R ; ((u_I ; υ)⁻¹ ▷ R^•) ; (b ◁ η_R⁻¹) ; r°_b` is this `inv` with the
structural cells written (`unitEndCompBeta_eq`), so no second `β` is defined (node step 2). -/
def unitEndCompBetaIso : 𝟙 (I ⊗ I) ≅ braid I I :=
  braidUnitBetaIso.symm

/-- The 2-cell `β : 𝟙 (I ⊗ I) ⇒ b_{I,I}` of the node (its (i)): `braidUnitBetaIso.inv`. -/
abbrev unitEndCompBeta : 𝟙 (I ⊗ I) ⟶ braid I I :=
  unitEndCompBetaIso.hom

@[simp] theorem unitEndCompBetaIso_hom : (unitEndCompBetaIso (B := B)).hom = braidUnitBetaIso.inv := rfl

@[simp] theorem unitEndCompBetaIso_inv : (unitEndCompBetaIso (B := B)).inv = braidUnitBeta := rfl

/-- The node's formula for `β` (its (i)), with the structural cells the node suppresses written out:
`β = r°⁻¹_𝕌 ; (𝕌 ◁ η_R) ; a°⁻¹ ; ((l°_R ; υ⁻¹ ; u_I⁻¹) ▷ R^•) ; a° ; (b ◁ η_R⁻¹) ; r°_b`, i.e.
`η_R ; ((u_I ; υ)⁻¹ ▷ R^•) ; (b ◁ η_R⁻¹) ; r°_b` (the node writes `θ⁻¹ = (u_I ; υ)⁻¹` for the factor
`l°_R ; υ⁻¹ ; u_I⁻¹ : 𝕌 ⊙ R ⇒ b ⊙ R`). Holds by definition of `rightCancel` (`Cattrace.Bicategory.EquivalenceCancel`)
and of `braidUnitBetaIso`, `braidUnitThetaIso` (`BraidingUnit`). -/
theorem unitEndCompBeta_eq :
    unitEndCompBeta (B := B) =
      (ρ_ (𝟙 (I ⊗ I))).inv ≫
        𝟙 (I ⊗ I) ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I).hom ≫
        (α_ (𝟙 (I ⊗ I)) (runit I) (runitInv I)).inv ≫
        (((λ_ (runit I)).hom ≫ unitorsAgreeInv) ≫ (braidUnitUIso I).inv) ▷ runitInv I ≫
        (α_ (braid I I) (runit I) (runitInv I)).hom ≫
        braid I I ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I).inv ≫
        (ρ_ (braid I I)).hom :=
  rfl

/-- `β ▷ R_I = θ_I⁻¹` as 2-cells `𝕌 ⊙ R_I ⇒ b_{I,I} ⊙ R_I`, where `θ_I = u_I ; υ ; l°⁻¹_{R_I} = braidUnitThetaIso`
(node step 2, last sentence: `β_I ▷ R_I = θ_I` and `β = β_I⁻¹`).

**Proof.** `β = braidUnitBetaIso.inv = rightCancel η_R θ_I⁻¹`, the right cancellation of `θ_I⁻¹` along the
adjoint equivalence 1-cell `R_I` with unit `η_R` (`braidUnitBetaIso`, `Bicategory.rightCancelIso`), and
whiskering a right cancellation with `R_I` gives back the 2-cell: `rightCancel η θ ▷ e = θ` for every
`θ : g ⊙ e ⇒ h ⊙ e` (`Bicategory.whiskerRight_rightCancel`, DAG node `lem_whisker_cancel_equivalence_section`
(a)), given the left triangle identity of `(R_I, R^•_I, η_R, ε_R)` (`mathlib_bicategory_equivalence`,
`Bicategory.Equivalence.left_triangle_hom` of the component adjoint equivalence `(runitEquiv B).app I`). ∎ -/
theorem unitEndCompBeta_whiskerRight_runit :
    unitEndCompBeta (B := B) ▷ runit I = braidUnitThetaIso.inv :=
  Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I)
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) I)
    ((runitEquiv B).app I).left_triangle_hom braidUnitThetaIso.inv

/-- The defining property of `β` (node step 2): `(β ▷ R_I) ; u_I ; υ = l°_{R_I}` as 2-cells
`𝟙 (I ⊗ I) ⊙ R_I ⇒ R_I`; `β` is the unique 2-cell `𝕌 ⇒ b` with this property (uniqueness: `− ▷ R_I` is
faithful, `R_I` being an equivalence; not stated here).

**Proof** (node step 2). Put `θ := u_I ; υ : b ⊙ R ⇒ R` (invertible), so `β = η_R ; (θ⁻¹ ▷ R^•) ; (b ◁ η_R⁻¹) ; r°_b`
(`unitEndCompBeta_eq`). The left triangle identity of the adjoint equivalence `(R, R^•, η_R, ε_R)`
(`mathlib_bicategory_equivalence`; Mathlib `Bicategory.Adjunction.left_triangle`:
`(η_R ▷ R) ; (R ◁ ε_R) = l°_R ; r°⁻¹_R`) gives `(η_R⁻¹ ▷ R) ; l°_R = (R ◁ ε_R) ; r°_R` on `R ⊙ R^• ⊙ R`. Hence, on
`b ⊙ R ⊙ R^• ⊙ R`: `(b ◁ η_R⁻¹ ▷ R) ; (r°_b ▷ R) ; θ = (b ◁ [(η_R⁻¹ ▷ R) ; l°_R]) ; θ` (the triangle axiom of `B`,
`r°_b ▷ R = b ◁ l°_R` up to the associator, `mathlib_bicategory_coherence`) `= (b ◁ [(R ◁ ε_R) ; r°_R]) ; θ =
((b ⊙ R) ◁ ε_R) ; r°_{b⊙R} ; θ = ((b ⊙ R) ◁ ε_R) ; (θ ▷ U) ; r°_R` (naturality of `r°` at `θ`)
`= (θ ▷ (R^• ⊙ R)) ; (R ◁ ε_R) ; r°_R` (interchange law, `mathlib_whisker_exchange`: `θ` on `b ⊙ R` and `ε_R`
on `R^• ⊙ R`) `= (θ ▷ (R^• ⊙ R)) ; (η_R⁻¹ ▷ R) ; l°_R`. Therefore `(β ▷ R) ; θ = (η_R ▷ R) ; (θ⁻¹ ▷ (R^• ⊙ R)) ;
(θ ▷ (R^• ⊙ R)) ; (η_R⁻¹ ▷ R) ; l°_R = l°_R`. Equivalently: `β_I ▷ R_I = θ_I = u_I ; υ ; l°⁻¹_{R_I}` by the
identity `(θ / e) ▷ e = θ` of right cancellation (DAG node `lem_whisker_cancel_equivalence_section` (a)), and
`β = β_I⁻¹`. ∎

In Lean the last sentence is the proof: `unitEndCompBeta_whiskerRight_runit` gives `β ▷ R_I = θ_I⁻¹ =
l°_{R_I} ; υ⁻¹ ; u_I⁻¹`, and `u_I⁻¹ ; u_I`, `υ⁻¹ ; υ` cancel (`Iso.inv_hom_id`, `unitorsAgreeInv_comp`). -/
theorem unitEndCompBeta_runit :
    unitEndCompBeta ▷ runit I ≫ braidUnitU I ≫ unitorsAgree = (λ_ (runit I)).hom := by
  rw [unitEndCompBeta_whiskerRight_runit]
  simp [braidUnitThetaIso]

/-- (β-R) of node step 2: `(β ▷ R_I) ; u_I = l°_{R_I} ; υ⁻¹`. Proof: compose `unitEndCompBeta_runit` with `υ⁻¹`
(`unitorsAgree_comp_inv`). -/
theorem unitEndCompBeta_runit' :
    unitEndCompBeta ▷ runit I ≫ braidUnitU I = (λ_ (runit I)).hom ≫ unitorsAgreeInv := by
  rw [← unitEndCompBeta_runit, Category.assoc, Category.assoc, unitorsAgree_comp_inv, Category.comp_id]

/-- (β-L) of node step 2: `(β ▷ L_I) ; ζ_I = l°_{L_I} ; υ` as 2-cells `𝟙 (I ⊗ I) ⊙ L_I ⇒ R_I`: one and the same
`β` trivializes `b_{I,I}` against both unit 2-cells.

**Proof** (node step 2). By `lem_braiding_unit_2cells_agree` ((D3), `braidUnitZeta_agree`:
`u_I ; υ = (b ◁ υ⁻¹) ; ζ_I`), the defining property reads `(β ▷ R) ; (b ◁ υ⁻¹) ; ζ_I = l°_R`; by the interchange
law (`whisker_exchange`: `β` on `𝕌 ⇒ b` and `υ⁻¹` on `R ⇒ L` act on different factors of `𝕌 ⊙ R`),
`(β ▷ R) ; (b ◁ υ⁻¹) = (𝕌 ◁ υ⁻¹) ; (β ▷ L)`, so `(𝕌 ◁ υ⁻¹) ; (β ▷ L) ; ζ_I = l°_R`; composing with `𝕌 ◁ υ` on
the left and using the naturality of `l°` at `υ` (`leftUnitor_naturality`: `(𝕌 ◁ υ) ; l°_R = l°_L ; υ`)
gives `(β ▷ L) ; ζ_I = l°_L ; υ`. ∎ -/
theorem unitEndCompBeta_lunit :
    unitEndCompBeta ▷ lunit I ≫ braidUnitZeta I = (λ_ (lunit I)).hom ≫ unitorsAgree := by
  have h := unitEndCompBeta_runit (B := B)
  rw [braidUnitZeta_agree_weak, ← Category.assoc, ← Bicategory.whisker_exchange, Category.assoc] at h
  have h2 : 𝟙 (I ⊗ I) ◁ unitorsAgree ≫ 𝟙 (I ⊗ I) ◁ unitorsAgreeInv ≫
      (unitEndCompBeta ▷ lunit I ≫ braidUnitZeta I) =
      𝟙 (I ⊗ I) ◁ unitorsAgree ≫ (λ_ (runit I)).hom := by
    rw [h]
  rw [← Category.assoc, ← Bicategory.whiskerLeft_comp, unitorsAgree_comp_inv,
    Bicategory.whiskerLeft_id, Category.id_comp, Bicategory.leftUnitor_naturality] at h2
  exact h2

/-- (β-R) solved for `β⁻¹ = β_I` (`unitEndCompBetaIso.inv = braidUnitBeta`): `(β_I ▷ R_I) ; l°_{R_I} = u_I ; υ` as
2-cells `b_{I,I} ⊙ R_I ⇒ R_I` (the form in which node steps 7 and 8 use (β-R): `(β⁻¹ ▷ R) ; l°_R = u_I ; υ`).
Proof: by `unitEndCompBeta_runit`, `l°_R = (β ▷ R) ; u_I ; υ`; compose with `β⁻¹ ▷ R` on the left and cancel
`(β⁻¹ ; β) ▷ R = 𝟙` (`comp_whiskerRight`, `Iso.inv_hom_id`, `id_whiskerRight`). -/
theorem unitEndCompBetaInv_runit :
    unitEndCompBetaIso.inv ▷ runit I ≫ (λ_ (runit I)).hom = braidUnitU I ≫ unitorsAgree := by
  rw [← unitEndCompBeta_runit, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- (β-L) solved for `β⁻¹ = β_I`: `(β_I ▷ L_I) ; l°_{L_I} = ζ_I ; υ⁻¹` as 2-cells `b_{I,I} ⊙ L_I ⇒ R_I` (the form
in which node step 8 uses (β-L): `(β⁻¹ ▷ L) ; l°_L = ζ_I ; υ⁻¹`). Proof: by `unitEndCompBeta_lunit`,
`l°_L = (β ▷ L) ; ζ_I ; υ⁻¹` (compose with `υ⁻¹`, `unitorsAgree_comp_inv`); compose with `β⁻¹ ▷ L` on the left
and cancel `(β⁻¹ ; β) ▷ L = 𝟙`. -/
theorem unitEndCompBetaInv_lunit :
    unitEndCompBetaIso.inv ▷ lunit I ≫ (λ_ (lunit I)).hom = braidUnitZeta I ≫ unitorsAgreeInv := by
  have h : (λ_ (lunit I)).hom = unitEndCompBeta ▷ lunit I ≫ braidUnitZeta I ≫ unitorsAgreeInv := by
    rw [← Category.assoc, unitEndCompBeta_lunit, Category.assoc, unitorsAgree_comp_inv, Category.comp_id]
  rw [h, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end Beta

section Tau

/-- The slide `t_{X,Y} : X ⊗ Y ≅ Y ⊗ X` of node step 1, for `X, Y ∈ T`: `r°⁻¹_{X⊗Y} ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ;
(β⁻¹ ▷ (Y ⊗ X)) ; l°_{Y⊗X}` — insert `b_{I,I}` after `X ⊗ Y` by `β`, move `X ⊗ Y` through it by the naturality
2-cell `b_{(X,Y)} = braidNat X Y : (X ⊗ Y) ⊙ b ⇒ b ⊙ (Y ⊗ X)`, remove it by `β⁻¹ = β_I`. -/
def unitEndCompSlideIso (X Y : I ⟶ I) : (X ⊗ₘ Y) ≅ (Y ⊗ₘ X) :=
  (ρ_ (X ⊗ₘ Y)).symm ≪≫ whiskerLeftIso (X ⊗ₘ Y) unitEndCompBetaIso ≪≫ braidNat X Y ≪≫
    whiskerRightIso unitEndCompBetaIso.symm (Y ⊗ₘ X) ≪≫ λ_ (Y ⊗ₘ X)

/-- The 2-cell `t_{X,Y} : X ⊗ Y ⇒ Y ⊗ X`, the `hom` of `unitEndCompSlideIso X Y`. -/
abbrev unitEndCompSlide (X Y : I ⟶ I) : (X ⊗ₘ Y) ⟶ (Y ⊗ₘ X) :=
  (unitEndCompSlideIso X Y).hom

/-- `t_{X,Y}` written out, by definition: `r°⁻¹ ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; l°` with
`β = unitEndCompBetaIso.hom`, `β⁻¹ = unitEndCompBetaIso.inv` (`= braidUnitBeta`). -/
theorem unitEndCompSlide_eq (X Y : I ⟶ I) :
    unitEndCompSlide X Y =
      (ρ_ (X ⊗ₘ Y)).inv ≫ ((X ⊗ₘ Y) ◁ unitEndCompBetaIso.hom ≫ ((braidNat X Y).hom ≫
        (unitEndCompBetaIso.inv ▷ (Y ⊗ₘ X) ≫ (λ_ (Y ⊗ₘ X)).hom))) := rfl

/-- `τ_{X,Y} : φ(X, Y) ≅ φ(Y, X)` of the node (its (ii)): `L^• ◁ t_{X,Y} ▷ R`, the slide inside
`φ(X, Y) = L^•_I ⊙ ((X ⊗ Y) ⊙ R_I)` (`unitEndMulObj`). Invertible, each factor being invertible. -/
def unitEndCompTauIso (X Y : I ⟶ I) : unitEndMulObj X Y ≅ unitEndMulObj Y X :=
  whiskerLeftIso (lunitInv I) (whiskerRightIso (unitEndCompSlideIso X Y) (runit I))

/-- The 2-cell `τ_{X,Y} : φ(X, Y) ⇒ φ(Y, X)`, the `hom` of `unitEndCompTauIso X Y`. -/
abbrev unitEndCompTau (X Y : I ⟶ I) : unitEndMulObj X Y ⟶ unitEndMulObj Y X :=
  (unitEndCompTauIso X Y).hom

theorem unitEndCompTau_eq (X Y : I ⟶ I) :
    unitEndCompTau X Y = lunitInv I ◁ (unitEndCompSlide X Y ▷ runit I) := rfl

end Tau

section C1

/-- (C1), on the tensor factors (node step 3): for 2-cells `Γ : X ⇒ X'`, `Δ : Y ⇒ Y'` of `T`,
`(Γ ⊗ Δ) ; t_{X',Y'} = t_{X,Y} ; (Δ ⊗ Γ)` as 2-cells `X ⊗ Y ⇒ Y' ⊗ X'`.

**Proof** (node step 3). Unfolding `t`: `(Γ ⊗ Δ) ; r°⁻¹ ; ((X' ⊗ Y') ◁ β) ; b_{(X',Y')} ; (β⁻¹ ▷ (Y' ⊗ X')) ; l°
= r°⁻¹ ; ((Γ ⊗ Δ) ▷ 𝕌) ; ((X' ⊗ Y') ◁ β) ; b_{(X',Y')} ; (β⁻¹ ▷ (Y' ⊗ X')) ; l°` (naturality of `r°` at `Γ ⊗ Δ`,
`rightUnitor_naturality`) `= r°⁻¹ ; ((X ⊗ Y) ◁ β) ; ((Γ ⊗ Δ) ▷ b) ; b_{(X',Y')} ; (β⁻¹ ▷ (Y' ⊗ X')) ; l°`
(interchange law, `whisker_exchange`) `= r°⁻¹ ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (b ◁ (Δ ⊗ Γ)) ; (β⁻¹ ▷ (Y' ⊗ X')) ; l°`
(`lem_braiding_naturality_2cell_natural`, `braidNat_natural Γ Δ`: `((Γ ⊗ Δ) ▷ b) ; b_{(X',Y')} = b_{(X,Y)} ;
(b ◁ (Δ ⊗ Γ))`) `= r°⁻¹ ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; (𝕌 ◁ (Δ ⊗ Γ)) ; l°` (interchange law)
`= t_{X,Y} ; (Δ ⊗ Γ)` (naturality of `l°` at `Δ ⊗ Γ`, `leftUnitor_naturality`). ∎

In Lean the structural steps (the naturality of `r°`, `l°` and the associators) are the `bicategory` tactic
(`mathlib_bicategory_coherence`), applied to the `⊗≫`-glued forms; the two interchanges are `whisker_exchange`
and the middle step is `braidNat_natural`. -/
theorem unitEndCompSlide_natural {X X' Y Y' : I ⟶ I} (Γ : X ⟶ X') (Δ : Y ⟶ Y') :
    (tensorFun B).map₂ (Γ ×ₘ Δ) ≫ unitEndCompSlide X' Y' =
      unitEndCompSlide X Y ≫ (tensorFun B).map₂ (Δ ×ₘ Γ) := by
  rw [unitEndCompSlide_eq, unitEndCompSlide_eq]
  calc (tensorFun B).map₂ (Γ ×ₘ Δ) ≫ (ρ_ (X' ⊗ₘ Y')).inv ≫ ((X' ⊗ₘ Y') ◁ unitEndCompBetaIso.hom ≫
        ((braidNat X' Y').hom ≫ (unitEndCompBetaIso.inv ▷ (Y' ⊗ₘ X') ≫ (λ_ (Y' ⊗ₘ X')).hom)))
      = 𝟙 _ ⊗≫ ((tensorFun B).map₂ (Γ ×ₘ Δ) ▷ 𝟙 (I ⊗ I) ≫ (X' ⊗ₘ Y') ◁ unitEndCompBetaIso.hom) ⊗≫
          (braidNat X' Y').hom ⊗≫ unitEndCompBetaIso.inv ▷ (Y' ⊗ₘ X') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (X ⊗ₘ Y) ◁ unitEndCompBetaIso.hom ⊗≫
          ((tensorFun B).map₂ (Γ ×ₘ Δ) ▷ braid I I ≫ (braidNat X' Y').hom) ⊗≫
          unitEndCompBetaIso.inv ▷ (Y' ⊗ₘ X') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (X ⊗ₘ Y) ◁ unitEndCompBetaIso.hom ⊗≫ (braidNat X Y).hom ⊗≫
          (braid I I ◁ (tensorFun B).map₂ (Δ ×ₘ Γ) ≫ unitEndCompBetaIso.inv ▷ (Y' ⊗ₘ X')) ⊗≫ 𝟙 _ := by
        rw [braidNat_natural]; bicategory
    _ = 𝟙 _ ⊗≫ (X ⊗ₘ Y) ◁ unitEndCompBetaIso.hom ⊗≫ (braidNat X Y).hom ⊗≫
          unitEndCompBetaIso.inv ▷ (Y ⊗ₘ X) ⊗≫ 𝟙 (I ⊗ I) ◁ (tensorFun B).map₂ (Δ ×ₘ Γ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by bicategory

/-- (C1), componentwise (node step 3): `φ(Γ, Δ) ; τ_{X',Y'} = τ_{X,Y} ; φ(Δ, Γ)` for 2-cells `Γ : X ⇒ X'`,
`Δ : Y ⇒ Y'` of `T`, with `φ(Γ, Δ) = L^• ◁ ((Γ ⊗ Δ) ▷ R)` and `φ^op(Γ, Δ) = φ(Δ, Γ)`. Proof: both sides are
`L^• ◁ (−) ▷ R` applied to the two sides of `unitEndCompSlide_natural Γ Δ` (functoriality of whiskering,
`whiskerLeft_comp`, `comp_whiskerRight`). -/
theorem unitEndCompTau_natural {X X' Y Y' : I ⟶ I} (Γ : X ⟶ X') (Δ : Y ⟶ Y') :
    unitEndMul.map ((Γ ×ₘ Δ) : (X, Y) ⟶ (X', Y')) ≫ unitEndCompTau X' Y' =
      unitEndCompTau X Y ≫ unitEndMul.map ((Δ ×ₘ Γ) : (Y, X) ⟶ (Y', X')) := by
  show lunitInv I ◁ ((tensorFun B).map₂ (Γ ×ₘ Δ) ▷ runit I) ≫
        lunitInv I ◁ (unitEndCompSlide X' Y' ▷ runit I) =
      lunitInv I ◁ (unitEndCompSlide X Y ▷ runit I) ≫
        lunitInv I ◁ ((tensorFun B).map₂ (Δ ×ₘ Γ) ▷ runit I)
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
    ← Bicategory.comp_whiskerRight, unitEndCompSlide_natural]

end C1

section C2

/-- The composition constraint of the target pseudofunctor `⊗ ∘ swap` of the braiding (`braidTarget`,
`def_braided_monoidal_bicategory` (1)) at the composable 1-cells `(f, g)`, `(f', g')` of `B × B` is that of `⊗` at
the swapped pairs `(g, f)`, `(g', f')`: `(⊗ ∘ swap).mapComp = χ_{(g,f),(g',f')}` (node step 5).

**Proof.** The composite pseudofunctor's constraint is `⊗.map₂ (swap.mapComp (f, g) (f', g')) ≫ ⊗.mapComp
(swap.map (f, g)) (swap.map (f', g'))` (`Pseudofunctor.comp`, `mathlib_pseudofunctor`), `swap` is a strict
pseudofunctor whose `mapComp` is `eqToIso rfl = 𝟙` and whose `map (f, g)` is `(g, f)` (`Bicategory.Prod.swap`,
`mathlib_product_bicategory`), and `⊗.map₂ (𝟙 _) = 𝟙` (`PrelaxFunctor.map₂_id`). ∎ -/
theorem braidTarget_mapComp_inv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (f' : X' ⟶ Z) (g : Y ⟶ Y') (g' : Y' ⟶ Z') :
    ((braidTarget B (tensorFun B)).mapComp (f ×ₘ g) (f' ×ₘ g')).inv =
      ((tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).inv := by
  show ((tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).inv ≫ (tensorFun B).map₂ (𝟙 ((g ×ₘ f) ≫ (g' ×ₘ f'))) = _
  rw [PrelaxFunctor.map₂_id, Category.comp_id]

/-- The composition axiom of the braiding (node step 5, the form (*)): for `X, Y, X', Y' ∈ T`,
`b_{(X⊙X',Y⊙Y')} = (χ_{(X,Y),(X',Y')} ▷ b) ; a° ; ((X ⊗ Y) ◁ b_{(X',Y')}) ; a°⁻¹ ; (b_{(X,Y)} ▷ (Y' ⊗ X')) ; a° ;
(b ◁ χ⁻¹_{(Y,X),(Y',X')})` as 2-cells `((X ⊙ X') ⊗ (Y ⊙ Y')) ⊙ b ⇒ b ⊙ ((Y ⊗ X) ⊙ (Y' ⊗ X'))`: moving `X ⊙ X'` and
`Y ⊙ Y'` together through `b` is moving the two pairs one after the other, up to the tensorators.

**Proof.** `b` is a pseudonatural transformation `⊗ ⇒ ⊗ ∘ swap` (`mathlib_pseudonatural_transformation`), so
Mathlib's `StrongTrans.naturality_comp_hom` at the 1-cells `(X, Y)`, `(X', Y')` of `B × B`, whose composite is
`(X ⊙ X', Y ⊙ Y')` (`mathlib_product_bicategory`), gives this with `(⊗ ∘ swap).mapComp` in place of
`χ_{(Y,X),(Y',X')}`, and `braidTarget_mapComp_inv` identifies the two. ∎ -/
theorem braidNat_comp_hom (X Y X' Y' : I ⟶ I) :
    (braidNat (X ≫ X') (Y ≫ Y')).hom =
      ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).hom ▷ braid I I ≫ (α_ _ _ _).hom ≫
        (X ⊗ₘ Y) ◁ (braidNat X' Y').hom ≫ (α_ _ _ _).inv ≫
        (braidNat X Y).hom ▷ (Y' ⊗ₘ X') ≫ (α_ _ _ _).hom ≫
        braid I I ◁ ((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv := by
  have h := (braidEquiv B).hom.naturality_comp_hom (X ×ₘ Y) (X' ×ₘ Y')
  rw [braidTarget_mapComp_inv] at h
  exact h

/-- Steps [1]-[4] of `φ_2` (`unitEndMulTensor`) for arbitrary 1-cells `M, M' : I ⊗ I → I ⊗ I` in place of
`X ⊗ Y`, `X' ⊗ Y'`: the associators of `B` carrying `(L^• ⊙ (M ⊙ R)) ⊙ (L^• ⊙ (M' ⊙ R))` to
`L^• ⊙ (M ⊙ ((R ⊙ L^•) ⊙ (M' ⊙ R)))`, then `θ = unitEndTheta` on the block `R ⊙ L^•`, the left unitor of `M' ⊙ R`,
and the inverse associator, giving `L^• ⊙ ((M ⊙ M') ⊙ R)`. `φ_2` is this followed by `L^• ◁ (χ⁻¹ ▷ R)`
(`unitEndMulTensor_hom_eq`); node step 4 is that it commutes with 2-cells on the factors `M`, `M'`
(`unitEndMulTensorPre_whiskerRight`, `unitEndMulTensorPre_whiskerLeft`). -/
def unitEndMulTensorPre (M M' : I ⊗ I ⟶ I ⊗ I) :
    (lunitInv I ≫ (M ≫ runit I)) ≫ (lunitInv I ≫ (M' ≫ runit I)) ⟶
      lunitInv I ≫ ((M ≫ M') ≫ runit I) :=
  (α_ (lunitInv I) (M ≫ runit I) (lunitInv I ≫ (M' ≫ runit I))).hom ≫
    lunitInv I ◁ (α_ M (runit I) (lunitInv I ≫ (M' ≫ runit I))).hom ≫
    lunitInv I ◁ (M ◁ (α_ (runit I) (lunitInv I) (M' ≫ runit I)).inv) ≫
    lunitInv I ◁ (M ◁ (unitEndTheta.hom ▷ (M' ≫ runit I))) ≫
    lunitInv I ◁ (M ◁ (λ_ (M' ≫ runit I)).hom) ≫
    lunitInv I ◁ (α_ M M' (runit I)).inv

/-- `φ_{2,(X,Y),(X',Y')} = unitEndMulTensorPre (X ⊗ Y) (X' ⊗ Y') ; (L^• ◁ (χ⁻¹_{(X,Y),(X',Y')} ▷ R))`: steps [1]-[4]
of `unitEndMulTensor`, then step [5]. By definition, up to the associativity of vertical composition. -/
theorem unitEndMulTensor_hom_eq (X Y X' Y' : I ⟶ I) :
    (unitEndMulTensor X Y X' Y').hom =
      unitEndMulTensorPre (X ⊗ₘ Y) (X' ⊗ₘ Y') ≫
        lunitInv I ◁ (((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ▷ runit I) := by
  show (α_ (lunitInv I) ((X ⊗ₘ Y) ≫ runit I) (lunitInv I ≫ ((X' ⊗ₘ Y') ≫ runit I))).hom ≫
    (lunitInv I ◁ (α_ (X ⊗ₘ Y) (runit I) (lunitInv I ≫ ((X' ⊗ₘ Y') ≫ runit I))).hom ≫
    (lunitInv I ◁ ((X ⊗ₘ Y) ◁ (α_ (runit I) (lunitInv I) ((X' ⊗ₘ Y') ≫ runit I)).inv) ≫
    (lunitInv I ◁ ((X ⊗ₘ Y) ◁ (unitEndTheta.hom ▷ ((X' ⊗ₘ Y') ≫ runit I))) ≫
    (lunitInv I ◁ ((X ⊗ₘ Y) ◁ (λ_ ((X' ⊗ₘ Y') ≫ runit I)).hom) ≫
    (lunitInv I ◁ (α_ (X ⊗ₘ Y) (X' ⊗ₘ Y') (runit I)).inv ≫
    lunitInv I ◁ (((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ▷ runit I)))))) = _
  simp only [unitEndMulTensorPre, Category.assoc]

/-- Node step 4, first factor: a 2-cell `σ : M ⇒ N` on the first tensor factor passes through steps [1]-[4] of
`φ_2`: `((L^• ◁ (σ ▷ R)) ▷ (L^• ⊙ (M' ⊙ R))) ; unitEndMulTensorPre N M' = unitEndMulTensorPre M M' ;
(L^• ◁ ((σ ▷ M') ▷ R))`.

**Proof.** `σ` acts on the factor `M` of `L^• ⊙ M ⊙ R ⊙ L^• ⊙ M' ⊙ R` and `θ` on the factors `R ⊙ L^•`: by the
interchange law (`mathlib_whisker_exchange`) they commute, `σ ▷ ((R ⊙ L^•) ⊙ (M' ⊙ R)) ; N ◁ (θ ▷ (M' ⊙ R)) =
M ◁ (θ ▷ (M' ⊙ R)) ; σ ▷ (𝕌 ⊙ (M' ⊙ R))`; the associators and the unitor are coherence cells, moved past `σ`
by their naturality (`mathlib_bicategory_coherence`, the `bicategory` tactic). ∎ -/
theorem unitEndMulTensorPre_whiskerRight {M N : I ⊗ I ⟶ I ⊗ I} (σ : M ⟶ N) (M' : I ⊗ I ⟶ I ⊗ I) :
    (lunitInv I ◁ (σ ▷ runit I)) ▷ (lunitInv I ≫ (M' ≫ runit I)) ≫ unitEndMulTensorPre N M' =
      unitEndMulTensorPre M M' ≫ lunitInv I ◁ ((σ ▷ M') ▷ runit I) := by
  dsimp only [unitEndMulTensorPre]
  calc _ = 𝟙 _ ⊗≫ lunitInv I ◁ (σ ▷ ((runit I ≫ lunitInv I) ≫ (M' ≫ runit I)) ≫
            N ◁ (unitEndTheta.hom ▷ (M' ≫ runit I))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ lunitInv I ◁ (M ◁ (unitEndTheta.hom ▷ (M' ≫ runit I)) ≫
            σ ▷ (𝟙 (I ⊗ I) ≫ (M' ≫ runit I))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- Node step 4, second factor: a 2-cell `σ' : M' ⇒ N'` on the second tensor factor passes through steps [1]-[4]
of `φ_2`: `((L^• ⊙ (M ⊙ R)) ◁ (L^• ◁ (σ' ▷ R))) ; unitEndMulTensorPre M N' = unitEndMulTensorPre M M' ;
(L^• ◁ ((M ◁ σ') ▷ R))`.

**Proof.** As for the first factor: `σ'` acts on `M'` and `θ` on `R ⊙ L^•`, so by the interchange law
`(R ⊙ L^•) ◁ (σ' ▷ R) ; θ ▷ (N' ⊙ R) = θ ▷ (M' ⊙ R) ; 𝕌 ◁ (σ' ▷ R)`, and the rest is coherence. ∎ -/
theorem unitEndMulTensorPre_whiskerLeft (M : I ⊗ I ⟶ I ⊗ I) {M' N' : I ⊗ I ⟶ I ⊗ I} (σ' : M' ⟶ N') :
    (lunitInv I ≫ (M ≫ runit I)) ◁ (lunitInv I ◁ (σ' ▷ runit I)) ≫ unitEndMulTensorPre M N' =
      unitEndMulTensorPre M M' ≫ lunitInv I ◁ ((M ◁ σ') ▷ runit I) := by
  dsimp only [unitEndMulTensorPre]
  calc _ = 𝟙 _ ⊗≫ lunitInv I ◁ (M ◁ ((runit I ≫ lunitInv I) ◁ (σ' ▷ runit I) ≫
            unitEndTheta.hom ▷ (N' ≫ runit I))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ lunitInv I ◁ (M ◁ (unitEndTheta.hom ▷ (M' ≫ runit I) ≫
            𝟙 (I ⊗ I) ◁ (σ' ▷ runit I))) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The node's (I2) (steps 5-6): `(t_{X,Y} ▷ (X' ⊗ Y')) ; ((Y ⊗ X) ◁ t_{X',Y'}) ; χ⁻¹_{(Y,X),(Y',X')} =
χ⁻¹_{(X,Y),(X',Y')} ; t_{X⊙X',Y⊙Y'}` in `B(I ⊗ I, I ⊗ I)`.

**Proof** (node step 6). Both sides equal `Ω ; χ⁻¹_{(Y,X),(Y',X')}` with
`Ω := r°⁻¹_W ; (W ◁ β) ; ((X ⊗ Y) ◁ b_{(X',Y')}) ; (b_{(X,Y)} ▷ (Y' ⊗ X')) ; (β⁻¹ ▷ W') ; l°_{W'}` (associators
suppressed), `W := (X ⊗ Y) ⊙ (X' ⊗ Y')`, `W' := (Y ⊗ X) ⊙ (Y' ⊗ X')`. *Left side* (`hL`): by the interchange law
`(t_{X,Y} ▷ (X' ⊗ Y')) ; ((Y ⊗ X) ◁ t_{X',Y'}) = ((X ⊗ Y) ◁ t_{X',Y'}) ; (t_{X,Y} ▷ (Y' ⊗ X'))`; unfolding both
slides, the `β⁻¹` ending `t_{X',Y'}` and the `β` starting `t_{X,Y}` meet on the same slot (after the coherence
cells), `(X ⊗ Y) ◁ (β⁻¹ ; β) ▷ (Y' ⊗ X') = 𝟙`, and what remains is `Ω`: the `b` inserted by `t_{X,Y}` is the `b`
already present. *Right side* (`hR`): unfold `t_{X⊙X',Y⊙Y'}` and substitute the composition axiom (*)
(`braidNat_comp_hom`) for `b_{(X⊙X',Y⊙Y')}`; by the interchange law `(((X ⊙ X') ⊗ (Y ⊙ Y')) ◁ β) ; (χ ▷ b) =
(χ ▷ 𝕌) ; (W ◁ β)` and `(b ◁ χ⁻¹) ; (β⁻¹ ▷ ((Y ⊙ Y') ⊗ (X ⊙ X'))) = (β⁻¹ ▷ W') ; (𝕌 ◁ χ⁻¹)`, then `χ⁻¹ ; χ = 𝟙`
after the naturality of `r°`, and the naturality of `l°` moves the last `χ⁻¹` out; what remains is `Ω`. The
coherence cells are handled by the `bicategory` tactic throughout. ∎ -/
theorem unitEndCompSlide_tensor (X Y X' Y' : I ⟶ I) :
    (unitEndCompSlide X Y ▷ (X' ⊗ₘ Y') ≫ (Y ⊗ₘ X) ◁ unitEndCompSlide X' Y') ≫
        ((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv =
      ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ≫ unitEndCompSlide (X ≫ X') (Y ≫ Y') := by
  have hL : unitEndCompSlide X Y ▷ (X' ⊗ₘ Y') ≫ (Y ⊗ₘ X) ◁ unitEndCompSlide X' Y' =
      𝟙 _ ⊗≫ ((X ⊗ₘ Y) ≫ (X' ⊗ₘ Y')) ◁ unitEndCompBetaIso.hom ⊗≫ (X ⊗ₘ Y) ◁ (braidNat X' Y').hom ⊗≫
        (braidNat X Y).hom ▷ (Y' ⊗ₘ X') ⊗≫ unitEndCompBetaIso.inv ▷ ((Y ⊗ₘ X) ≫ (Y' ⊗ₘ X')) ⊗≫ 𝟙 _ := by
    rw [← whisker_exchange, unitEndCompSlide_eq, unitEndCompSlide_eq]
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ₘ Y) ≫ (X' ⊗ₘ Y')) ◁ unitEndCompBetaIso.hom ⊗≫ (X ⊗ₘ Y) ◁ (braidNat X' Y').hom ⊗≫
            ((X ⊗ₘ Y) ◁ (unitEndCompBetaIso.inv ≫ unitEndCompBetaIso.hom)) ▷ (Y' ⊗ₘ X') ⊗≫
            (braidNat X Y).hom ▷ (Y' ⊗ₘ X') ⊗≫ unitEndCompBetaIso.inv ▷ ((Y ⊗ₘ X) ≫ (Y' ⊗ₘ X')) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]; bicategory
  have hR : ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ≫ unitEndCompSlide (X ≫ X') (Y ≫ Y') =
      (𝟙 _ ⊗≫ ((X ⊗ₘ Y) ≫ (X' ⊗ₘ Y')) ◁ unitEndCompBetaIso.hom ⊗≫ (X ⊗ₘ Y) ◁ (braidNat X' Y').hom ⊗≫
        (braidNat X Y).hom ▷ (Y' ⊗ₘ X') ⊗≫ unitEndCompBetaIso.inv ▷ ((Y ⊗ₘ X) ≫ (Y' ⊗ₘ X')) ⊗≫ 𝟙 _) ≫
        ((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv := by
    rw [unitEndCompSlide_eq, braidNat_comp_hom]
    calc _ = ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ⊗≫
            (((X ≫ X') ⊗ₘ (Y ≫ Y')) ◁ unitEndCompBetaIso.hom ≫
              ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).hom ▷ braid I I) ⊗≫
            (X ⊗ₘ Y) ◁ (braidNat X' Y').hom ⊗≫ (braidNat X Y).hom ▷ (Y' ⊗ₘ X') ⊗≫
            (braid I I ◁ ((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv ≫
              unitEndCompBetaIso.inv ▷ (tensorFun B).map ((Y ×ₘ X) ≫ (Y' ×ₘ X'))) ⊗≫ 𝟙 _ := by bicategory
      _ = (((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ≫ ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).hom) ⊗≫
            ((X ⊗ₘ Y) ≫ (X' ⊗ₘ Y')) ◁ unitEndCompBetaIso.hom ⊗≫ (X ⊗ₘ Y) ◁ (braidNat X' Y').hom ⊗≫
            (braidNat X Y).hom ▷ (Y' ⊗ₘ X') ⊗≫ unitEndCompBetaIso.inv ▷ ((Y ⊗ₘ X) ≫ (Y' ⊗ₘ X')) ⊗≫
            ((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv := by
          rw [whisker_exchange, whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  rw [hL, hR]

/-- (C2) of the node, written with the bicategory's operations (node steps 4-6): for `X, Y, X', Y' ∈ T`,
`(τ_{X,Y} ⊙ τ_{X',Y'}) ; φ_{2,(Y,X),(Y',X')} = φ_{2,(X,Y),(X',Y')} ; τ_{X⊙X',Y⊙Y'}` as 2-cells
`φ(X, Y) ⊙ φ(X', Y') ⇒ φ(Y ⊙ Y', X ⊙ X')`, where `τ ⊙ τ' = (τ ▷ φ(X', Y')) ; (φ(Y, X) ◁ τ')` is the product of
2-cells of `T` (`tensorHom_def'`) and `φ_2 = unitEndMulTensor`.

**Proof** (node steps 4-6). *Step 4 (reduction to the tensor factors).* Write `W := (X ⊗ Y) ⊙ (X' ⊗ Y')`,
`W' := (Y ⊗ X) ⊙ (Y' ⊗ X')`. In `φ(X, Y) ⊙ φ(X', Y') = L^• ⊙ (X ⊗ Y) ⊙ R ⊙ L^• ⊙ (X' ⊗ Y') ⊙ R` the 2-cell
`τ_{X,Y} ⊙ τ_{X',Y'}` acts on the factors `X ⊗ Y` and `X' ⊗ Y'`, while the first factor `θ` (the node's `ε''`,
`unitEndTheta : R ⊙ L^• ≅ 𝕌`) of `φ_{2,(Y,X),(Y',X')} = φ^op_{2,(X,Y),(X',Y')}` acts on `R ⊙ L^•`; by the
interchange law (`mathlib_whisker_exchange`) `θ` and the unitor are applied first, after which both sides are
`L^• ◁ (−) ▷ R` applied to 2-cells `W ⇒ (Y ⊙ Y') ⊗ (X ⊙ X')`: the left side to
`(t_{X,Y} ▷ (X' ⊗ Y')) ; ((Y ⊗ X) ◁ t_{X',Y'}) ; χ⁻¹_{(Y,X),(Y',X')}`, the right side to
`χ⁻¹_{(X,Y),(X',Y')} ; t_{X⊙X',Y⊙Y'}` (`χ⁻¹ = (tensor.mapComp _ _).inv`, the inverse tensorator). So (C2) follows
from (I2): `(t_{X,Y} ▷ (X' ⊗ Y')) ; ((Y ⊗ X) ◁ t_{X',Y'}) ; χ⁻¹_{(Y,X),(Y',X')} = χ⁻¹_{(X,Y),(X',Y')} ; t_{X⊙X',Y⊙Y'}` in
`B(I ⊗ I, I ⊗ I)`.
*Step 5 (the composition axiom of `b`).* `b` is a pseudonatural transformation `⊗ ⇒ ⊗ ∘ swap`
(`def_braided_monoidal_bicategory` (1); `mathlib_pseudonatural_transformation`), so `StrongTrans.naturality_comp`
at the composable 1-cells `(X, Y)`, `(X', Y')` of `B × B` (with `(X, Y) ≫ (X', Y') = (X ⊙ X', Y ⊙ Y')`,
`⊗.mapComp = χ_{(X,Y),(X',Y')}`, `(⊗ ∘ swap).mapComp = χ_{(Y,X),(Y',X')}` since `swap` is strict) reads, associators
suppressed: (*) `b_{(X⊙X',Y⊙Y')} ; (b ◁ χ_{(Y,X),(Y',X')}) = (χ_{(X,Y),(X',Y')} ▷ b) ; ((X ⊗ Y) ◁ b_{(X',Y')}) ;
(b_{(X,Y)} ▷ (Y' ⊗ X'))`, i.e. `b_{(X⊙X',Y⊙Y')} = (χ ▷ b) ; ((X ⊗ Y) ◁ b_{(X',Y')}) ; (b_{(X,Y)} ▷ (Y' ⊗ X')) ; (b ◁ χ⁻¹)`.
*Step 6 ((I2)).* Right side, unfolding `t_{X⊙X',Y⊙Y'}` and substituting (*):
`χ⁻¹ ; r°⁻¹ ; (((X ⊙ X') ⊗ (Y ⊙ Y')) ◁ β) ; (χ ▷ b) ; ((X ⊗ Y) ◁ b_{(X',Y')}) ; (b_{(X,Y)} ▷ (Y' ⊗ X')) ; (b ◁ χ⁻¹) ;
(β⁻¹ ▷ ((Y ⊙ Y') ⊗ (X ⊙ X'))) ; l°`; by the naturality of `r°` at `χ⁻¹` and the interchange law the first four
factors are `r°⁻¹_W ; (W ◁ β)` and the last three are `(β⁻¹ ▷ W') ; l°_{W'} ; χ⁻¹_{(Y,X),(Y',X')}`, so the right
side is `Ω ; χ⁻¹_{(Y,X),(Y',X')}` with `Ω := r°⁻¹_W ; (W ◁ β) ; ((X ⊗ Y) ◁ b_{(X',Y')}) ; (b_{(X,Y)} ▷ (Y' ⊗ X')) ;
(β⁻¹ ▷ W') ; l°_{W'}`. For the left side: in `(Y ⊗ X) ◁ t_{X',Y'}` the factors `r°⁻¹ ; ((X' ⊗ Y') ◁ β)` and
`b_{(X',Y')}` act on `X' ⊗ Y'` and the slot after it, disjoint from the factors of `t_{X,Y} ▷ (X' ⊗ Y')`, so by the
interchange law `(t_{X,Y} ▷ (X' ⊗ Y')) ; ((Y ⊗ X) ◁ t_{X',Y'}) = r°⁻¹_W ; (W ◁ β) ; ((X ⊗ Y) ◁ b_{(X',Y')}) ;
(t_{X,Y} ▷ (b ⊙ (Y' ⊗ X'))) ; ((Y ⊗ X) ◁ β⁻¹ ▷ (Y' ⊗ X')) ; (unitor)`. Key cancellation:
`(t_{X,Y} ▷ b) ; ((Y ⊗ X) ◁ β⁻¹) ; r°_{Y⊗X} = ((X ⊗ Y) ◁ β⁻¹) ; r°_{X⊗Y} ; t_{X,Y}` (interchange, naturality of
`r°` at `t_{X,Y}`) `= ((X ⊗ Y) ◁ β⁻¹) ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; l°_{Y⊗X}` (unfolding `t_{X,Y}`)
`= b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; l°_{Y⊗X}` (`β⁻¹ ; β = 1`): the `b` inserted by `t_{X,Y}` is the `b` already
present. Whiskering by `▷ (Y' ⊗ X')` and substituting gives the left side `= Ω`, hence (I2), hence (C2). ∎

In Lean: step 4 is `unitEndMulTensor_hom_eq` with `unitEndMulTensorPre_whiskerLeft` and
`unitEndMulTensorPre_whiskerRight` (moving `τ_{X',Y'}` and then `τ_{X,Y}` past steps [1]-[4] of `φ_2`), after
which both sides are `unitEndMulTensorPre ; L^• ◁ (− ▷ R)` applied to the two sides of (I2),
`unitEndCompSlide_tensor` (steps 5-6). -/
theorem unitEndCompTau_tensor (X Y X' Y' : I ⟶ I) :
    (unitEndCompTau X Y ▷ unitEndMulObj X' Y' ≫ unitEndMulObj Y X ◁ unitEndCompTau X' Y') ≫
        (unitEndMulTensor Y X Y' X').hom =
      (unitEndMulTensor X Y X' Y').hom ≫ unitEndCompTau (X ≫ X') (Y ≫ Y') := by
  rw [unitEndMulTensor_hom_eq, unitEndMulTensor_hom_eq]
  calc ((lunitInv I ◁ (unitEndCompSlide X Y ▷ runit I)) ▷ unitEndMulObj X' Y' ≫
          unitEndMulObj Y X ◁ (lunitInv I ◁ (unitEndCompSlide X' Y' ▷ runit I))) ≫
        (unitEndMulTensorPre (Y ⊗ₘ X) (Y' ⊗ₘ X') ≫
          lunitInv I ◁ (((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv ▷ runit I))
      = (lunitInv I ◁ (unitEndCompSlide X Y ▷ runit I)) ▷ unitEndMulObj X' Y' ≫
          (unitEndMulObj Y X ◁ (lunitInv I ◁ (unitEndCompSlide X' Y' ▷ runit I)) ≫
            unitEndMulTensorPre (Y ⊗ₘ X) (Y' ⊗ₘ X')) ≫
          lunitInv I ◁ (((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv ▷ runit I) := by
        simp only [Category.assoc]
    _ = (lunitInv I ◁ (unitEndCompSlide X Y ▷ runit I)) ▷ unitEndMulObj X' Y' ≫
          (unitEndMulTensorPre (Y ⊗ₘ X) (X' ⊗ₘ Y') ≫
            lunitInv I ◁ (((Y ⊗ₘ X) ◁ unitEndCompSlide X' Y') ▷ runit I)) ≫
          lunitInv I ◁ (((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv ▷ runit I) := by
        rw [unitEndMulTensorPre_whiskerLeft]
    _ = ((lunitInv I ◁ (unitEndCompSlide X Y ▷ runit I)) ▷ unitEndMulObj X' Y' ≫
          unitEndMulTensorPre (Y ⊗ₘ X) (X' ⊗ₘ Y')) ≫
          lunitInv I ◁ (((Y ⊗ₘ X) ◁ unitEndCompSlide X' Y') ▷ runit I) ≫
          lunitInv I ◁ (((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv ▷ runit I) := by
        simp only [Category.assoc]
    _ = (unitEndMulTensorPre (X ⊗ₘ Y) (X' ⊗ₘ Y') ≫
          lunitInv I ◁ ((unitEndCompSlide X Y ▷ (X' ⊗ₘ Y')) ▷ runit I)) ≫
          lunitInv I ◁ (((Y ⊗ₘ X) ◁ unitEndCompSlide X' Y') ▷ runit I) ≫
          lunitInv I ◁ (((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv ▷ runit I) := by
        rw [unitEndMulTensorPre_whiskerRight]
    _ = unitEndMulTensorPre (X ⊗ₘ Y) (X' ⊗ₘ Y') ≫
          lunitInv I ◁ (((unitEndCompSlide X Y ▷ (X' ⊗ₘ Y') ≫ (Y ⊗ₘ X) ◁ unitEndCompSlide X' Y') ≫
            ((tensorFun B).mapComp (Y ×ₘ X) (Y' ×ₘ X')).inv) ▷ runit I) := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = unitEndMulTensorPre (X ⊗ₘ Y) (X' ⊗ₘ Y') ≫
          lunitInv I ◁ ((((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).inv ≫
            unitEndCompSlide (X ≫ X') (Y ≫ Y')) ▷ runit I) := by
        rw [unitEndCompSlide_tensor]
    _ = _ := by simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, unitEndCompTau_eq]

end C2

section C3

/-- The identity in `B(I ⊗ I, I)` of node step 7: `(t_{U,X} ▷ R) ; R_X ; (υ⁻¹ ▷ X) = ((U ⊗ X) ◁ υ⁻¹) ; L_X` as
2-cells `(U ⊗ X) ⊙ R ⇒ L ⊙ X`.

**Proof** (node step 7). Unfold `t_{U,X}` (`unitEndCompSlide_eq`). By the interchange law
(`whisker_exchange`) and the naturality of `l°`, `(β⁻¹ ▷ ((X ⊗ U) ⊙ R)) ; (𝕌 ◁ R_X) = (b ◁ R_X) ; (β⁻¹ ▷ (R ⊙ X))`,
so the bracket `((β⁻¹ ▷ (X ⊗ U)) ▷ R) ; (l° ▷ R) ; R_X` equals `(b ◁ R_X) ; (((β⁻¹ ▷ R) ; l°_R) ▷ X)`; by (β-R)
(`unitEndCompBetaInv_runit`) it is `(b ◁ R_X) ; ((u_I ; υ) ▷ X)`, and `υ ; υ⁻¹ = 𝟙`. The modification axiom of
`u` (`braidUnitU_naturality` at `X`, with `compNat_hom`) turns `(b_{(U,X)} ▷ R) ; (b ◁ R_X) ; (u_I ▷ X)` into
`((U ⊗ X) ◁ u_I) ; L_X`, and (β-R) (`unitEndCompBeta_runit'`) turns `(U ⊗ X) ◁ ((β ▷ R) ; u_I)` into
`(U ⊗ X) ◁ (l°_R ; υ⁻¹)`; the triangle axiom of `B` cancels `r°⁻¹_{U⊗X} ▷ R` against `(U ⊗ X) ◁ l°_R`. The
coherence cells are the `bicategory` tactic throughout. ∎ -/
theorem unitEndCompSlide_unit_left (X : I ⟶ I) :
    unitEndCompSlide (𝟙 I) X ▷ runit I ≫ (runitNat X).hom ≫ unitorsAgreeInv ▷ X =
      (𝟙 I ⊗ₘ X) ◁ unitorsAgreeInv ≫ (lunitNat X).hom := by
  rw [unitEndCompSlide_eq]
  calc ((ρ_ (𝟙 I ⊗ₘ X)).inv ≫ ((𝟙 I ⊗ₘ X) ◁ unitEndCompBetaIso.hom ≫ ((braidNat (𝟙 I) X).hom ≫
          (unitEndCompBetaIso.inv ▷ (X ⊗ₘ 𝟙 I) ≫ (λ_ (X ⊗ₘ 𝟙 I)).hom)))) ▷ runit I ≫
        (runitNat X).hom ≫ unitorsAgreeInv ▷ X
      = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ X) ◁ (unitEndCompBetaIso.hom ▷ runit I) ⊗≫ (braidNat (𝟙 I) X).hom ▷ runit I ⊗≫
          (unitEndCompBetaIso.inv ▷ ((X ⊗ₘ 𝟙 I) ≫ runit I) ≫ 𝟙 (I ⊗ I) ◁ (runitNat X).hom) ⊗≫
          (λ_ (runit I ≫ X)).hom ⊗≫ unitorsAgreeInv ▷ X := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ X) ◁ (unitEndCompBetaIso.hom ▷ runit I) ⊗≫ (braidNat (𝟙 I) X).hom ▷ runit I ⊗≫
          braid I I ◁ (runitNat X).hom ⊗≫ (unitEndCompBetaIso.inv ▷ runit I ≫ (λ_ (runit I)).hom) ▷ X ⊗≫
          unitorsAgreeInv ▷ X := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ X) ◁ (unitEndCompBetaIso.hom ▷ runit I) ⊗≫
          ((compNat (braidNat (𝟙 I) X) (runitNat X)).hom ≫ braidUnitU I ▷ X) ⊗≫
          (unitorsAgree ≫ unitorsAgreeInv) ▷ X := by
        rw [unitEndCompBetaInv_runit, compNat_hom]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ X) ◁ (unitEndCompBetaIso.hom ▷ runit I ≫ braidUnitU I) ⊗≫ (lunitNat X).hom := by
        rw [unitorsAgree_comp_inv, id_whiskerRight, ← braidUnitU_naturality]; bicategory
    _ = _ := by rw [unitEndCompBeta_runit']; bicategory

/-- The identity in `B(I ⊗ I, I)` of node step 8: `(t_{X,U} ▷ R) ; ((U ⊗ X) ◁ υ⁻¹) ; L_X = R_X ; (υ⁻¹ ▷ X)` as
2-cells `(X ⊗ U) ⊙ R ⇒ L ⊙ X`.

**Proof** (node step 8). By the interchange law `(t_{X,U} ▷ R) ; ((U ⊗ X) ◁ υ⁻¹) = ((X ⊗ U) ◁ υ⁻¹) ; (t_{X,U} ▷ L)`.
Unfold `t_{X,U}` (`unitEndCompSlide_eq`); as in step 7 the bracket `((β⁻¹ ▷ (U ⊗ X)) ▷ L) ; (l° ▷ L) ; L_X`
equals `(b ◁ L_X) ; (((β⁻¹ ▷ L) ; l°_L) ▷ X)` (interchange, naturality of `l°`), which by (β-L)
(`unitEndCompBetaInv_lunit`) is `(b ◁ L_X) ; (ζ_I ▷ X) ; (υ⁻¹ ▷ X)`. The modification axiom (D1) of `ζ`
(`braidUnitZeta_naturality` at `X`, with `compNat_hom`) turns `(b_{(X,U)} ▷ L) ; (b ◁ L_X) ; (ζ_I ▷ X)` into
`((X ⊗ U) ◁ ζ_I) ; R_X`, and (β-L) (`unitEndCompBeta_lunit`) turns `(X ⊗ U) ◁ ((β ▷ L) ; ζ_I)` into
`(X ⊗ U) ◁ (l°_L ; υ)`; the triangle axiom cancels `r°⁻¹_{X⊗U} ▷ L` against `(X ⊗ U) ◁ l°_L`, and
`(X ⊗ U) ◁ (υ⁻¹ ; υ) = 𝟙`. ∎ -/
theorem unitEndCompSlide_unit_right (X : I ⟶ I) :
    unitEndCompSlide X (𝟙 I) ▷ runit I ≫ (𝟙 I ⊗ₘ X) ◁ unitorsAgreeInv ≫ (lunitNat X).hom =
      (runitNat X).hom ≫ unitorsAgreeInv ▷ X := by
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, unitEndCompSlide_eq]
  calc (X ⊗ₘ 𝟙 I) ◁ unitorsAgreeInv ≫
        (((ρ_ (X ⊗ₘ 𝟙 I)).inv ≫ ((X ⊗ₘ 𝟙 I) ◁ unitEndCompBetaIso.hom ≫ ((braidNat X (𝟙 I)).hom ≫
          (unitEndCompBetaIso.inv ▷ (𝟙 I ⊗ₘ X) ≫ (λ_ (𝟙 I ⊗ₘ X)).hom)))) ▷ lunit I ≫ (lunitNat X).hom)
      = (X ⊗ₘ 𝟙 I) ◁ unitorsAgreeInv ⊗≫ (X ⊗ₘ 𝟙 I) ◁ (unitEndCompBetaIso.hom ▷ lunit I) ⊗≫
          (braidNat X (𝟙 I)).hom ▷ lunit I ⊗≫
          (unitEndCompBetaIso.inv ▷ ((𝟙 I ⊗ₘ X) ≫ lunit I) ≫ 𝟙 (I ⊗ I) ◁ (lunitNat X).hom) ⊗≫
          (λ_ (lunit I ≫ X)).hom := by bicategory
    _ = (X ⊗ₘ 𝟙 I) ◁ unitorsAgreeInv ⊗≫ (X ⊗ₘ 𝟙 I) ◁ (unitEndCompBetaIso.hom ▷ lunit I) ⊗≫
          (braidNat X (𝟙 I)).hom ▷ lunit I ⊗≫ braid I I ◁ (lunitNat X).hom ⊗≫
          (unitEndCompBetaIso.inv ▷ lunit I ≫ (λ_ (lunit I)).hom) ▷ X := by
        rw [← whisker_exchange]; bicategory
    _ = (X ⊗ₘ 𝟙 I) ◁ unitorsAgreeInv ⊗≫ (X ⊗ₘ 𝟙 I) ◁ (unitEndCompBetaIso.hom ▷ lunit I) ⊗≫
          ((compNat (braidNat X (𝟙 I)) (lunitNat X)).hom ≫ braidUnitZeta I ▷ X) ⊗≫ unitorsAgreeInv ▷ X := by
        rw [unitEndCompBetaInv_lunit, compNat_hom]; bicategory
    _ = (X ⊗ₘ 𝟙 I) ◁ unitorsAgreeInv ⊗≫ (X ⊗ₘ 𝟙 I) ◁ (unitEndCompBetaIso.hom ▷ lunit I ≫ braidUnitZeta I) ⊗≫
          (runitNat X).hom ⊗≫ unitorsAgreeInv ▷ X := by
        rw [← braidUnitZeta_naturality]; bicategory
    _ = ((X ⊗ₘ 𝟙 I) ◁ unitorsAgreeInv ≫ (X ⊗ₘ 𝟙 I) ◁ unitorsAgree) ⊗≫ (runitNat X).hom ⊗≫
          unitorsAgreeInv ▷ X := by
        rw [unitEndCompBeta_lunit]; bicategory
    _ = _ := by rw [← whiskerLeft_comp, unitorsAgreeInv_comp, whiskerLeft_id]; bicategory

/-- (C3), first equation, with the bicategory's operations (node step 7): `τ_{U,X} ; ρ^φ_X = λ^φ_X` as 2-cells
`φ(U, X) ⇒ X`, with `λ^φ = unitEndMulLambda`, `ρ^φ = unitEndMulRho`.

**Proof** (node step 7). Both sides are `L^• ◁ (−)` composed with the common tail `(ε_L ▷ X) ; l_X`
(`unitEndMulLambda`, `unitEndMulRho` steps [3]-[5]), so it suffices to prove in `B(I ⊗ I, I)`:
`(t_{U,X} ▷ R) ; R_X ; (υ⁻¹ ▷ X) = ((U ⊗ X) ◁ υ⁻¹) ; L_X` as 2-cells `(U ⊗ X) ⊙ R ⇒ L ⊙ X`, then whisker with
`L^• ◁ (−)` and compose with the tail (functoriality of whiskering; the whiskering by `L^•` need not be
faithful, which is why the identity is proved before whiskering). The modification axiom of `u`
(`lem_braiding_unit` (1), `braidUnitU_naturality` at `f = X : I → I`) reads
`((U ⊗ X) ◁ u_I) ; L_X = (b_{(U,X)} ▷ R) ; (b ◁ R_X) ; (u_I ▷ X)` as 2-cells `(U ⊗ X) ⊙ b ⊙ R ⇒ L ⊙ X`
(`compNat (braidNat (𝟙 I) X) (runitNat X)` is `(b_{(U,X)} ▷ R) ; (b ◁ R_X)` with associators). Now
`(t_{U,X} ▷ R) ; R_X ; (υ⁻¹ ▷ X) = (r°⁻¹ ▷ R) ; (((U ⊗ X) ◁ β) ▷ R) ; (b_{(U,X)} ▷ R) ; [((β⁻¹ ▷ (X ⊗ U)) ▷ R) ;
(l° ▷ R) ; R_X] ; (υ⁻¹ ▷ X)`, and the bracket equals `(b ◁ R_X) ; ((β⁻¹ ▷ R) ▷ X) ; (l°_R ▷ X)`: by the naturality
of `l°` at `R_X` and the coherence of the unitors, `((β⁻¹ ▷ (X ⊗ U)) ▷ R) ; (l° ▷ R) ; R_X = (β⁻¹ ▷ ((X ⊗ U) ⊙ R)) ;
(𝕌 ◁ R_X) ; l°_{R⊙X}`, and by the interchange law this is `(b ◁ R_X) ; (β⁻¹ ▷ (R ⊙ X)) ; l°_{R⊙X} = (b ◁ R_X) ;
((β⁻¹ ▷ R) ▷ X) ; (l°_R ▷ X)`. By (β-R) (`unitEndCompBeta_runit'`, inverted: `(β⁻¹ ▷ R) ; l°_R = u_I ; υ`), the
bracket is `(b ◁ R_X) ; (u_I ▷ X) ; (υ ▷ X)`, and the left side becomes `(r°⁻¹ ▷ R) ; (((U ⊗ X) ◁ β) ▷ R) ;
(b_{(U,X)} ▷ R) ; (b ◁ R_X) ; (u_I ▷ X) ; (υ ▷ X) ; (υ⁻¹ ▷ X) = (r°⁻¹ ▷ R) ; (((U ⊗ X) ◁ β) ▷ R) ; ((U ⊗ X) ◁ u_I) ;
L_X` (by the modification axiom) `= (r°⁻¹_{U⊗X} ▷ R) ; ((U ⊗ X) ◁ [(β ▷ R) ; u_I]) ; L_X = (r°⁻¹_{U⊗X} ▷ R) ;
((U ⊗ X) ◁ l°_R) ; ((U ⊗ X) ◁ υ⁻¹) ; L_X` (by (β-R)) `= ((U ⊗ X) ◁ υ⁻¹) ; L_X`, since
`(r°⁻¹_{U⊗X} ▷ R) ; ((U ⊗ X) ◁ l°_R) = 1` by the triangle axiom of `B` (`mathlib_bicategory_coherence`). ∎

In Lean the identity in `B(I ⊗ I, I)` is `unitEndCompSlide_unit_left`; here it is whiskered with `L^• ◁ (−)`
and composed with the common tail `a°⁻¹ ; (ε_L ▷ X) ; l_X` (`whiskerLeft_comp`, `Category.assoc`). -/
theorem unitEndCompTau_lambda (X : I ⟶ I) :
    unitEndCompTau (𝟙 I) X ≫ (unitEndMulRho X).hom = (unitEndMulLambda X).hom := by
  calc unitEndCompTau (𝟙 I) X ≫ (unitEndMulRho X).hom
      = lunitInv I ◁ (unitEndCompSlide (𝟙 I) X ▷ runit I ≫ (runitNat X).hom ≫ unitorsAgreeInv ▷ X) ≫
          ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)) := by
        show lunitInv I ◁ (unitEndCompSlide (𝟙 I) X ▷ runit I) ≫ (lunitInv I ◁ (runitNat X).hom ≫
          (lunitInv I ◁ (unitorsAgreeInv ▷ X) ≫ ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)))) = _
        rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
    _ = lunitInv I ◁ ((𝟙 I ⊗ₘ X) ◁ unitorsAgreeInv ≫ (lunitNat X).hom) ≫
          ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)) := by
        rw [unitEndCompSlide_unit_left]
    _ = (unitEndMulLambda X).hom := by
        show _ = lunitInv I ◁ ((𝟙 I ⊗ₘ X) ◁ unitorsAgreeInv) ≫ (lunitInv I ◁ (lunitNat X).hom ≫
          ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)))
        rw [whiskerLeft_comp, Category.assoc]

/-- (C3), second equation, with the bicategory's operations (node step 8): `τ_{X,U} ; λ^φ_X = ρ^φ_X` as
2-cells `φ(X, U) ⇒ X`.

**Proof** (node step 8). As in step 7 it suffices to prove `(t_{X,U} ▷ R) ; ((U ⊗ X) ◁ υ⁻¹) ; L_X = R_X ; (υ⁻¹ ▷ X)`
as 2-cells `(X ⊗ U) ⊙ R ⇒ L ⊙ X`. The modification axiom (D1) of `ζ` (`lem_braiding_unit_modifications`,
`braidUnitZeta_naturality` at `f = X : I → I`) reads `((X ⊗ U) ◁ ζ_I) ; R_X = (b_{(X,U)} ▷ L) ; (b ◁ L_X) ; (ζ_I ▷ X)`
as 2-cells `(X ⊗ U) ⊙ b ⊙ L ⇒ R ⊙ X` (`compNat (braidNat X (𝟙 I)) (lunitNat X)`). By the interchange law
(`t_{X,U}` acts on `X ⊗ U`, `υ⁻¹` on `R`), `(t_{X,U} ▷ R) ; ((U ⊗ X) ◁ υ⁻¹) = ((X ⊗ U) ◁ υ⁻¹) ; (t_{X,U} ▷ L)`, so the
left side is `((X ⊗ U) ◁ υ⁻¹) ; (r°⁻¹ ▷ L) ; (((X ⊗ U) ◁ β) ▷ L) ; (b_{(X,U)} ▷ L) ; [((β⁻¹ ▷ (U ⊗ X)) ▷ L) ; (l° ▷ L) ;
L_X]`. As in step 7 the bracket equals `(b ◁ L_X) ; ((β⁻¹ ▷ L) ▷ X) ; (l°_L ▷ X)`, and by (β-L)
(`unitEndCompBeta_lunit`, inverted: `(β⁻¹ ▷ L) ; l°_L = ζ_I ; υ⁻¹`) it is `(b ◁ L_X) ; (ζ_I ▷ X) ; (υ⁻¹ ▷ X)`. Hence the
left side is `((X ⊗ U) ◁ υ⁻¹) ; (r°⁻¹ ▷ L) ; (((X ⊗ U) ◁ β) ▷ L) ; [(b_{(X,U)} ▷ L) ; (b ◁ L_X) ; (ζ_I ▷ X)] ; (υ⁻¹ ▷ X)
= ((X ⊗ U) ◁ υ⁻¹) ; (r°⁻¹ ▷ L) ; (((X ⊗ U) ◁ β) ▷ L) ; ((X ⊗ U) ◁ ζ_I) ; R_X ; (υ⁻¹ ▷ X)` (by (D1))
`= ((X ⊗ U) ◁ υ⁻¹) ; (r°⁻¹_{X⊗U} ▷ L) ; ((X ⊗ U) ◁ [(β ▷ L) ; ζ_I]) ; R_X ; (υ⁻¹ ▷ X) = ((X ⊗ U) ◁ υ⁻¹) ;
(r°⁻¹_{X⊗U} ▷ L) ; ((X ⊗ U) ◁ l°_L) ; ((X ⊗ U) ◁ υ) ; R_X ; (υ⁻¹ ▷ X)` (by (β-L)) `= ((X ⊗ U) ◁ υ⁻¹) ; ((X ⊗ U) ◁ υ) ;
R_X ; (υ⁻¹ ▷ X)` (triangle axiom of `B`) `= R_X ; (υ⁻¹ ▷ X)`. ∎

In Lean the identity in `B(I ⊗ I, I)` is `unitEndCompSlide_unit_right`, whiskered with `L^• ◁ (−)` and composed
with the common tail `a°⁻¹ ; (ε_L ▷ X) ; l_X`. -/
theorem unitEndCompTau_rho (X : I ⟶ I) :
    unitEndCompTau X (𝟙 I) ≫ (unitEndMulLambda X).hom = (unitEndMulRho X).hom := by
  calc unitEndCompTau X (𝟙 I) ≫ (unitEndMulLambda X).hom
      = lunitInv I ◁ (unitEndCompSlide X (𝟙 I) ▷ runit I ≫ (𝟙 I ⊗ₘ X) ◁ unitorsAgreeInv ≫ (lunitNat X).hom) ≫
          ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)) := by
        show lunitInv I ◁ (unitEndCompSlide X (𝟙 I) ▷ runit I) ≫ (lunitInv I ◁ ((𝟙 I ⊗ₘ X) ◁ unitorsAgreeInv) ≫
          (lunitInv I ◁ (lunitNat X).hom ≫ ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)))) = _
        rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
    _ = lunitInv I ◁ ((runitNat X).hom ≫ unitorsAgreeInv ▷ X) ≫
          ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)) := by
        rw [unitEndCompSlide_unit_right]
    _ = (unitEndMulRho X).hom := by
        show _ = lunitInv I ◁ (runitNat X).hom ≫ (lunitInv I ◁ (unitorsAgreeInv ▷ X) ≫
          ((α_ (lunitInv I) (lunit I) X).inv ≫
          ((Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom ▷ X ≫ (λ_ X).hom)))
        rw [whiskerLeft_comp, Category.assoc]

end C3

section MultiplicationForm

/-! The same statements in the form of `Cattrace.Multiplication` (`unitEndMultiplication`, `m.op`) and of the
hypotheses of `Cattrace.Multiplication.jsBraiding_eq_of_iso`. The scoped monoidal structure of `T = B(I, I)`
(`Cattrace.EndMonoidal.endMonoidalCategory`) is opened only here, since it makes `◁`, `▷`, `λ_`, `ρ_`
ambiguous on 2-cells of `B` (the library's convention, `UnitEndomorphismSymmetric`). -/

open MonoidalCategory Functor.LaxMonoidal
open scoped Cattrace.EndMonoidal

/-- (C1) of the node: `τ : φ ≅ φ^op`, a natural isomorphism of functors `T × T ⥤ T` (`mathlib_nat_iso`), with
components `τ_{X,Y} = unitEndCompTauIso X Y` at `(X, Y)`; here `φ = m.φ` and `φ^op = m.op.φ = swap ⋙ φ` for
`m = unitEndMultiplication` (`Multiplication.op_φ`), so this is the `τ : m.φ ≅ m'.φ` of
`Cattrace.Multiplication.jsBraiding_eq_of_iso` for `m' := m.op`. Naturality: `unitEndCompTau_natural` at
the components `f.1`, `f.2` of a 2-cell `f = (Γ, Δ)` of `T × T`. -/
def unitEndCompTauNatIso :
    (unitEndMultiplication (B := B)).φ ≅ (unitEndMultiplication (B := B)).op.φ :=
  NatIso.ofComponents (fun P => unitEndCompTauIso P.1 P.2)
    (fun f => unitEndCompTau_natural f.1 f.2)

@[simp] theorem unitEndCompTauNatIso_hom_app (P : (I ⟶ I) × (I ⟶ I)) :
    (unitEndCompTauNatIso (B := B)).hom.app P = unitEndCompTau P.1 P.2 := rfl

/-- (C2) of the node in the form of hypothesis (a) of `Cattrace.Multiplication.jsBraiding_eq_of_iso` for
`m = unitEndMultiplication`, `m' = m.op`, `τ = unitEndCompTauNatIso`:
`(τ_P ⊗ₘ τ_Q) ≫ μ m.op.φ P Q = μ m.φ P Q ≫ τ_{P ⊗ Q}` for `P, Q : T × T`. Proof: `τ_P ⊗ₘ τ_Q = (τ_P ▷ _) ≫ (_ ◁ τ_Q)`
(`tensorHom_def'`), `μ m.op.φ P Q = μ m.φ (P.2, P.1) (Q.2, Q.1) = (unitEndMulTensor P.2 P.1 Q.2 Q.1).hom`
(`Multiplication.op_μ`, `unitEndMul_μ`), `μ m.φ P Q = (unitEndMulTensor P.1 P.2 Q.1 Q.2).hom`, and
`P ⊗ Q = (P.1 ≫ Q.1, P.2 ≫ Q.2)`; this is `unitEndCompTau_tensor P.1 P.2 Q.1 Q.2`. -/
theorem unitEndCompTauNatIso_tensor (P Q : (I ⟶ I) × (I ⟶ I)) :
    ((unitEndCompTauNatIso (B := B)).hom.app P ⊗ₘ (unitEndCompTauNatIso (B := B)).hom.app Q) ≫
        μ (unitEndMultiplication (B := B)).op.φ P Q =
      μ (unitEndMultiplication (B := B)).φ P Q ≫
        (unitEndCompTauNatIso (B := B)).hom.app (P ⊗ Q) := by
  obtain ⟨X, Y⟩ := P
  obtain ⟨X', Y'⟩ := Q
  rw [Multiplication.op_μ]
  exact unitEndCompTau_tensor X Y X' Y'

/-- (C3), first equation, in the form of hypothesis (b) of `jsBraiding_eq_of_iso`:
`τ_{(𝟙_ T, A)} ≫ λ^op_A = λ_A` for `m = unitEndMultiplication`, `m' = m.op` (`λ^op = ρ^φ`, `op_lambda_hom_app`;
`m.lambda.hom.app A = (unitEndMulLambda A).hom`, `unitEndLambdaIso_hom_app`): this is `unitEndCompTau_lambda A`. -/
theorem unitEndCompTauNatIso_lambda (A : I ⟶ I) :
    (unitEndCompTauNatIso (B := B)).hom.app (𝟙_ (I ⟶ I), A) ≫
        (unitEndMultiplication (B := B)).op.lambda.hom.app A =
      (unitEndMultiplication (B := B)).lambda.hom.app A := by
  exact unitEndCompTau_lambda A

/-- (C3), second equation, in the form of hypothesis (b) of `jsBraiding_eq_of_iso`:
`τ_{(A, 𝟙_ T)} ≫ ρ^op_A = ρ_A` (`ρ^op = λ^φ`, `op_rho_hom_app`; `unitEndRhoIso_hom_app`): this is
`unitEndCompTau_rho A`. -/
theorem unitEndCompTauNatIso_rho (A : I ⟶ I) :
    (unitEndCompTauNatIso (B := B)).hom.app (A, 𝟙_ (I ⟶ I)) ≫
        (unitEndMultiplication (B := B)).op.rho.hom.app A =
      (unitEndMultiplication (B := B)).rho.hom.app A := by
  exact unitEndCompTau_rho A

/-- Node step 9 applied: by `lem_braiding_of_isomorphic_multiplications` (`Multiplication.jsBraiding_eq_of_iso`)
with `τ = unitEndCompTauNatIso` and the hypotheses (C2), (C3), the Joyal–Street braidings of `φ` and `φ^op`
coincide: `m.jsBraiding X Y = m.op.jsBraiding X Y` for `m = unitEndMultiplication`. This is step 6 of
`lem_unit_endomorphism_symmetric_monoidal`, which `unitEndSymmetry_symmetry` (S) uses. -/
theorem unitEndComp_jsBraiding_eq_op (X Y : I ⟶ I) :
    (unitEndMultiplication (B := B)).jsBraiding X Y =
      (unitEndMultiplication (B := B)).op.jsBraiding X Y :=
  Multiplication.jsBraiding_eq_of_iso _ _ unitEndCompTauNatIso unitEndCompTauNatIso_tensor
    unitEndCompTauNatIso_lambda unitEndCompTauNatIso_rho X Y

end MultiplicationForm

end Cattrace.BraidedMonoidalBicategory
