import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.EquivalenceCancel

/-!
# The two unit 1-cells `L_I, R_I : I ⊗ I → I` of a monoidal bicategory agree

DAG node `lem_unit_equivalences_agree`. Let `B` be a monoidal bicategory (Campbell–Ponto, Definition
6.3, `literature/iterated_traces-src/iterated_traces.tex` lines 961-983, following Stay, *Compact
closed bicategories*, `literature/stay-compact-closed-bicategories/src/ccb.tex`: unitor adjoint
equivalences `l`, `r` pseudonatural in `A`, lines 837-840; 2-unitors `λ`, `μ`, `ρ`, lines 841-875)
with unit 0-cell `I`. The two unit 1-cells `L_I : I ⊗ I → I` and `R_I : I ⊗ I → I` are related by a
chosen invertible 2-cell `υ_I : L_I ⇒ R_I`, the bicategorical analogue of `λ_1 = ρ_1` in a monoidal
category (Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`; Kelly, *On MacLane's conditions for
coherence of natural associativities, commutativities, etc.*, J. Algebra 1 (1964)).

The statement is in neither Stay nor the paper, nor in Gurski, *Loop spaces, and coherence for
monoidal and braided monoidal bicategories* (`literature/gurski-loop-spaces-coherence/`); its human
source is Gurski, *Coherence in three-dimensional category theory* (wanted in `literature/LIST.md`).
The composite follows Kelly's argument, `λ_1 ⊗ 1 = λ_{1⊗1} ∘ α = (1 ⊗ λ_1) ∘ α = ρ_1 ⊗ 1`, then cancel
`− ⊗ 1`, with Stay's `λ_{I,I}` and `μ_{I,I}` as the two triangles, the pseudonaturality 2-cells of `L`
and `R` as the naturality squares, and the cancellation of the equivalence 1-cells `L_I` and `R_{I⊗I}`
(`Cattrace.Bicategory.EquivalenceCancel`, DAG node `lem_whisker_cancel_equivalence`) in place of the
faithfulness of `1 ⊗ −` and `− ⊗ 1`. It uses `λ`, `μ`, the pseudonaturality of `L` (at `L_I`) and of
`R` (at `L_I` and `R_I`), and the equivalence data of `L_I` and `R_{I⊗I}` only: neither `ρ`, nor `π`,
nor the four unit equations, nor the triangle identities.

## Main declarations (namespace `Cattrace.MonoidalBicategory`; `I := unitObj B`)

* `unitorsAgreeStep₁ : (𝟙 I ⊗ₘ lunit I) ≅ lunit (I ⊗ I)` — `θ₁`, the right cancellation of the
  pseudonaturality 2-cell `L_{L_I}` along `L_I` (1-categorical analogue: `1 ⊗ λ_1 = λ_{1⊗1}`).
* `unitorsAgreeStep₂ : (lunit I ⊗ₘ 𝟙 I) ≅ (runit I ⊗ₘ 𝟙 I)` — `θ₂ := λ_{I,I} ; (a_{I,I,I} ◁ θ₁⁻¹) ;
  μ_{I,I}⁻¹` (analogue: `λ_1 ⊗ 1 = ρ_1 ⊗ 1`).
* `unitorsAgreeStep₃ : runit (I ⊗ I) ≫ lunit I ≅ runit (I ⊗ I) ≫ runit I` — `θ₃ := R_{L_I}⁻¹ ;
  (θ₂ ▷ R_I) ; R_{R_I}`.
* `unitorsAgreeIso : lunit I ≅ runit I` — `υ_I`, the left cancellation of `θ₃` along `R_{I⊗I}`;
  `unitorsAgree : lunit I ⟶ runit I` and `unitorsAgreeInv : runit I ⟶ lunit I` are its two
  2-cells, both explicit composites (`unitorsAgree_eq`, `unitorsAgreeInv_eq`); `IsIso unitorsAgree`;
  `exists_isIso_lunit_runit`, the lemma as the node states it.

Every 2-cell here is data and every proof is complete: the cancellations are isomorphisms by
`Cattrace.Bicategory.EquivalenceCancel`, so no `sorry` is needed for the invertibility.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic`: `X ⊗ Y`, `f ⊗ₘ g` for the tensor product of 0-cells and
1-cells; `assoc X Y Z = a_{X,Y,Z}`, `lunit X = L_X`, `runit X = R_X`; `lunitNat f : (𝟙 I ⊗ₘ f) ≫
lunit X' ≅ lunit X ≫ f` and `runitNat f : (f ⊗ₘ 𝟙 I) ≫ runit X' ≅ runit X ≫ f` are the
pseudonaturality 2-cells `L_f`, `R_f` (Mathlib's direction); `leftTwoUnitor X Y : lunit X ⊗ₘ 𝟙 Y ≅
assoc I X Y ≫ lunit (X ⊗ Y)` and `middleTwoUnitor X Y : runit X ⊗ₘ 𝟙 Y ≅ assoc X I Y ≫ (𝟙 X ⊗ₘ lunit Y)`
are `λ_{X,Y}`, `μ_{X,Y}`; `lunitInv X = L^•_X`, `runitInv X = R^•_X` (`Cattrace.Bicategory.Monoidal.Dualizable`)
are the components of the adjoint inverses, and the unit and counit of the component adjoint
equivalences `L_X`, `R_X` are `Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X : 𝟙 (I ⊗ X) ≅ lunit X ≫
lunitInv X` and `counitApp (runitEquiv B) X : runitInv X ≫ runit X ≅ 𝟙 X`. Composition is
diagrammatic (`f ≫ g` is the paper's `f ⊙ g`), `◁`, `▷` are the whiskerings.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `θ₁ : U_I ⊗ L_I ⇒ L_{I⊗I}` (DAG node `lem_unit_equivalences_agree`, step 2): the right
cancellation along the equivalence `L_I : I ⊗ I → I` with adjoint inverse `L^•_I = lunitInv I` and unit
`η^L := unitApp (lunitEquiv B) I : 𝟙 (I ⊗ I) ≅ L_I ≫ L^•_I` (`Cattrace.Bicategory.EquivalenceCancel`,
`rightCancelIso`) of the pseudonaturality 2-cell
`L_{L_I} = lunitNat (lunit I) : (U_I ⊗ L_I) ⊙ L_I ≅ L_{I⊗I} ⊙ L_I` of the left unitor at the 1-cell
`L_I`. Its `hom` is `r⁻¹ ; ((U_I ⊗ L_I) ◁ η^L) ; a°⁻¹ ; (L_{L_I} ▷ L^•_I) ; a° ; (L_{I⊗I} ◁ (η^L)⁻¹) ; r`.
1-categorical analogue: `1 ⊗ λ_1 = λ_{1⊗1}`, from the naturality of `λ` at `λ_1` and the cancellation of
the isomorphism `λ_1`. -/
def unitorsAgreeStep₁ : (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≅ lunit (unitObj B ⊗ unitObj B) :=
  Bicategory.rightCancelIso (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
    (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)) (lunitNat (lunit (unitObj B)))

/-- `θ₂ : L_I ⊗ U_I ⇒ R_I ⊗ U_I` (DAG node `lem_unit_equivalences_agree`, step 3):
`λ_{I,I} ; (a_{I,I,I} ◁ θ₁⁻¹) ; μ_{I,I}⁻¹`, through `a_{I,I,I} ⊙ L_{I⊗I}` and `a_{I,I,I} ⊙ (U_I ⊗ L_I)`,
with `λ_{I,I} = leftTwoUnitor I I` and `μ_{I,I} = middleTwoUnitor I I` (Stay, `ccb.tex` lines 843-862).
1-categorical analogue: `λ_1 ⊗ 1 = λ_{1⊗1} ∘ α = (1 ⊗ λ_1) ∘ α = ρ_1 ⊗ 1`. -/
def unitorsAgreeStep₂ : (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :=
  leftTwoUnitor (unitObj B) (unitObj B) ≪≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) unitorsAgreeStep₁.symm ≪≫
    (middleTwoUnitor (unitObj B) (unitObj B)).symm

/-- `θ₃ : R_{I⊗I} ⊙ L_I ⇒ R_{I⊗I} ⊙ R_I` (DAG node `lem_unit_equivalences_agree`, step 4):
`R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ; R_{R_I}`, through `(L_I ⊗ U_I) ⊙ R_I` and `(R_I ⊗ U_I) ⊙ R_I`, with
`R_{L_I} = runitNat (lunit I)` and `R_{R_I} = runitNat (runit I)` the pseudonaturality 2-cells of the
right unitor at `L_I` and at `R_I`. 1-categorical analogue: the naturality of `ρ` at `λ_1` and `ρ_1`
turns `λ_1 ⊗ 1 = ρ_1 ⊗ 1` into `ρ_{1⊗1} ∘ (λ_1 ⊗ 1) = ρ_{1⊗1} ∘ (ρ_1 ⊗ 1)`. -/
def unitorsAgreeStep₃ :
    runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) :=
  (runitNat (lunit (unitObj B))).symm ≪≫ whiskerRightIso unitorsAgreeStep₂ (runit (unitObj B)) ≪≫
    runitNat (runit (unitObj B))

/-- `υ_I : L_I ≅ R_I`, the invertible 2-cell of DAG node `lem_unit_equivalences_agree` (step 5): the left
cancellation along the equivalence `R_{I⊗I} : (I ⊗ I) ⊗ I → I ⊗ I` with adjoint inverse
`R^•_{I⊗I} = runitInv (I ⊗ I)` and counit `ε^R := counitApp (runitEquiv B) (I ⊗ I) : R^•_{I⊗I} ≫ R_{I⊗I} ≅
𝟙 (I ⊗ I)` (`Cattrace.Bicategory.EquivalenceCancel`, `leftCancelIso`) of
`θ₃ = unitorsAgreeStep₃`. Its `hom` is
`l⁻¹ ; ((ε^R)⁻¹ ▷ L_I) ; a° ; (R^•_{I⊗I} ◁ θ₃) ; a°⁻¹ ; (ε^R ▷ R_I) ; l` (`unitorsAgree_eq`) and its `inv`
the same with `θ₃⁻¹` (`unitorsAgreeInv_eq`); the two inverse laws are `leftCancelIso`'s.

**Proof of the node's claim** (steps 1-5 of the node, Kelly's argument). `λ_{I,I}`, `μ_{I,I}` are
invertible as components of invertible modifications; `L_{L_I}`, `R_{L_I}`, `R_{R_I}` are invertible
pseudonaturality 2-cells; the right cancellation of `L_{L_I}` along `L_I` gives the invertible
`θ₁ : U_I ⊗ L_I ⇒ L_{I⊗I}`; `θ₂ := λ_{I,I} ; (a ◁ θ₁⁻¹) ; μ_{I,I}⁻¹` and `θ₃ := R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ;
R_{R_I}` are composites of invertible 2-cells; the left cancellation of `θ₃` along `R_{I⊗I}` is
invertible, which is `υ_I`. 1-categorical analogue: cancel the isomorphism `ρ_{1⊗1}` from
`ρ_{1⊗1} ∘ (λ_1 ⊗ 1) = ρ_{1⊗1} ∘ (ρ_1 ⊗ 1)` to get `λ_1 = ρ_1`
(Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`). ∎ -/
def unitorsAgreeIso : lunit (unitObj B) ≅ runit (unitObj B) :=
  Bicategory.leftCancelIso (e := runit (unitObj B ⊗ unitObj B)) (e' := runitInv (unitObj B ⊗ unitObj B))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B)) unitorsAgreeStep₃

/-- The 2-cell `υ_I : L_I ⇒ R_I` of DAG node `lem_unit_equivalences_agree`, the `hom` of
`unitorsAgreeIso`; the fixed choice the DAG uses (`lem_braiding_unit`, `def_unit_endomorphism_symmetry`,
`def_shadow_rearrangement_either_side`). -/
def unitorsAgree : lunit (unitObj B) ⟶ runit (unitObj B) :=
  unitorsAgreeIso.hom

/-- The inverse 2-cell `υ_I⁻¹ : R_I ⇒ L_I`, the `inv` of `unitorsAgreeIso` (the `R_I ≅ L_I` of
`def_shadow_rearrangement_either_side`, step (k4)). -/
def unitorsAgreeInv : runit (unitObj B) ⟶ lunit (unitObj B) :=
  unitorsAgreeIso.inv

@[simp] theorem unitorsAgreeIso_hom : (unitorsAgreeIso (B := B)).hom = unitorsAgree := rfl

@[simp] theorem unitorsAgreeIso_inv : (unitorsAgreeIso (B := B)).inv = unitorsAgreeInv := rfl

/-- `υ_I` is invertible (the claim of DAG node `lem_unit_equivalences_agree`), with inverse
`unitorsAgreeInv`. -/
instance unitorsAgree_isIso : IsIso (unitorsAgree (B := B)) :=
  Iso.isIso_hom unitorsAgreeIso

instance unitorsAgreeInv_isIso : IsIso (unitorsAgreeInv (B := B)) :=
  Iso.isIso_inv unitorsAgreeIso

@[simp] theorem unitorsAgree_comp_inv : unitorsAgree (B := B) ≫ unitorsAgreeInv = 𝟙 _ :=
  unitorsAgreeIso.hom_inv_id

@[simp] theorem unitorsAgreeInv_comp : unitorsAgreeInv (B := B) ≫ unitorsAgree = 𝟙 _ :=
  unitorsAgreeIso.inv_hom_id

/-- `υ_I` written out as the node writes it: the left cancellation along `R_{I⊗I}` of
`R_{L_I}⁻¹ ; ((λ_{I,I} ; (a_{I,I,I} ◁ θ₁⁻¹) ; μ_{I,I}⁻¹) ▷ R_I) ; R_{R_I}`, where `θ₁⁻¹` is the right
cancellation along `L_I` of `L_{L_I}⁻¹`. Holds by definition. -/
theorem unitorsAgree_eq :
    unitorsAgree (B := B) =
      Bicategory.leftCancel (e := runit (unitObj B ⊗ unitObj B)) (e' := runitInv (unitObj B ⊗ unitObj B))
        (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B))
        ((runitNat (lunit (unitObj B))).inv ≫
          ((leftTwoUnitor (unitObj B) (unitObj B)).hom ≫
            assoc (unitObj B) (unitObj B) (unitObj B) ◁
              Bicategory.rightCancel (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
                (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))
                (lunitNat (lunit (unitObj B))).inv ≫
            (middleTwoUnitor (unitObj B) (unitObj B)).inv) ▷ runit (unitObj B) ≫
          (runitNat (runit (unitObj B))).hom) :=
  rfl

/-- `υ_I⁻¹` written out: the left cancellation along `R_{I⊗I}` of `θ₃⁻¹` (`unitorsAgreeStep₃.inv`,
spelled out in `unitorsAgreeStep₃_inv`). Holds by definition. -/
theorem unitorsAgreeInv_eq :
    unitorsAgreeInv (B := B) =
      Bicategory.leftCancel (e := runit (unitObj B ⊗ unitObj B)) (e' := runitInv (unitObj B ⊗ unitObj B))
        (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B)) unitorsAgreeStep₃.inv :=
  rfl

/-- `θ₃⁻¹ = (R_{R_I}⁻¹ ; (θ₂⁻¹ ▷ R_I)) ; R_{L_I}`: the inverse of a composite of isomorphisms is the
reversed composite of the inverses, bracketed as `Iso.trans` brackets it. Holds by definition. -/
theorem unitorsAgreeStep₃_inv :
    (unitorsAgreeStep₃ (B := B)).inv =
      ((runitNat (runit (unitObj B))).inv ≫ unitorsAgreeStep₂.inv ▷ runit (unitObj B)) ≫
        (runitNat (lunit (unitObj B))).hom :=
  rfl

/-- `θ₂⁻¹ = (μ_{I,I} ; (a_{I,I,I} ◁ θ₁)) ; λ_{I,I}⁻¹`. Holds by definition. -/
theorem unitorsAgreeStep₂_inv :
    (unitorsAgreeStep₂ (B := B)).inv =
      ((middleTwoUnitor (unitObj B) (unitObj B)).hom ≫
          assoc (unitObj B) (unitObj B) (unitObj B) ◁ unitorsAgreeStep₁.hom) ≫
        (leftTwoUnitor (unitObj B) (unitObj B)).inv :=
  rfl

/-- `θ₁ = L_{L_I} / L_I`, the right cancellation of `L_{L_I}` along `L_I`
(`Cattrace.Bicategory.EquivalenceCancel`, `rightCancel`); `θ₁⁻¹ = L_{L_I}⁻¹ / L_I`. Both hold by
definition. -/
theorem unitorsAgreeStep₁_hom :
    (unitorsAgreeStep₁ (B := B)).hom =
      Bicategory.rightCancel (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
        (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)) (lunitNat (lunit (unitObj B))).hom :=
  rfl

theorem unitorsAgreeStep₁_inv :
    (unitorsAgreeStep₁ (B := B)).inv =
      Bicategory.rightCancel (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
        (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)) (lunitNat (lunit (unitObj B))).inv :=
  rfl

/-- The lemma as DAG node `lem_unit_equivalences_agree` states it: in a monoidal bicategory there is an
invertible 2-cell `L_I ⇒ R_I` between the two unit 1-cells `I ⊗ I → I` (the bicategorical
`λ_1 = ρ_1`, Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`); the witness is `unitorsAgree`. -/
theorem exists_isIso_lunit_runit : ∃ υ : lunit (unitObj B) ⟶ runit (unitObj B), IsIso υ :=
  ⟨unitorsAgree, inferInstance⟩

end Cattrace.MonoidalBicategory
