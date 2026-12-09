import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The braiding with the unit: `b_{I,X} ⊙ R_X ≅ L_X`

DAG node `lem_braiding_unit`. In a braided monoidal bicategory `B` (`Cattrace.BraidedMonoidalBicategory`;
only the data `Cattrace.BraidedMonoidalBicategoryHexStruct` is used), for every 0-cell `X` there is an
invertible 2-cell `u_X : b_{I,X} ⊙ R_X ⇒ L_X` of `B(I ⊗ X, X)`, natural in `X` in the sense that the
family `u` is an invertible modification `(b ∘ (I, 1_B)) ⊙ R ⇛ L` between pseudonatural transformations
`⊗ ∘ (I, 1_B) ⇒ 1_B` (Claim (1)); at `X = I` it yields, with `υ_I : L_I ≅ R_I`
(`Cattrace.MonoidalBicategory.unitorsAgreeIso`, DAG node `lem_unit_equivalences_agree`), an invertible
2-cell `β_I : b_{I,I} ⇒ U_{I⊗I}` (Claim (2a)) and the invertible 2-cells `L^•_I ⊙ b_{I,I} ≅ L^•_I` and
`b_{I,I} ⊙ L_I ≅ L_I` (Claim (2b)) that `def_shadow_rearrangement_either_side` uses.

This is the bicategorical form of Joyal–Street's `c_{1,X} ; ρ_X = λ_X` in a braided monoidal category
(Joyal–Street 1986, Proposition 1; Mathlib `CategoryTheory.braiding_rightUnitor`,
`Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean` lines 277-330, whose proof the construction lifts
cell for cell: `braiding_rightUnitor_aux₁`, `braiding_rightUnitor_aux₂`, `braiding_rightUnitor`). It
is not stated in Stay (`ccb.tex`) or in the paper, nor in Stay's fully weak setting in Gurski's *Loop
spaces* paper (`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex` lines 279-528: no unit
axiom for the braiding; the semistrict unit condition for braided monoidal 2-categories after Crans,
lines 530-546, is recovered from the coherence theorem, Theorem 25 and Corollary 26, lines 1367,
1515, 1572-1580). The composite below is the agent's (DAG node, `proof_source`); by Gurski's
Corollary 26 any two such 2-cells built from constraint cells agree, but no node relies on this.

## Conventions (the node's and those of `Cattrace.Bicategory.Monoidal.Basic`)

Composition is diagrammatic, `f ≫ g` = "`f` then `g`"; `X ⊗ f := 𝟙 X ⊗ₘ f`, `f ⊗ X := f ⊗ₘ 𝟙 X`; the
associators and unitors `a°, l°, r°` of `B` are inserted by `⊗≫`/`≪⊗≫` where the bracketing requires
(the coherence theorem for bicategories), every other cell is written explicitly. Data (all from the
landed modules): `a = assoc`, `a^• = assocInv`, `ε^a = assocCounit` (`a^• ⊙ a ≅ 𝟙`); `L = lunit`,
`L^• = lunitInv`, `L_f = lunitNat f : (I ⊗ f) ⊙ L_{X'} ≅ L_X ⊙ f`, `ε^L = AdjEquiv.counitApp (lunitEquiv B)`;
`R = runit`, `R^• = runitInv`, `R_f = runitNat f`, `η^R = AdjEquiv.unitApp (runitEquiv B)`; `b = braid`,
`b^• = braidInv`, `η^b = braidUnit` (`𝟙 ≅ b ⊙ b^•`), `b_{(f,g)} = braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅
b_{X,Y} ⊙ (g ⊗ f)`; the 2-unitors `μ_{X,Y} = middleTwoUnitor X Y : R_X ⊗ Y ≅ a_{X,I,Y} ⊙ (X ⊗ L_Y)` and
`ρ_{X,Y} = rightTwoUnitor X Y : R_{X⊗Y} ≅ a_{X,Y,I} ⊙ (X ⊗ R_Y)`; the hexagon modification
`S_{X,Y,Z} = hexS X Y Z : a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y} ≅ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)`;
the unit of the whiskered adjoint equivalence `b_{I,X} ⊗ I`, `η^{b⊗I}_X = whiskerRightEquivUnit (braidUnit I X) I`
(the node's `ι⁻¹ ; (η^b ⊗ 1) ; χ^I`); the composition constraint `χ^{I,left}_{f,g} : I ⊗ (f ⊙ g) ≅
(I ⊗ f) ⊙ (I ⊗ g)` of the pseudofunctor `I ⊗ − = tensorLeft I` (`Cattrace.Bicategory.Monoidal.TensorWith`,
DAG node `def_tensor_with_0_cell`); the cancellations `leftCancelIso`, `rightCancelIso` of
`Cattrace.Bicategory.EquivalenceCancel` (DAG node `lem_whisker_cancel_equivalence`); `υ_I =
unitorsAgreeIso`.

## Main declarations (namespace `Cattrace.BraidedMonoidalBicategory`)

* `braidUnitUPhiIso X : (I ⊗ b_{I,X}) ⊙ (I ⊗ R_X) ≅ I ⊗ L_X`, the node's `Φ_X` (1a), the composite
  `Φ1 ≪⊗≫ … ≪⊗≫ Φ11` of the eleven invertible cells of proof steps 2-5, each named in its docstring;
  `braidUnitUPhi X` its `hom`.
* `braidUnitUPsiIso X : L_{I⊗X} ⊙ (b_{I,X} ⊙ R_X) ≅ L_{I⊗X} ⊙ L_X`, the node's `Ψ_X` (1b):
  `L⁻¹_{b ⊙ R} ≪⊗≫ (χ^{I,left} ▷ L_X) ≪⊗≫ (Φ_X ▷ L_X) ≪⊗≫ L_{L_X}`, with `braidUnitUChi X` the constraint
  `χ^{I,left}` of `tensorLeft I` given with its type written through `⊗ₘ`.
* `braidUnitUIso X : b_{I,X} ⊙ R_X ≅ L_X`, the node's `u_X` (1c), the left cancellation of `Ψ_X` along
  the equivalence `L_{I⊗X}`; `braidUnitU X` its `hom`, and `braidUnitU_eq`, its seven-factor formula.
* `braidUnitUPhi_isModif f`, `braidUnitUPsi_isModif f`: the modification axioms of `Φ` and `Ψ` at a 1-cell
  `f : X ⟶ X'`, in the `IsModif` form of `Cattrace.Bicategory.ComponentModification` (DAG node
  `lem_component_modification_calculus`), proved factor by factor from the axioms of the structure
  cells (`Cattrace.Bicategory.Monoidal.ModificationAxioms`, DAG node
  `lem_monoidal_bicategory_modification_axioms`).
* `braidUnitU_naturality`: the modification axiom of Claim (1), stated as the 2-unitor axioms of
  `Cattrace.MonoidalBicategory` are, with the naturality isomorphism `compNat (braidNat (𝟙 I) f)
  (runitNat f)` of the composite transformation `(b ∘ (I, 1_B)) ⊙ R` written out; proved by left
  cancellation from `braidUnitUPsi_isModif` (`IsModif.leftCancel`).
* `braidUnitBetaIso : b_{I,I} ≅ U_{I⊗I}`, the node's `β_I` (2a), the right cancellation of
  `θ_I = u_I ≫ υ_I ≫ l°⁻¹_{R_I}` along `R_I`; `braidUnitBeta` its `hom`, `braidUnitBeta_eq` its
  seven-factor formula.
* `braidUnitLunitInvIso : L^•_I ⊙ b_{I,I} ≅ L^•_I` and `braidUnitLunitIso : b_{I,I} ⊙ L_I ≅ L_I`, the
  2-cells of Claim (2b) ((s1) and (s4) of `def_shadow_rearrangement_either_side`).

## Design

The modification `u : (b ∘ (I, 1_B)) ⊙ R ⇛ L` is given, as every modification of
`Cattrace.Bicategory.Monoidal.Basic` and `Braided` is, by its components `braidUnitU X` together with
its modification axiom written out against the naturality isomorphisms of its source and target
transformations (`braidUnitU_naturality`). It cannot be formed as a term of Mathlib's
`StrongTrans.Modification` or as an isomorphism in `Bicat_ps(B, B)` by `StrongTrans.isoMk`: the source
transformation would be the vertical composite `StrongTrans.vcomp (precomp b.hom (Prod.sectR I B))
(runitEquiv B).hom`, whose factors have endpoints `(sectR I B).comp (braidTarget B tensor)` and
`rightUnitSource B tensor I`, pseudofunctors with the same objects and 1-cells but only
propositionally equal constraint cells (`Pseudofunctor.comp` associates up to `map₂_comp`), so the
composite does not typecheck; this is the same obstruction `Cattrace.Bicategory.Monoidal.Basic`
records for the pentagonator and the 2-unitors (its "Design" section). Invertibility of every cell
is by construction: each is an isomorphism (`Iso`), glued with `≪⊗≫`, and the cancellations are
`leftCancelIso`/`rightCancelIso`. The modification axiom is accordingly proved at one 1-cell at a
time, with the calculus of `Cattrace.Bicategory.ComponentModification`: the axiom `IsModif n n' θ θ'`
at `f` is preserved by whiskering, composition, inverses, the structural cells of `≪⊗≫` and the
cancellation along `L_{I⊗X}`, so `Φ`, `Ψ` and `u` inherit it from the eleven basic cells.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

section Phi

variable (X : B)

/-- `Φ_X : (I ⊗ b_{I,X}) ⊙ (I ⊗ R_X) ≅ I ⊗ L_X` (DAG node `lem_braiding_unit` (1a), proof steps 2-5): the
composite of the eleven invertible 2-cells, with the associators and unitors of `B` inserted by `≪⊗≫`
(`P_k` are the 1-cells `I ⊗ (I ⊗ X) → I ⊗ X` of the node):

* `Φ1 : P0 ⇒ P1` inserts `a^•_{I,X,I} ⊙ a_{I,X,I}` after `I ⊗ b_{I,X}`: `(I ⊗ b_{I,X}) ◁ (ε^a_{I,X,I})⁻¹ ▷ (I ⊗ R_X)`
  (the node's `r°⁻¹` is inserted by `≪⊗≫`);
* `Φ2 : P1 ⇒ P2` inserts `(b_{I,X} ⊗ I) ⊙ (b^•_{I,X} ⊗ I)` after `a^•_{I,X,I}`: `η^{b⊗I}_X =
  whiskerRightEquivUnit (braidUnit I X) I`, whiskered;
* `Φ3 : P2 ⇒ P3` is the hexagon `S⁻¹_{I,I,X} ▷ ((b^•_{I,X} ⊗ I) ⊙ a_{I,X,I} ⊙ (I ⊗ R_X))`, turning
  `(I ⊗ b_{I,X}) ⊙ a^•_{I,X,I} ⊙ (b_{I,X} ⊗ I)` into `Q := a^•_{I,I,X} ⊙ b_{I⊗I,X} ⊙ a^•_{X,I,I}`;
* `Φ4 : P3 ⇒ P4` is `Q ⊙ (b^•_{I,X} ⊗ I) ◁ ρ⁻¹_{I,X}`, turning `a_{I,X,I} ⊙ (I ⊗ R_X)` into `R_{I⊗X}`;
* `Φ5 : P4 ⇒ P5` is `Q ◁ R_{b^•_{I,X}}`, the pseudonaturality of `R` at `b^•_{I,X}`:
  `(b^•_{I,X} ⊗ I) ⊙ R_{I⊗X} ⇒ R_{X⊗I} ⊙ b^•_{I,X}`;
* `Φ6 : P5 ⇒ P6` is `Q ◁ ρ_{X,I} ▷ b^•_{I,X}`, turning `R_{X⊗I}` into `a_{X,I,I} ⊙ (X ⊗ R_I)`;
* `Φ7 : P6 ⇒ P7` cancels `a^•_{X,I,I} ⊙ a_{X,I,I}` by `ε^a_{X,I,I}`, whiskered by `a^•_{I,I,X} ⊙ b_{I⊗I,X}`
  and `(X ⊗ R_I) ⊙ b^•_{I,X}`;
* `Φ8 : P7 ⇒ P8` is `a^•_{I,I,X} ◁ b⁻¹_{(R_I,U_X)} ▷ b^•_{I,X}`, the pseudonaturality of `b` at `(R_I, U_X)`:
  `b_{I⊗I,X} ⊙ (X ⊗ R_I) ⇒ (R_I ⊗ X) ⊙ b_{I,X}`;
* `Φ9 : P8 ⇒ P9` cancels `b_{I,X} ⊙ b^•_{I,X}` by `(η^b_{I,X})⁻¹`, whiskered by `a^•_{I,I,X} ⊙ (R_I ⊗ X)`;
* `Φ10 : P9 ⇒ P10` is `a^•_{I,I,X} ◁ μ_{I,X}`, turning `R_I ⊗ X` into `a_{I,I,X} ⊙ (I ⊗ L_X)`;
* `Φ11 : P10 ⇒ P11` cancels `a^•_{I,I,X} ⊙ a_{I,I,X}` by `ε^a_{I,I,X} ▷ (I ⊗ L_X)`.

Steps 3-5 of the node are the lift of Mathlib's `braiding_rightUnitor_aux₁` (`Φ4`-`Φ7`), of the
naturality of `β` at `ρ_1` and `β ≫ β⁻¹ = 𝟙` (`Φ8`, `Φ9`) and of the triangle `α⁻¹ ≫ (ρ_1 ▷ X) = 1 ◁ λ_X`
(`Φ10`, `Φ11`). -/
def braidUnitUPhiIso :
    (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) X) ≫ (𝟙 (unitObj B) ⊗ₘ runit X) ≅
      𝟙 (unitObj B) ⊗ₘ lunit X :=
  Iso.refl _ ≪⊗≫
  -- Φ1
  whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) X)
    (assocCounit (unitObj B) X (unitObj B)).symm) (𝟙 (unitObj B) ⊗ₘ runit X) ≪⊗≫
  -- Φ2
  whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) X)
    (whiskerLeftIso (assocInv (unitObj B) X (unitObj B))
      (whiskerRightEquivUnit (braidUnit (unitObj B) X) (unitObj B))))
    (assoc (unitObj B) X (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit X)) ≪⊗≫
  -- Φ3
  whiskerRightIso (hexS (unitObj B) (unitObj B) X).symm
    ((braidInv (unitObj B) X ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) X (unitObj B) ≫
      (𝟙 (unitObj B) ⊗ₘ runit X)) ≪⊗≫
  -- Φ4
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) X)
    (whiskerLeftIso (braidInv (unitObj B) X ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) X).symm) ≪⊗≫
  -- Φ5
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) X) (runitNat (braidInv (unitObj B) X)) ≪⊗≫
  -- Φ6
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) X)
    (whiskerRightIso (rightTwoUnitor X (unitObj B)) (braidInv (unitObj B) X)) ≪⊗≫
  -- Φ7
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) X ≫ braid (unitObj B ⊗ unitObj B) X)
    (whiskerRightIso (assocCounit X (unitObj B) (unitObj B))
      ((𝟙 X ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) X)) ≪⊗≫
  -- Φ8
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) X)
    (whiskerRightIso (braidNat (runit (unitObj B)) (𝟙 X)).symm (braidInv (unitObj B) X)) ≪⊗≫
  -- Φ9
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) X ≫ (runit (unitObj B) ⊗ₘ 𝟙 X))
    (braidUnit (unitObj B) X).symm ≪⊗≫
  -- Φ10
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) X) (middleTwoUnitor (unitObj B) X) ≪⊗≫
  -- Φ11
  whiskerRightIso (assocCounit (unitObj B) (unitObj B) X) (𝟙 (unitObj B) ⊗ₘ lunit X) ≪⊗≫
  Iso.refl _

/-- The 2-cell `Φ_X : (I ⊗ b_{I,X}) ⊙ (I ⊗ R_X) ⇒ I ⊗ L_X` of the node, `Φ1 ; Φ2 ; … ; Φ11`: the `hom` of
`braidUnitUPhiIso X`. -/
abbrev braidUnitUPhi :
    (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) X) ≫ (𝟙 (unitObj B) ⊗ₘ runit X) ⟶
      𝟙 (unitObj B) ⊗ₘ lunit X :=
  (braidUnitUPhiIso X).hom

end Phi

section Psi

variable (X : B)

/-- `χ^{I,left}_{b_{I,X},R_X} : I ⊗ (b_{I,X} ⊙ R_X) ≅ (I ⊗ b_{I,X}) ⊙ (I ⊗ R_X)`, the composition constraint of
the pseudofunctor `I ⊗ − = tensorLeft I` at `b_{I,X}, R_X` (`Cattrace.Bicategory.Monoidal.TensorWith`, DAG
node `def_tensor_with_0_cell`; the node's `(r°⁻¹_{U_I} ⊗ 1) ; χ_{(U_I,b),(U_I,R)}`), given with its type
written through `⊗ₘ` so that `≪⊗≫` can glue it (it is the same term as `(tensorLeft I).mapComp b R`,
and as `(tensorLeftComp I b R).symm`, `MonoidalBicategory.tensorLeft_mapComp_eq`). Local to this
lemma. -/
def braidUnitUChi :
    (𝟙 (unitObj B) ⊗ₘ (braid (unitObj B) X ≫ runit X)) ≅
      (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) X) ≫ (𝟙 (unitObj B) ⊗ₘ runit X) :=
  (tensorLeft (unitObj B)).mapComp (braid (unitObj B) X) (runit X)

/-- `Ψ_X : L_{I⊗X} ⊙ (b_{I,X} ⊙ R_X) ≅ L_{I⊗X} ⊙ L_X` (DAG node `lem_braiding_unit` (1b), proof step 6):
`L⁻¹_{b_{I,X} ⊙ R_X}` (the inverse pseudonaturality 2-cell of `L` at the 1-cell `σ_X = b_{I,X} ⊙ R_X`),
then `χ^{I,left}_{b_{I,X},R_X} ▷ L_X` (`braidUnitUChi X`, the composition constraint of `I ⊗ −`), then
`Φ_X ▷ L_X`, then `L_{L_X}` (the pseudonaturality 2-cell of `L` at `L_X`). -/
def braidUnitUPsiIso :
    lunit (unitObj B ⊗ X) ≫ (braid (unitObj B) X ≫ runit X) ≅ lunit (unitObj B ⊗ X) ≫ lunit X :=
  (lunitNat (braid (unitObj B) X ≫ runit X)).symm ≪⊗≫
  whiskerRightIso (braidUnitUChi X) (lunit X) ≪⊗≫
  whiskerRightIso (braidUnitUPhiIso X) (lunit X) ≪⊗≫
  lunitNat (lunit X)

/-- The 2-cell `Ψ_X` of the node: the `hom` of `braidUnitUPsiIso X`. -/
abbrev braidUnitUPsi :
    lunit (unitObj B ⊗ X) ≫ (braid (unitObj B) X ≫ runit X) ⟶ lunit (unitObj B ⊗ X) ≫ lunit X :=
  (braidUnitUPsiIso X).hom

end Psi

section U

variable (X : B)

/-- `u_X : b_{I,X} ⊙ R_X ≅ L_X` (DAG node `lem_braiding_unit` (1c), proof step 6; Claim (1), the
invertibility of `u_X`): the left cancellation `L_{I⊗X} \ Ψ_X` of `Ψ_X` along the equivalence 1-cell
`L_{I⊗X} : I ⊗ (I ⊗ X) → I ⊗ X` with adjoint inverse `L^•_{I⊗X}` and counit `ε^L_{I⊗X}`
(`Bicategory.leftCancelIso`, DAG node `lem_whisker_cancel_equivalence` (a)). -/
def braidUnitUIso : braid (unitObj B) X ≫ runit X ≅ lunit X :=
  Bicategory.leftCancelIso (e := lunit (unitObj B ⊗ X)) (e' := lunitInv (unitObj B ⊗ X))
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ X)) (braidUnitUPsiIso X)

/-- The 2-cell `u_X : b_{I,X} ⊙ R_X ⇒ L_X` of the node (Claim (1)): the `hom` of `braidUnitUIso X`. -/
abbrev braidUnitU : braid (unitObj B) X ≫ runit X ⟶ lunit X :=
  (braidUnitUIso X).hom

/-- `u_X` written out (DAG node `lem_braiding_unit` (1c)): `l°⁻¹ ≫ ((ε^L_{I⊗X})⁻¹ ▷ (b_{I,X} ⊙ R_X)) ≫ a° ≫
(L^•_{I⊗X} ◁ Ψ_X) ≫ a°⁻¹ ≫ (ε^L_{I⊗X} ▷ L_X) ≫ l°`, by definition of `leftCancel`. -/
theorem braidUnitU_eq :
    braidUnitU X =
      (λ_ (braid (unitObj B) X ≫ runit X)).inv ≫
        (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ X)).inv ▷
          (braid (unitObj B) X ≫ runit X) ≫
        (α_ (lunitInv (unitObj B ⊗ X)) (lunit (unitObj B ⊗ X)) (braid (unitObj B) X ≫ runit X)).hom ≫
        lunitInv (unitObj B ⊗ X) ◁ braidUnitUPsi X ≫
        (α_ (lunitInv (unitObj B ⊗ X)) (lunit (unitObj B ⊗ X)) (lunit X)).inv ≫
        (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ X)).hom ▷ lunit X ≫
        (λ_ (lunit X)).hom :=
  rfl

end U



section Naturality

variable {X X' : B} (f : X ⟶ X')

/-- The modification axiom of `Φ_X : (I ⊗ b_{I,X}) ⊙ (I ⊗ R_X) ⇒ I ⊗ L_X` at `f : X ⟶ X'` (DAG node
`lem_braiding_unit`, step 7, at one 1-cell): `IsModif` from the naturality square
`compNat (whiskerNatLeft (𝟙 I) b_{(𝟙 I,f)}) (whiskerNatLeft (𝟙 I) R_f)` of `(I ⊗ b) ⊙ (I ⊗ R)` to the square
`whiskerNatLeft (𝟙 I) L_f` of `I ⊗ L`. Each of `Φ1`-`Φ11` is a basic cell of
`Cattrace.Bicategory.Monoidal.ModificationAxioms` whiskered (`IsModif.whiskerLeft`/`whiskerRight` of
`assocCounit_isModif` at `(𝟙 I, f, 𝟙 I)`, `(f, 𝟙 I, 𝟙 I)`, `(𝟙 I, 𝟙 I, f)`; `whiskerRightEquivUnit_isModif`
of `braidUnit_isModif (𝟙 I) f`; `hexS_isModif (𝟙 I) (𝟙 I) f`; `rightTwoUnitor_isModif` at `(𝟙 I, f)` and
`(f, 𝟙 I)`; `runitNat_interchange` at `b^•_{(𝟙 I,f)}`; `braidNat_interchange` at `(R_{𝟙 I}, r°_f ; l°⁻¹_f)`;
`braidUnit_isModif`; `middleTwoUnitor_isModif (𝟙 I) f`), and the eleven junctions of `≪⊗≫` are closed by
coherence (`IsModif.bicategoricalIsoComp`, `bicategory`). -/
theorem braidUnitUPhi_isModif :
    IsModif (compNat (whiskerNatLeft (𝟙 (unitObj B)) (braidNat (𝟙 (unitObj B)) f))
        (whiskerNatLeft (𝟙 (unitObj B)) (runitNat f)))
      (whiskerNatLeft (𝟙 (unitObj B)) (lunitNat f)) (braidUnitUPhi X') (braidUnitUPhi X) := by
  have hεa₁ := assocCounit_isModif (𝟙 (unitObj B)) f (𝟙 (unitObj B))
  have hεa₂ := assocCounit_isModif f (𝟙 (unitObj B)) (𝟙 (unitObj B))
  have hεa₃ := assocCounit_isModif (𝟙 (unitObj B)) (𝟙 (unitObj B)) f
  have hηb := braidUnit_isModif (𝟙 (unitObj B)) f
  have hS := hexS_isModif (𝟙 (unitObj B)) (𝟙 (unitObj B)) f
  have hρ₁ := rightTwoUnitor_isModif (𝟙 (unitObj B)) f
  have hρ₂ := rightTwoUnitor_isModif f (𝟙 (unitObj B))
  have hμ := middleTwoUnitor_isModif (𝟙 (unitObj B)) f
  have hη' := whiskerRightEquivUnit_isModif (braidUnit_isModif (𝟙 (unitObj B)) f) (unitObj B)
  have hR₅ := runitNat_interchange (braidInvNat (𝟙 (unitObj B)) f)
  have hb₈ := braidNat_interchange (runitNat (𝟙 (unitObj B))) (ρ_ f ≪≫ (λ_ f).symm)
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb₈
  unfold braidUnitUPhi braidUnitUPhiIso
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    ((hεa₁.symm.whiskerLeft (whiskerNatLeft (𝟙 (unitObj B)) (braidNat (𝟙 (unitObj B)) f))).whiskerRight
      (whiskerNatLeft (𝟙 (unitObj B)) (runitNat f))) ?_ (IsModif.bicategoricalIsoComp
    (((hη'.whiskerLeft (assocInvNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))).whiskerLeft
      (whiskerNatLeft (𝟙 (unitObj B)) (braidNat (𝟙 (unitObj B)) f))).whiskerRight
      (compNat (assocNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))
        (whiskerNatLeft (𝟙 (unitObj B)) (runitNat f)))) ?_ (IsModif.bicategoricalIsoComp
    (hS.symm.whiskerRight (compNat (whiskerNatRight (braidInvNat (𝟙 (unitObj B)) f) (𝟙 (unitObj B)))
      (compNat (assocNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))
        (whiskerNatLeft (𝟙 (unitObj B)) (runitNat f))))) ?_ (IsModif.bicategoricalIsoComp
    ((hρ₁.symm.whiskerLeft (whiskerNatRight (braidInvNat (𝟙 (unitObj B)) f) (𝟙 (unitObj B)))).whiskerLeft
      (hexSSrcNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)) ?_ (IsModif.bicategoricalIsoComp
    (hR₅.whiskerLeft (hexSSrcNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)) ?_ (IsModif.bicategoricalIsoComp
    ((hρ₂.whiskerRight (braidInvNat (𝟙 (unitObj B)) f)).whiskerLeft
      (hexSSrcNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)) ?_ (IsModif.bicategoricalIsoComp
    ((hεa₂.whiskerRight (compNat (whiskerNatLeft f (runitNat (𝟙 (unitObj B))))
      (braidInvNat (𝟙 (unitObj B)) f))).whiskerLeft
      (compNat (assocInvNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)
        (braidNat (𝟙 (unitObj B) ⊗ₘ 𝟙 (unitObj B)) f))) ?_ (IsModif.bicategoricalIsoComp
    ((hb₈.symm.whiskerRight (braidInvNat (𝟙 (unitObj B)) f)).whiskerLeft
      (assocInvNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)) ?_ (IsModif.bicategoricalIsoComp
    (hηb.symm.whiskerLeft (compNat (assocInvNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)
      (whiskerNatRight (runitNat (𝟙 (unitObj B))) f))) ?_ (IsModif.bicategoricalIsoComp
    (hμ.whiskerLeft (assocInvNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) f)) ?_ (IsModif.bicategoricalIsoComp
    (hεa₃.whiskerRight (whiskerNatLeft (𝟙 (unitObj B)) (lunitNat f))) ?_ (IsModif.id _))))))))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexSSrcNat, hexSTgtNat, rightTwoUnitorSrcNat,
      rightTwoUnitorTgtNat, middleTwoUnitorSrcNat, middleTwoUnitorTgtNat]
    bicategory

/-- The modification axiom of `Ψ_X : L_{I⊗X} ⊙ (b_{I,X} ⊙ R_X) ⇒ L_{I⊗X} ⊙ L_X` at `f : X ⟶ X'`: `IsModif`
from `compNat L_{𝟙 I ⊗ f} σ_f` to `compNat L_{𝟙 I ⊗ f} τ_f`, `σ_f = compNat b_{(𝟙 I,f)} R_f` and `τ_f = L_f`
the squares of `(b ∘ (I, 1_B)) ⊙ R` and `L`. The four factors: the inverse interchanger of `L` with `σ_f`
(`lunitNat_interchange`, `IsModif.symm`), the composition constraint of `I ⊗ −` (`IsModif.mapComp`
with `postNat_tensorLeft`), `Φ ▷ L_X` (`braidUnitUPhi_isModif`), the interchanger of `L` with `τ_f`. -/
theorem braidUnitUPsi_isModif :
    IsModif (compNat (lunitNat (𝟙 (unitObj B) ⊗ₘ f)) (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f)))
      (compNat (lunitNat (𝟙 (unitObj B) ⊗ₘ f)) (lunitNat f)) (braidUnitUPsi X') (braidUnitUPsi X) := by
  have h1 := (lunitNat_interchange (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f))).symm
  have h2 : IsModif
      (compNat (whiskerNatLeft (𝟙 (unitObj B)) (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f)))
        (lunitNat f))
      (compNat (compNat (whiskerNatLeft (𝟙 (unitObj B)) (braidNat (𝟙 (unitObj B)) f))
        (whiskerNatLeft (𝟙 (unitObj B)) (runitNat f))) (lunitNat f))
      ((braidUnitUChi X').hom ▷ lunit X') ((braidUnitUChi X).hom ▷ lunit X) := by
    have h := (IsModif.mapComp (tensorLeft (unitObj B)) (braidNat (𝟙 (unitObj B)) f)
      (runitNat f)).whiskerRight (lunitNat f)
    rw [postNat_tensorLeft, postNat_tensorLeft, postNat_tensorLeft] at h
    exact h
  have h3 := (braidUnitUPhi_isModif f).whiskerRight (lunitNat f)
  have h4 := lunitNat_interchange (lunitNat f)
  unfold braidUnitUPsi braidUnitUPsiIso
  refine IsModif.bicategoricalIsoComp h1 ?_ (IsModif.bicategoricalIsoComp h2 ?_
    (IsModif.bicategoricalIsoComp h3 ?_ h4))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

end Naturality

/-- Claim (1) of DAG node `lem_braiding_unit`, the modification axiom: the family `u = (u_X)_X` is a
modification `(b ∘ (I, 1_B)) ⊙ R ⇛ L` between the pseudonatural transformations `⊗ ∘ (I, 1_B) ⇒ 1_B`,
i.e. for every `f : X ⟶ X'`, `((I ⊗ f) ◁ u_{X'}) ≫ L_f = σ_f ≫ (u_X ▷ f)`, where
`σ_f = compNat (braidNat (𝟙 I) f) (runitNat f) : (I ⊗ f) ⊙ (b_{I,X'} ⊙ R_{X'}) ≅ (b_{I,X} ⊙ R_X) ⊙ f` is the
naturality isomorphism of the composite transformation `(b ∘ (I, 1_B)) ⊙ R` (components `b_{I,X} ⊙ R_X`,
the pre-whiskering of `b` with `X ↦ (I, X)` composed with `R`, as Mathlib's `StrongTrans.vcomp`
composes naturality cells; `def_pseudonatural_transformation_whisker`), stated as the 2-unitor axioms of
`Cattrace.MonoidalBicategory` are. With it, `u` is an invertible modification (its components
`braidUnitUIso X` are isomorphisms; DAG node `mathlib_invertible_modification`).

**Proof** (step 7 of the node, carried out at the one 1-cell `f` with the calculus of
`Cattrace.Bicategory.ComponentModification` instead of in `Bicat_ps(B, B)`, whose transformations the
composites do not typecheck as; see "Design"). The claim is `IsModif σ_f τ_f u_{X'} u_X` with
`σ_f = compNat (braidNat (𝟙 I) f) (runitNat f)` and `τ_f = lunitNat f`. (i) `Φ` satisfies the axiom from
`compNat (whiskerNatLeft (𝟙 I) b_{(𝟙 I,f)}) (whiskerNatLeft (𝟙 I) R_f)` to `whiskerNatLeft (𝟙 I) L_f`
(`braidUnitUPhi_isModif`): each `Φk` is a basic cell whiskered, and the basic cells satisfy the axiom
by `Cattrace.Bicategory.Monoidal.ModificationAxioms`: `Φ1`, `Φ7`, `Φ11` by the counit `ε^a` of `a`
(`assocCounit_isModif`), `Φ2` by the unit of the whiskered equivalence `b ⊗ I`
(`whiskerRightEquivUnit_isModif` applied to `braidUnit_isModif`), `Φ3` by `S` (`hexS_isModif`), `Φ4`, `Φ6`
by `ρ` (`rightTwoUnitor_isModif`), `Φ5` by the interchanger of `R` with `b^•_{(𝟙 I,f)}`
(`runitNat_interchange`), `Φ8` by the interchanger of `b` with the square `(R_{𝟙 I}, r° ; l°⁻¹)`
(`braidNat_interchange`), `Φ9` by `η^b` (`braidUnit_isModif`), `Φ10` by `μ` (`middleTwoUnitor_isModif`);
whiskering transports the axiom (`IsModif.whiskerLeft`, `IsModif.whiskerRight`), and the structural
2-cells that `≪⊗≫` inserts between consecutive factors satisfy it between the two nestings of the
naturality squares by coherence (`IsModif.bicategoricalIsoComp`, the `bicategory` tactic). (ii) `Ψ`
satisfies the axiom from `compNat L_{I⊗f} σ_f` to `compNat L_{I⊗f} τ_f` (`braidUnitUPsi_isModif`): its four
factors are the inverse interchanger of `L` with `σ_f` (`lunitNat_interchange`), the composition
constraint `χ^{I,left}` of `I ⊗ −` (`IsModif.mapComp`, with `postNat_tensorLeft`), `Φ ▷ L_X` by (i), and
the interchanger of `L` with `τ_f`. (iii) `u_X = L_{I⊗X} \ Ψ_X` is the seven-factor cancellation, and
`IsModif.leftCancel` transports the axiom along it, given that the counit `ε^L` of `L` at `𝟙 I ⊗ₘ f`
satisfies it (`lunitCounit_isModif`). ∎ -/
theorem braidUnitU_naturality {X X' : B} (f : X ⟶ X') :
    (𝟙 (unitObj B) ⊗ₘ f) ◁ braidUnitU X' ≫ (lunitNat f).hom =
      (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f)).hom ≫ braidUnitU X ▷ f :=
  IsModif.leftCancel (lunitNat (𝟙 (unitObj B) ⊗ₘ f))
    ((lunitEquiv B).inv.naturality (𝟙 (unitObj B) ⊗ₘ f))
    (lunitCounit_isModif (𝟙 (unitObj B) ⊗ₘ f)) (braidUnitUPsi_isModif f)

section Beta

/-- `θ_I : b_{I,I} ⊙ R_I ≅ U_{I⊗I} ⊙ R_I` (DAG node `lem_braiding_unit` (2a), proof step 8): `u_I`, then
`υ_I : L_I ≅ R_I` (`unitorsAgreeIso`, DAG node `lem_unit_equivalences_agree`), then `l°⁻¹_{R_I}`. -/
def braidUnitThetaIso :
    braid (unitObj B) (unitObj B) ≫ runit (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) :=
  braidUnitUIso (unitObj B) ≪≫ unitorsAgreeIso ≪≫ (λ_ (runit (unitObj B))).symm

/-- `β_I : b_{I,I} ≅ U_{I⊗I}` (DAG node `lem_braiding_unit` (2a); Claim (2a), the invertibility of `β_I`):
the right cancellation `θ_I / R_I` of `θ_I` along the equivalence 1-cell `R_I : I ⊗ I → I` with adjoint
inverse `R^•_I` and unit `η^R_I` (`Bicategory.rightCancelIso`, DAG node `lem_whisker_cancel_equivalence`
(b)). Its inverse `β_I⁻¹ : U_{I⊗I} ≅ b_{I,I}` is the `β` of `lem_unit_endomorphism_braiding_comparison`. -/
def braidUnitBetaIso : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B) :=
  Bicategory.rightCancelIso (e := runit (unitObj B)) (e' := runitInv (unitObj B))
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)) braidUnitThetaIso

/-- The 2-cell `β_I : b_{I,I} ⇒ U_{I⊗I}` of the node (Claim (2a)): the `hom` of `braidUnitBetaIso`. -/
abbrev braidUnitBeta : braid (unitObj B) (unitObj B) ⟶ 𝟙 (unitObj B ⊗ unitObj B) :=
  braidUnitBetaIso.hom

/-- `β_I` written out (DAG node `lem_braiding_unit` (2a)): `r°⁻¹_{b_{I,I}} ≫ (b_{I,I} ◁ η^R_I) ≫ a°⁻¹ ≫
((u_I ≫ υ_I ≫ l°⁻¹_{R_I}) ▷ R^•_I) ≫ a° ≫ (U_{I⊗I} ◁ (η^R_I)⁻¹) ≫ r°_{U_{I⊗I}}`, by definition of
`rightCancel`. -/
theorem braidUnitBeta_eq :
    braidUnitBeta (B := B) =
      (ρ_ (braid (unitObj B) (unitObj B))).inv ≫
        braid (unitObj B) (unitObj B) ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).hom ≫
        (α_ (braid (unitObj B) (unitObj B)) (runit (unitObj B)) (runitInv (unitObj B))).inv ≫
        (braidUnitU (unitObj B) ≫ unitorsAgree ≫ (λ_ (runit (unitObj B))).inv) ▷ runitInv (unitObj B) ≫
        (α_ (𝟙 (unitObj B ⊗ unitObj B)) (runit (unitObj B)) (runitInv (unitObj B))).hom ≫
        𝟙 (unitObj B ⊗ unitObj B) ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).inv ≫
        (ρ_ (𝟙 (unitObj B ⊗ unitObj B))).hom :=
  rfl

/-- Claim (2b) of DAG node `lem_braiding_unit`, first 2-cell: `L^•_I ⊙ b_{I,I} ≅ L^•_I`, the whiskering
`L^•_I ◁ β_I` followed by `r°_{L^•_I}` (the 2-cell `L_I⁻¹ ⊙ b_{I,I} ≅ L_I⁻¹` of (s1) in
`def_shadow_rearrangement_either_side`, with `L_I⁻¹ = L^•_I`). -/
def braidUnitLunitInvIso :
    lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B) ≅ lunitInv (unitObj B) :=
  whiskerLeftIso (lunitInv (unitObj B)) braidUnitBetaIso ≪≫ ρ_ (lunitInv (unitObj B))

/-- Claim (2b) of DAG node `lem_braiding_unit`, second 2-cell: `b_{I,I} ⊙ L_I ≅ L_I`, the whiskering
`β_I ▷ L_I` followed by `l°_{L_I}` (the 2-cell `b_{I,I} ⊙ L_I ≅ L_I` of (s4) in
`def_shadow_rearrangement_either_side`). -/
def braidUnitLunitIso :
    braid (unitObj B) (unitObj B) ≫ lunit (unitObj B) ≅ lunit (unitObj B) :=
  whiskerRightIso braidUnitBetaIso (lunit (unitObj B)) ≪≫ λ_ (lunit (unitObj B))

end Beta

section RunitInv

variable (X : B)

/-- `L_X ⊙ R^•_X ≅ b_{I,X}` (a consequence of Claim (1) of DAG node `lem_braiding_unit`, the invertible
`u_X : b_{I,X} ⊙ R_X ≅ L_X`): the variation (V4) of `u_X⁻¹ : L_X ≅ b_{I,X} ⊙ R_X` along the adjoint
equivalence `R_X` with unit `η^R_X : U_{X⊗I} ≅ R_X ⊙ R^•_X` (`Cattrace.varTgtLast`, DAG node
`def_braided_monoidal_bicategory` (V4)): `(u_X⁻¹ ▷ R^•_X) ; a° ; (b_{I,X} ◁ (η^R_X)⁻¹) ; r°`. -/
def lunitRunitInv_iso_braidUnit : lunit X ≫ runitInv X ≅ braid (unitObj B) X :=
  varTgtLast (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X) (braidUnitUIso X).symm

/-- `R^•_X ≅ L^•_X ⊙ b_{I,X}`: the adjoint inverse of the right unitor at `X` is the adjoint inverse of
the left unitor followed by the braiding `b_{I,X}` (a consequence of Claim (1) of DAG node
`lem_braiding_unit`; the 1-cell form of `u_X` with both unitors inverted). It is the variation (V1) of
`lunitRunitInv_iso_braidUnit X : L_X ⊙ R^•_X ≅ b_{I,X}` along the adjoint equivalence `L_X` with counit
`ε^L_X : L^•_X ⊙ L_X ≅ U_X` (`Cattrace.varSrcFirst`, DAG node `def_braided_monoidal_bicategory` (V1)):
`l°⁻¹ ; ((ε^L_X)⁻¹ ▷ R^•_X) ; a° ; (L^•_X ◁ ((u_X⁻¹ ▷ R^•_X) ; a° ; (b_{I,X} ◁ (η^R_X)⁻¹) ; r°))`
(`runitInv_iso_lunitInv_braidUnit_hom`). The special case `X = I` in the other arrangement,
`R^•_I ⊙ b_{I,I} ≅ R^•_I`, is `Cattrace.BraidedMonoidalBicategory.braidUnitRunitInvIso` of
`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper` (built from `β_I`), a different statement. -/
def runitInv_iso_lunitInv_braidUnit : runitInv X ≅ lunitInv X ≫ braid (unitObj B) X :=
  varSrcFirst (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X) (lunitRunitInv_iso_braidUnit X)

/-- `runitInv_iso_lunitInv_braidUnit X` written out, by definition of `varSrcFirst` and `varTgtLast`. -/
theorem runitInv_iso_lunitInv_braidUnit_hom :
    (runitInv_iso_lunitInv_braidUnit X).hom =
      (λ_ (runitInv X)).inv ≫
        (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X).inv ▷ runitInv X ≫
        (α_ (lunitInv X) (lunit X) (runitInv X)).hom ≫
        lunitInv X ◁ ((braidUnitUIso X).inv ▷ runitInv X ≫
          (α_ (braid (unitObj B) X) (runit X) (runitInv X)).hom ≫
          braid (unitObj B) X ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).inv ≫
          (ρ_ (braid (unitObj B) X)).hom) :=
  rfl

end RunitInv

end Cattrace.BraidedMonoidalBicategory
