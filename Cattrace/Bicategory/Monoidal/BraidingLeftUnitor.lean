import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The braiding with the unit, the other half: `b_{X,I} ⊙ L_X ≅ R_X`

DAG node `lem_braiding_unit_modifications`. In a braided monoidal bicategory `B`
(`Cattrace.BraidedMonoidalBicategory`; only the data `Cattrace.BraidedMonoidalBicategoryHexStruct` is
used, and of it only the hexagon modification `R`), for every 0-cell `X` there is an invertible 2-cell
`ζ_X : b_{X,I} ⊙ L_X ⇒ R_X` of `B(X ⊗ I, X)`, natural in `X` in the sense that the family `ζ` is an
invertible modification `(b ∘ (1_B, I)) ⊙ L ⇛ R` between pseudonatural transformations
`⊗ ∘ (1_B, I) ⇒ 1_B` (the node's claim (D1)).

This is the mirror image of `Cattrace.Bicategory.Monoidal.BraidingUnit` (DAG node `lem_braiding_unit`,
`u_X : b_{I,X} ⊙ R_X ⇒ L_X`), obtained by exchanging the two tensor factors: `L ↔ R`, `I ⊗ − ↔ − ⊗ I`,
`b_{X,I} ↔ b_{I,X}`, the hexagon `R ↔ S`, `a ↔ a^•` (hence `η^a ↔ ε^a`), `λ ↔ ρ`, `μ_{X,I} ↔ μ_{I,X}`;
the two modules are one argument written twice, declaration for declaration (`braidUnitZeta…` here,
`braidUnitU…` there). It is the bicategorical form of Joyal–Street's `c_{X,1} ; λ_X = ρ_X` in a braided
monoidal category (Joyal–Street 1986, Proposition 1; Mathlib `CategoryTheory.braiding_leftUnitor`,
`Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean` lines 277-301, whose proof the construction lifts
cell for cell: `braiding_leftUnitor_aux₁`, `braiding_leftUnitor_aux₂`, `braiding_leftUnitor`), as
`BraidingUnit` lifts `braiding_rightUnitor`. It is not stated in Stay (`ccb.tex`) or in the paper, nor in
Stay's fully weak setting in Gurski's *Loop spaces* paper
(`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex` lines 279-528: no unit axiom for the
braiding; the semistrict unit condition for braided monoidal 2-categories after Crans, lines 530-546, is
recovered from the coherence theorem, Theorem 25 and Corollary 26, lines 1515-1540, 1572-1593). The
composite below is the agent's (DAG node, `proof_source`); by Gurski's Corollary 26 any two such 2-cells
built from constraint cells agree, but no node relies on this.

The other half, `ζ' := u` (the node's former (D2)), is `braidUnitU` of `BraidingUnit`; the
compatibility of `ζ_I` with `u_I` and `υ_I` (the node's former (D3)) is the separate DAG node
`lem_braiding_unit_2cells_agree`, not stated here.

## Conventions (the node's and those of `Cattrace.Bicategory.Monoidal.Basic`)

Composition is diagrammatic, `f ≫ g` = "`f` then `g`"; `X ⊗ f := 𝟙 X ⊗ₘ f`, `f ⊗ X := f ⊗ₘ 𝟙 X`; the
associators and unitors `a°, l°, r°` of `B` are inserted by `⊗≫`/`≪⊗≫` where the bracketing requires
(the coherence theorem for bicategories), every other cell is written explicitly. Data (all from the
landed modules): `a = assoc`, `a^• = assocInv`, `η^a = assocUnit` (`𝟙 ≅ a ⊙ a^•`), `ε^a = assocCounit`
(`a^• ⊙ a ≅ 𝟙`); `L = lunit`, `L_f = lunitNat f : (I ⊗ f) ⊙ L_{X'} ≅ L_X ⊙ f`; `R = runit`,
`R^• = runitInv`, `R_f = runitNat f : (f ⊗ I) ⊙ R_{X'} ≅ R_X ⊙ f`, `ε^R = AdjEquiv.counitApp (runitEquiv B)`;
`b = braid`, `b^• = braidInv`, `η^b = braidUnit` (`𝟙 ≅ b ⊙ b^•`), `b_{(f,g)} = braidNat f g : (f ⊗ g) ⊙ b_{X',Y'}
≅ b_{X,Y} ⊙ (g ⊗ f)`; the 2-unitors `λ_{X,Y} = leftTwoUnitor X Y : L_X ⊗ Y ≅ a_{I,X,Y} ⊙ L_{X⊗Y}` and
`μ_{X,Y} = middleTwoUnitor X Y : R_X ⊗ Y ≅ a_{X,I,Y} ⊙ (X ⊗ L_Y)`; the hexagon modification
`R_{X,Y,Z} = hexR X Y Z : a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ≅ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})`; the
unit of the whiskered adjoint equivalence `I ⊗ b_{X,I}`, `η^{I⊗b}_X = whiskerLeftEquivUnit I (braidUnit X I)`
(the node's `(ι^{left})⁻¹ ; (1 ⊗ η^b) ; χ^{I,left}`); the composition constraint `χ^I_{f,g} : (f ⊙ g) ⊗ I ≅
(f ⊗ I) ⊙ (g ⊗ I)` of the pseudofunctor `− ⊗ I = tensorRight I` (`Cattrace.Bicategory.Monoidal.TensorWith`,
DAG node `def_tensor_with_0_cell`); the cancellation `leftCancelIso` of `Cattrace.Bicategory.EquivalenceCancel`
(DAG node `lem_whisker_cancel_equivalence`).

## Main declarations (namespace `Cattrace.BraidedMonoidalBicategory`)

* `braidUnitZetaPhiIso X : (b_{X,I} ⊗ I) ⊙ (L_X ⊗ I) ≅ R_X ⊗ I`, the node's `Φ_X` (a), the composite
  `Φ1 ≪⊗≫ … ≪⊗≫ Φ10` of the ten invertible cells of proof steps 2-5, each named in its docstring;
  `braidUnitZetaPhi X` its `hom`.
* `braidUnitZetaPsiIso X : R_{X⊗I} ⊙ (b_{X,I} ⊙ L_X) ≅ R_{X⊗I} ⊙ R_X`, the node's `Ψ_X` (b):
  `R⁻¹_{b ⊙ L} ≪⊗≫ (χ^I ▷ R_X) ≪⊗≫ (Φ_X ▷ R_X) ≪⊗≫ R_{R_X}`, with `braidUnitZetaChi X` the constraint `χ^I`
  of `tensorRight I` given with its type written through `⊗ₘ`.
* `braidUnitZetaIso X : b_{X,I} ⊙ L_X ≅ R_X`, the node's `ζ_X` (c), the left cancellation of `Ψ_X` along
  the equivalence `R_{X⊗I}`; `braidUnitZeta X` its `hom`, and `braidUnitZeta_eq`, its seven-factor formula.
* `braidUnitZeta_naturality`: the modification axiom of (D1), stated as the 2-unitor axioms
  of `Cattrace.MonoidalBicategory` are, with the naturality isomorphism `compNat (braidNat f (𝟙 I))
  (lunitNat f)` of the composite transformation `(b ∘ (1_B, I)) ⊙ L` written out; proved from
  `braidUnitZetaPhi_isModif` and `braidUnitZetaPsi_isModif`, the modification axioms of `Φ` and `Ψ` at
  `f` in the calculus `IsModif` of `Cattrace.Bicategory.ComponentModification`, by `IsModif.leftCancel`.

## Design

As in `BraidingUnit` (whose "Design" section this repeats): the modification `ζ : (b ∘ (1_B, I)) ⊙ L ⇛ R`
is given by its components `braidUnitZeta X` together with its modification axiom written out against
the naturality isomorphisms of its source and target transformations (`braidUnitZeta_naturality`), as
every modification of `Cattrace.Bicategory.Monoidal.Basic` and `Braided` is. It cannot be formed as a
term of Mathlib's `StrongTrans.Modification` or as an isomorphism in `Bicat_ps(B, B)` by
`StrongTrans.isoMk`: the source transformation would be the vertical composite
`StrongTrans.vcomp (precomp b.hom (Prod.sectL B I)) (lunitEquiv B).hom`, whose factors have endpoints
`(sectL B I).comp (braidTarget B tensor)` and `leftUnitSource B tensor I`, pseudofunctors with the same
objects and 1-cells but only propositionally equal constraint cells, so the composite does not
typecheck. Invertibility of every cell is by construction: each is an isomorphism (`Iso`), glued with
`≪⊗≫`, and the cancellation is `leftCancelIso`. The modification axiom is proved at one 1-cell `f` with
the componentwise calculus `IsModif` of `Cattrace.Bicategory.ComponentModification` (DAG node
`lem_component_modification_calculus`) and the axioms of the basic cells in
`Cattrace.Bicategory.Monoidal.ModificationAxioms`, exactly as `braidUnitU_naturality` of `BraidingUnit`
is, cell for cell through the dictionary above.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

section Phi

variable (X : B)

/-- `Φ_X : (b_{X,I} ⊗ I) ⊙ (L_X ⊗ I) ≅ R_X ⊗ I` (DAG node `lem_braiding_unit_modifications` (a), proof
steps 2-5): the composite of the ten invertible 2-cells, with the associators and unitors of `B` inserted
by `≪⊗≫` (`P_k` are the 1-cells `(X ⊗ I) ⊗ I → X ⊗ I` of the node). Each is the mirror of the
corresponding cell of `braidUnitUPhiIso` (`BraidingUnit`), as tabulated in step 1 of the node:

* `Φ1 : P0 ⇒ P1` inserts `a_{I,X,I} ⊙ a^•_{I,X,I}` after `b_{X,I} ⊗ I`: `(b_{X,I} ⊗ I) ◁ η^a_{I,X,I} ▷ (L_X ⊗ I)`
  (the node's `r°⁻¹` is inserted by `≪⊗≫`; the mirror of `BraidingUnit`'s `(ε^a)⁻¹`, since `a ↔ a^•`);
* `Φ2 : P1 ⇒ P2` inserts `(I ⊗ b_{X,I}) ⊙ (I ⊗ b^•_{X,I})` after `a_{I,X,I}`: `η^{I⊗b}_X =
  whiskerLeftEquivUnit I (braidUnit X I)`, whiskered;
* `Φ3 : P2 ⇒ P3` is the hexagon `R⁻¹_{X,I,I} ▷ ((I ⊗ b^•_{X,I}) ⊙ a^•_{I,X,I} ⊙ (L_X ⊗ I))`, turning
  `(b_{X,I} ⊗ I) ⊙ a_{I,X,I} ⊙ (I ⊗ b_{X,I})` into `Q := a_{X,I,I} ⊙ b_{X,I⊗I} ⊙ a_{I,I,X}`
  (Mathlib's `hexagon_forward` at `(X, 1, 1)`);
* `Φ4 : P3 ⇒ P4` is `Q ⊙ (I ⊗ b^•_{X,I}) ⊙ a^•_{I,X,I} ◁ λ_{X,I}`, turning `L_X ⊗ I` into `a_{I,X,I} ⊙ L_{X⊗I}`;
* `Φ5 : P4 ⇒ P5` cancels `a^•_{I,X,I} ⊙ a_{I,X,I}` by `ε^a_{I,X,I}`, whiskered by `Q ⊙ (I ⊗ b^•_{X,I})` and
  `L_{X⊗I}` (`Φ4`, `Φ5` together are the mirror of `BraidingUnit`'s single `Φ4 = ρ⁻¹_{I,X}`: Stay's `λ` is
  oriented towards `a`, the mirror of `ρ` would be oriented towards `a^•`);
* `Φ6 : P5 ⇒ P6` is `Q ◁ L_{b^•_{X,I}}`, the pseudonaturality of `L` at `b^•_{X,I}`:
  `(I ⊗ b^•_{X,I}) ⊙ L_{X⊗I} ⇒ L_{I⊗X} ⊙ b^•_{X,I}`;
* `Φ7 : P6 ⇒ P7` is `(a_{X,I,I} ⊙ b_{X,I⊗I}) ◁ λ⁻¹_{I,X} ▷ b^•_{X,I}`, turning `a_{I,I,X} ⊙ L_{I⊗X}` into `L_I ⊗ X`
  (the mirror of `BraidingUnit`'s `Φ6 ; Φ7`, `ρ_{X,I}` then `ε^a_{X,I,I}`, in one cell);
* `Φ8 : P7 ⇒ P8` is `a_{X,I,I} ◁ b⁻¹_{(U_X,L_I)} ▷ b^•_{X,I}`, the pseudonaturality of `b` at `(U_X, L_I)`:
  `b_{X,I⊗I} ⊙ (L_I ⊗ X) ⇒ (X ⊗ L_I) ⊙ b_{X,I}`;
* `Φ9 : P8 ⇒ P9` cancels `b_{X,I} ⊙ b^•_{X,I}` by `(η^b_{X,I})⁻¹`, whiskered by `a_{X,I,I} ⊙ (X ⊗ L_I)`;
* `Φ10 : P9 ⇒ P10` is `μ⁻¹_{X,I}`, turning `a_{X,I,I} ⊙ (X ⊗ L_I)` into `R_X ⊗ I` (the mirror of
  `BraidingUnit`'s `Φ10 ; Φ11`, `μ_{I,X}` then `ε^a_{I,I,X}`, in one cell: Stay's `μ` is Mathlib's
  `triangle` in the orientation this side needs).

Steps 3-5 of the node are the lift of Mathlib's `braiding_leftUnitor_aux₁` (`Φ4`-`Φ7`), of the
naturality of `β` in its second variable at `λ_1` and `β ≫ β⁻¹ = 𝟙` (`Φ8`, `Φ9`) and of the triangle
`α ≫ (X ◁ λ_1) = ρ_X ▷ 1` (`Φ10`). -/
def braidUnitZetaPhiIso :
    (braid X (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit X ⊗ₘ 𝟙 (unitObj B)) ≅
      runit X ⊗ₘ 𝟙 (unitObj B) :=
  Iso.refl _ ≪⊗≫
  -- Φ1
  whiskerRightIso (whiskerLeftIso (braid X (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (assocUnit (unitObj B) X (unitObj B))) (lunit X ⊗ₘ 𝟙 (unitObj B)) ≪⊗≫
  -- Φ2
  whiskerRightIso (whiskerLeftIso (braid X (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (whiskerLeftIso (assoc (unitObj B) X (unitObj B))
      (whiskerLeftEquivUnit (unitObj B) (braidUnit X (unitObj B)))))
    (assocInv (unitObj B) X (unitObj B) ≫ (lunit X ⊗ₘ 𝟙 (unitObj B))) ≪⊗≫
  -- Φ3
  whiskerRightIso (hexR X (unitObj B) (unitObj B)).symm
    ((𝟙 (unitObj B) ⊗ₘ braidInv X (unitObj B)) ≫ assocInv (unitObj B) X (unitObj B) ≫
      (lunit X ⊗ₘ 𝟙 (unitObj B))) ≪⊗≫
  -- Φ4
  whiskerLeftIso (hexRSrc X (unitObj B) (unitObj B))
    (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv X (unitObj B))
      (whiskerLeftIso (assocInv (unitObj B) X (unitObj B)) (leftTwoUnitor X (unitObj B)))) ≪⊗≫
  -- Φ5
  whiskerLeftIso (hexRSrc X (unitObj B) (unitObj B))
    (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv X (unitObj B))
      (whiskerRightIso (assocCounit (unitObj B) X (unitObj B)) (lunit (X ⊗ unitObj B)))) ≪⊗≫
  -- Φ6
  whiskerLeftIso (hexRSrc X (unitObj B) (unitObj B)) (lunitNat (braidInv X (unitObj B))) ≪⊗≫
  -- Φ7
  whiskerLeftIso (assoc X (unitObj B) (unitObj B) ≫ braid X (unitObj B ⊗ unitObj B))
    (whiskerRightIso (leftTwoUnitor (unitObj B) X).symm (braidInv X (unitObj B))) ≪⊗≫
  -- Φ8
  whiskerLeftIso (assoc X (unitObj B) (unitObj B))
    (whiskerRightIso (braidNat (𝟙 X) (lunit (unitObj B))).symm (braidInv X (unitObj B))) ≪⊗≫
  -- Φ9
  whiskerLeftIso (assoc X (unitObj B) (unitObj B) ≫ (𝟙 X ⊗ₘ lunit (unitObj B)))
    (braidUnit X (unitObj B)).symm ≪⊗≫
  -- Φ10
  (middleTwoUnitor X (unitObj B)).symm ≪⊗≫
  Iso.refl _

/-- The 2-cell `Φ_X : (b_{X,I} ⊗ I) ⊙ (L_X ⊗ I) ⇒ R_X ⊗ I` of the node, `Φ1 ; Φ2 ; … ; Φ10`: the `hom` of
`braidUnitZetaPhiIso X`. -/
abbrev braidUnitZetaPhi :
    (braid X (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit X ⊗ₘ 𝟙 (unitObj B)) ⟶
      runit X ⊗ₘ 𝟙 (unitObj B) :=
  (braidUnitZetaPhiIso X).hom

end Phi

section Psi

variable (X : B)

/-- `χ^I_{b_{X,I},L_X} : (b_{X,I} ⊙ L_X) ⊗ I ≅ (b_{X,I} ⊗ I) ⊙ (L_X ⊗ I)`, the composition constraint of the
pseudofunctor `− ⊗ I = tensorRight I` at `b_{X,I}, L_X` (`Cattrace.Bicategory.Monoidal.TensorWith`, DAG
node `def_tensor_with_0_cell`; the node's `(1 ⊗ r°⁻¹_{U_I}) ; χ_{(b,U_I),(L,U_I)}`), given with its type
written through `⊗ₘ` so that `≪⊗≫` can glue it (it is the same term as `(tensorRight I).mapComp b L`,
and as `(tensorRightComp b L I).symm`, `MonoidalBicategory.tensorRight_mapComp_eq`). The mirror of
`braidUnitUChi`. -/
def braidUnitZetaChi :
    ((braid X (unitObj B) ≫ lunit X) ⊗ₘ 𝟙 (unitObj B)) ≅
      (braid X (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit X ⊗ₘ 𝟙 (unitObj B)) :=
  (tensorRight (unitObj B)).mapComp (braid X (unitObj B)) (lunit X)

/-- `Ψ_X : R_{X⊗I} ⊙ (b_{X,I} ⊙ L_X) ≅ R_{X⊗I} ⊙ R_X` (DAG node `lem_braiding_unit_modifications` (b),
proof step 6): `R⁻¹_{b_{X,I} ⊙ L_X}` (the inverse pseudonaturality 2-cell of `R` at the 1-cell
`σ_X = b_{X,I} ⊙ L_X`), then `χ^I_{b_{X,I},L_X} ▷ R_X` (`braidUnitZetaChi X`, the composition constraint of
`− ⊗ I`), then `Φ_X ▷ R_X`, then `R_{R_X}` (the pseudonaturality 2-cell of `R` at `R_X`). The mirror of
`braidUnitUPsiIso`. -/
def braidUnitZetaPsiIso :
    runit (X ⊗ unitObj B) ≫ (braid X (unitObj B) ≫ lunit X) ≅ runit (X ⊗ unitObj B) ≫ runit X :=
  (runitNat (braid X (unitObj B) ≫ lunit X)).symm ≪⊗≫
  whiskerRightIso (braidUnitZetaChi X) (runit X) ≪⊗≫
  whiskerRightIso (braidUnitZetaPhiIso X) (runit X) ≪⊗≫
  runitNat (runit X)

/-- The 2-cell `Ψ_X` of the node: the `hom` of `braidUnitZetaPsiIso X`. -/
abbrev braidUnitZetaPsi :
    runit (X ⊗ unitObj B) ≫ (braid X (unitObj B) ≫ lunit X) ⟶ runit (X ⊗ unitObj B) ≫ runit X :=
  (braidUnitZetaPsiIso X).hom

end Psi

section Zeta

variable (X : B)

/-- `ζ_X : b_{X,I} ⊙ L_X ≅ R_X` (DAG node `lem_braiding_unit_modifications` (c), proof step 6; claim (D1),
the invertibility of `ζ_X`): the left cancellation `R_{X⊗I} \ Ψ_X` of `Ψ_X` along the equivalence 1-cell
`R_{X⊗I} : (X ⊗ I) ⊗ I → X ⊗ I` with adjoint inverse `R^•_{X⊗I}` and counit `ε^R_{X⊗I}`
(`Bicategory.leftCancelIso`, DAG node `lem_whisker_cancel_equivalence` (a)). The mirror of
`braidUnitUIso` (which cancels `L_{I⊗X}`). -/
def braidUnitZetaIso : braid X (unitObj B) ≫ lunit X ≅ runit X :=
  Bicategory.leftCancelIso (e := runit (X ⊗ unitObj B)) (e' := runitInv (X ⊗ unitObj B))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (X ⊗ unitObj B)) (braidUnitZetaPsiIso X)

/-- The 2-cell `ζ_X : b_{X,I} ⊙ L_X ⇒ R_X` of the node (claim (D1)): the `hom` of `braidUnitZetaIso X`. -/
abbrev braidUnitZeta : braid X (unitObj B) ≫ lunit X ⟶ runit X :=
  (braidUnitZetaIso X).hom

/-- `ζ_X` written out (DAG node `lem_braiding_unit_modifications` (c)): `l°⁻¹ ≫ ((ε^R_{X⊗I})⁻¹ ▷ (b_{X,I} ⊙ L_X))
≫ a° ≫ (R^•_{X⊗I} ◁ Ψ_X) ≫ a°⁻¹ ≫ (ε^R_{X⊗I} ▷ R_X) ≫ l°`, by definition of `leftCancel`. -/
theorem braidUnitZeta_eq :
    braidUnitZeta X =
      (λ_ (braid X (unitObj B) ≫ lunit X)).inv ≫
        (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (X ⊗ unitObj B)).inv ▷
          (braid X (unitObj B) ≫ lunit X) ≫
        (α_ (runitInv (X ⊗ unitObj B)) (runit (X ⊗ unitObj B)) (braid X (unitObj B) ≫ lunit X)).hom ≫
        runitInv (X ⊗ unitObj B) ◁ braidUnitZetaPsi X ≫
        (α_ (runitInv (X ⊗ unitObj B)) (runit (X ⊗ unitObj B)) (runit X)).inv ≫
        (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (X ⊗ unitObj B)).hom ▷ runit X ≫
        (λ_ (runit X)).hom :=
  rfl

end Zeta

section Naturality

variable {X X' : B} (f : X ⟶ X')

/-- The modification axiom of `Φ_X : (b_{X,I} ⊗ I) ⊙ (L_X ⊗ I) ⇒ R_X ⊗ I` at `f : X ⟶ X'` (DAG node
`lem_braiding_unit_modifications`, step 7, at one 1-cell): `IsModif` from the naturality square
`compNat (whiskerNatRight b_{(f,𝟙 I)} (𝟙 I)) (whiskerNatRight L_f (𝟙 I))` of `(b ⊗ I) ⊙ (L ⊗ I)` to the square
`whiskerNatRight R_f (𝟙 I)` of `R ⊗ I`. Each of `Φ1`-`Φ10` is a basic cell of
`Cattrace.Bicategory.Monoidal.ModificationAxioms` whiskered (`IsModif.whiskerLeft`/`whiskerRight` of
`assocUnit_isModif` and `assocCounit_isModif` at `(𝟙 I, f, 𝟙 I)`; `whiskerLeftEquivUnit_isModif` of
`braidUnit_isModif f (𝟙 I)`; `hexR_isModif f (𝟙 I) (𝟙 I)`; `leftTwoUnitor_isModif` at `(f, 𝟙 I)` and
`(𝟙 I, f)`; `lunitNat_interchange` at `b^•_{(f,𝟙 I)}`; `braidNat_interchange` at `(r°_f ; l°⁻¹_f, L_{𝟙 I})`;
`braidUnit_isModif`; `middleTwoUnitor_isModif f (𝟙 I)`), and the ten junctions of `≪⊗≫` are closed by
coherence (`IsModif.bicategoricalIsoComp`, `bicategory`). The mirror of `braidUnitUPhi_isModif`
(`BraidingUnit`), cell for cell. -/
theorem braidUnitZetaPhi_isModif :
    IsModif (compNat (whiskerNatRight (braidNat f (𝟙 (unitObj B))) (𝟙 (unitObj B)))
        (whiskerNatRight (lunitNat f) (𝟙 (unitObj B))))
      (whiskerNatRight (runitNat f) (𝟙 (unitObj B))) (braidUnitZetaPhi X') (braidUnitZetaPhi X) := by
  have hηa := assocUnit_isModif (𝟙 (unitObj B)) f (𝟙 (unitObj B))
  have hεa := assocCounit_isModif (𝟙 (unitObj B)) f (𝟙 (unitObj B))
  have hηb := braidUnit_isModif f (𝟙 (unitObj B))
  have hR := hexR_isModif f (𝟙 (unitObj B)) (𝟙 (unitObj B))
  have hlt₁ := leftTwoUnitor_isModif f (𝟙 (unitObj B))
  have hlt₂ := leftTwoUnitor_isModif (𝟙 (unitObj B)) f
  have hμ := middleTwoUnitor_isModif f (𝟙 (unitObj B))
  have hη' := whiskerLeftEquivUnit_isModif (braidUnit_isModif f (𝟙 (unitObj B))) (unitObj B)
  have hL₆ := lunitNat_interchange (braidInvNat f (𝟙 (unitObj B)))
  have hb₈ := braidNat_interchange (ρ_ f ≪≫ (λ_ f).symm) (lunitNat (𝟙 (unitObj B)))
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb₈
  unfold braidUnitZetaPhi braidUnitZetaPhiIso
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    ((hηa.whiskerLeft (whiskerNatRight (braidNat f (𝟙 (unitObj B))) (𝟙 (unitObj B)))).whiskerRight
      (whiskerNatRight (lunitNat f) (𝟙 (unitObj B)))) ?_ (IsModif.bicategoricalIsoComp
    (((hη'.whiskerLeft (assocNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))).whiskerLeft
      (whiskerNatRight (braidNat f (𝟙 (unitObj B))) (𝟙 (unitObj B)))).whiskerRight
      (compNat (assocInvNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))
        (whiskerNatRight (lunitNat f) (𝟙 (unitObj B))))) ?_ (IsModif.bicategoricalIsoComp
    (hR.symm.whiskerRight (compNat (whiskerNatLeft (𝟙 (unitObj B)) (braidInvNat f (𝟙 (unitObj B))))
      (compNat (assocInvNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))
        (whiskerNatRight (lunitNat f) (𝟙 (unitObj B)))))) ?_ (IsModif.bicategoricalIsoComp
    (((hlt₁.whiskerLeft (assocInvNat (𝟙 (unitObj B)) f (𝟙 (unitObj B)))).whiskerLeft
      (whiskerNatLeft (𝟙 (unitObj B)) (braidInvNat f (𝟙 (unitObj B))))).whiskerLeft
      (hexRSrcNat f (𝟙 (unitObj B)) (𝟙 (unitObj B)))) ?_ (IsModif.bicategoricalIsoComp
    (((hεa.whiskerRight (lunitNat (f ⊗ₘ 𝟙 (unitObj B)))).whiskerLeft
      (whiskerNatLeft (𝟙 (unitObj B)) (braidInvNat f (𝟙 (unitObj B))))).whiskerLeft
      (hexRSrcNat f (𝟙 (unitObj B)) (𝟙 (unitObj B)))) ?_ (IsModif.bicategoricalIsoComp
    (hL₆.whiskerLeft (hexRSrcNat f (𝟙 (unitObj B)) (𝟙 (unitObj B)))) ?_ (IsModif.bicategoricalIsoComp
    ((hlt₂.symm.whiskerRight (braidInvNat f (𝟙 (unitObj B)))).whiskerLeft
      (compNat (assocNat f (𝟙 (unitObj B)) (𝟙 (unitObj B)))
        (braidNat f (𝟙 (unitObj B) ⊗ₘ 𝟙 (unitObj B))))) ?_ (IsModif.bicategoricalIsoComp
    ((hb₈.symm.whiskerRight (braidInvNat f (𝟙 (unitObj B)))).whiskerLeft
      (assocNat f (𝟙 (unitObj B)) (𝟙 (unitObj B)))) ?_ (IsModif.bicategoricalIsoComp
    (hηb.symm.whiskerLeft (compNat (assocNat f (𝟙 (unitObj B)) (𝟙 (unitObj B)))
      (whiskerNatLeft f (lunitNat (𝟙 (unitObj B)))))) ?_ (IsModif.bicategoricalIsoComp
    hμ.symm ?_ (IsModif.id _)))))))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexRSrcNat, hexRTgtNat, leftTwoUnitorSrcNat,
      leftTwoUnitorTgtNat, middleTwoUnitorSrcNat, middleTwoUnitorTgtNat]
    bicategory

/-- The modification axiom of `Ψ_X : R_{X⊗I} ⊙ (b_{X,I} ⊙ L_X) ⇒ R_{X⊗I} ⊙ R_X` at `f : X ⟶ X'`: `IsModif`
from `compNat R_{f ⊗ 𝟙 I} σ_f` to `compNat R_{f ⊗ 𝟙 I} τ_f`, `σ_f = compNat b_{(f,𝟙 I)} L_f` and `τ_f = R_f`
the squares of `(b ∘ (1_B, I)) ⊙ L` and `R`. The four factors: the inverse interchanger of `R` with `σ_f`
(`runitNat_interchange`, `IsModif.symm`), the composition constraint of `− ⊗ I` (`IsModif.mapComp`
with `postNat_tensorRight`), `Φ ▷ R_X` (`braidUnitZetaPhi_isModif`), the interchanger of `R` with `τ_f`.
The mirror of `braidUnitUPsi_isModif`. -/
theorem braidUnitZetaPsi_isModif :
    IsModif (compNat (runitNat (f ⊗ₘ 𝟙 (unitObj B))) (compNat (braidNat f (𝟙 (unitObj B))) (lunitNat f)))
      (compNat (runitNat (f ⊗ₘ 𝟙 (unitObj B))) (runitNat f)) (braidUnitZetaPsi X') (braidUnitZetaPsi X) := by
  have h1 := (runitNat_interchange (compNat (braidNat f (𝟙 (unitObj B))) (lunitNat f))).symm
  have h2 : IsModif
      (compNat (whiskerNatRight (compNat (braidNat f (𝟙 (unitObj B))) (lunitNat f)) (𝟙 (unitObj B)))
        (runitNat f))
      (compNat (compNat (whiskerNatRight (braidNat f (𝟙 (unitObj B))) (𝟙 (unitObj B)))
        (whiskerNatRight (lunitNat f) (𝟙 (unitObj B)))) (runitNat f))
      ((braidUnitZetaChi X').hom ▷ runit X') ((braidUnitZetaChi X).hom ▷ runit X) := by
    have h := (IsModif.mapComp (tensorRight (unitObj B)) (braidNat f (𝟙 (unitObj B)))
      (lunitNat f)).whiskerRight (runitNat f)
    rw [postNat_tensorRight, postNat_tensorRight, postNat_tensorRight] at h
    exact h
  have h3 := (braidUnitZetaPhi_isModif f).whiskerRight (runitNat f)
  have h4 := runitNat_interchange (runitNat f)
  unfold braidUnitZetaPsi braidUnitZetaPsiIso
  refine IsModif.bicategoricalIsoComp h1 ?_ (IsModif.bicategoricalIsoComp h2 ?_
    (IsModif.bicategoricalIsoComp h3 ?_ h4))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

end Naturality

/-- Claim (D1) of DAG node `lem_braiding_unit_modifications`, the modification axiom: the family
`ζ = (ζ_X)_X` is a modification `(b ∘ (1_B, I)) ⊙ L ⇛ R` between the pseudonatural transformations
`⊗ ∘ (1_B, I) ⇒ 1_B`, i.e. for every `f : X ⟶ X'`, `((f ⊗ I) ◁ ζ_{X'}) ≫ R_f = σ_f ≫ (ζ_X ▷ f)`, where
`σ_f = compNat (braidNat f (𝟙 I)) (lunitNat f) : (f ⊗ I) ⊙ (b_{X',I} ⊙ L_{X'}) ≅ (b_{X,I} ⊙ L_X) ⊙ f` is the
naturality isomorphism of the composite transformation `(b ∘ (1_B, I)) ⊙ L` (components `b_{X,I} ⊙ L_X`,
the pre-whiskering of `b` with `X ↦ (X, I)` composed with `L`, as Mathlib's `StrongTrans.vcomp` composes
naturality cells; `def_pseudonatural_transformation_whisker`), stated as the 2-unitor axioms of
`Cattrace.MonoidalBicategory` are and as `braidUnitU_naturality` of `BraidingUnit` is. With it, `ζ` is an
invertible modification (its components `braidUnitZetaIso X` are isomorphisms; DAG node
`mathlib_invertible_modification`).

**Proof** (step 7 of the node, the mirror of step 7 of `lem_braiding_unit`, carried out at the one
1-cell `f` with the calculus of `Cattrace.Bicategory.ComponentModification` instead of in
`Bicat_ps(B, B)`, whose transformations the composites do not typecheck as; see "Design"). The claim is
`IsModif σ_f τ_f ζ_{X'} ζ_X` with `σ_f = compNat (braidNat f (𝟙 I)) (lunitNat f)` and `τ_f = runitNat f`.
(i) `Φ` satisfies the axiom from `compNat (whiskerNatRight b_{(f,𝟙 I)} (𝟙 I)) (whiskerNatRight L_f (𝟙 I))`
to `whiskerNatRight R_f (𝟙 I)` (`braidUnitZetaPhi_isModif`): each `Φk` is a basic cell whiskered, and the
basic cells satisfy the axiom by `Cattrace.Bicategory.Monoidal.ModificationAxioms`: `Φ1` by the unit
`η^a` of `a` (`assocUnit_isModif`), `Φ2` by the unit of the whiskered equivalence `I ⊗ b`
(`whiskerLeftEquivUnit_isModif` applied to `braidUnit_isModif`), `Φ3` by `R` (`hexR_isModif`), `Φ4`, `Φ7`
by `λ` (`leftTwoUnitor_isModif`), `Φ5` by the counit `ε^a` (`assocCounit_isModif`), `Φ6` by the
interchanger of `L` with `b^•_{(f,𝟙 I)}` (`lunitNat_interchange`), `Φ8` by the interchanger of `b` with
the square `(r° ; l°⁻¹, L_{𝟙 I})` (`braidNat_interchange`), `Φ9` by `η^b` (`braidUnit_isModif`), `Φ10` by
`μ` (`middleTwoUnitor_isModif`); whiskering transports the axiom (`IsModif.whiskerLeft`,
`IsModif.whiskerRight`), and the structural 2-cells that `≪⊗≫` inserts between consecutive factors
satisfy it between the two nestings of the naturality squares by coherence
(`IsModif.bicategoricalIsoComp`, the `bicategory` tactic). (ii) `Ψ` satisfies the axiom from
`compNat R_{f⊗I} σ_f` to `compNat R_{f⊗I} τ_f` (`braidUnitZetaPsi_isModif`): its four factors are the
inverse interchanger of `R` with `σ_f` (`runitNat_interchange`), the composition constraint `χ^I` of
`− ⊗ I` (`IsModif.mapComp`, with `postNat_tensorRight`), `Φ ▷ R_X` by (i), and the interchanger of `R`
with `τ_f`. (iii) `ζ_X = R_{X⊗I} \ Ψ_X` is the seven-factor cancellation, and `IsModif.leftCancel`
transports the axiom along it, given that the counit `ε^R` of `R` at `f ⊗ₘ 𝟙 I` satisfies it
(`runitCounit_isModif`). ∎ -/
theorem braidUnitZeta_naturality {X X' : B} (f : X ⟶ X') :
    (f ⊗ₘ 𝟙 (unitObj B)) ◁ braidUnitZeta X' ≫ (runitNat f).hom =
      (compNat (braidNat f (𝟙 (unitObj B))) (lunitNat f)).hom ≫ braidUnitZeta X ▷ f :=
  IsModif.leftCancel (runitNat (f ⊗ₘ 𝟙 (unitObj B)))
    ((runitEquiv B).inv.naturality (f ⊗ₘ 𝟙 (unitObj B)))
    (runitCounit_isModif (f ⊗ₘ 𝟙 (unitObj B))) (braidUnitZetaPsi_isModif f)

end Cattrace.BraidedMonoidalBicategory
