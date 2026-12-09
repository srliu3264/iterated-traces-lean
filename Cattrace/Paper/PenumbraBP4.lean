import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Penumbra axiom (P4) for the functors and maps of Theorem 6.18

DAG node `lem_penumbra_B_P4`. Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Theorem 6.18, lines 1262-1264 ("the
required commutative diagrams follow from conditions on the bicategory and the triangle identities in
Figures `fig:coeval_1_cell` and `fig:coeval_1_cell_2`"); the equation is the fourth square (second row,
right) of the figure `def:penumbra`, lines 840-848 (PDF Figure 6.1, p. 17), numbered (P4) as in
`def_penumbra`:

`(λ_⟩⟨ ⊗ id) ; λ_⟩⟩ = a_T ; (id ⊗ λ_⟨⟩) ; λ_⟩⟩ ; ⟨a_B⁻¹⟩⟩ : (⟨⟨P⟩⟩ ⊗ ⟨⟨N⟩) ⊗ ⟨M⟩ → ⟨(P ⊙ N) ⊙ M⟩⟩`,

with `λ_⟩⟨` (`lambda_dsh`) at `(P, N)`, the first `λ_⟩⟩` (`lambda_esh`) at `(P ⊙ N, M)`, `λ_⟨⟩` (`lambda_sh`)
at `(N, M)`, the second `λ_⟩⟩` at `(P, N ⊙ M)` and `a_B⁻¹ : P ⊙ (N ⊙ M) → (P ⊙ N) ⊙ M` the associator of
`B(A, A)` carried by `⟨−⟩⟩`.

## Setting

`B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`), `data : ∀ A, TwoDualizableData A`
the chosen 2-dualizability data of every 0-cell (Definitions 6.4 and 6.16 in the form of condition (3) of
`def_2_dualizable`: `A* = (data A).dual`, `C`, `E`, the dual pairs `C ⊣ C*`, `E ⊣ E*`), the four functors
`⟨−⟩ = PenumbraFunctorsB.sh data`, `⟨⟨−⟩⟩ = dsh`, `⟨⟨−⟩ = csh`, `⟨−⟩⟩ = esh : B(A, A) ⥤ B(I, I)`
(`Cattrace.Paper.PenumbraFunctorsB`, DAG node `def_penumbra_functors_B`) and the three structure maps that
enter, `PenumbraMapsB.lambda_dsh data`, `lambda_esh data`, `lambda_sh data` (`Cattrace.Paper.PenumbraMapsB`,
DAG node `def_penumbra_maps_B`: items (E), (G), (I), each `P_C` on the pair `C* ⊙ C`, the unitor removing the
unit 1-cell it leaves, the merging `φ = tensorRightMerge` along the unit strand, and for `λ_esh` the
pseudonaturality 2-cell `β = b_{(U,−)}⁻¹` of the braiding, the syllepsis `ν_{A*,A}` and the unitor `l_E`).

The value category is `T = B(I, I) = (unitObj B ⟶ unitObj B)` with the monoidal structure `⊗ = ≫`,
`𝟙_ T = 𝟙 I`, associator and unitors those of `B` (DAG node `def_unit_endomorphism_category`; the scoped
instance `Cattrace.EndMonoidal.endMonoidalCategory` of `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`,
the one `PenumbraMapsB` checks its field shapes against). The theorem is stated in **exactly the shape of
the field `associativity_esh` of `Cattrace.Penumbra B (I ⟶ I)`** for the functors of `PenumbraFunctorsB`
and the maps of `PenumbraMapsB` at `data`, so that the `Penumbra` structure of Theorem 6.18
(`thm_monoidal_to_umbra`) takes it as that field in one application:
`associativity_esh := PenumbraFunctorsB.associativity_esh data`. The monoidal `▷`, `◁`, `α_` are those of `T`
(the section opens `MonoidalCategory` and not `Bicategory`, so the notations are unambiguous; under the
`EndMonoidal` instance they are the bicategory's whiskerings and associator on `I ⟶ I`, by `rfl`); the
associator of `B(A, A)` is written by name, `Bicategory.associator P N M`, as `Cattrace.Penumbra` does.

## Proof (the node's ten steps)

Both sides are 2-cells `S ⇒ Tgt` of `B(I, I)`, `S = E* ⊙ b' ⊙ X_P ⊙ C* ⊙ C ⊙ X_N ⊙ C* ⊙ C ⊙ X_M ⊙ b ⊙ E`
(pair 1 the `C* ⊙ C` between `X_P` and `X_N`, pair 2 the one between `X_N` and `X_M`), `Tgt = E* ⊙ Y_{(P⊙N)⊙M} ⊙ E`,
with `X_f = f ⊗ U_{A*}`, `Y_f = U_{A*} ⊗ f`, `b = b_{A,A*}`, `b' = b_{A*,A}`. (1) Conventions: the associators of
`B` are inserted where typing requires and are natural (`mathlib_bicategory_coherence`); the unit 1-cell left by
`P_C` is removed by the left unitor of the block to its right (`def_penumbra_maps_B`, choice (c)). (2) The maps
as composites: `λ_dsh(f,g) = [P_C] ; [u] ; [φ_{f,g}]`, `λ_sh(f,g) = [P_C] ; [u] ; [φ_{f,g}]`,
`λ_esh(f,g) = [P_C] ; [u] ; [φ_{f,g}] ; [β_{f⊙g}] ; [ν] ; [u']`, and `⟨a_B⁻¹⟩⟩ = E* ◁ ((1_U ⊗ a⁻¹_{P,N,M}) ▷ E)`.
(3) LHS `= [P_C on pair 1] ; [u₁] ; [φ_{P,N}] ; [P_C on pair 2] ; [u₂] ; [φ_{P⊙N,M}] ; [β_{(P⊙N)⊙M}] ; [ν] ; [u₃]`,
RHS `= a_T ; [P_C on pair 2] ; [u₂] ; [φ_{N,M}] ; [P_C on pair 1] ; [u₁] ; [φ_{P,N⊙M}] ; [β_{P⊙(N⊙M)}] ; [ν] ; [u₃] ; [⟨a_B⁻¹⟩⟩]`.
(4), (5) Interchange law (`mathlib_whisker_exchange`): the two `P_C` act on disjoint pairs and commute with the
cells on the other factors, so both sides begin with `Π = [P_C on pair 1] ; [P_C on pair 2]`; `a_T` is an
associator of `B`, absorbed. (6) The unitors `u₁`, `u₂` commute likewise, so both sides begin with
`Υ = Π ; [u₁] ; [u₂] : S ⇒ E* ⊙ b' ⊙ X_P ⊙ X_N ⊙ X_M ⊙ b ⊙ E`. (7) `⟨a_B⁻¹⟩⟩` is moved inward past `ν` and `u₃`
(disjoint factors). (8) Naturality of the pseudonaturality 2-cell of `b` in 2-cells
(`StrongTrans.naturality_naturality`, `lem_braiding_naturality_2cell_natural`) at `(1_U, a⁻¹_{P,N,M})`:
`β_{P⊙(N⊙M)} ; ((1_U ⊗ a⁻¹) ▷ b') = (b' ◁ (a⁻¹ ⊗ 1_U)) ; β_{(P⊙N)⊙M}`, which turns `⟨a_B⁻¹⟩⟩` into
`a⁻¹_{P,N,M} ⊗ 1_U` on `X_{P⊙(N⊙M)}` before `β`. (9) What remains differs only in the middle:
`Φ_L = (φ_{P,N} ▷ X_M) ; φ_{P⊙N,M}` against `Φ_R = a_{X_P,X_N,X_M} ; (X_P ◁ φ_{N,M}) ; φ_{P,N⊙M} ; (a⁻¹_{P,N,M} ⊗ 1_U)`,
both `(X_P ⊙ X_N) ⊙ X_M ⇒ X_{(P⊙N)⊙M}`; they are equal by `lem_tensor_interchange_unit_strand_assoc`
(`Cattrace.MonoidalBicategory.tensorRightMerge_assoc` with `(f, g, h) = (P, N, M)`, `Z = A*`). (10) Hence
LHS = RHS, which is (P4). No triangle identity of `C ⊣ C*` or `E ⊣ E*`, no braiding or symmetry axiom and no
unit constraint of `⊗` is used; the syllepsis appears identically on both sides.

## The Lean proof

Steps (3)-(9) use nothing of the meaning of the nine atomic 2-cells beyond (8) and (9), so they are proved
once for arbitrary 1-cells and 2-cells of the right types, `Cattrace.associativity_esh_core` (section `Core`,
in a bare bicategory), from two hypotheses `H1` (= step (9), `tensorRightMerge_assoc`) and `H2` (= step (8),
`braidNat_natural_inv`); its coherence steps are closed by the `bicategory` tactic and its interchanges by
`Bicategory.whisker_exchange`. `Cattrace.TwoDualizableData.associativity_esh_bicat` unfolds the maps
(`lambdaDsh`, `lambdaEsh`, `lambdaSh`, `sh_obj`, `dsh_obj`, `csh_obj`, `esh_map`), instantiates the core at
`d.coevCounit`, the `tensorRightMerge`s, `(braidNat (𝟙 A*) _).inv`, `(syllepsis A* A).hom` and the two
`(tensorFun B).map₂` forms of `a⁻¹_{P,N,M}`, and matches both sides by coherence; the main theorem is that
lemma at `data A` (the monoidal `▷`, `◁`, `α_` of `T` are the bicategory's by `rfl`).
-/

universe w v u

open CategoryTheory

namespace Cattrace

/-! ## The abstract core: two cancellations and three merges, in either order

The equation (P4), once the maps are unfolded, involves the word
`S = E* ⊙ b' ⊙ X_P ⊙ C* ⊙ C ⊙ X_N ⊙ C* ⊙ C ⊙ X_M ⊙ b ⊙ E` and nine atomic 2-cells: `P_C` twice (on the two
pairs `C* ⊙ C`), the merges `φ`, the pseudonaturality cell `β`, the syllepsis `ν`, and on the right side
the associator of `B(A, A)` carried by `⟨−⟩⟩`. Nothing of their meaning is used except two identities:
the associativity of the merges (`H1`, `lem_tensor_interchange_unit_strand_assoc`) and the naturality of
`β` in 2-cells (`H2`, `lem_braiding_naturality_2cell_natural`). So the computation is stated and proved
for arbitrary 1-cells and 2-cells of the right types (`associativity_esh_core`), and instantiated
afterwards; the `bicategory` tactic supplies every coherence isomorphism between two bracketings of
the same word, and `whisker_exchange` every interchange of two cells acting on disjoint blocks. -/

section Core

variable {B : Type u} [Bicategory.{w, v} B]

open Bicategory

/-- The abstract form of (P4) (the node's steps 3-9). In a bicategory, for 0-cells `I`, `Q`, `R`, 1-cells
`Es : I → R`, `b' : R → Q`, `Cs : Q → I`, `C : I → Q`, `b : Q → R`, `E : R → I`, endo-1-cells
`XP, XN, XM, XPN, XNM, XPNM', XPNM : Q → Q` and `YPNM', YPNM : R → R`, and 2-cells `pc : Cs ⊙ C ⇒ U_Q` (the
evaluation `P_C`), `φPN : XP ⊙ XN ⇒ XPN`, `φNM : XN ⊙ XM ⇒ XNM`, `φPN_M : XPN ⊙ XM ⇒ XPNM`,
`φP_NM : XP ⊙ XNM ⇒ XPNM'` (the merges), `a'' : XPNM' ⇒ XPNM`, `a' : YPNM' ⇒ YPNM` (the two forms of the
associator of `B(A, A)` on the strand), `β : b' ⊙ XPNM ⇒ YPNM ⊙ b'`, `β' : b' ⊙ XPNM' ⇒ YPNM' ⊙ b'` (the
pseudonaturality cells of `b'`), `ν : b' ⊙ b ⇒ U_R` (the syllepsis), satisfying

* `H1` (associativity of the merges, `tensorRightMerge_assoc`):
  `(φPN ▷ XM) ; φPN_M = a ; (XP ◁ φNM) ; φP_NM ; a''`;
* `H2` (naturality of `β` in 2-cells, `braidNat_natural_inv`): `(b' ◁ a'') ; β = β' ; (a' ▷ b')`;

the two composites `S ⇒ Es ⊙ YPNM ⊙ E` of the statement agree. The left side is `λ_dsh(P,N) ▷ ⟨M⟩ ; λ_esh(P⊙N,M)`
unfolded (`pc` on pair 1, `φPN`, `pc` on pair 2, `φPN_M`, `β`, `ν`), the right side
`a_T ; (⟨⟨P⟩⟩ ◁ λ_sh(N,M)) ; λ_esh(P,N⊙M) ; ⟨a_B⁻¹⟩⟩` unfolded (`pc` on pair 2, `φNM`, `pc` on pair 1, `φP_NM`, `β'`,
`ν`, `a'`), with `⊗≫` inserting the unitors that remove the unit 1-cells left by `pc` and `ν` and the
associators between bracketings.

**Proof.** Both sides are brought to the common form
`pc₁ ; pc₂ ; (XP ◁ φNM) ; φP_NM ; a'' ; β ; ν` (whiskered into the word): on the left, `φPN` is interchanged
with `pc₂` (they act on disjoint blocks: `whisker_exchange`), then `(φPN ▷ XM) ; φPN_M` is replaced by `H1`;
on the right, `φNM` is interchanged with `pc₁`, then `pc₂` with `pc₁`, then `a'` with `ν`, and `β' ; (a' ▷ b')`
is replaced by `H2`. Every other step is a change of bracketing or of the place of a unitor, i.e. coherence
of `B` (`bicategory`). -/
theorem associativity_esh_core {I Q R : B} (Es : I ⟶ R) (b' : R ⟶ Q) (Cs : Q ⟶ I) (C : I ⟶ Q)
    (b : Q ⟶ R) (E : R ⟶ I) {XP XN XM XPN XNM XPNM' XPNM : Q ⟶ Q} {YPNM' YPNM : R ⟶ R}
    (pc : Cs ≫ C ⟶ 𝟙 Q) (φPN : XP ≫ XN ⟶ XPN) (φNM : XN ≫ XM ⟶ XNM) (φPN_M : XPN ≫ XM ⟶ XPNM)
    (φP_NM : XP ≫ XNM ⟶ XPNM') (a'' : XPNM' ⟶ XPNM) (a' : YPNM' ⟶ YPNM)
    (β : b' ≫ XPNM ⟶ YPNM ≫ b') (β' : b' ≫ XPNM' ⟶ YPNM' ≫ b') (ν : b' ≫ b ⟶ 𝟙 R)
    (H1 : φPN ▷ XM ≫ φPN_M = (α_ XP XN XM).hom ≫ XP ◁ φNM ≫ φP_NM ≫ a'')
    (H2 : b' ◁ a'' ≫ β = β' ≫ a' ▷ b') :
    𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
      Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
      Es ◁ (b' ◁ (φPN ▷ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))) ⊗≫
      Es ◁ (b' ◁ (XPN ◁ (pc ▷ (XM ≫ (b ≫ E))))) ⊗≫
      Es ◁ (b' ◁ (φPN_M ▷ (b ≫ E))) ⊗≫
      Es ◁ (β ▷ (b ≫ E)) ⊗≫
      Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) =
    𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
      Es ◁ (b' ◁ (XP ◁ (Cs ◁ (C ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))))) ⊗≫
      Es ◁ (b' ◁ (XP ◁ (Cs ◁ (C ◁ (φNM ▷ (b ≫ E)))))) ⊗≫
      Es ◁ (b' ◁ (XP ◁ (pc ▷ (XNM ≫ (b ≫ E))))) ⊗≫
      Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
      Es ◁ (β' ▷ (b ≫ E)) ⊗≫
      Es ◁ (YPNM' ◁ (ν ▷ E)) ⊗≫
      Es ◁ (a' ▷ E) := by
  -- The common form: `pc₁ ; pc₂ ; (XP ◁ φNM) ; φP_NM ; a'' ; β ; ν`.
  have hL :
      𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
        Es ◁ (b' ◁ (φPN ▷ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))) ⊗≫
        Es ◁ (b' ◁ (XPN ◁ (pc ▷ (XM ≫ (b ≫ E))))) ⊗≫
        Es ◁ (b' ◁ (φPN_M ▷ (b ≫ E))) ⊗≫
        Es ◁ (β ▷ (b ≫ E)) ⊗≫
        Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) =
      𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
        Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
        Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
        Es ◁ (b' ◁ (a'' ▷ (b ≫ E))) ⊗≫
        Es ◁ (β ▷ (b ≫ E)) ⊗≫
        Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
    calc
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (φPN ▷ ((Cs ≫ C) ≫ (XM ≫ (b ≫ E))) ≫ XPN ◁ (pc ▷ (XM ≫ (b ≫ E))))) ⊗≫
            Es ◁ (b' ◁ (φPN_M ▷ (b ≫ E))) ⊗≫
            Es ◁ (β ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          bicategory
      -- step 4 of the node: `φPN` and `pc₂` act on disjoint blocks.
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ ((XP ≫ XN) ◁ (pc ▷ (XM ≫ (b ≫ E))) ≫ φPN ▷ (𝟙 Q ≫ (XM ≫ (b ≫ E))))) ⊗≫
            Es ◁ (b' ◁ (φPN_M ▷ (b ≫ E))) ⊗≫
            Es ◁ (β ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          rw [← whisker_exchange]
      -- the merges collected (steps 6, 9).
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
            Es ◁ (b' ◁ ((φPN ▷ XM ≫ φPN_M) ▷ (b ≫ E))) ⊗≫
            Es ◁ (β ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          bicategory
      -- step 9: the associativity of the merges, `H1`.
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
            Es ◁ (b' ◁ (((α_ XP XN XM).hom ≫ XP ◁ φNM ≫ φP_NM ≫ a'') ▷ (b ≫ E))) ⊗≫
            Es ◁ (β ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          rw [H1]
      _ = _ := by bicategory
  have hR :
      𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (Cs ◁ (C ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (Cs ◁ (C ◁ (φNM ▷ (b ≫ E)))))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (pc ▷ (XNM ≫ (b ≫ E))))) ⊗≫
        Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
        Es ◁ (β' ▷ (b ≫ E)) ⊗≫
        Es ◁ (YPNM' ◁ (ν ▷ E)) ⊗≫
        Es ◁ (a' ▷ E) =
      𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
        Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
        Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
        Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
        Es ◁ (b' ◁ (a'' ▷ (b ≫ E))) ⊗≫
        Es ◁ (β ▷ (b ≫ E)) ⊗≫
        Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
    calc
      -- step 5 (first half): `φNM` and `pc₁` act on disjoint blocks.
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (Cs ◁ (C ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ ((Cs ≫ C) ◁ (φNM ▷ (b ≫ E)) ≫ pc ▷ (XNM ≫ (b ≫ E))))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ (β' ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM' ◁ (ν ▷ E)) ⊗≫
            Es ◁ (a' ▷ E) := by
          bicategory
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (Cs ◁ (C ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ ((XN ≫ XM) ≫ (b ≫ E)) ≫ 𝟙 Q ◁ (φNM ▷ (b ≫ E))))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ (β' ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM' ◁ (ν ▷ E)) ⊗≫
            Es ◁ (a' ▷ E) := by
          rw [whisker_exchange]
      -- step 5 (second half): the two `pc` act on disjoint pairs.
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ ((Cs ≫ C) ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))) ≫
              pc ▷ (XN ≫ (𝟙 Q ≫ (XM ≫ (b ≫ E))))))) ⊗≫
            Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ (β' ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM' ◁ (ν ▷ E)) ⊗≫
            Es ◁ (a' ▷ E) := by
          bicategory
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ ((Cs ≫ C) ≫ (XM ≫ (b ≫ E)))) ≫
              𝟙 Q ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E))))))) ⊗≫
            Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ (β' ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM' ◁ (ν ▷ E)) ⊗≫
            Es ◁ (a' ▷ E) := by
          rw [whisker_exchange]
      -- step 7: `a'` moved past `ν` (disjoint blocks).
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
            Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ (β' ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM' ◁ (ν ▷ E) ≫ a' ▷ (𝟙 R ≫ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          bicategory
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
            Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ (β' ▷ (b ≫ E)) ⊗≫
            Es ◁ (a' ▷ ((b' ≫ b) ≫ E) ≫ YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          rw [whisker_exchange]
      -- step 8: the naturality of `β`, `H2`.
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
            Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ ((β' ≫ a' ▷ b') ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          bicategory
      _ = 𝟙 (((Es ≫ (b' ≫ (XP ≫ Cs))) ≫ (C ≫ (XN ≫ Cs))) ≫ (C ≫ (XM ≫ (b ≫ E)))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (pc ▷ (XN ≫ (Cs ≫ (C ≫ (XM ≫ (b ≫ E)))))))) ⊗≫
            Es ◁ (b' ◁ (XP ◁ (XN ◁ (pc ▷ (XM ≫ (b ≫ E)))))) ⊗≫
            Es ◁ (b' ◁ ((XP ◁ φNM) ▷ (b ≫ E))) ⊗≫
            Es ◁ (b' ◁ (φP_NM ▷ (b ≫ E))) ⊗≫
            Es ◁ ((b' ◁ a'' ≫ β) ▷ (b ≫ E)) ⊗≫
            Es ◁ (YPNM ◁ (ν ▷ E)) ⊗≫ 𝟙 (Es ≫ (YPNM ≫ E)) := by
          rw [H2]
      _ = _ := by bicategory
  exact hL.trans hR.symm

end Core

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Bicategory
open scoped CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- (P4) for the data `d` of one 0-cell, in the bicategory's language (`▷`, `◁`, `α_` those of `B` on
`I ⟶ I`, which are the monoidal ones of `T = B(I, I)` by definition): `(λ_dsh(P,N) ▷ ⟨M⟩) ; λ_esh(P⊙N,M) =
a ; (⟨⟨P⟩⟩ ◁ λ_sh(N,M)) ; λ_esh(P,N⊙M) ; ⟨a_B⁻¹⟩⟩`. Proof: unfold the maps (`lambdaDsh`, `lambdaEsh`, `lambdaSh`,
the functor values), bring both sides to the atom sequences of `associativity_esh_core` by coherence
(`bicategory`), and apply the core with `H1 := tensorRightMerge_assoc P N M A*` (the merges are
`tensorRightMerge`) and `H2 := braidNat_natural_inv (𝟙 (𝟙 A*)) (α_ P N M).inv` (`β_f = (braidNat (𝟙 A*) f).inv`,
and `⟨a_B⁻¹⟩⟩ = E* ◁ ((𝟙 ⊗ a⁻¹) ▷ E)`). -/
theorem associativity_esh_bicat (P N M : A ⟶ A) :
    d.lambdaDsh P N ▷ d.sh.obj M ≫ d.lambdaEsh (P ≫ N) M =
      (α_ (d.dsh.obj P) (d.csh.obj N) (d.sh.obj M)).hom ≫ d.dsh.obj P ◁ d.lambdaSh N M ≫
        d.lambdaEsh P (N ≫ M) ≫ d.esh.map (α_ P N M).inv := by
  dsimp only [lambdaDsh, lambdaEsh, lambdaSh, sh_obj, dsh_obj, csh_obj, esh_map]
  refine Eq.trans ?_ (Eq.trans (associativity_esh_core d.evDual (braid d.dual A) d.coevDual d.coev
    (braid A d.dual) d.ev d.coevCounit (tensorRightMerge P N d.dual) (tensorRightMerge N M d.dual)
    (tensorRightMerge (P ≫ N) M d.dual) (tensorRightMerge P (N ≫ M) d.dual)
    ((tensorFun B).map₂ ((α_ P N M).inv ×ₘ 𝟙 (𝟙 d.dual)))
    ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (α_ P N M).inv))
    (braidNat (𝟙 d.dual) ((P ≫ N) ≫ M)).inv (braidNat (𝟙 d.dual) (P ≫ (N ≫ M))).inv
    (syllepsis d.dual A).hom (tensorRightMerge_assoc P N M d.dual)
    (braidNat_natural_inv (𝟙 (𝟙 d.dual)) (α_ P N M).inv)) ?_)
  · bicategory
  · bicategory

end TwoDualizableData

namespace PenumbraFunctorsB

open MonoidalBicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal MonoidalCategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- **Penumbra axiom (P4) for the functors and maps of Theorem 6.18** (DAG node `lem_penumbra_B_P4`;
Campbell–Ponto, proof of Theorem 6.18, lines 1262-1264, and the fourth square of the figure `def:penumbra`,
lines 840-848): for every 0-cell `A` and `P, N, M ∈ B(A, A)`,

`(λ_⟩⟨ ⊗ id_{⟨M⟩}) ; λ_⟩⟩ = a_T ; (id_{⟨⟨P⟩⟩} ⊗ λ_⟨⟩) ; λ_⟩⟩ ; ⟨a_B⁻¹⟩⟩`

as morphisms `(⟨⟨P⟩⟩ ⊗ ⟨⟨N⟩) ⊗ ⟨M⟩ → ⟨(P ⊙ N) ⊙ M⟩⟩` of `T = B(I, I)` (`⊗ = ≫`), with `λ_⟩⟨` at `(P, N)`, the first
`λ_⟩⟩` at `(P ⊙ N, M)`, `λ_⟨⟩` at `(N, M)`, the second `λ_⟩⟩` at `(P, N ⊙ M)`: the field `associativity_esh`
of `Cattrace.Penumbra B (I ⟶ I)` for `PenumbraFunctorsB.sh/dsh/csh/esh data` and `PenumbraMapsB.lambda_* data`,
in exactly that shape (the 1-cells named `P N M` as in the figure and in the field).

Proof (the node's steps, in the module docstring): both sides apply `P_C` on the two pairs `C* ⊙ C` of the
word `(⟨⟨P⟩⟩ ⊙ ⟨⟨N⟩) ⊙ ⟨M⟩` in the two orders (interchange law), remove the two unit 1-cells (unitors, natural),
merge the three factors `X_P, X_N, X_M` along the unit strand `A*` in the two orders — which agree by the
associativity of the interchange 2-cells, `lem_tensor_interchange_unit_strand_assoc`
(`tensorRightMerge_assoc`), the associator `a_B⁻¹` carried by `⟨−⟩⟩` on the right side being moved to the
strand by the naturality of the braiding's pseudonaturality 2-cell `β` in 2-cells
(`lem_braiding_naturality_2cell_natural`) — and finish with the same `β`, `ν_{A*,A}` and `l_E`. -/
theorem associativity_esh {A : B} (P N M : A ⟶ A) :
    PenumbraMapsB.lambda_dsh data P N ▷ (sh data A).obj M ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M =
      (α_ ((dsh data A).obj P) ((csh data A).obj N) ((sh data A).obj M)).hom ≫
        (dsh data A).obj P ◁ PenumbraMapsB.lambda_sh data N M ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) ≫
        (esh data A).map (Bicategory.associator P N M).inv := by
  exact (data A).associativity_esh_bicat P N M

end PenumbraFunctorsB

end Cattrace
