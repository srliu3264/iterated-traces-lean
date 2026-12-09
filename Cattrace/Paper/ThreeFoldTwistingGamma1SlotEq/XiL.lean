import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssembly

/-!
PROOF-ONLY REPLACEMENT (2026-10-27 04:46Z, the left holder): the statement is byte-identical; the proof is `xla_gamma1Slot_xi_of_core d M N P (xla_core d M N P)` from the F7 skeleton `XiLAssembly` (whose `xla_core` is the one remaining sorry of the left Ξ).
# `lem_3_fold_twisting_gamma1_eq_slot`, the `Ξ`-square `gamma1Slot_xi` (statement module `XiL`; G3, a1c63, 2026-10-26 23:15Z)

The one open piece of the closure of `gamma1Slot_eq` after G4's side chains: G3's reduction `gamma1Slot_eq ⇐ (A) ∧ (Ξ) ∧ (B)`
(`lean/.sandbox/G3/ThreeFoldTwistingGamma1SlotEq/Scratch.lean`, 2026-10-25; `gamma1Slot_eq_of_bridges` in the theorem's module) has
(A) = `g1eASideA` and (B) = `g1eBSideB` landed with `openNA := g1eAOpenNA`, `openNB := g1eBOpenNB`; this module states (Ξ) for these
bridges. FROZEN statement, one named `sorry` (§5): a module of its own so that the proof can be farmed out and re-landed proof-only;
the theorem's module (placed downstream of the node modules by the lead and the maintainer) imports it and proves
`gamma1Slot_eq` from it by `gamma1Slot_eq_of_bridges`. Route in the docstring below; the
word-level alignment of the two `Ξ`-chains is `lean/.sandbox/G3/ThreeFoldTwistingGamma1SlotEq/Xi_ALIGNMENT.md` (rule by rule) and
`ALIGNMENT.md` §"What the Ξ-block lemmas absorb".
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **(Ξ) The two `Ξ`-blocks agree across G4's openings**:
`g1eAOpenNA ≪≫ gamma1Xi = gamma1SlotXi Z₁ ≪≫ g1eBOpenNB` as isomorphisms `N(Π_J^Z)(Z₁) ≅ gamma1S4Word55`, where
* `gamma1SlotXi Z₁ = SRC' ⊙ BOXES ◁ (gamma1SlotPiJ_eq ≪≫ slotBraidCompat ≪≫ gamma1SlotPiPrime_eq⁻¹) ▷ SINKS^Z` is the slot program's
  braid comparison `Π_J^Z ≅ Π'^Z` on the 8 strands `X0^Z = [c5A, c5A*, c1A, c1A*, ccA, ccA*, ebA*, ebA]` (the pair `(ccA, c1A*)`
  carrying the slot `T*_A ⊗ U` as one passive strand): `rebr ≪≫ g1sCmpA1-3 ≪≫ (g1sCmpB1-4)⁻¹ ≪≫ rebr`, both words to the Coxeter normal
  form `N` (35 and 61 rule applications: hexagon splits `R`, `S`, interchanges, four syllepsis cancellations, four Yang–Baxter moves);
* `gamma1Xi = SRC' ⊙ BOXES ◁ (gamma1PiJ_eq ≪≫ tenStrandBraidCompat ≪≫ gamma1PiPrime_eq⁻¹) ▷ SINKS` is γ₁'s `Ξ : Π_J ≅ Π'` on the
  10 strands (`E*_8`'s pair `(6 7) = (e8A*, e8A)` inside the bundle `(5 6 7)` that the slot's strand 5 stands for), `lem_3_fold_braid_compat`
  (i): a direct rewriting `Π' → Π_J` in 54 engine operations (`A ≪≫ B ≪≫ C ≪≫ D1 ≪≫ D2 ≪≫ E1 ≪≫ E2 ≪≫ E3`)⁻¹, not a normalization;
* `g1eAOpenNA = g1eABr35 ≪≫ gamma1JStep38-41` (the fused sink `(T*_A ⊗ U) ⊙ (P ⊗ U) ⊙ C*_2` of word 35 opened by `upperTriangleOpen`
  into `E*_8, C*_7, P, C*_2`, then `E*_8` carried backwards past `E_d, C*_a, E_6` and through `β3, β4^Z, β2, β1^Z` — the transports
  `Word.transport` of `E*_8`'s source on the pair strand, which split the bundle and turn `Π_J^Z` into `Π_J` — then past `N, M, C_5, E*_b,
  C_1`; `P` backwards past `C*_7, E_d, C*_a, E_6` and, in γ₁'s Jumps 38-41, across `β3, β4, β2, β1`);
* `g1eBOpenNB = g1eBBr39 ≪≫ gamma1S4Step51-55` (the same opening of word 39's tail, `E*_8` backwards to index 1 through the sink
  slides `s8 … s2` and the crossings `G2^Z`, `G1`, `P` backwards to after `N`, `G1` past `G2a, G2b`, `C*_7`'s slide `s1`).

**Route** (the node's step (3); G3's `Xi_ALIGNMENT.md`). Write both sides as `SRC' ⊙ BOXES ◁ (−) ▷ SINKS`-shaped composites around
the braid words (the carries of `E*_8`, `P`, `C*_7` outside the braid words are interchanges on disjoint factors, `whisker_exchange`,
and the tail openings are common to both sides). Three parts:
(α) **the transports commute with `Ξ^Z`**: the carry of `E*_8`'s source (and of `P`) through the braid letters is `Word.transport f w`
    for the letters `w` of `Π_J^Z` (resp. of `Π'^Z`) and `f` the event on the pair strand; every cell of `slotBraidCompat` is a
    modification or a pseudonaturality 2-cell in the 1-cell on that strand — the bookkeeping cells by `rebr_transport`
    (`ThreeFoldBraidCompat.Words`), the hexagon cells `R`, `S` by `hexagonR_isModif`/`hexagonS_isModif` (`ModificationAxioms`), the
    syllepsis cancellations by `syllepsis_isModif` (`ThreeBlockBraiding`), the `braidNat` cells by `braidNat_natural`, the interchanges by
    `whisker_exchange` — so `transport ; Ξ^Z(after) = Ξ^Z(before) ; transport`, cell by cell along the 96 rules (a `Word.transport`-ladder of
    the kind `TwoHoleTransport.transport₂_hex` / the `g1eAXiSq*` ladders already landed in `SideA`);
(β) **the bundle refinement**: after the transports the slot's strand 5 is the bundle `(5 6 7)`; the cells of the refined `Ξ^Z` on the
    10-strand words are the 8-strand cells with `σ = A ⊗ A*` (the pair) substituted for the hole, `rebr_subst σ` for the bookkeeping cells
    (heterogeneous equality, `eq_of_heq` on the concrete words) and literal equality for the explicit cells (their 1-cell arguments are
    tensor words in the strands);
(γ) **the comparison of the two 10-strand chains** `Π_J → N → Π'` (the refined slot chain, 96 rules) and `(Π' → Π_J)⁻¹`
    (`tenStrandBraidCompat`, 54 operations): both are constraint 2-cells between the same coherence 1-cells `Π_J`, `Π'` of the free
    symmetric monoidal bicategory on the ten strands (no generating 1-cell occurs: `SRC'`, `BOXES`, `SINKS` are outside), hence equal by
    Gurski–Osorno's coherence theorem for symmetric monoidal bicategories (Corollary coherenceset; node `gurski_osorno_cor_coherenceset`,
    status blocked on the human's decision, `coord/HUMAN.md` question 1) — or, without that leaf, by the finite rule-by-rule identification
    of `Xi_ALIGNMENT.md` §2-3: the four syllepsis cancellations and the hexagon splits/merges match pairwise (`B20 ↔ A6`, `B22 ↔ B2`,
    `B32 ↔ C4`, `B55 ↔ D7`; `A1-10 ↔ E1-E3`), the slot's four Yang–Baxter triples against the ten-strand exchange cells `A1`, `D2.3` by the
    hexagon modification axioms (`R` against `S` form) and `rebr_eq_cell`, the `s1`-extraction (`HS` of `s3^Z, s4^Z, s6^Z` at `(5 6)|7`,
    the exchange cells moving `⟦(1 2)▷(5 6)⟧` past `G2a, G2b, s2, G1`, one syllepsis for the `(5 6)`-vs-`9` double crossing) as explicit
    cells, and `rebr` (`rebr_trans/compL/compR/whiskerL/R`, `rebr_eq_cell`) for every interchange run.
Expected axioms of the proof: the standard three, the bookkeeping node (`threeFoldBraid_quasistrictBookkeeping`, `Cell.eval_unique`,
`rebr_subst`, `rebr_transport`), and either the coherence leaf (γ) or nothing more. The right twin is a3502's `gamma1SlotR_xi`
(`lean/.sandbox/G3/xiR/XiR_stmt.lean`, the same route on `g1rA`'s word 46 / `g1rB`'s word 16). -/
theorem gamma1Slot_xi (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eAOpenNA d M N P ≪≫ gamma1Xi d M N P =
      gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ g1eBOpenNB d M N P := by
  exact xla_gamma1Slot_xi_of_core d M N P (xla_core d M N P)

end

end TwoDualizableData

end Cattrace
