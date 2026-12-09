import Cattrace.Paper.PairSwapStrandTransportDefs
import Cattrace.Paper.PairSwapWordEquation

/-! # The pair swap equals the strand transport: the two claims (lower side)

DAG node `lem_pair_swap_eq_strand_transport`: this is the node's statement module, holding its two theorems
`strandTransport_eq_necklaceRoute` (CLAIM (a)) and `strandTransport_inv_eq_necklaceRouteInv` (CLAIM (b)), text unchanged.
The definitions they are stated with (`strandTransport`, `necklaceRoute`, `necklaceRouteInv`, `sigmaPlus`, `sigmaMinus`,
`kappaCoreLower`, the zigzag exchanges, the five-fold splittings), the table of the node's cells, the import direction and the
proved helpers are in `Cattrace.Paper.PairSwapStrandTransportDefs` (re-cut of 2026-10-30, `dag/README.md` layout rule (1): the
word-equation module `Cattrace.Paper.PairSwapWordEquation` imports the definitions, and the proofs here import the word-equation
module; record `coord/changes/pairswap_defs_recut.md`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **CLAIM (a): the strand transport equals the necklace route**, `τ°_M = τ'_M` as 2-cells `X1 ⇒ X6` of
`B(I, I)` (DAG node `lem_pair_swap_eq_strand_transport`, claim (a); the coherence identity behind
Campbell–Ponto's "commute by the naturality of the monoidal symmetry map and the unit maps", line 1111,
for the unlabeled `γ` of Figure 6.13 and the region `A2 → A3` of Figure 6.15). LEFT: the inner block `T ⊗ 1`
carried around the loop (through the crossing, exchanged at `E'` for `T' ⊗ U`, back through the crossing,
past `M`, exchanged at `C'` for `T ⊗ 1`); RIGHT: the unit box inserted and the block split, the circuit opened
to the necklace `Φ_{A,A}(M, U)`, the two pairs swapped by the braiding with the two syllepsis components of
`Θ_{A,A}`, the necklace closed around the other pair, the unit box removed. No cusp occurs on either side.

**Proof plan** (the node's nine steps, by the G2 worker; the residual word equation is the node
`lem_pair_swap_word_equation`, status blocked).

1. *Gray skeleton.* Every cell is read in the skeleton in which the (E3) cells (`a, L, R` and their
   pseudonaturality 2-cells, units and counits, `π, λ, μ, ρ, υ_I, u, β_I`, hexagon components, unit
   constraints `ι`) are identities, 0-cell tensors are strict and `f ⊗ g = (f ⊗ 1) ⊙ (1 ⊗ g)`; step 8 says
   how each (E3) cell rides along. Elementary cells: the interchangers
   `Σ_{f,g} : (f ⊗ 1) ⊙ (1 ⊗ g) ⇒ (1 ⊗ g) ⊙ (f ⊗ 1)` (the tensorator `χ⁻¹ ; (r° ⊗ l°) ; (l° ⊗ r°)⁻¹ ; χ`; here
   `blockInterchange`, `unitBlockMerge`, `tensorRightMerge`; natural in `f, g` by `lem_tensorator_natural`,
   compatible with `⊙` by `Pseudofunctor.map₂_associator` and the unit axioms, `Σ_{1,g} = Σ_{f,1} = id`); the
   one-sided crossings `β_{f;Y} = b_{(f,U_Y)} = braidNat f (𝟙 Y)`, `β'_{X;g} = b_{(U_X,g)} = braidNat (𝟙 X) g`, with
   `b_{(f,g)}` their pasting (`StrongTrans.naturality_comp`), `β_{f⊙f';Y} = β_{f;Y} ; β_{f';Y}`, `β_{1;Y} = id`
   (`naturality_id`), natural in `f` (`lem_braiding_naturality_2cell_natural`); a crossing of a 1-cell with
   a tensor source or target opened into single-strand crossings by the hexagons
   (`braidNat_tensor_fst_right` etc., `lem_braiding_naturality_tensor_factor`: `β_{f⊗W;Y} = Σ_{f,b_{W,Y}} ; (β_{f;Y} ⊗ W)`
   by `S`, likewise `W ⊗ f` and the second argument by `R`); the YB-cells `b_{(U_X,b_{Y,Z})}`, `b_{(b_{X,Y},U_Z)}`
   (pseudonaturality cells of `b` at braiding 1-cells, related to `R, S` by the braided axioms (3)-(6));
   the syllepsis `ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ⇒ U` with its modification axiom and the
   symmetric axiom as `braidNat_conjugate` writes them. 1-cells (`a := A'`):
   `X1 = C' ⊙ (M⊗a) ⊙ (C'⊗Aa) ⊙ (A⊗E'⊗a) ⊙ b ⊙ E'`, `X6 = C' ⊙ (C'⊗Aa) ⊙ (A⊗E'⊗a) ⊙ (M⊗a) ⊙ b ⊙ E'`, the necklaces
   `Ω = [C'⊗C'] ⊙ (Aa ⊗ M ⊗ a) ⊙ P ⊙ [E'⊗E']` and `Ω' = [C'⊗C'] ⊙ (M ⊗ aAa) ⊙ P ⊙ [E'⊗E']` with
   `[C'⊗C'] = C' ⊙ (Aa ⊗ C')`, `[E'⊗E'] = (E' ⊗ aA) ⊙ E'` and `P = P_{A,A} = b_{AaA,a} = (Aa ⊗ b_{A,a}) ⊙ (A ⊗ b_{a,a} ⊗ A)
   ⊙ (b_{A,a} ⊗ aA)` (`cyclicShift A a A a`, the fourth strand carried to the front). In the skeleton
   `τ° = β_{A⊗E';a} ; β_{C'⊗A;a} ; Σ_{E',E'} ; β'⁻¹_{A;E'⊗a} ; β'⁻¹_{A;a⊗C'} ; Σ_{M,C'} ; Σ_{M,E'} ; Σ_{C',C'}` ((t2) =
   `β_{A⊗E';a} ; β_{C'⊗A;a}` by the compositor axiom, (t3) = `Σ_{E',E'}`, (t4) = `β'⁻¹_{A;E'⊗a} ; β'⁻¹_{A;a⊗C'}`,
   (t5) = `Σ_{M,C'} ; Σ_{M,E'}`, (t6) = `Σ_{C',C'}`); `κ°(M,U) = Σ⁻¹_{C',M⊗a} ; Σ⁻¹_{C',C'} ; β_{A⊗E';a} ; Σ⁻¹_{E',E'}`
   and `κ°(U,M) = Σ⁻¹_{C',C'} ; Σ⁻¹_{M,E'} ; β_{A⊗E';a} ; Σ⁻¹_{E',E'}`;
   `σ(M,U) = b⁻¹_{(C',C')} ; b⁻¹_{(M⊗a,1_{Aa})} ; Θ_{A,A} ; b_{(E',E')}`, `σ(U,M) = b⁻¹_{(C',C')} ; b⁻¹_{(1_{Aa},M⊗a)} ; Θ_{A,A} ;
   b_{(E',E')}`; `Σ^± = id`. Every cell is whiskered by the factors it does not touch.
2. *Reduction of (a) to the open form.* `τ' = κ°(M,U) ; σ(M,U) ; κ°(U,M)⁻¹` in the skeleton and the `κ°` are
   invertible, so (a) ⇔ (a°): `σ(M,U) = σ° := κ°(M,U)⁻¹ ; τ° ; κ°(U,M) : Ω ⇒ Ω'` (close the necklace around
   the inner pair, transport, open). In `σ°` the last `Σ_{C',C'}` of `τ°` and the first `Σ⁻¹_{C',C'}` of
   `κ°(U,M)` are the same cell (t6) in the same whiskering context and cancel; then `Σ_{M,E'}` of (t5) and
   `Σ⁻¹_{M,E'}` of `κ°(U,M)` cancel. Hence `σ° = Σ_{E',E'} ; β⁻¹_{A⊗E';a} ; Σ_{C',C'} ; Σ_{C',M⊗a} ; β_{A⊗E';a} ;
   β_{C'⊗A;a} ; Σ_{E',E'} ; β'⁻¹_{A;E'⊗a} ; β'⁻¹_{A;a⊗C'} ; Σ_{M,C'} ; β_{A⊗E';a} ; Σ⁻¹_{E',E'}`: open the merged
   evaluations and pull the inner `E'` back through the crossing, unmerge the coevaluations and put the
   inner `C'` after `M` (this is `X1`), run the transport, pass `M` over the inner `C'`, push the inner `E'`
   through the crossing and merge the evaluations.
3. *Reduction of (b).* `τ'' = κ°(U,M) ; σ(U,M) ; κ°(M,U)⁻¹`, so (b) ⇔ (b°): `σ(U,M) = (σ°)⁻¹ : Ω' ⇒ Ω`.
   Given (a°), (b°) is equivalent to the involutivity `σ(U,M) = σ(M,U)⁻¹` of the necklace swap (`ν`'s
   modification axiom and the symmetric axiom; `necklaceRouteInv_eq_symm_of_sigma_involutive` below is this
   algebra); the node treats (b°) directly, as (a°) with the roles of the two pairs and the direction of
   the loop exchanged (the mirror in the `⊙`-direction of `B(A, A)`), in steps 4-7.
4. *Shortening by the interchange law.* In `σ°` the second cell `β⁻¹_{A⊗E';a}` and the fifth `β_{A⊗E';a}` act
   on the factors `(A⊗E'⊗a) ⊙ b` at the end of the word, the cells `Σ_{C',C'}`, `Σ_{C',M⊗a}` between them on
   `C', C'⊗Aa, M⊗a` at its beginning; by `whisker_exchange` (twice) the groups commute and the two
   `E'`-crossings cancel: `σ° = Σ_{E',E'} ; Σ_{C',C'} ; Σ_{C',M⊗a} ; β_{C'⊗A;a} ; Σ_{E',E'} ; β'⁻¹_{A;E'⊗a} ;
   β'⁻¹_{A;a⊗C'} ; Σ_{M,C'} ; β_{A⊗E';a} ; Σ⁻¹_{E',E'}` (ten cells; `β_{C'⊗A;a} : (C'⊗A⊗a) ⊙ b_{AaA,a} ⇒ b_{A,a} ⊙
   (a⊗C'⊗A)` turns `P` into the single crossing `b`), and `(σ°)⁻¹` is the ten cells inverted and reversed.
5. *The swap in elementary cells.* (s1) `b_{(C',C')} = [(C'⊗1_I) ◁ β'_{Aa;C'}] ; [β_{C';I} ▷ (C'⊗Aa)]`
   (`naturality_comp` at `(C',C') = (C',1_I) ⊙ (1_{Aa},C')`); `β_{C';I} = b_{(C',1_I)}` is the unit crossing
   (`u_{Aa}`, `β_I`, `υ_I` of `lem_braiding_unit`, `lem_unit_equivalences_agree`: `braidUnitLunitInvIso`,
   `unitorsAgreeIso`; identity in the skeleton), and `β'_{Aa;C'} = (A ⊗ β'_{a;C'}) ; Σ ; (β'_{A;C'} ⊗ a) ; Σ` by the
   hexagon `R` in the second argument (`braidNat_tensor_snd_*`), each `β'` itself the pasting of two
   single-strand crossings `b_{(1,C')}` over `A` then over `a`. (s2) `b_{(M⊗a,1_{Aa})} = Σ_{M,b_{a,Aa}} ; (β_{M;Aa} ⊗ a)`
   (`S`, `braidNat_tensor_fst_right`) with `β_{M;Aa} = (β_{M;A} ⊗ a) ; (A ⊗ β_{M;a})` up to `Σ` (`R`). (s3)
   `Θ_{A,A} = Θ_L ; Θ_R⁻¹` as `cyclicShiftBraid A a A a` constructs it: in the skeleton the hexagon components,
   pentagonators, `a`-cells, units and counits are identities and there remain the YB-cells
   `Y₁ = b_{(U_A, b_{Aa,a})}` (L4) and `Y₂ = b_{(U_A, b_{a,aA})}` (R6), the syllepsis cells `N₁ = A ⊗ ν_{a,Aa}` (L5,
   `whiskerLeftEquivCounit`) and `N₂ = A ⊗ ν_{aA,a}` (R7), and the `b`-cells at associators:
   `Θ_{A,A} = Y₁ ; N₁ ; N₂⁻¹ ; Y₂⁻¹`. (s4) `b_{(E',E')} = [β_{E';aA} ▷ (I⊗E')] ; [… ◁ β'_{I;E'}]` with `β'_{I;E'}` a unit
   crossing and `β_{E';aA} = (β_{E';a} ⊗ A) ; Σ ; (a ⊗ β_{E';A}) ; Σ` (`S`). RESULT: the left side of (a°) is
   `W_L = [unit crossing] ; (A ⊗ β'_{a;C'}) ; Σ ; (β'_{A;C'} ⊗ a) ; Σ ; [Σ_{M,b_{a,Aa}} ; (β_{M;A} ⊗ a) ; Σ ; (A ⊗ β_{M;a})]⁻¹ ;
   Y₁ ; N₁ ; N₂⁻¹ ; Y₂⁻¹ ; (β_{E';a} ⊗ A) ; Σ ; (a ⊗ β_{E';A}) ; Σ ; [unit crossing]`.
6. *The transport in elementary cells.* `β_{C'⊗A;a} = Σ_{C',b_{A,a}} ; (β_{C';a} ⊗ A)` (`S` at `(Aa, A, a)` and
   `(I, A, a)`; `β_{C';a}`: the inner pair born left of `a1` and crossing over it equals born right of it),
   `β'_{A;E'⊗a} = (β'_{A;E'} ⊗ a) ; Σ⁻¹_{b_{A,a},E'}` (`R`), `β'_{A;a⊗C'} = (a ⊗ β'_{A;C'}) ; Σ`,
   `β_{A⊗E';a} = (A ⊗ β_{E';a}) ; Σ_{b_{A,a},E'}`; the interchangers `Σ_{E',E'}` ((t3): the two evaluations
   exchange), `Σ_{C',C'}` ((t6)), `Σ_{C',M⊗a}`, `Σ_{M,C'}` are elementary. RESULT: the right side of (a°) is
   `W_R = Σ_{E',E'} ; Σ_{C',C'} ; Σ_{C',M⊗a} ; Σ_{C',b_{A,a}} ; (β_{C';a} ⊗ A) ; Σ_{E',E'} ; [(β'_{A;E'} ⊗ a) ; Σ⁻¹_{b_{A,a},E'}]⁻¹ ;
   [(a ⊗ β'_{A;C'}) ; Σ]⁻¹ ; Σ_{M,C'} ; (A ⊗ β_{E';a}) ; Σ_{b_{A,a},E'} ; Σ⁻¹_{E',E'}`: only interchangers and the inner
   pair's atoms against single outer strands; no YB-cell, no syllepsis, no `M`-crossing.
7. *The residual.* (a°) in the form `W_L = W_R` and (b°) in the form `W'_L = W_R⁻¹` are exactly the
   statement of `lem_pair_swap_word_equation` (blocked: coherence for symmetric monoidal bicategories with
   generating 1-cells between non-generating 0-cells, which Gurski–Osorno state without proof). The
   expected mechanism: `braidNat_conjugate` (`lem_braiding_naturality_conjugate`: a crossing one way equals
   `ν⁻¹ ;` the inverse crossing the other way `; ν`) turns the wrong-way crossings `β_{M;A}, β_{M;a}, β'` of `W_L`
   around at the cost of exactly the two `ν` that `Θ` supplies, after which the equation is among
   interchangers, consistently oriented crossings and the two YB-cells, governed by the braided axioms
   (3)-(6). Granting it, (a°) and (b°) hold, hence (a) and (b) by steps 2-3.
8. *The fully weak model.* Each (E3) cell rides along by its own axiom: the unit box cells of `Σ^±`
   (`r°, l°, ι`: `map₂_right_unitor`, `map₂_left_unitor`, cancelled in step 2 by coherence); in `κ°` the
   pseudonaturality cells of `L•, R, a, a•` and Stay's `λ, ρ, υ_I` (`k2`-`k20`) cancel in `κ°(M,U)⁻¹ ; … ; κ°(U,M)`
   against their inverses (`whisker_exchange` for disjoint factors, `naturality_naturality` and the
   modification axioms for the same factors); in steps 5-6 the tensorators `χ` and unit constraints `ι`
   (`naturality_comp`, `naturality_id`), the hexagon components, `a`-cells and units/counits as
   `braidNat_tensor_*` list them; in `Θ` its cells as `cyclicShiftBraid` lists them; in (t3), (t6) the unit
   cells at `I`, the three `a`-cells and `π` of Pstrągowski's figures (`zetaEvR`, `zetaEvL`, `zetaCoevL`,
   `zetaCoevR`). None is assumed coherent: each appears with its inverse once the braid words are aligned.
9. *Upper side.* By the mirror dictionary of `def_shadow_functor_either_side` and the transport along
   `b_{(U,M)}` (`lem_braiding_naturality_2cell_natural`); not stated here (`sigmaLower` is lower-side only). -/
theorem strandTransport_eq_necklaceRoute :
    (strandTransport d M).hom = (necklaceRoute d M).hom := by
  simp only [necklaceRoute, sigmaLower_eq_necklaceTransport d M, necklaceTransport, Iso.trans_assoc,
    Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- **CLAIM (b): the inverse of the strand transport equals the necklace route the other way**,
`(τ°_M)⁻¹ = τ''_M` as 2-cells `X6 ⇒ X1` (DAG node `lem_pair_swap_eq_strand_transport`, claim (b)): the
transport the other way around the loop (through `C'` first) equals the necklace route whose swap
`σ_{A,A}(U,M)` has the inner pair of `X6` as its first factor.

**Proof plan**: steps 3, 4 and 7 of the docstring of `strandTransport_eq_necklaceRoute`. `τ'' = κ°(U,M) ;
σ(U,M) ; κ°(M,U)⁻¹` in the skeleton and `(τ°)⁻¹` is `τ°` reversed and inverted, so (b) ⇔ (b°):
`σ(U,M) = (σ°)⁻¹ : Ω' ⇒ Ω`, with `σ(U,M) = b⁻¹_{(C',C')} ; b⁻¹_{(1_{Aa},M⊗a)} ; Θ_{A,A} ; b_{(E',E')}` and, after the
interchange-law shortening of step 4, `(σ°)⁻¹ = Σ_{E',E'} ; β⁻¹_{A⊗E';a} ; Σ⁻¹_{M,C'} ; β'_{A;a⊗C'} ; β'_{A;E'⊗a} ;
Σ⁻¹_{E',E'} ; β⁻¹_{C'⊗A;a} ; Σ⁻¹_{C',M⊗a} ; Σ⁻¹_{C',C'} ; Σ⁻¹_{E',E'}`. Both sides expand into elementary cells as in
steps 5-6 with the box `M` on the other factor (`W'_L = W_R⁻¹`), the second half of `lem_pair_swap_word_equation`.
Alternatively, (b) follows from (a) and the involutivity `σ(U,M) = σ(M,U)⁻¹` of the necklace swap
(`strandTransport_inv_eq_of_sigma_involutive`), which the node does not use. -/
theorem strandTransport_inv_eq_necklaceRouteInv :
    (strandTransport d M).inv = (necklaceRouteInv d M).hom := by
  simp only [necklaceRouteInv, sigmaLower_swap_eq_necklaceTransport_symm d M, necklaceTransport, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl, Iso.symm_hom]

end Core

end ShadowDatum

end Cattrace
