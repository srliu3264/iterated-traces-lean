import Cattrace.Paper.PairSwapStrandTransportMirrorDefs
import Cattrace.Paper.PairSwapWordEquationMirror

/-! # The pair swap equals the strand transport, upper side: the two claims (mirror)

DAG node `lem_pair_swap_eq_strand_transport_mirror`: this is the node's statement module, holding its two theorems
`strandTransportMirror_eq_necklaceRouteMirror` (CLAIM (a)) and `strandTransportMirror_inv_eq_necklaceRouteInvMirror`
(CLAIM (b)), text unchanged. The definitions they are stated with (`strandTransportMirror`, `necklaceRouteMirror`,
`necklaceRouteInvMirror`, `sigmaPlusMirror`, `sigmaMinusMirror`, `kappaCoreMirror`, the mirrored zigzag exchanges), the table
of the node's cells, the import direction and the proved helpers are in `Cattrace.Paper.PairSwapStrandTransportMirrorDefs`
(re-cut of 2026-10-30, `dag/README.md` layout rule (1): the word-equation module `Cattrace.Paper.PairSwapWordEquationMirror`
imports the definitions, and the proofs here import the word-equation module; record `coord/changes/pairswap_defs_recut.md`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- **CLAIM (a): the mirrored strand transport equals the mirrored necklace route**, `τ°^{mir}_M = τ'^{mir}_M`
as 2-cells `X°1 ⇒ X°6` of `B(I, I)` (DAG node `lem_pair_swap_eq_strand_transport_mirror`, claim (a); the
coherence identity behind Campbell–Ponto's "commute by the naturality of the monoidal symmetry map and
the unit maps", line 1111, for the unlabeled `γ` of Figure 6.13 and the region `A2 → A3` of Figure 6.15,
read for the second shadow of Theorem 6.18, line 1244). LEFT: the inner block `1 ⊗ T` carried around the
loop (through the crossing, exchanged at `E'` for `U ⊗ T'`, back through the crossing, past `M`, exchanged
at `C'` for `1 ⊗ T`); RIGHT: the unit box inserted and the block split, the circuit opened to the mirrored
necklace `Φ^{mir}_{A,A}(M, U)`, the two pairs swapped by the braiding with the two syllepsis components of
`Θ^{mir}_{A,A}`, the necklace closed around the other pair, the unit box removed. No cusp occurs on either
side.

**Proof plan** (the node's eight steps, the mirror of the lower node's steps 1-8; the residual word
equation is the node `lem_pair_swap_word_equation_mirror`, status blocked like its lower twin).

1. *The dictionary as a proof method, and the Gray skeleton.* The mirror dictionary of
   `def_shadow_functor_either_side` sends every datum of a symmetric monoidal bicategory to a datum of the
   same kind (`⊗` to `⊗ ∘ swap`, `a` to `a•` at reversed arguments, `L ↔ R`, `b_{X,Y}` to `b_{Y,X}`, `R ↔ S`, `π, λ, μ,
   ρ, ν` reversed) and every axiom instance to an axiom instance (Stay's definition is closed under the
   reversal of the tensor), so each lower step read through it is a step applying the mirrored axiom.
   Every cell is read in the skeleton in which the (E3) cells (`a, L, R` and their pseudonaturality 2-cells,
   units and counits, `π, λ, μ, ρ, υ_I, u, β_I`, hexagon components, unit constraints `ι`) are identities,
   0-cell tensors are strict and `f ⊗ g = (1 ⊗ g) ⊙ (f ⊗ 1)`; step 8 says how each (E3) cell rides along.
   Elementary cells (the mirror alphabet): the mirror interchangers
   `Σ^m_{f,g} : (1 ⊗ f) ⊙ (g ⊗ 1) ⇒ (g ⊗ 1) ⊙ (1 ⊗ f)` (the tensorator `χ⁻¹ ; (l° ⊗ r°) ; (r° ⊗ l°)⁻¹ ; χ`; here
   `blockInterchange`, `blockUnitMerge`, `tensorLeftMerge`; as 2-cells of `B` the inverse interchangers
   `(Σ_{g,f})⁻¹` of the lower alphabet; natural in `f, g` by `lem_tensorator_natural`, compatible with `⊙` by
   `Pseudofunctor.map₂_associator` and the unit axioms, `Σ^m_{1,g} = Σ^m_{f,1} = id`); the one-sided crossings
   `β^m_{f;Y} = b_{(U_Y,f)} = braidNat (𝟙 Y) f`, `β'^m_{X;g} = b_{(g,U_X)} = braidNat g (𝟙 X)` (the dictionary exchanges
   the lower `β` and `β'`), with `b_{(g,f)}` their pasting (`StrongTrans.naturality_comp`), `β^m_{f⊙f';Y} = β^m_{f;Y} ;
   β^m_{f';Y}`, `β^m_{1;Y} = id` (`naturality_id`), natural in `f` (`lem_braiding_naturality_2cell_natural`); a crossing
   of a 1-cell with a tensor source or target opened into single-strand crossings by the hexagons
   (`braidNat_tensor_snd_*` by `R` for the second argument, `braidNat_tensor_fst_*` by `S` for the first,
   `lem_braiding_naturality_tensor_factor`: `β^m_{W⊗f;Y} = Σ^m_{f,b_{Y,W}} ; (W ⊗ β^m_{f;Y})`); the YB-cells
   `b_{(b_{Z,Y},U_X)}`, `b_{(U_Z,b_{Y,X})}` (pseudonaturality cells of `b` at braiding 1-cells, related to `R, S` by
   the braided axioms (3)-(6)); the syllepsis `ν_{X,Y} = syllepsis X Y` with its modification axiom and the
   symmetric axiom as `braidNat_conjugate` writes them. 1-cells (`a := A'`):
   `X°1 = C' ⊙ (a⊗M) ⊙ (aA⊗C') ⊙ (a⊗E'⊗A) ⊙ b' ⊙ E'`, `X°6 = C' ⊙ (aA⊗C') ⊙ (a⊗E'⊗A) ⊙ (a⊗M) ⊙ b' ⊙ E'`, the
   mirrored necklaces `Ω^m = [C'⊗C']^m ⊙ (a ⊗ M ⊗ aA) ⊙ P^m ⊙ [E'⊗E']^m` and `Ω'^m = [C'⊗C']^m ⊙ (aAa ⊗ M) ⊙ P^m ⊙
   [E'⊗E']^m` with `[C'⊗C']^m = C' ⊙ (C' ⊗ aA)`, `[E'⊗E']^m = (Aa ⊗ E') ⊙ E'` and `P^m = P^{mir}_{A,A} = b_{a,AaA} =
   (b_{a,A} ⊗ aA) ⊙ (A ⊗ b_{a,a} ⊗ A) ⊙ (Aa ⊗ b_{a,A})` (`cyclicShiftMirror A a A a`, the first strand carried to the
   back). In the skeleton `τ°^{mir} = β^m_{E'⊗A;a} ; β^m_{A⊗C';a} ; Σ^m_{E',E'} ; (β'^m)⁻¹_{A;a⊗E'} ; (β'^m)⁻¹_{A;C'⊗a} ;
   Σ^m_{M,C'} ; Σ^m_{M,E'} ; Σ^m_{C',C'}` ((t2°) = `β^m_{E'⊗A;a} ; β^m_{A⊗C';a}` by the compositor axiom, (t3°) =
   `Σ^m_{E',E'}`, (t4°) = `(β'^m)⁻¹_{A;a⊗E'} ; (β'^m)⁻¹_{A;C'⊗a}`, (t5°) = `Σ^m_{M,C'} ; Σ^m_{M,E'}`, (t6°) = `Σ^m_{C',C'}`);
   `κ°°(M,U) = (Σ^m)⁻¹_{C',a⊗M} ; (Σ^m)⁻¹_{C',C'} ; β^m_{E'⊗A;a} ; (Σ^m)⁻¹_{E',E'}` and `κ°°(U,M) = (Σ^m)⁻¹_{C',C'} ;
   (Σ^m)⁻¹_{M,E'} ; β^m_{E'⊗A;a} ; (Σ^m)⁻¹_{E',E'}`; `σ°(M,U) = b⁻¹_{(C',C')} ; b⁻¹_{(1_{aA},a⊗M)} ; Θ^{mir}_{A,A} ; b_{(E',E')}`,
   `σ°(U,M) = b⁻¹_{(C',C')} ; b⁻¹_{(a⊗M,1_{aA})} ; Θ^{mir}_{A,A} ; b_{(E',E')}`; `Σ°^± = id`. Every cell is whiskered by the
   factors it does not touch.
2. *Reduction of (a) to the open form.* `τ'^{mir} = κ°°(M,U) ; σ°(M,U) ; κ°°(U,M)⁻¹` in the skeleton and the
   `κ°°` are invertible, so (a) ⇔ (a°^m): `σ°(M,U) = σ°° := κ°°(M,U)⁻¹ ; τ°^{mir} ; κ°°(U,M) : Ω^m ⇒ Ω'^m` (close
   the necklace around the inner pair, transport, open). In `σ°°` the last `Σ^m_{C',C'}` of `τ°^{mir}` and the
   first `(Σ^m)⁻¹_{C',C'}` of `κ°°(U,M)` are the same cell (t6°) in the same whiskering context and cancel; then
   `Σ^m_{M,E'}` of (t5°) and `(Σ^m)⁻¹_{M,E'}` of `κ°°(U,M)` cancel. Hence `σ°° = Σ^m_{E',E'} ; (β^m)⁻¹_{E'⊗A;a} ;
   Σ^m_{C',C'} ; Σ^m_{C',a⊗M} ; β^m_{E'⊗A;a} ; β^m_{A⊗C';a} ; Σ^m_{E',E'} ; (β'^m)⁻¹_{A;a⊗E'} ; (β'^m)⁻¹_{A;C'⊗a} ; Σ^m_{M,C'} ;
   β^m_{E'⊗A;a} ; (Σ^m)⁻¹_{E',E'}`: open the merged evaluations and pull the inner `E'` back through the crossing,
   unmerge the coevaluations and put the inner `C'` after `M` (this is `X°1`), run the transport, pass `M` over
   the inner `C'`, push the inner `E'` through the crossing and merge the evaluations.
3. *Reduction of (b).* `τ''^{mir} = κ°°(U,M) ; σ°(U,M) ; κ°°(M,U)⁻¹`, so (b) ⇔ (b°^m): `σ°(U,M) = (σ°°)⁻¹ : Ω'^m ⇒ Ω^m`.
   Given (a°^m), (b°^m) is equivalent to the involutivity `σ°(U,M) = σ°(M,U)⁻¹` of the mirrored necklace swap
   (`necklaceRouteInvMirror_eq_symm_of_sigma_involutive` below is this algebra); the node treats (b°^m)
   directly, as (a°^m) with the roles of the two pairs and the direction of the loop exchanged, in steps 4-7.
4. *Shortening by the interchange law.* In `σ°°` the second cell `(β^m)⁻¹_{E'⊗A;a}` and the fifth `β^m_{E'⊗A;a}`
   act on the factors `(a⊗E'⊗A) ⊙ b'` at the end of the word, the cells `Σ^m_{C',C'}`, `Σ^m_{C',a⊗M}` between them
   on `C', aA⊗C', a⊗M` at its beginning; by `whisker_exchange` (twice) the groups commute and the two
   `E'`-crossings cancel: `σ°° = Σ^m_{E',E'} ; Σ^m_{C',C'} ; Σ^m_{C',a⊗M} ; β^m_{A⊗C';a} ; Σ^m_{E',E'} ; (β'^m)⁻¹_{A;a⊗E'} ;
   (β'^m)⁻¹_{A;C'⊗a} ; Σ^m_{M,C'} ; β^m_{E'⊗A;a} ; (Σ^m)⁻¹_{E',E'}` (ten cells; `β^m_{A⊗C';a} : (a⊗A⊗C') ⊙ b_{a,AaA} ⇒ b_{a,A} ⊙
   (A⊗C'⊗a)` turns `P^m` into the single crossing `b'`), and `(σ°°)⁻¹` is the ten cells inverted and reversed.
5. *The swap in elementary cells.* (s1°) `b_{(C',C')} = [(1_I⊗C') ◁ β'^m_{aA;C'}] ; [β^m_{C';I} ▷ (aA⊗C')]`
   (`naturality_comp` at `(C',C') = (1_I,C') ⊙ (C',1_{aA})`); `β^m_{C';I} = b_{(1_I,C')}` is the unit crossing (`u`, `β_I`,
   `υ_I` of `lem_braiding_unit`, `lem_unit_equivalences_agree` with the right unitors: `braidUnitRunitInvIso`,
   `unitorsAgreeIso`; identity in the skeleton), and `β'^m_{aA;C'} = (β'^m_{a;C'} ⊗ A) ; Σ^m ; (a ⊗ β'^m_{A;C'}) ; Σ^m` by
   the hexagon `S` in the first argument (`braidNat_tensor_fst_*`), each `β'^m` itself the pasting of two
   single-strand crossings `b_{(C',1)}` against `a2` then `A2`. (s2°) `b_{(1_{aA},a⊗M)} = Σ^m_{M,b_{aA,a}} ; (a ⊗ β^m_{M;aA})`
   (`R`, `braidNat_tensor_snd_left`) with `β^m_{M;aA} = (a ⊗ β^m_{M;A}) ; (β^m_{M;a} ⊗ A)` up to `Σ^m` (`S`). (s3°)
   `Θ^{mir}_{A,A} = Θ^m_L ; (Θ^m_R)⁻¹` as `cyclicShiftMirrorBraid A a A a` constructs it: in the skeleton the hexagon
   components, pentagonators, `a`-cells, units and counits are identities and there remain the YB-cells
   `Y^m₁ = b_{(b_{a,aA},U_A)}` (L4^m) and `Y^m₂ = b_{(b_{Aa,a},U_A)}` (R6^m), the syllepsis cells `N^m₁ = ν_{aA,a} ⊗ A` (L5^m)
   and `N^m₂ = ν_{a,Aa} ⊗ A` (R7^m), and the `b`-cells at associators: `Θ^{mir}_{A,A} = Y^m₁ ; N^m₁ ; (N^m₂)⁻¹ ; (Y^m₂)⁻¹`.
   (s4°) `b_{(E',E')} = [β^m_{E';Aa} ▷ (E'⊗I)] ; [(Aa⊗E') ◁ β'^m_{I;E'}]` with `β'^m_{I;E'}` a unit crossing
   (`braidUnitRunitIso`) and `β^m_{E';Aa} = (A ⊗ β^m_{E';a}) ; Σ^m ; (β^m_{E';A} ⊗ a) ; Σ^m` (`R`). RESULT: the left side of
   (a°^m) is `W^m_L = [unit crossing] ; (β'^m_{a;C'} ⊗ A) ; Σ^m ; (a ⊗ β'^m_{A;C'}) ; Σ^m ; [Σ^m_{M,b_{aA,a}} ; (a ⊗ β^m_{M;A}) ;
   Σ^m ; (β^m_{M;a} ⊗ A)]⁻¹ ; Y^m₁ ; N^m₁ ; (N^m₂)⁻¹ ; (Y^m₂)⁻¹ ; (A ⊗ β^m_{E';a}) ; Σ^m ; (β^m_{E';A} ⊗ a) ; Σ^m ; [unit crossing]`.
6. *The transport in elementary cells.* `β^m_{A⊗C';a} = Σ^m_{C',b_{a,A}} ; (A ⊗ β^m_{C';a})` (`R` at `(a, A, aA)` and
   `(a, A, I)`; `β^m_{C';a}`: the inner pair born right of `a1`, which `a1` then crosses, equals born left of it),
   `β'^m_{A;a⊗E'} = (a ⊗ β'^m_{A;E'}) ; (Σ^m)⁻¹_{b_{a,A},E'}` (`S`), `β'^m_{A;C'⊗a} = (β'^m_{A;C'} ⊗ a) ; Σ^m`,
   `β^m_{E'⊗A;a} = (β^m_{E';a} ⊗ A) ; Σ^m_{b_{a,A},E'}`; the interchangers `Σ^m_{E',E'}` ((t3°): the two evaluations
   exchange), `Σ^m_{C',C'}` ((t6°)), `Σ^m_{C',a⊗M}`, `Σ^m_{M,C'}` are elementary. RESULT: the right side of (a°^m) is
   `W^m_R = Σ^m_{E',E'} ; Σ^m_{C',C'} ; Σ^m_{C',a⊗M} ; Σ^m_{C',b_{a,A}} ; (A ⊗ β^m_{C';a}) ; Σ^m_{E',E'} ; [(a ⊗ β'^m_{A;E'}) ;
   (Σ^m)⁻¹_{b_{a,A},E'}]⁻¹ ; [(β'^m_{A;C'} ⊗ a) ; Σ^m]⁻¹ ; Σ^m_{M,C'} ; (β^m_{E';a} ⊗ A) ; Σ^m_{b_{a,A},E'} ; (Σ^m)⁻¹_{E',E'}`: only
   interchangers and the inner pair's atoms against single outer strands; no YB-cell, no syllepsis, no
   `M`-crossing.
7. *The residual.* (a°^m) in the form `W^m_L = W^m_R` and (b°^m) in the form `W'^m_L = (W^m_R)⁻¹` are exactly the
   statement of `lem_pair_swap_word_equation_mirror` (blocked: coherence for symmetric monoidal bicategories
   with generating 1-cells between non-generating 0-cells, which Gurski–Osorno state without proof; the
   mirror of `lem_pair_swap_word_equation`). The expected mechanism: `braidNat_conjugate`
   (`lem_braiding_naturality_conjugate`: a crossing one way equals `ν⁻¹ ;` the inverse crossing the other way
   `; ν`) turns the wrong-way crossings `β^m_{M;A}, β^m_{M;a}, β'^m` of `W^m_L` around at the cost of exactly the two `ν`
   that `Θ^{mir}` supplies, after which the equation is among interchangers, consistently oriented
   crossings and the two YB-cells, governed by the braided axioms (3)-(6) in the forms the dictionary
   assigns them. Granting it, (a°^m) and (b°^m) hold, hence (a) and (b) by steps 2-3.
8. *The fully weak model.* Each (E3) cell rides along by its own axiom: the unit box cells of `Σ°^±`
   (`r°, l°, ι`: `map₂_right_unitor`, `map₂_left_unitor` at `(1, T)`, `(1, U)`, cancelled in step 2 by coherence);
   in `κ°°` the pseudonaturality cells of `R•, L, a, a•` and Stay's `ρ, λ, υ_I` (`k2Mirror`-`k20°`) cancel in
   `κ°°(M,U)⁻¹ ; … ; κ°°(U,M)` against their inverses (`whisker_exchange` for disjoint factors,
   `naturality_naturality` and the modification axioms for the same factors); in steps 5-6 the tensorators
   `χ` and unit constraints `ι` (`naturality_comp`, `naturality_id`), the hexagon components, `a`- and `a•`-cells and
   units/counits as `braidNat_tensor_*` list them; in `Θ^{mir}` its cells as `cyclicShiftMirrorBraid` lists them;
   in (t3°), (t6°) the unit cells at `I`, the `a`-cells, the 2-unitors and `π` of Pstrągowski's figures FOR THE
   UPPER PAIR in `B` (`zetaEvL`, `zetaEvR`, `zetaCoevR`, `zetaCoevL` of `p`), which differ from the dictionary
   images of the lower ζ's by further (E3) cells that ride along in the same way. None is assumed coherent:
   each appears with its inverse once the braid words are aligned. -/
theorem strandTransportMirror_eq_necklaceRouteMirror :
    (strandTransportMirror d M).hom = (necklaceRouteMirror d M).hom := by
  simp only [necklaceRouteMirror, sigmaMirror_eq_necklaceTransportMirror d M, necklaceTransportMirror,
    Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- **CLAIM (b): the inverse of the mirrored strand transport equals the mirrored necklace route the other
way**, `(τ°^{mir}_M)⁻¹ = τ''^{mir}_M` as 2-cells `X°6 ⇒ X°1` (DAG node `lem_pair_swap_eq_strand_transport_mirror`,
claim (b)): the transport the other way around the loop (through `C'` first) equals the necklace route
whose swap `σ°_{A,A}(U,M)` has the inner pair of `X°6` as its first factor.

**Proof plan**: steps 3, 4 and 7 of the docstring of `strandTransportMirror_eq_necklaceRouteMirror`.
`τ''^{mir} = κ°°(U,M) ; σ°(U,M) ; κ°°(M,U)⁻¹` in the skeleton and `(τ°^{mir})⁻¹` is `τ°^{mir}` reversed and inverted,
so (b) ⇔ (b°^m): `σ°(U,M) = (σ°°)⁻¹ : Ω'^m ⇒ Ω^m`, with `σ°(U,M) = b⁻¹_{(C',C')} ; b⁻¹_{(a⊗M,1_{aA})} ; Θ^{mir}_{A,A} ;
b_{(E',E')}` and, after the interchange-law shortening of step 4, `(σ°°)⁻¹ = Σ^m_{E',E'} ; (β^m)⁻¹_{E'⊗A;a} ;
(Σ^m)⁻¹_{M,C'} ; β'^m_{A;C'⊗a} ; β'^m_{A;a⊗E'} ; (Σ^m)⁻¹_{E',E'} ; (β^m)⁻¹_{A⊗C';a} ; (Σ^m)⁻¹_{C',a⊗M} ; (Σ^m)⁻¹_{C',C'} ;
(Σ^m)⁻¹_{E',E'}`. Both sides expand into elementary cells as in steps 5-6 with the box `M` on the other factor
(`W'^m_L = (W^m_R)⁻¹`), the second half of `lem_pair_swap_word_equation_mirror`. Alternatively, (b) follows
from (a) and the involutivity `σ°(U,M) = σ°(M,U)⁻¹` of the mirrored necklace swap
(`strandTransportMirror_inv_eq_of_sigma_involutive`), which the node does not use. -/
theorem strandTransportMirror_inv_eq_necklaceRouteInvMirror :
    (strandTransportMirror d M).inv = (necklaceRouteInvMirror d M).hom := by
  simp only [necklaceRouteInvMirror, sigmaMirror_swap_eq_necklaceTransportMirror_symm d M, necklaceTransportMirror,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl,
    Iso.symm_hom]

end Core

end ShadowDatum

end Cattrace
