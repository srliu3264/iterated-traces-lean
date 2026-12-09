import Cattrace.Paper.PairSwapStrandTransportMirrorDefs
import Cattrace.Paper.PairSwapWordEquationMirrorCasts

/-! # `Cattrace.Paper.PairSwapWordEquationMirror`: the pair-swap word equation, upper side (mirror)

DAG node `lem_pair_swap_word_equation_mirror` (kind statement; created by G1 as the mirror of G2's
`lem_pair_swap_word_equation`; blocked on `coord/HUMAN.md` question 1 until the quasistrict ruling of 2026-10-30,
`coord/changes/quasistrict.md`; this is its stage-2 statement module, drafted 2026-10-30 by the G2 pair-swap desk for G3's
form check; v2 2026-10-30 ~18:55Z with G1's docstring fixes; v3 ~19:20Z imports re-pointed to the Defs re-cut; nothing here is proved). It is the lower module `Cattrace.Paper.PairSwapWordEquation` read through the mirror
dictionary of `def_shadow_functor_either_side` (tensor orders reversed, `b_{X,Y} ↔ b_{Y,X}`, `b_{(f,g)} ↔ b_{(g,f)}`, `L ↔ R`,
`λ ↔ ρ`, `R ↔ S`, `ν_{X,Y} ↔ ν_{Y,X}`, `Θ ↔ Θ^{mir}`), letter by letter: every Lean term below is the `…Mirror` twin of the lower one.

**Source.** The agent's statement (G1 worker splitting `lem_shadow_zigzag_transport_eq_rearrangement_upper`, 2026-10-25,
as the mirror of G2's residue of `lem_pair_swap_eq_strand_transport_mirror` step 7): the coherence residue behind the paper's
unlabeled arrow `γ` of Figure 6.13 read for the second shadow of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex`
lines 1244-1257, "Proposition 6.11 implies there is a second shadow", the braiding before `M`; line 1111 for the upper datum). The theorem that would imply it in the quasistrict model is the unnumbered theorem of
Gurski–Osorno, `coherence.tex` line 393 (uniqueness of the invertible 2-cell between parallel 1-cells with the same
permutation data in the free symmetric monoidal bicategory on a 1-globular set), stated there WITHOUT proof and only for
generating 1-cells between generating 0-cells; `C' : I → A' ⊗ A`, `E' : A ⊗ A' → I`, `M : A → A` are not. Under the ruling
the statement is a finite computation (below); no coherence theorem is formalized.

**The two words of the node.** With the data of `Cattrace.Paper.PairSwapStrandTransportMirror` (upper side; `a := A' = d.dual`,
`C' = d.coev`, `E' = d.ev`, `M : A ⟶ A`; the inner pair and the box on the upper strand `A`, the strand `A'` below), the mirrored
necklaces `Ω^m = Φ^{mir}_{A,A}(M, U_A) = necklaceMirror d d M (𝟙 A)` and `Ω'^m = Φ^{mir}_{A,A}(U_A, M) = necklaceMirror d d (𝟙 A) M`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`), the node claims

* (a°^m) `W^m_L = W^m_R : Ω^m ⇒ Ω'^m`, where `W^m_L` is the mirrored necklace swap `σ°_{A,A}(M, U_A) = b⁻¹_{(C',C')} ;
  b⁻¹_{(1_{aA},a⊗M)} ; Θ^{mir}_{A,A} ; b_{(E',E')}` written in elementary cells (the parent's step 5°: `naturality_comp` at
  `(C',C') = (1_I,C') ⊙ (C',1_{aA})` and at `(E',E')`, the hexagon expansions of the one-sided crossings with two-letter blocks (the
  `R`/`S` forms exchanged), and `Θ^{mir}_{A,A} = Y^m₁ ; N^m₁ ; (N^m₂)⁻¹ ; (Y^m₂)⁻¹` as `cyclicShiftMirrorBraid A a A a` builds it) —
  in this library `W^m_L` IS the term `sigmaMirror d d M (𝟙 A)` (its cells `s1Mirror`, `s2Mirror`, `cyclicShiftMirrorBraid`,
  `s4Mirror`); and `W^m_R` is the mirrored strand transport read in the mirrored necklace, `σ°° := κ°°(M,U)⁻¹ ; (Σ°⁺_M)⁻¹ ; τ°^{mir}_M ;
  Σ°⁻_M ; κ°°(U,M)` (step 2°; `Σ°^±_M` the unit-box cells `sigmaPlusMirror`, `sigmaMinusMirror`, identities in the Gray skeleton),
  shortened and expanded (steps 4°, 6°) into `Σ^m_{E',E'} ; Σ^m_{C',C'} ; Σ^m_{C',a⊗M} ; Σ^m_{C',b_{a,A}} ;
  (A ⊗ β^m_{C';a}) ; Σ^m_{E',E'} ; [(a ⊗ β'^m_{A;E'}) ; (Σ^m)⁻¹_{b_{a,A},E'}]⁻¹ ; [(β'^m_{A;C'} ⊗ a) ; Σ^m]⁻¹ ; Σ^m_{M,C'} ; (β^m_{E';a} ⊗ A) ;
  Σ^m_{b_{a,A},E'} ; (Σ^m)⁻¹_{E',E'}` — in this library `σ°°` is the term `necklaceTransportMirror d M` below (`kappaCoreMirror`,
  `sigmaPlusMirror`, `strandTransportMirror`, `sigmaMinusMirror`, `kappaCoreMirror`), and steps 2°, 4°, 6° hold in every
  bicategory (cancellations, `whisker_exchange`, the definitional expansions), so the two forms are interderivable without
  coherence input;
* (b°^m) `W'^m_L = (W^m_R)⁻¹ : Ω'^m ⇒ Ω^m`, where `W'^m_L = σ°_{A,A}(U_A, M) = sigmaMirror d d (𝟙 A) M`.

This module states (a°^m) and (b°^m) in the open form, with the terms the library already has (`sigmaMirror_eq_necklaceTransportMirror`,
`sigmaMirror_swap_eq_necklaceTransportMirror_symm`): it is the form the consumers `strandTransportMirror_eq_necklaceRouteMirror` and
`strandTransportMirror_inv_eq_necklaceRouteInvMirror` (`Cattrace.Paper.PairSwapStrandTransportMirror`, the node
`lem_pair_swap_eq_strand_transport_mirror`) need, each following by the cancellations of `Iso.trans`/`Iso.symm` in `B(I, I)` as
`necklaceRouteInvMirror_eq_symm_of_sigma_involutive` there does. The literal 23-cell and 14-cell words of the node, with the (E3) cells
of the fully weak model inserted as its step 8 lists, are not written as separate terms: under the quasistrict fields they
collapse (most of their letters become casts, see the proof), and the open form is what is used.

**Import structure (for the lead and G3).** This module imports `Cattrace.Paper.PairSwapStrandTransportMirror` for the definitions
(`necklaceMirror`, `kappaCoreMirror`, `sigmaPlusMirror`, `sigmaMinusMirror`, `strandTransportMirror`, `sigmaMirror`). When the consumer
theorems are proved from this module, that module must import this one: the standard Defs re-cut applies (`dag/README.md`, layout
rule (1)), as for the lower module. Not done here (no library edits in this draft).

**Proof (complete, under the quasistrict fields of `coord/changes/quasistrict.md` §3; the kit rows are those of
`lean/.sandbox/G2/quasistrict/CAST_TOOLS_PROPOSAL.md` §1).** Write `=ᶜ` for "equal up to casts" (`eqToHom` of equalities of
1-cells; `Bicategory.Strict B` (GM1) makes casts compose and whisker to casts, T1–T3).

1. *Both sides are 2-cells `Ω ⇒ Ω'` built from the alphabet* `Σ` (interchangers `blockInterchange`, `tensorRightMerge`, the
   tensorator `tensor.mapComp`), `β^m_{f;Y} = braidNat (𝟙 Y) f`, `β'^m_{X;g} = braidNat g (𝟙 X)` (one-sided crossings, the mirror exchanging the two kinds), `Y^m₁ = braidNat (braid a (a⊗A)) (𝟙 A)`,
   `Y^m₂ = braidNat (braid (A⊗a) a) (𝟙 A)` (the YB-cells of `cyclicShiftMirrorBraid`), `N^m₁ = trIso (syllepsis (a⊗A) a) A`,
   `N^m₂ = trIso (syllepsis a (A⊗a)) A` (the syllepsis cells), the unit crossings `braidUnitRunitInvIso`, `braidUnitRunitIso`,
   `unitorsAgreeIso`, and the (E3) cells (associators `assoc`/`assocInv` with `assocNat`, `assocUnit`, `assocCounit`, `pentagonator`,
   the unitors `lunit`/`runit`/`lunitInv`/`runitInv` with `lunitNat`, `runitNat`, the 2-unitors, the hexagon components `hexRVar₁`,
   `hexSVar₁`, the unit constraints `mapId`, the splittings `tensorLeftFivefold`/`tensorRightFivefold` (here `tensorLeftFivefold`), and the associators and
   unitors `α_`, `λ_`, `ρ_` of `B` that `≪⊗≫` inserts), every cell whiskered by the 1-cells it does not touch.
2. *Casts.* Under GM1–GM3 every (E3) cell is a cast (T8–T15); under QS.1 (`hexagonR_eqToIso`, `hexagonS_eqToIso`) the hexagon
   components are casts (T25), so each hexagon expansion `β_{f⊗W;Y} = Σ_{f,b_{W,Y}} ; (β_{f;Y} ⊗ W)` of `braidNat_tensor_*` holds up
   to casts; under CSS.2(a) and the unit fields the unit crossings and `b_{I,X}`, `b_{X,I}` are casts (T23, T24); under **QS.2**
   (`braidNat_id_fst`, `braidNat_id_snd`: `β_{(f,g)}` is the identity when `f` or `g` is an identity) EVERY one-sided crossing
   `β^m_{f;Y}`, `β'^m_{X;g}` of both words and both YB-cells `Y^m₁`, `Y^m₂` are casts (T16 generalized: `braidNat f (𝟙 Y) = eqToIso _`,
   `braidNat (𝟙 X) g = eqToIso _` are the fields themselves); under **QS.3** (`tensor_mapComp_braid_fst/snd`) the interchangers
   with a braiding component, `Σ^m_{C',b_{a,A}}`, `Σ^m_{b_{a,A},E'}`, `Σ^m_{M,b_{aA,a}}` and the two `Σ` of each hexagon expansion, are casts
   (a kit row `blockInterchange_braid_eqToHom` to add: `blockInterchange` is `unitBlockMerge ≪≫ (blockUnitMerge).symm`, two
   tensorators at a pair with a braiding component plus unit constraints); under the σ block (`syllepsis_eqToIso`) `N^m₁`, `N^m₂` are
   casts (T6, T7), and then `Θ^{mir}_{A,A} = cyclicShiftMirrorBraid A a A a` is a cast outright (its letters: `Y^m₁`, `N^m₁`, `(N^m₂)⁻¹`, `(Y^m₂)⁻¹`, hexagon
   components, pentagonators, `a`-cells, units and counits — all casts). The two `braidNat` with two non-identity arguments
   that `s1Mirror`, `s2Mirror`, `s4Mirror` contain, `braidNat d.coev d.coev`, `braidNat (𝟙 a ⊗ₘ 𝟙 A) (𝟙 a ⊗ₘ M)` and `braidNat d.ev d.ev`, are
   not casts; by `StrongTrans.naturality_comp` at `(C',C') = (C',1) ⊙ (1,C')` each is the pasting of two one-sided crossings,
   hence `=ᶜ` a cast as well (the parent's step 5° read under QS.2; alternatively Schommer-Pries's Lemma
   `lma:QSbraidinggivenbyinterchange`, `chap2-SymBicat.tex` line 2413: `β_{(f,f')}` is the inverse of the interchanger
   `φ_{(f',id),(id,f)} ▷ β`, so these three cells are `=ᶜ` the inverse interchangers `(Σ^m)⁻¹_{C',C'}`, `(Σ^m)⁻¹_{a⊗M,…}`, `(Σ^m)⁻¹_{E',E'}`
   whiskered by the braiding).
3. *What remains.* After step 2, `W^m_L =ᶜ Σ'_{C',C'} ; Σ'_{1,a⊗M} ; Σ'_{E',E'}` (the three interchanger-forms of the `b_{(f,g)}` of
   `s1Mirror`, `s2Mirror`, `s4Mirror`, the middle one a cast since one argument is `U_{aA}`, GM3 cubical) and
   `W^m_R =ᶜ Σ^m_{E',E'} ; Σ^m_{C',C'} ; Σ^m_{C',a⊗M} ; Σ^m_{E',E'} ; Σ^m_{M,C'} ; (Σ^m)⁻¹_{E',E'}` (the six interchangers of the node's `W^m_R` whose
   arguments are both generating events; the one-sided crossings between them are casts). Both are words in the Gray interchangers
   `blockInterchange f g` at `f, g ∈ {C', E', 𝟙 a ⊗ₘ M}` (the mirror interchanger `Σ^m_{f,g}` is `(Σ_{g,f})⁻¹`) between the same 1-cells `Ω^m =ᶜ Ω'^m`-forms; (a°^m) is then an equation in the
   Gray monoid `(B, ⊗)` with generators `C', E', M`: it is closed by the pseudofunctor axioms of `⊗` (`Pseudofunctor.map₂_associator`,
   `mapComp_naturality_left/right` — `Σ` natural in each argument and compatible with `⊙`: `Σ_{f⊙f',g} = Σ_{f,g} ; Σ_{f',g}`),
   the interchange law of `B` (`whisker_exchange`) and the cubical identities `Σ_{1,g} = Σ_{f,1} = id` (GM3), by moving the
   middle `Σ^m_{E',E'}` of `W^m_R` past the casts to cancel `(Σ^m)⁻¹_{E',E'}` (`Iso.hom_inv_id`) and reading `Σ^m_{C',a⊗M} ; Σ^m_{M,C'}`
   as the `⊙`-compatibility of `Σ^m` at `M` on the upper strand against the inner `C'`: the node's "carrying the inner
   pair's atoms one at a time around the outer pair's strands" is, after the crossings have become casts, the
   two interchangers of `C'` with `a ⊗ M` in opposite orders, which cancel by `mapComp_naturality` and the cubical identity. Once the lower
   equation is proved, this one follows letter by letter through the dictionary (every axiom instance mirrors to an axiom instance;
   `lem_cyclic_shift_braiding_compat_mirror` checked this for `Θ`), or directly by the same steps.
   The exact rewriting is to be worked out when the fields have landed (it is the one open point, G1's estimate 24–48 h
   with [N][σ], the desk's 2–4 d); nothing in it is a coherence theorem.
4. *(b°^m)* is (a°^m) with the two pairs and the direction of the loop exchanged: the same alphabet, `W'^m_L = sigmaMirror d d (𝟙 A) M`
   has `s2Mirror = braidNat (𝟙 a ⊗ₘ M) (𝟙 a ⊗ₘ 𝟙 A)` (a cast under QS.2) in place of `braidNat (𝟙 a ⊗ₘ 𝟙 A) (𝟙 a ⊗ₘ M)`, and
   `(W^m_R)⁻¹ = (necklaceTransportMirror d M).symm` is the inverse word; step 3 applies verbatim. (Alternatively (b°^m) follows from
   (a°^m) and the involutivity `sigmaMirror d d (𝟙 A) M = (sigmaMirror d d M (𝟙 A)).symm`, a cast equation under the σ block;
   `necklaceRouteInvMirror_eq_symm_of_sigma_involutive`.)
5. *Edge checks.* Both sides are isomorphisms `Ω^m ≅ Ω'^m` of `B(I, I)` with the same endpoints (`necklaceMirror d d M (𝟙 A)` and
   `necklaceMirror d d (𝟙 A) M`, by the types of `sigmaMirror` and `necklaceTransportMirror`); in a strict symmetric monoidal 2-category
   (every structure 2-cell an identity) both are identities; the number of crossings of each pair of strands agrees on the two sides
   modulo the two full twists removed by `N^m₁`, `N^m₂` (the node's consistency checks: the strands `a1 A1 a2 A2`, `P^m` carrying `a1` to the back). Under the fully weak classes (the current
   library) the statement compiles as written (no quasistrict field is used in the statement). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section WordEquationMirror

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- **The mirrored strand transport read in the mirrored necklace**, `σ°°_M := κ°°_{A,A}(M,U)⁻¹ ; (Σ°⁺_M)⁻¹ ; τ°^{mir}_M ; Σ°⁻_M ;
κ°°_{A,A}(U,M) : Φ^{mir}_{A,A}(M, U_A) ≅ Φ^{mir}_{A,A}(U_A, M)` (the node's `W^m_R` before the shortening and expansion of the parent's
steps 4° and 6°; the parent's step 2°): close the mirrored necklace around the inner pair (`kappaCoreMirror⁻¹`), remove the unit box
(`sigmaPlusMirror⁻¹`), run the mirrored strand transport `τ°^{mir}_M` (`strandTransportMirror`), insert the unit box on the other side
(`sigmaMinusMirror`) and open the necklace around the other pair (`kappaCoreMirror`). The mirror of `necklaceTransport`. -/
def necklaceTransportMirror : necklaceMirror d d M (𝟙 A) ≅ necklaceMirror d d (𝟙 A) M :=
  (kappaCoreMirror d d M (𝟙 A)).symm ≪≫ (sigmaPlusMirror d M).symm ≪≫ strandTransportMirror d M ≪≫
    sigmaMinusMirror d M ≪≫ kappaCoreMirror d d (𝟙 A) M

/-- **(a°^m) `W^m_L = W^m_R`: the mirrored necklace swap equals the mirrored strand transport read in the mirrored necklace**, as
isomorphisms `Φ^{mir}_{A,A}(M, U_A) ≅ Φ^{mir}_{A,A}(U_A, M)` of `B(I, I)` (DAG node `lem_pair_swap_word_equation_mirror`, claim (a°^m);
the module docstring gives the node's two words, their identification with the two sides, and the proof under the quasistrict
fields). LEFT: `σ°_{A,A}(M, U_A)` — the two coevaluations exchanged by `b_{(C',C')}⁻¹` after `b_{I,I}` is inserted (with the right
unitors), the box `a ⊗ M` passed through the block braiding by `b_{(1,a⊗M)}⁻¹`, the mirrored cyclic-shift comparison `Θ^{mir}_{A,A}`
with its two syllepsis components, the two evaluations exchanged by `b_{(E',E')}`. RIGHT: `σ°°_M` — the mirrored necklace closed
around the inner pair, the mirrored strand transport, the necklace opened around the other pair. The mirror of
`sigmaLower_eq_necklaceTransport`. -/
theorem sigmaMirror_eq_necklaceTransportMirror : sigmaMirror d d M (𝟙 A) = necklaceTransportMirror d M := by
  ext
  have hN : (necklaceTransportMirror d M).hom = (kappaCoreMirror d d M (𝟙 A)).inv ≫
      ((sigmaPlusMirror d M).inv ≫ (strandTransportMirror d M).hom ≫ (sigmaMinusMirror d M).hom) ≫ (kappaCoreMirror d d (𝟙 A) M).hom := by
    simp only [necklaceTransportMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  obtain ⟨p₁, q₁, r₁, hσ⟩ := sigmaMirror_hom_castWord d M
  obtain ⟨p₃, q₃, r₃, s₃, hτ⟩ := strandTransportMirror_castWord₃ d M
  obtain ⟨p₅, q₅, hs⟩ := t5Mirror_slid_castWord₁ d M
  obtain ⟨p₆, q₆, r₆, hsplit⟩ := t5Mirror_split_castWord₂ d M
  obtain ⟨pA, qA, hA⟩ := groupA_castWord₁ d M p₃ (q₃.trans (p₅.trans p₆))
  obtain ⟨pB, qB, hB⟩ := groupB_castWord₁ d M (r₆.trans (q₅.trans r₃)) s₃
  obtain ⟨pC, qC, rC, hC⟩ := groupC_castWord₂ d M (qA.trans (q₆.trans pB))
  rw [hN, hτ, hs, hsplit, hσ]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [reassoc_of% hA, hB]
  simp only [eqToHom_trans_assoc]
  rw [reassoc_of% hC]
  simp only [eqToHom_trans, eqToHom_trans_assoc]

/-- **(b°^m) `W'^m_L = (W^m_R)⁻¹`: the mirrored necklace swap with the box on the other factor equals the inverse of the mirrored
strand transport read in the mirrored necklace**, as isomorphisms `Φ^{mir}_{A,A}(U_A, M) ≅ Φ^{mir}_{A,A}(M, U_A)` (DAG node
`lem_pair_swap_word_equation_mirror`, claim (b°^m)). LEFT: `σ°_{A,A}(U_A, M)` (`sigmaMirror d d (𝟙 A) M`: `b⁻¹_{(C',C')} ;
b⁻¹_{(a⊗M,1_{aA})} ; Θ^{mir}_{A,A} ; b_{(E',E')}`). RIGHT: `(σ°°_M)⁻¹ = κ°°(U,M)⁻¹ ; (Σ°⁻_M)⁻¹ ; (τ°^{mir}_M)⁻¹ ; Σ°⁺_M ; κ°°(M,U)`. Proof:
step 4 of the module docstring. The mirror of `sigmaLower_swap_eq_necklaceTransport_symm`. -/
theorem sigmaMirror_swap_eq_necklaceTransportMirror_symm :
    sigmaMirror d d (𝟙 A) M = (necklaceTransportMirror d M).symm := by
  rw [sigmaMirror_swap_eq_symm, sigmaMirror_eq_necklaceTransportMirror]

end WordEquationMirror

end ShadowDatum

end Cattrace
