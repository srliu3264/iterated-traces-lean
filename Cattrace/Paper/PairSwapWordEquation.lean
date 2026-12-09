import Cattrace.Paper.PairSwapStrandTransportDefs
import Cattrace.Paper.PairSwapWordEquationCasts

/-! # `Cattrace.Paper.PairSwapWordEquation`: the pair-swap word equation, lower side

DAG node `lem_pair_swap_word_equation` (kind statement; G2; blocked on `coord/HUMAN.md` question 1 until the
quasistrict ruling of 2026-10-30, `coord/changes/quasistrict.md`; this is its stage-2 statement module, drafted
2026-10-30 by the G2 pair-swap desk for G3's form check; v2 2026-10-30 ~18:50Z with G1's docstring fixes; v3 ~19:20Z imports re-pointed to the Defs re-cut; nothing here is proved).

**Source.** The agent's statement (G2 worker of `lem_pair_swap_eq_strand_transport`, 2026-10-25, its step 7): the
coherence residue behind the paper's unlabeled arrow `γ` of Figure 6.13 (`literature/iterated_traces-src/iterated_traces.tex`
line 1111, "commute by the naturality of the monoidal symmetry map and the unit maps", proof of Proposition 6.11) and the
region `A2 → A3` of Figure 6.15. The theorem that would imply it in the quasistrict model is the unnumbered theorem of
Gurski–Osorno, `coherence.tex` line 393 (uniqueness of the invertible 2-cell between parallel 1-cells with the same
permutation data in the free symmetric monoidal bicategory on a 1-globular set), stated there WITHOUT proof and only for
generating 1-cells between generating 0-cells; `C' : I → A ⊗ A'`, `E' : A' ⊗ A → I`, `M : A → A` are not. Under the ruling
the statement is a finite computation (below); no coherence theorem is formalized.

**The two words of the node.** With the data of `Cattrace.Paper.PairSwapStrandTransport` (lower side, `d : ShadowDatum .lower A`,
`a := A' = d.dual`, `C' = d.coev`, `E' = d.ev`, `M : A ⟶ A`), the necklaces `Ω = Φ_{A,A}(M, U_A) = necklaceLower d d M (𝟙 A)`
and `Ω' = Φ_{A,A}(U_A, M) = necklaceLower d d (𝟙 A) M` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), the node claims

* (a°) `W_L = W_R : Ω ⇒ Ω'`, where `W_L` is the necklace swap `σ_{A,A}(M, U_A) = b⁻¹_{(C',C')} ; b⁻¹_{(M⊗a,1_{Aa})} ; Θ_{A,A} ;
  b_{(E',E')}` written in elementary cells (its step 5: the compositor axiom `naturality_comp` at `(C',C') = (C',1_I) ⊙ (1_{Aa},C')`
  and at `(E',E')`, the hexagon expansions `braidNat_tensor_*` of the one-sided crossings of `C'`, `E'`, `M` with two-letter
  blocks, and `Θ_{A,A} = Y₁ ; N₁ ; N₂⁻¹ ; Y₂⁻¹` as `cyclicShiftBraid A a A a` builds it) — in this library `W_L` IS the
  term `sigmaLower d d M (𝟙 A)` (its cells `s1`, `s2`, `cyclicShiftBraid`, `s4` are those expansions, definitionally); and
  `W_R` is the strand transport read in the necklace, `σ° := κ°(M,U)⁻¹ ; (Σ⁺_M)⁻¹ ; τ°_M ; Σ⁻_M ; κ°(U,M)` (its step 2; `Σ^±_M` the
  unit-box cells `sigmaPlus`, `sigmaMinus`, identities in the Gray skeleton), shortened by the
  interchange law (step 4) and expanded (step 6) into `Σ_{E',E'} ; Σ_{C',C'} ; Σ_{C',M⊗a} ; Σ_{C',b_{A,a}} ; (β_{C';a} ⊗ A) ;
  Σ_{E',E'} ; [(β'_{A;E'} ⊗ a) ; Σ⁻¹_{b_{A,a},E'}]⁻¹ ; [(a ⊗ β'_{A;C'}) ; Σ]⁻¹ ; Σ_{M,C'} ; (A ⊗ β_{E';a}) ; Σ_{b_{A,a},E'} ; Σ⁻¹_{E',E'}` —
  in this library `σ°` is the term `necklaceTransport d M` below (`kappaCoreLower`, `sigmaPlus`, `strandTransport`,
  `sigmaMinus`, `kappaCoreLower`), and steps 2, 4 and 6 of the parent node are equalities of 2-cells of `B` that hold in every
  bicategory (cancellations of a cell against its inverse in one whiskering context, `whisker_exchange` twice, and the
  definitional expansions `braidNat_tensor_fst_right`, `braidNat_tensor_snd_*`, `naturality_comp`), so the two forms of the
  claim are interderivable without any coherence input;
* (b°) `W'_L = W_R⁻¹ : Ω' ⇒ Ω`, where `W'_L = σ_{A,A}(U_A, M) = sigmaLower d d (𝟙 A) M` (the box on the other factor).

This module states (a°) and (b°) in the open form, with the terms the library already has (`sigmaLower_eq_necklaceTransport`,
`sigmaLower_swap_eq_necklaceTransport_symm`): it is the form the consumers `strandTransport_eq_necklaceRoute` and
`strandTransport_inv_eq_necklaceRouteInv` (`Cattrace.Paper.PairSwapStrandTransport`, the node `lem_pair_swap_eq_strand_transport`)
need, each following by the cancellations of `Iso.trans`/`Iso.symm` in the hom-category `B(I, I)` exactly as
`necklaceRouteInv_eq_symm_of_sigma_involutive` there does. The literal 23-cell and 14-cell words of the node, with the (E3) cells
of the fully weak model inserted as its step 8 lists, are not written as separate terms: under the quasistrict fields they
collapse (most of their letters become casts, see the proof), and the open form is what is used.

**Import structure (for the lead and G3).** This module imports `Cattrace.Paper.PairSwapStrandTransport` for the definitions
(`necklaceLower`, `kappaCoreLower`, `sigmaPlus`, `sigmaMinus`, `strandTransport`, `sigmaLower`). When the consumer theorems are proved
from this module, that module must import this one: the standard Defs re-cut applies (`dag/README.md`, layout rule (1)): the
definitions of `PairSwapStrandTransport` move to `Cattrace.Paper.PairSwapStrandTransportDefs`, this module imports the Defs
module, and the theorem module imports both. Not done here (no library edits in this draft).

**Proof (complete, under the quasistrict fields of `coord/changes/quasistrict.md` §3; the kit rows are those of
`lean/.sandbox/G2/quasistrict/CAST_TOOLS_PROPOSAL.md` §1).** Write `=ᶜ` for "equal up to casts" (`eqToHom` of equalities of
1-cells; `Bicategory.Strict B` (GM1) makes casts compose and whisker to casts, T1–T3).

1. *Both sides are 2-cells `Ω ⇒ Ω'` built from the alphabet* `Σ` (interchangers `blockInterchange`, `tensorRightMerge`, the
   tensorator `tensor.mapComp`), `β_{f;Y} = braidNat f (𝟙 Y)`, `β'_{X;g} = braidNat (𝟙 X) g` (one-sided crossings), `Y₁ = braidNat (𝟙 A)
   (braid (A⊗a) a)`, `Y₂ = braidNat (𝟙 A) (braid a (a⊗A))` (the YB-cells of `cyclicShiftBraid`), `N₁ = tlIso A (syllepsis a (A⊗a))`,
   `N₂ = tlIso A (syllepsis (a⊗A) a)` (the syllepsis cells), the unit crossings `braidUnitLunitInvIso`, `braidUnitLunitIso`,
   `unitorsAgreeIso`, and the (E3) cells (associators `assoc`/`assocInv` with `assocNat`, `assocUnit`, `assocCounit`, `pentagonator`,
   the unitors `lunit`/`runit`/`lunitInv`/`runitInv` with `lunitNat`, `runitNat`, the 2-unitors, the hexagon components `hexRVar₁`,
   `hexSVar₁`, the unit constraints `mapId`, the splittings `tensorLeftFivefold`/`tensorRightFivefold`, and the associators and
   unitors `α_`, `λ_`, `ρ_` of `B` that `≪⊗≫` inserts), every cell whiskered by the 1-cells it does not touch.
2. *Casts.* Under GM1–GM3 every (E3) cell is a cast (T8–T15); under QS.1 (`hexagonR_eqToIso`, `hexagonS_eqToIso`) the hexagon
   components are casts (T25), so each hexagon expansion `β_{f⊗W;Y} = Σ_{f,b_{W,Y}} ; (β_{f;Y} ⊗ W)` of `braidNat_tensor_*` holds up
   to casts; under CSS.2(a) and the unit fields the unit crossings and `b_{I,X}`, `b_{X,I}` are casts (T23, T24); under **QS.2**
   (`braidNat_id_fst`, `braidNat_id_snd`: `β_{(f,g)}` is the identity when `f` or `g` is an identity) EVERY one-sided crossing
   `β_{f;Y}`, `β'_{X;g}` of both words and both YB-cells `Y₁`, `Y₂` are casts (T16 generalized: `braidNat f (𝟙 Y) = eqToIso _`,
   `braidNat (𝟙 X) g = eqToIso _` are the fields themselves); under **QS.3** (`tensor_mapComp_braid_fst/snd`) the interchangers
   with a braiding component, `Σ_{C',b_{A,a}}`, `Σ_{b_{A,a},E'}`, `Σ_{M,b_{a,Aa}}` and the two `Σ` of each hexagon expansion, are casts
   (a kit row `blockInterchange_braid_eqToHom` to add: `blockInterchange` is `unitBlockMerge ≪≫ (blockUnitMerge).symm`, two
   tensorators at a pair with a braiding component plus unit constraints); under the σ block (`syllepsis_eqToIso`) `N₁`, `N₂` are
   casts (T6, T7), and then `Θ_{A,A} = cyclicShiftBraid A a A a` is a cast outright (its letters: `Y₁`, `N₁`, `N₂⁻¹`, `Y₂⁻¹`, hexagon
   components, pentagonators, `a`-cells, units and counits — all casts). The two `braidNat` with two non-identity arguments
   that `s1`, `s2`, `s4` contain, `braidNat d.coev d.coev`, `braidNat (M ⊗ₘ 𝟙 a) (𝟙 A ⊗ₘ 𝟙 a)` and `braidNat d.ev d.ev`, are
   not casts; by `StrongTrans.naturality_comp` at `(C',C') = (C',1) ⊙ (1,C')` each is the pasting of two one-sided crossings,
   hence `=ᶜ` a cast as well (this is the node's step 5 read under QS.2; alternatively Schommer-Pries's Lemma
   `lma:QSbraidinggivenbyinterchange`, `chap2-SymBicat.tex` line 2413: `β_{(f,f')}` is the inverse of the interchanger
   `φ_{(f',id),(id,f)} ▷ β`, so these three cells are `=ᶜ` the inverse interchangers `Σ⁻¹_{C',C'}`, `Σ⁻¹_{M⊗a,…}`, `Σ⁻¹_{E',E'}`
   whiskered by the braiding).
3. *What remains.* After step 2, `W_L =ᶜ Σ'_{C',C'} ; Σ'_{M⊗a,1} ; Σ'_{E',E'}` (the three interchanger-forms of the `b_{(f,g)}` of
   `s1`, `s2`, `s4`, the middle one a cast since one argument is `U_{Aa}`, GM3 cubical) and
   `W_R =ᶜ Σ_{E',E'} ; Σ_{C',C'} ; Σ_{C',M⊗a} ; Σ_{E',E'} ; Σ_{M,C'} ; Σ⁻¹_{E',E'}` (the six interchangers of the node's `W_R` whose
   arguments are both generating events; the one-sided crossings between them are casts). Both are words in the Gray interchangers
   `blockInterchange f g` at `f, g ∈ {C', E', M ⊗ₘ 𝟙 a}` between the same 1-cells `Ω =ᶜ Ω'`-forms; (a°) is then an equation in the
   Gray monoid `(B, ⊗)` with generators `C', E', M`: it is closed by the pseudofunctor axioms of `⊗` (`Pseudofunctor.map₂_associator`,
   `mapComp_naturality_left/right` — `Σ` natural in each argument and compatible with `⊙`: `Σ_{f⊙f',g} = Σ_{f,g} ; Σ_{f',g}`),
   the interchange law of `B` (`whisker_exchange`) and the cubical identities `Σ_{1,g} = Σ_{f,1} = id` (GM3), by moving the
   middle `Σ_{E',E'}` of `W_R` past the casts to cancel `Σ⁻¹_{E',E'}` (`Iso.hom_inv_id`) and reading `Σ_{C',M⊗a} ; Σ_{M,C'}`
   as `Σ_{C', (M⊗a) ⊙ (1⊗…)}`-compatibility at `M` on the first strand against the second: the node's "carrying the inner
   pair's atoms one at a time around the outer pair's strands" is, after the crossings have become casts, the
   two interchangers of `C'` with `M ⊗ a` in opposite orders, which cancel by `mapComp_naturality` and the cubical identity.
   The exact rewriting is to be worked out when the fields have landed (it is the one open point, G1's estimate 24–48 h
   with [N][σ], the desk's 2–4 d); nothing in it is a coherence theorem.
4. *(b°)* is (a°) with the two pairs and the direction of the loop exchanged: the same alphabet, `W'_L = sigmaLower d d (𝟙 A) M`
   has `s2 = braidNat (𝟙 A ⊗ₘ 𝟙 a) (M ⊗ₘ 𝟙 a)` (a cast under QS.2) in place of `s2 = braidNat (M ⊗ₘ 𝟙 a) (𝟙 A ⊗ₘ 𝟙 a)`, and
   `W_R⁻¹ = (necklaceTransport d M).symm` is the inverse word; step 3 applies verbatim. (Alternatively (b°) follows from (a°)
   and the involutivity `sigmaLower d d (𝟙 A) M = (sigmaLower d d M (𝟙 A)).symm`, which under the σ block is itself a cast
   equation: `b ⊙ b = 𝟙` up to cast, `necklaceRouteInv_eq_symm_of_sigma_involutive`.)
5. *Edge checks.* Both sides are isomorphisms `Ω ≅ Ω'` of `B(I, I)` with the same endpoints (`necklaceLower d d M (𝟙 A)` and
   `necklaceLower d d (𝟙 A) M`, by the types of `sigmaLower` and `necklaceTransport`); in a strict symmetric monoidal 2-category
   (every structure 2-cell an identity) both are identities; the number of crossings of each pair of strands agrees on the two sides
   modulo the two full twists removed by `N₁`, `N₂` (the node's consistency checks). Under the fully weak classes (the current
   library) the statement compiles as written (no quasistrict field is used in the statement). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section WordEquation

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **The strand transport read in the necklace**, `σ°_M := κ°_{A,A}(M,U)⁻¹ ; (Σ⁺_M)⁻¹ ; τ°_M ; Σ⁻_M ; κ°_{A,A}(U,M) :
Φ_{A,A}(M, U_A) ≅ Φ_{A,A}(U_A, M)` (the node's `W_R` before the shortening and expansion of the parent's steps 4 and 6; the
parent's step 2): close the necklace around the inner pair (`kappaCoreLower⁻¹`), remove the unit box (`sigmaPlus⁻¹`), run the
strand transport `τ°_M` (`strandTransport`: the inner block through the crossing, the zigzag exchange at `E'`, back through the
crossing, past `M`, the zigzag exchange at `C'`), insert the unit box on the other side (`sigmaMinus`) and open the necklace
around the other pair (`kappaCoreLower`). In the Gray skeleton `Σ^± = id` and
`σ° = Σ⁻¹_{C',M⊗a} ; Σ⁻¹_{C',C'} ; β_{A⊗E';a} ; Σ⁻¹_{E',E'} ; [τ°] ; Σ⁻¹_{C',C'} ; Σ⁻¹_{M,E'} ; β_{A⊗E';a} ; Σ⁻¹_{E',E'}` reversed as the
parent's step 2 writes it. -/
def necklaceTransport : necklaceLower d d M (𝟙 A) ≅ necklaceLower d d (𝟙 A) M :=
  (kappaCoreLower d d M (𝟙 A)).symm ≪≫ (sigmaPlus d M).symm ≪≫ strandTransport d M ≪≫
    sigmaMinus d M ≪≫ kappaCoreLower d d (𝟙 A) M

/-- **(a°) `W_L = W_R`: the necklace swap equals the strand transport read in the necklace**, as isomorphisms
`Φ_{A,A}(M, U_A) ≅ Φ_{A,A}(U_A, M)` of `B(I, I)` (DAG node `lem_pair_swap_word_equation`, claim (a°); the module docstring
gives the node's two words, their identification with the two sides, and the proof under the quasistrict fields).
LEFT: `σ_{A,A}(M, U_A)` — the two coevaluations exchanged by `b_{(C',C')}⁻¹` after `b_{I,I}` is inserted, the box `M ⊗ a` passed
through the block braiding by `b_{(M⊗a,1)}⁻¹`, the cyclic-shift comparison `Θ_{A,A}` with its two syllepsis components, the two
evaluations exchanged by `b_{(E',E')}`. RIGHT: `σ°_M` — the necklace closed around the inner pair, the strand transport, the
necklace opened around the other pair. -/
theorem sigmaLower_eq_necklaceTransport : sigmaLower d d M (𝟙 A) = necklaceTransport d M := by
  ext
  have hN : (necklaceTransport d M).hom = (kappaCoreLower d d M (𝟙 A)).inv ≫
      ((sigmaPlus d M).inv ≫ (strandTransport d M).hom ≫ (sigmaMinus d M).hom) ≫ (kappaCoreLower d d (𝟙 A) M).hom := by
    simp only [necklaceTransport, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  obtain ⟨p₁, q₁, r₁, hσ⟩ := sigmaLower_hom_castWord d M
  obtain ⟨p₂, q₂, r₂, hκ⟩ := kappaInv_castWord₂_exch₂ d M
  obtain ⟨p₃, q₃, r₃, s₃, hτ⟩ := strandTransport_castWord₃ d M
  obtain ⟨p₄, q₄, r₄, s₄, hκ'⟩ := kappaCoreLower_hom_castWord₃ d M
  obtain ⟨_, _, hLC⟩ := lhsLetterC_castWord d M
  obtain ⟨_, _, hLE⟩ := L_E_castWord₁ d M
  obtain ⟨_, _, hK₃⟩ := K₃''_castWord₁ d M
  obtain ⟨_, _, hT₁⟩ := T₁_castWord₁ d M
  obtain ⟨_, _, _, hT₂⟩ := T₂_castWord₂ d M
  obtain ⟨_, _, hT₂ₐ⟩ := T₂ₐ_castWord₁ d M
  obtain ⟨_, _, hT₃⟩ := T₃_castWord₁ d M
  obtain ⟨_, _, hK'₂⟩ := K'₂_castWord₁ d M
  rw [hσ, hLC, hLE, hN, hκ, hτ, hκ', hK₃, hT₁, hT₂, hT₂ₐ, hT₃, hK'₂]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [reassoc_of% K₁T₁_cancel, reassoc_of% T₃K'₁_cancel]
  simp only [eqToHom_trans_assoc]
  rw [reassoc_of% K₃''T₂ₐ_cancel, reassoc_of% T₂ᵦK'₂_cancel]
  simp only [eqToHom_trans_assoc]

/-- **(b°) `W'_L = W_R⁻¹`: the necklace swap with the box on the other factor equals the inverse of the strand transport read
in the necklace**, as isomorphisms `Φ_{A,A}(U_A, M) ≅ Φ_{A,A}(M, U_A)` (DAG node `lem_pair_swap_word_equation`, claim (b°)).
LEFT: `σ_{A,A}(U_A, M)` (`sigmaLower d d (𝟙 A) M`: `b⁻¹_{(C',C')} ; b⁻¹_{(1_{Aa},M⊗a)} ; Θ_{A,A} ; b_{(E',E')}`). RIGHT:
`(σ°_M)⁻¹ = κ°(U,M)⁻¹ ; (Σ⁻_M)⁻¹ ; (τ°_M)⁻¹ ; Σ⁺_M ; κ°(M,U)`. Proof: step 4 of the module docstring. -/
theorem sigmaLower_swap_eq_necklaceTransport_symm :
    sigmaLower d d (𝟙 A) M = (necklaceTransport d M).symm := by
  rw [sigmaLower_swap_eq_symm, sigmaLower_eq_necklaceTransport]

end WordEquation

end ShadowDatum

end Cattrace
