import Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingSyllepsisCompat
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.PassPairKit
import Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit

/-!
# The necklace swap is involutive (lower side, WEAK): `σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id`

DAG node `lem_necklace_swap_involutive_lower_weak` (G4; created 2026-11-12 on the re-plan of the lower unit chain of
Proposition 6.11; the human's decision of 2026-11-11, `SETUP.md`, and direction 4: region by region). A lower-side node with no
quasistrict node of its own: on the quasistrict route the unit axiom of Proposition 6.11 went through the triangle rotation, the
zigzag transport, the pair-swap core and a strictification theorem; on the re-planned route it is EQUIVALENT, given the hexagon
and the naturality of `θ`, to the involutivity of the shadow isomorphism (`lem_shadow_unit_right_iff_involutive`,
`Cattrace.Bicategory.ShadowUnitIffInvolutive`), which by cancelling the cusps reduces to THIS statement about the necklace
swap, a statement with no cusp and no box-specific input. It is the place where the SYMMETRY of `B` enters the unit axiom.
The module name follows the lead's convention of 2026-11-14 (`<Name>Weak` beside the originals; G1's upper mirror is
`NecklaceSwapInvolutiveUpperWeak`).

## Setting (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`, over the weak class)

`B` a symmetric monoidal bicategory in the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10
(`Cattrace.SymmetricMonoidalBicategoryWeak`, every constraint a genuine cell); lower data `dR : ShadowDatum .lower R`,
`dS : ShadowDatum .lower S` (duals `R' = dR.dual`, coevaluations `C'_R = dR.coev : I → R ⊗ R'`, evaluations
`E'_R = dR.ev : R' ⊗ R → I`; `def_1_dualizable_weak`, `def_shadow_functor_either_side` read over the weak structure);
`M : R → S`, `N : S → R`. The necklace
`Φ_{R,S}(M,N) = necklaceLower dR dS M N = L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I : I → I`,
with `P_{R,S} = cyclicShift R R' S S'` the coherence 1-cell carrying `R'` to the front. The swap
`σ_{R,S}(M,N) = sigmaLower dR dS M N : Φ_{R,S}(M,N) ≅ Φ_{S,R}(N,M)` is the composite of four structure cells whiskered into
the necklace (`def_shadow_rearrangement_either_side_lower` (S)):
* (s1) `s1 dR dS`: the unit cell `braidUnitLunitInvIso⁻¹ : L•_I ≅ L•_I ⊙ b_{I,I}` (`lem_braiding_unit` (2b), built from
  `β_I = braidUnitBeta : b_{I,I} ≅ U_{I⊗I}`) followed by `b_{(C'_R,C'_S)}⁻¹ = (braidNat dR.coev dS.coev).symm`;
* (s2) `s2 dR dS M N = (braidNat (M ⊗ 1) (N ⊗ 1')).symm`, carrying the braiding past the box factor;
* (s3) `cyclicShiftBraid R R' S S' : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}` (`lem_cyclic_shift_braiding_compat`);
* (s4) `s4 dR dS`: `b_{(E'_S,E'_R)}⁻¹ = (braidNat dS.ev dR.ev).symm` followed by the unit cell
  `braidUnitLunitIso : b_{I,I} ⊙ L_I ≅ L_I`.
`σ_{S,R}(N,M) = sigmaLower dS dR N M` is the same with `(R, M)` and `(S, N)` exchanged. The syllepsis
`ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X⊗Y}` is an invertible modification `b ⊙ b^{sw} ⇛ 1_⊗` with the
modification axiom `SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f g` (naturality cell `syllepsisSrcNat f g`,
the pasting of `b_{(f,g)}` and `b_{(g,f)}`).

## The claim

`σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id_{Φ_{R,S}(M,N)}` as 2-cells of `B(I, I)` (`sigmaLower_involutive_weak`). In words: carrying the
braiding `b_{I,I}` twice around the necklace, once for each swap, is the identity, because the two braidings travel together as
the pair `b ⊙ b^{sw}`, which the syllepsis `ν` identifies with the unit at every stage. The 1-categorical pattern is the symmetry
axiom `c_{X,Y} ; c_{Y,X} = id` of a symmetric monoidal category (Joyal–Street 1986, Proposition 1, for the unit identities that
follow from the hexagons).

## Edge checks

* Natural in `M`, `N` (every cell of `σ` is natural in them, `gammaLower_natural_left/right`); the case `N = U_S` is the one the
  unit axiom uses, and nothing special happens there.
* `R = S`, `R' = S'`, `M = N` allowed: the claim is then an endo-2-cell identity of the same necklace, still not trivial.
* One-object strict case (a symmetric monoidal category as a bicategory with one 0-cell, every constraint an identity): every
  1-cell here is `𝟙`, every cell an identity, both sides `𝟙`.
* The claim involves no cusp (`dR.triangle`, `dS.triangle` do not occur) and no box-specific input.

Conventions as in `ShadowRearrangement`: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is `α ; β`); `α_`,
`λ_`, `ρ_` the associator and unitors of `B` for `⊙`; all composites of 1-cells right-bracketed.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-! ### The regions as lemmas

The proof follows the node's eight steps region by region (`SETUP.md` direction 4). The side-independent regions are the public
kits `Cattrace.Bicategory.PassPairKit` (`lem_pass_pair_kit`: the calculus `nuConj`, `nuConjEnd`, `pairPass`, `passConsEnd`,
`pairEnd`, `swapEnd` with its laws — step 2's interchanges `pairEnd_passConsEnd`, `swapEnd_comp`, step 8's telescoping
`passConsEnd_nuConj` and final cancellation `swapEnd_nuConjEnd`) and `Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit`
(`lem_syllepsis_pass_pair_kit`: `pairPass_braidNat_inv`, steps 4, 5 and 7 at once by the modification axiom of `ν`;
`braidUnitBetaPair_eq_syllepsis`, `braidUnitBeta_insPair`, `braidUnitBeta_remPair`, step 3's two ends for any prefix and suffix).
What is this side's own stays here as private lemmas, which G1's upper mirror (`NecklaceSwapInvolutiveUpperWeak`) transcribes
through the mirror dictionary: `pairPass_cyclicShiftBraid` (step 6, `cyclicShiftBraid_syllepsis_compat`, a named `sorry` blocked on
the human's decision), `ins_pair` and `rem_pair` (the kit's ends at `L•_I`, `L_I`: the unit cells `braidUnitLunitInvIso`,
`braidUnitLunitIso` of (s1), (s4)), and `sigmaLower_hom_eq` (step 1, `sigmaLower` unfolded into the swap shape; the `≪⊗≫` glue is
coherence, `bicategory`). -/

open PassPair

section Regions

/-- Step 6, the `P`-level: the pasting of `Θ_{R,S}` and `Θ_{S,R}` is the conjugate of `P_{R,S}` by `ν`,
`lem_cyclic_shift_braiding_syllepsis_compat` (`cyclicShiftBraid_syllepsis_compat`, a named `sorry` blocked on the human's
decision; cited, not derived). -/
private theorem pairPass_cyclicShiftBraid (X X' Y Y' : B) :
    pairPass (cyclicShiftBraid X X' Y Y').hom (cyclicShiftBraid Y Y' X X').hom =
      nuConj (syllepsis (X ⊗ Y') (Y ⊗ X')) (syllepsis (X' ⊗ X) (Y' ⊗ Y)) (cyclicShift X X' Y Y') := by
  dsimp only [pairPass, nuConj]
  rw [cyclicShiftBraid_syllepsis_compat X X' Y Y', Iso.hom_inv_id_assoc]

/-- Step 3, the left end: the two unit cells of (s1), (s1') (`braidUnitLunitInvIso⁻¹` twice) compose to `r°⁻¹ ; (L•_I ◁ ν⁻¹_{I,I})`:
`braidUnitBeta_insPair` at the prefix `L•_I`. -/
private theorem ins_pair :
    (braidUnitLunitInvIso (B := B)).inv ≫ braidUnitLunitInvIso.inv ▷ braid (unitObj B) (unitObj B) ≫
        (α_ (lunitInv (unitObj B)) (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).hom =
      (ρ_ (lunitInv (unitObj B))).inv ≫ lunitInv (unitObj B) ◁ (syllepsis (unitObj B) (unitObj B)).inv :=
  braidUnitBeta_insPair (lunitInv (unitObj B))

/-- Step 3, the right end: the two unit cells of (s4), (s4') (`braidUnitLunitIso` twice) compose to `(ν_{I,I} ▷ L_I) ; l°`:
`braidUnitBeta_remPair` at the suffix `L_I`. -/
private theorem rem_pair :
    pairEnd (braidUnitLunitIso (B := B)).hom braidUnitLunitIso.hom =
      nuConjEnd (syllepsis (unitObj B) (unitObj B)) (lunit (unitObj B)) :=
  braidUnitBeta_remPair (lunit (unitObj B))

/-- Step 1: `sigmaLower` unfolded into the swap shape — insert `b_{I,I}` after `L•_I`, pass it through the four letters by
`b_{(C'_R,C'_S)}⁻¹`, `b_{(M⊗1,N⊗1')}⁻¹`, `Θ_{R,S}`, `b_{(E'_S,E'_R)}⁻¹`, remove it before `L_I`; the `≪⊗≫` glue is coherence. -/
private theorem sigmaLower_hom_eq :
    (sigmaLower dR dS M N).hom =
      swapEnd braidUnitLunitInvIso.inv
        (passConsEnd (braidNat dR.coev dS.coev).inv
          (passConsEnd (braidNat (M ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dS.dual)).inv
            (passConsEnd (cyclicShiftBraid R dR.dual S dS.dual).hom
              (passConsEnd (braidNat dS.ev dR.ev).inv braidUnitLunitIso.hom)))) := by
  simp only [sigmaLower, s1, s2, s4, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, swapEnd, passConsEnd]
  bicategory

end Regions

/-- **Involutivity of the necklace swap, lower side, weak** (DAG node `lem_necklace_swap_involutive_lower_weak`): for lower data
`dR`, `dS` at `R`, `S` and `M : R → S`, `N : S → R`,
`σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id_{Φ_{R,S}(M,N)}` as 2-cells of `B(I, I)`, with `σ = sigmaLower`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) and `Φ = necklaceLower`. Equivalently `σ_{S,R}(N,M) = σ_{R,S}(M,N)⁻¹`.

**Source.** No document states or proves it: Campbell–Ponto, proof of Proposition 6.11, `iterated_traces.tex` lines 1090-1111 and
Figure `fig:shadow_isomorphism_unit` (PDF Figure 6.15, p. 21), whose region `A2 → A3` (the double loop rearranged and contracted)
this statement replaces on the re-planned route ("all regions commute by the naturality of the monoidal symmetry map and the unit
maps", line 1111); read with the fully weak Definitions 6.3 (line 963) and 6.10 (line 1052). The statement is the agent's
(2026-11-12, the finding of the G4 worker of `lem_pair_swap_word_equation_weak`, step 8, verified by the G4 worker of
`prop_shadow_weak`); 1-categorical pattern: `c_{X,Y} ; c_{Y,X} = id`, Joyal–Street 1986, Proposition 1.

**Proof (the node's eight steps; `proof_source` by agent, 2026-11-12; region by region, SETUP.md direction 4).**

1. *The cell list.* `σ_{R,S}(M,N) ; σ_{S,R}(N,M) = (s1) ; (s2) ; (s3) ; (s4) ; (s1') ; (s2') ; (s3') ; (s4')`, each a structure
   2-cell whiskered into the necklace: (s1), (s1') act on the prefix `L•_I ⊙ (C' ⊗ C')` and create a braiding
   `b₁ := b_{R⊗R',S⊗S'}` resp. `b₂ := b_{S⊗S',R⊗R'}` right after the coevaluations; (s2), (s2') carry it past the box factor
   `((· ⊗ 1) ⊗ (· ⊗ 1))`; (s3), (s3') past the cyclic shift `P` (`cyclicShiftBraid`); (s4), (s4') past the evaluations, where the
   unit cell removes it before `L_I`. `b₁` is ahead of `b₂` at every stage (`b₂` is created after `b₁` has left the `C`-level).
   In Lean: `sigmaLower` unfolds to its four whiskered cells glued by `≪⊗≫` (`Iso.trans_hom`, the `bicategory` coherence of the
   glue), so both swaps become composites of eight whiskered cells with coherence 2-cells between them.
2. *Reordering into level pairs* (`whisker_exchange`, `mathlib_whisker_exchange`). (s1') acts on the prefix `L•_I ⊙ (C'_R ⊗ C'_S)`
   and (s2), (s3), (s4) on the factors after it, so (s1') commutes with each of them:
   `σσ' = (s1) ; (s1') ; (s2) ; (s3) ; (s4) ; (s2') ; (s3') ; (s4')`, the word after `(s1) ; (s1')` being
   `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ b₂ ⊙ b₁ ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`. Likewise (s2') (on `b₂ ⊙ boxes`)
   commutes with (s3) (on `b₁' ⊙ P_{R,S}`, `b₁' := b_{S⊗R',R⊗S'}`) and (s4) (on `b_{S'⊗S,R'⊗R} ⊙ E's ⊙ L_I`), and (s3') (on
   `b₂' ⊙ P_{S,R}`) with (s4). Hence `σσ' = [(s1) ; (s1')] ; [(s2) ; (s2')] ; [(s3) ; (s3')] ; [(s4) ; (s4')]`: the two swaps'
   cells paired level by level — `C`-level, box level, `P`-level, `E`-level — the two braidings travelling together as the pair
   `b₂ ⊙ b₁ = b_{X,Y} ⊙ b_{Y,X}` with `(X, Y)` the two strand pairs at that stage. Every exchange is
   `(f ◁ β) ; (α ▷ g') = (α ▷ g) ; (f' ◁ β)` for cells on consecutive disjoint factors (eight exchanges, with the associators of
   `B` that the bracketing needs).
3. *The ends* (`lem_syllepsis_unit_unit_weak`, `syllepsis_unit_unit_weak` of `Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak`;
   `lem_braiding_unit` (2b)). The two unit cells of (s1) and (s1') compose to
   `L•_I ≅ L•_I ⊙ b_{I,I} ≅ L•_I ⊙ b_{I,I} ⊙ b_{I,I}` (two copies of `braidUnitLunitInvIso⁻¹ = (L•_I ◁ β_I ; r°)⁻¹`). By
   `syllepsis_unit_unit_weak` — `a° ; (b ◁ ζ_I) ; u_I = (ν_{I,I} ▷ L_I) ; l°` at `L_I` — together with `braidUnitZeta_agree_weak`
   (`u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I`, so that `β_I ▷ R_I ; l° = (b ◁ υ_I⁻¹) ; ζ_I`, `braidUnitBeta_whiskerRight_runit_weak`) and the
   section identity of the right cancellation along `R_I` (`β_I ▷ R_I = u_I ; υ_I ; l°⁻¹`), the two `β_I`'s compose to `ν_{I,I}`:
   `(β_I ▷ b) ; l°_b ; β_I = ν_{I,I}` as 2-cells `b ⊙ b ⇒ U_{I⊗I}` (cancel along the adjoint equivalence `L_I` or `R_I`, the mate
   form at `L•_I` following through the adjoint-equivalence data `η^L, ε^L` of `L_I`, `lem_whisker_cancel_equivalence`). Hence the
   composite of the two unit cells of (s1), (s1') equals `(L•_I ◁ ν⁻¹_{I,I}) ; r°⁻¹` (up to the associator): the two swaps together
   CREATE the pair `b_{I,I} ⊙ b_{I,I}` as `ν⁻¹_{I,I}`. Symmetrically the two unit cells of (s4), (s4') removing `b_{I,I} ⊙ b_{I,I}`
   before `L_I` (two copies of `braidUnitLunitIso = (β_I ▷ L_I) ; l°`) compose to `(ν_{I,I} ▷ L_I) ; l°`.
4. *`C`-level.* The pasting of `b_{(C'_R,C'_S)}⁻¹` and `b_{(C'_S,C'_R)}⁻¹`,
   `b_{I,I} ⊙ b_{I,I} ⊙ (C'_S ⊗ C'_R) ⇒ (C'_S ⊗ C'_R) ⊙ b_{S⊗S',R⊗R'} ⊙ b_{R⊗R',S⊗S'}`, is the inverse of the naturality cell of the
   composite transformation `b ⊙ b^{sw}` at the 1-cell `(C'_S, C'_R) : (I, I) → (S ⊗ S', R ⊗ R')` of `B × B`
   (`syllepsisSrcNat dS.coev dR.coev = compNat (braidNat C'_S C'_R) (braidNat C'_R C'_S)`; `lem_strong_trans_naturality_composite`,
   `Cattrace.Bicategory.StrongTransNaturalityComposite`, for the compositor of a vertical composite). By the modification axiom of
   `ν` (`syllepsis_naturality dS.coev dR.coev`) it equals `(ν_{I,I} ▷ (C'_S ⊗ C'_R)) ; l° ; r°⁻¹ ; ((C'_S ⊗ C'_R) ◁ ν⁻¹_{S⊗S',R⊗R'})`:
   the pair of braidings passes the coevaluations as "`ν` at the left, `ν⁻¹` at the right".
5. *Box level.* The pasting of (s2) and (s2'),
   `b_{S⊗S',R⊗R'} ⊙ b_{R⊗R',S⊗S'} ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⇒ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⊙ b_{R⊗S',S⊗R'} ⊙ b_{S⊗R',R⊗S'}`, is the inverse
   naturality cell of `b ⊙ b^{sw}` at `((N ⊗ 1'), (M ⊗ 1)) : (S ⊗ S', R ⊗ R') → (R ⊗ S', S ⊗ R')`; by the modification axiom of `ν`
   (`syllepsis_naturality (N ⊗ 1') (M ⊗ 1)`) it equals `(ν_{S⊗S',R⊗R'} ▷ boxes) ; l° ; r°⁻¹ ; (boxes ◁ ν⁻¹_{R⊗S',S⊗R'})`.
6. *`P`-level, the structure-only identity.* The pasting of (s3) and (s3'),
   `(b_{R⊗S',S⊗R'} ◁ Θ_{R,S}) ; a⁻¹ ; (Θ_{S,R} ▷ b_{S'⊗S,R'⊗R}) ; a : b_{R⊗S',S⊗R'} ⊙ b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⇒ P_{R,S} ⊙ b_{R'⊗R,S'⊗S} ⊙ b_{S'⊗S,R'⊗R}`,
   equals `a⁻¹ ; (ν_{R⊗S',S⊗R'} ▷ P_{R,S}) ; l° ; r°⁻¹ ; (P_{R,S} ◁ ν⁻¹_{R'⊗R,S'⊗S})` by `lem_cyclic_shift_braiding_syllepsis_compat`
   (`cyclicShiftBraid_syllepsis_compat R R' S S'`, `Cattrace.Bicategory.Monoidal.CyclicShiftBraidingSyllepsisCompat`, exactly this
   shape): `Θ_{R,S} ; Θ_{S,R}` is `ν`-compatible. (`P_{R,S}` is a composite of associators and one braiding, not a 1-cell `f ⊗ g`, so
   this is not an instance of the modification axiom; it is an identity among structure cells between coherence 1-cells on
   `R, R', S, S'`, that node's own matter.)
7. *`E`-level.* The pasting of (s4) and (s4') before the unit cells,
   `b_{R'⊗R,S'⊗S} ⊙ b_{S'⊗S,R'⊗R} ⊙ (E'_R ⊗ E'_S) ⇒ (E'_R ⊗ E'_S) ⊙ b_{I,I} ⊙ b_{I,I}`, is the inverse naturality cell of `b ⊙ b^{sw}`
   at `(E'_R, E'_S) : (R' ⊗ R, S' ⊗ S) → (I, I)`; by the modification axiom of `ν` (`syllepsis_naturality dR.ev dS.ev`) it equals
   `(ν_{R'⊗R,S'⊗S} ▷ (E'_R ⊗ E'_S)) ; l° ; r°⁻¹ ; ((E'_R ⊗ E'_S) ◁ ν⁻¹_{I,I})`; then the end cells of step 3 contribute
   `(ν_{I,I} ▷ L_I) ; l°` after the evaluations.
8. *Assembly.* Substituting steps 3-7 into step 2:
   `σσ' = [L•_I ◁ ν⁻¹_{I,I}] ; [ν_{I,I} ▷ (C' ⊗ C') ; … ; (C' ⊗ C') ◁ ν⁻¹_{S⊗S',R⊗R'}] ; [ν_{S⊗S',R⊗R'} ▷ boxes ; … ; boxes ◁ ν⁻¹_{R⊗S',S⊗R'}] ;
   [ν_{R⊗S',S⊗R'} ▷ P ; … ; P ◁ ν⁻¹_{R'⊗R,S'⊗S}] ; [ν_{R'⊗R,S'⊗S} ▷ E's ; … ; E's ◁ ν⁻¹_{I,I}] ; [ν_{I,I} ▷ L_I]`, the dots being
   unitors of `⊙`. Each `ν⁻¹` is followed, after the unitors, by the same `ν` at the same factor (`ν⁻¹_Z ; ν_Z = id`,
   `Iso.inv_hom_id`: the first `ν⁻¹_{I,I}` against the `C`-level's `ν_{I,I}`, the `C`-level's `ν⁻¹_{S⊗S',R⊗R'}` against the box
   level's `ν_{S⊗S',R⊗R'}`, and so on to the `E`-level's `ν⁻¹_{I,I}` against the end's `ν_{I,I}`), and the unitors compose to the
   identity by the coherence of `B` for `⊙` (`mathlib_bicategory_coherence`, the `bicategory` tactic). Hence
   `σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id_{Φ_{R,S}(M,N)}`. Regions: four modification-axiom regions (steps 4, 5, 7 and the pairing of
   `ν`'s), one structure-only region (step 6), two unit regions (step 3), the interchange sorting (step 2). ∎

**Estimate (node).** 5-10 hand-days for this module (the sorting and the four modification regions with their unitors are routine
but long), plus its two inputs `syllepsis_unit_unit_weak` (open) and `cyclicShiftBraid_syllepsis_compat` (a named `sorry`). -/
theorem sigmaLower_involutive_weak :
    (sigmaLower dR dS M N).hom ≫ (sigmaLower dS dR N M).hom = 𝟙 _ := by
  rw [sigmaLower_hom_eq dR dS M N, sigmaLower_hom_eq dS dR N M, swapEnd_comp,
    pairEnd_passConsEnd, pairEnd_passConsEnd, pairEnd_passConsEnd, pairEnd_passConsEnd, rem_pair,
    pairPass_braidNat_inv, pairPass_braidNat_inv, pairPass_cyclicShiftBraid, pairPass_braidNat_inv,
    passConsEnd_nuConj, passConsEnd_nuConj, passConsEnd_nuConj, passConsEnd_nuConj, ins_pair,
    swapEnd_nuConjEnd]

end ShadowDatum

end Cattrace
