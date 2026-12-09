import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingSyllepsisCompatMirror
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.PassPairKit
import Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit

/-!
# Involutivity of the mirrored necklace swap `σ°` over a WEAK symmetric monoidal bicategory (upper side)

DAG node `lem_necklace_swap_involutive_upper_weak` (G1; the upper mirror of G4's `lem_necklace_swap_involutive_lower_weak`,
`Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`, `sigmaLower_involutive_weak`): over a symmetric monoidal bicategory `B`
in the FULLY WEAK sense of Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, `Cattrace.Bicategory.Monoidal.Weak.Symmetric`;
Stay's definitions as the paper recalls them, no strictness; every constraint — `χ`, `ι`, `a`, `L`, `R` with their adjoint inverses and
pseudonaturality 2-cells, `π`, `λ`, `μ`, `ρ`, the braiding `b` with `b_{(f,g)}`, the hexagon modifications `R`, `S`, the syllepsis `ν` —
a genuine cell), the swap of the mirrored necklace is an involution:

`σ°_{R,S}(M, N) ; σ°_{S,R}(N, M) = id_{Φ^{mir}_{R,S}(M, N)}`.

Source: the statement is the agent's (the upper mirror of G4's re-plan of 2026-11-12 for the unit axiom of the shadow): it replaces the
region `A2 → A3` of Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Proposition 6.11, lines 1090-1111, Figure `fig:shadow_isomorphism_unit`
(PDF Figure 6.15, p. 21), read for the SECOND SHADOW of Theorem 6.18 (lines 1244-1257, the braiding before `M`; PDF Figure 6.26(B)),
which the paper does not draw. 1-categorical pattern: the symmetry axiom `c_{X,Y} ; c_{Y,X} = id` (Joyal–Street, *Braided tensor
categories*, Proposition 1, `literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` l. 521).

## The statement

Upper data `dR : ShadowDatum .upper R`, `dS : ShadowDatum .upper S` (`Cattrace.Paper.ShadowEitherSide`, over `MonoidalBicategoryStruct B`:
`C'_A = dA.coev`, `E'_A = dA.ev`, `T_A = dA.T`, `△_A = dA.triangle`), `M : R ⟶ S`, `N : S ⟶ R`. The mirrored necklace
`Φ^{mir}_{R,S}(M, N) = necklaceMirror dR dS M N : I ⟶ I` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`, re-typed over the weak
class by the in-place generalization set, landing 20261114T014010-G1-421123) is
`R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ (1' ⊗ N)) ⊙ P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I` with `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'`
(`CyclicShiftBraidingMirror`, `lem_cyclic_shift_braiding_compat_mirror`), and the swap
`σ°_{R,S}(M, N) = sigmaMirror dR dS M N : necklaceMirror dR dS M N ≅ necklaceMirror dS dR N M` is the pasting of the cells
(s1°) `s1Mirror`, (s2°) `s2Mirror`, (s3°) `cyclicShiftMirrorBraid R R' S S'` (`Θ^{mir}_{R,S}`), (s4°) `s4Mirror`. The claim:

`(sigmaMirror dR dS M N).hom ≫ (sigmaMirror dS dR N M).hom = 𝟙 (necklaceMirror dR dS M N)`,

an endo-2-cell of `necklaceMirror dR dS M N` in `B(I, I)`. (The library's name of the upper side's swap is `sigmaMirror`, the swap of the
MIRROR necklace, on which the upper rearrangement `γ^{up} = β⁻¹ ; γ° ; β` is built; hence the theorem's name.) No quasistrict lemma of this
content exists in the library: the quasistrict route to the unit axiom goes through `Cattrace.Paper.PairSwapStrandTransportMirrorDefs`,
whose `necklaceRouteInvMirror_eq_symm_of_sigma_involutive` takes an involutivity of `sigmaMirror d d` as a HYPOTHESIS (in the `Iso`
form `sigmaMirror d d (𝟙 A) M = (sigmaMirror d d M (𝟙 A)).symm`), never proving it.

## Proof (the node's eight steps; the mirror of G4's lower proof, `R_I` in place of `L_I`)

1. **The cell list.** `σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) = (s1°) ; (s2°) ; (s3°) ; (s4°) ; (s1°') ; (s2°') ; (s3°') ; (s4°')`, each a structure
   2-cell whiskered into the mirrored necklace: (s1°), (s1°') act on the prefix `R•_I ⊙ (C' ⊗ C')` and create a braiding
   `b₁° := b_{S'⊗S,R'⊗R}` resp. `b₂° := b_{R'⊗R,S'⊗S}` right after the coevaluations (`braidUnitRunitInvIso⁻¹` then `b_{(C'_S,C'_R)}⁻¹`,
   the unit cell of `lem_braiding_unit` at `R•_I`); (s2°), (s2°') carry it past the box factor `((· ⊗ ·) ⊗ (· ⊗ ·))` (`braidNat`);
   (s3°), (s3°') past `P^{mir}` (`cyclicShiftMirrorBraid`); (s4°), (s4°') past the evaluations, where `braidUnitRunitIso` removes it before
   `R_I`. `b₁°` is ahead of `b₂°` at every stage. Every cell is a genuine cell of the weak structure.
2. **Reordering into level pairs** (`whisker_exchange`): (s1°') acts on the prefix and (s2°), (s3°), (s4°) on the factors after it, so
   they commute; likewise (s2°') with (s3°), (s4°), and (s3°') with (s4°). Hence
   `σ°σ°' = [(s1°) ; (s1°')] ; [(s2°) ; (s2°')] ; [(s3°) ; (s3°')] ; [(s4°) ; (s4°')]` — the two swaps' cells paired level by level
   (C-level, box level, P-level, E-level), the two braidings travelling together as `b₂° ⊙ b₁° = b_{X,Y} ⊙ b_{Y,X}`.
3. **The ends** (`syllepsis_unit_unit_weak`, `Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak`, G4; `lem_braiding_unit`,
   `lem_unit_equivalences_agree`, `braidUnitZeta_agree_weak` of `BraidingUnitAgreeWeak`). The two unit cells of (s1°), (s1°') compose to
   `R•_I ≅ R•_I ⊙ b_{I,I} ≅ R•_I ⊙ b_{I,I} ⊙ b_{I,I}`. `syllepsis_unit_unit_weak` states `ν_{I,I}` as the composite of the two
   braid-unit cells at `L_I`: `a°_{b,b,L_I} ; (b ◁ ζ_I) ; u_I = (ν_{I,I} ▷ L_I) ; l°_{L_I}`; its form at `R_I` follows by carrying it along
   `υ_I : L_I ≅ R_I` (`unitorsAgreeIso`) with `u_I = (b ◁ υ_I⁻¹) ; ζ_I ; υ_I⁻¹` (`braidUnitZeta_agree_weak`), and its form at `R•_I`
   through the adjoint-equivalence data of `R_I` (`braidUnitRunitInvIso` is the mate of `braidUnitRunitIso`). So the two ends
   contribute `R•_I ◁ ν⁻¹_{I,I}` before the coevaluations and `ν_{I,I} ▷ R_I` after the evaluations.
4. **C-level.** The pasting of `b_{(C'_S,C'_R)}⁻¹` and `b_{(C'_R,C'_S)}⁻¹`,
   `b_{I,I} ⊙ b_{I,I} ⊙ (C'_R ⊗ C'_S) ⇒ (C'_R ⊗ C'_S) ⊙ b_{R'⊗R,S'⊗S} ⊙ b_{S'⊗S,R'⊗R}`, is the inverse naturality cell of the composite
   transformation `b ⊙ b^{sw}` at the 1-cell `(C'_R, C'_S)` of `B × B` (`syllepsisSrcNat`; `iterNat_comp` of
   `Cattrace.Bicategory.StrongTransNaturalityComposite`, `lem_strong_trans_naturality_composite`). By the modification axiom of `ν`
   (`SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality C'_R C'_S`, `Cattrace.Bicategory.Monoidal.Weak.Sylleptic`) it equals
   `(ν_{I,I} ▷ (C'_R ⊗ C'_S)) ; l° ; r°⁻¹ ; ((C'_R ⊗ C'_S) ◁ ν⁻¹_{R'⊗R,S'⊗S})`.
5. **Box level.** Likewise the pasting of (s2°), (s2°') is the inverse naturality cell of `b ⊙ b^{sw}` at `((1 ⊗ M), (1' ⊗ N))`, equal by
   the modification axiom to `(ν_{R'⊗R,S'⊗S} ▷ boxes) ; l° ; r°⁻¹ ; (boxes ◁ ν⁻¹_{R'⊗S,S'⊗R})`.
6. **P-level, the structure-only identity.** The pasting of (s3°), (s3°'),
   `(b_{R'⊗S,S'⊗R} ◁ Θ^{mir}_{R,S}) ; (Θ^{mir}_{S,R} ▷ b_{R⊗R',S⊗S'})`, equals
   `(ν_{R'⊗S,S'⊗R} ▷ P^{mir}_{R,S}) ; l° ; r°⁻¹ ; (P^{mir}_{R,S} ◁ ν⁻¹_{S⊗S',R⊗R'})`: `cyclicShiftMirrorBraid_syllepsis_compat R R' S S'`
   (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingSyllepsisCompatMirror`, `lem_cyclic_shift_braiding_syllepsis_compat_mirror`) —
   `P^{mir}` is a composite of associators and one braiding, not a 1-cell `f ⊗ g`, so this is an identity among structure cells, not an
   instance of the modification axiom.
7. **E-level.** The pasting of (s4°), (s4°') before the unit cells is the inverse naturality cell of `b ⊙ b^{sw}` at `(E'_S, E'_R)`, equal by
   the modification axiom to `(ν_{S⊗S',R⊗R'} ▷ (E'_S ⊗ E'_R)) ; l° ; r°⁻¹ ; ((E'_S ⊗ E'_R) ◁ ν⁻¹_{I,I})`; then the ends of step 3 give
   `ν_{I,I} ▷ R_I` after the evaluations.
8. **Assembly.** Substituting 3-7 into 2, each `ν⁻¹_Z` is followed, after unitors of `⊙`, by `ν_Z` at the same factor (`ν⁻¹ ; ν = id`: the
   first `ν⁻¹_{I,I}` against the C-level's `ν_{I,I}`, the C-level's `ν⁻¹_{R'⊗R,S'⊗S}` against the box level's, …, the E-level's `ν⁻¹_{I,I}`
   against the end's `ν_{I,I}`), and the unitors compose to the identity by the coherence of `B` for `⊙`. Hence
   `σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) = id`. Region by region (SETUP.md direction 4): four modification-axiom squares, one structure-only
   identity, two unit ends, coherence of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-! ### The regions as lemmas

The proof is the lower module's (`Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`, `sigmaLower_involutive_weak`)
transcribed through the mirror dictionary `L•_I, L_I ↦ R•_I, R_I` (`lunitInv, lunit ↦ runitInv, runit`; `braidUnitLunitInvIso,
braidUnitLunitIso ↦ braidUnitRunitInvIso, braidUnitRunitIso`), `s1, s2, s4, sigmaLower ↦ s1Mirror, s2Mirror, s4Mirror, sigmaMirror`,
`cyclicShift, cyclicShiftBraid ↦ cyclicShiftMirror, cyclicShiftMirrorBraid`, `cyclicShiftBraid_syllepsis_compat ↦
cyclicShiftMirrorBraid_syllepsis_compat`, every 0-cell word reversed; the level squares are `b_{(C'_S,C'_R)}⁻¹`, `b_{(1'⊗N,1⊗M)}⁻¹`,
`Θ^{mir}_{R,S}`, `b_{(E'_R,E'_S)}⁻¹` and the syllepsis runs `ν_{I,I} → ν_{R'⊗R,S'⊗S} → ν_{R'⊗S,S'⊗R} → ν_{S⊗S',R⊗R'} → ν_{I,I}`.
The side-independent regions are the public kits `Cattrace.Bicategory.PassPairKit` (`lem_pass_pair_kit`: steps 2 and 8, the
calculus `nuConj`, `nuConjEnd`, `pairPass`, `passConsEnd`, `pairEnd`, `swapEnd` and its laws) and
`Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit` (`lem_syllepsis_pass_pair_kit`: `pairPass_braidNat_inv`, steps 4, 5 and 7 at
once; `braidUnitBetaPair_eq_syllepsis`, `braidUnitBeta_insPair`, `braidUnitBeta_remPair`, step 3's ends — the bare identity
`(b ◁ β_I) ; r° ; β_I = ν_{I,I}` has no side, so the carrying `L_I → R_I → R•_I` of the plan's step 3 is not needed). This side's
own regions are private: `pairPass_cyclicShiftMirrorBraid` (step 6, `cyclicShiftMirrorBraid_syllepsis_compat`, a named `sorry`
blocked on the human's decision), `ins_pair`, `rem_pair` (the kit's ends at `R•_I`, `R_I`) and `sigmaMirror_hom_eq` (step 1; the
`≪⊗≫` glue is coherence, `bicategory`). -/

open SyllepticMonoidalBicategory PassPair

section Regions

/-- Step 6, the `P`-level: the pasting of `Θ^{mir}_{R,S}` and `Θ^{mir}_{S,R}` is the conjugate of `P^{mir}_{R,S}` by `ν`,
`lem_cyclic_shift_braiding_syllepsis_compat_mirror` (`cyclicShiftMirrorBraid_syllepsis_compat`, a named `sorry` blocked on the
human's decision; cited, not derived). -/
private theorem pairPass_cyclicShiftMirrorBraid (X X' Y Y' : B) :
    pairPass (cyclicShiftMirrorBraid X X' Y Y').hom (cyclicShiftMirrorBraid Y Y' X X').hom =
      nuConj (syllepsis (X' ⊗ Y) (Y' ⊗ X)) (syllepsis (Y ⊗ Y') (X ⊗ X')) (cyclicShiftMirror X X' Y Y') := by
  dsimp only [pairPass, nuConj]
  rw [cyclicShiftMirrorBraid_syllepsis_compat X X' Y Y', Iso.hom_inv_id_assoc]

/-- Step 3, the left end: the two unit cells of (s1°), (s1°') (`braidUnitRunitInvIso⁻¹` twice) compose to `r°⁻¹ ; (R•_I ◁ ν⁻¹_{I,I})`:
`braidUnitBeta_insPair` at the prefix `R•_I`. -/
private theorem ins_pair :
    (braidUnitRunitInvIso (B := B)).inv ≫ braidUnitRunitInvIso.inv ▷ braid (unitObj B) (unitObj B) ≫
        (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).hom =
      (ρ_ (runitInv (unitObj B))).inv ≫ runitInv (unitObj B) ◁ (syllepsis (unitObj B) (unitObj B)).inv :=
  braidUnitBeta_insPair (runitInv (unitObj B))

/-- Step 3, the right end: the two unit cells of (s4°), (s4°') (`braidUnitRunitIso` twice) compose to `(ν_{I,I} ▷ R_I) ; l°`:
`braidUnitBeta_remPair` at the suffix `R_I`. -/
private theorem rem_pair :
    pairEnd (braidUnitRunitIso (B := B)).hom braidUnitRunitIso.hom =
      nuConjEnd (syllepsis (unitObj B) (unitObj B)) (runit (unitObj B)) :=
  braidUnitBeta_remPair (runit (unitObj B))

/-- Step 1: `sigmaMirror` unfolded into the swap shape — insert `b_{I,I}` after `R•_I`, pass it through the four letters by
`b_{(C'_S,C'_R)}⁻¹`, `b_{(1'⊗N,1⊗M)}⁻¹`, `Θ^{mir}_{R,S}`, `b_{(E'_R,E'_S)}⁻¹`, remove it before `R_I`; the `≪⊗≫` glue is coherence. -/
private theorem sigmaMirror_hom_eq :
    (sigmaMirror dR dS M N).hom =
      swapEnd braidUnitRunitInvIso.inv
        (passConsEnd (braidNat dS.coev dR.coev).inv
          (passConsEnd (braidNat (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).inv
            (passConsEnd (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom
              (passConsEnd (braidNat dR.ev dS.ev).inv braidUnitRunitIso.hom)))) := by
  simp only [sigmaMirror, s1Mirror, s2Mirror, s4Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, swapEnd, passConsEnd]
  bicategory

end Regions

/-- **Involutivity of the mirrored necklace swap over a weak symmetric monoidal bicategory** (DAG node
`lem_necklace_swap_involutive_upper_weak`; the upper mirror of G4's `sigmaLower_involutive_weak`; the statement replaces the region
`A2 → A3` of Campbell–Ponto's Figure 6.15, proof of Proposition 6.11, l. 1090-1111, read for the second shadow of Theorem 6.18):
`σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) = id` on `Φ^{mir}_{R,S}(M,N) = necklaceMirror dR dS M N`, where `σ° = sigmaMirror`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`) is the pasting of `s1Mirror`, `s2Mirror`, `cyclicShiftMirrorBraid`, `s4Mirror`.

**Proof** (the module docstring, steps 1-8). The eight cells of the two swaps reorder by `whisker_exchange` into four level pairs
(step 2): the two braidings `b₂° ⊙ b₁° = b_{X,Y} ⊙ b_{Y,X}` travel together from the coevaluations to the evaluations. At the C-level,
the box level and the E-level each pair is the inverse naturality cell of the composite transformation `b ⊙ b^{sw}` at a 1-cell of
`B × B` (`iterNat_comp`), hence by the modification axiom of the syllepsis (`SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality`)
equal to `ν ▷ _ ; l° ; r°⁻¹ ; _ ◁ ν⁻¹` (steps 4, 5, 7); at the P-level the pair is `cyclicShiftMirrorBraid_syllepsis_compat` (step 6,
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`); the two ends are `syllepsis_unit_unit_weak` carried from `L_I` to `R_I` and `R•_I`
by `unitorsAgreeIso`, `braidUnitZeta_agree_weak` and the mates of `braidUnitRunitIso` (step 3). Every `ν⁻¹_Z` then cancels against the
next level's `ν_Z`, and the unitors compose to the identity by coherence (step 8). ∎ -/
theorem sigmaMirror_involutive_weak :
    (sigmaMirror dR dS M N).hom ≫ (sigmaMirror dS dR N M).hom = 𝟙 _ := by
  rw [sigmaMirror_hom_eq dR dS M N, sigmaMirror_hom_eq dS dR N M, swapEnd_comp,
    pairEnd_passConsEnd, pairEnd_passConsEnd, pairEnd_passConsEnd, pairEnd_passConsEnd, rem_pair,
    pairPass_braidNat_inv, pairPass_braidNat_inv, pairPass_cyclicShiftMirrorBraid, pairPass_braidNat_inv,
    passConsEnd_nuConj, passConsEnd_nuConj, passConsEnd_nuConj, passConsEnd_nuConj, ins_pair,
    swapEnd_nuConjEnd]

end ShadowDatum

end Cattrace
