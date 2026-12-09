import Cattrace.Paper.ThreeBlockCyclicShiftCompatOpeningsMirror
import Cattrace.Paper.ThreeBlockOpeningsS7M.Compare

/-!
# The coherence residue of the three-block necklace, instance (O°), in the form step S7° of `openingsAgreeMirror` cites

DAG node `lem_three_block_cyclic_shift_compat`, INSTANCE (O°) (upper openings), stated as the residual goal of
`Cattrace.ShadowDatum.openingsAgreeMirror` (`lem_shadow_three_block_openings_agree_upper`) after its steps S1°-S6°: the
mirror erasure of every cast cell of `κ°^{(a)}_1 ; ω°^{top}_1` and `Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1` by the rows of
`Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary` (and `.ThreeBlock`, `.Wholes`), the side-independent rows of
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts`, `ShadowThreeBlockCastsMap2` and `Quasistrict`. The exact mirror of
`Cattrace.ShadowDatum.shadowThreeBlockOpeningsAgree_S7` (`Cattrace.Paper.ThreeBlockCyclicShiftCompatOpenings`), produced
the same way (`generalize_proofs` on the residual goal, G1 worker, 2026-10-31; `lean/.sandbox/G1/openingsUpper/S7_GOAL_O_MIRROR.md`).
The strand-level content of this equation is `Cattrace.BraidedMonoidalBicategory.threeBlockOpeningsResidueMirror`
(`Cattrace.Paper.ThreeBlockCyclicShiftCompatOpeningsMirror`, proved), at `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 2000000 in
/-- INSTANCE (O°) of DAG node `lem_three_block_cyclic_shift_compat` in the form step S7° of
`lem_shadow_three_block_openings_agree_upper` cites: the residual goal of `openingsAgreeMirror` after S1°-S6° as the mirror
erasure leaves it (`lean/.sandbox/G1/openingsUpper/S7_GOAL_O_MIRROR.md`; the statement text is `S7_statement_mirror.txt`
verbatim, produced by `generalize_proofs` from the goal of `Probe2.lean`; `simp only [mirror erasure set]; exact
shadowThreeBlockOpeningsAgreeMirror_S7 dR dS dP M N Q _ … _` (17 `_`) closes `openingsAgreeMirror`). The 17 hypotheses
`pf0 … pf16` are the 1-cell equalities behind the casts `eqToHom ⋯` of the goal (each the `.choose` of an `IsCastIso` row of
G4's `ShadowThreeBlockOpeningUpper.Dictionary` or of the side-independent rows, or a `.trans` of such; any proof of them is
interchangeable, `IsCast.ext`), so the theorem is stated for arbitrary proofs of them. The left side is
`(kappaTopMirror ≫ omegaTopMirror).hom`, the right side `(closedAssocMirror ≫ kappaBotMirror ≫ omegaBotMirror).hom`, each
written `eqToHom ≫ atom ≫ eqToHom ≫ …` with the GENUINE atoms (the cells the quasistrict ruling leaves weak: the
interchangers between generating 1-cells) in the library's spelling — left (7 atoms, casts `pf16 … pf9`): `dR.k3Mirror dP F`,
`dR.k10Mirror dP Q`, `compTensorRightId dP.coev dR.coev (𝟙 R' ⊗ F)`, the inner opening `innerOpenMirror dR dS M N` in the
`𝟙 dP.coev` slot (`dR.k3Mirror dS M`, `dR.w10Mirror dS N`), `compTensorRightId dP.coev (C'_R ⊗ C'_S) (boxes ≫ a ≫ (𝟙 ⊗ f°))⁻¹`,
`blockInterchange (𝟙 R' ⊗ blockCloseMirror dS P) (𝟙 P' ⊗ Q)⁻¹`; right (8 atoms, casts `pf8 … pf0`): `dR.k3Mirror dS M`,
`dR.k10Mirror dS G`, `unitBlockMerge (𝟙 R' ⊗ M) (𝟙 S' ⊗ G)⁻¹`, the inner opening `innerOpenMirror dS dP N Q` in the `𝟙 dR.coev`
slot (`dS.k3Mirror dP N`, `dS.w10Mirror dP Q`), `blockInterchange (𝟙 R' ⊗ M) (𝟙 S' ⊗ blockCloseMirror dP R)`,
`unitBlockMerge (𝟙 R' ⊗ M) ((𝟙 S' ⊗ N) ⊗ (𝟙 P' ⊗ Q))`, `tensorIdCompLeft dS.ev (blockCloseMirror dP R ⊗ 𝟙 R') dR.ev`
(`F = M ≫ dS.T ≫ N`, `G = N ≫ dP.T ≫ Q`). Fewer atoms than on the lower side (27): the mirror cells `k7°`, `k13°`, `w7°`
(`blockUnitMerge`) and the unit-partner tensorators are casts under the quasistrict ruling, where their lower twins
(`unitBlockMerge`) are Σ's.

**Source.** Campbell–Ponto, proof of Proposition 6.11 (Figure 6.14, `iterated_traces.tex` line 1111) read for the second
shadow of Theorem 6.18; DAG nodes `lem_shadow_three_block_openings_agree_upper` S3°-S7° and `lem_three_block_cyclic_shift_compat` (O°).

**Proof** (the node's S3°-S6°, then the cast residue (O°); the mirror of the lower `shadowThreeBlockOpeningsAgree_S7`).
*Sorting.* The two sides carry the same genuine atoms up to the decomposition at the composite boxes `𝟙 ⊗ F`, `𝟙 ⊗ G`
(`lem_strong_trans_naturality_composite`: `dR.k3Mirror dP F` against `dR.k3Mirror dS M` with `dS.T`'s factors,
`dR.k10Mirror dP Q` against `dR.k10Mirror dS G`; `compTensorRightId`/`tensorIdCompLeft`/`unitBlockMerge` at a composite
against the pasting at its factors) and up to the order in which they act on disjoint tensor factors (`whisker_exchange`;
the interchanger laws GM1-GM4 of `blockInterchange`/`unitBlockMerge`/`compTensorRightId`: naturality in both slots,
composition in each slot — `blockInterchange_comp_right_hom` iterated —, identity and tensor), the casts `eqToHom pfᵢ`
moving through by `eqToHom_comp_iff`/`conj_eqToHom_iff_heq`; both sides become one list of atoms in the canonical order of
S3° (splittings; the coevaluations to the front — `k3Mirror`, the inner openings; the boxes before the evaluations —
`k10Mirror`, `w10Mirror`, `unitBlockMerge` of the boxes; the evaluations to the end — `compTensorRightId`,
`blockInterchange`, `tensorIdCompLeft`). *Residue.* Between matching atoms the remaining factors are casts between the same
1-cells and agree by `IsCast.ext`; at the strand level they are the two assemblies of `cyclicShiftThreeMirror R R' P P' S S'`
from the braiding of the mirrored closed form, the instance `threeBlockOpeningsResidueMirror R dR.dual P dP.dual S dS.dual`
(`topAssemblyMirror` against `skeletonLinkMirror ≫ botAssemblyMirror ≫ cyclicShiftThreeMirrorFirstIso`), whiskered by the
prefix `runitInv I ≫ (runitInv I ⊗ 𝟙 I) ≫ ((dR.coev ⊗ dS.coev) ⊗ dP.coev) ≫ (((𝟙 ⊗ M) ⊗ (𝟙 ⊗ N)) ⊗ (𝟙 ⊗ Q))` and the suffix
`((dS.ev ⊗ dP.ev) ⊗ dR.ev) ≫ (runit I ⊗ 𝟙 I) ≫ runit I`, up to the cast bookkeeping of the sorting. ∎ -/
theorem shadowThreeBlockOpeningsAgreeMirror_S7
    (pf16 :
      dR.closedFormMirror dS dP M N Q =
        dR.coev ≫
          (𝟙 dR.dual ⊗ₘ runitInv R) ≫
            ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 P ⊗ₘ dP.coev)) ≫
              (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
                (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)
    (pf15 :
      dR.coev ≫
          (𝟙 dR.dual ⊗ₘ runitInv R) ≫
            ((𝟙 dR.dual ⊗ₘ 𝟙 R ⊗ₘ dP.coev) ≫ (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
              (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
                (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev =
        runitInv (unitObj B) ≫
          (dR.coev ⊗ₘ dP.coev) ≫
            ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
              assoc dR.dual P (dP.dual ⊗ P) ≫
                (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
                  ((𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 (unitObj B) ⊗ₘ Q)) ≫
                    (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)
    (pf14 :
      runitInv (unitObj B) ≫
          (dR.coev ⊗ₘ dP.coev) ≫
            ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
              assoc dR.dual P (dP.dual ⊗ P) ≫
                (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
                  ((𝟙 dR.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫
                    (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev =
        runitInv (unitObj B) ≫
          ((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (ShadowSide.upper.pair P dP.dual))) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf13 :
      runitInv (unitObj B) ≫
          (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (tensorFun B).map
              (dR.coev ≫
                  (𝟙 dR.dual ⊗ₘ runitInv R) ≫
                    ((𝟙 dR.dual ⊗ₘ M ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 S ⊗ₘ dS.coev)) ≫
                      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                        (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ×ₘ
                dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf12 :
      runitInv (unitObj B) ≫
          (tensorFun B).map
              (dR.coev ≫
                  (𝟙 dR.dual ⊗ₘ runitInv R) ≫
                    ((𝟙 dR.dual ⊗ₘ 𝟙 R ⊗ₘ dS.coev) ≫ (𝟙 dR.dual ⊗ₘ M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
                      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                        (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ×ₘ
                dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (tensorFun B).map
              (runitInv (unitObj B) ≫
                  (dR.coev ⊗ₘ dS.coev) ≫
                    ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
                      assoc dR.dual S (dS.dual ⊗ S) ≫
                        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                          ((𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ×ₘ
                dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf11 :
      runitInv (unitObj B) ≫
          (tensorFun B).map
              (runitInv (unitObj B) ≫
                  (dR.coev ⊗ₘ dS.coev) ≫
                    ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
                      assoc dR.dual S (dS.dual ⊗ S) ≫
                        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                          ((𝟙 dR.dual ⊗ₘ 𝟙 (S ⊗ dS.dual) ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ×ₘ
                dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dR.coev ⊗ₘ dS.coev) ≫
                  ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                    assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ
                dP.coev) ≫
              (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf10 :
      runitInv (unitObj B) ≫
          (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
                (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                    assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ
                  𝟙 (ShadowSide.upper.pair P dP.dual))) ≫
              (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
              (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                  (((𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)) ≫
                    cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf9 :
      runitInv (unitObj B) ≫
          (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
              (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                  ((𝟙 (dR.dual ⊗ S ⊗ dS.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                      ((𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫
                    cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        dR.necklaceThreeMirror dS dP M N Q)
    (pf8 :
      dR.closedFormMirror dS dP M N Q =
        dR.coev ≫
          (𝟙 dR.dual ⊗ₘ runitInv R) ≫
            ((𝟙 dR.dual ⊗ₘ M ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 S ⊗ₘ dS.coev)) ≫
              (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev)
    (pf7 :
      dR.coev ≫
          (𝟙 dR.dual ⊗ₘ runitInv R) ≫
            ((𝟙 dR.dual ⊗ₘ 𝟙 R ⊗ₘ dS.coev) ≫ (𝟙 dR.dual ⊗ₘ M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
              (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫
                  (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev =
        runitInv (unitObj B) ≫
          (dR.coev ⊗ₘ dS.coev) ≫
            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
              assoc dR.dual S (dS.dual ⊗ S) ≫
                (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                  ((𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 (unitObj B) ⊗ₘ N ≫ dP.T ≫ Q)) ≫
                    (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)
    (pf6 :
      runitInv (unitObj B) ≫
          (dR.coev ⊗ₘ dS.coev) ≫
            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
              assoc dR.dual S (dS.dual ⊗ S) ≫
                (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                  ((𝟙 dR.dual ⊗ₘ 𝟙 (S ⊗ dS.dual) ⊗ₘ N ≫ dP.T ≫ Q) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 R)) ≫
                    (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev =
        dR.passengerBotMirror dS dP M N Q)
    (pf5 :
      runitInv (unitObj B) ≫
          (dR.coev ⊗ₘ dS.coev) ≫
            ((𝟙 (dR.dual ⊗ R) ⊗ₘ 𝟙 dS.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ≫
              cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (tensorFun B).map
              (dR.coev ×ₘ
                dS.coev ≫
                  (𝟙 dS.dual ⊗ₘ runitInv S) ≫
                    ((𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 P ⊗ₘ dP.coev)) ≫
                      (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫
                        (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q)) ≫
            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
              cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf4 :
      runitInv (unitObj B) ≫
          (tensorFun B).map
              (dR.coev ×ₘ
                dS.coev ≫
                  (𝟙 dS.dual ⊗ₘ runitInv S) ≫
                    ((𝟙 dS.dual ⊗ₘ 𝟙 S ⊗ₘ dP.coev) ≫ (𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
                      (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫
                        (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q)) ≫
            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
              cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (tensorFun B).map
              (dR.coev ×ₘ
                runitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dP.coev) ≫
                    ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                      assoc dS.dual P (dP.dual ⊗ P) ≫
                        (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫
                          ((𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)) ≫
            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
              cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf3 :
      runitInv (unitObj B) ≫
          (tensorFun B).map
              (dR.coev ×ₘ
                runitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dP.coev) ≫
                    ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                      assoc dS.dual P (dP.dual ⊗ P) ≫
                        (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫
                          ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)) ≫
            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
              cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
            (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫
              (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                  ((𝟙 (dR.dual ⊗ R) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ≫
                    cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf2 :
      runitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
            (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫
              (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                  (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ P ⊗ dP.dual ⊗ R)) ≫
                      (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)) ≫
                    cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
            (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫
              ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                  ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ P) ⊗ dP.dual ⊗ R))) ≫
                (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                  (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫
                    cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (pf1 :
      runitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
            (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫
              ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                  (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫
                    cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
            (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫
              ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                  cyclicShiftMirror (P ⊗ dP.dual ⊗ R) dR.dual S dS.dual ≫
                    ((𝟙 (ShadowSide.upper.pair dS.dual S) ⊗ₘ dP.blockCloseMirror R ⊗ₘ 𝟙 dR.dual) ≫ (dS.ev ⊗ₘ dR.ev)) ≫
                      runit (unitObj B))
    (pf0 :
      runitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
            (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫
              ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                  cyclicShiftMirror (P ⊗ dP.dual ⊗ R) dR.dual S dS.dual ≫
                    (dS.ev ⊗ₘ (dP.blockCloseMirror R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ≫ runit (unitObj B) =
        dR.necklaceThreeMirror dS dP M N Q) :
    eqToHom pf16 ≫
        dR.coev ◁
            (𝟙 dR.dual ⊗ₘ runitInv R) ◁
              (dR.k3Mirror dP (M ≫ dS.T ≫ N)).hom ▷
                ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
                  (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≫
          eqToHom pf15 ≫
            runitInv (unitObj B) ◁
                (dR.coev ⊗ₘ dP.coev) ◁
                  ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁
                    assoc dR.dual P (dP.dual ⊗ P) ◁
                      (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁
                        (dR.k10Mirror dP Q).hom ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≫
              eqToHom pf14 ≫
                runitInv (unitObj B) ◁
                    (compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N)).hom ▷
                      ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                        cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                  eqToHom pf13 ≫
                    runitInv (unitObj B) ◁
                        (tensorFun B).map₂
                            (dR.coev ◁
                                (𝟙 dR.dual ⊗ₘ runitInv R) ◁
                                  (dR.k3Mirror dS M).hom ▷
                                    ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                                      (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N)) ×ₘ
                              𝟙 dP.coev) ▷
                          ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                      eqToHom pf12 ≫
                        runitInv (unitObj B) ◁
                            (tensorFun B).map₂
                                (runitInv (unitObj B) ◁
                                    (dR.coev ⊗ₘ dS.coev) ◁
                                      ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                                        assoc dR.dual S (dS.dual ⊗ S) ◁
                                          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁
                                            (dR.w10Mirror dS N).hom ▷ (𝟙 dR.dual ⊗ₘ lunit P) ×ₘ
                                  𝟙 dP.coev) ▷
                              ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                                cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                          eqToHom pf11 ≫
                            runitInv (unitObj B) ◁
                                (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
                                  (compTensorRightId dP.coev (dR.coev ⊗ₘ dS.coev)
                                        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                                          assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P))).inv ▷
                                    ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                                      cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                              eqToHom pf10 ≫
                                runitInv (unitObj B) ◁
                                    (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
                                      ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁
                                        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁
                                          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁
                                            (blockInterchange (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) (𝟙 dP.dual ⊗ₘ Q)).inv ▷
                                              (cyclicShiftMirror R dR.dual P dP.dual ≫
                                                (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                                  eqToHom pf9 =
      eqToHom pf8 ≫
        dR.coev ◁
            (𝟙 dR.dual ⊗ₘ runitInv R) ◁
              (dR.k3Mirror dS M).hom ▷
                ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
                  (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫
                    (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev) ≫
          eqToHom pf7 ≫
            runitInv (unitObj B) ◁
                (dR.coev ⊗ₘ dS.coev) ◁
                  ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    assoc dR.dual S (dS.dual ⊗ S) ◁
                      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁
                        (dR.k10Mirror dS (N ≫ dP.T ≫ Q)).hom ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≫
              eqToHom pf6 ≫
                runitInv (unitObj B) ◁
                    (dR.coev ⊗ₘ dS.coev) ◁
                      (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N ≫ dP.T ≫ Q)).inv ▷
                        (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                  eqToHom pf5 ≫
                    runitInv (unitObj B) ◁
                        (tensorFun B).map₂
                            (𝟙 dR.coev ×ₘ
                              dS.coev ◁
                                (𝟙 dS.dual ⊗ₘ runitInv S) ◁
                                  (dS.k3Mirror dP N).hom ▷
                                    ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫
                                      (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))) ▷
                          (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
                            cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                      eqToHom pf4 ≫
                        runitInv (unitObj B) ◁
                            (tensorFun B).map₂
                                (𝟙 dR.coev ×ₘ
                                  runitInv (unitObj B) ◁
                                    (dS.coev ⊗ₘ dP.coev) ◁
                                      ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁
                                        assoc dS.dual P (dP.dual ⊗ P) ◁
                                          (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁
                                            (dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R)) ▷
                              (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
                                cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                          eqToHom pf3 ≫
                            runitInv (unitObj B) ◁
                                (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁
                                  (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁
                                    (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁
                                      (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
                                        (blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)).hom ▷
                                          (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                              eqToHom pf2 ≫
                                runitInv (unitObj B) ◁
                                    (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁
                                      (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁
                                        (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)).hom ▷
                                          ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
                                            (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫
                                              cyclicShiftMirror R dR.dual S dS.dual ≫
                                                (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                                  eqToHom pf1 ≫
                                    runitInv (unitObj B) ◁
                                        (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁
                                          (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁
                                            ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁
                                              (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
                                                cyclicShiftMirror (P ⊗ dP.dual ⊗ R) dR.dual S dS.dual ◁
                                                  (tensorIdCompLeft dS.ev (dP.blockCloseMirror R ⊗ₘ 𝟙 dR.dual)
                                                        dR.ev).hom ▷
                                                    runit (unitObj B) ≫
                                      eqToHom pf0 := by
  simp only [(s7m_letter_L1_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_L2_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_L3_frame dR dS dP M N Q).eq_reassoc, (s7m_unwrap_L4 dR dS dP M N Q).eq_reassoc, (s7m_unwrap_L5 dR dS dP M N Q).eq_reassoc, (s7m_letter_L6_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_L7_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_R1_frame dR dS dP M N Q).eq_reassoc, (s7m_split_R2_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_R3_frame dR dS dP M N Q).eq_reassoc, (s7m_slotform_R4 dR dS dP M N Q).eq_reassoc, (s7m_slotform_R5 dR dS dP M N Q).eq_reassoc, (s7m_respell_R3 dR dS dP M N Q).eq_reassoc, (s7m_letter_R6_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_R7_frame dR dS dP M N Q).eq_reassoc, (s7m_letter_R8_frame dR dS dP M N Q).eq_reassoc]
  simp only [(s7m_unshift_L3 dR dS dP M N Q).eq_reassoc, (s7m_unshift_L4 dR dS dP M N Q).eq_reassoc, (s7m_unshift_L5 dR dS dP M N Q).eq_reassoc,
    (s7m_unshift_L6 dR dS dP M N Q).eq_reassoc, (s7m_unshift_L7 dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [s7m_exch_L2_L3_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_cancel_L1_L3_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_f_L4_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_f_L5_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_f_L6_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [(s7m_unshift_R3 dR dS dP M N Q).eq_reassoc, (s7m_unshift_R4 dR dS dP M N Q).eq_reassoc, (s7m_unshift_R5 dR dS dP M N Q).eq_reassoc,
    (s7m_unshift_R6 dR dS dP M N Q).eq_reassoc, (s7m_unshift_R7 dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [s7_nstep_second_hom_framed₂ (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ runitInv S) ◁ ((dS.k3Mirror dP N).hom ▷ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q)))) (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev), eqToHom_trans_assoc]
  simp only [(s7m_respell_R3p dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [s7_nstep_second_hom_framed₂ (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) (𝟙 dR.dual ⊗ₘ M) (runitInv (dS.dual ⊗ S) ◁ ((𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dS.dual P (dP.dual ⊗ P) ◁ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R))))))) (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev), eqToHom_trans_assoc]
  simp only [(s7m_unwrapZ_R4 dR dS dP M N Q).eq_reassoc, (s7m_unwrapZ_R5 dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [(s7m_split_R3q_frame dR dS dP M N Q).eq_reassoc, (s7m_merge_R6 dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [CastWord₂.s7m_merge_eq (s7m_merge_R67 dR dS dP M N Q), eqToHom_trans_assoc]
  simp only [s7m_cancel_R3_R67_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [(s7m_slide_R8 dR dS dP M N Q).eq_reassoc, (s7m_split_R8n_frame dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [s7m_exch_l_a_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_o_a_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_d_o_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [(s7m_respell_l1 dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [CastWord₂.s7m_merge_eq (s7m_merge_ol_frame dR dS dP M N Q), eqToHom_trans_assoc]
  simp only [(s7m_respell_ol dR dS dP M N Q).eq_reassoc, (s7m_fslot dR dS dP M N Q).eq_reassoc, (s7m_flat_ol dR dS dP M N Q).eq_reassoc, (s7m_flat_f dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [s7_nstep_second_hom_framed₂ (runitInv (unitObj B)) ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) (𝟙 dR.dual ⊗ₘ dS.ev) (((interchanger dP.ev Q).hom ▷ lunit R)) (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev), eqToHom_trans_assoc]
  simp only [(s7m_unflat_f dR dS dP M N Q).eq_reassoc, (s7m_split_kp_frame dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [s7m_cancel_oo_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_l_d_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [s7m_exch_f_d_eq dR dS dP M N Q, eqToHom_trans_assoc]
  simp only [(s7m_split_L6_post dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc]
  simp only [(s7m_cmp_h dR dS dP M N Q).eq_reassoc, (s7m_cmp_j dR dS dP M N Q).eq_reassoc, (s7m_cmp_b dR dS dP M N Q).eq_reassoc, (s7m_cmp_a dR dS dP M N Q).eq_reassoc, (s7m_cmp_d dR dS dP M N Q).eq_reassoc,
    (s7m_cmp_f dR dS dP M N Q).eq_reassoc, (s7m_cmp_l dR dS dP M N Q).eq_reassoc, (s7m_flatR_h dR dS dP M N Q).eq_reassoc, (s7m_flatR_j dR dS dP M N Q).eq_reassoc, (s7m_flatR_b dR dS dP M N Q).eq_reassoc,
    (s7m_flatR_a dR dS dP M N Q).eq_reassoc, (s7m_flatR_d dR dS dP M N Q).eq_reassoc, (s7m_flatR_f dR dS dP M N Q).eq_reassoc, (s7m_flatR_l dR dS dP M N Q).eq_reassoc, eqToHom_trans_assoc, eqToHom_trans]

end Cattrace.ShadowDatum
