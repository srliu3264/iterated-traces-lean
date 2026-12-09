import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperShapes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsC

/-!
# Sorting the upper top opening: `kappaTopMirror ≪≫ omegaTopMirror = canonicalOpenMirror`

DAG node `lem_three_block_openings_sort_top_upper` (G2; the left route of (O°) sorted; design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4, md5 aab8048c, §3 (i), §5 the mirror dictionary, §15.3; UPPER_NOTES.md §1):
over `[SymmetricMonoidalBicategoryWeak B]`, at `j = 1` (`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, `F = M ⊙ (T_S ⊙ N)`), upper
data, the composite `κ°^{(a)}_1 ; ω°^{top}_1` of the landed cells (`kappaTopMirror = kappaMirror dR dP F Q` at the composite box `F` in the
slot `1_{R'} ⊗ (−)`, k1°-k20°; `omegaTopMirror = omegaTopOpenMirror ≪≫ omegaTopCloseMirror`) equals the canonical opening
`canonicalOpenMirror = splitIsoMirror ≪≫ coevLevelMirror ≪≫ boxLevelMirror ≪≫ evalLevelTopMirror ≪≫ assemblyTopMirror` of
`Weak.ThreeBlockCanonical.UpperLevels` (bc), as isomorphisms `closedFormMirror ≅ necklaceThreeMirror`. Every cell genuine, none a cast.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111: "all regions
commute by the naturality of the monoidal symmetry map and the unit maps"), read for the second shadow of Theorem 6.18 (the upper side,
l. 1244); the regions are steps S1°-S4° of `lem_shadow_three_block_openings_agree_upper_weak` (left route).

This module is the MIRROR of `Weak.ThreeBlockOpeningsSortTop` (G3 hand MS, md5 9e32b4aa) under the dictionary of
`def_shadow_functor_either_side`, in the same two steps: `lhs_reorderedMirror` (the mirror of MS's `lhs_reordered`, `SortTopReorder`
md5 7f8c7083, PROVED there: the left route with its cells in the canonical order — (k1°), the P-pair's coevaluation moves (k2°)-(k8°),
the slot group of `omegaTopOpenMirror` (`slotLiftMirror`), the `Q`-moves (`qMovesMirror`), the passive-block moves (`restMovesMirror`),
the evaluation tail (`evalTailUpper dR dP`), `omegaTopCloseMirror`), then `lhs_reorderedMirror_eq_levels` (the mirror of MS's
`lhs_reordered_eq_levels`: each group equals the corresponding level cells of `UpperLevels`). The grouped cells `slotLiftMirror`,
`qMovesMirror`, `restMovesMirror` are the DEFINITIONS of the part module `Weak/ThreeBlockOpenings/SortTopUpperKappa`.

## State of this module (G2 hand su, 2026-11-14)

STATEMENT module: the node's theorem `kappaTopMirror_omegaTopMirror_eq_canonicalOpenMirror` is PROVED from the two named sorries
`lhs_reorderedMirror` (node `lem_three_block_openings_sort_top_upper_reorder`; its proof is the transcription of MS's B1 chain, to be
written by G3 hand MF under the text protocol) and `lhs_reorderedMirror_eq_levels` (node `lem_three_block_openings_sort_top_upper_levels`),
each with its proof in words in its docstring. The cell-by-cell record of how MS's right-hand side was mirrored is
`lean/.sandbox/G2/sort_upper/REPORT.md` §2.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Cancel

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e e' : B}

/-- An inverse pair under two left whiskers cancels. -/
@[reassoc] private theorem wl₂_inv_hom' (p : a ⟶ b) (q : b ⟶ c) {f g : c ⟶ d} (η : f ≅ g) :
    p ◁ (q ◁ η.inv) ≫ p ◁ (q ◁ η.hom) = 𝟙 _ := by
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- An inverse pair under three left whiskers cancels. -/
@[reassoc] private theorem wl₃_inv_hom' (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) {f g : d ⟶ e} (η : f ≅ g) :
    p ◁ (q ◁ (r ◁ η.inv)) ≫ p ◁ (q ◁ (r ◁ η.hom)) = 𝟙 _ := by
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- An inverse pair under four left whiskers cancels. -/
@[reassoc] private theorem wl₄_inv_hom' (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) {f g : e ⟶ e'} (η : f ≅ g) :
    p ◁ (q ◁ (r ◁ (s ◁ η.inv))) ≫ p ◁ (q ◁ (r ◁ (s ◁ η.hom))) = 𝟙 _ := by
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- An inverse pair whiskered right by `t` and left by three 1-cells is the identity (the shape in which the
`tensorRightComp₃` interface between B3° and B4° is inserted). -/
private theorem whisker₃_inv_hom_whiskerRight' (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) {f g : d ⟶ e} (σ : f ≅ g) (t : e ⟶ e') :
    p ◁ (q ◁ (r ◁ (σ.inv ▷ t))) ≫ p ◁ (q ◁ (r ◁ (σ.hom ▷ t))) = 𝟙 (p ≫ q ≫ r ≫ g ≫ t) := by
  simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]

end Cancel

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 1600000 in
/-- **B1°**: the left route of (O°) with its cells in the canonical order (DAG node `lem_three_block_openings_sort_top_upper_reorder`, a
stage-1 part of `lem_three_block_openings_sort_top_upper`; source Campbell–Ponto, proof of Proposition 6.11, Figure 6.14, `iterated_traces.tex`
l. 1111; design CANONICAL_FORMS.md v3.4 aab8048c §3 (i), §5). The right-hand side is MS's `lhs_reordered` (`SortTopReorder`, 7f8c7083) read
cell by cell through the mirror dictionary: `shadowFunctor_lower_obj ↦ mirrorShadowFunctor_obj`, `k1 … k8 ↦ k1Mirror … k8Mirror` at
`(dP, F, Q)`, `lunitInvTensor R R' ↦ runitInvTensor R' R`, `unitBlockMerge C'_P C'_R ↦ blockUnitMerge C'_R C'_P`, `slotLift ↦ slotLiftMirror`,
`qMoves ↦ qMovesMirror`, `restMoves ↦ restMovesMirror`, `evalTailLower ↦ evalTailUpper`, `omegaTopClose ↦ omegaTopCloseMirror`, every
whiskering 1-cell mirrored (`L•_I ↦ R•_I`, `U_I ⊗ L•_I ↦ R•_I ⊗ U_I`, `C'_P ⊗ (C'_S ⊗ C'_R) ↦ (C'_R ⊗ C'_S) ⊗ C'_P`, boxes `f ⊗ 1 ↦ 1 ⊗ f`,
`a• ↦ a`, `braid R R' ↦ braid R' R`, `lunit ↦ runit` on the unit strand and `runit ↦ lunit` inside the closing words); the parenthesization
is MS's.

PROOF (in words; the transcription of MS's proof of `lhs_reordered`, every step pure bicategory or a regrouping of a landed chain).
(1) `kappaTopMirror = kappaMirror dR dP F Q` by `rfl`; regroup `kappaMirror`'s flat `≪⊗≫` chain as `e0° ≪⊗≫ k1° ≪⊗≫ [k2° … k8°] ≪⊗≫
[k9° … k12°] ≪⊗≫ k13° ≪⊗≫ [k14° … k20°]` (the mirror of MS's `kappaLower_assoc`: `unfold kappaMirror; ext; simp only [bicategoricalIsoComp,
Iso.trans_hom, Category.assoc]` — re-associating a `≪⊗≫` chain is `Category.assoc` alone, the glue between two neighbours being
determined by their 1-cells). (2) The tail `[k14° … k20°]` at `(F, Q)` is `evalTailUpper dR dP` (`UpperLevels`) whiskered under the three
leading factors `R•_I ⊙ (C'_R ⊗ C'_P) ⊙ ((1 ⊗ F) ⊗ U_{P'⊗P})` — same cells, same order, the gluings differing by associators (the mirror of
`kappaTail_eq_evalTailLower`: `ext; simp only [evalTailUpper, bicategoricalIsoComp, …]; bicategory`); `[k9° … k12°]` is `qMovesMirror dR dP Q`
under the same three factors (the mirror of `qMoves_whisker`). (3) `omegaTopMirror = omegaTopOpenMirror ≪≫ omegaTopCloseMirror`, and
`omegaTopOpenMirror` regroups (the mirror of `omegaTopOpen_eq`) as its first cell `(blockUnitMerge (1 ⊗ F) (1 ⊗ Q)).symm` under
`R•_I ⊙ (C'_R ⊗ C'_P)` — the INVERSE of `kappaMirror`'s (k13°) `blockUnitMerge (1 ⊗ F) (1 ⊗ Q)` at the composite box —, then `slotLiftMirror`
under `R•_I` with `(U_{R'⊗P} ⊗ (1 ⊗ Q)) ⊙ cyclicShiftMirror ⊙ (E'_P ⊗ E'_R) ⊙ R_I` behind, then `omegaTopOpenRestMirror = restMovesMirror`
under `R•_I ⊙ (R•_I ⊗ U_I) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P)` with `cyclicShiftMirror R R' P P' ⊙ (E'_P ⊗ E'_R) ⊙ R_I` behind (the mirror of
`restMoves_whisker`). (4) The chain calculus `bicat_trans_right` (×3) of `SortTopExchange` (pure bicategory, side-free, reused as is)
moves the plain compositions inside the chain; `congr 1; congr 1` leaves everything after `e0° ≪⊗≫ k1°`; `generalize` the `[k2° … k8°]`
block as `A`; `ext; simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, …]`. (5) A nine-step `calc` on 2-cells, each step
`bicategory` or ONE exchange lemma of `SortTopExchange`: `whiskerLeft₂_exchange_cancel` cancels (k13°) against `omegaTopOpenMirror`'s
first cell through the tail `(evalTailUpper dR dP).hom` on the suffix factors (`p = R•_I`, `q = C'_R ⊗ C'_P`, `u = blockUnitMerge (1 ⊗ F) (1 ⊗ Q)`);
`whiskerLeft_exchange_under` moves `slotLiftMirror` (on the prefix factors `(C'_R ⊗ C'_P) ⊙ ((1 ⊗ F) ⊗ U)`) past the tail, then past
`qMovesMirror` (on the suffix factors `a ⊙ (1 ⊗ a•) ⊙ … ⊙ E'_R`), then `restMovesMirror` past the tail — each a cell on an earlier factor
against a cell on a later factor, `whisker_exchange`; `bicategory` closes. The seam lesson of the node's note applies (REPORT.md §5i of
the toolkit): across `(tensorFun B).map`/`⊗ₘ` seams use `erw`, pre-associated `have`s, explicit-argument lemmas. -/
theorem lhs_reorderedMirror :
    kappaTopMirror dR dS dP M N Q ≪≫ omegaTopMirror dR dS dP M N Q =
      eqToIso (mirrorShadowFunctor_obj dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dP (M ≫ (dS.T ≫ N)) Q) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR (M ≫ (dS.T ≫ N)))
        ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
          (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
          braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dP (M ≫ (dS.T ≫ N)))
        ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
        ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5Mirror dR)
        (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫
          (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
          (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
          braid dR.dual R ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B))
        (whiskerRightIso (k6Mirror dR dP)
          ((𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
            (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
            braid dR.dual R ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev)
        (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
        (whiskerRightIso (k8Mirror dR dP (M ≫ (dS.T ≫ N)))
          ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
            (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotLiftMirror dR dS dP M N) (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (qMovesMirror dR dP Q)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerRightIso (restMovesMirror dR dS dP Q M N) (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (evalTailUpper dR dP)))))) ≪⊗≫
      omegaTopCloseMirror dR dS dP M N Q := by
  rw [show kappaTopMirror dR dS dP M N Q = kappaMirror dR dP (M ≫ (dS.T ≫ N)) Q from rfl, kappaMirror_assoc, omegaTopMirror, omegaTopOpenMirror_eq,
    kappaMirrorTail_eq_evalTailUpper, qMovesMirror_whisker, restMovesMirror_whisker, Cattrace.Bicategory.bicat_trans_right, Cattrace.Bicategory.bicat_trans_right, Cattrace.Bicategory.bicat_trans_right]
  congr 1
  congr 1
  generalize (whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR (M ≫ (dS.T ≫ N)))
      ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
        (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
        braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dP (M ≫ (dS.T ≫ N)))
      ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
        (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
      ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
        (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerRightIso (k5Mirror dR)
      (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫
        (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
        (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
        braid dR.dual R ≫ dR.ev) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (k6Mirror dR dP)
        ((𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
          (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
          braid dR.dual R ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev)
      (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
        (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
      (whiskerRightIso (k8Mirror dR dP (M ≫ (dS.T ≫ N)))
        ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) = A
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  calc _ = A.hom ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom)) ⊗≫
        ((runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ ((blockUnitMerge (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (𝟙 dP.dual ⊗ₘ Q)).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalTailUpper dR dP).hom)) ≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ ((blockUnitMerge (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (𝟙 dP.dual ⊗ₘ Q)).inv ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫
        (runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom)) ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ (evalTailUpper dR dP).hom)) ⊗≫
        (runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        rw [Cattrace.Bicategory.whiskerLeft₂_exchange_cancel]
    _ = A.hom ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom)) ⊗≫
        ((runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ◁ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalTailUpper dR dP).hom)) ≫ (runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom)) ⊗≫
        ((runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≫ (runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ◁ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalTailUpper dR dP).hom))) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        rw [Cattrace.Bicategory.whiskerLeft_exchange_under]
    _ = A.hom ⊗≫ ((runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ◁ (qMovesMirror dR dP Q).hom) ≫ (runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
        (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalTailUpper dR dP).hom)))) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ ((runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≫ (runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ◁ (qMovesMirror dR dP Q).hom)) ⊗≫
        (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalTailUpper dR dP).hom)))) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        rw [Cattrace.Bicategory.whiskerLeft_exchange_under]
    _ = A.hom ⊗≫ (runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom))) ⊗≫
        ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ◁ ((((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ (evalTailUpper dR dP).hom) ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ (runitInv (unitObj B)) ◁ ((slotLiftMirror dR dS dP M N).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫ (runitInv (unitObj B)) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom))) ⊗≫
        ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ◁ ((restMovesMirror dR dS dP Q M N).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (evalTailUpper dR dP).hom)) ⊗≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
        rw [Cattrace.Bicategory.whiskerLeft_exchange_under]
    _ = _ := by
        bicategory

/-- **B2°-B4°, C°**: the re-ordered left route (`lhs_reorderedMirror`'s right-hand side) equals the canonical opening, group by group
(DAG node `lem_three_block_openings_sort_top_upper_levels`, a stage-1 part of `lem_three_block_openings_sort_top_upper`; source
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14, `iterated_traces.tex` l. 1111; design CANONICAL_FORMS.md v3.4 aab8048c §3 (i), §5).
The mirror of MS's `lhs_reordered_eq_levels` (`ThreeBlockOpeningsSortTop`, 9e32b4aa); `canonicalOpenMirror = splitIsoMirror ≪≫
coevLevelMirror ≪≫ boxLevelMirror ≪≫ evalLevelTopMirror ≪≫ assemblyTopMirror` by bc's definition (`UpperLevels`, 5aed4ff3).

PROOF (in words; every cell genuine over the weak class, no cast; after `Iso.ext` both sides are 2-cells `closedFormMirror ⟶
necklaceThreeMirror` glued by the coherence of `⊙`, compared level by level with named intermediate words).
(B2°) The P-pair's coevaluation moves (k2°)-(k8°) at the composite box `F` are `splitIsoMirror`'s (w1°) and `coevMovePMirror`: the S2°
decomposition of `k2Mirror dR F` (= `postcompNaturality (runitEquiv B).inv (tensorLeft R') F`, `UpperCellsComp.k2Mirror_comp_hom`, the
constraints `rightUnitSource_mapComp`, `tensorLeft_mapComp_eq`), `k3Mirror dR dP F` (the first-argument `blockInterchange_comp` lifted
into the slot `1_{R'} ⊗ (−)` by the pseudofunctor `tensorLeft R'`) and `k8Mirror dR dP F` (`UpperCellsComp.k8Mirror_comp_inv` =
`assocNat_id_comp_id_hom`) into the factor cells `k2MirrorGen R'`, `k3MirrorGen R' C'_P`, `k8MirrorGen R' − (P'⊗P)`
(`KappaMirrorGenericCells2`) along the right-nested Word of `F = M ⊙ (R•_S ⊙ (U ⊗ C'_S) ⊙ a• ⊙ (E'_S ⊗ U) ⊙ L_S) ⊙ N` (the k2°/k3° runs
last-factor-first, the k8° run first-factor-first, with the tensorators `tensorLeftComp` splitting `1 ⊗ F` collected at the two ends —
the mirror of MS's Part A `prefixSorted`), followed by the merge of the seven slot factors into `(1 ⊗ F) ⊗ U_{P'⊗P}` (`tensorRightComp`,
the mirror of MS's `Mg`); the splittings `k1Mirror`/`w1Mirror` re-associated by `tensorLeftMerge_assoc` (`TensorInterchangeLeft`), and
`e0° ≪⊗≫ k1° ≪⊗≫ w1° = splitIsoMirror` by definition.
(B3°) `R•_I ◁ (slotLiftMirror ▷ Q-closing)` — the merge undone by the slot's (w1°) — together with the two slot splits of `restMovesMirror`
is `coevMoveSMirror`'s seven lifted cells and `boxMoveNMirror`'s five: `innerOpenMirror dR dS M N`'s coevaluation cells (`k2Mirror`,
`k3Mirror`, `runitInvTensor`, `k5Mirror`, `k6Mirror`, `blockUnitMerge`, `k8Mirror` at the pair `S`) lifted one at a time out of the slot
`(−) ⊗ C'_P` are `coevMoveSMirror`'s lifts (`tensorRightComp ≪≫ map₂Iso (c ×ₘ refl) ≪≫ tensorRightComp⁻¹`; the cells through `C'_R` via
`compTensorRightId`/`tensorIdCompRight` and their naturality `compTensorRightId_natural(_left)`, `tensorIdCompRight_natural(_left)`
(`CompTensorRightIdNatural`); `Pseudofunctor.map₂_associator` at the interfaces), its box cells `w9Mirror`-`w12Mirror` and the join are
`boxMoveNMirror`'s lifted `k9MirrorGen`-`k12MirrorGen` at `N` (the rfl bridges `k9Mirror_eq_w9Mirror`, `k10Mirror_eq_w10Mirror` of
`UpperCellsComp`; `k11MirrorGen`, `k12MirrorGen` of `KappaMirrorGenericCells`) and `blockUnitMerge`; bc's S-closing merge/split pair
(`coevMoveSMirror`'s merge, `boxMoveNMirror`'s split) cancels (`Iso.hom_inv_id`), its P-closing merge is exchanged past `boxMoveNMirror`
to `boxMoveQMirror`'s split.
(B4°) `qMovesMirror dR dP Q` (κ°'s (k9°)-(k12°) at `Q` as one cell on the closing word) and `restMovesMirror`'s passive-block moves (the
two `blockInterchange⁻¹` of the block `U ⊗ (1_P ⊗ Q)` past the S-closing slot factors and the join `blockUnitMerge`) are `boxMoveQMirror`:
`k9Mirror`-`k12Mirror` at `Q` are `k9MirrorGen`-`k12MirrorGen` at `Q` (rfl), the P-closing split/merge pair cancels, the two
`blockInterchange⁻¹` and the join are `boxMoveQMirror`'s own cells in the same order (`omegaTopOpenRestMirror`'s, as bc built them).
(C°) `(6-factor prefix) ◁ evalTailUpper dR dP ≪⊗≫ omegaTopCloseMirror` against `evalLevelTopMirror ≪≫ assemblyTopMirror`:
`evalCloseTopMirror`'s two `tensorLeftComp⁻¹` splitting the P-closing `U_{R'} ⊗ blockCloseMirror dP R` are `(tensorLeftComp₃ R' a• (E'_P ⊗ U)
L_R).symm` cell by cell and cancel `boxMoveQMirror`'s P-closing merge; `evalTailUpper dR dP` is κ°'s (k14°)-(k20°) at `(F, Q)` by definition;
`omegaTopCloseMirror = omegaTopTailMirror` under five factors (`strandShiftSecondMirror`, `closeOpenMirror dP dS`, distributed by
`tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp₃`), and its regrouping is `evalCloseTopMirror`'s `(tensorFun B).map₂Iso
(closeRebracketMirror⁻¹ ×ₘ refl)` / `tensorRightComp⁻¹` followed by `assemblyTopMirror`'s `topAssemblyMirror` (`Strands`), the two pairs
cancelling; the glue is the coherence of `⊙` (`bicategory`, the `≪⊗≫` hom forms by `simp only [bicategoricalIsoComp, Iso.trans_hom, …]`).
The seam lesson (the node's note; REPORT.md §5i of the toolkit): terms mixing `(tensorFun B).map`-form implicit 1-cells with `⊗ₘ`-form
ones are defeq only at default transparency — `erw`, pre-associated `have`s, explicit-argument lemmas, a final `try rfl`. -/
theorem lhs_reorderedMirror_eq_levels :
      eqToIso (mirrorShadowFunctor_obj dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dP (M ≫ (dS.T ≫ N)) Q) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR (M ≫ (dS.T ≫ N)))
        ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
          (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
          braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dP (M ≫ (dS.T ≫ N)))
        ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
        ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5Mirror dR)
        (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫
          (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
          (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
          braid dR.dual R ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B))
        (whiskerRightIso (k6Mirror dR dP)
          ((𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
            (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫
            braid dR.dual R ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev)
        (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
          (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
        (whiskerRightIso (k8Mirror dR dP (M ≫ (dS.T ≫ N)))
          ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
            (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotLiftMirror dR dS dP M N) (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (qMovesMirror dR dP Q)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerRightIso (restMovesMirror dR dS dP Q M N) (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (evalTailUpper dR dP)))))) ≪⊗≫
      omegaTopCloseMirror dR dS dP M N Q =
      canonicalOpenMirror dR dS dP M N Q := by
  have hA := congrArg Iso.hom (matchAMirror dR dS dP M N Q)
  have hB3 := congrArg Iso.hom (matchB3Mirror dR dS dP M N Q)
  have hB4i := matchB4Mirror dR dS dP M N Q
  rw [boxMoveQMirror_splitP_slot] at hB4i
  have hB4 := congrArg Iso.hom hB4i
  have hC := congrArg Iso.hom (matchCMirror dR dS dP M N Q)
  -- the three coherence cells between B3's slot form of `splitP` and B4's `splitP.symm` compose to the identity
  have hK : (BicategoricalCoherence.iso : (runitInv (unitObj B) ≫ slotW3Mirror dR dS dP M N ≫ tailSplitMirror dR dP Q) ≅ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
          ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ tailSplitMirror dR dP Q)).hom ≫
      (BicategoricalCoherence.iso : (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
          ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ tailSplitMirror dR dP Q) ≅ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
          (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫
              ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ≫
                (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)).hom ≫
      (BicategoricalCoherence.iso : (runitInv (unitObj B) ≫ slotW3Mirror dR dS dP M N ≫ tailSplitMirror dR dP Q) ≅ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
          (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫
              ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ≫
                (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)).inv = 𝟙 _ := by
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id,
    Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
    bicategory
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv,
    Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso] at hA hB3 hB4 hC hK
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, canonicalOpenMirror, splitIsoMirror, coevLevelMirror, boxLevelMirror]
  rw [reassoc_of% hA]
  rw [wl₂_inv_hom'_assoc]
  rw [← Category.id_comp (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁
    (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
      (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (qMovesMirror dR dP Q).hom))))]
  rw [← whisker₃_inv_hom_whiskerRight' (runitInv (unitObj B)) (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (tensorRightComp₃ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (dP.dual ⊗ P)) (tailSplitMirror dR dP Q)]
  simp only [Category.assoc]
  rw [reassoc_of% hB3, reassoc_of% hB4]
  simp only [wl₃_inv_hom'_assoc, wl₄_inv_hom'_assoc]
  rw [hC]
  rw [reassoc_of% hK]
  rw [wl₂_inv_hom'_assoc (runitInv (unitObj B)) (slotW3Mirror dR dS dP M N) (tailMergePMirror dR dP Q)]
  simp only [whiskerLeft_inv_hom_assoc, wl₂_inv_hom'_assoc, wl₃_inv_hom'_assoc, wl₄_inv_hom'_assoc]
  bicategory

/-- **The left route of (O°), sorted** (DAG node `lem_three_block_openings_sort_top_upper`): `κ°^{(a)}_1 ; ω°^{top}_1 = canonicalOpenMirror`,
the composite of the landed cells `kappaTopMirror` (k1°-k20° at `(F, Q)`) and `omegaTopMirror` (`omegaTopOpenMirror`, `omegaTopCloseMirror`)
equals the canonical opening `splitIsoMirror ≪≫ coevLevelMirror ≪≫ boxLevelMirror ≪≫ evalLevelTopMirror ≪≫ assemblyTopMirror`
(`UpperLevels`): the left route re-ordered (`lhs_reorderedMirror`, S1°) and read level by level (`lhs_reorderedMirror_eq_levels`, S2°-S4°).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111), read for the upper side (l. 1244);
CANONICAL_FORMS.md v3.4 aab8048c §3 (i), §5; the mirror of `kappaTop_omegaTop_eq_canonicalOpen` (MS). -/
theorem kappaTopMirror_omegaTopMirror_eq_canonicalOpenMirror :
    kappaTopMirror dR dS dP M N Q ≪≫ omegaTopMirror dR dS dP M N Q = canonicalOpenMirror dR dS dP M N Q :=
  (lhs_reorderedMirror dR dS dP M N Q).trans (lhs_reorderedMirror_eq_levels dR dS dP M N Q)

end Cattrace.ShadowDatum
