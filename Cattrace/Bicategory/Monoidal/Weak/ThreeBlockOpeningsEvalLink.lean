import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkGlue

/-!
# The evaluation link of the canonical lower opening: `evalLevelTop = evalLevelBot ≪≫ whisker (skeletonLink)⁻¹`

DAG node `lem_three_block_openings_eval_link` (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.3 §3 table row 3, §6 row 8;
md5 4836ee43): step S6 of `lem_shadow_three_block_openings_agree_lower_weak`, the two evaluation orders. The level isomorphisms
`evalLevelTop : W3 ≅ W4` and `evalLevelBot : W3 ≅ W4'` of `def_three_block_canonical_forms` (bc's `LowerLevels`; both from bc's `LowerLevels`; re-bound from the stand-in 2026-11-14 11:4xZ) differ exactly by the strand-skeleton link
`skeletonLink : closedSkeletonTop ≅ closedSkeletonBot` of `def_three_block_strand_skeletons` (`Weak.ThreeBlockCanonical.Strands`),
whiskered into the strand slot of `evalWordBot` (after the four prefix factors `L•_I`, `U_I ⊗ L•_I`, `C'_P ⊗ (C'_S ⊗ C'_R)`, the three boxes;
before `E'_R ⊗ (E'_P ⊗ E'_S)`, `U_I ⊗ L_I`, `L_I`). Over `[SymmetricMonoidalBicategoryWeak B]`; every cell genuine, no cast.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111), which asserts the region commutes "by the
naturality of the monoidal symmetry map and the unit maps".
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The strand-skeleton link whiskered into the strand slot of the level words: `evalWordBot ≅ evalWordTop` by `skeletonLink⁻¹`
(`closedSkeletonBot ≅ closedSkeletonTop`) under the four prefix factors, with the evaluations and the unitors as the suffix. -/
def skeletonLinkWhisker : evalWordBot dR dS dP M N Q ≅ evalWordTop dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (skeletonLink R dR.dual P dP.dual S dS.dual).symm _))))

/-- **The closing claim (the content of step S6).** The two closing isomorphisms of W3 agree up to the strand-skeleton link whiskered under the
evaluations: `evalCloseTop = evalCloseBot ≪≫ whiskerRightIso skeletonLink⁻¹ ((E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I)`.

Proof (CANONICAL_FORMS.md §3 row 3; EVAL_LINK_PLAN.md §1-§2). Both sides carry the two closing words `blockClose dP R`, `blockClose dS P` of
`closingWord` through the braiding `b_{−,R'}` and collect the evaluations: the top order P first (`evalCloseTop_hom`: the P-word split, k14-k20
at the pair P as `evalTailLower dR dP`, then `strandShiftSecond` and `closeOpen dP dS` in `omegaTopTail`, the readback), the bottom order S first
(`evalCloseBot_hom`: `slotCloseSplit`, `slotToCarried`, `boxPastClose`, `prefixRegroup`, k14-k20 at the pair S as `evalTailLower dR dS`,
`omegaBotTail`, `botAssembly⁻¹`). (1) The two crossings of each order are the pseudonaturality 2-cell of `b` at ONE composite closing 1-cell in
two groupings (`braidNat_closingCompTop_hom` for the P-grouping `(U_{R⊗P'} ⊗ blockClose dS P) ⊙ blockClose dP R`; the S-grouping likewise):
`braidNat_comp` / `squarePaste`, the pentagonators and evaluation cells k15-k20 commuted past the second crossing by `whisker_exchange` (they act
on disjoint factors). (2) The two groupings differ by the five-strand associators `openRebracket`, `openTailTop`, `openTailBot` (`fiveStrand`), so
the two composite cells differ by the pseudonaturality of `b` at `openRebracket` with `U_{R'}` in the other slot (`braidNat_natural` at the
associator 2-cells), conjugated by the two routes' k15-type pentagonators `topTailShift⁻¹`, `botTailShift`: that is `closingLink`, hence
`skeletonLink = topTailShift⁻¹ ≪≫ closingLink ≪≫ botTailShift` under the evaluation suffix (`mathlib_bicategory_coherence` for the `⊙`-associators). -/
theorem evalCloseTop_eq_evalCloseBot_skeletonLink :
    evalCloseTop dR dS dP =
      evalCloseBot dR dS dP ≪≫
        whiskerRightIso (skeletonLink R dR.dual P dP.dual S dS.dual).symm
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) := by
  ext
  rw [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, ← evalCloseTop_hom_skeletonLink dR dS dP, Category.assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- **The evaluation link (step S6).** `evalLevelTop = evalLevelBot ≪≫ whisker (skeletonLink)⁻¹` as isomorphisms `W3 ≅ W4`: the closing claim
`evalCloseTop_eq_evalCloseBot_skeletonLink` whiskered under the four prefix factors (`evalLevelTop`, `evalLevelBot` are the closing isomorphisms
under `levelPrefix` by definition). -/
theorem evalLevelTop_eq_evalLevelBot_skeletonLink :
    evalLevelTop dR dS dP M N Q = evalLevelBot dR dS dP M N Q ≪≫ skeletonLinkWhisker dR dS dP M N Q := by
  ext
  simp only [evalLevelTop, evalLevelBot, skeletonLinkWhisker, evalCloseTop_eq_evalCloseBot_skeletonLink, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]

/-- The `hom` form: `evalLevelTop.hom ≫ whisker (skeletonLink).hom = evalLevelBot.hom` (the direction the sorting lemmas use). -/
theorem evalLevelTop_hom_skeletonLink :
    (evalLevelTop dR dS dP M N Q).hom ≫ (skeletonLinkWhisker dR dS dP M N Q).inv = (evalLevelBot dR dS dP M N Q).hom := by
  rw [evalLevelTop_eq_evalLevelBot_skeletonLink]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Cattrace.ShadowDatum
