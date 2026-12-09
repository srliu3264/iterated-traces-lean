import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.LeftTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagon

/-!
# Instance (O) of the coherence residue of the three-block necklace, over the weak class

DAG node `lem_three_block_cyclic_shift_compat_weak`, instance (O) (one of its `lean.parts`; the twin of the quasistrict `threeBlockOpeningsResidue`
of `Cattrace.Paper.ThreeBlockCyclicShiftCompatOpenings` l. 393, whose statement this is word for word over `[BraidedMonoidalBicategoryStructWeak B]`;
design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §4). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`iterated_traces.tex` l. 1111); step S7 of `lem_shadow_three_block_openings_agree_lower_weak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section Residue

variable (X X' Y Y' Z Z' : B)

/-- INSTANCE (O) of DAG node `lem_three_block_cyclic_shift_compat_weak` (the residue of step S7 of
`lem_shadow_three_block_openings_agree_lower_weak`; at `j = 1`: `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)`), over the fully
weak class: the two assemblies of `P^{(3)} = cyclicShiftThree X X' Y Y' Z Z'` from the braiding of the closed form agree — the top route's
assembly `topAssembly` equals the identification of the two skeletons `skeletonLink`, the bottom route's assembly `botAssembly` to the
first-block form and the (w5) rebracketing `cyclicShiftThreeFirstIso`. The statement is the quasistrict `threeBlockOpeningsResidue`'s word for
word (the strand cells are the same genuine composites); its quasistrict proof (`IsCast.ext`) does not carry over.
**Proof** (the node's route (B): direct, from Stay's axioms, region by region; plan `lean/.sandbox/G2/sigma_weak/RESIDUE_O_PLAN.md` §1, §2).
Since `skeletonLink = topTailShift⁻¹ ≪≫ closingLink ≪≫ botTailShift`, the claim is `topTailShift ≫ topAssembly = closingLink ≫ botTailShift ≫
botAssembly ≫ cyclicShiftThreeFirstIso` as 2-cells `closingSkeletonTop ⟶ cyclicShiftThree`. Both words are the common prefix
`openingsResiduePrefix = (U_Bx ⊗ a•_{By,Z,X'}) ⊙ a•_{Bx,W,X'} ⊙ b_{Bx⊗W,X'}` followed by a tail after the braiding (`openingsResidueTailTop`,
`openingsResidueTailShift`), up to the associators of `⊙`.
R1 `openingsResidue_braid_cancel` (`OpeningsResidue/BraidCancel`): on the right side the two `rebracketPre` and the two `braidNat ρ (𝟙 X')`
(`ρ = openRebracket`) cancel after `whisker_exchange`; the right side is the prefix whiskered on `openingsResidueRightTail`.
R2 `openingsResidue_left_tail` (`OpeningsResidue/LeftTail`): the left side is the prefix whiskered on `openingsResidueLeftTail`, with the same glue.
R4 `openingsResidue_tail_pentagon` (`OpeningsResidue/TailPentagon`): `openingsResidueLeftTail.hom = openingsResidueRightTail.hom`, the six-letter
pentagon identity in the tail slot, over R3's normal forms (`OpeningsResidue/PentagonNormalForms`): R4a, pair Y
(`openingsResidue_tail_pentagon_pair_y`, with the F2 re-mating brick `f2block_eq`), and R4b, pair Z (`openingsResidue_tail_pentagon_pair_z`).
R5 (the six lines below): the three rewrites R2, R1, R4 give the equation after `topTailShift` (its two sides become the same term); then
`skeletonLink` is unfolded and `topTailShift⁻¹ ≫ topTailShift` cancels (`Iso.inv_hom_id_assoc`).
The node's route (A), the coherence theorem `gurski_osorno_cor_coherenceset`, was not used (blocked: 'never stated' under the ruling of
2026-10-30). No hexagon modification and no syllepsis enter: the braided strand `X'` is one letter, and the only 2-cells of the braiding are
the two `braidNat ρ (𝟙 X')`, which cancel in R1. ∎ -/
theorem threeBlockOpeningsResidue_weak :
    (topAssembly X X' Y Y' Z Z').hom =
      (skeletonLink X X' Y Y' Z Z' ≪≫ botAssembly X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeFirstIso X X' Y Y' Z Z').hom := by
  have h : (topTailShift X X' Y Y' Z Z' ≪≫ topAssembly X X' Y Y' Z Z').hom =
      (closingLink X X' Y Y' Z Z' ≪≫ botTailShift X X' Y Y' Z Z' ≪≫ botAssembly X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeFirstIso X X' Y Y' Z Z').hom := by
    rw [openingsResidue_left_tail, openingsResidue_braid_cancel, openingsResidue_tail_pentagon]
  simp only [skeletonLink, Iso.trans_hom, Iso.symm_hom, Category.assoc] at h ⊢
  rw [← h, Iso.inv_hom_id_assoc]

end Residue

end Cattrace.BraidedMonoidalBicategory
