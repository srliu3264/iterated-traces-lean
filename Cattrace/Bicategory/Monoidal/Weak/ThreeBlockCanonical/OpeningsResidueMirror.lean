import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidueMirror.BraidCancel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidueMirror.LeftTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidueMirror.TailPentagon

/-!
# Instance (O°) of the coherence residue of the three-block necklace, over the weak class (upper side)

DAG node `lem_three_block_cyclic_shift_compat_weak`, instance (O°) (one of its `lean.parts`; the twin of the quasistrict
`threeBlockOpeningsResidueMirror` of `Cattrace.Paper.ThreeBlockCyclicShiftCompatOpeningsMirror` l. 395, whose statement this is word for word over
`[BraidedMonoidalBicategoryStructWeak B]`; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §4 read through the mirror dictionary of §5,
§8 item 5). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111) read for the upper side; step S7° of
`lem_shadow_three_block_openings_agree_upper_weak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section ResidueMirror

variable (X X' Y Y' Z Z' : B)

/-- INSTANCE (O°) of DAG node `lem_three_block_cyclic_shift_compat_weak` (the residue of step S7° of
`lem_shadow_three_block_openings_agree_upper_weak`; at `j = 1`: `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)` with the upper
shadow data), over the fully weak class: the two assemblies of `P°^{(3)} = cyclicShiftThreeMirror X X' Y Y' Z Z'` from the braiding of the
closed form agree — the top route's assembly `topAssemblyMirror` equals the identification of the two skeletons `skeletonLinkMirror`, the bottom
route's assembly `botAssemblyMirror` to the first-block form and the (w5°) rebracketing `cyclicShiftThreeMirrorFirstIso`. The statement is the
quasistrict `threeBlockOpeningsResidueMirror`'s word for word (the strand cells are the same genuine composites); its quasistrict proof
(`IsCast.ext`) does not carry over.
**Proof** (the node's route (B): direct, from Stay's axioms, region by region — the mirror transcription of instance (O), DAG node
`lem_three_block_openings_residue_mirror_transcription`; plan `lean/.sandbox/G2/sigma_weak/RESIDUE_O_PLAN.md` §3 with §1, §2).
Since `skeletonLinkMirror = topTailShiftMirror⁻¹ ≪≫ closingLinkMirror ≪≫ botTailShiftMirror`, the claim is `topTailShiftMirror ≫ topAssemblyMirror =
closingLinkMirror ≫ botTailShiftMirror ≫ botAssemblyMirror ≫ cyclicShiftThreeMirrorFirstIso` as 2-cells `closingSkeletonTopMirror ⟶
cyclicShiftThreeMirror`. Both words are the common prefix `openingsResiduePrefixMirror` followed by a tail after the braiding
(`openingsResidueTailTopMirror`, `openingsResidueTailShiftMirror`), up to the associators of `⊙`.
R1° `openingsResidue_braid_cancel_mirror` (`OpeningsResidueMirror/BraidCancel`): on the right side the two `rebracketPreMirror` and the two
`braidNat (𝟙 X') ρ°` (`ρ° = openRebracketMirror`, the braided strand in the first slot) cancel after `whisker_exchange`; the right side is the
prefix whiskered on `openingsResidueRightTailMirror`.
R2° `openingsResidue_left_tail_mirror` (`OpeningsResidueMirror/LeftTail`): the left side is the prefix whiskered on
`openingsResidueLeftTailMirror`, with the same glue.
R4° `openingsResidue_tail_pentagon_mirror` (`OpeningsResidueMirror/TailPentagon`): `openingsResidueLeftTailMirror.hom =
openingsResidueRightTailMirror.hom`, the six-letter pentagon identity in the tail slot — the token mirror of R4 over R3°'s normal forms
(`OpeningsResidueMirror/PentagonNormalForms` and the slot rows `PentagonNormalFormsRows2Mirror`, `…Rows2BMirror`, `…Rows2LeftMirror`): R4a°, pair Y
(`openingsResidue_tail_pentagon_pair_y_mirror`, the chain `OpeningsResidueMirror/TailPentagonPairY*`, with the F2 re-mating brick
`f2block_eq_mirror` and the top brick `fiveStrand_inv_tensorLeft_letters_mirror`), and R4b°, pair Z
(`openingsResidue_tail_pentagon_pair_z_mirror`). In the mirror the primitive pentagon cell is `pentRev` and the K5 faces close by
`pentRev_associahedron`, the associahedron of the reversed tensor product (a theorem of the weak class, not a new axiom); where the lower proof
opens the definition of `pentRev`, the mirror cites the round trips `pentRev_demate_mirror`, `pentRev_hom_eq_chain_mirror`,
`pentagonCell_hom_mirror`.
R5° (the six lines below): the three rewrites R2°, R1°, R4° give the equation after `topTailShiftMirror` (its two sides become the same term);
then `skeletonLinkMirror` is unfolded and `topTailShiftMirror⁻¹ ≫ topTailShiftMirror` cancels (`Iso.inv_hom_id_assoc`).
The node's route (A), the coherence theorem `gurski_osorno_cor_coherenceset`, was not used (blocked: 'never stated' under the ruling of
2026-10-30). No hexagon modification and no syllepsis enter: the braided strand `X'` is one letter, and the only 2-cells of the braiding are
the two `braidNat (𝟙 X') ρ°`, which cancel in R1°. ∎ -/
theorem threeBlockOpeningsResidueMirror_weak :
    (topAssemblyMirror X X' Y Y' Z Z').hom =
      (skeletonLinkMirror X X' Y Y' Z Z' ≪≫ botAssemblyMirror X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z').hom := by
  have h : (topTailShiftMirror X X' Y Y' Z Z' ≪≫ topAssemblyMirror X X' Y Y' Z Z').hom =
      (closingLinkMirror X X' Y Y' Z Z' ≪≫ botTailShiftMirror X X' Y Y' Z Z' ≪≫ botAssemblyMirror X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z').hom := by
    rw [openingsResidue_left_tail_mirror, openingsResidue_braid_cancel_mirror, openingsResidue_tail_pentagon_mirror]
  simp only [skeletonLinkMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc] at h ⊢
  rw [← h, Iso.inv_hom_id_assoc]

end ResidueMirror

end Cattrace.BraidedMonoidalBicategory
