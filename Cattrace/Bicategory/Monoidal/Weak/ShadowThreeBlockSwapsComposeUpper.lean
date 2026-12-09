import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Upper
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.IntrinsicCompose
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.LevelIdentity
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.TransportTop
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.TransportBot

/-!
# (Σ°) over a fully weak symmetric monoidal bicategory: the transported mirrored swaps compose

DAG node `lem_shadow_three_block_swaps_compose_upper_weak`, the WEAK TWIN (`dag/README.md`, the `_weak` rule; the maintainer's ruling of
2026-11-12: a twin because the quasistrict proof is a cast erasure) of `lem_shadow_three_block_swaps_compose_upper`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper`, `Cattrace.ShadowDatum.swapsComposeMirror`). The agent's statement for
Figure 6.14 read for the second shadow of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1111 and 1244-1257; the paper
asserts the region "by the naturality of the monoidal symmetry map" and draws the lower side only), over `Cattrace.SymmetricMonoidalBicategoryWeak`
(`def_symmetric_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`: braiding 1119-1121, hexagon modifications
`R`, `S` 1122-1180, pentagonator 703-720, syllepsis `ν` 1942-1954 with its axioms 1956-2085, symmetry axiom 2088-2126).

The STATEMENT is the quasistrict `swapsComposeMirror`'s text word for word with the class weakened (rule 5 keys by the binders): the transported
mirrored swaps `Σ°^{top}_1 = sigmaThreeTopMirror`, `Σ°^{bot}_j = sigmaThreeBotMirror` (defs of the Defs module `Weak.ThreeBlockCanonical.Upper`,
moved there from the quasistrict statement module with the same names, namespace and unfoldings) satisfy `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2` as
2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}` of `B(I, I)`, `Φ°_3^{[j]} = necklaceThreeMirror` at the three cyclic arguments. No transport `β` enters.

## What the weak proof replaces

The quasistrict proof (its G1 part modules `G1IntrinsicMirror`, `G1ComposeMirror`, `G1Transport*Mirror`, …) erases every structure cell but the
pseudonaturality cells of `b` to casts under the local `MonoidalBicategory.strict` / `isGrayMonoid` instances and uses G2's strand cells
`swapTopBlockMirror`, `swapBotBlockMirror`, `unitSwap*Mirror` only through their cast facts (`isCast_*`) — the erasures do not carry over (SETUP.md
direction 3); the cells themselves are cast-free and MOVED under their names into `Weak.ThreeBlockCanonical.CompatCells` (CANONICAL_FORMS v3.3 §2.2,
§15). Over weak B every cell is genuine:
the tensorators and unit constraints of `⊗`, the pseudonaturality cells of `R`, `L`, `a`, `b`, Stay's `λ`, `μ`, `ρ`, `υ_I`, the braid-unit cells
(`BraidingUnit`), `Θ^{mir}` (`cyclicShiftMirrorBraid`: `R`, `S`, `π`, `η_a`, `ε_a`, the pseudonaturality of `a` and `b`, two components of `ν`) and the
three-block braiding cell `Ξ'` (`threeBlockXi'`, with one component of `ν`).

## Proof (the node's S1°-S8°; S8° PROVED below from the four lemma nodes, stage 3; design: G2's CANONICAL_FORMS.md v3.3, md5 4836ee43 — per CANONICAL_FORMS v3.3 4836ee43; §15.1-§15.3 the v3.1-v3.3 errata —
§2.2-§2.4, §4.1, §15, with S15's design notes; the proof is carried by the four lemma nodes `lem_three_block_swaps_transport_top_upper` (B°), `lem_three_block_swaps_transport_bot_upper` (A°),
`lem_three_block_swaps_level_identity_upper` and `lem_three_block_swaps_intrinsic_compose_upper` (C°))

Conventions: `(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`; the mirrored necklace `Φ°_3^{[1]} = necklaceThreeMirror dR dS dP M N Q`
(prefix `R•_I ⊙ (R•_I ⊗ U_I)`, coevaluations `((C'_R ⊗ C'_S) ⊗ C'_P)`, boxes `(((1_R ⊗ M) ⊗ (1_S ⊗ N)) ⊗ (1_P ⊗ Q))`, the shift
`cyclicShiftThreeMirror R R' P P' S S'` — the TWO-block mirrored shift `cyclicShiftMirror R R' (S ⊗ (S' ⊗ P)) P'` at the compound block, rebracketed —,
evaluations `((E'_S ⊗ E'_P) ⊗ E'_R)`, suffix `(R_I ⊗ U_I) ⊙ R_I`); strand pairs after the boxes `Bz° = R' ⊗ S`, `By° = S' ⊗ P`, `Bx° = P' ⊗ R`,
before the evaluations `Ez° = S ⊗ S'`, `Ey° = P ⊗ P'`, `Ex° = R ⊗ R'`. The swap braiding words (v3.3 §2.2 [FIX1], §15.2: the upper words with `a•`; all in CompatCells):
`stbsm_botWord X Y Z = b_{Y⊗Z,X} ⊙ a•_{X,Y,Z} : (Y ⊗ Z) ⊗ X → (X ⊗ Y) ⊗ Z` for the bottom swaps, `threeBlockTgtA' X Y Z = Ρ'_{X,Y,Z} ⊙ a•` for the
top swap and `threeBlockSrcA' = Λ' ⊙ a•` for the composite of two bottom words, with the naturality cells `stbsm_botNat`, `stbsm_tgtNat`, `stbsm_srcNat`
(compNat of `braidNat` and `assocInvNat`); the direction convention of the quasistrict `G1IntrinsicMirror`: the letters of a level move to the TARGET
necklace's order and the word is the braid of the INVERSE permutation (the bottom swap `Φ°_3^{[1]} → Φ°_3^{[2]}` moves the first letter to the last
place and carries `stbsm_botWord`, which brings the last block to the front; the top swap moves the last letter to the front and carries `Ρ' ⊙ a•`).

* *S1°* (both sides as lists of cells). `Σ°^{top}_1` = the inverses of (w1°)-(w5°) of `omegaTopMirror dR dS dP M N Q`, then `sigmaTopMirror` =
  `sigmaMirror dR dP (M ≫ (dS.T ≫ N)) Q`: (s1°) `s1Mirror dR dP` (the unit cell `braidUnitRunitInvIso` and `braidNat` at `(C'_P, C'_R)`), (s2°)
  `s2Mirror` (`braidNat` at the boxes `(1_P ⊗ Q, 1_R ⊗ F)`, `F = M ≫ (dS.T ≫ N)`), (s3°) `Θ^{mir}_{R,P} = cyclicShiftMirrorBraid R R' P P'`, (s4°)
  `s4Mirror` (`braidNat` at `(E'_R, E'_P)` and `braidUnitRunitIso`), then (w1°)-(w5°) of `omegaBotMirror dP dR dS Q M N`. `Σ°^{bot}_1 ; Σ°^{bot}_2` is the
  analogous list twice (`sigmaMirror dR dS M G`, `G = N ≫ (dP.T ≫ Q)`, with `Θ^{mir}_{R,S}`; then `sigmaMirror dS dP N G'`, `G' = Q ≫ (dR.T ≫ M)`, with
  `Θ^{mir}_{S,P}`), the two openings of `Φ°_3^{[2]}` between them NOT cancelling (different passengers). All cells genuine (see above).
* *S2°* (decomposition at the composite boxes; the S2° toolkit of G2's `Weak/ThreeBlockCells/*`): the (s2°) cells at `1 ⊗ F`, `1 ⊗ G`, `1 ⊗ G'`
  (right-nested 7-factor words) into the cells at the factors by `braidNat_comp` (iterated; `iterNat_comp` of `StrongTransNaturalityComposite`), the
  slot lifts `tensorLeft_map₂_whiskerLeft_weak` / `…whiskerRight_weak` (`Weak.ThreeBlockCells.TensorSlotLift`), the unit cells at composites
  `runitInvNat_comp_hom`, `lunitNat_comp_hom` (`…UnitNatComp`), the interchange cells at composites `blockInterchange_comp_right`
  (`…BlockInterchangeComp` l. 85; the library's `blockInterchange_comp` of `SlotUnitForms` is the first-argument fact), `assocNat_id_comp_id` (the cell;
  its hom equation `assocNat_id_comp_id_hom` of `…AssocSlotComp`) — the toolkit's landed names, v3.3 §15.3;
  the (s1°)/(s4°) cells paste with the cell at the opened pair to the cells at the compound coevaluation / evaluation (`braidNat_comp` backwards).
* *S3°-S4°* (sorting = the TRANSPORT IDENTITIES, the swaps' canonical form `Σ° = T°`): each swap transported through its two openings equals the
  INTRINSIC swap on `Φ°_3` — (B°) `σ°^{top}_1 ; ω°^{bot}_3 = ω°^{top}_1 ; T°^{top}_1` and (A°) `σ°^{bot}_j ; ω°^{top}_{j+1} = ω°^{bot}_j ; T°^{bot}_j` — where
  `T°^{top}_1 = stbsm_swapTopIntrinsic dR dS dP M N Q`, `T°^{bot}_j = stbsm_swapBotIntrinsic …` (CompatCells, moved from `G1IntrinsicMirror`) are, level by
  level: the word's own unit cell at the prefix (`unitSwapTopPreMirror` / `unitSwapBotPreMirror` of CompatCells, from the braid-unit
  cells of `BraidingUnit` and the word's unit-associator cells), the naturality cell of the word at the three coevaluation letters (`stbsm_tgtNat` /
  `stbsm_botNat`, inverted as in `G1IntrinsicMirror`), at the three boxes, the strand cell `Θ^{(3)mir}_{top} = swapTopBlockMirror R R' P P' S S'` /
  `Θ^{(3)mir}_{bot,j} = swapBotBlockMirror` (at `(R R' P P' S S')` for `j = 1`, `(S S' R R' P P')` for `j = 2`) at the P-level (`Θ^{mir}` at the compound block
  conjugated by `braidNat` at the pre/post rebracketings of `cyclicShiftThreeMirror` and `cyclicShiftThreeMirrorFirstIso`; the cast-free cells of
  `Paper.ThreeBlockCyclicShiftCompatMirror` MOVED under their names into CompatCells, CANONICAL_FORMS v3.3 §2.2/§15), the naturality cell at the three
  evaluations, and the suffix unit cell (`unitSwapTopSufMirror` / `unitSwapBotSufMirror`). The moves:
  `whisker_exchange` for cells on disjoint factors; `braidNat_natural` (`BraidingNaturality`) and `StrongTrans.naturality_naturality` for a (w°) cell
  inside a factor a pseudonaturality cell transports; `tensorLeftComp_natural_left/right` (`DualPairHomEquiv`) for the tensorators; and the ONE move that is none of these: `Θ^{mir}`
  sits at a 0-CELL block before the opening and the (w4°)/(w5°) cells (`strandShiftFirstMirror` / `strandShiftSecondMirror`) change that block by the
  1-cell `φ` of the opened pair's strand — carrying `Θ^{mir}` past them is its MODIFICATION AXIOM at `φ` in that slot,
  `lem_cyclic_shift_mirror_braid_naturality` (quasistrictly free, `Θ^{mir}` a cast). Then `Σ° = T°` by cancelling `(ω°)⁻¹ ; ω°` (`Iso.inv_hom_id_assoc`), and
  the claim becomes (C°) `T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2` — the 4-line Iso calculus of the quasistrict proof carries over verbatim.
* *S5°-S6°* (the LEVEL IDENTITY `lem_three_block_swaps_level_identity_upper`, `Ξ'` at ALL THREE levels and at the unit level; G4's correction of its
  lower twin; the landed `stbsm_level` without its cast facts): at each level the two bottom naturality cells paste (`compNat`, up to the `⊙`-associators
  between `stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z` and `threeBlockSrcA' X Y Z`) to the `Λ' ⊙ a•`-naturality cell `stbsm_srcNat`, which
  `threeBlockXi'_naturality` (`Ξ' ▷ a• = threeBlockXiIsoA' : threeBlockSrcA' ≅ threeBlockTgtA'`, `lem_three_block_braiding_modification`) turns into the
  `Ρ' ⊙ a•`-naturality cell `stbsm_tgtNat` — the landed cast-free `stbsm_xiA_naturality`, `stbsm_srcNat_hom` and their inverted form `stbsm_tgtNat_inv`
  (`(stbsm_tgtNat h f g).inv = (threeBlockXiIsoA' X Y Z).inv ▷ _ ≫ (stbsm_srcNat h f g).inv ≫ _ ◁ (threeBlockXiIsoA' X' Y' Z').hom`), MOVED from
  `G1IntrinsicMirror` / `G1ComposeMirror` into CompatCells (v3.3 §15.2), cited; at the unit level likewise with `Ξ'_{I,I,I}` against the words' unit cells. `Ξ'` contributes one component of
  `ν` at each use ((x5')); THIS IS WHERE THE SYLLEPSIS ENTERS beyond `Θ^{mir}` (two per `Θ^{mir}`): at the datum of `def_triangle_star` for one 0-cell
  `A` the components are `ν_{A*⊗A,A*}`, `ν_{A*,A⊗A*}`, `ν_{A,A}` — the human's pointer (SETUP.md direction 2) for the shadow's hexagon.
* *S7°* (the strand-level residue): what remains is INSTANCE (Σ°) of `lem_three_block_cyclic_shift_compat_weak` — the theorem
  `threeBlockSwapsResidueMirror_weak : (swapsResidueTopMirror R R' P P' S S').hom = (swapsResidueBotMirror R R' P P' S S').hom` of the module
  `Weak.ThreeBlockCanonical.SwapsResidue` (a `lean.parts` entry of the compat node; `swapsResidueTopMirror = (Ξ'A'(blocks) ▷ P^{(3)mir}_{[1]}) ≪≫
  swapTopBlockMirror ≪≫ (P^{(3)mir}_{[3]} ◁ Ξ'A'(E-blocks)⁻¹)`, `swapsResidueBotMirror` the pasting of the two `swapBotBlockMirror`, both in CompatCells),
  i.e. `Θ^{(3)mir}_{top} = (Ξ'A'(blocks)⁻¹ ▷ P^{(3)mir}_{[1]}) ; (botWord ◁ Θ^{(3)mir}_{bot,1}) ; (Θ^{(3)mir}_{bot,2} ▷ botWord) ; (P^{(3)mir}_{[3]} ◁ Ξ'A'(E-blocks))`
  with the `⊙`-associators — together with its unit-end companions `threeBlockSwapsResiduePrefixMirror_weak` / `threeBlockSwapsResidueSuffixMirror_weak`
  (the two bottom swaps' prefix (suffix) unit cells with `Ξ'A'_{I,I,I}` against the top swap's: `unitResidueTopPreMirror = unitResidueBotPreMirror`,
  `unitResidueTopSufMirror = unitResidueBotSufMirror`), where the unit cells of S5°-S6° are assembled. Routes of the compat node: (A)
  `gurski_osorno_cor_coherenceset` (BLOCKED "never stated"; the dependence on the human's decision stated, the residue node carrying the citation),
  (B) the sylleptic calculus from Stay's axioms.
* *S8°* (assembly): (C°) `lem_three_block_swaps_intrinsic_compose_upper` from the level identities and (Σ°) with its Prefix/Suffix companions;
  `Σ°^{top}_1 = T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2 = Σ°^{bot}_1 ; Σ°^{bot}_2` — the quasistrict `swapsComposeMirror`'s `rw` chain with the `_weak` names. ∎

S14's generalization set is landed (build f59f0240, 2026-11-14); lands with G2's Defs set (`Weak.ThreeBlockCanonical.Upper` for the statement;
`CompatCells` and `SwapsResidue` for the proof modules).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- (Σ°) for `j = 1` over the fully weak class: `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2` as 2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}` (DAG node
`lem_shadow_three_block_swaps_compose_upper_weak`, CLAIM; `Σ°^{bot}_2 = sigmaThreeBotMirror dS dP dR N Q M`). The quasistrict
`swapsComposeMirror`'s statement word for word with the class weakened; the mirror of `swapsCompose_weak`; the `Sh°`-form that
`lem_shadow_rearrangement_cocycle_upper_weak` step 5 uses — no transport `β` enters. Proof: the S8° assembly of the module
docstring — `Σ°^{top}_1 = T°^{top}_1` by (B°) `stbsm_transportTop_weak` and `(ω°)⁻¹ ; ω° = 1`, `T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2` by
(C°) `stbsm_intrinsic_compose_weak`, and `T°^{bot}_j = Σ°^{bot}_j` by (A°) `stbsm_transportBot_weak` at the two instances — the
quasistrict `swapsComposeMirror`'s `rw` chain with the `_weak` names. -/
theorem swapsComposeMirror_weak :
    (sigmaThreeTopMirror dR dS dP M N Q).hom =
      (sigmaThreeBotMirror dR dS dP M N Q).hom ≫ (sigmaThreeBotMirror dS dP dR N Q M).hom := by
  simp only [sigmaThreeTopMirror, sigmaThreeBotMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [stbsm_transportTop_weak, Iso.inv_hom_id_assoc, stbsm_intrinsic_compose_weak,
    reassoc_of% (stbsm_transportBot_weak dR dS dP M N Q), Iso.inv_hom_id_assoc, stbsm_transportBot_weak,
    Iso.inv_hom_id_assoc]

end Cattrace.ShadowDatum
