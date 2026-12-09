import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsEvalLink
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTop

/-!
# (O) in a weak symmetric monoidal bicategory: the two full openings of a closed form agree

DAG node `lem_shadow_three_block_openings_agree_lower_weak`, the WEAK TWIN (`dag/README.md`, the `_weak` rule for the
two targets of 2026-11-11) of `lem_shadow_three_block_openings_agree_lower` (module
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningsAgree`, `Cattrace.ShadowDatum.openingsAgree`): the same statement
over the FULLY WEAK class `Cattrace.SymmetricMonoidalBicategoryWeak` (Stay's Definitions 6.3 and 6.10 as the paper recalls
them, `iterated_traces.tex` lines 963 and 1052; `literature/stay-compact-closed-bicategories/src/ccb.tex` lines 690-1180,
1942-1954, 2088-2126; no strictness), where every constraint cell is genuine. It is a genuine twin and not an in-place
generalization because the quasistrict module proves `openingsAgree` by the cast erasure of
`Cattrace.Paper.ThreeBlockCyclicShiftCompatOpenings` (the cast kit, `local instance MonoidalBicategory.strict`), which has no
content over a weak `B`; here the proof must carry out the node's steps S1-S7 (G1's regions of 2026-10-25, re-read over the
weak class by the G4 worker of `prop_shadow_weak` on 2026-11-12).

The data and cells are those of `def_shadow_three_block_necklace_lower` (`ShadowThreeBlockNecklace`: `closedForm = Cl_1`,
`closedForm' = Cl'_1`, `closedAssoc = Sh_R(a°_1)`, `kappaTop = κ^{(a)}_1`, `kappaBot = κ^{(b)}_1`, `necklaceThree =
Φ_3^{[1]}`), of `def_shadow_rearrangement_either_side_lower` (`ShadowRearrangement`: the twenty cells `k1`-`k20` of
`kappaLower`) and of the partial openings `omegaTop = ω^{top}_1`, `omegaBot = ω^{bot}_1` (`ShadowThreeBlockOpening`, cells
(w1)-(w5)), all stated by their modules over the weak classes once the in-place generalization set
(`coord/changes/weak_generalization.md`, G1 hand S14) has landed: this module compiles against that set
(probe overlay of 2026-11-13: rightB's `gen/ovl` plus swapped `ShadowThreeBlockOpening` l. 49 and `ShadowThreeBlockRebracket`
l. 36). Conventions as in `ShadowRearrangement`: `(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, composition
diagrammatic, `χ = ⊗.mapComp`, `ι = ⊗.mapId`, `b_{(f,g)}` the pseudonaturality 2-cells of the braiding.

The statement's text is word for word the quasistrict theorem's (rule 5 keys statements with their `variable` instance
binders since the maintainer's fix of 2026-11-13, commit 87a7dd20, so the two are distinct); the declaration carries the
suffix `_weak` because `openingsAgree` is taken in this namespace.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

/-! ### S2 glue cells
The per-cell S2 lemmas of the proof (the pseudonaturality of `L•`, `R` at a composite box — `lunitInvNat_comp`, `runitNat_comp` —, the
interchange and `a•`-slot decompositions) are rightB's toolkit `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp` (and siblings);
they are used by the two sorting lemmas, which this module imports (`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §2, §8; bc's four
lemmas were absorbed there from `residue_design/S2_from_bc.lean`, 2026-11-13). This module states the twin and assembles its proof from the
sorting lemmas, the evaluation link and instance (O). -/


namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- (O) for `j = 1` over a WEAK symmetric monoidal bicategory: `κ^{(a)}_1 ; ω^{top}_1 = Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1`
as 2-cells `Cl_1 ⇒ Φ_3^{[1]}` of `B(I, I)` (DAG node `lem_shadow_three_block_openings_agree_lower_weak`, CLAIM;
`κ3^{(a)}_1 = κ3^{(b)}_1`): opening the pair `P` first and then `S` inside the top block, or `S` first and then `P` inside
the bottom block, gives the same 2-cell. The cases `j = 2, 3` are this theorem at `(dS, dP, dR, N, Q, M)` and
`(dP, dR, dS, Q, M, N)` (node step S8). Source: the agent's statement for Figure 6.14, `iterated_traces.tex` line 1111
("by the naturality of the monoidal symmetry map and the unit maps"); no document states it.

**Proof** (the node's steps S1-S8, every cell genuine; nothing of the quasistrict cast erasure is used).
*S1* (the two sides as lists of cells). The left side `kappaTop ≫ omegaTop` is `kappaLower dR dP (M ≫ (dS.T ≫ N)) Q`,
the cells (k1)-(k5) of `κ_{R,P}` taken at the pair `(F, Q)` with the composite box `F := M ⊙ (T_S ⊙ N)` in the first slot
(`k1`-`k20` of `ShadowRearrangement`), followed by the cells (w1)-(w5) of `ω^{top}_1` (`omegaTopOpen`, `omegaTopClose`);
the right side `closedAssoc ≫ kappaBot ≫ omegaBot` is the rebracketing `Sh_R(a°_1) : Cl_1 ⇒ Cl'_1`, then (k1)-(k5) of
`κ_{R,S}` at `(M, G)` with the composite box `G := N ⊙ (T_P ⊙ Q)` in the second slot, then (w1)-(w5) of `ω^{bot}_1`
(`omegaBotOpen`, `omegaBotClose`, `omegaBotRebracketFront/Back`). Every cell is a tensorator `χ` or unit constraint `ι`
of `⊗`, a pseudonaturality 2-cell of `L`, `R`, `a` or `b`, one of Stay's `λ`, `μ`, `ρ`, the 2-cell `υ_I`
(`unitorsAgree`, `lem_unit_equivalences_agree_weak`), or an associator/unitor of `⊙`, each whiskered by identities; none
involves `△`, the hexagon modifications or the syllepsis.
*S2* (decomposition at the composite boxes). The cells taken at `F` (in (k1) the splitting of `(F ⊙ (T_P ⊙ Q)) ⊗ 1_R`;
in (k2) the pseudonaturality 2-cell `L•_{(F)}` and the tensorator moving `C'_P` past `(U_I ⊗ F) ⊗ 1_R`) and the cells
taken at `G` (in (k1) the splitting; in (k3) the tensorator interchanging `G ⊗ 1_S` with `(U ⊗ E'_S) ⊙ R`; in (k4)
`R_{(G)}`) are replaced by the cells at the factors of `F` (`M`, `L•_S`, `C'_S ⊗ U`, `a`, `U ⊗ E'_S`, `R_S`, `N`) and of
`G` (`N`, the five factors of `T_P`, `Q`): for the pseudonaturality 2-cells by `StrongTrans.iterNat_eq` /
`iterNat_comp` (`Cattrace.Bicategory.StrongTransNaturalityComposite`, `lem_strong_trans_naturality_composite` (1):
Mathlib's `StrongTrans.naturality_comp` iterated, independent of the grouping), for the tensorators by the associativity
axiom of the pseudofunctor `⊗` (`Pseudofunctor.mapComp_assoc`, `mathlib_pseudofunctor_associator`; in the unit-strand
form `tensorRightMerge_assoc`, `lem_tensor_interchange_unit_strand_assoc`), with the associators of `⊙`. After S2 each
side is a list of cells each acting at a single generating box (`M`, `N`, `Q`, `C'_S`, `C'_P`, `E'_S`, `E'_P`) or at a
constraint 1-cell (`L•`, `R`, `a`, `b` of a cyclic shift, `U`).
*S3* (interchange). Two cells acting on disjoint blocks of the word commute, `(f ◁ θ) ≫ (η ▷ i) = (η ▷ h) ≫ (g ◁ θ)`
(`whisker_exchange`); both lists are reordered to the canonical order: (i) the splittings (k1), (w1) of the boxes `M`,
`N`, `Q` and of the ten factors of `T_S`, `T_P`; (ii) the moves of `C'_S`, `C'_P` to the front; (iii) the moves of
`N`, `Q` before the evaluations ((k3), (w3)); (iv) the moves of `E'_S`, `E'_P` to the end; (v) the associator-level
assembly ((k5), (w5)).
*S4* (naturality of the moving cells in 2-cells). A moving cell commutes with a 2-cell applied to a factor of the 1-cell
it transports: `braidNat_natural` (`BraidingNaturality`, `lem_braiding_naturality_2cell_natural`) for the pseudonaturality
2-cells of `b`; `StrongTrans.naturality_naturality` and `iterNat_naturality` for those of `L`, `R`, `a`
(`mathlib_pseudonatural_transformation`, `lem_strong_trans_naturality_composite` (2)); `tensorRightComp_natural_*`,
`tensorIdRight_natural`, `unitBlockMerge_natural*`, `blockInterchange_natural_*` (`TensoratorCellsNatural`,
`lem_tensorator_natural`) for the tensorator and unit constraint; the naturality of `α_`, `λ_`, `ρ_` for the
associators and unitors of `⊙`. These move a splitting of a box before a move of another box through it, and reorder two
moves past the same strand that act on different factors; with S3 they justify the canonical order on both sides.
*S5* (the coevaluations). Left: `C'_P` travels to the front first, passing `N`, `R_S`, `U ⊗ E'_S`, `a`, `C'_S ⊗ U`,
`L•_S`, `M`, then `C'_R` (the cells `L•_{(N)}`, …, `L•_{(M)}`, `L•_{(C'_R)}` and the tensorators), then `C'_S` passes `M`
(`L•_{(M)}` at another position) and enters between `C'_P` and `C'_R` (tensorators, `L•_{(C'_R)}`, Stay's `λ`,
`L_{(L•_I)}`, `λ_{I,I}`); right: `C'_S` first passes `M` and `C'_R`, then `C'_P` passes `N`, the factors of the opened
pair `S` in their new places and `C'_S ⊗ C'_R` (`L•_{(C'_S ⊗ C'_R)}`, tensorators). Both are "`C'_P` passes every factor
between its place and the front; `C'_S` passes every factor between its place and the front; the coevaluations are placed
in the order `(C'_P, C'_S, C'_R)`" up to: the order in which the two coevaluations pass a common factor (S3, S4), the
grouping in which `C'_P` passes the pair `S`, as the block `T_S ⊗ 1` or as its five factors (`iterNat_comp` for `L•` at
the composite, `tensorRightComp_natural_*`), and the point at which `C'_P` and `C'_S` pass each other (the tensorator at
`(C'_S ⊗ U) ⊙ (U ⊗ C'_P)`-type factors, natural in both). So the coevaluation moves of the two sides agree cell by cell up
to associator-level cells (`λ`, `L_{(a)}`, `L_{(L•)}`, `a` and their pseudonaturality 2-cells), collected in S7.
*S6* (the evaluations and the braidings). Left: `E'_P` travels to the end first, through the outer braiding `b_{R,R'}`
(the (k4) cell `b_{(φ,U)}` at `φ = (U ⊗ E'_P) ⊙ R_P`), then `E'_S` through the braiding `b_{W,R'}` of the two-block cyclic
shift `P_{R,P}` ((w4)); right: `E'_S` first through `b_{R,R'}`, then `E'_P` through the braiding of `P_{R,S}`. The
pseudonaturality 2-cells of `b` at the factors carrying the evaluations, at the 1-cells (`C'_i ⊗ U`, `a`, …) that change
the block `W`, and at the associators rebracketing `W` are related by `iterNat_comp` (the 2-cell of `b` at a composite is
the pasting of the factors' in any grouping) and `braidNat_natural`; the moves `R_{(f)}`, `R_{(E')}`, Stay's `ρ`, `υ_I`
and `L_{(L_I)}` placing the evaluations in the order `(E'_R, E'_P, E'_S)` agree as in S5. So the evaluation moves agree
cell by cell up to associator-level cells and pseudonaturality 2-cells of `b` at coherence 1-cells (`a`, `a•`), collected
in S7.
*S7* (the residue; over weak `B` NOT empty). What remains is an equation between two composites of constraint 2-cells
between the same two coherence 1-cells on the strands `A_i`, `A_i'`, `I`, in which no generating box occurs: the two
assemblies of the three-block cyclic shift `P^{(3)}_{[1]}` and of the bracketings, from `a`, `a•`, `η_a`, `ε_a`, `π`, `λ`,
`μ`, `ρ`, the pseudonaturality 2-cells of `a`, `L`, `R` and of `b` at coherence 1-cells, `ι` and `χ` at identity 1-cells,
`υ_I`, `Sh_R(a°_1)` and the associators and unitors of `⊙`. Under the quasistrict ruling every one of these was a cast
and `openingsAgree` erased them; here they are genuine, and the equation is INSTANCE (O) of
`lem_three_block_cyclic_shift_compat_weak` (G4's residue node), the theorem `threeBlockOpeningsResidue_weak` of
`Weak.ThreeBlockCanonical.OpeningsResidue`. It is proved directly from Stay's axioms, region by region (R1-R5 of its docstring; the
coherence result `gurski_osorno_cor_coherenceset` is not used), and this step cites it at
`(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)`.
*S8*: nothing depends on `j`. ∎

ASSEMBLY (the proof below; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`). The canonical openings of
`Weak.ThreeBlockCanonical.LowerLevels` are `canonicalOpen = splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelTop ≪≫ assemblyTop` and
`canonicalOpenBot = splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelBot ≪≫ assemblyBot`. (1) sort_top, `kappaTop_omegaTop_eq_canonicalOpen`
(`Weak.ThreeBlockOpeningsSortTop`): the left side is `canonicalOpen.hom`. (2) sort_bot, `closedAssoc_kappaBot_omegaBot_eq_canonicalOpenBot`
(`Weak.ThreeBlockOpeningsSortBot`): the right side is `canonicalOpenBot.hom`. (3) The evaluation link,
`evalLevelTop_eq_evalLevelBot_skeletonLink` (`Weak.ThreeBlockOpeningsEvalLink`): `evalLevelTop = evalLevelBot ≪≫ skeletonLinkWhisker`, with
`skeletonLink⁻¹` whiskered into the strand slot. (4) Instance (O), `threeBlockOpeningsResidue_weak` at `(R, dR.dual, P, dP.dual, S, dS.dual)`,
whiskered into the same slot (four `whiskerLeft_comp`, one `comp_whiskerRight`): `skeletonLinkWhisker ≫ assemblyTop = assemblyBot`, since
`assemblyTop` is `topAssembly` and `assemblyBot` is `botAssembly ≪≫ cyclicShiftThreeFirstIso` in that slot. So
`canonicalOpen.hom = canonicalOpenBot.hom`. -/
theorem openingsAgree_weak :
    (kappaTop dR dS dP M N Q).hom ≫ (omegaTop dR dS dP M N Q).hom =
      (closedAssoc dR dS dP M N Q).hom ≫ (kappaBot dR dS dP M N Q).hom ≫ (omegaBot dR dS dP M N Q).hom := by
  have hT := congrArg Iso.hom (kappaTop_omegaTop_eq_canonicalOpen dR dS dP M N Q)
  have hB := congrArg Iso.hom (closedAssoc_kappaBot_omegaBot_eq_canonicalOpenBot dR dS dP M N Q)
  simp only [Iso.trans_hom] at hT hB
  have hA : (skeletonLinkWhisker dR dS dP M N Q).hom ≫ (assemblyTop dR dS dP M N Q).hom =
      (assemblyBot dR dS dP M N Q).hom := by
    simp only [skeletonLinkWhisker, assemblyTop, assemblyBot, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight,
      threeBlockOpeningsResidue_weak, Iso.trans_hom, Iso.inv_hom_id_assoc]
  rw [hT, hB]
  simp only [canonicalOpen, canonicalOpenBot, Iso.trans_hom, evalLevelTop_eq_evalLevelBot_skeletonLink, Category.assoc, hA]

end Cattrace.ShadowDatum
