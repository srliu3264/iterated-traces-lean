import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCompositesUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidueMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsEvalLinkUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortBotUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopUpper

/-!
# (O°) over a fully weak symmetric monoidal bicategory: the two full openings of a mirrored closed form agree

DAG node `lem_shadow_three_block_openings_agree_upper_weak`, the WEAK TWIN (`dag/README.md`, the `_weak` rule; the
maintainer's ruling of 2026-11-12: a twin because the quasistrict proof is a cast erasure) of
`lem_shadow_three_block_openings_agree_upper` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningsAgreeUpper`,
`Cattrace.ShadowDatum.openingsAgreeMirror`). The agent's statement for Figure 6.14 read for the second shadow of
Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1111 and 1244, PDF p. 21; the paper asserts the
region commutes "by the naturality of the monoidal symmetry map and the unit maps" and draws the lower side only).

THE STATEMENT is the quasistrict one word for word, over `Cattrace.SymmetricMonoidalBicategoryWeak`
(`def_symmetric_monoidal_bicategory_weak`, Stay's Definition 6.10 as the paper recalls it): for upper shadow data
`dR, dS, dP` and 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R`, as 2-cells `Cl°_1 ⇒ Φ°_3^{[1]}` of `B(I, I)`,
`κ°^{(a)}_1 ; ω°^{top}_1 = Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1`: opening the two inner pairs of the mirrored closed
circuit `Cl°_1 = Sh°_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q))` in either order (first `P` then `S`, or after the rebracketing
`Sh°_R(a°_1)` first `S` then `P`) gives the same 2-cell to the mirrored three-block necklace `Φ°_3^{[1]}`. The data and
cells are those of `def_shadow_three_block_necklace_upper` (`ShadowThreeBlockNecklaceUpper`: `closedFormMirror`,
`closedAssocMirror`, `kappaTopMirror = kappaMirror dR dP (M ≫ (dS.T ≫ N)) Q`, `kappaBotMirror = kappaMirror dR dS M
(N ≫ (dP.T ≫ Q))`, `necklaceThreeMirror`) and the mirrored partial openings `omegaTopMirror`, `omegaBotMirror`
(`ShadowThreeBlockOpeningUpper`, cells (w1°)-(w5°)); the cases `j = 2, 3` are the same theorem at `(dS, dP, dR, N, Q, M)`
and `(dP, dR, dS, Q, M, N)`. Every one of these definitions is bound by the weak class once the in-place generalization
set `coord/changes/weak_generalization.md` (G1 S14) has landed; this module compiles against that set.

OVER WEAK `B` EVERY CELL IS GENUINE. The quasistrict proof (`attribute [local instance] MonoidalBicategory.strict
isGrayMonoid`, the `isCast_*` simp set, the residue theorem `shadowThreeBlockOpeningsAgreeMirror_S7` of the cast
calculus) has no weak content and nothing of it is used here (the node's note; SETUP.md direction 3). The proof is the
node's S1°-S8°, the mirror of the lower weak twin's S1-S8, carried out for the first time; it is recorded in the
docstring of `openingsAgreeMirror_weak`; its Lean proof is the ASSEMBLY at the end of that docstring (the two sorting lemmas, the
evaluation link and instance (O°)).

NAMES. The twin lives in the original's namespace `Cattrace.ShadowDatum`; its declarations carry the suffix `_weak`
because the original's names are taken there (the twin convention of `lean/Cattrace/Bicategory/Monoidal/Weak/`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- (O°) for `j = 1` over a fully weak symmetric monoidal bicategory (DAG node
`lem_shadow_three_block_openings_agree_upper_weak`; the statement of `openingsAgreeMirror` with
`[SymmetricMonoidalBicategoryWeak B]` for `[SymmetricMonoidalBicategory B]`, text unchanged): `κ°^{(a)}_1 ; ω°^{top}_1 =
Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1` as 2-cells `Cl°_1 ⇒ Φ°_3^{[1]}`. Source: the agent's statement for Figure 6.14,
upper side (`iterated_traces.tex` lines 1111, 1244), the mirror of G4's `lem_shadow_three_block_openings_agree_lower_weak`.

PROOF (the node's S1°-S8°; every cell named below is a genuine 2-cell of the weak structure, nothing is a cast).

*S1° (the two sides as lists of cells).* The left side is `kappaMirror dR dP (M ≫ (dS.T ≫ N)) Q` (the (k°) cells at the
composite box `F := M ⊙ (T_S ⊙ N)` in the first slot: `k1Mirror`, `k2Mirror`, `k3Mirror`, `runitInvTensor`, `k5Mirror`,
`k6Mirror`, `blockUnitMerge`, `k8Mirror`, `k9Mirror`-`k12Mirror`, `blockUnitMerge`, `k14Mirror`, `pentagonInvPairMirror`,
`k16Mirror`, `leftTwoUnitorAssocInv`, `k18Mirror`, `blockUnitMerge`, `unitorsAgreeIso`, each whiskered by identities)
followed by `omegaTopMirror` = `omegaTopOpenMirror` (`blockUnitMerge⁻¹`, `compTensorRightId`, the inner opening
`innerOpenMirror dR dS M N` = `w1Mirror`, `k2Mirror`, `k3Mirror`, `runitInvTensor`, `k5Mirror`, `k6Mirror`, `blockUnitMerge`,
`k8Mirror`, `w9Mirror`-`w12Mirror`, `blockUnitMerge`, `tensorLeftComp₃`, then `tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`,
`omegaTopOpenRestMirror` = `tensorRightComp⁻¹` ×2, `blockInterchange⁻¹` ×2, `blockUnitMerge`) then `omegaTopCloseMirror`
(`omegaTopTailMirror` = `strandShiftSecondMirror` (the pseudonaturality cells `assocNat`, `braidNat`, `tensorIdRight`,
`blockInterchange⁻¹`, `assocInvNat` of `a`, `b` and `⊗` along `f° = blockCloseMirror dS P`), `tensorIdCompRight`,
`closeOpenMirror dP dS` (`tensorRightComp₃⁻¹`, `pentagonInvPairMirror`, `k16Mirror`, `leftTwoUnitorAssocInv`, `k18Mirror`,
`blockUnitMerge`, `unitorsAgreeIso`), `tensorIdCompRight⁻¹` ×3, `compTensorRightId⁻¹`, `tensorRightComp₃`). The right side is
`closedAssocMirror` (`Sh°_R` applied to the associators `α_ M (T_S ⊙ N) (T_P ⊙ Q)`, `M ◁ α_ T_S N (T_P ⊙ Q)` of `⊙`), then
`kappaMirror dR dS M (N ≫ (dP.T ≫ Q))` (the same (k°) list at the composite box `G := N ⊙ (T_P ⊙ Q)` in the second slot),
then `omegaBotMirror` = `omegaBotOpenMirror` (`unitBlockMerge⁻¹`, `compTensorLeftId`, `innerOpenMirror dS dP N Q`,
`tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp⁻¹` ×2, `omegaBotOpenRestMirror` = `blockInterchange` ×2,
`unitBlockMerge`), `omegaBotCloseMirror` (`omegaBotTailMirror` = `strandShiftFirstMirror`, `tensorIdCompLeft`,
`closeOpenMirror dR dP`, `tensorIdCompLeft⁻¹` ×3, `compTensorLeftId⁻¹`, `tensorLeftComp₃`, `evalTailMirror` =
`runitUnitMerge`, `assocInvNat`), `omegaBotRebracketFrontMirror` (`runitInvUnitSplit`, `assocNat⁻¹` ×2,
`rebracketPreMirror`, `braidNat`) and `omegaBotRebracketBackMirror` (`rebracketPostAMirror`, `rebracketPostBMirror`). Each
cell is a tensorator or unit constraint of `⊗` (`tensorLeftComp`, `tensorRightComp`, their `₃` forms, `tensorIdLeft/Right`,
`blockInterchange`, `blockUnitMerge`, `unitBlockMerge`, `compTensor*Id`, `tensorIdComp*`: the pseudofunctor data of
`tensorFun B` and the `map₂` of `⊗` at pairs), a pseudonaturality 2-cell of `R` (`(runitEquiv B).inv.naturality` in
`k2Mirror`, `k5Mirror`), of `L` (`lunitNat` in `k9Mirror`, `w9Mirror`, `k18Mirror`), of `a` (`assocNat`, `assocInvNat`) or of
`b` (`braidNat` in `k14Mirror`, `strandShift*Mirror`, `omegaBotRebracketFrontMirror`), one of Stay's unit cells
(`Swallowtail.runitAssoc` in `runitInvTensor`, `leftTwoUnitor` in `leftTwoUnitorAssocInv`, the pentagonator `pentRev`
in `pentagonInvPairMirror`, the units/counits `assocUnit`, `assocCounit`, `runitEquiv.counitApp` of the adjoint
equivalences), `υ_I = unitorsAgreeIso` (`lem_unit_equivalences_agree_weak`), or an associator/unitor of `⊙`; none
involves the hexagon modifications or the syllepsis. The one `eqToIso` (`mirrorShadowFunctor_obj`, in `kappaMirror`)
is an object-map unfolding true by `rfl`, not a quasistrict equation.

*S2° (decomposition at the composite boxes).* The cells of `kappaMirror dR dP F Q` at `1_{R'} ⊗ F` — `k1Mirror dR dP F Q`
(`tensorLeftComp⁻¹` at the composite), `k2Mirror dR F` (the pseudonaturality 2-cell `R_{(F)}`), `k3Mirror dR dP F`
(`blockInterchange F dP.coev`) — and those of `kappaMirror dR dS M G` at `1_{S'} ⊗ G` (`k1Mirror`, `k3Mirror dR dS M`,
`k8Mirror dR dS M` with `G` inside `(𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙`, and the `k9Mirror`-`k12Mirror` cells at `G`) are rewritten as
the composites of the cells at the factors of `F` (`M`, `runitInv S`, `𝟙 S ⊗ₘ dS.coev`, `assocInv S dS.dual S`,
`dS.ev ⊗ₘ 𝟙 S`, `lunit S`, `N`) and of `G`: `lem_strong_trans_naturality_composite` (1) (`iterNat_comp`,
`iterNat_comp_of_of`, `iterNat_assoc`: `StrongTrans.naturality_comp` iterated, independent of the grouping) for the
pseudonaturality 2-cells of `R`, `L`, `a`, `b`; the composition axiom `map₂_comp`/`mapComp` of the pseudofunctor
`tensorFun B` (`mathlib_pseudofunctor_associator`; `tensorLeftComp (f ≫ g)` against `tensorLeftComp f`, `tensorLeftComp g`,
and `blockInterchange (f ≫ g) h` against the two single interchanges — the unit-strand form is
`lem_tensor_unit_interchange_assoc`) for the tensorators; the associators of `⊙` (`mathlib_bicategory_coherence`) between.
After S2° each side acts at single generating boxes (`M`, `N`, `Q`, `dS.coev`, `dP.coev`, `dS.ev`, `dP.ev`) or at
constraint 1-cells (`runitInv`, `lunit`, `assoc`, `assocInv`, `braid`, identities).

*S3° (interchange).* Two cells acting on disjoint factors of the word commute (`whisker_exchange`,
`mathlib_whisker_exchange`); both lists are reordered into the canonical order: (i) the splittings of the composite
boxes, (ii) the moves of `dS.coev`, `dP.coev` to the front (the (k5°)/(k6°)-type cells and `blockUnitMerge`), (iii) the
moves of `N`, `Q` before the evaluations, (iv) the moves of `dS.ev`, `dP.ev` to the end, (v) the associator-level
assembly (`k14Mirror`, `pentagonInvPairMirror`, `strandShift*`, `rebracket*`, `tensor*Comp₃`).

*S4° (naturality of the moving cells in 2-cells).* A moving cell commutes with a 2-cell applied to a factor of the 1-cell
it transports: `braidNat_natural` (`lem_braiding_naturality_2cell_natural`) for the cells of `b`;
`StrongTrans.naturality_naturality` (`mathlib_pseudonatural_transformation`; `iterNat_naturality`,
`iterNat_whiskerLeft/Right_factor` of `lem_strong_trans_naturality_composite` (2) for composite factors) for those of
`R`, `L`, `a`; the naturality of `map₂` of `tensorFun B` (`lem_tensorator_natural`) for the tensorators and unit
constraints; the naturality of `α_`, `λ_`, `ρ_` (`mathlib_associator_unitor_naturality`) for the cells of `⊙`. These let
a splitting of a box be moved before a move of another box through it, and two moves past the same strand be
exchanged when they act on different factors; with S3° they justify the canonical order on both sides.

*S5° (the coevaluations).* `dP.coev` travels to the front on the left side by `k5Mirror dR`, `k6Mirror dR dP`,
`blockUnitMerge dR.coev dP.coev` (inside `kappaMirror dR dP F Q`) and `dS.coev` afterwards by the same cells of
`innerOpenMirror dR dS M N` inside `(−) ⊗ dP.coev` (`compTensorRightId`, `tensorIdCompRight`, `blockUnitMerge
(dR.coev ⊗ₘ dS.coev)`-type merges); on the right side `dS.coev` first (`kappaMirror dR dS M G`) and `dP.coev` by
`innerOpenMirror dS dP N Q` inside `dR.coev ⊗ (−)` (`compTensorLeftId`, `tensorIdCompLeft`, `unitBlockMerge`). Both
place them in the order `((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)` through `runitInvUnitSplit` / `runitInv (unitObj B) ≫
(runitInv (unitObj B) ⊗ₘ 𝟙)` and `assocNat dR.coev dS.coev dP.coev` (Stay's `ρ`, `R_{(R_I^{-1})}`, `ρ_{I,I}` in the node's
words). The two sides agree up to the order in which the two coevaluations pass a common factor (S3°, S4°), the
grouping in which `dP.coev` passes the pair `S` (`iterNat_comp` for `R` at the composite, the `map₂` naturality of `⊗`)
and the point at which `dP.coev` and `dS.coev` pass each other (the tensorator at `(𝟙 ⊗ₘ dS.coev) ≫ (dP.coev ⊗ₘ 𝟙)`-type
factors, natural in both): after S2°-S4° the coevaluation moves agree cell by cell, up to associator-level cells
collected in S7°.

*S6° (the evaluations and the braidings).* `dP.ev` travels to the end on the left side through the outer braiding
`braid dR.dual R` of `Sh°_R` (`k14Mirror`: `braidNat (𝟙 dR.dual) (assocInv ≫ (dP.ev ⊗ₘ 𝟙) ≫ lunit)`), then `dS.ev`
through the braiding of the mirrored two-block shift `cyclicShiftMirror R dR.dual P dP.dual` (`strandShiftSecondMirror`
with `f° = blockCloseMirror dS P`: `braidNat (𝟙 dR.dual) (f° ⊗ₘ 𝟙)`) and `closeOpenMirror dP dS`; on the right side
`dS.ev` first (`k14Mirror` of `kappaMirror dR dS M G`), then `dP.ev` through `cyclicShiftMirror R dR.dual S dS.dual`
(`strandShiftFirstMirror`) and `closeOpenMirror dR dP`, and the block is rebracketed by `omegaBotRebracket{Front,Back}Mirror`
(`braidNat (𝟙 dR.dual) (assoc ≫ (𝟙 ⊗ₘ assoc))`, `rebracketPreMirror`, `rebracketPost{A,B}Mirror`). The pseudonaturality
2-cells of `b` at the factors carrying the evaluations, at the 1-cells changing the block and at the associators
rebracketing it are related by `iterNat_comp`/`iterNat_naturality` (`lem_strong_trans_naturality_composite` (1), (2))
and `braidNat_natural`; the moves `lunitNat`, `leftTwoUnitorAssocInv`, `k16Mirror`, `k18Mirror`, `unitorsAgreeIso`
placing the evaluations in the order `((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev)` agree as in S5°, up to associator-level cells and
pseudonaturality 2-cells of `b` at coherence 1-cells, collected in S7°.

*S7° (the residue; over weak `B` NOT empty).* What remains is an equation between two composites of constraint 2-cells
between the same two coherence 1-cells on the strands `R, R', S, S', P, P', I` in which no generating box occurs: the
two assemblies of the mirrored three-block cyclic shift `cyclicShiftThreeMirror` and of the bracketings from `assoc`,
`assocInv`, `assocUnit`, `assocCounit`, `pentRev`, Stay's unit cells, the pseudonaturality 2-cells of `a`, `L`, `R` and of
`b` at coherence 1-cells, the tensorators and unit constraints at identity 1-cells, `unitorsAgreeIso`, the image of
`closedAssocMirror` and the associators and unitors of `⊙`. It is instance (O°) of `lem_three_block_cyclic_shift_compat_weak`
(the node that isolates the coherence residue of the three-block necklace over weak `B`; route (A): the coherence
theorem of Gurski–Osorno recorded in `gurski_osorno_cor_coherenceset`, route (B): the direct computation from Stay's
axioms (A1), (U1)-(U4), the modification axioms of `λ, μ, ρ` and the pseudofunctor axioms of `⊗`, region by region). The
Lean statement of instance (O°) is `threeBlockOpeningsResidueMirror_weak` of `Weak.ThreeBlockCanonical.OpeningsResidueMirror`, proved
directly from Stay's axioms, region by region (R1°-R5° of its docstring; the coherence result `gurski_osorno_cor_coherenceset` is not used);
this step cites it at `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)`.

*S8° (all `j`; the `Sh`-form).* S1°-S7° use nothing about `j` but the index conventions of
`def_shadow_three_block_necklace_upper`, so the claim holds for `j = 1, 2, 3`; the `Sh`-form `kappa3TopUpper = kappa3BotUpper`
follows by composing on the left with the invertible `(closedTransport dR dS dP M N Q).symm` (`mathlib_nat_iso`). ∎

ASSEMBLY (the proof below; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §4, §5; the mirror of the lower twin's assembly).
The canonical openings of `Weak.ThreeBlockCanonical.UpperLevels` are `canonicalOpenMirror = splitIsoMirror ≪≫ coevLevelMirror ≪≫
boxLevelMirror ≪≫ evalLevelTopMirror ≪≫ assemblyTopMirror` and `canonicalOpenBotMirror = splitIsoMirror ≪≫ coevLevelMirror ≪≫ boxLevelMirror ≪≫
evalLevelBotMirror ≪≫ assemblyBotMirror`. (1) sort_top°, `kappaTopMirror_omegaTopMirror_eq_canonicalOpenMirror`
(`Weak.ThreeBlockOpeningsSortTopUpper`): the left side is `canonicalOpenMirror.hom`. (2) sort_bot°,
`closedAssocMirror_kappaBotMirror_omegaBotMirror_eq_canonicalOpenBotMirror` (`Weak.ThreeBlockOpeningsSortBotUpper`): the right side is
`canonicalOpenBotMirror.hom`. (3) The evaluation link, `evalLevelTopMirror_eq_evalLevelBotMirror_skeletonLinkMirror`
(`Weak.ThreeBlockOpeningsEvalLinkUpper`): `evalLevelTopMirror = evalLevelBotMirror ≪≫ skeletonLinkMirrorWhisker`, with `skeletonLinkMirror⁻¹`
whiskered into the strand slot. (4) Instance (O°), `threeBlockOpeningsResidueMirror_weak` at `(R, dR.dual, P, dP.dual, S, dS.dual)`, whiskered
into the same slot (four `whiskerLeft_comp`, one `comp_whiskerRight`): `skeletonLinkMirrorWhisker ≫ assemblyTopMirror = assemblyBotMirror`,
since `assemblyTopMirror` is `topAssemblyMirror` and `assemblyBotMirror` is `botAssemblyMirror ≪≫ cyclicShiftThreeMirrorFirstIso` in that slot.
So `canonicalOpenMirror.hom = canonicalOpenBotMirror.hom`. -/
theorem openingsAgreeMirror_weak :
    (kappaTopMirror dR dS dP M N Q).hom ≫ (omegaTopMirror dR dS dP M N Q).hom =
      (closedAssocMirror dR dS dP M N Q).hom ≫ (kappaBotMirror dR dS dP M N Q).hom ≫
        (omegaBotMirror dR dS dP M N Q).hom := by
  have hT := congrArg Iso.hom (kappaTopMirror_omegaTopMirror_eq_canonicalOpenMirror dR dS dP M N Q)
  have hB := congrArg Iso.hom (closedAssocMirror_kappaBotMirror_omegaBotMirror_eq_canonicalOpenBotMirror dR dS dP M N Q)
  simp only [Iso.trans_hom] at hT hB
  have hA : (skeletonLinkMirrorWhisker dR dS dP M N Q).hom ≫ (assemblyTopMirror dR dS dP M N Q).hom =
      (assemblyBotMirror dR dS dP M N Q).hom := by
    simp only [skeletonLinkMirrorWhisker, assemblyTopMirror, assemblyBotMirror, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight,
      threeBlockOpeningsResidueMirror_weak, Iso.trans_hom, Iso.inv_hom_id_assoc]
  rw [hT, hB]
  simp only [canonicalOpenMirror, canonicalOpenBotMirror, Iso.trans_hom, evalLevelTopMirror_eq_evalLevelBotMirror_skeletonLinkMirror,
    Category.assoc, hA]

/-- The `Iso`-form of (O°) over weak `B`: the two full openings `κ3°^{(a)}_1 = kappa3TopMirror` and `κ3°^{(b)}_1 =
kappa3BotMirror` of `ShadowThreeBlockCompositesUpper` are equal as isomorphisms `Cl°_1 ≅ Φ°_3^{[1]}` (the form the
cocycle nodes use); `Iso.ext` of `openingsAgreeMirror_weak`. -/
theorem kappa3TopMirror_eq_kappa3BotMirror_weak :
    kappa3TopMirror dR dS dP M N Q = kappa3BotMirror dR dS dP M N Q := by
  apply Iso.ext
  simp only [kappa3TopMirror, kappa3BotMirror, Iso.trans_hom]
  exact openingsAgreeMirror_weak dR dS dP M N Q

end Cattrace.ShadowDatum
