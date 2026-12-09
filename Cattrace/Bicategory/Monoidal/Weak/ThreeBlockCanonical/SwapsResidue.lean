import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.Assembly
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnits
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.SuffixUnits
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidueMirror.Assembly
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidueMirror.PrefixUnits
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidueMirror.SuffixUnits

/-!
# Instances (Σ) and (Σ°) of the coherence residue of the three-block necklace, over the weak class

DAG node `lem_three_block_cyclic_shift_compat_weak`, instances (Σ) and (Σ°) (`lean.parts`): the PURE BINDER RESTATEMENTS of
`threeBlockSwapsResidue`, `threeBlockSwapsResiduePrefix`, `threeBlockSwapsResidueSuffix` (`Cattrace.Paper.ThreeBlockCyclicShiftCompat` l. 272/424/448) and of
their Mirrors (`…CompatMirror` l. 270/421/443), word for word over `[SymmetricMonoidalBicategoryWeak B]`, in the moved declarations of
`Weak.ThreeBlockCanonical.CompatCells` (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §4.1 v3; rightB's `gen2/SigmaStatements.lean`).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111); step S7 of `lem_shadow_three_block_swaps_compose_{lower,upper}_weak`.

**Derivation (S15's instance text, (Σ°); (Σ) is the same under the mirror dictionary).** At `j = 1` `(X, X', Y, Y', Z, Z') = (R, R', P, P', S, S')`; blocks
after the boxes `Bz° = X' ⊗ Z`, `By° = Z' ⊗ Y`, `Bx° = Y' ⊗ X`, before the evaluations `Ez° = Z ⊗ Z'`, `Ey° = Y ⊗ Y'`, `Ex° = X ⊗ X'`; `P_{[1]} =
cyclicShiftThreeMirror X X' Y Y' Z Z'`, `P_{[2]} = … Z Z' X X' Y Y'`, `P_{[3]} = … Y Y' Z Z' X X'`. The top swap's three-block compatibility cell equals the
pasting of the two bottom swaps' cells, glued by `Ξ' ▷ a•` at the block triple and at the E-block triple:
`(swapTopBlockMirror X X' Y Y' Z Z').hom = ((threeBlockXiIsoA' Bz° By° Bx°).inv ▷ P_{[1]}) ≫ α ≫ (stbsm_botWord … ◁ (swapBotBlockMirror X X' Y Y' Z Z').hom) ≫ α⁻¹ ≫
((swapBotBlockMirror Z Z' X X' Y Y').hom ▷ stbsm_botWord …) ≫ α ≫ (P_{[3]} ◁ (threeBlockXiIsoA' Ez° Ey° Ex°).hom)` — which is `swapsResidueTopMirror = swapsResidueBotMirror`
as the landed module writes it; ν enters six times (two per Θ-cell inside each `swap*BlockMirror`, one per `Ξ'`). The unit-level companions (`…Prefix`,
`…Suffix`): the two bottom words' unit cells `unitSwapBotPre/Suf(Mirror)` compose to the top word's `unitSwapTopPre/Suf(Mirror)` through `Ξ'_{I,I,I} ▷ a•`.
Routes: (A) `gurski_osorno_cor_coherenceset` (both sides are images of parallel structural 2-cells of the free symmetric monoidal bicategory on six
generators; blocked on the human's decision on the coherence theorem), (B) sylleptic, from Stay's axioms: the braided axioms, the modification axioms
of ν and the sylleptic axioms, the associahedron, the naturality of `b` at coherence 1-cells, Θ's modification axiom (`lem_cyclic_shift_braid_naturality`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Residues

variable (X X' Y Y' Z Z' : B)

/-- Instance (Σ) of DAG node `lem_three_block_cyclic_shift_compat_weak` (one of its `lean.parts`): the statement of the quasistrict `threeBlockSwapsResidue`
(`ThreeBlockCyclicShiftCompat`) word for word over the weak class; its quasistrict proof (`IsCast.ext`) does not carry over. Proof (route (B), direct from
Stay's axioms, region by region; G2 hands sg, t1, t2, tx and G3 hands for G2, 2026-12-02): the `.hom` component of the assembly
`swapsResidue_assembly` (`SwapsResidue.Assembly`, in iso form). The top swap cell and the two bottom swap cells are each a left half followed by
the inverse of a right half (`swapTopBlock_hom_eq_halves`, `swapBotBlock_hom_eq_halves`, `SwapsResidue.Halves`, node
`lem_three_block_swaps_residue_halves`), and the six halves are compared along the links `K1`, `K2` (`SwapsResidue.Links`, `LinksRight`) by the three
tetrahedra T1 `swapsResidue_tetra_left` (node `lem_three_block_swaps_residue_tetra_left`), T2 `swapsResidue_tetra_right` (node
`lem_three_block_swaps_residue_tetra_right`), T3 `swapsResidue_tetra_mid` (node `lem_three_block_swaps_residue_tetra_mid`). The tetrahedra rest on
the associativity square of `Ξ` (`threeBlockXi_assoc`, node `lem_three_block_xi_associativity`: T1 through `threeBlockXi_assoc_syllepsis`, T2 through
`threeBlockXi_assoc_coreR`, T3 directly) and on the halves of `Θ` in `Ξ`-form (bricks G `cyclicShiftBraidL_eq_xi_syllepsis` and G″
`cyclicShiftBraidR_eq_xi_syllepsis`, node `lem_cyclic_shift_braid_halves_xi_form`). Route (A), a coherence theorem, is not used. -/
theorem threeBlockSwapsResidue_weak :
    (swapsResidueTop X X' Y Y' Z Z').hom = (swapsResidueBot X X' Y Y' Z Z').hom := by
  exact congrArg Iso.hom (swapsResidue_assembly X X' Y Y' Z Z')

/-- Instance (Σ) of DAG node `lem_three_block_cyclic_shift_compat_weak` (one of its `lean.parts`): the statement of the quasistrict `threeBlockSwapsResiduePrefix`
(`ThreeBlockCyclicShiftCompat`) word for word over the weak class; its quasistrict proof (`IsCast.ext`) does not carry over. Proof (route (B), direct from Stay's axioms; G3 hands PX, BN, GR for G2,
2026-12-02): the closing lemma `swapsResidue_prefix_units` (`SwapsResidue.PrefixUnits`, in iso form) — at the canonical stock
`β = braidUnitBetaIso` every letter of both sides equals its stock transport (A1 `unitSwapBotPre_eq_stock`, A2 `unitSwapTopPre_eq_stock`), `Ξ_{I,I,I}`
is computed by A6 `threeBlockXiIso_unit_eq_stock` (`SwapsResidue.XiUnit`), and A7 `pxTopTriv_xi_eq_botTriv_sq` closes; node
`lem_three_block_swaps_residue_prefix_units`. Route (A), a coherence theorem, is not used. -/
theorem threeBlockSwapsResiduePrefix_weak :
    (unitResidueTopPre B).hom = (unitResidueBotPre B).hom := by
  exact congrArg Iso.hom swapsResidue_prefix_units

/-- Instance (Σ) of DAG node `lem_three_block_cyclic_shift_compat_weak` (one of its `lean.parts`): the statement of the quasistrict `threeBlockSwapsResidueSuffix`
(`ThreeBlockCyclicShiftCompat`) word for word over the weak class; its quasistrict proof (`IsCast.ext`) does not carry over. Proof (route (B), direct from Stay's axioms; G3 hands GR, PX, BN for G2,
2026-12-02): the closing lemma `swapsResidue_suffix_units` (`SwapsResidue.SuffixUnits`, in iso form) — the two unit cells in stock form
(S2 `unitSwapTopSuf_eq_stock`, S3 `unitSwapBotSuf_eq_stock`, over S1 `lunitUnitMerge_eq_stock`), with the same computation of `Ξ_{I,I,I}`
(A6 `threeBlockXiIso_unit_eq_stock`) as the prefix; node `lem_three_block_swaps_residue_suffix_units`. Route (A), a coherence theorem, is not used. -/
theorem threeBlockSwapsResidueSuffix_weak :
    (unitResidueTopSuf B).hom = (unitResidueBotSuf B).hom := by
  exact congrArg Iso.hom (swapsResidue_suffix_units (B := B))

end Residues

section ResiduesMirror

variable (X X' Y Y' Z Z' : B)

/-- Instance (Σ°) of DAG node `lem_three_block_cyclic_shift_compat_weak` (one of its `lean.parts`): the statement of the quasistrict `threeBlockSwapsResidueMirror`
(`ThreeBlockCyclicShiftCompatMirror`) word for word over the weak class; its quasistrict proof (`IsCast.ext`) does not carry over. Proof (route (B), direct from
Stay's axioms; the token mirror of the lower `threeBlockSwapsResidue_weak`, region by region; G2 hands sm, sg, fc, fa and G3 hands for G2, 2026-12-02): the
`.hom` component of the assembly `swapsResidue_assembly_mirror` (`SwapsResidueMirror.Assembly`, in iso form). The top swap cell and the two bottom swap
cells of (Σ°) are each a left half followed by the inverse of a right half (`swapTopBlock_hom_eq_halves_mirror`, `swapBotBlock_hom_eq_halves_mirror`,
`SwapsResidueMirror.Halves`), and the six halves are compared along the mirrored links (`SwapsResidueMirror.Links`, `LinksRight`) by the three
mirrored tetrahedra T1° `swapsResidue_tetra_left_mirror` (`SwapsResidueMirror.TetraLeft`), T2° `swapsResidue_tetra_right_mirror`
(`SwapsResidueMirror.TetraRight`, node `lem_three_block_swaps_residue_tetra_right_mirror`), T3° `swapsResidue_tetra_mid_mirror`
(`SwapsResidueMirror.TetraMid`, node `lem_three_block_swaps_residue_tetra_mid_mirror`). The tetrahedra rest on the associativity square of `Ξ'`
(`threeBlockXi_assoc_mirror`, node `lem_three_block_xi_associativity_mirror`: T1° through `threeBlockXi_assoc_syllepsis_mirror`, T2° through
`threeBlockXi_assoc_coreR_mirror`, T3° directly) and on the halves of `Θ^{mir}` in `Ξ'`-form (`cyclicShiftBraidL_eq_xi_syllepsis_mirror`,
`cyclicShiftBraidR_eq_xi_syllepsis_mirror`). Route (A), a coherence theorem, is not used. -/
theorem threeBlockSwapsResidueMirror_weak :
    (swapsResidueTopMirror X X' Y Y' Z Z').hom = (swapsResidueBotMirror X X' Y Y' Z Z').hom := by
  exact congrArg Iso.hom (swapsResidue_assembly_mirror X X' Y Y' Z Z')

/-- Instance (Σ) of DAG node `lem_three_block_cyclic_shift_compat_weak` (one of its `lean.parts`): the statement of the quasistrict `threeBlockSwapsResiduePrefixMirror`
(`ThreeBlockCyclicShiftCompatMirror`) word for word over the weak class; its quasistrict proof (`IsCast.ext`) does not carry over. Proof (route (B), direct from Stay's axioms;
the token mirror of the lower `threeBlockSwapsResiduePrefix_weak`, G2 hand sm with G3 hand PX's R-stock, 2026-12-02): the closing lemma
`swapsResidue_prefix_units_mirror` (`SwapsResidueMirror.PrefixUnits`, in iso form) — at the canonical stock `β = braidUnitBetaIso` every letter of both sides
equals its stock transport at the R-stock (`unitSwapBotPre_eq_stock_mirror`, `unitSwapTopPre_eq_stock_mirror`), `Ξ'_{I,I,I}` is computed by
`threeBlockXiIso_unit_eq_stock_mirror` (`SwapsResidueMirror.XiUnit`; the hexagons at the unit by `hexR_unit_eq_rStock`, `hexS_unit_eq_rStock` of
`SwapsResidueMirror.XiUnitHexRStock`), and `pxTopTriv_xi_eq_botTriv_sq_mirror` closes. Route (A), a coherence theorem, is not used. -/
theorem threeBlockSwapsResiduePrefixMirror_weak :
    (unitResidueTopPreMirror B).hom = (unitResidueBotPreMirror B).hom := by
  exact congrArg Iso.hom swapsResidue_prefix_units_mirror

/-- Instance (Σ) of DAG node `lem_three_block_cyclic_shift_compat_weak` (one of its `lean.parts`): the statement of the quasistrict `threeBlockSwapsResidueSuffixMirror`
(`ThreeBlockCyclicShiftCompatMirror`) word for word over the weak class; its quasistrict proof (`IsCast.ext`) does not carry over. Proof (route (B), direct from Stay's axioms;
the token mirror of the lower `threeBlockSwapsResidueSuffix_weak`, G2 hand sm with G3 hand PX's R-stock, 2026-12-02): the closing lemma
`swapsResidue_suffix_units_mirror` (`SwapsResidueMirror.SuffixUnits`, in iso form) — the two unit cells in stock form (`unitSwapTopSuf_eq_stock_mirror`,
`unitSwapBotSuf_eq_stock_mirror`, over `lunitUnitMerge_eq_stock_mirror`), with the same computation of `Ξ'_{I,I,I}`
(`threeBlockXiIso_unit_eq_stock_mirror`) as the prefix. Route (A), a coherence theorem, is not used. -/
theorem threeBlockSwapsResidueSuffixMirror_weak :
    (unitResidueTopSufMirror B).hom = (unitResidueBotSufMirror B).hom := by
  exact congrArg Iso.hom (swapsResidue_suffix_units_mirror (B := B))

end ResiduesMirror

end Cattrace.BraidedMonoidalBicategory
