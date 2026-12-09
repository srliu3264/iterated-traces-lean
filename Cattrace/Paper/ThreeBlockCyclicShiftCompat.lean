import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells

/-!
# The coherence residue of the three-block necklace, instance (Σ) (lower swaps)

DAG node `lem_three_block_cyclic_shift_compat`, INSTANCE (Σ): the strand-level residue of
`lem_shadow_three_block_swaps_compose_lower` (step S7), the equation between the two assemblies of the three
transported swaps `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2` from pure constraint cells, once the generating 1-cells
`C'_i`, `f_i`, `E'_i` have been moved out by the steps S1-S6 of that node (Campbell–Ponto, proof of Proposition
6.11, hexagon axiom; Figure 6.14, `literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`, line 1111).

Six 0-cells `X X' Y Y' Z Z'` stand for the strands of the three-block necklace at `j` (`X = A_j`, `Y = A_{j+2}`,
`Z = A_{j+1}`, primes the duals), as in `cyclicShiftThree X X' Y Y' Z Z'`; at `j = 1` in the Lean modules
`(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)`. The blocks after the boxes are
`Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `Bz = Z ⊗ X'`, the blocks before the evaluations `Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`,
`Ez = Z' ⊗ Z`, so that `Φ_3^{[j]}` runs through `Bx ⊗ (By ⊗ Bz)` and `Ex ⊗ (Ey ⊗ Ez)`, `Φ_3^{[j+1]}` through
`Bz ⊗ (Bx ⊗ By)` and `Ez ⊗ (Ex ⊗ Ey)`, `Φ_3^{[j+2]}` through `By ⊗ (Bz ⊗ Bx)` and `Ey ⊗ (Ez ⊗ Ex)`.

* `threeBlockSrcA`, `threeBlockTgtA`, `threeBlockXiIsoA`: the three-block braiding words `Λ`, `Ρ` of
  `ThreeBlockBraiding` followed by the associator `a_{X,Y,Z}`, and `Ξ` whiskered by it: the words
  `Y ⊗ (Z ⊗ X) → X ⊗ (Y ⊗ Z)` by which the swaps carry one block past the two others.
* `cyclicShiftThreeFirst`, `cyclicShiftThreeFirstIso`: the three-block cyclic shift as `ω^{bot}` reaches it, with
  the opened pair in the *first* slot of the two-block shift, and its identification with `cyclicShiftThree` by
  the (w5) cells of `ShadowThreeBlockRebracket` and the pseudonaturality of `b` at the rebracketing.
* `swapTopBlock`: the strand-level content of `Σ^{top}_j`, `Θ_{X,Y}` of `lem_cyclic_shift_braiding_compat`
  at the opened strand, transported to a cell `Ρ ⊙ P^{(3)}_{[j]} ⇒ P^{(3)}_{[j+2]} ⊙ Ρ`;
  `swapBotBlock`: that of `Σ^{bot}_j`, a cell `b_{Bz,Bx⊗By} ⊙ a ⊙ P^{(3)}_{[j]} ⇒ P^{(3)}_{[j+1]} ⊙ b ⊙ a`.
* `swapsResidueTop`, `swapsResidueBot`, `threeBlockSwapsResidue`: the two sides of (Σ) at the block level and
  the claim; `unitSwapTopPre`, `unitSwapBotPre`, `unitSwapTopSuf`, `unitSwapBotSuf`,
  `threeBlockSwapsResiduePrefix`, `threeBlockSwapsResidueSuffix`: the same at the unit ends of the necklace,
  where the unit cells of `lem_braiding_unit` and `Ξ_{I,I,I}` live.

Every 2-cell of this module is a composite of constraint cells that are casts under the quasistrict ruling
(`coord/changes/quasistrict.md`; `Cattrace.Bicategory.Monoidal.Quasistrict`), so each theorem is proved by
`IsCast.ext` once every factor is shown a cast: this is the proof route recorded in the docstrings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-! ### The braiding words of the swaps, ending at the right-nested word -/
/-! ### The three-block shift in its first-block form -/

/-! ### The transported swaps at the block level -/

section Swaps

variable (X X' Y Y' Z Z' : B)

set_option maxHeartbeats 400000 in
/-- INSTANCE (Σ) of DAG node `lem_three_block_cyclic_shift_compat` at the block level (the residue of step S7 of
`lem_shadow_three_block_swaps_compose_lower`; at `j = 1`: `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S,
dS.dual)`): the two 2-cells `Λ ⊙ a ⊙ P^{(3)}_{[j]} ⇒ P^{(3)}_{[j+2]} ⊙ Λ ⊙ a` between the three-block shifts
obtained from the transported swaps agree, namely `Σ^{top}_j`'s `Θ_{X,Y}` at the opened strand, conjugated by `Ξ`
at the blocks after the boxes and `Ξ⁻¹` at the blocks before the evaluations (`swapsResidueTop`), and the pasting
of `Σ^{bot}_j`'s `Θ_{X,Z}` and `Σ^{bot}_{j+1}`'s `Θ_{Z,Y}` at their opened strands along the shift of
`Φ_3^{[j+1]}` (`swapsResidueBot`).

**Source.** Campbell–Ponto, proof of Proposition 6.11 (hexagon axiom of the shadow isomorphism, Figure 6.14,
`iterated_traces.tex` line 1111); DAG nodes `lem_three_block_cyclic_shift_compat` (Σ) and
`lem_shadow_three_block_swaps_compose_lower` S7. The 1-cells: `Λ_{Bx,By,Bz} ⊙ a` is the composite braiding of the
two swaps of the right side after the C-level and the box level, `Λ_{Ex,Ey,Ez} ⊙ a` the one before the
evaluations (the swap's braidings carry a block from the first place to the last: `b_{Bz,Bx⊗By}` for `Σ^{bot}_j`,
`b_{By,Bz⊗Bx}` for `Σ^{bot}_{j+1}`), both the right-nested words `Φ_3^{[j+2]}` runs through to those of `Φ_3^{[j]}`;
the left side's single braiding `b_{By⊗Bz,Bx}` carries the block `Bx` from the last place to the first and is
`Ρ ⊙ a`, which `Ξ` of `lem_three_block_braiding_modification` relates to `Λ ⊙ a` (the direction of the node's
S5, S6: the Λ-naturality cells at the coevaluations, boxes and evaluations are common to both sides, so the
residue carries `Ξ` on the left side). At the evaluations the words are again of the `Λ`/`Ρ` kind on the blocks
`X' ⊗ X`, `Y' ⊗ Y`, `Z' ⊗ Z` (the block `Ex` of the outer pair moves from the last place to the first on the
left side), so the cell of S6 is `Ξ` at `(Ex, Ey, Ez)`, not `Ξ'`: the mirror cell `Ξ'` belongs to the upper
instance (Σ°), where the braiding words are reversed.

**Proof** (cast erasure, the node's step "(Σ), (Σ°)"): under the quasistrict ruling every factor of both sides is
a cast — `threeBlockXiIso` (`hexRVar₁`, `hexS`, the units of `a`, `braidNat` with an identity slot, the
syllepsis: `isCast_hexRVar₁`, `isCast_hexS`, `isCast_assocUnit`, `isCast_assocCounit`, `isCast_braidNat_id_fst`,
`isCast_syllepsis`), `cyclicShiftBraid` (`cyclicShiftBraidL`, `cyclicShiftBraidR`: hexagons, pentagonator,
`braidNat` with an identity slot, two syllepsis components), `braidNat` at an associator word with the identity in
the other slot (`isCast_braidNat_id_fst`, `isCast_braidNat_id_snd`), `assocUnit`, `assocCounit`, `rebracketPre`,
`rebracketPostA`, `rebracketPostB` (`pentRev`, `pentVar₁`, `pentVar₂`, `assocInvNat`, `assocNat`, `cancelInner`,
`tensorLeftComp`, `tensorLeftComp₃`: `isCast_pentRev`, `isCast_pentagonator`, `isCast_assocNat`,
`isCast_assocInvNat`, `isCast_tensorLeftComp`, `isCast_tensorLeftComp₃`), whiskerings and `≪⊗≫` of casts
(`IsCastIso.whiskerLeftIso`, `IsCastIso.whiskerRightIso`, `IsCastIso.bicategoricalIsoComp`, `IsCastIso.trans`,
`IsCastIso.symm`). Both sides are therefore casts between the same two 1-cells, and `IsCast.ext` closes the
equation. ∎ -/
theorem threeBlockSwapsResidue :
    (swapsResidueTop X X' Y Y' Z Z').hom = (swapsResidueBot X X' Y Y' Z Z').hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  have hΞ : ∀ X Y Z : B, IsCastIso (threeBlockXiIsoA X Y Z) := fun X Y Z => by
    unfold threeBlockXiIsoA; exact IsCastIso.whiskerRightIso (isCast_threeBlockXiIso X Y Z) _
  have hF : ∀ X X' Y Y' Z Z' : B, IsCastIso (cyclicShiftThreeFirstIso X X' Y Y' Z Z') := fun X X' Y Y' Z Z' => by
    unfold cyclicShiftThreeFirstIso
    tbc_closure [isCast_rebracketPre, isCast_braidNat_id_snd, isCast_rebracketPostA, isCast_rebracketPostB]
  have hT : IsCastIso (swapTopBlock X X' Y Y' Z Z') := by
    unfold swapTopBlock
    tbc_closure [isCast_assocCounit, isCast_braidNat_id_snd, isCast_cyclicShiftBraid, isCast_assocUnit, hF]
  have hB : ∀ X X' Y Y' Z Z' : B, IsCastIso (swapBotBlock X X' Y Y' Z Z') := fun X X' Y Y' Z Z' => by
    unfold swapBotBlock
    tbc_closure [hF, isCast_assocUnit, isCast_braidNat_id_fst, isCast_cyclicShiftBraid]
  exact IsCast.ext (by unfold swapsResidueTop; tbc_closure [hΞ, hT]) (by unfold swapsResidueBot; tbc_closure [hB])

end Swaps

/-! ### The unit ends -/

section UnitEnds

variable (B)

/-- INSTANCE (Σ) of DAG node `lem_three_block_cyclic_shift_compat` at the prefix of the necklace (the unit-level
part of the residue of `lem_shadow_three_block_swaps_compose_lower` S7): the prefix cell of `Σ^{top}_j` followed
by `Ξ_{I,I,I}⁻¹` (`unitResidueTopPre`) equals the two prefix cells of `Σ^{bot}_j` and `Σ^{bot}_{j+1}`
(`unitResidueBotPre`), as 2-cells `L•_I ⊙ (U_I ⊗ L•_I) ⇒ L•_I ⊙ (U_I ⊗ L•_I) ⊙ Λ_{I,I,I} ⊙ a_{I,I,I}`.

**Source.** As `threeBlockSwapsResidue`; the unit cells are those of `lem_braiding_unit` ((s1) of
`def_shadow_rearrangement_either_side`) and the prefix instance `Ξ_{I,I,I}` of S5.

**Proof** (cast erasure): every factor is a cast — `braidUnitLunitInvIso` (`braidUnitBeta`, `braidUnitU` at the
unit: `isCast_braidUnit_unit_fst`), `braidNat` with an identity slot (`isCast_braidNat_id_fst`,
`isCast_braidNat_id_snd`), `lunitInvUnitSplit` (`lunitInvTensor` = Stay's `λ` for `L•`, the naturality of `L•`:
`isCast_leftTwoUnitor`, `isCast_lunitNat`), `assocCounit`, `threeBlockXiIsoA` (as in `threeBlockSwapsResidue`);
`IsCast.ext`. ∎ -/
theorem threeBlockSwapsResiduePrefix :
    (unitResidueTopPre B).hom = (unitResidueBotPre B).hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  have hΞ : IsCastIso (threeBlockXiIsoA (unitObj B) (unitObj B) (unitObj B)) := by
    unfold threeBlockXiIsoA; exact IsCastIso.whiskerRightIso (isCast_threeBlockXiIso _ _ _) _
  have hT : IsCastIso (unitSwapTopPre B) := by
    unfold unitSwapTopPre
    tbc_closure [isCast_braidUnitLunitInvIso, isCast_braidNat_id_snd, isCast_lunitInvUnitSplit, isCast_assocCounit]
  have hB : IsCastIso (unitSwapBotPre B) := by
    unfold unitSwapBotPre
    tbc_closure [isCast_assocCounit, isCast_lunitInvUnitSplit, isCast_braidUnitLunitInvIso, isCast_braidNat_id_fst]
  exact IsCast.ext (by unfold unitResidueTopPre; tbc_closure [hT, hΞ]) (by unfold unitResidueBotPre; tbc_closure [hB])

/-- INSTANCE (Σ) of DAG node `lem_three_block_cyclic_shift_compat` at the suffix of the necklace: `Ξ_{I,I,I}`
followed by the suffix cell of `Σ^{top}_j` (`unitResidueTopSuf`) equals the two suffix cells of `Σ^{bot}_j` and
`Σ^{bot}_{j+1}` (`unitResidueBotSuf`), as 2-cells `Λ_{I,I,I} ⊙ a_{I,I,I} ⊙ (U_I ⊗ L_I) ⊙ L_I ⇒ (U_I ⊗ L_I) ⊙ L_I`.

**Source.** As `threeBlockSwapsResidue`; the unit cells are those of `lem_braiding_unit` ((s4) of
`def_shadow_rearrangement_either_side`) and the suffix instance `Ξ_{I,I,I}` of S6.

**Proof** (cast erasure): every factor is a cast — `braidUnitLunitIso` (`isCast_braidUnit_unit_fst`), `braidNat`
with an identity slot, `lunitUnitMerge` (`unitorsAgreeIso`, `middleTwoUnitor`: `isCast_unitorsAgree`,
`isCast_middleTwoUnitor`), `assocCounit`, `threeBlockXiIsoA`; `IsCast.ext`. ∎ -/
theorem threeBlockSwapsResidueSuffix :
    (unitResidueTopSuf B).hom = (unitResidueBotSuf B).hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  have hΞ : IsCastIso (threeBlockXiIsoA (unitObj B) (unitObj B) (unitObj B)) := by
    unfold threeBlockXiIsoA; exact IsCastIso.whiskerRightIso (isCast_threeBlockXiIso _ _ _) _
  have hT : IsCastIso (unitSwapTopSuf B) := by
    unfold unitSwapTopSuf
    tbc_closure [isCast_assocCounit, isCast_braidNat_id_snd, isCast_braidUnitLunitIso, isCast_lunitUnitMerge]
  have hB : IsCastIso (unitSwapBotSuf B) := by
    unfold unitSwapBotSuf; tbc_closure [isCast_lunitUnitMerge, isCast_braidNat_id_fst, isCast_braidUnitLunitIso]
  exact IsCast.ext (by unfold unitResidueTopSuf; tbc_closure [hΞ, hT]) (by unfold unitResidueBotSuf; tbc_closure [hB])

end UnitEnds

end Cattrace.BraidedMonoidalBicategory
