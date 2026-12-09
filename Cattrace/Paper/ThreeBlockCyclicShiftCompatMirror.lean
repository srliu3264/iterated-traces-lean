import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells

/-!
# The coherence residue of the three-block necklace, instance (Σ°) (upper swaps)

DAG node `lem_three_block_cyclic_shift_compat`, INSTANCE (Σ°): the strand-level residue of
`lem_shadow_three_block_swaps_compose_upper` (step S7°), the mirror of the instance (Σ) of
`Cattrace.Paper.ThreeBlockCyclicShiftCompat`, declaration by declaration with the suffix `Mirror`, through the mirror
dictionary of `def_shadow_functor_either_side` (tensor order reversed, `a ↔ a•`, `L ↔ R`, `b_{X,Y} ↔ b_{Y,X}`,
`P ↔ P^{mir}`, `Θ ↔ Θ^{mir}`, `Ξ ↔ Ξ'`): the equality of the two assemblies of the three transported mirrored
swaps `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2` from pure constraint cells, once the generating 1-cells have been moved
out by the steps S1°-S6° of that node (Campbell–Ponto, proof of Proposition 6.11, hexagon axiom, Figure 6.14, read for
the upper side).

Six 0-cells `X X' Y Y' Z Z'` as in `cyclicShiftThreeMirror X X' Y Y' Z Z'` (at `j = 1`: `(R, dR.dual, P, dP.dual, S,
dS.dual)`). The blocks after the boxes are `Bx° = Y' ⊗ X`, `By° = Z' ⊗ Y`, `Bz° = X' ⊗ Z` (named by their output
strand; the upper box of the pair `Y` is `U_{Y'} ⊗ f : Y' ⊗ Y → Y' ⊗ X`), the blocks before the evaluations
`Ex° = X ⊗ X'`, `Ey° = Y ⊗ Y'`, `Ez° = Z ⊗ Z'`, so that `Φ°_3^{[j]}` runs through `(Bz° ⊗ By°) ⊗ Bx°` and
`(Ez° ⊗ Ey°) ⊗ Ex°`, `Φ°_3^{[j+1]}` through `(By° ⊗ Bx°) ⊗ Bz°` and `(Ey° ⊗ Ex°) ⊗ Ez°`, `Φ°_3^{[j+2]}` through
`(Bx° ⊗ Bz°) ⊗ By°` and `(Ex° ⊗ Ez°) ⊗ Ey°` (the lower words reversed).

* `threeBlockSrcA'`, `threeBlockTgtA'`, `threeBlockXiIsoA'`: `Λ'`, `Ρ'` of `ThreeBlockBraiding` followed by
  `a•_{X,Y,Z}`, and `Ξ'` whiskered by it: the words `(Z ⊗ X) ⊗ Y → (X ⊗ Y) ⊗ Z` by which the mirrored swaps carry one
  block past the two others.
* `cyclicShiftThreeMirrorFirst`, `cyclicShiftThreeMirrorFirstIso`: the mirrored three-block shift as `ω°^{bot}` reaches
  it (opened pair in the *first* slot of `cyclicShiftMirror`) and its identification with `cyclicShiftThreeMirror` by
  the (w5°) cells of `ShadowThreeBlockRebracketUpper`.
* `swapTopBlockMirror`, `swapBotBlockMirror`: the strand-level contents of `Σ°^{top}_j`, `Σ°^{bot}_j`
  (`Θ^{mir}` of `lem_cyclic_shift_braiding_compat_mirror` at the opened strand, transported to the three-block shifts).
* `swapsResidueTopMirror`, `swapsResidueBotMirror`, `threeBlockSwapsResidueMirror`: the two sides of (Σ°) at the
  block level and the claim; `unitSwap*Mirror`, `unitResidue*Mirror`, `threeBlockSwapsResiduePrefixMirror`,
  `threeBlockSwapsResidueSuffixMirror`: the same at the unit ends.

As on the lower side, every 2-cell of this module is a composite of constraint cells that are casts under the
quasistrict ruling, so each theorem is proved by `IsCast.ext` once every factor is shown a cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-! ### The braiding words of the mirrored swaps, ending at the left-nested word -/

/-! ### The mirrored three-block shift in its first-block form -/

/-! ### The transported mirrored swaps at the block level -/

section Swaps

variable (X X' Y Y' Z Z' : B)

set_option maxHeartbeats 400000 in
/-- INSTANCE (Σ°) of DAG node `lem_three_block_cyclic_shift_compat` at the block level (the residue of step S7° of
`lem_shadow_three_block_swaps_compose_upper`; at `j = 1`: `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S,
dS.dual)`): the two 2-cells `Λ' ⊙ a• ⊙ P^{(3)mir}_{[j]} ⇒ P^{(3)mir}_{[j+2]} ⊙ Λ' ⊙ a•` between the mirrored
three-block shifts obtained from the transported mirrored swaps agree: `Σ°^{top}_j`'s `Θ^{mir}_{X,Y}` at the opened
strand, conjugated by `Ξ'` at the blocks after the boxes and `Ξ'⁻¹` at the blocks before the evaluations
(`swapsResidueTopMirror`), and the pasting of `Σ°^{bot}_j`'s `Θ^{mir}_{X,Z}` and `Σ°^{bot}_{j+1}`'s `Θ^{mir}_{Z,Y}`
at their opened strands along the shift of `Φ°_3^{[j+1]}` (`swapsResidueBotMirror`).

**Source.** Campbell–Ponto, proof of Proposition 6.11 (Figure 6.14, `iterated_traces.tex` line 1111) read for the
upper side through the mirror dictionary; DAG nodes `lem_three_block_cyclic_shift_compat` (Σ°) and
`lem_shadow_three_block_swaps_compose_upper` S7°. The 1-cells are the mirrors of those of `threeBlockSwapsResidue`:
`Λ'_{Bz°,By°,Bx°} ⊙ a•` is the composite braiding of the two mirrored swaps of the right side after the C-level and
the box level (`b_{Bx°⊗Bz°,By°}` for `Σ°^{bot}_{j+1}`, `b_{By°⊗Bx°,Bz°}` for `Σ°^{bot}_j`: a block carried from the
last place to the first), `Λ'_{Ez°,Ey°,Ex°} ⊙ a•` the one before the evaluations, both from the left-nested words
`Φ°_3^{[j+2]}` runs through to those of `Φ°_3^{[j]}`; the left side's single braiding `b_{Bx°,Bz°⊗By°}` carries `Bx°`
from the first place to the last and is `Ρ' ⊙ a•`, which `Ξ'` relates to `Λ' ⊙ a•`. At the evaluations the words
are again of the `Λ'`/`Ρ'` kind on the blocks `X ⊗ X'`, `Y ⊗ Y'`, `Z ⊗ Z'` (the mirror of the lower instance, where
they are of the `Λ`/`Ρ` kind at both levels), so the cell of S6° is `Ξ'` at `(Ez°, Ey°, Ex°)`, not `Ξ` as the node
text says.

**Proof** (cast erasure): every factor of both sides is a cast under the quasistrict ruling — `threeBlockXiIso'`
(the mirror hexagons `hexS`, `hexRVar₁`, the units of `a`, `braidNat` with an identity slot, the syllepsis:
`isCast_hexS`, `isCast_hexRVar₁`, `isCast_assocUnit`, `isCast_assocCounit`, `isCast_braidNat_id_fst`,
`isCast_syllepsis`), `cyclicShiftMirrorBraid` (`cyclicShiftMirrorBraidL`, `cyclicShiftMirrorBraidR`: hexagons,
pentagonator, `braidNat` with an identity slot, two syllepsis components), `braidNat` at an associator word with the
identity in the other slot (`isCast_braidNat_id_fst`, `isCast_braidNat_id_snd`), `assocUnit`, `assocCounit`,
`rebracketPreMirror`, `rebracketPostAMirror`, `rebracketPostBMirror` (`pentagonator`, `pentVar₁Mirror`,
`pentVar₂Mirror`, `pentShiftLeft`, `assocNat`, `assocInvNat`, `cancelInnerMirror`, `tensorRightComp`,
`tensorRightComp₃`, `tensorIdLeft`: `isCast_pentagonator`, `isCast_assocNat`, `isCast_assocInvNat`,
`isCast_tensorRightComp`, `isCast_tensorRightComp₃`, `isCast_tensorIdLeft`), whiskerings and `≪⊗≫` of casts. Both
sides are casts between the same two 1-cells; `IsCast.ext`. ∎ -/
theorem threeBlockSwapsResidueMirror :
    (swapsResidueTopMirror X X' Y Y' Z Z').hom = (swapsResidueBotMirror X X' Y Y' Z Z').hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  -- every factor is a cast; the composites, one at a time
  have hΞ : ∀ P Q R : B, IsCastIso (threeBlockXiIsoA' P Q R) := fun P Q R => by
    delta threeBlockXiIsoA'; exact IsCastIso.whiskerRightIso (isCast_threeBlockXiIso' P Q R) _
  have hF : ∀ P P' Q Q' R R' : B, IsCastIso (cyclicShiftThreeMirrorFirstIso P P' Q Q' R R') := fun P P' Q Q' R R' => by
    delta cyclicShiftThreeMirrorFirstIso; tbm_closure
  have hT : IsCastIso (swapTopBlockMirror X X' Y Y' Z Z') := by
    delta swapTopBlockMirror
    dict_closure_only [hF, isCast_cyclicShiftMirrorBraid, isCast_assocUnit, isCast_assocCounit, isCast_braidNat_id_fst,
      isCast_braidNat_id_snd]
  have hB : ∀ P P' Q Q' R R' : B, IsCastIso (swapBotBlockMirror P P' Q Q' R R') := fun P P' Q Q' R R' => by
    delta swapBotBlockMirror
    dict_closure_only [hF, isCast_cyclicShiftMirrorBraid, isCast_assocUnit, isCast_assocCounit, isCast_braidNat_id_fst,
      isCast_braidNat_id_snd]
  refine IsCast.ext ?_ ?_
  · delta swapsResidueTopMirror; dict_closure_only [hΞ, hT]
  · delta swapsResidueBotMirror; dict_closure_only [hB]

end Swaps

/-! ### The unit ends -/

section UnitEnds

variable (B)

/-- INSTANCE (Σ°) of DAG node `lem_three_block_cyclic_shift_compat` at the prefix of the mirrored necklace: the prefix
cell of `Σ°^{top}_j` followed by `Ξ'_{I,I,I}⁻¹` (`unitResidueTopPreMirror`) equals the two prefix cells of `Σ°^{bot}_j`
and `Σ°^{bot}_{j+1}` (`unitResidueBotPreMirror`), as 2-cells `R•_I ⊙ (R•_I ⊗ U_I) ⇒ R•_I ⊙ (R•_I ⊗ U_I) ⊙ Λ'_{I,I,I} ⊙
a•_{I,I,I}`. Mirror of `threeBlockSwapsResiduePrefix`.

**Source.** As `threeBlockSwapsResidueMirror`; the unit cells are those of (s1°) of `sigmaMirror`
(`braidUnitRunitInvIso`, `lem_braiding_unit` through `υ_I`) and the prefix instance `Ξ'_{I,I,I}` of S5°.

**Proof** (cast erasure): every factor is a cast — `braidUnitRunitInvIso` (`braidUnitBeta`: `isCast_braidUnit_unit_fst`,
`isCast_unitorsAgree`), `braidNat` with an identity slot, `runitInvUnitSplit` (Stay's `ρ` for `R•`, the naturality of
`R•`: `isCast_rightTwoUnitor`, `isCast_runitNat`), `assocUnit`, `threeBlockXiIsoA'`; `IsCast.ext`. ∎ -/
theorem threeBlockSwapsResiduePrefixMirror :
    (unitResidueTopPreMirror B).hom = (unitResidueBotPreMirror B).hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have hΞ : IsCastIso (threeBlockXiIsoA' (unitObj B) (unitObj B) (unitObj B)) := by
    delta threeBlockXiIsoA'; exact IsCastIso.whiskerRightIso (isCast_threeBlockXiIso' _ _ _) _
  have hT : IsCastIso (unitSwapTopPreMirror B) := by delta unitSwapTopPreMirror; tbm_closure
  have hB : IsCastIso (unitSwapBotPreMirror B) := by delta unitSwapBotPreMirror; tbm_closure
  refine IsCast.ext ?_ ?_
  · delta unitResidueTopPreMirror; dict_closure_only [hΞ, hT]
  · delta unitResidueBotPreMirror; dict_closure_only [hB]

/-- INSTANCE (Σ°) of DAG node `lem_three_block_cyclic_shift_compat` at the suffix of the mirrored necklace: `Ξ'_{I,I,I}`
followed by the suffix cell of `Σ°^{top}_j` (`unitResidueTopSufMirror`) equals the two suffix cells of `Σ°^{bot}_j` and
`Σ°^{bot}_{j+1}` (`unitResidueBotSufMirror`), as 2-cells `Λ'_{I,I,I} ⊙ a•_{I,I,I} ⊙ (R_I ⊗ U_I) ⊙ R_I ⇒ (R_I ⊗ U_I) ⊙ R_I`.
Mirror of `threeBlockSwapsResidueSuffix`.

**Source.** As `threeBlockSwapsResidueMirror`; the unit cells are those of (s4°) of `sigmaMirror`
(`braidUnitRunitIso`) and the suffix instance `Ξ'_{I,I,I}` of S6°.

**Proof** (cast erasure): every factor is a cast — `braidUnitRunitIso`, `braidNat` with an identity slot,
`runitUnitMerge` (`unitorsAgreeIso`, `middleTwoUnitorMirror`: `isCast_unitorsAgree`, `isCast_middleTwoUnitor`),
`assocUnit`, `threeBlockXiIsoA'`; `IsCast.ext`. ∎ -/
theorem threeBlockSwapsResidueSuffixMirror :
    (unitResidueTopSufMirror B).hom = (unitResidueBotSufMirror B).hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have hΞ : IsCastIso (threeBlockXiIsoA' (unitObj B) (unitObj B) (unitObj B)) := by
    delta threeBlockXiIsoA'; exact IsCastIso.whiskerRightIso (isCast_threeBlockXiIso' _ _ _) _
  have hT : IsCastIso (unitSwapTopSufMirror B) := by delta unitSwapTopSufMirror; tbm_closure
  have hB : IsCastIso (unitSwapBotSufMirror B) := by delta unitSwapBotSufMirror; tbm_closure
  refine IsCast.ext ?_ ?_
  · delta unitResidueTopSufMirror; dict_closure_only [hΞ, hT]
  · delta unitResidueBotSufMirror; dict_closure_only [hB]

end UnitEnds

end Cattrace.BraidedMonoidalBicategory
