import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatCloseFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.OpeningHoms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapHoms
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportTopCore

/-!
# Transport (B) of the top swap, over a fully weak symmetric monoidal bicategory

DAG node `lem_three_block_swaps_transport_top` (G4; one of the four proof parts of the lower swaps-compose twin
`lem_shadow_three_block_swaps_compose_lower_weak`, its steps S1-S4 for the top swap; design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 §3 second table, §8 item 3, §14; G4's review
`lean/.sandbox/G4/residue_design_review/REVIEW.md` §b, §d, §e). The text of the landed quasistrict `stbs_transportB`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportB` l. 48-50) read over a symmetric monoidal bicategory `B` in
the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10 as the paper recalls them (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`coord/changes/weak_classes.md`; the human's decision of 2026-11-11, `SETUP.md`), every constraint a GENUINE cell. The quasistrict
proof (G1UpperB, G1LowerB, G1TransportB, G1UpperBCore: 1063 lines, a cast erasure under the local `MonoidalBicategory.strict` /
`isGrayMonoid` instances) is NOT generalized (`SETUP.md` direction 3; the maintainer's ruling of 2026-11-12); this lemma is stated anew
with the weak proof of its node in the docstring of the theorem. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`fig:shadow_isomorphism_assoc`), `literature/iterated_traces-src/iterated_traces.tex` line 1111 ("all regions in these diagrams
commute by the naturality of the monoidal symmetry map and the unit maps") — the agent's lemma: the transport of the top swap
`σ^{top}` through the partial openings `ω`.

## Setting (`ShadowThreeBlockNecklace`, `ShadowThreeBlockOpening`, `CompatCells`)

Lower data `dR, dS, dP : ShadowDatum .lower R, S, P` and 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R` as in
`Weak.ShadowThreeBlockSwapsCompose.TransportBot`; `F := M ⊙ (T_S ⊙ N) : R → P` the box of the `R`-block with the `S`-pair closed inside
it. The cells of `def_shadow_three_block_necklace_lower`: `Φ_3^{[1]} = necklaceThree dR dS dP M N Q`, `Φ_3^{[3]} = necklaceThree dP dR dS Q M N`
(blocks `P, S, R` resp. `S, R, P` from bottom to top), the passenger forms `Ψ^{top}_1 = passengerTop dR dS dP M N Q = Φ_{R,P}(F, Q)` and
`Ψ^{bot}_3 = passengerBot dP dR dS Q M N = Φ_{P,R}(Q, F)`, the top swap `σ^{top}_1 = sigmaTop dR dS dP M N Q = sigmaLower dR dP F Q :
Ψ^{top}_1 ≅ Ψ^{bot}_3` ((s1) the unit cell at the prefix and the cell of `b` at the coevaluations `(C'_R, C'_P)`, (s2) the cell of `b` at the
boxes `(F ⊗ 1_R, Q ⊗ 1_P)`, (s3) `Θ_{R,P} = cyclicShiftBraid R R' P P'`, (s4) the cell of `b` at the evaluations and the unit cell at the
suffix), the partial openings `ω^{top}_1 = omegaTop dR dS dP M N Q : Ψ^{top}_1 ≅ Φ_3^{[1]}` (`omegaTopOpen ≪≫ omegaTopClose`: the cells
(w1)-(w4) opening the `S`-pair out of `F`, with `innerOpen dR dS M N`, `closeOpen dP dS` and `strandShiftSecond R R' P P' W φ_S` at the
shift, `W = (P ⊗ S') ⊗ S`, `φ_S = dS.blockClose P : W → P`) and `ω^{bot}_3 = omegaBot dP dR dS Q M N : Ψ^{bot}_3 ≅ Φ_3^{[3]}`
(`omegaBotOpen ≪≫ omegaBotClose ≪≫ omegaBotRebracketFront ≪≫ omegaBotRebracketBack`: the same for the `S`-pair of `F` in `Ψ^{bot}_3`, with
`strandShiftFirst P P' R R' W φ_S` and the (w5) renesting cells). The intrinsic top swap of `def_three_block_compat_cells`:
`T^{top}_1 = stbs_swapTopIntrinsic dR dS dP M N Q : Φ_3^{[1]} ≅ Φ_3^{[3]} = unitSwapTopPre ; (stbs_tgtNat C'_S C'_R C'_P)⁻¹ ;
(stbs_tgtNat (N ⊗ 1_S) (M ⊗ 1_R) (Q ⊗ 1_P))⁻¹ ; swapTopBlock R R' P P' S S' ; (stbs_tgtNat E'_P E'_S E'_R)⁻¹ ; unitSwapTopSuf` — the
prefix unit cell, the INVERTED naturality cells of the top word `threeBlockTgtA X Y Z = Ρ_{X,Y,Z} ⊙ a_{X,Y,Z} = (a•_{Y,Z,X} ⊙ b_{Y⊗Z,X}
⊙ a•_{X,Y,Z}) ⊙ a_{X,Y,Z}` (the first block `X` carried past the pair `(Y, Z)`) at the coevaluations, the boxes and the evaluations,
the strand cell `swapTopBlock` (`Θ_{R,P}` at the compound block conjugated by `braidNat` at the rebracketings and
`cyclicShiftThreeFirstIso`), the suffix unit cell; each factor whiskered into place and glued by the `⊙`-coherence cells of `≪⊗≫`.

## The claim

`σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` as 2-cells `Ψ^{top}_1 ⇒ Φ_3^{[3]}` of `B(I, I)` (`stbs_transportB_weak`): the top swap of
the passenger form (the bottom block `P` carried above the `R`-block whose box `F` holds the closed `S`-pair), followed by the opening of
the `S`-pair in `Φ_3^{[3]}`, equals the opening of the `S`-pair in `Ψ^{top}_1` followed by the intrinsic top swap on the fully opened
necklace. The twin uses the one instance `(dR, dS, dP; M, N, Q)`. Where the weak content is: the atoms are moved through the genuine
opening cells of `ω^{bot}_3` (≈90, on the LEFT side here, with the (w5) renesting cells) and `ω^{top}_1` (≈50, on the right) by the sorting
S2-S4 of CANONICAL_FORMS §3, and the one place where `Θ` must pass an opening cell that changes its slot `P` (the SECOND block's 0-cell)
by the 1-cell `φ_S` is the MODIFICATION AXIOM of `Θ` at the one-slot letter `(𝟙, 𝟙, φ_S, 𝟙)` — `lem_cyclic_shift_braid_naturality`'s
corollary `cyclicShiftBraid_naturality_slotSecond` (G1 hand S15; module `Weak/CyclicShiftBraidNaturality`, landed and proved
2026-11-14, imported here).

## Edge checks

Both sides are composites of invertible cells between the fixed 1-cells `Ψ^{top}_1` and `Φ_3^{[3]}`, well-typed with no cast (checked by
the compile); the claim is not an identity of definitions (`σ^{top}_1` contains `Θ_{R,P}` at the two-block shift, `T^{top}_1` contains
`swapTopBlock` at the three-block shift and the `Ρ`-type word `threeBlockTgtA`, which differs from the bottom swaps' word `stbs_botWord`);
the quasistrict `stbs_transportB` has the same text over `[SymmetricMonoidalBicategory B]` (rule 5 keys by binders: two statements);
natural in `M, N, Q`.

Conventions as in `TransportBot`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### The cut at the openings (TB's cut for (A), mirrored)

`σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` is proved in two halves. The OPENING half carries the swap through the inner opening of the
`S`-pair (the cells (w1)-(w3) of both openings): `σ^{top}_1 ; omegaBotOpen₃ = omegaTopOpen₁ ; σ^{open}_1`, where `σ^{open}_1 = sigmaOpenTop`
is the swap written at the opened words — the (s1)/(s2) cells of `sigmaLower` at the compound letters `(C'_R ⊙ (F ⊗ 1), C'_P ⊙ (Q ⊗ 1))`
decomposed along the opened word into the cells at `(L•_I, U_I)`, `(C'_S ⊗ C'_R, C'_P)`, `((N ⊗ 1) ⊗ (M ⊗ 1), Q ⊗ 1)`, `(a•, U)`, `(φ_S ⊗ 1, U)`
(the opened letters in the FIRST slot of `b_{(−,−)}`, the mirror of TB's `sigmaOpenBot`), with (s3) `Θ_{R,P}` and (s4) unchanged. The CLOSING
half (`stbs_transportB_close_weak`) is the rest: the strand level through the modification axiom of `Θ` at the slot `P`, the levels'
renesting (w5), the unit ends. -/

section OpenedSwapTop

variable (B)

/-- The prefix of the opened top swap, `L•_I ⊙ (U_I ⊗ L•_I) ≅ L•_I ⊙ (L•_I ⊗ U_I) ⊙ b_{I⊗I,I}`: the (s1) unit cell `braidUnitLunitInvIso⁻¹`
inserts `b_{I,I}` after `L•_I`, and the pseudonaturality cell of `b` at `(L•_I, U_I)` carries it past `U_I ⊗ L•_I` (the first two cells of
`unitSwapTopPre`; `CompatCells`). The mirror of TB's `sigmaOpenBotPre` (letter in the first slot). -/
def sigmaOpenTopPre :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso braidUnitLunitInvIso.symm (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (braidNat (lunitInv (unitObj B)) (𝟙 (unitObj B))).symm ≪⊗≫
    Iso.refl _

variable {B}

/-- **The top swap at the opened passenger words** `σ^{open}_1 : Ω^{top}_open ≅ Ω^{bot}_open`, between the target of `omegaTopOpen dR dS dP M N Q`
(the right-nested opened word of `Ψ^{top}_1`, the closing letter `φ_S ⊗ 1_R'` of the `S`-pair in the second slot before `P_{R,P}`) and the
target of `omegaBotOpen dP dR dS Q M N` (the left-nested opened word of `Ψ^{bot}_3`, `φ_S ⊗ 1_R'` in the first slot before `P_{P,R}`),
`φ_S = blockClose dS P`: `sigmaOpenTopPre` at the prefix, then the pseudonaturality cells of `b` (inverted, as (s1)/(s2) of `sigmaLower`) at the
four letters `(C'_S ⊗ C'_R, C'_P)`, `((N ⊗ 1_S') ⊗ (M ⊗ 1_R'), Q ⊗ 1_P')`, `(a•_{P⊗S',S,R'}, U_{R⊗P'})`, `(φ_S ⊗ 1_R', U_{R⊗P'})`, then (s3)
`Θ_{R,P} = cyclicShiftBraid R R' P P'` and (s4) `s4 dR dP`, each whiskered into its place and glued by `≪⊗≫`. It is `σ^{top}_1 = sigmaLower dR dP F Q`
with the (s1)/(s2) cells at the compound letters `(C'_R ⊙ (F ⊗ 1), C'_P ⊙ (Q ⊗ 1))` decomposed along the opened word (S2 of the node); the mirror
of TB's `sigmaOpenBot`, the opened letters in the first slot. -/
def sigmaOpenTop :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫
        (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫
        ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫
        cyclicShift P dP.dual R dR.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the prefix: `b_{I⊗I,I}` created
    whiskerRightIso (sigmaOpenTopPre B)
      ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≪⊗≫
    -- the C-level: `b` at `(C'_S ⊗ C'_R, C'_P)`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      (whiskerRightIso (braidNat (dS.coev ⊗ₘ dR.coev) dP.coev).symm
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the box level: `b` at `((N ⊗ 1_S') ⊗ (M ⊗ 1_R'), Q ⊗ 1_P')`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev))
      (whiskerRightIso (braidNat ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Q ⊗ₘ 𝟙 dP.dual)).symm
        ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the strand level, first letter: `b` at `(a•_{P⊗S',S,R'}, U_{R⊗P'})`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)))
      (whiskerRightIso (braidNat (assocInv (P ⊗ dS.dual) S dR.dual) (𝟙 (R ⊗ dP.dual))).symm
        ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the strand level, second letter: `b` at `(φ_S ⊗ 1_R', U_{R⊗P'})`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫
        (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)))
      (whiskerRightIso (braidNat (blockClose dS P ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dP.dual))).symm
        (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- (s3): `Θ_{R,P}`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫
        (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫
        ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual)))
      (whiskerRightIso (cyclicShiftBraid R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- (s4)
    whiskerLeftIso (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫
        (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫
        ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ cyclicShift P dP.dual R dR.dual)
      (s4 dR dP) ≪⊗≫
    Iso.refl _

end OpenedSwapTop

set_option maxHeartbeats 1600000 in
/-- **Transport (B), the opening half**: `σ^{top}_1 ; omegaBotOpen₃ = omegaTopOpen₁ ; σ^{open}_1` — the top swap commutes with the inner
opening of the `S`-pair (steps S2-S4 of `lem_three_block_swaps_transport_top` for the cells (w1)-(w3) of both openings). Source: the node's
(the agent's lemma on Figure `fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111); design CANONICAL_FORMS.md v3.4 §3.

**Proof.** (1) The (s1)/(s2) cells of `σ^{top}_1` — `b_{(C'_R, C'_P)}⁻¹` and `b_{(F ⊗ 1, Q ⊗ 1)}⁻¹` — paste (`squarePaste`) to the cell `b_{(u_R, u_P)}⁻¹`
at the compound letters `u_R = C'_R ⊙ (F ⊗ 1_R')`, `u_P = C'_P ⊙ (Q ⊗ 1_P')`. (2) The cells of `omegaBotOpen₃` that act before the braiding —
`blockUnitMerge⁻¹`, `compTensorRightId` — regroup `(C'_R ⊗ C'_P) ⊙ ((F ⊗ 1) ⊗ (Q ⊗ 1))` as `u_R ⊗ C'_P` with the passive block `Q ⊗ 1` after it;
`innerOpen dR dS M N` acts in the FIRST slot and crosses the braiding by `braidNat_natural_inv`, landing as `innerOpen` in the second slot
`C'_P ⊗ (−)` of `Ψ^{top}_1` before the braiding — the cells `unitBlockMerge⁻¹`, `compTensorLeftId`, `map₂ (𝟙 ×ₘ innerOpen)` of `omegaTopOpen₁`.
(3) The cell `b_{(u_R^{open}, u_P)}⁻¹` at the opened word `u_R^{open} = L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1) ⊗ (M ⊗ 1)) ⊙ a• ⊙ (φ_S ⊗ 1)` decomposes
along its factors, `u_P` padded by unit 1-cells, into the five letters' cells of `sigmaOpenTop`; the interchangers moving the passive block
`Q ⊗ 1` pass by `braidNat_natural`. (4) `Θ_{R,P}` and (s4) act after the braiding, disjoint from every opening cell: `whisker_exchange`. The left
side is then the right side cell for cell. ∎ Proved (G4 hand TT2, 2026-11-14) from `braidNat_two_open_five_first_inv` (G1 hand SU: the
first-slot mirror of TB's `braidNat_two_open_five_inv`, the generic form of (1)-(3) with the ten cells of the two openings matched brick by
brick), TB's instance identities `omegaTopOpen_hom_topOpenGen` / `omegaBotOpen_hom_botOpenGen` at the permuted data `(dP, dR, dS; Q, M, N)`, and
two `whisker_exchange`s for (4) — TB's `stbs_transportA_open_weak` mirrored step by step. -/
theorem stbs_transportB_open_weak :
    (sigmaTop dR dS dP M N Q).hom ≫ (omegaBotOpen dP dR dS Q M N).hom =
      (omegaTopOpen dR dS dP M N Q).hom ≫ (sigmaOpenTop dR dS dP M N Q).hom := by
  rw [omegaTopOpen_hom_topOpenGen dP dR dS Q M N, omegaBotOpen_hom_botOpenGen dP dR dS Q M N]
  calc (sigmaTop dR dS dP M N Q).hom ≫ (𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((botOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (cyclicShift P dP.dual R dR.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _)
      = braidUnitLunitInvIso.inv ▷ ((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((squarePaste (braidNat dR.coev dP.coev) (braidNat ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual))).inv ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((dR.coev ⊗ₘ dP.coev) ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ◁ ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom) ≫ (botOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (cyclicShift P dP.dual R dR.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        simp only [sigmaTop, sigmaLower, s1, s2, squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
          Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_inv]
        bicategory
    _ = braidUnitLunitInvIso.inv ▷ ((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((squarePaste (braidNat dR.coev dP.coev) (braidNat ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual))).inv ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ ((botOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (braid (P ⊗ dR.dual) (R ⊗ dP.dual) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual))) ◁ ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (botOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom)]
    _ = braidUnitLunitInvIso.inv ▷ ((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ (((squarePaste (braidNat dR.coev dP.coev) (braidNat ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual))).inv ≫ (botOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ braid (P ⊗ dR.dual) (R ⊗ dP.dual)) ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual))) ◁ ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = braidUnitLunitInvIso.inv ▷ ((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((braid (unitObj B) (unitObj B) ◁ (topOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ≫ (fiveLetterNatFirst dP.coev (Q ⊗ₘ 𝟙 dP.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).inv) ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual))) ◁ ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom)) ⊗≫ 𝟙 _ := by
        rw [braidNat_two_open_five_first_inv]
    _ = 𝟙 _ ⊗≫ ((braidUnitLunitInvIso.inv ▷ (((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ ((topOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) :
            lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⟶ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫
          lunitInv (unitObj B) ◁ ((fiveLetterNatFirst dP.coev (Q ⊗ₘ 𝟙 dP.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).inv ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual))) ◁ ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ◁ ((topOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≫ braidUnitLunitInvIso.inv ▷ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) :
            lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⟶ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫
          lunitInv (unitObj B) ◁ ((fiveLetterNatFirst dP.coev (Q ⊗ₘ 𝟙 dP.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).inv ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ ((blockClose dS P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual))) ◁ ((α_ (braid (P ⊗ dR.dual) (R ⊗ dP.dual)) (cyclicShift R dR.dual P dP.dual) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual P dP.dual).hom ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift P dP.dual R dR.dual) (braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift P dP.dual R dR.dual ◁ (s4 dR dP).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange braidUnitLunitInvIso.inv ((topOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))]
    _ = (𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((topOpenGen dP.coev (Q ⊗ₘ 𝟙 dP.dual) dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dS.coev ⊗ₘ dR.coev) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual) (innerOpen dR dS M N)).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _) ≫ (sigmaOpenTop dR dS dP M N Q).hom := by
        simp only [sigmaOpenTop, sigmaOpenTopPre, fiveLetterNatFirst, squarePaste, bicategoricalIsoComp, Iso.trans_hom,
          Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory


/-! ### The closing half: the four factors as the chains of `TransportTopCore` at the instance, then `stbs_closeB_core` -/

/-- `sigmaOpenTop` as the chain `closeA_Lσ` of its cells (`s4` as its two): TB2's `closeA_Lσ`, since `sigmaOpenTop` has the shape of
`sigmaOpenBot` letter for letter. -/
private theorem stbs_closeB_sigmaOpen_hom :
    (sigmaOpenTop dR dS dP M N Q).hom =
      closeA_Lσ (sigmaOpenTopPre B) (braidNat (dS.coev ⊗ₘ dR.coev) dP.coev) (braidNat ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Q ⊗ₘ 𝟙 dP.dual)) (braidNat (assocInv (P ⊗ dS.dual) S dR.dual) (𝟙 (R ⊗ dP.dual))) (braidNat (blockClose dS P ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dP.dual))) (cyclicShiftBraid R dR.dual P dP.dual) (braidNat dP.ev dR.ev) (braidUnitLunitIso (B := B)) := by
  unfold closeA_Lσ
  simp only [sigmaOpenTop, s4, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

set_option maxHeartbeats 1600000 in
/-- `omegaBotClose ≫ omegaBotRebracketFront ≫ omegaBotRebracketBack` at `(dP, dR, dS; Q, M, N)` as the chain `closeB_Lω` (SB's `tail_hom`, TB's
`omegaBotTail_hom_botCloseGen`, `renestGen` and `evalTail` unfolded, the (w5) strand cells as `cyclicShiftThreeFirstIso`). -/
private theorem stbs_closeB_omegaBot_hom :
    (omegaBotClose dP dR dS Q M N).hom ≫ (omegaBotRebracketFront dP dR dS Q M N).hom ≫ (omegaBotRebracketBack dP dR dS Q M N).hom =
      closeB_Lω (lunitInvUnitSplit (B := B)) (assocInvNat dS.coev dR.coev dP.coev) (assocInvNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)) (strandShiftFirst P dP.dual R dR.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P)) (botCloseGen dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B)) (closeOpen dP dS)) (lunitUnitMerge (B := B)) (assocNat dP.ev dS.ev dR.ev) (cyclicShiftThreeFirstIso P dP.dual S dS.dual R dR.dual) := by
  have T := tail_hom dP dR dS Q M N
  simp only [Iso.trans_hom] at T
  rw [T, omegaBotTail_hom_botCloseGen]
  unfold closeB_Lω
  simp only [renestGen, evalTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `omegaTopClose` as the chain `closeB_Rclose` (TB's `omegaTopTail_hom_topCloseGen` at `(dP, dR, dS)`). -/
private theorem stbs_closeB_omegaTopClose_hom :
    (omegaTopClose dR dS dP M N Q).hom =
      closeB_Rclose (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (lunit (unitObj B)) (strandShiftSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P)) (topCloseGen dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B)) (closeOpen dP dS)) := by
  unfold closeB_Rclose
  simp only [omegaTopClose, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [omegaTopTail_hom_topCloseGen]
  bicategory

set_option maxHeartbeats 1600000 in
/-- `stbs_swapTopIntrinsic` as the chain `closeB_Rswap`: `stbs_tgtNat` as an iso (its core `compNat (assocInvNat g h f) (braidNat (g ⊗ h) f)` under the
tail `a• ⊙ a`, then the counit cells; `stbs_tgtNat_hom_counit`) three times, `swapTopBlock` and `unitSwapTopSuf` unfolded, `cyclicShiftThreeFirstIso`
kept whole. -/
private theorem stbs_closeB_swapTopIntrinsic_hom :
    (stbs_swapTopIntrinsic dR dS dP M N Q).hom =
      closeB_Rswap (unitSwapTopPre B) (assocCounit (unitObj B) (unitObj B) (unitObj B)) (assocCounit (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)) (assocCounit (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (assocCounit (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (assocUnit (dP.dual ⊗ P) (dS.dual ⊗ S) (dR.dual ⊗ R)) (braidNat (dS.coev ⊗ₘ dR.coev) dP.coev) (assocInvNat dS.coev dR.coev dP.coev) (braidNat ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Q ⊗ₘ 𝟙 dP.dual)) (assocInvNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)) (braidNat (assocInv (P ⊗ dS.dual) S dR.dual) (𝟙 (R ⊗ dP.dual))) (cyclicShiftBraid R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) (braidNat (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S) (𝟙 (dR.dual ⊗ R))) (cyclicShiftThreeFirstIso P dP.dual S dS.dual R dR.dual) (braidNat (dP.ev ⊗ₘ dS.ev) dR.ev) (assocInvNat dP.ev dS.ev dR.ev) (braidNat (lunit (unitObj B)) (𝟙 (unitObj B))) (braidUnitLunitIso (B := B)) (lunitUnitMerge (B := B)) := by
  have E : ∀ {X X' Y Y' Z Z' : B} (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X'), stbs_tgtNat g h f =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (compNat (assocInvNat g h f) (braidNat (g ⊗ₘ h) f)) (assocInv X' Y' Z' ≫ assoc X' Y' Z') ≪⊗≫
        whiskerLeftIso (assocInv Y Z X ≫ braid (Y ⊗ Z) X)
          (whiskerLeftIso (f ⊗ₘ (g ⊗ₘ h)) (assocCounit X' Y' Z') ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
            whiskerRightIso (assocCounit X Y Z).symm (f ⊗ₘ (g ⊗ₘ h))) ≪⊗≫ Iso.refl _ := by
    intro X X' Y Y' Z Z' g h f
    ext
    rw [stbs_tgtNat_hom_counit]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  unfold closeB_Rswap
  simp only [stbs_swapTopIntrinsic, swapTopBlock, unitSwapTopSuf, E, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- **Transport (B), the closing half**: `σ^{open}_1 ; omegaBotClose₃ ; omegaBotRebracketFront₃ ; omegaBotRebracketBack₃ = omegaTopClose₁ ; T^{top}_1`
— the opened top swap followed by the closing of the `S`-pair in `Φ_3^{[3]}` (with its (w5) renesting) is the closing in `Φ_3^{[1]}` followed by the
intrinsic top swap (steps S4-S7 of `lem_three_block_swaps_transport_top`). Source: the node's (the agent's lemma on Figure
`fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111); design CANONICAL_FORMS.md v3.4 §3, §8 item 2; G4's REVIEW.md §d. The region
lemmas are PROVED (G4 hand TT, 2026-11-14: `Weak/ThreeBlockCells/BraidNatTransport`, `BoxLevelTransport`, `Weak/ThreeBlockCanonical/SwapHoms`,
`StrandJunctionTop`, `Weak/ThreeBlockOpenings/OpeningHoms`); their assembly is the generic core `stbs_closeB_core` of
`TransportTopCore` (G4 hand TT2), instantiated below.

**Proof.** (1) LEVELS BEFORE THE BRAIDING (S3-S4, S6). After `sigmaOpenTop` the five letter cells stand before `b_{P⊗R',R⊗P'} ⊙ P_{R,P}`;
`omegaBotRebracketFront₃`'s `lunitInvUnitSplit` and `b_{(L•_I,U)}⁻¹` match `unitSwapTopPre`'s first three cells (`unitSwapTopPre_hom`); its
`assocInvNat C'_S C'_R C'_P⁻¹` with the C-level cell `b_{(C'_S⊗C'_R,C'_P)}⁻¹` is `(stbs_tgtNat C'_S C'_R C'_P)⁻¹` through `stbs_tgtNat_hom_counit`
(the cell of the core `a• ⊙ b` under the tail `a• ⊙ a`, the tail's cells being the counit's: `unitSwapTopPre`'s `assocCounit⁻¹` telescopes with
them); at the box level likewise with `assocInvNat` at the boxes and `(stbs_tgtNat (N⊗1) (M⊗1) (Q⊗1))⁻¹`. The box-level cells `b_{(a•,U)}⁻¹`,
`b_{(φ_S⊗1,U)}⁻¹` stay (they are `swapTopBlock`'s `braidNat (assocInv …) 𝟙⁻¹` and the junction's input). (2) STRAND LEVEL (S5). The MODIFICATION
AXIOM of `Θ` at the one-slot letter `(𝟙, 𝟙, φ_S, 𝟙)`, `cyclicShiftBraid_naturality_slotSecond R R' P P' W φ_S` (`lem_cyclic_shift_braid_naturality`,
G1, PROVED), packaged as `strandJunctionTop R R' P P' W φ_S dR.ev dP.ev` (`W = (P ⊗ S') ⊗ S`): `Θ_{R,P}` under the opened letter, `strandShiftFirst P P' R R'
W φ_S` (the first cell of `omegaBotTail dP dR dS`, `omegaBotTail_hom`), the (s4) cell `b_{(E'_P,E'_R)}⁻¹` and `tensorIdCompRight` equal
`b_{(φ_S⊗1,U)}` (cancelling the box level's inverse), `strandShiftSecond R R' P P' W φ_S` (the first cell of `omegaTopTail dR dS dP`),
`tensorIdCompLeft`, `Θ_{R,W}` (the strand cell of `swapTopBlock R R' P P' S S'`, `swapTopBlock_hom`) and `b_{((U⊗φ_S)⊙E'_P,E'_R)}⁻¹`.
`omegaBotRebracketFront₃`'s `rebracketPre`, `braidNat ρ 𝟙` and `omegaBotRebracketBack₃`'s `rebracketPostA/B` at `(dP, dR, dS)` are the cells of
`cyclicShiftThreeFirstIso P P' S S' R R'` inside `swapTopBlock` by definition (`Strands`; SB's `tail_hom` at the permuted data). (3) E-LEVEL (S4).
`braidNat_natural_inv (closeOpen dP dS).hom (𝟙 dR.ev)` carries `closeOpen dP dS` (acting in the slot `(−) ⊗ E'_R` of `omegaBotTail`, after the
braiding) to the slot `E'_R ⊗ (−)` of `omegaTopTail` before it; the cell `b_{(closeOpen's target, E'_R)}⁻¹` splits by `braidNat_closeWord_hom`
(inverted) into `omegaTopTail`'s distribution cells, the five per-letter inverse cells and `omegaBotTail`'s distribution cells, which cancel
`omegaBotTail`'s own; the three cells `b_{(φ_i,U)}⁻¹` at the associators of `closeOpen` re-merge (TB's `braidNat_tensorRightComp_hom` twice) into
`swapTopBlock`'s `braidNat rebr 𝟙⁻¹`; `b_{(E'_P⊗E'_S,E'_R)}⁻¹` with `evalTail`'s `assocNat E'_P E'_S E'_R` (`evalTail_hom`) is
`(stbs_tgtNat E'_P E'_S E'_R)⁻¹` through `stbs_tgtNat_hom_counit` and `swapTopBlock`'s `assocUnit` (`compNat_assocNat_assocInvNat_hom`);
`b_{(L_I,U)}⁻¹`, `evalTail`'s `lunitUnitMerge` and the (s4) `braidUnitLunitIso` are `unitSwapTopSuf` (`unitSwapTopSuf_hom`). (4) The cells at
different levels commute (`whisker_exchange`); the remaining `assocUnit`/`assocCounit` cells telescope; the result is `omegaTopClose₁` followed by
the six factors of `stbs_swapTopIntrinsic` in their order (`stbs_swapTopIntrinsic_hom`), up to the `⊙`-coherence of `≪⊗≫` (`bicategory`). ∎

**Formal proof** (G4 hand TT2, 2026-11-14): the four factors are the chains `closeA_Lσ`, `closeB_Lω`, `closeB_Rclose`, `closeB_Rswap` of
`TransportTopCore` at the instance (the four private identifications above: SB's `tail_hom`, TB's `omegaBotTail_hom_botCloseGen` /
`omegaTopTail_hom_topCloseGen` at `(dP, dR, dS)`, `stbs_tgtNat_hom_counit` three times, `swapTopBlock` and `unitSwapTopSuf` unfolded), and
`stbs_closeB_core` applies with H1 = `cyclicShiftBraid_naturality_slotSecond R R' P P' W φ_S` (the modification axiom of `Θ`), H2 =
`braidNat_two_close_three_first_inv` at `(E'_R, U_{P'} ⊗ φ_S, E'_P; closeOpen dP dS)` (the E-level, `BraidNatCloseFirst`), H3 = the modification
axiom of `assocUnit` at `(E'_P, E'_S, E'_R)`, H4 = the left triangle of `a ⊣ a•` at `(I, I, I)`, H5 = `unitSwapTopPre` as `sigmaOpenTopPre ;
lunitInvUnitSplit ; ε⁻¹`. The same region is the lower (A)'s `stbs_transportA_close_weak` (TB2's `stbs_closeA_core`) and the upper (A°)'s
`stbsm_transportBot_close_weak`. Standard axioms. -/
theorem stbs_transportB_close_weak :
    (sigmaOpenTop dR dS dP M N Q).hom ≫ (omegaBotClose dP dR dS Q M N).hom ≫
        (omegaBotRebracketFront dP dR dS Q M N).hom ≫ (omegaBotRebracketBack dP dR dS Q M N).hom =
      (omegaTopClose dR dS dP M N Q).hom ≫ (stbs_swapTopIntrinsic dR dS dP M N Q).hom := by
  rw [stbs_closeB_sigmaOpen_hom, stbs_closeB_omegaBot_hom, stbs_closeB_omegaTopClose_hom, stbs_closeB_swapTopIntrinsic_hom]
  have H2 := braidNat_two_close_three_first_inv dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B)) (closeOpen dP dS)
  simp only [threeLetterNatFirst] at H2
  have H5 : (unitSwapTopPre B).hom =
      𝟙 _ ⊗≫ (sigmaOpenTopPre B).hom ⊗≫ lunitInvUnitSplit.hom ▷ braid ((unitObj B) ⊗ (unitObj B)) (unitObj B) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid ((unitObj B) ⊗ (unitObj B)) (unitObj B)) ◁
          (assocCounit (unitObj B) (unitObj B) (unitObj B)).inv ⊗≫ 𝟙 _ := by
    simp only [unitSwapTopPre, sigmaOpenTopPre, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  exact stbs_closeB_core (sigmaOpenTopPre B) (lunitInvUnitSplit (B := B)) (unitSwapTopPre B) (assocUnit (unitObj B) (unitObj B) (unitObj B)) (assocCounit (unitObj B) (unitObj B) (unitObj B)) (assocCounit (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)) (assocCounit (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (assocCounit (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (assocUnit (dP.dual ⊗ P) (dS.dual ⊗ S) (dR.dual ⊗ R)) (braidNat (dS.coev ⊗ₘ dR.coev) dP.coev) (assocInvNat dS.coev dR.coev dP.coev) (braidNat ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Q ⊗ₘ 𝟙 dP.dual)) (assocInvNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)) (braidNat (assocInv (P ⊗ dS.dual) S dR.dual) (𝟙 (R ⊗ dP.dual))) (braidNat (blockClose dS P ⊗ₘ 𝟙 dR.dual) (𝟙 (R ⊗ dP.dual))) (cyclicShiftBraid R dR.dual P dP.dual) (cyclicShiftBraid R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) (braidNat dP.ev dR.ev) (braidUnitLunitIso (B := B)) (strandShiftFirst P dP.dual R dR.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P)) (strandShiftSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P)) (braidNat (𝟙 dP.dual ⊗ₘ blockClose dS P) (𝟙 (dR.dual ⊗ R))) (botCloseGen dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B)) (closeOpen dP dS)) (topCloseGen dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B)) (closeOpen dP dS)) (braidNat (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S) (𝟙 (dR.dual ⊗ R))) (braidNat (dP.ev ⊗ₘ dS.ev) dR.ev) (braidNat (lunit (unitObj B)) (𝟙 (unitObj B))) (assocNat dP.ev dS.ev dR.ev) (assocInvNat dP.ev dS.ev dR.ev) (lunitUnitMerge (B := B)) (cyclicShiftThreeFirstIso P dP.dual S dS.dual R dR.dual)
    (cyclicShiftBraid_naturality_slotSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P)) H2
    (assocUnit_isModif dP.ev dS.ev dR.ev).eq
    ((assocEquiv B).app ((unitObj B), (unitObj B), (unitObj B))).left_triangle_hom H5

/-- **Transport (B), weak** (DAG node `lem_three_block_swaps_transport_top`): `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` for the top
swap of the necklace at `(dR, dS, dP; M, N, Q)`. The text of the quasistrict `stbs_transportB` (`…SwapsCompose.G1TransportB` l. 48-50)
over `[SymmetricMonoidalBicategoryWeak B]`.

**Source.** No document states it: Campbell–Ponto, proof of Proposition 6.11, Figure `fig:shadow_isomorphism_assoc`
(`iterated_traces.tex` line 1111, "all regions commute by the naturality of the monoidal symmetry map and the unit maps"); the lemma is
the agent's — the sorting S2-S4 of G2's CANONICAL_FORMS.md v3 §3 applied to the transport (B), with the modification axiom of `Θ` at
the slot `P` (G4's REVIEW.md §d) and the unit-level matching of §8 item 2 (G4 hand DG, 2026-11-13); the quasistrict proof is a cast
erasure and does not carry over (only its two `braidNat_natural_inv` uses do).

**Proof (the node's steps S1-S7, region by region; the region lemmas are PROVED, G4 hand TT 2026-11-14, the assembly is open).**

* **S1 (both sides as lists of cells).** The `≪⊗≫`-glued isos in `⊗≫`-hom form: `sigmaLower_hom` (`s1_hom`, `s2_hom`, `s4_hom`,
  `Θ_{R,P}` kept named), `omegaTop_hom` (`omegaTopOpen_hom`, `omegaTopOpenRest_hom`, `omegaTopClose_hom`, rightB's `omegaTopTail_hom`),
  `omegaBot_hom` (`omegaBotOpen_hom`, `omegaBotOpenRest_hom`, `omegaBotClose_hom`, rightB's `omegaBotTail_hom`, `evalTail_hom`,
  `omegaBotRebracketFront_hom`, `omegaBotRebracketBack_hom`), `stbs_swapTopIntrinsic_hom` (`unitSwapTopPre_hom`, `swapTopBlock_hom`,
  `unitSwapTopSuf_hom`; `Weak/ThreeBlockOpenings/OpeningHoms`, `Weak/ThreeBlockCanonical/SwapHoms`).
* **S2 (ii) + S4 at the box (the inner opening through the swap).** `boxOpening_transport` (`Weak/ThreeBlockCells/BraidNatTransport`) at
  `(c₁, x₁, c₂, x₂, θ) = (C'_P, Q ⊗ 1_P, C'_R, F ⊗ 1_R, innerOpen dR dS M N)`: the (s1)/(s2) cells `b_{(C'_R,C'_P)}⁻¹`, `b_{(F⊗1,Q⊗1)}⁻¹`
  followed by `omegaBotOpen`'s isolation of the box (`blockUnitMerge⁻¹`, `compTensorRightId`) and `innerOpen` equal `omegaTopOpen`'s
  isolation (`unitBlockMerge⁻¹`, `compTensorLeftId`), `innerOpen`, then `b_{(y, C'_P)}⁻¹` at the opened word `y` and `b_{(U, Q⊗1)}⁻¹`
  (`braidNat_natural_inv` through the cell at the composite box, TB's `braidNat_compTensorRightId_hom` / `braidNat_blockUnitMerge_hom`).
* **S2 (ii) (the cells at the opened and the closing words).** `braidNat_openWord_hom`: `b_{(y, C'_P)}` with `y = L•_I ⊙ (C'_S ⊗ C'_R) ⊙
  boxes ⊙ a• ⊙ (f ⊗ 1)` is the paste of `b_{(L•,U)}`, `b_{(C'_S⊗C'_R, C'_P)}`, `b_{(boxes,U)}`, `b_{(a•,U)}`, `b_{(f⊗1,U)}` with
  `omegaBotOpen`'s distribution tensorators (`tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp⁻¹` twice) in front and
  `omegaTopOpen`'s (`tensorIdCompLeft`, `compTensorLeftId`, `tensorLeftComp` twice) behind; `braidNat_closeWord_hom` likewise for
  `b_{(closeOpen's target, E'_R)}` with `omegaBotTail`'s / `omegaTopTail`'s tensorators.
* **S3-S4 at the box level.** `boxLevel_passBlock` (`Weak/ThreeBlockCells/BoxLevelTransport`) at `(p₃, p₄, p₅, q) = (boxes, a•, f ⊗ 1,
  Q ⊗ 1)`: `b_{(boxes,U)}⁻¹ ; b_{(a•,U)}⁻¹ ; b_{(f⊗1,U)}⁻¹ ; b_{(U,Q⊗1)}⁻¹` followed by `omegaBotOpenRest` (`blockInterchange⁻¹` twice,
  `blockUnitMerge`) equal `omegaTopOpenRest` (`blockInterchange` twice, `unitBlockMerge`) followed by `b_{(boxes,Q⊗1)}⁻¹` (the box-level
  factor of `(stbs_tgtNat (N⊗1) (M⊗1) (Q⊗1))⁻¹`), `b_{(a•,U)}⁻¹` (`swapTopBlock`'s `braidNat (assocInv …) 𝟙⁻¹`), `b_{(f⊗1,U)}⁻¹` (the
  junction's input): `braidNat_passUnitCells` twice, `braidNat_mergeUnitCells`, `whisker_exchange`.
* **S4 (the `Ρ`-word's cells).** `stbs_tgtNat_hom_counit`: `(stbs_tgtNat g h f).hom` is the cell of the core `a• ⊙ b_{Y⊗Z,X}` at `(g,h,f)`
  under the tail `a• ⊙ a`, the tail's cells being the counit's (`assocCounit_isModif`; `compNat_assocInvNat_assocNat_hom`); so at the three
  letter levels of `T^{top}_1` the tail's cells telescope between `unitSwapTopPre`'s `assocCounit⁻¹`, `swapTopBlock`'s `assocCounit` /
  `assocUnit` (`compNat_assocNat_assocInvNat_hom`) and `unitSwapTopSuf`'s `assocCounit`. The C-level factor `b_{(C'_S⊗C'_R, C'_P)}⁻¹` and
  `assocInvNat C'_S C'_R C'_P⁻¹` (`omegaBotRebracketFront`'s level-nesting cell) and the E-level factors `b_{(E'_P⊗E'_S, E'_R)}⁻¹`,
  `assocInvNat E'_P E'_S E'_R` match the cells of `(stbs_tgtNat C'_S C'_R C'_P)⁻¹`, `(stbs_tgtNat E'_P E'_S E'_R)⁻¹` one by one.
* **S5 (the strand level: `Θ` through the opening at the slot `P`).** `strandJunctionTop` (`Weak/ThreeBlockCanonical/StrandJunctionTop`)
  at `(X, X', Y, Y', W, f, eX, eY) = (R, R', P, P', (P ⊗ S') ⊗ S, blockClose dS P, dR.ev, dP.ev)`: `Θ_{R,P}` under the opened letter
  `(f ⊗ U) ⊗ U`, `strandShiftFirst P P' R R' W f` (the (w4) cell of `ω^{bot}_3`), the (s4) cell `b_{(E'_P,E'_R)}⁻¹`, `tensorIdCompRight`
  (`omegaBotTail`'s merge) equal `b_{(f⊗U,U)}` (cancelling the box level's `b_{(f⊗1,U)}⁻¹`), `strandShiftSecond R R' P P' W f` (the (w4) cell
  of `ω^{top}_1`), `tensorIdCompLeft` (`omegaTopTail`'s merge), `Θ_{R,W}` (the strand cell of `swapTopBlock`), `b_{((U⊗f)⊙E'_P, E'_R)}⁻¹` —
  the MODIFICATION AXIOM of `Θ` at `(𝟙, 𝟙, f, 𝟙)`, `cyclicShiftBraid_naturality_slotSecond`, with TB's `braidNat_tensorIdCompRight_hom` and one
  `whisker_exchange`.
* **S4 at the E level.** `braidNat_natural_inv (closeOpen dP dS).hom (𝟙 dR.ev)` carries `closeOpen` through `b_{((U⊗f)⊙E'_P, E'_R)}⁻¹`;
  `braidNat_closeWord_hom` splits the result; the three cells at the associators of `closeOpen` re-merge (TB's `braidNat_tensorRightComp_hom`
  twice) into `swapTopBlock`'s `braidNat rebr 𝟙⁻¹`; `b_{(L_I,U)}⁻¹`, `evalTail`'s `lunitUnitMerge`, the (s4) `braidUnitLunitIso` match
  `unitSwapTopSuf`.
* **S6 (the unit ends).** `braidUnitLunitInvIso⁻¹` (s1 / `unitSwapTopPre`), `b_{(L•_I,U)}⁻¹` (the opened word's first cell /
  `unitSwapTopPre`), `lunitInvUnitSplit` (`omegaBotRebracketFront` / `unitSwapTopPre`) and the suffix cells match cell by cell.
* **S7 (assembly — cut at the openings, as TB's (A)).** `ω^{top}_1 = omegaTopOpen ≪≫ omegaTopClose`, `ω^{bot}_3 = omegaBotOpen ≪≫
  omegaBotClose ≪≫ omegaBotRebracketFront ≪≫ omegaBotRebracketBack`; the claim is the OPENING half `stbs_transportB_open_weak`
  (`σ^{top}_1 ; omegaBotOpen₃ = omegaTopOpen₁ ; σ^{open}_1`, PROVED: S2 (ii) + S3-S4 at the box, by G1 hand SU's first-slot
  `braidNat_two_open_five_first_inv` at TB's instance identities) followed by the CLOSING half `stbs_transportB_close_weak`
  (`σ^{open}_1 ; omegaBotClose₃ ; RebracketFront₃ ; RebracketBack₃ = omegaTopClose₁ ; T^{top}_1`: the levels' renesting, the strand junction S5,
  the E-level S4, the unit ends S6 — PROVED above from `TransportTopCore`'s `stbs_closeB_core`), composed by `Category.assoc`. ∎

**Estimate (node).** 5-8 hand-days (REVIEW.md §e.2 row (B)); expected to be cut into part modules for the 60 s rule (`lean.parts` at
landing): the sorting against `ω^{bot}_3` with its (w5) renesting, the sorting against `ω^{top}_1`, and the slot-`P` junction.

**State (stage 3, G4 hand TT2, 2026-11-14).** PROVED from the two halves, both proved (the closing half through the generic core
`stbs_closeB_core` of `TransportTopCore`); the module is sorry-free on the standard axioms. Nothing is weakened: the statement is the
quasistrict text over the weak class. -/
theorem stbs_transportB_weak :
    (sigmaTop dR dS dP M N Q).hom ≫ (omegaBot dP dR dS Q M N).hom =
      (omegaTop dR dS dP M N Q).hom ≫ (stbs_swapTopIntrinsic dR dS dP M N Q).hom := by
  simp only [omegaTop, omegaBot, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, stbs_transportB_open_weak, Category.assoc, stbs_transportB_close_weak]

end Cattrace.ShadowDatum
