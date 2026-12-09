import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportBotCore

/-!
# Transport (A) of the bottom swap, over a fully weak symmetric monoidal bicategory

DAG node `lem_three_block_swaps_transport_bot` (G4; one of the four proof parts of the lower swaps-compose twin
`lem_shadow_three_block_swaps_compose_lower_weak`, its steps S1-S4 for the bottom swaps; design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 §3 second table, §8 item 3, §14; G4's review
`lean/.sandbox/G4/residue_design_review/REVIEW.md` §b, §d, §e). The text of the landed quasistrict `stbs_transportA`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportA` l. 127-129) read over a symmetric monoidal bicategory
`B` in the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10 as the paper recalls them (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`coord/changes/weak_classes.md`; the human's decision of 2026-11-11, `SETUP.md`), every constraint a GENUINE cell. The quasistrict
proof (G1UpperA, G1LowerA, G1TransportA: 1174 lines, a cast erasure under the local `MonoidalBicategory.strict` / `isGrayMonoid`
instances) is NOT generalized (`SETUP.md` direction 3; the maintainer's ruling of 2026-11-12); this lemma is stated anew with the
weak proof of its node in the docstring of the theorem. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`fig:shadow_isomorphism_assoc`), `literature/iterated_traces-src/iterated_traces.tex` line 1111 ("all regions in these diagrams
commute by the naturality of the monoidal symmetry map and the unit maps") — the agent's lemma: the transport of the bottom swap
`σ^{bot}` through the partial openings `ω`.

## Setting (`ShadowThreeBlockNecklace`, `ShadowThreeBlockOpening`, `CompatCells`)

Lower data `dR, dS, dP : ShadowDatum .lower R, S, P` (duals `R', S', P'`, coevaluations `C'_R = dR.coev : I → R ⊗ R'`, evaluations
`E'_R = dR.ev : R' ⊗ R → I`, triangle 1-cells `T_R = dR.T`; `def_shadow_functor_either_side` with `s = lower`), 1-cells `M : R ⟶ S`,
`N : S ⟶ P`, `Q : P ⟶ R`; `G := N ⊙ (T_P ⊙ Q) : S → R` the box of the `S`-block with the `P`-pair closed inside it. The cells of
`def_shadow_three_block_necklace_lower`: `Φ_3^{[1]} = necklaceThree dR dS dP M N Q`, `Φ_3^{[2]} = necklaceThree dS dP dR N Q M`
(blocks `P, S, R` resp. `R, P, S` from bottom to top, all three pairs open), the passenger forms `Ψ^{bot}_1 = passengerBot dR dS dP M N Q
= Φ_{R,S}(M, G)` and `Ψ^{top}_2 = passengerTop dS dP dR N Q M = Φ_{S,R}(G, M)`, the bottom swap `σ^{bot}_1 = sigmaBot dR dS dP M N Q =
sigmaLower dR dS M G : Ψ^{bot}_1 ≅ Ψ^{top}_2` ((s1) the unit cell `braidUnitLunitInvIso` at the prefix and the cell of `b` at the
coevaluations `(C'_R, C'_S)`, (s2) the cell of `b` at the boxes `(M ⊗ 1_R, G ⊗ 1_S)`, (s3) `Θ_{R,S} = cyclicShiftBraid R R' S S'` of
`lem_cyclic_shift_braiding_compat`, (s4) the cell of `b` at the evaluations and the unit cell `braidUnitLunitIso` at the suffix), the
partial openings `ω^{bot}_1 = omegaBot dR dS dP M N Q : Ψ^{bot}_1 ≅ Φ_3^{[1]}` (`omegaBotOpen ≪≫ omegaBotClose ≪≫ omegaBotRebracketFront
≪≫ omegaBotRebracketBack`: the cells (w1)-(w5) opening the `P`-pair out of `G`, with `innerOpen`, `closeOpen`, `strandShiftFirst R R' S S' V φ_P`
of `ShadowThreeBlockOpeningCells`, `V = (R ⊗ P') ⊗ P`, `φ_P = dP.blockClose R : V → R`) and `ω^{top}_2 = omegaTop dS dP dR N Q M :
Ψ^{top}_2 ≅ Φ_3^{[2]}` (`omegaTopOpen ≪≫ omegaTopClose`, with `strandShiftSecond S S' R R' V φ_P`). The intrinsic bottom swap of
`def_three_block_compat_cells` (moved verbatim from `G1Intrinsic`): `T^{bot}_1 = stbs_swapBotIntrinsic dR dS dP M N Q : Φ_3^{[1]} ≅ Φ_3^{[2]}
= unitSwapBotPre ; (stbs_botNat C'_P C'_S C'_R)⁻¹ ; (stbs_botNat (Q ⊗ 1_P) (N ⊗ 1_S) (M ⊗ 1_R))⁻¹ ; swapBotBlock R R' P P' S S' ;
(stbs_botNat E'_R E'_P E'_S)⁻¹ ; unitSwapBotSuf` — the prefix unit cell, the INVERTED naturality cells of the bottom word
`stbs_botWord X Y Z = b_{Z,X⊗Y} ⊙ a_{X,Y,Z}` at the coevaluations, the boxes and the evaluations, the strand cell `swapBotBlock`
(`Θ_{R,S}` at the compound block conjugated by the rebracketings and `cyclicShiftThreeFirstIso`), the suffix unit cell, each whiskered
into its place and glued by the `⊙`-coherence cells of `≪⊗≫`.

## The claim

`σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1` as 2-cells `Ψ^{bot}_1 ⇒ Φ_3^{[2]}` of `B(I, I)` (`stbs_transportA_weak`): the bottom
swap of the passenger form (the top block `R` carried below the `S`-block whose box `G` holds the closed `P`-pair), followed by the
opening of the `P`-pair in `Φ_3^{[2]}`, equals the opening of the `P`-pair in `Ψ^{bot}_1` followed by the intrinsic swap on the fully
opened necklace. The twin uses the instances `(dR, dS, dP; M, N, Q)` (`j = 1`) and `(dS, dP, dR; N, Q, M)` (`j = 2`): nothing depends
on `j`, one theorem serves both. Where the weak content is: the ≈17 atoms per side (the pseudonaturality cells of `b` at the letters,
the interchangers) are moved through the ≈50 (`ω^{top}`) and ≈90 (`ω^{bot}`) GENUINE opening cells by the sorting S2-S4 of
CANONICAL_FORMS §3, and the one place where `Θ` must pass an opening cell that changes its slot `R` by the 1-cell `φ_P` is the
MODIFICATION AXIOM of `Θ` at the one-slot letter `(φ_P, 𝟙, 𝟙, 𝟙)` — `lem_cyclic_shift_braid_naturality`'s corollary
`cyclicShiftBraid_naturality_slotFirst` (G1 hand S15; module `Weak/CyclicShiftBraidNaturality`, not yet landed, so not imported here:
its import line is added when it lands, `stages/2-statements.md` §3.7).

## Edge checks

Both sides are composites of invertible cells between the fixed 1-cells `Ψ^{bot}_1` and `Φ_3^{[2]}`, so the equation is well-typed with
no cast (the four isos are the landed definitions re-bound; checked by the compile); for the degenerate data `dR = dS = dP`, `M = N = Q`
the two instances coincide and the claim is the same equation; the claim is not an identity of definitions (`σ^{bot}_1` contains
`Θ_{R,S}` at the two-block shift, `T^{bot}_1` contains `swapBotBlock` at the three-block shift); the quasistrict `stbs_transportA` has the
same text over `[SymmetricMonoidalBicategory B]` (rule 5 keys by binders: two statements); natural in `M, N, Q`.

Conventions: composition diagrammatic (`f ≫ g` is `f ⊙ g`, `α ≫ β` is "`α` then `β`"); `α_`, `λ_`, `ρ_` the coherence isomorphisms of `B`
for `⊙`; `a = assoc`, `a• = assocInv`, `b = braid`, `L• = lunitInv`, `L = lunit`; `χ`, `ι` the tensorator and unit constraint of `⊗`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ## The swap at the opened passenger words: the two halves of the transport

The proof is cut where the openings are cut: `ω^{top}_2 = omegaTopOpen ≪≫ omegaTopClose` and `ω^{bot}_1 = omegaBotOpen ≪≫ omegaBotClose ≪≫
omegaBotRebracketFront ≪≫ omegaBotRebracketBack`. Between the two "open" halves sits the SWAP AT THE OPENED WORDS `sigmaOpenBot`:
`σ_{R,S}(M, G)` with its (s1)/(s2) braiding cells at the compound letters `(C'_R ⊙ (M ⊗ 1_R'), C'_S ⊙ (G ⊗ 1_S'))` replaced by the
pseudonaturality cells of `b` at the FIVE letters of the opened word — `(U_I, L•_I)`, `(C'_R, C'_P ⊗ C'_S)`, `(M ⊗ 1_R', (Q ⊗ 1_P') ⊗ (N ⊗ 1_S'))`,
`(U_{S⊗R'}, a•_{R⊗P',P,S'})`, `(U_{S⊗R'}, φ_P ⊗ 1_S')` — and the unchanged (s3) `Θ_{R,S}` and (s4). The transport is then the two halves
`stbs_transportA_open_weak` (S2-S4 for the opening cells: the braiding crosses the inner opening) and `stbs_transportA_close_weak` (S4-S7 for the
closing cells: the strand level through Θ's modification axiom, the levels' renesting, the unit ends), composed in `stbs_transportA_weak`. -/

section OpenedSwap

variable (B)

/-- The prefix of the opened swap, `L•_I ⊙ (L•_I ⊗ U_I) ≅ L•_I ⊙ (U_I ⊗ L•_I) ⊙ b_{I,I⊗I}`: the (s1) unit cell `braidUnitLunitInvIso⁻¹` of
`lem_braiding_unit` inserts `b_{I,I}` after `L•_I`, and the pseudonaturality cell of `b` at `(U_I, L•_I)` carries it past `L•_I ⊗ U_I`
(the first two cells of `unitSwapBotPre` read from the other end; `CompatCells`). -/
def sigmaOpenBotPre :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso braidUnitLunitInvIso.symm (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (braidNat (𝟙 (unitObj B)) (lunitInv (unitObj B))).symm ≪⊗≫
    Iso.refl _

variable {B}

/-- **The swap at the opened passenger words** `σ^{open}_1 : Ω^{bot}_open ≅ Ω^{top}_open`, between the target of `omegaBotOpen dR dS dP M N Q`
(the left-nested opened word of `Ψ^{bot}_1`, the closing word `φ_P ⊗ 1_S'` of the `P`-pair before `P_{R,S}`) and the target of
`omegaTopOpen dS dP dR N Q M` (the right-nested opened word of `Ψ^{top}_2`, `φ_P ⊗ 1_S'` in the second slot before `P_{S,R}`), `φ_P = blockClose dP R`:
`sigmaOpenBotPre` at the prefix, then the pseudonaturality cells of `b` (inverted, as (s1)/(s2) of `sigmaLower`) at the four letters
`(C'_R, C'_P ⊗ C'_S)`, `(M ⊗ 1_R', (Q ⊗ 1_P') ⊗ (N ⊗ 1_S'))`, `(U_{S⊗R'}, a•_{R⊗P',P,S'})`, `(U_{S⊗R'}, φ_P ⊗ 1_S')`, then (s3) `Θ_{R,S} =
cyclicShiftBraid R R' S S'` and (s4) `s4 dR dS`, each whiskered into its place and glued by `≪⊗≫`. It is `σ^{bot}_1 = sigmaLower dR dS M G` with the
(s1)/(s2) cells at the compound letters `(C'_R ⊙ (M ⊗ 1), C'_S ⊙ (G ⊗ 1))` decomposed along the opened word (S2 of the node). -/
def sigmaOpenBot :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫
        ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual)) ≫
        cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the prefix: `b_{I,I⊗I}` created
    whiskerRightIso (sigmaOpenBotPre B)
      (((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    -- the C-level: `b` at `(C'_R, C'_P ⊗ C'_S)`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)))
      (whiskerRightIso (braidNat dR.coev (dP.coev ⊗ₘ dS.coev)).symm
        ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the box level: `b` at `(M ⊗ 1_R', (Q ⊗ 1_P') ⊗ (N ⊗ 1_S'))`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)))
      (whiskerRightIso (braidNat (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))).symm
        ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the strand level, first letter: `b` at `(U_{S⊗R'}, a•_{R⊗P',P,S'})`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))))
      (whiskerRightIso (braidNat (𝟙 (S ⊗ dR.dual)) (assocInv (R ⊗ dP.dual) P dS.dual)).symm
        (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the strand level, second letter: `b` at `(U_{S⊗R'}, φ_P ⊗ 1_S')`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual))
      (whiskerRightIso (braidNat (𝟙 (S ⊗ dR.dual)) (blockClose dP R ⊗ₘ 𝟙 dS.dual)).symm
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- (s3): `Θ_{R,S}`
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual)))
      (whiskerRightIso (cyclicShiftBraid R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- (s4)
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual)
      (s4 dR dS) ≪⊗≫
    Iso.refl _

end OpenedSwap


/-! ### The opening cells at the instance: `omegaTopOpen` and `omegaBotOpen` are the generic `topOpenGen` / `botOpenGen` of
`Weak.ThreeBlockCells.BraidNatSlotComp` at `(f₁, f₂, g, k) = (C'_R, M ⊗ 1_R', C'_S, G ⊗ 1_S')`, `θ = innerOpen dS dP N Q`, whiskered into the
necklace under `L•_I` and over the tail `P ⊙ (E' ⊗ E') ⊙ L_I`. -/

/-- `omegaTopOpen dS dP dR N Q M` is `topOpenGen` at the instance, whiskered under `L•_I` and over `P_{S,R} ⊙ (E'_S ⊗ E'_R) ⊙ L_I`
(the ten cells are the same; `⊗≫` glues). -/
theorem omegaTopOpen_hom_topOpenGen :
    (omegaTopOpen dS dP dR N Q M).hom =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((topOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopOpen, omegaTopOpenRest, topOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotOpen dR dS dP M N Q` is `botOpenGen` at the instance, whiskered under `L•_I` and over `P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`. -/
theorem omegaBotOpen_hom_botOpenGen :
    (omegaBotOpen dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((botOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotOpen, omegaBotOpenRest, botOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

set_option maxHeartbeats 1600000 in
/-- **Transport (A), the opening half**: `σ^{bot}_1 ; omegaTopOpen₂ = omegaBotOpen₁ ; σ^{open}_1` — the swap commutes with the inner opening of
the `P`-pair (steps S2-S4 of `lem_three_block_swaps_transport_bot` for the cells (w1)-(w3) of both openings). Source: the node's (the agent's
lemma on Figure `fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111); design CANONICAL_FORMS.md v3.4 §3.

**Proof.** (1) The (s1)/(s2) cells of `σ^{bot}_1` — `b_{(C'_R, C'_S)}⁻¹` and `b_{(M ⊗ 1, G ⊗ 1)}⁻¹` — paste, through the tensorators
`χ_{(C'_R,C'_S),(M⊗1,G⊗1)}` (`(tensorFun B).mapComp`), to the cell `b_{(u_R, u_S)}⁻¹` at the compound letters `u_R = C'_R ⊙ (M ⊗ 1_R')`,
`u_S = C'_S ⊙ (G ⊗ 1_S')` (`braidNat_comp`, `lem_slot_removal_steps`, read backwards). (2) The cells of `omegaTopOpen₂` that act before the braiding —
`unitBlockMerge⁻¹`, `compTensorLeftId` — are exactly those tensorators regrouping `(C'_R ⊗ C'_S) ⊙ ((M ⊗ 1) ⊗ (G ⊗ 1))` as `C'_R ⊗ u_S` with the
passive block `M ⊗ 1` after it; `innerOpen dS dP N Q` acts in the second slot and crosses the braiding by `braidNat_natural_inv (𝟙 u_R) (innerOpen …).hom`
(`lem_braiding_naturality_2cell_natural`), landing as `innerOpen` in the FIRST slot of `(−) ⊗ C'_R` before the braiding — the cells
`blockUnitMerge⁻¹`, `compTensorRightId`, `map₂ (innerOpen ×ₘ 𝟙)` of `omegaBotOpen₁`. (3) The cell `b_{(u_R, u_S^{open})}⁻¹` at the opened word
`u_S^{open} = L•_I ⊙ (C'_P ⊗ C'_S) ⊙ ((Q ⊗ 1) ⊗ (N ⊗ 1)) ⊙ a• ⊙ (φ_P ⊗ 1)` decomposes by `braidNat_comp` along its factors, with `u_R` padded by unit
1-cells (`braidNat_natural` at the unitors `λ_`, `ρ_` of `⊙`, which the tensorator cells `tensorIdCompLeft`, `compTensorLeftId`, `tensorLeftComp` of
`omegaTopOpen₂` and `tensorIdCompRight`, `compTensorRightId`, `tensorRightComp` of `omegaBotOpen₁` carry), into the five letters' cells of
`sigmaOpenBot`; the interchangers `blockInterchange`, `unitBlockMerge` / `blockUnitMerge` moving the passive block `M ⊗ 1` are composites of the
same tensorators and pass by `braidNat_natural`. (4) `Θ_{R,S}` and (s4) act after the braiding, on `b ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`, disjoint from
every opening cell: `whisker_exchange`. The left side is then the right side cell for cell. ∎ Proved 2026-11-14 (G4 hand TB) from `braidNat_two_open_five_inv` of
`Weak.ThreeBlockCells.BraidNatSlotComp` (the generic form of (1)-(3) with the ten cells of the two openings matched brick by brick), the two
hom forms above and two `whisker_exchange`s for (4). -/
theorem stbs_transportA_open_weak :
    (sigmaBot dR dS dP M N Q).hom ≫ (omegaTopOpen dS dP dR N Q M).hom =
      (omegaBotOpen dR dS dP M N Q).hom ≫ (sigmaOpenBot dR dS dP M N Q).hom := by
  rw [omegaTopOpen_hom_topOpenGen, omegaBotOpen_hom_botOpenGen]
  calc (sigmaBot dR dS dP M N Q).hom ≫ (𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((topOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _)
      = braidUnitLunitInvIso.inv ▷ ((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((squarePaste (braidNat dR.coev dS.coev) (braidNat (M ⊗ₘ 𝟙 dR.dual) ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual))).inv ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual))) ◁ ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom) ≫ (topOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        simp only [sigmaBot, sigmaLower, s1, s2, squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
          Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
        bicategory
    _ = braidUnitLunitInvIso.inv ▷ ((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((squarePaste (braidNat dR.coev dS.coev) (braidNat (M ⊗ₘ 𝟙 dR.dual) ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual))).inv ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ ((topOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual))) ◁ ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (topOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)]
    _ = braidUnitLunitInvIso.inv ▷ ((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ (((squarePaste (braidNat dR.coev dS.coev) (braidNat (M ⊗ₘ 𝟙 dR.dual) ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual))).inv ≫ (topOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual))) ◁ ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = braidUnitLunitInvIso.inv ▷ ((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((braid (unitObj B) (unitObj B) ◁ (botOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ≫ (fiveLetterNat dR.coev (M ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual)).inv) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual))) ◁ ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)) ⊗≫ 𝟙 _ := by
        rw [braidNat_two_open_five_inv]
    _ = 𝟙 _ ⊗≫ ((braidUnitLunitInvIso.inv ▷ (((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ ((botOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) :
            lunitInv (unitObj B) ≫ (((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⟶ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((fiveLetterNat dR.coev (M ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual)).inv ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual))) ◁ ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ◁ ((botOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ braidUnitLunitInvIso.inv ▷ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) :
            lunitInv (unitObj B) ≫ (((dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⟶ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((fiveLetterNat dR.coev (M ⊗ₘ 𝟙 dR.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual)).inv ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ (blockClose dP R ⊗ₘ 𝟙 dS.dual))) ◁ ((α_ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (cyclicShift R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (cyclicShift S dS.dual R dR.dual) (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange braidUnitLunitInvIso.inv ((botOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))]
    _ = (𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((botOpenGen dR.coev (M ⊗ₘ 𝟙 dR.dual) dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (lunitInv (unitObj B)) (dP.coev ⊗ₘ dS.coev) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (innerOpen dS dP N Q)).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _) ≫ (sigmaOpenBot dR dS dP M N Q).hom := by
        simp only [sigmaOpenBot, sigmaOpenBotPre, fiveLetterNat, squarePaste, bicategoricalIsoComp, Iso.trans_hom,
          Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory


/-! ### The closing cells at the instance: the tails `omegaTopTail` / `omegaBotTail` are the strand shift followed by the generic
`topCloseGen` / `botCloseGen` of `Weak.ThreeBlockCells.BraidNatSlotComp` at `(f, g, k) = (E'_S, U_{R'} ⊗ φ_P, E'_R)`, `θ = closeOpen dR dP`
(`v₁ v₂ v₃ = ψ`, the associators of the closing, `v₄ = E'_R ⊗ E'_P`, `v₅ = L_I`), whiskered under the shifted cyclic shift; the bottom tail then
regroups the evaluations (`evalTail`). The E-level of the closing half is `braidNat_two_close_three_inv` at this instance. -/

/-- `omegaTopTail dS dP dR` is `strandShiftSecond S S' R R' V φ_P` followed by `topCloseGen` at the instance under `P_{S,R}^{(V)}`. -/
theorem omegaTopTail_hom_topCloseGen :
    (omegaTopTail dS dP dR).hom =
      𝟙 _ ⊗≫ (strandShiftSecond S dS.dual R dR.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B)) ⊗≫
        cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ ((topCloseGen dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)).hom ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [omegaTopTail, topCloseGen, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotTail dR dS dP` is `strandShiftFirst R R' S S' V φ_P` followed by `botCloseGen` at the instance under `P_{R,S}^{(V)}`, then
`evalTail`. -/
theorem omegaBotTail_hom_botCloseGen :
    (omegaBotTail dR dS dP).hom =
      𝟙 _ ⊗≫ (strandShiftFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁ ((botCloseGen dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)).hom ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁ (((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom) ⊗≫ 𝟙 _ := by
  simp only [omegaBotTail, botCloseGen, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-! ### The intrinsic swap's cells as the letter cells (for the closing half, route (iii)-(iv)) -/

/-- `(stbs_botNat f g h)⁻¹` as its two cells (`compNat` unfolded): `a`'s naturality cell inverted under `b_{Z,X⊗Y}`, then `b`'s at `(h, f ⊗ g)`
inverted over `a` — the two halves that the closing half matches against `sigmaOpenBot`'s letter cell and the travelling associator. -/
theorem stbs_botNat_inv_hom {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (stbs_botNat f g h).inv =
      (α_ (braid Z (X ⊗ Y)) (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫ braid Z (X ⊗ Y) ◁ (assocNat f g h).inv ≫
        (α_ (braid Z (X ⊗ Y)) ((f ⊗ₘ g) ⊗ₘ h) (assoc X' Y' Z')).inv ≫ (braidNat h (f ⊗ₘ g)).inv ▷ assoc X' Y' Z' ≫
        (α_ (h ⊗ₘ (f ⊗ₘ g)) (braid Z' (X' ⊗ Y')) (assoc X' Y' Z')).hom := by
  simp only [stbs_botNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]

/-- `unitSwapBotPre` is `sigmaOpenBotPre` (the (s1) unit cell and the letter cell `b_{(U_I, L•_I)}⁻¹`) preceded by the counit of `a` at `(I, I, I)`
and `lunitInvUnitSplit⁻¹`: the prefix of the closing half, route (iv). -/
theorem unitSwapBotPre_hom_sigmaOpenBotPre :
    (unitSwapBotPre B).hom =
      𝟙 _ ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁ (assocCounit (unitObj B) (unitObj B) (unitObj B)).inv ⊗≫
        lunitInvUnitSplit.inv ▷ assoc (unitObj B) (unitObj B) (unitObj B) ⊗≫
        (sigmaOpenBotPre B).hom ▷ assoc (unitObj B) (unitObj B) (unitObj B) ⊗≫ 𝟙 _ := by
  simp only [unitSwapBotPre, sigmaOpenBotPre, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `unitSwapBotSuf` as its three cells: `lunitUnitMerge⁻¹` (the cell `evalTail` creates), the letter cell `b_{(U_I, L_I)}⁻¹` (the third letter of
`threeLetterNat` at the instance) and the (s4) unit cell `braidUnitLunitIso`: the suffix of the closing half, route (i)/(iv). -/
theorem unitSwapBotSuf_hom :
    (unitSwapBotSuf B).hom =
      𝟙 _ ⊗≫ braid (unitObj B) (unitObj B ⊗ unitObj B) ◁ lunitUnitMerge.inv ⊗≫
        (braidNat (𝟙 (unitObj B)) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ◁ braidUnitLunitIso.hom ⊗≫ 𝟙 _ := by
  simp only [unitSwapBotSuf, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory


/-! ### The closing half: the two sides as the chains of their cells, and the generic core instantiated

The five factors `sigmaOpenBot`, `omegaTopClose`, `omegaBotClose`, `omegaBotRebracketFront ≫ omegaBotRebracketBack` (one chain: its
(w5) cells are `cyclicShiftThreeFirstIso` whiskered) and `stbs_swapBotIntrinsic` identified with the chains `closeA_*` of
`TransportBotCore` at the instance, by the simp-set-then-`bicategory` recipe and the hom forms above; then `stbs_closeA_core`. -/

/-- `sigmaOpenBot` as the chain `closeA_Lσ` of its cells (`s4` as its two). -/
private theorem stbs_closeA_sigmaOpen_hom :
    (sigmaOpenBot dR dS dP M N Q).hom =
      closeA_Lσ (sigmaOpenBotPre B) (braidNat dR.coev (dP.coev ⊗ₘ dS.coev)) (braidNat (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) (braidNat (𝟙 (S ⊗ dR.dual)) (assocInv (R ⊗ dP.dual) P dS.dual)) (braidNat (𝟙 (S ⊗ dR.dual)) (blockClose dP R ⊗ₘ 𝟙 dS.dual)) (cyclicShiftBraid R dR.dual S dS.dual) (braidNat dS.ev dR.ev) (braidUnitLunitIso (B := B)) := by
  unfold closeA_Lσ
  simp only [sigmaOpenBot, s4, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `omegaTopClose` as the chain `closeA_Lω` (`omegaTopTail_hom_topCloseGen`). -/
private theorem stbs_closeA_omegaTopClose_hom :
    (omegaTopClose dS dP dR N Q M).hom =
      closeA_Lω (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) (lunit (unitObj B)) (strandShiftSecond S dS.dual R dR.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)) (topCloseGen dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)) := by
  unfold closeA_Lω
  simp only [omegaTopClose, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [omegaTopTail_hom_topCloseGen]
  bicategory

/-- `omegaBotClose` as the chain `closeA_Rclose` (`omegaBotTail_hom_botCloseGen`, `evalTail` unfolded). -/
private theorem stbs_closeA_omegaBotClose_hom :
    (omegaBotClose dR dS dP M N Q).hom =
      closeA_Rclose (lunitInv (unitObj B)) (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (strandShiftFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)) (botCloseGen dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)) (lunitUnitMerge (B := B)) (assocNat dR.ev dP.ev dS.ev) := by
  unfold closeA_Rclose
  simp only [omegaBotClose, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [omegaBotTail_hom_botCloseGen]
  simp only [evalTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `omegaBotRebracketFront ≫ omegaBotRebracketBack` as the chain `closeA_Rfb`: the (w5) cells are
`cyclicShiftThreeFirstIso R R' P P' S S'` whiskered into the necklace (`Strands`; the same four cells in the same order). -/
private theorem stbs_closeA_rebracket_hom :
    (omegaBotRebracketFront dR dS dP M N Q).hom ≫ (omegaBotRebracketBack dR dS dP M N Q).hom =
      closeA_Rfb (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) (lunit (unitObj B)) (lunitInvUnitSplit (B := B)) (assocInvNat dP.coev dS.coev dR.coev) (assocInvNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual) := by
  unfold closeA_Rfb
  simp only [omegaBotRebracketFront, omegaBotRebracketBack, cyclicShiftThreeFirstIso, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `stbs_swapBotIntrinsic` as the chain `closeA_Rswap` (`stbs_botNat_inv_hom` three times, `swapBotBlock` unfolded with
`cyclicShiftThreeFirstIso⁻¹` kept whole, `unitSwapBotSuf_hom`). -/
private theorem stbs_closeA_swapBotIntrinsic_hom :
    (stbs_swapBotIntrinsic dR dS dP M N Q).hom =
      closeA_Rswap (unitSwapBotPre B) (assocNat dP.coev dS.coev dR.coev) (braidNat dR.coev (dP.coev ⊗ₘ dS.coev)) (assocNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (braidNat (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) (cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual) (assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (braidNat (𝟙 (S ⊗ dR.dual)) (assocInv (R ⊗ dP.dual) P dS.dual)) (cyclicShiftBraid ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) (braidNat (𝟙 (dS.dual ⊗ S)) (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P)) (assocNat dR.ev dP.ev dS.ev) (braidNat dS.ev (dR.ev ⊗ₘ dP.ev)) (lunitUnitMerge (B := B)) (braidNat (𝟙 (unitObj B)) (lunit (unitObj B))) (braidUnitLunitIso (B := B)) := by
  unfold closeA_Rswap
  simp only [stbs_swapBotIntrinsic, swapBotBlock, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [stbs_botNat_inv_hom, stbs_botNat_inv_hom, stbs_botNat_inv_hom, unitSwapBotSuf_hom]
  bicategory

/-- **Transport (A), the closing half**: `σ^{open}_1 ; omegaTopClose₂ = omegaBotClose₁ ; omegaBotRebracketFront₁ ; omegaBotRebracketBack₁ ; T^{bot}_1` —
the opened swap followed by the closing of the `P`-pair in `Φ_3^{[2]}` is the closing in `Φ_3^{[1]}` followed by the intrinsic swap (steps S4-S7 of
`lem_three_block_swaps_transport_bot`). Source: the node's (the agent's lemma on Figure `fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111);
design CANONICAL_FORMS.md v3.4 §3, §8 item 2; G4's REVIEW.md §d.

**Proof.** (1) STRAND LEVEL (S5). After `sigmaOpenBot` the letter `U_{S⊗R'} ⊗ (φ_P ⊗ 1_S')` stands before `b_{S⊗R',R⊗S'} ⊙ P_{R,S}` on which `Θ_{R,S}`
acts; `omegaTopClose₂` begins with `strandShiftSecond S S' R R' V φ_P` (`omegaTopTail`), `V = (R ⊗ P') ⊗ P`. The MODIFICATION AXIOM of `Θ` at the
one-slot letter `(φ_P, 𝟙, 𝟙, 𝟙)`, `cyclicShiftBraid_naturality_slotFirst R R' S S' V φ_P` (`lem_cyclic_shift_braid_naturality`, G1), rewrites
`(U ⊗ (φ_P ⊗ 1)) ◁ Θ_{R,S} ≫ [strandShiftSecond ⋯ ⋯ braidNat (𝟙 (S'⊗S)) (𝟙 R' ⊗ φ_P)]` as `[braidNat (𝟙 (S⊗R')) (φ_P ⊗ 1) ⋯ strandShiftFirst R R' S S' V φ_P] ≫
Θ_{V,S} ▷ ((𝟙 R' ⊗ φ_P) ⊗ 𝟙 (S'⊗S))`: the (s3) cell at the two-block shift becomes `Θ_{V,S} = cyclicShiftBraid V R' S S'` at the compound block, with
`strandShiftFirst` — the first cell of `omegaBotTail` — on the other side, and the braiding cell at `φ_P ⊗ 1` of `sigmaOpenBot` cancelled against the
one the axiom produces (`braidNat_comp`, `compNat_hom`). `swapBotBlock R R' P P' S S'` (`CompatCells`) is by definition `Θ_{V,S}` conjugated by
`cyclicShiftThreeFirstIso⁻¹`, the unit of `a`, `braidNat (𝟙 (S⊗R')) a•` (the strand-level first letter of `sigmaOpenBot`) and `braidNat (𝟙 (S'⊗S)) φ`
(`φ = a•_{R',R⊗P',P} ⊙ (a•_{R',R,P'} ⊗ U_P) ⊙ a_{R'⊗R,P',P}` the associators of `closeOpen dR dP`); the rebracketing cells `rebracketPre`, `braidNat ρ U_{R'}`,
`rebracketPostA/B` of `omegaBotRebracketFront/Back₁` and `cyclicShiftThreeFirstIso` identify the bottom route's shift words with `cyclicShiftThree`
(`def_three_block_strand_skeletons`, `Strands`). (2) E-LEVEL (S4). `closeOpen dR dP` acts in the second slot `E'_S ⊗ (−)` after (s4) on the left and in
the first slot `(−) ⊗ E'_S` before the closing on the right: `braidNat_natural_inv (𝟙 dS.ev) (closeOpen dR dP).hom`; the cell `b_{(E'_S, E'_R)}⁻¹` of (s4) at the
closed word `φ ⊙ (E'_R ⊗ E'_P) ⊙ L_I` decomposes (`braidNat_comp`) into `braidNat (𝟙 (S'⊗S)) φ` (into `swapBotBlock`), `b_{(E'_S, E'_R ⊗ E'_P)}` which with
`assocNat E'_R E'_P E'_S` of `evalTail` is `(stbs_botNat E'_R E'_P E'_S)⁻¹` (`compNat`), and `braidNat (𝟙 I) L_I` which with `braidUnitLunitIso` and
`lunitUnitMerge` is `unitSwapBotSuf` (S6); the tensorator cells `tensorIdCompLeft/Right`, `compTensorLeft/RightId`, `tensorLeft/RightComp₃` distributing
the closed word pass by `braidNat_natural`. (3) C- AND BOX LEVELS (S4). The cells `b_{(C'_R, C'_P ⊗ C'_S)}⁻¹`, `b_{(M ⊗ 1, (Q ⊗ 1) ⊗ (N ⊗ 1))}⁻¹` of
`sigmaOpenBot` with the renesting cells `assocInvNat⁻¹` at the coevaluations and the boxes of `omegaBotRebracketFront₁` are `(stbs_botNat C'_P C'_S C'_R)⁻¹`
and `(stbs_botNat (Q ⊗ 1) (N ⊗ 1) (M ⊗ 1))⁻¹` (`compNat (braidNat h (f ⊗ g)) (assocNat f g h)`, `assocInvNat = assocNat⁻¹` up to the unit of `a`); the
`a•`-rebracketing before the braiding (`rebracketPre`) and `assocUnit` complete the word `stbs_botWord = b_{Z,X⊗Y} ⊙ a`. (4) PREFIX (S6).
`sigmaOpenBotPre`, `lunitInvUnitSplit` of `omegaBotRebracketFront₁` and `assocCounit` assemble to `unitSwapBotPre` cell by cell (its definition).
(5) The cells at different levels commute (`whisker_exchange`); the result is `ω^{bot}_1`'s closing cells followed by the six factors of
`stbs_swapBotIntrinsic` in their order, up to the `⊙`-coherence of `≪⊗≫` (`bicategory`). ∎

**Lean route (G4 hand TB, 2026-11-14, after proving the opening half).** The same method as `stbs_transportA_open_weak`: hom forms by the
simp-set-then-`bicategory` recipe, generic bricks of `Weak.ThreeBlockCells.BraidNatSlotComp`, exchanges by `whisker_exchange` with the
composites ascribed. (i) E-LEVEL, DONE GENERICALLY: after `Θ` and `strandShiftSecond` the letter `U_{S'⊗S} ⊗ (U_{R'} ⊗ φ_P)` stands before `b₃ ⊙
(E'_R ⊗ E'_S)`; with (s4)'s `b_{(E'_S,E'_R)}⁻¹` (exchanged past `strandShiftSecond`) and the corollary's `braidNat (𝟙 (S'⊗S)) (𝟙 R' ⊗ φ_P)` this is
`(squarePaste (braidNat (𝟙 (S'⊗S)) (𝟙 R' ⊗ φ_P)) (braidNat E'_S E'_R)).inv`, and the closing cells of the two tails are `topCloseGen` /
`botCloseGen` at `(E'_S, U_{R'} ⊗ φ_P, E'_R; closeOpen dR dP)` (`omegaTopTail_hom_topCloseGen`, `omegaBotTail_hom_botCloseGen` below):
`braidNat_two_close_three_inv` turns them into `threeLetterNat.inv` = the cells `braidNat (𝟙 (S'⊗S)) ψ` of `swapBotBlock`, `braidNat E'_S
(E'_R ⊗ E'_P)` of `(stbs_botNat E'_R E'_P E'_S)⁻¹` (with `assocNat E'_R E'_P E'_S` of `evalTail`, `compNat_hom`) and `braidNat (𝟙 I) L_I` of
`unitSwapBotSuf` (with `lunitUnitMerge` of `evalTail` and `braidUnitLunitIso` of (s4)). (ii) STRAND LEVEL: `cyclicShiftBraid_naturality_slotFirst R R'
S S' V φ_P` (PROVED by G1, 14:54Z; `compNat_hom` unfolds its two pastings) after `(braidNat (𝟙 (S⊗R')) (φ_P ⊗ 1))⁻¹` of `sigmaOpenBot` is cancelled
against the corollary's; `swapBotBlock R R' P P' S S'` unfolds (`simp only [swapBotBlock, bicategoricalIsoComp, …]`) to `cyclicShiftThreeFirstIso⁻¹`,
`assocUnit⁻¹`, `(braidNat (𝟙 (S⊗R')) a•)⁻¹` (= `sigmaOpenBot`'s first strand cell), `Θ_{V,S}`, `(braidNat (𝟙 (S'⊗S)) ψ)⁻¹`; `strandShiftFirst` is the
first cell of `omegaBotTail`, and `rebracketPre`, `braidNat ρ U_{R'}` (`omegaBotRebracketFront`), `rebracketPostA/B` (`omegaBotRebracketBack`) with
`cyclicShiftThreeFirstIso` (`Strands`) are the bottom route's shift words against `cyclicShiftThree` — pure `a`/`a•`/`b`-coherence at the strand
skeleton, to be stated as one hom-form identity between the two routes' words. (iii) C- AND BOX LEVELS: two associator cells travel to the strand
level — `a•_{I,I,I}` of `lunitInvUnitSplit` (`omegaBotRebracketFront`) through `(assocInvNat C'_P C'_S C'_R)⁻¹`, `(assocInvNat (Q⊗1) (N⊗1) (M⊗1))⁻¹`
into `rebracketPre`'s source, and `a_{I,I,I}` of `unitSwapBotPre`'s `assocCounit⁻¹` through the `assocNat⁻¹` of `(stbs_botNat …)⁻¹` at the C- and box
levels (`compNat_hom`) into `swapBotBlock`'s `assocUnit⁻¹`, where they cancel; the `braidNat` halves of the two `stbs_botNat⁻¹` are
`sigmaOpenBot`'s C- and box-level cells; the a/a•-naturality cells are related by the mates of the adjoint equivalence `a ⊣ a•` (`assocUnit`,
`assocCounit`; G1's `assocInvNat_id_id_id_eq` for the unit letters). (iv) PREFIX: `sigmaOpenBotPre` against `lunitInvUnitSplit`, `assocCounit⁻¹`,
`lunitInvUnitSplit⁻¹` (`unitSwapBotPre`'s definition). (v) Assembly by two `whisker_exchange`s and `bicategory`, as in the opening half.
PROVED 2026-11-14 (G4 hand TB2) along (i)-(v), with (iii) done without the mate law: the pair `a ◁ (assocInvNat …)⁻¹ ; (assocNat …)⁻¹ ▷ a•` at
each level is `(compNat (assocNat …) (assocInvNat …))⁻¹`, which the unit's modification axiom `assocUnit_isModif` turns into "cancel `a ⊙ a•`
at the source triple by `η⁻¹`, re-create it at the target by `η`", so the three `η`'s telescope to `η_{I,I,I}⁻¹` at the prefix, where the right
triangle identity of `a ⊣ a•` closes (iv). The sorting is the generic core `stbs_closeA_core` of the companion module `TransportBotCore`
(a bare bicategory, the letters variables, the three identities as hypotheses), instantiated after identifying each of the five factors with
its chain of cells (`stbs_closeA_*_hom` below). Standard axioms. -/
theorem stbs_transportA_close_weak :
    (sigmaOpenBot dR dS dP M N Q).hom ≫ (omegaTopClose dS dP dR N Q M).hom =
      (omegaBotClose dR dS dP M N Q).hom ≫ (omegaBotRebracketFront dR dS dP M N Q).hom ≫
        (omegaBotRebracketBack dR dS dP M N Q).hom ≫ (stbs_swapBotIntrinsic dR dS dP M N Q).hom := by
  rw [stbs_closeA_sigmaOpen_hom, stbs_closeA_omegaTopClose_hom, stbs_closeA_omegaBotClose_hom,
    ← Category.assoc (omegaBotRebracketFront dR dS dP M N Q).hom, stbs_closeA_rebracket_hom,
    stbs_closeA_swapBotIntrinsic_hom]
  have H2 := braidNat_two_close_three_inv dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)
  simp only [threeLetterNat] at H2
  exact stbs_closeA_core (sigmaOpenBotPre B) (lunitInvUnitSplit (B := B)) (unitSwapBotPre B) (assocUnit (unitObj B) (unitObj B) (unitObj B)) (assocCounit (unitObj B) (unitObj B) (unitObj B)) (assocUnit (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)) (assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (braidNat dR.coev (dP.coev ⊗ₘ dS.coev)) (assocNat dP.coev dS.coev dR.coev) (assocInvNat dP.coev dS.coev dR.coev) (braidNat (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) (assocNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (assocInvNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (braidNat (𝟙 (S ⊗ dR.dual)) (assocInv (R ⊗ dP.dual) P dS.dual)) (braidNat (𝟙 (S ⊗ dR.dual)) (blockClose dP R ⊗ₘ 𝟙 dS.dual)) (cyclicShiftBraid R dR.dual S dS.dual) (cyclicShiftBraid ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) (braidNat dS.ev dR.ev) (braidUnitLunitIso (B := B)) (strandShiftSecond S dS.dual R dR.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)) (strandShiftFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)) (braidNat (𝟙 (dS.dual ⊗ S)) (𝟙 dR.dual ⊗ₘ blockClose dP R)) (topCloseGen dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)) (botCloseGen dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B)) (closeOpen dR dP)) (braidNat (𝟙 (dS.dual ⊗ S)) (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P)) (braidNat dS.ev (dR.ev ⊗ₘ dP.ev)) (braidNat (𝟙 (unitObj B)) (lunit (unitObj B))) (assocNat dR.ev dP.ev dS.ev) (lunitUnitMerge (B := B)) (cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual)
    (cyclicShiftBraid_naturality_slotFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)) H2
    (assocUnit_isModif dP.coev dS.coev dR.coev).eq
    (assocUnit_isModif (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).eq
    ((assocEquiv B).app (unitObj B, unitObj B, unitObj B)).right_triangle_hom
    (unitSwapBotPre_hom_sigmaOpenBotPre (B := B))

/-- **Transport (A), weak** (DAG node `lem_three_block_swaps_transport_bot`): `σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1` for the
bottom swap of the necklace at `(dR, dS, dP; M, N, Q)`; the instance at `(dS, dP, dR; N, Q, M)` is the case `j = 2`. The text of the
quasistrict `stbs_transportA` (`…SwapsCompose.G1TransportA` l. 127-129) over `[SymmetricMonoidalBicategoryWeak B]`.

**Source.** No document states it: Campbell–Ponto, proof of Proposition 6.11, Figure `fig:shadow_isomorphism_assoc`
(`iterated_traces.tex` line 1111, "all regions commute by the naturality of the monoidal symmetry map and the unit maps"); the lemma is
the agent's — the sorting S2-S4 of G2's CANONICAL_FORMS.md v3 §3 applied to the transport (A), with the modification axiom of `Θ` at
the slot `R` (G4's REVIEW.md §d) and the unit-level matching of §8 item 2 (G4 hand DG, 2026-11-13); the quasistrict proof is a cast
erasure and does not carry over (only its two `braidNat_natural_inv` uses do).

**Proof (the node's steps S1-S7).**

* **S1 (both sides as lists of cells).** Unfold the four isos to their landed definitions: `σ^{bot}_1 = sigmaLower dR dS M G` with
  `G = N ⊙ (T_P ⊙ Q)` — (s1) `braidUnitLunitInvIso` (`lem_braiding_unit`) at the prefix `L•_I ⊙ (U_I ⊗ L•_I)` and the cell of `b` at the
  coevaluations `(C'_R, C'_S)`, (s2) the cell of `b` at the boxes `(M ⊗ 1_R, G ⊗ 1_S)`, (s3) `Θ_{R,S} = cyclicShiftBraid R R' S S'` at the
  two-block shift `cyclicShift R R' S S'`, (s4) the cell of `b` at the evaluations `(E'_S, E'_R)` and `braidUnitLunitIso` at the suffix;
  `ω^{bot}_1 = omegaBotOpen ≪≫ omegaBotClose ≪≫ omegaBotRebracketFront ≪≫ omegaBotRebracketBack` (the (w1)-(w5) cells opening the
  `P`-pair out of `G`: `tensorRightComp⁻¹` splittings, the `L•`/`R`-naturality and interchange cells carrying `C'_P` to the front and
  `E'_P` to the back (`innerOpen dP dR Q M`-type and `closeOpen` cells), `unitBlockMerge` / `lunitInvUnitSplit` at the unit letters,
  `strandShiftFirst R R' S S' V φ_P` at the shift with `V = (R ⊗ P') ⊗ P`, `φ_P = dP.blockClose R`, the (w5) renesting cells
  `rebracketPre` / `chiSimp` / `cancelInner` / `rebracketPostA/B`); `ω^{top}_2 = omegaTopOpen ≪≫ omegaTopClose` (the same for the `P`-pair
  of `G` in `Ψ^{top}_2`, with `strandShiftSecond S S' R R' V φ_P` and `innerOpen dS dP N Q`, `closeOpen dR dP`); `T^{bot}_1` to its six
  factors. Both sides are lists of named cells between `Ψ^{bot}_1` and `Φ_3^{[2]}`, every cell genuine.
* **S2 (decomposition at the composite box).** The (s2) cell of `σ^{bot}_1` at the composite box `G ⊗ 1_S` (`G` a seven-fold composite
  `N ⊙ L• ⊙ (C'_P ⊗ U) ⊙ a ⊙ (U ⊗ E'_P) ⊙ R ⊙ Q`, `T_P` unfolded) is the pseudonaturality 2-cell of `b` at a composite 1-cell: by
  `braidNat_comp` (`lem_slot_removal_steps`, `SlotRemovalSteps`, weak-bound) iterated along the right-nested Word (`iterNat_eq`,
  `iterNat_comp`, `iterNat_comp_of_of` of `lem_strong_trans_naturality_composite`) it is the pasting of the cells of `b` at the seven
  factors tensored with `1_S`, with the tensorators relating `⊗` of a composite to the composite of `⊗`'s (`tensorLeft/Right_map₂_whisker*_weak`,
  `lunitInvNat_comp_hom` / `runitNat_comp_hom` at the unit factors, `blockInterchange_comp_right`, `assocNat_id_comp_id` of
  `lem_three_block_s2_cells`; `mathlib_pseudofunctor_associator`) and the associators of `⊙`, in any grouping. Conversely the (s1) cell at
  `(C'_R, C'_S)` with the cell of `b` at the factor `(C'_P ⊗ U_P) ⊗ 1`-type pastes, by `braidNat_comp` read backwards with `tensorLeftComp` /
  `tensorIdLeft` (`lem_tensor_interchange_unit_strand_assoc`), to the cell at the compound coevaluation once S4 has placed `C'_P` beside
  `C'_S` and `C'_R`; likewise (s4) with the cell at `(U ⊗ E'_P)`-type to the cell at the compound evaluation. After S2 every cell of `σ`
  acts at a single generating letter or at a constraint 1-cell.
* **S3 (interchange: sorting into levels).** Two cells acting on disjoint blocks of the necklace word commute (`whisker_exchange`,
  `mathlib_whisker_exchange`). The cells of both sides are sorted into the canonical order of levels (unit prefix; C-level; box level;
  strand level; E-level; unit suffix): on the left the cells of `ω^{top}_2` acting on the `P`-letters commute past the cells of `σ^{bot}_1`
  at the `R`- and `S`-letters; on the right the cells of `ω^{bot}_1` past the factors of `T^{bot}_1` at other letters. Invariant: the multiset
  of cells at generating letters is unchanged; only named coherence cells of the Defs modules are created or absorbed.
* **S4 (naturality of the moving cells in 2-cells).** A moving cell commutes with a 2-cell applied to a factor of the 1-cell it
  transports: `braidNat_natural` / `braidNat_natural_inv` (`lem_braiding_naturality_2cell_natural`, `BraidingNaturality`; the landed proof's
  `braidNat_natural_inv (𝟙 dR.coev) (innerOpen dS dP N Q).hom` and `braidNat_natural_inv (𝟙 dS.ev) (closeOpen dR dP).hom` carry over as they
  stand), `StrongTrans.naturality_naturality` / `iterNat_naturality` for `L•, R, a, a•` (`mathlib_pseudonatural_transformation`,
  `lem_strong_trans_naturality_composite`), `lem_tensorator_natural` and `unitBlockMerge_natural*` / `blockUnitMerge_natural*` /
  `blockInterchange_natural_left/right` (`lem_tensorator_cells_natural`, `TensoratorCellsNatural`) for `χ` and `ι`,
  `mathlib_associator_unitor_naturality` for the `⊙`-coherence cells. Hence the (w)-cells, which move `C'_P` and `E'_P` out of `G` to the
  C- and E-levels and reassemble the three-block shift, pass through the cells of `b` of `σ^{bot}_1` at the `R`- and `S`-letters: the cell of
  `b` at the compound coevaluation becomes at the C-level the pseudonaturality cell of the word `b_{Z,X⊗Y} ⊙ a = stbs_botWord` at the letter
  `(C'_P, C'_S, C'_R)`, i.e. `(stbs_botNat C'_P C'_S C'_R)⁻¹` by `compNat` (`lem_strong_trans_naturality_composite` (1)); at the box level
  `(stbs_botNat (Q ⊗ 1_P) (N ⊗ 1_S) (M ⊗ 1_R))⁻¹`; at the E-level `(stbs_botNat E'_R E'_P E'_S)⁻¹` — the three level factors of `T^{bot}_1` in
  `G1Intrinsic`'s letter orders and inverted direction (REVIEW A2). The unit-constraint bookkeeping between `𝟙 (X ⊗ Y)` and `𝟙 X ⊗ 𝟙 Y`
  (`tensorIdLeft` / `tensorIdRight`, `braid_natural_id_fst` / `braid_natural_id_snd`), free quasistrictly, is written.
* **S5 (the strand level: `Θ` through the opening — the modification axiom of `Θ` at the slot `R`).** After S4 the strand-level cells of
  the left side are `Θ_{R,S}` (the (s3) cell at `cyclicShift R R' S S'`, whose `R`-slot still carries the closed `P`-pair) followed by the
  opening cells that change that slot by `φ_P : V → R`: `strandShiftFirst R R' S S' V φ_P` (on `cyclicShift R R' S S'`) and
  `strandShiftSecond S S' R R' V φ_P` (on `cyclicShift S S' R R'`), with `braidNat` at an identity slot and the `a`-rebracketings. Commuting `Θ`
  past them is the MODIFICATION AXIOM of `Θ` in the slot of the FIRST block's 0-cell at the one-slot letter `(φ_P, 𝟙, 𝟙, 𝟙)`:
  `cyclicShiftBraid_naturality_slotFirst (X X' Y Y' Z : B) (f : Z ⟶ X)` of `lem_cyclic_shift_braid_naturality` at
  `(R, R', S, S', V, φ_P)`: `(𝟙 (S ⊗ R') ⊗ (φ_P ⊗ 𝟙 S')) ◁ Θ_{R,S} ≫ [strandShiftSecond S S' R R' V φ_P pasted with braidNat (𝟙 (S' ⊗ S)) (𝟙 R' ⊗ φ_P)]
  = [braidNat (𝟙 (S ⊗ R')) (φ_P ⊗ 𝟙 S') pasted with strandShiftFirst R R' S S' V φ_P] ≫ Θ_{V,S} ▷ ((𝟙 R' ⊗ φ_P) ⊗ 𝟙 (S' ⊗ S))`, where
  `Θ_{V,S} = cyclicShiftBraid V R' S S'` is `Θ` at the compound block. (Quasistrictly this was free: `stbs_lowA_ctx` and `stbs_upA_junction`
  from `isCast_cyclicShiftBraid` and `isCast_strandShiftSecond`.) The result, `Θ_{V,S}` between the three-block words with the rebracketings
  `a•_{R⊗P',P,S'} ⊗ 𝟙`, `assoc`/`assocInv` at the compound and `cyclicShiftThreeFirstIso R R' P P' S S'` (`def_three_block_strand_skeletons`),
  is `swapBotBlock R R' P P' S S'` by its definition (`CompatCells`): `Θ` at the compound block conjugated by `braidNat` at the
  rebracketings. The quasistrict braid slide `stbs_slide` has no weak counterpart and is not needed.
* **S6 (the unit ends).** At the prefix the (s1) unit cell `braidUnitLunitInvIso` (`L•_I ⊙ b_{I,I} ≅ L•_I`), `braidNat` at `(L•_I, U_I)`,
  the opening's `lunitInvUnitSplit` and `assocCounit` assemble, with `lem_unit_equivalences_agree` where the unitors of `⊗` at `I` meet, to
  `unitSwapBotPre`; at the suffix `braidUnitLunitIso`, `lunitUnitMerge` and `assocCounit` assemble to `unitSwapBotSuf` (CANONICAL_FORMS §8
  item 2, matched cell by cell).
* **S7 (assembly).** After S2-S6 the left side `σ^{bot}_1 ; ω^{top}_2` is the list: the cells of `ω^{bot}_1` (sorted to their levels),
  then `unitSwapBotPre`, `(stbs_botNat C'_P C'_S C'_R)⁻¹`, `(stbs_botNat (Q ⊗ 1_P) (N ⊗ 1_S) (M ⊗ 1_R))⁻¹`, `swapBotBlock R R' P P' S S'`,
  `(stbs_botNat E'_R E'_P E'_S)⁻¹`, `unitSwapBotSuf`, each whiskered into its place — which is `ω^{bot}_1 ; T^{bot}_1` by the definition of
  `stbs_swapBotIntrinsic`, up to the `⊙`-coherence cells of `≪⊗≫` (`mathlib_bicategory_coherence`, the `bicategory` tactic). ∎

**Estimate (node).** 5-8 hand-days (REVIEW.md §e.2 row (A)); expected to be cut into part modules for the 60 s rule (`lean.parts` at
landing): the sorting of each side against `ω^{bot}` (≈90 cells) and `ω^{top}` (≈50 cells) and the slot-`R` junction are the cut points.

**Why `sorry` here (stage 2).** This module states the node; the proof is stage-3 work by S1-S7 above, route-independent (sorting,
naturality, the modification axiom of `Θ`), waiting on the landing of `lem_cyclic_shift_braid_naturality` (its corollary
`cyclicShiftBraid_naturality_slotFirst`). Nothing is weakened: the statement is the quasistrict text over the weak class. -/
theorem stbs_transportA_weak :
    (sigmaBot dR dS dP M N Q).hom ≫ (omegaTop dS dP dR N Q M).hom =
      (omegaBot dR dS dP M N Q).hom ≫ (stbs_swapBotIntrinsic dR dS dP M N Q).hom := by
  simp only [omegaTop, omegaBot, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, stbs_transportA_open_weak, Category.assoc, stbs_transportA_close_weak]

end Cattrace.ShadowDatum
