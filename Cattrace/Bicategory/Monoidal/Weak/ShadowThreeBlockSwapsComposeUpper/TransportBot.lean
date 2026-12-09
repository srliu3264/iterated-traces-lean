import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Upper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorBraidNaturality
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatCloseFirst
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportBotCore

/-!
# Transport (A°) of the mirrored bottom swap through the partial openings — WEAK

DAG node `lem_three_block_swaps_transport_bot_upper` (G1, S15; the upper counterpart of the lower row (A) of
COMPAT_WEAK_PARTS.md §4, G4's `lem_three_block_swaps_transport_bot`; CANONICAL_FORMS v3.1 FINAL §3, §11,
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`): steps S2°-S4° of the upper swaps-compose twin
`lem_shadow_three_block_swaps_compose_upper_weak` for the two bottom swaps. Source: Campbell–Ponto, proof of Proposition 6.11,
Figure 6.14 (`fig:shadow_isomorphism_assoc`), `literature/iterated_traces-src/iterated_traces.tex` line 1111 ("all regions
commute by the naturality of the monoidal symmetry map and the unit maps") — the agent's lemma; the paper draws no cells.

The statement is the text of the landed quasistrict `stbsm_transportBot`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1TransportBotMirror` l. 363-365) word for word, with the
suffix `_weak`, over a symmetric monoidal bicategory `B` in the FULLY WEAK sense (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`def_symmetric_monoidal_bicategory_weak`, `coord/changes/weak_classes.md`), every constraint a genuine cell. Its four cells live
in landed modules bound over the weak class: `sigmaBotMirror` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper`,
`def_shadow_three_block_necklace_upper`), `omegaTopMirror`, `omegaBotMirror`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper`), `stbsm_swapBotIntrinsic`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells`, `def_three_block_compat_cells`); the consequence is
stated in `sigmaThreeBotMirror` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Upper`,
`def_three_block_canonical_forms_upper`), and the junction of the proof is the one-slot corollary
`cyclicShiftMirrorBraid_naturality_slotFirst` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorBraidNaturality`,
`lem_cyclic_shift_mirror_braid_naturality`).

## Setting and claim

Upper one-sided dualizability data `dR, dS, dP : ShadowDatum .upper R, S, P` (duals `R', S', P' = d_.dual`, coevaluations
`C'_R = dR.coev : I → R' ⊗ R`, evaluations `E'_R = dR.ev : R ⊗ R' → I`, `def_shadow_functor_either_side` with `s = upper`) and
1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R` (the data of `def_shadow_three_block_necklace_upper`). CLAIM (A°):

  `σ°^{bot}_1 ; ω°^{top}_2 = ω°^{bot}_1 ; T°^{bot}_1`

as 2-cells of `B(I, I)` from the two-block form `Ψ°^{bot}_1 = passengerBotMirror dR dS dP M N Q` to the fully opened mirrored
necklace `Φ°_3^{[2]} = necklaceThreeMirror dS dP dR N Q M`; in the Lean words, `(sigmaBotMirror dR dS dP M N Q).hom ≫
(omegaTopMirror dS dP dR N Q M).hom = (omegaBotMirror dR dS dP M N Q).hom ≫ (stbsm_swapBotIntrinsic dR dS dP M N Q).hom`. Here
`σ°^{bot}_1 = sigmaBotMirror dR dS dP M N Q = sigmaMirror dR dS M (N ≫ (dP.T ≫ Q))` is the mirrored two-block swap `σ°` of
`def_shadow_rearrangement_either_side_upper` (cells (s1°)-(s4°), with `Θ^{mir}` of `lem_cyclic_shift_braiding_compat_mirror` in
(s3°)) on the two-block form whose one box carries the third pair closed inside it; `ω°^{top}_2 = omegaTopMirror dS dP dR N Q M`
and `ω°^{bot}_1 = omegaBotMirror dR dS dP M N Q` are the partial openings (w1°)-(w5°) of `def_shadow_three_block_necklace_upper`;
`T°^{bot}_1 = stbsm_swapBotIntrinsic dR dS dP M N Q` is the INTRINSIC mirrored bottom swap on `Φ°_3`: the prefix unit cell
`unitSwapBotPreMirror`, the naturality cells `stbsm_botNat` of the one-block word `stbsm_botWord X Y Z = b_{Y⊗Z,X} ⊙ a•_{X,Y,Z}`
at the three levels — the coevaluations `(C'_R, C'_S, C'_P)`, the boxes `(1_{R'} ⊗ M, 1_{S'} ⊗ N, 1_{P'} ⊗ Q)`, the evaluations
`(E'_S, E'_P, E'_R)` — each INVERTED, the strand cell `swapBotBlockMirror R R' P P' S S'` (`Θ^{mir}` at the compound block,
conjugated by `braidNat` at the rebracketings and by `cyclicShiftThreeMirrorFirstIso`), and the suffix unit cell
`unitSwapBotSufMirror`. CONSEQUENCE (the form the twin uses): `Σ°^{bot}_1 := (ω°^{bot}_1)⁻¹ ; σ°^{bot}_1 ; ω°^{top}_2 = T°^{bot}_1`,
i.e. `(sigmaThreeBotMirror dR dS dP M N Q).hom = (stbsm_swapBotIntrinsic dR dS dP M N Q).hom`. The twin uses TWO INSTANCES:
`(dR, dS, dP; M, N, Q)` for `Σ°^{bot}_1` and `(dS, dP, dR; N, Q, M)` for `Σ°^{bot}_2` — the one theorem at two argument lists, as
the quasistrict `swapsComposeMirror` uses it.

## Why this is a new statement and not the quasistrict `stbsm_transportBot`

The quasistrict proof erases every structure cell to `eqToHom` (the σ-block casts, `isCast_cyclicShiftMirrorBraid`,
`isCast_strandShiftSecondMirror`, the `swapBotBlockMirror` / `unitSwap*Mirror` casts), sorts the normal forms by
`stbs_lhsB_core` / `stbsm_rhsB_core` and splits the junction by `stbs_glue` — a cast erasure, not generalized (the maintainer's
ruling of 2026-11-12). Over the weak class the two sides are two different pastings of genuine cells: the pseudonaturality
2-cells of `b` at the generating 1-cells, the tensorators `χ` and unit constraints `ι`, the pseudonaturality 2-cells of `a`,
`R`, `L`, the unit cells of `lem_braiding_unit`, and `Θ^{mir}_{R,S}` taken at TWO DIFFERENT first slots — the compound block
`V := P ⊗ (P' ⊗ R)` (the S-block's box target with the P-pair still closed inside) on the left, the closed block `R` on the
right — related by the modification axiom of `Θ^{mir}` (slot `R` = `Θ^{mir}`'s first argument, along `φ_P = blockCloseMirror dP R :
V → R`). Under the parent design (P) the statement specializes to the landed `stbsm_transportBot` at a quasistrict `B`.

## Mirror of the lower row

`lem_three_block_swaps_transport_bot` (G4; `Weak/ShadowThreeBlockSwapsCompose/TransportBot.lean`, `stbs_transportA_weak`):
`sigmaBot → sigmaBotMirror`, `omegaTop/Bot → omegaTopMirror/BotMirror`, `stbs_swapBotIntrinsic → stbsm_swapBotIntrinsic`, the
same two instances; the Θ slot mirrors cleanly (slot `R`, `φ_P`, `strandShiftFirstMirror R R' S S' V φ_P` against
`strandShiftSecondMirror S S' R R' V φ_P`; the corollary `cyclicShiftMirrorBraid_naturality_slotFirst` for
`cyclicShiftBraid_naturality_slotFirst`). The sibling (B°) is `lem_three_block_swaps_transport_top_upper`
(`TransportTop.lean`, `stbsm_transportTop_weak`, G1 hand IV), the same shape with `sigmaTopMirror`, `omegaBotMirror dP dR dS Q M N`,
`omegaTopMirror`, `stbsm_swapTopIntrinsic`.

## Conventions

As in `CompatCells` and `ShadowThreeBlockNecklaceUpper`: composition diagrammatic (`f ≫ g` is the node's `f ⊙ g`, `α ≫ β` is
"`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g`, `a = assoc`, `a• = assocInv`, `b = braid`, `I = unitObj B`; `d.dual`, `d.coev`, `d.ev`, `d.T`
the data of a `ShadowDatum`; namespace `Cattrace.ShadowDatum` as the landed `stbsm_transportBot`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans


namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


section OpenedSwapMirror

variable (B)

/-- The prefix of the opened mirrored swap, `R•_I ⊙ (U_I ⊗ R•_I) ≅ R•_I ⊙ (R•_I ⊗ U_I) ⊙ b_{I⊗I,I}`: the (s1°) unit cell
`braidUnitRunitInvIso⁻¹` inserts `b_{I,I}` after `R•_I`, and the pseudonaturality cell of `b` at `(R•_I, U_I)` carries it past
`U_I ⊗ R•_I` (the last two cells of `unitSwapBotPreMirror` read from the other end; `CompatCells`). Mirror of `sigmaOpenBotPre`. -/
def sigmaOpenBotPreMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ braid ((unitObj B) ⊗ (unitObj B)) (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso braidUnitRunitInvIso.symm (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (braidNat (runitInv (unitObj B)) (𝟙 (unitObj B))).symm ≪⊗≫
    Iso.refl _

variable {B}

/-- **The mirrored swap at the opened passenger words** `σ°^{open}_1 : Ω°^{bot}_open ≅ Ω°^{top}_open`, between the target of
`omegaBotOpenMirror dR dS dP M N Q` (the opened word of `Ψ°^{bot}_1`, the `P`-pair's closing letter `1_{S'} ⊗ f°'` in the SECOND slot before
`P^{mir}_{R,S}`) and the target of `omegaTopOpenMirror dS dP dR N Q M` (the opened word of `Ψ°^{top}_2`, `1_{S'} ⊗ f°'` in the first slot
before `P^{mir}_{S,R}`), `f°' = blockCloseMirror dP R`: `sigmaOpenBotPreMirror` at the prefix, then the pseudonaturality cells of `b`
(inverted, as (s1°)/(s2°) of `sigmaMirror`) at the four letters `(C'_S ⊗ C'_P, C'_R)`, `((1 ⊗ N) ⊗ (1 ⊗ Q), 1 ⊗ M)`, `(a_{S',P,P'⊗R}, U_{R'⊗S})`,
`(1_{S'} ⊗ f°', U_{R'⊗S})`, then (s3°) `Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S'` and (s4°) `s4Mirror dR dS`, each whiskered into its place
and glued by `≪⊗≫`. It is `σ°^{bot}_1 = sigmaMirror dR dS M G` with the (s1°)/(s2°) cells at the compound letters `(C'_S ⊙ (1 ⊗ G), C'_R ⊙ (1 ⊗ M))`
decomposed along the opened word (A2° of the node). Mirror of `sigmaOpenBot`. -/
def sigmaOpenBotMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the prefix: `b_{I⊗I,I}` created
    whiskerRightIso (sigmaOpenBotPreMirror B) ((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    -- the C-level: `b` at `(C'_S ⊗ C'_P, C'_R)`
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (braidNat (dS.coev ⊗ₘ dP.coev) dR.coev).symm (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the box level: `b` at `((1 ⊗ N) ⊗ (1 ⊗ Q), 1 ⊗ M)`
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev)) (whiskerRightIso (braidNat ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M)).symm ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the strand level, first letter: `b` at `(a_{S',P,P'⊗R}, U_{R'⊗S})`
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M))) (whiskerRightIso (braidNat (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 (dR.dual ⊗ S))).symm ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the strand level, second letter: `b` at `(1_{S'} ⊗ f°', U_{R'⊗S})`
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) (whiskerRightIso (braidNat (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (𝟙 (dR.dual ⊗ S))).symm (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- (s3°): `Θ^{mir}_{R,S}`
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) (whiskerRightIso (cyclicShiftMirrorBraid R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- (s4°)
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ cyclicShiftMirror S dS.dual R dR.dual) (s4Mirror dR dS) ≪⊗≫
    Iso.refl _

end OpenedSwapMirror

/-! ### The opening cells at the instance: `omegaTopOpenMirror` / `omegaBotOpenMirror` are the generic `botOpenGen` / `topOpenGen` of
`Weak.ThreeBlockCells.BraidNatSlotComp` with the slot roles exchanged — `(f₁, f₂, g, k) = (C'_R, 1_{R'} ⊗ M, C'_S, 1_{S'} ⊗ G)`, the opened
letters `(g, k)` in the FIRST slot of `omegaTopOpenMirror` (`botOpenGen`) and in the second slot of `omegaBotOpenMirror` (`topOpenGen`),
`θ = innerOpenMirror dS dP N Q` — whiskered into the necklace under `R•_I` and over the tail `P^{mir} ⊙ (E' ⊗ E') ⊙ R_I`. -/

/-- `omegaTopOpenMirror dS dP dR N Q M` is `botOpenGen` at the instance, whiskered under `R•_I` and over `P^{mir}_{S,R} ⊙ (E'_R ⊗ E'_S) ⊙ R_I`
(the ten cells are the same; `⊗≫` glues). Mirror of `omegaTopOpen_hom_topOpenGen`. -/
theorem omegaTopOpenMirror_hom_botOpenGen :
    (omegaTopOpenMirror dS dP dR N Q M).hom =
      𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((botOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror S dS.dual R dR.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopOpenMirror, omegaTopOpenRestMirror, botOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotOpenMirror dR dS dP M N Q` is `topOpenGen` at the instance, whiskered under `R•_I` and over `P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I`.
Mirror of `omegaBotOpen_hom_botOpenGen`. -/
theorem omegaBotOpenMirror_hom_topOpenGen :
    (omegaBotOpenMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((topOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotOpenMirror, omegaBotOpenRestMirror, topOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- **Transport (A°), the opening half**: `σ°^{bot}_1 ; omegaTopOpenMirror₂ = omegaBotOpenMirror₁ ; σ°^{open}_1` — the mirrored swap commutes with
the inner opening of the `P`-pair (steps A2°-A4° of `lem_three_block_swaps_transport_bot_upper` for the cells (w1°)-(w3°) of both openings).

**Proof.** (1) The (s1°)/(s2°) cells of `σ°^{bot}_1` — `b_{(C'_S, C'_R)}⁻¹` and `b_{(1 ⊗ G, 1 ⊗ M)}⁻¹` — paste (`squarePaste`) to the cell
`b_{(u_S, u_R)}⁻¹` at the compound letters `u_S = C'_S ⊙ (1_{S'} ⊗ G)`, `u_R = C'_R ⊙ (1_{R'} ⊗ M)`. (2) The cells of `omegaTopOpenMirror₂` that act
before the braiding — `blockUnitMerge⁻¹`, `compTensorRightId` — regroup `(C'_S ⊗ C'_R) ⊙ ((1 ⊗ G) ⊗ (1 ⊗ M))` as `u_S ⊗ C'_R` with the passive
block `1 ⊗ M` after it; `innerOpenMirror dS dP N Q` acts in the FIRST slot and crosses the braiding by `braidNat_natural`, landing as
`innerOpenMirror` in the second slot `C'_R ⊗ (−)` after the braiding — the cells `unitBlockMerge⁻¹`, `compTensorLeftId`, `map₂ (𝟙 ×ₘ innerOpenMirror)`
of `omegaBotOpenMirror₁`. (3) The cell `b_{(u_S^{open}, u_R)}⁻¹` at the opened word `u_S^{open} = R•_I ⊙ (C'_S ⊗ C'_P) ⊙ ((1 ⊗ N) ⊗ (1 ⊗ Q)) ⊙ a ⊙
(1 ⊗ f°')` decomposes along its factors, `u_R` padded by unit 1-cells, into the five letters' cells of `sigmaOpenBotMirror`; the interchangers
moving the passive block `1 ⊗ M` pass by `braidNat_natural`. (4) `Θ^{mir}_{R,S}` and (s4°) act after the braiding, disjoint from every opening cell:
`whisker_exchange`. The left side is then the right side cell for cell. ∎ Proved from `braidNat_two_open_five_first_inv` (the generic form of
(1)-(3), the first-slot mirror of TB's `braidNat_two_open_five_inv`, above), the two hom forms above and two `whisker_exchange`s for (4) —
TB's `stbs_transportA_open_weak` mirrored step by step. -/
theorem stbsm_transportBot_open_weak :
    (sigmaBotMirror dR dS dP M N Q).hom ≫ (omegaTopOpenMirror dS dP dR N Q M).hom =
      (omegaBotOpenMirror dR dS dP M N Q).hom ≫ (sigmaOpenBotMirror dR dS dP M N Q).hom := by
  rw [omegaTopOpenMirror_hom_botOpenGen, omegaBotOpenMirror_hom_topOpenGen]
  calc (sigmaBotMirror dR dS dP M N Q).hom ≫ (𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((botOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror S dS.dual R dR.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _)
      = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ ((squarePaste (braidNat dS.coev dR.coev) (braidNat (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (𝟙 dR.dual ⊗ₘ M))).inv ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          runitInv (unitObj B) ◁ (((dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ⊗ₘ (𝟙 dR.dual ⊗ₘ M))) ◁ ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom) ≫ (botOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror S dS.dual R dR.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        simp only [sigmaBotMirror, sigmaMirror, s1Mirror, s2Mirror, squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
          Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_inv]
        bicategory
    _ = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ ((squarePaste (braidNat dS.coev dR.coev) (braidNat (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (𝟙 dR.dual ⊗ₘ M))).inv ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          runitInv (unitObj B) ◁ ((botOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (braid (dS.dual ⊗ R) (dR.dual ⊗ S) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) ◁ ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (botOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom)]
    _ = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ (((squarePaste (braidNat dS.coev dR.coev) (braidNat (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (𝟙 dR.dual ⊗ₘ M))).inv ≫ (botOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ braid (dS.dual ⊗ R) (dR.dual ⊗ S)) ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          runitInv (unitObj B) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) ◁ ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ ((braid (unitObj B) (unitObj B) ◁ (topOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ≫ (fiveLetterNatFirst dR.coev (𝟙 dR.dual ⊗ₘ M) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).inv) ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          runitInv (unitObj B) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) ◁ ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom)) ⊗≫ 𝟙 _ := by
        rw [braidNat_two_open_five_first_inv]
    _ = 𝟙 _ ⊗≫ ((braidUnitRunitInvIso.inv ▷ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ ((topOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) :
            runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⟶ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫
          runitInv (unitObj B) ◁ ((fiveLetterNatFirst dR.coev (𝟙 dR.dual ⊗ₘ M) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).inv ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) ◁ ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((runitInv (unitObj B) ◁ ((topOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≫ braidUnitRunitInvIso.inv ▷ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) :
            runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⟶ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫
          runitInv (unitObj B) ◁ ((fiveLetterNatFirst dR.coev (𝟙 dR.dual ⊗ₘ M) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).inv ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) ◁ ((α_ (braid (dS.dual ⊗ R) (dR.dual ⊗ S)) (cyclicShiftMirror R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror S dS.dual R dR.dual) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror S dS.dual R dR.dual ◁ (s4Mirror dR dS).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange braidUnitRunitInvIso.inv ((topOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))]
    _ = (𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((topOpenGen dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) (runitInv (unitObj B)) (dS.coev ⊗ₘ dP.coev) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (innerOpenMirror dS dP N Q)).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _) ≫ (sigmaOpenBotMirror dR dS dP M N Q).hom := by
        simp only [sigmaOpenBotMirror, sigmaOpenBotPreMirror, fiveLetterNatFirst, squarePaste, bicategoricalIsoComp, Iso.trans_hom,
          Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory


/-! ### The closing cells at the instance: the tails as the generic `botCloseGen` / `topCloseGen`

The mirror tails `omegaTopTailMirror` / `omegaBotTailMirror` are the strand shifts `strandShiftSecondMirror` / `strandShiftFirstMirror`
followed by TB's generic `botCloseGen` / `topCloseGen` (`Weak.ThreeBlockCells.BraidNatSlotComp`) at `(f, g, k) = (E'_S, φ_P ⊗ U_{R'}, E'_R)`,
`θ = closeOpenMirror dR dP` (`v₁ v₂ v₃ = ψ°`, the associators of the closing, `v₄ = E'_P ⊗ E'_R`, `v₅ = R_I`) — the slot roles exchanged
against TB's `omegaTopTail_hom_topCloseGen` / `omegaBotTail_hom_botCloseGen`, as in the opening half — whiskered under the shifted cyclic
shift; the bottom tail then regroups the evaluations (`evalTailMirror`). The E-level of the closing half is G4's
`braidNat_two_close_three_first_inv` (`Weak.ThreeBlockCells.BraidNatCloseFirst`, hand TT2) at this instance. -/

/-- `omegaTopTailMirror dS dP dR` is `strandShiftSecondMirror S S' R R' V φ_P` followed by `botCloseGen` at the instance under
`P^{mir}_{S,V}`. Mirror of `omegaTopTail_hom_topCloseGen`. -/
theorem omegaTopTailMirror_hom_botCloseGen :
    (omegaTopTailMirror dS dP dR).hom =
      𝟙 _ ⊗≫ (strandShiftSecondMirror S dS.dual R dR.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ⊗≫
        cyclicShiftMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual ◁ ((botCloseGen dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP)).hom ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [omegaTopTailMirror, botCloseGen, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotTailMirror dR dS dP` is `strandShiftFirstMirror R R' S S' V φ_P` followed by `topCloseGen` at the instance under
`P^{mir}_{V,S}`, then `evalTailMirror`. Mirror of `omegaBotTail_hom_botCloseGen`. -/
theorem omegaBotTailMirror_hom_topCloseGen :
    (omegaBotTailMirror dR dS dP).hom =
      𝟙 _ ⊗≫ (strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁ ((topCloseGen dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP)).hom ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))) ◁ (evalTailMirror dR dS dP).hom) ⊗≫ 𝟙 _ := by
  simp only [omegaBotTailMirror, topCloseGen, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-! ### The intrinsic mirrored swap's cells as the letter cells (for the closing half) -/

/-- `(stbsm_botNat f g h)⁻¹` as its two cells (`compNat` unfolded): `a•`'s naturality cell inverted under `b_{Y⊗Z,X}`, then `b`'s at
`(g ⊗ h, f)` inverted over `a•` — the two halves that the closing half matches against `sigmaOpenBotMirror`'s letter cell and the
travelling associator. Mirror of `stbs_botNat_inv_hom`. -/
theorem stbsm_botNat_inv_hom {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (stbsm_botNat f g h).inv =
      (α_ (braid (Y ⊗ Z) X) (assocInv X Y Z) ((f ⊗ₘ g) ⊗ₘ h)).hom ≫ braid (Y ⊗ Z) X ◁ (assocInvNat f g h).inv ≫
        (α_ (braid (Y ⊗ Z) X) (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z')).inv ≫ (braidNat (g ⊗ₘ h) f).inv ▷ assocInv X' Y' Z' ≫
        (α_ ((g ⊗ₘ h) ⊗ₘ f) (braid (Y' ⊗ Z') X') (assocInv X' Y' Z')).hom := by
  simp only [stbsm_botNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]

/-- `unitSwapBotPreMirror` is `sigmaOpenBotPreMirror` (the (s1°) unit cell and the letter cell `b_{(R•_I, U_I)}⁻¹`) preceded by the unit of
`a` at `(I, I, I)` and `runitInvUnitSplit⁻¹`: the prefix of the closing half. Mirror of `unitSwapBotPre_hom_sigmaOpenBotPre`. -/
theorem unitSwapBotPreMirror_hom_sigmaOpenBotPreMirror :
    (unitSwapBotPreMirror B).hom =
      𝟙 _ ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ (assocUnit (unitObj B) (unitObj B) (unitObj B)).hom ⊗≫
        runitInvUnitSplit.inv ▷ assocInv (unitObj B) (unitObj B) (unitObj B) ⊗≫
        (sigmaOpenBotPreMirror B).hom ▷ assocInv (unitObj B) (unitObj B) (unitObj B) ⊗≫ 𝟙 _ := by
  simp only [unitSwapBotPreMirror, sigmaOpenBotPreMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `unitSwapBotSufMirror` as its three cells: `runitUnitMerge⁻¹` (the cell `evalTailMirror` creates), the letter cell `b_{(R_I, U_I)}⁻¹`
(the third letter of `threeLetterNatFirst` at the instance) and the (s4°) unit cell `braidUnitRunitIso`: the suffix of the closing half.
Mirror of `unitSwapBotSuf_hom`. -/
theorem unitSwapBotSufMirror_hom :
    (unitSwapBotSufMirror B).hom =
      𝟙 _ ⊗≫ braid (unitObj B ⊗ unitObj B) (unitObj B) ◁ runitUnitMerge.inv ⊗≫
        (braidNat (runit (unitObj B)) (𝟙 (unitObj B))).inv ▷ runit (unitObj B) ⊗≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ braidUnitRunitIso.hom ⊗≫ 𝟙 _ := by
  simp only [unitSwapBotSufMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

omit [SymmetricMonoidalBicategoryWeak B] in
/-- The left triangle identity of an adjoint equivalence read backwards (the form the mirror's prefix needs, with `η` and `ε⁻¹` exchanged):
from `η ▷ f ⊗≫ f ◁ ε = λ ≫ ρ⁻¹` follows `f ◁ ε⁻¹ ⊗≫ η⁻¹ ▷ f = ρ ≫ λ⁻¹`. -/
private theorem leftTriangle_inv {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b)
    (h : η.hom ▷ f ⊗≫ f ◁ ε.hom = (λ_ f).hom ≫ (ρ_ f).inv) :
    f ◁ ε.inv ⊗≫ η.inv ▷ f = (ρ_ f).hom ≫ (λ_ f).inv := by
  have h' : η.hom ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε.hom = (λ_ f).hom ≫ (ρ_ f).inv := by
    rw [← h]; bicategory
  calc f ◁ ε.inv ⊗≫ η.inv ▷ f = f ◁ ε.inv ≫ (α_ f g f).inv ≫ η.inv ▷ f := by bicategory
    _ = (ρ_ f).hom ≫ (λ_ f).inv := by
        rw [← cancel_epi (η.hom ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε.hom)]
        conv_rhs => rw [h']
        simp

/-! ### The closing half: the five factors in the shape of G4's generic core

G4 hand TB2's `stbs_closeA_core` (`Weak.ShadowThreeBlockSwapsCompose.TransportBotCore`) is the sorting of the closing half over a BARE
bicategory: abstract letters, the region identities as hypotheses (the strand junction `H1`, the E-level `H2`, the modification axiom of
the unit of `a` at the C- and box levels `H3C`/`H3X`, a triangle identity `H4`, the prefix `H5`), its two sides packaged as the five chains
`closeA_Lσ`, `closeA_Lω`, `closeA_Rclose`, `closeA_Rfb`, `closeA_Rswap`. Being instance-free it serves the mirror (A°) verbatim, with the
roles of `a` and `a•` (and of `η` and `ε⁻¹`) exchanged: `a₀ = a•_{I,I,I}`, `a₀' = a_{I,I,I}`, `η = ε⁻¹`, the `a`-naturality cells `anC`/`anX`/`anE`
= `assocInvNat`, `ainC`/`ainX` = `assocNat`. The five lemmas below identify the five factors of the statement with the five chains at the
mirror letters (the simp-set-then-`bicategory` recipe and the hom forms above); `stbsm_transportBot_close_weak` is then the core at the
mirror cells. -/

/-- `sigmaOpenBotMirror` as the chain `closeA_Lσ` of its nine cells (`s4Mirror` as its two). -/
private theorem stbsm_closeA_sigmaOpen_hom :
    (sigmaOpenBotMirror dR dS dP M N Q).hom =
      closeA_Lσ (sigmaOpenBotPreMirror B) ((braidNat (dS.coev ⊗ₘ dP.coev) dR.coev)) ((braidNat ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M))) ((braidNat (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 (dR.dual ⊗ S)))) ((braidNat (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (𝟙 (dR.dual ⊗ S)))) (cyclicShiftMirrorBraid R dR.dual S dS.dual) (braidNat dR.ev dS.ev) ((braidUnitRunitIso (B := B))) := by
  unfold closeA_Lσ
  simp only [sigmaOpenBotMirror, s4Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `omegaTopCloseMirror` as the chain `closeA_Lω`: `strandShiftSecondMirror` and `botCloseGen` whiskered
(`omegaTopTailMirror_hom_botCloseGen`). -/
private theorem stbsm_closeA_omegaTopClose_hom :
    (omegaTopCloseMirror dS dP dR N Q M).hom =
      closeA_Lω (runitInv (unitObj B)) ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev)) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M))) ((assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) (runit (unitObj B)) ((strandShiftSecondMirror S dS.dual R dR.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R))) ((botCloseGen dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP))) := by
  unfold closeA_Lω
  simp only [omegaTopCloseMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [omegaTopTailMirror_hom_botCloseGen]
  bicategory

/-- `omegaBotCloseMirror` as the chain `closeA_Rclose`: `strandShiftFirstMirror`, `topCloseGen` and the two cells of `evalTailMirror`
whiskered (`omegaBotTailMirror_hom_topCloseGen`). -/
private theorem stbsm_closeA_omegaBotClose_hom :
    (omegaBotCloseMirror dR dS dP M N Q).hom =
      closeA_Rclose (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))) ((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))) (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))) ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ((strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R))) ((topCloseGen dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP))) ((runitUnitMerge (B := B))) (assocInvNat dS.ev dP.ev dR.ev) := by
  unfold closeA_Rclose
  simp only [omegaBotCloseMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [omegaBotTailMirror_hom_topCloseGen]
  simp only [evalTailMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `omegaBotRebracketFrontMirror ≫ omegaBotRebracketBackMirror` as the chain `closeA_Rfb`: `runitInvUnitSplit`, the two inverted
`assocNat` and the (w5°) cells, the latter being `cyclicShiftThreeMirrorFirstIso R R' P P' S S'` whiskered into the necklace (`Strands`;
the same four cells in the same order). -/
private theorem stbsm_closeA_rebracket_hom :
    (omegaBotRebracketFrontMirror dR dS dP M N Q).hom ≫ (omegaBotRebracketBackMirror dR dS dP M N Q).hom =
      closeA_Rfb (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev)) ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (runit (unitObj B)) ((runitInvUnitSplit (B := B))) (assocNat dR.coev dS.coev dP.coev) ((assocNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q))) (cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual) := by
  unfold closeA_Rfb
  simp only [omegaBotRebracketFrontMirror, omegaBotRebracketBackMirror, cyclicShiftThreeMirrorFirstIso, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `stbsm_swapBotIntrinsic` as the chain `closeA_Rswap` of its cells: `unitSwapBotPreMirror`, the two halves of each inverted `stbsm_botNat`
(`stbsm_botNat_inv_hom`), the five cells of `swapBotBlockMirror` (`cyclicShiftThreeMirrorFirstIso⁻¹` kept whole), the three of
`unitSwapBotSufMirror` (`unitSwapBotSufMirror_hom`). -/
private theorem stbsm_closeA_swapBotIntrinsic_hom :
    (stbsm_swapBotIntrinsic dR dS dP M N Q).hom =
      closeA_Rswap (unitSwapBotPreMirror B) (assocInvNat dR.coev dS.coev dP.coev) ((braidNat (dS.coev ⊗ₘ dP.coev) dR.coev)) ((assocInvNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q))) ((braidNat ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M))) (cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual) ((assocCounit (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)).symm) ((braidNat (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 (dR.dual ⊗ S)))) ((cyclicShiftMirrorBraid (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)) ((braidNat (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) (𝟙 (S ⊗ dS.dual)))) (assocInvNat dS.ev dP.ev dR.ev) ((braidNat (dP.ev ⊗ₘ dR.ev) dS.ev)) ((runitUnitMerge (B := B))) ((braidNat (runit (unitObj B)) (𝟙 (unitObj B)))) ((braidUnitRunitIso (B := B))) := by
  unfold closeA_Rswap
  simp only [stbsm_swapBotIntrinsic, swapBotBlockMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv]
  rw [stbsm_botNat_inv_hom, stbsm_botNat_inv_hom, stbsm_botNat_inv_hom, unitSwapBotSufMirror_hom]
  bicategory

/-- **Transport (A°), the closing half**: `σ°^{open}_1 ; omegaTopCloseMirror₂ = omegaBotCloseMirror₁ ; omegaBotRebracketFrontMirror₁ ;
omegaBotRebracketBackMirror₁ ; T°^{bot}_1` — the opened mirrored swap followed by the closing of the `P`-pair in `Φ°_3^{[2]}` is the closing in
`Φ°_3^{[1]}` followed by the intrinsic mirrored swap (steps A4°-A5° of `lem_three_block_swaps_transport_bot_upper`; the mirror of TB's
`stbs_transportA_close_weak`, which is the lower side's residual as well).

**Proof.** (1) STRAND LEVEL (the junction). After `sigmaOpenBotMirror` the letter `(1_{S'} ⊗ f°') ⊗ U_{R'⊗S}` stands before
`b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S}` on which `Θ^{mir}_{R,S}` acts; `omegaTopCloseMirror₂` begins with `strandShiftSecondMirror S S' R R' V φ_P`
(`omegaTopTailMirror`), `V = P ⊗ (P' ⊗ R)`, `φ_P = blockCloseMirror dP R`. The MODIFICATION AXIOM of `Θ^{mir}` at the one-slot letter
`(φ_P, 𝟙, 𝟙, 𝟙)`, `cyclicShiftMirrorBraid_naturality_slotFirst R R' S S' V φ_P` (`lem_cyclic_shift_mirror_braid_naturality`, PROVED), rewrites
`((U_{S'} ⊗ φ_P) ⊗ U_{R'⊗S}) ◁ Θ^{mir}_{R,S} ≫ [strandShiftSecondMirror ⋯ braidNat (φ_P ⊗ 𝟙 R') (𝟙 (S ⊗ S'))]` as `[braidNat (𝟙 S' ⊗ φ_P) (𝟙 (R' ⊗ S)) ⋯
strandShiftFirstMirror R R' S S' V φ_P] ≫ Θ^{mir}_{V,S} ▷ (𝟙 (S ⊗ S') ⊗ (φ_P ⊗ 𝟙 R'))`: the (s3°) cell at the two-block shift becomes `Θ^{mir}` at
the compound block, with `strandShiftFirstMirror` — the first cell of `omegaBotTailMirror` — on the other side, and the braiding cell at
`1_{S'} ⊗ f°'` of `sigmaOpenBotMirror` cancelled against the one the axiom produces. `swapBotBlockMirror R R' P P' S S'` (`CompatCells`) is by
definition `Θ^{mir}` at the compound block conjugated by `cyclicShiftThreeMirrorFirstIso⁻¹`, the counit of `a`, `braidNat a (𝟙 (R' ⊗ S))` (the
strand-level first letter of `sigmaOpenBotMirror`) and `braidNat φ° (𝟙 (S ⊗ S'))` (`φ°` the associators of `closeOpenMirror dR dP`); the rebracketing
cells of `omegaBotRebracketFront/BackMirror₁` and `cyclicShiftThreeMirrorFirstIso` identify the bottom route's shift words with
`cyclicShiftThreeMirror`. (2) E-LEVEL. `closeOpenMirror dR dP` acts in the second slot `E'_S ⊗ (−)` after (s4°) on the left and in the first slot
`(−) ⊗ E'_S` before the closing on the right (`braidNat_natural_inv`); the cell `b_{(E'_R, E'_S)}⁻¹` of (s4°) at the closed word decomposes into
`braidNat φ° (𝟙 (S ⊗ S'))` (into `swapBotBlockMirror`), `b_{(E'_P ⊗ E'_R, E'_S)}` which with `assocInvNat E'_S E'_P E'_R` of `evalTailMirror` is
`(stbsm_botNat E'_S E'_P E'_R)⁻¹`, and `braidNat R_I (𝟙 I)` which with `braidUnitRunitIso` and `runitUnitMerge` is `unitSwapBotSufMirror`; the
tensorator cells distributing the closed word pass by `braidNat_natural` (the first-slot mirror of TB's `braidNat_two_close_three_inv`). (3) C- AND
BOX LEVELS. The cells `b_{(C'_S ⊗ C'_P, C'_R)}⁻¹`, `b_{((1 ⊗ N) ⊗ (1 ⊗ Q), 1 ⊗ M)}⁻¹` of `sigmaOpenBotMirror` with the renesting cells `assocNat⁻¹` at the
coevaluations and the boxes of `omegaBotRebracketFrontMirror₁` are `(stbsm_botNat C'_R C'_S C'_P)⁻¹` and `(stbsm_botNat (1 ⊗ M) (1 ⊗ N) (1 ⊗ Q))⁻¹`
(`compNat (braidNat (g ⊗ h) f) (assocInvNat f g h)`), two associator cells travelling to the strand level. (4) PREFIX. `sigmaOpenBotPreMirror`,
`runitInvUnitSplit` of `omegaBotRebracketFrontMirror₁` and the unit of `a` assemble to `unitSwapBotPreMirror` cell by cell. (5) The cells at
different levels commute (`whisker_exchange`); the result is `ω°^{bot}_1`'s closing cells followed by the six factors of `stbsm_swapBotIntrinsic` in
their order, up to the `⊙`-coherence of `≪⊗≫` (`bicategory`). ∎

**Lean proof (G1 hand SU, 2026-11-14, by the IC pattern of G4 hand TB2).** G4's `stbs_closeA_core`
(`Weak.ShadowThreeBlockSwapsCompose.TransportBotCore`, landed 164212-G4) is this sorting over a BARE bicategory — abstract letters, the
region identities (1)-(4) as its hypotheses `H1`-`H5` — so the mirror instantiates it verbatim with the roles of `a` and `a•` (and of `η`
and `ε⁻¹`) exchanged: the five factors of the statement are the core's five chains at the mirror letters (`stbsm_closeA_*_hom` above), and
the hypotheses are (1) `cyclicShiftMirrorBraid_naturality_slotFirst R R' S S' V φ_P` (the junction), (2) G4's
`braidNat_two_close_three_first_inv` at `(E'_S, φ_P ⊗ U_{R'}, E'_R; closeOpenMirror dR dP)` (the E-level), (3) `assocCounit_isModif` at the
coevaluations and at the boxes, read backwards (`IsModif.symm`: the counit of `a` where the lower side uses the unit), the left triangle of
`a ⊣ a•` at `(I, I, I)` read backwards (`leftTriangle_inv`; the lower side uses the right triangle), and (4)
`unitSwapBotPreMirror_hom_sigmaOpenBotPreMirror` (the prefix). Standard axioms. -/
theorem stbsm_transportBot_close_weak :
    (sigmaOpenBotMirror dR dS dP M N Q).hom ≫ (omegaTopCloseMirror dS dP dR N Q M).hom =
      (omegaBotCloseMirror dR dS dP M N Q).hom ≫ (omegaBotRebracketFrontMirror dR dS dP M N Q).hom ≫
        (omegaBotRebracketBackMirror dR dS dP M N Q).hom ≫ (stbsm_swapBotIntrinsic dR dS dP M N Q).hom := by
  rw [stbsm_closeA_sigmaOpen_hom, stbsm_closeA_omegaTopClose_hom, stbsm_closeA_omegaBotClose_hom,
    ← Category.assoc (omegaBotRebracketFrontMirror dR dS dP M N Q).hom, stbsm_closeA_rebracket_hom,
    stbsm_closeA_swapBotIntrinsic_hom]
  have H2 := braidNat_two_close_three_first_inv dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP)
  simp only [threeLetterNatFirst] at H2
  exact stbs_closeA_core (sigmaOpenBotPreMirror B) ((runitInvUnitSplit (B := B))) (unitSwapBotPreMirror B) ((assocCounit (unitObj B) (unitObj B) (unitObj B)).symm) ((assocUnit (unitObj B) (unitObj B) (unitObj B)).symm) ((assocCounit (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)).symm) ((assocCounit (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)).symm) ((braidNat (dS.coev ⊗ₘ dP.coev) dR.coev)) (assocInvNat dR.coev dS.coev dP.coev) (assocNat dR.coev dS.coev dP.coev) ((braidNat ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M))) ((assocInvNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q))) ((assocNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q))) ((braidNat (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 (dR.dual ⊗ S)))) ((braidNat (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (𝟙 (dR.dual ⊗ S)))) (cyclicShiftMirrorBraid R dR.dual S dS.dual) ((cyclicShiftMirrorBraid (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)) (braidNat dR.ev dS.ev) ((braidUnitRunitIso (B := B))) ((strandShiftSecondMirror S dS.dual R dR.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R))) ((strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R))) ((braidNat (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual)))) ((botCloseGen dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP))) ((topCloseGen dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)) (dP.ev ⊗ₘ dR.ev) (runit (unitObj B)) (closeOpenMirror dR dP))) ((braidNat (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) (𝟙 (S ⊗ dS.dual)))) ((braidNat (dP.ev ⊗ₘ dR.ev) dS.ev)) ((braidNat (runit (unitObj B)) (𝟙 (unitObj B)))) (assocInvNat dS.ev dP.ev dR.ev) ((runitUnitMerge (B := B))) (cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual)
    (cyclicShiftMirrorBraid_naturality_slotFirst R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)) H2
    (assocCounit_isModif dR.coev dS.coev dP.coev).symm
    (assocCounit_isModif (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)).symm
    (leftTriangle_inv _ _ ((assocEquiv B).app (unitObj B, unitObj B, unitObj B)).left_triangle_hom)
    (unitSwapBotPreMirror_hom_sigmaOpenBotPreMirror (B := B))

/-- **(A°), the transport of the mirrored bottom swap, over the fully weak class** (DAG node
`lem_three_block_swaps_transport_bot_upper`): `σ°^{bot}_1 ; ω°^{top}_2 = ω°^{bot}_1 ; T°^{bot}_1` as 2-cells
`Ψ°^{bot}_1 ⇒ Φ°_3^{[2]}` of `B(I, I)`, with `σ°^{bot}_1 = sigmaBotMirror dR dS dP M N Q`, `ω°^{top}_2 = omegaTopMirror dS dP dR
N Q M`, `ω°^{bot}_1 = omegaBotMirror dR dS dP M N Q`, `T°^{bot}_1 = stbsm_swapBotIntrinsic dR dS dP M N Q`. Consequence:
`(sigmaThreeBotMirror dR dS dP M N Q).hom = (stbsm_swapBotIntrinsic dR dS dP M N Q).hom`, at the two argument lists
`(dR, dS, dP; M, N, Q)` and `(dS, dP, dR; N, Q, M)`. Source: no document states it (`iterated_traces.tex` line 1111); the agent's
lemma, the text of the quasistrict `stbsm_transportBot` over the weak class. PROVED from its two halves,
`stbsm_transportBot_open_weak` (the opening, cell for cell) and `stbsm_transportBot_close_weak` (the closing, by G4's generic core):
`ω°^{top}_2 = omegaTopOpenMirror ≪≫ omegaTopCloseMirror` and `ω°^{bot}_1 = omegaBotOpenMirror ≪≫ omegaBotCloseMirror ≪≫
omegaBotRebracketFrontMirror ≪≫ omegaBotRebracketBackMirror`.

**Proof (the node's A1°-A5°, the mirror transcription of the lower weak (A)).**

*A1° (the two sides as lists of genuine cells).* LEFT: the cells of `σ°^{bot}_1` in the order of
`def_shadow_rearrangement_either_side_upper` — (s1°) the unit cell `R_I⁻¹ ⊙ b_{I,I} ≅ R_I⁻¹` of `lem_braiding_unit` transported by
`υ_I` and the pseudonaturality 2-cell of `b` at the two coevaluations; (s2°) the pseudonaturality 2-cell of `b` at the two boxes,
one of them the composite box of the S-block, `1_{S'} ⊗ (N ⊙ R•_P ⊙ (U_P ⊗ C'_P) ⊙ a• ⊙ (E'_P ⊗ U_P) ⊙ L_P ⊙ Q)`, carrying the closed
third pair; (s3°) `Θ^{mir}` at the blocks AS THE TWO-BLOCK FORM HAS THEM, the compound block `V = P ⊗ (P' ⊗ R)` in the first slot
(`cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual`); (s4°) the pseudonaturality 2-cell of `b` at the two evaluations and the
unit cell `b_{I,I} ⊙ R_I ≅ R_I`; then the cells (w1°)-(w5°) of `ω°^{top}_2` (opening the P-pair out of the R-block of `Φ°_3^{[2]}`:
the splitting, the coevaluation moved to the C-level, the box level, the evaluation to the E-level, the strand shift
reassembling the three-block cyclic shift — `innerOpenMirror`, `closeOpenMirror`, `strandShiftSecondMirror`, the (w5) cells of
`ShadowThreeBlockRebracketUpper`). RIGHT: the cells (w1°)-(w5°) of `ω°^{bot}_1` (opening the P-pair out of the box of `Ψ°^{bot}_1`),
then the cells of `T°^{bot}_1` (module header). Both are 2-cells `Ψ°^{bot}_1 ⇒ Φ°_3^{[2]}`, every cell a tensorator or unit
constraint, a pseudonaturality 2-cell of `R`, `L`, `a` or `b` (or inverse), Stay's `ρ`, `μ`, `λ`, `υ_I`, a unit cell of
`lem_braiding_unit`, `Θ^{mir}`, or an associator or unitor of `⊙` — all genuine over weak `B`.

*A2° (decomposition at the composite box).* The (s2°) cell of `b` at the composite box of the S-block is, by
`lem_strong_trans_naturality_composite` (1) (`Cattrace.Bicategory.StrongTransNaturalityComposite`), the pasting of the
pseudonaturality 2-cells of `b` at the seven factors with the composition constraints of `⊗` (`braidNat_comp` along the
left-nested word as one corollary at the 7-factor box word); the S2 toolkit `lem_three_block_s2_cells`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.*`) supplies the per-factor bricks: `UnitNatComp` (`runitInvNat_comp_hom`,
`lunitNat_comp_hom`, the upper k2Mirror / k9Mirror bricks), `TensorSlotLift` (`⊗.map₂` of a whiskered cell in one slot),
`BlockInterchangeComp` (`blockInterchange_comp_right` for the interchanger at a composite), `AssocSlotComp` (the cells of `a` at
a composite in one slot, the upper k11Mirror brick). Likewise the (s1°) cell at the two coevaluations and the (w2°)-moved cell of
`b` at `U ⊗ C'_P` paste, by the same lemma read backwards (`braidNat_comp` with `tensorLeftComp` / `tensorIdLeft`), to the cell at
the compound coevaluation; the (s4°) cell and the cell at `E'_P ⊗ U` paste to the cell at the compound evaluation. After A2° every
cell acts at a single generating 1-cell (a coevaluation, a box `1 ⊗ f`, an evaluation) or at a constraint 1-cell (`R•`, `L`, `a`,
`a•`, `b` of the mirrored cyclic shift, unit 1-cells).

*A3° (interchange).* Two cells on disjoint blocks of the word commute (`mathlib_whisker_exchange`): both sides are reordered into
the canonical order of levels — the prefix unit cells; the C-level (the (w2°) cells moving `C'_P` to the front and the cells of `b`
at the coevaluations); the box level; the strand level (`Θ^{mir}`, the (w5°) cells, the associator-level cells); the E-level; the
suffix unit cells — the `≪⊗≫` glue (associators of `⊙`) carried along. Quasistrictly this was `stbs_lhsB_core` / `stbsm_rhsB_core`
on the erased normal form.

*A4° (naturality of the moving cells in 2-cells, and THE `Θ^{mir}`-JUNCTION).* A moving cell commutes with a 2-cell applied to a
factor of the 1-cell it transports: `lem_braiding_naturality_2cell_natural` (`braidNat_natural` / `braidNat_natural_inv`,
`Cattrace.Bicategory.Monoidal.BraidingNaturality`, at `innerOpenMirror`, `closeOpenMirror`) for the pseudonaturality 2-cells of `b`,
`StrongTrans.naturality_naturality` for those of `R`, `L`, `a`, `lem_tensorator_natural` for `χ` and `ι`, the naturality of the
associators and unitors of `⊙`. Hence the (w°)-cells of `ω°^{top}_2` pass through the cells of `b` of `σ°^{bot}_1` level by level,
and the two sides agree at the C-, box- and E-levels (the same pseudonaturality 2-cells of `b` at the same generating 1-cells —
the inverted `stbsm_botNat` of `T°^{bot}_1`) and at the prefix and suffix (`unitSwapBotPreMirror` / `SufMirror` = the (s1°)/(s4°)
unit cells transported by `υ_I`). THE JUNCTION (strand level): on the left `Θ^{mir}` sits at the COMPOUND block,
`Θ^{mir}_{V,R',S,S'}` with `V = P ⊗ (P' ⊗ R)`, followed by the (w5°) strand shift of `P^{mir}` in its second strand along the closing
1-cell `φ_P = blockCloseMirror dP R : V → R` (`strandShiftSecondMirror S S' R R' V φ_P`) and the pseudonaturality 2-cell of `b` at
`φ_P`; on the right the strand shift in the FIRST strand along `φ_P` (`strandShiftFirstMirror R R' S S' V φ_P`) precedes
`Θ^{mir}_{R,R',S,S'}` at the CLOSED block. The two agree by the MODIFICATION AXIOM OF `Θ^{mir}` in its first slot:
`cyclicShiftMirrorBraid_naturality_slotFirst R R' S S' V φ_P` (`lem_cyclic_shift_mirror_braid_naturality`, with `X := R`,
`X' := R'`, `Y := S`, `Y' := S'`, `Z := V`, `f := φ_P : V ⟶ R`): `((U_{S'} ⊗ φ_P) ⊗ U_{R'⊗S}) ◁ Θ^{mir}_{R,R',S,S'} ≫ (compNat
(strandShiftSecondMirror S S' R R' V φ_P) (braidNat (φ_P ⊗ U_{R'}) U_{S⊗S'})).hom = (compNat (braidNat (U_{S'} ⊗ φ_P) U_{R'⊗S})
(strandShiftFirstMirror R R' S S' V φ_P)).hom ≫ Θ^{mir}_{V,R',S,S'} ▷ (U_{S⊗S'} ⊗ (φ_P ⊗ U_{R'}))` — read backwards (the cells are
invertible), with the unit-constraint bookkeeping (`braidNat` at identities, `assocNat` at identities, `tensorIdLeft` / `Right`
naturality) folded into the corollary. Quasistrictly this junction was the two cast facts `isCast_cyclicShiftMirrorBraid
(P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual` and `isCast_strandShiftSecondMirror S dS.dual R dR.dual (P ⊗ (dP.dual ⊗ R))
(blockCloseMirror dP R)`; over weak `B` it is the only place where a 2-cell axiom beyond naturality is used. What remains is the
conjugation of `Θ^{mir}_{R,R',S,S'}` by the pseudonaturality 2-cells of `b` at the rebracketing letters and by
`cyclicShiftThreeMirrorFirstIso`: the strand cell `swapBotBlockMirror R R' P P' S S'` of `T°^{bot}_1` as `CompatCells` defines it.

*A5° (assembly).* After A2°-A4° both sides are the same list of cells in the canonical order of A3°: prefix unit cell, the three
inverted level cells `stbsm_botNat` at `(C'_R, C'_S, C'_P)`, `(1_{R'} ⊗ M, 1_{S'} ⊗ N, 1_{P'} ⊗ Q)`, `(E'_S, E'_P, E'_R)`, the strand
cell `swapBotBlockMirror R R' P P' S S'`, the suffix unit cell — each whiskered by the rest of the necklace word — hence equal as
2-cells `Ψ°^{bot}_1 ⇒ Φ°_3^{[2]}` (the Iso calculus). Composing with `(ω°^{bot}_1)⁻¹` on the left gives `Σ°^{bot}_1 = T°^{bot}_1`.
Nothing depends on which cyclic position is 1, so the second instance `(dS, dP, dR; N, Q, M)` is the same theorem at the rotated
arguments. Estimate (S15): 1-1.5 hand-days as the mirror transcription after the lower weak (A), 2-3 if done first. ∎ -/
theorem stbsm_transportBot_weak :
    (sigmaBotMirror dR dS dP M N Q).hom ≫ (omegaTopMirror dS dP dR N Q M).hom =
      (omegaBotMirror dR dS dP M N Q).hom ≫ (stbsm_swapBotIntrinsic dR dS dP M N Q).hom := by
  simp only [omegaTopMirror, omegaBotMirror, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, stbsm_transportBot_open_weak, Category.assoc, stbsm_transportBot_close_weak]

end Cattrace.ShadowDatum
