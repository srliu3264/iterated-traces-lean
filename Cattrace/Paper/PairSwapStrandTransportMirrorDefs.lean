import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.TensorInterchangeLeft
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.BraidingConjugate
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Paper.CoherentDualPairZigzagEv
import Cattrace.Paper.CoherentDualPairZigzagCoev
import Cattrace.Paper.PairSwapStrandTransportDefs

/-!
# The pair swap equals the strand transport, upper side (the mirror of the coherence core)

DAG node `lem_pair_swap_eq_strand_transport_mirror`, the mirror (every tensor order reversed) of
`lem_pair_swap_eq_strand_transport`, the coherence core of the zigzag transport, read for the UPPER side:
the side of the second shadow of Theorem 6.18 (Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, `literature/iterated_traces-src/iterated_traces.tex` lines 1244-1257, "Proposition
6.11 implies there is a second shadow", the braiding before `M`; PDF Figure 6.26(B)), which the paper does
not draw. It is the coherence identity behind the unlabeled arrow `γ` of Figure 6.13 and the region
`A2 → A3` of Figure 6.15 (line 1111: "commute by the naturality of the monoidal symmetry map and the unit
maps") for the upper datum. Its two sides are the composites fixed in
`def_shadow_rearrangement_either_side_upper` (the mirrored opening `κ°`, the mirrored swap `σ°` with
`Θ^{mir}_{A,A}` of `lem_cyclic_shift_braiding_compat_mirror`; `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`)
and in `lem_shadow_zigzag_transport_eq_rearrangement_upper` (the cells (t2°)-(t6°) of the mirrored zigzag
transport `τ^{mir}`, with the zigzag exchanges of Pstrągowski's Swallowtail figures for the upper pair;
`Cattrace.Paper.CoherentDualPairZigzagEv`, `CoherentDualPairZigzagCoev`).

This module is the cell-by-cell mirror of `Cattrace.Paper.PairSwapStrandTransport` (the lower side, G1):
every declaration `xMirror` below mirrors its `x` there, with all tensor factors reversed
(`tensorRightComp ↔ tensorLeftComp`, `braid X Y ↔ braid Y X`, `braidNat f g ↔ braidNat g f`,
`blockInterchange f g ↔ (blockInterchange g f).symm`, `lunit ↔ runit`, `kappaLower ↔ kappaMirror`,
`sigmaLower ↔ sigmaMirror`, `necklaceLower ↔ necklaceMirror`), except that the zigzag exchange cells are
Pstrągowski's for the upper pair in `B` (below). The five-fold splittings `tensorLeftFivefold`,
`tensorRightFivefold` are reused from the lower module (one definition per notion).

## Setting

`B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`), `d : ShadowDatum .upper A` an
upper datum with `A' = d.dual`, `C' = d.coev : I → A' ⊗ A`, `E' = d.ev : A ⊗ A' → I`; NO cusp is part of the
data: the fields `d.triangle`, `d.triangleDual` occur nowhere below, so everything is stated for every
upper datum, without a coherence hypothesis. `b' = braid A' A`, `U = 𝟙 A`, `1 = 𝟙 A'`, `M : A ⟶ A`; triangle
1-cells `T = d.T = R•_A ⊙ (U ⊗ C') ⊙ a•_{A,A',A} ⊙ (E' ⊗ U) ⊙ L_A` and
`T' = d.TDual = L•_{A'} ⊙ (C' ⊗ 1) ⊙ a_{A',A,A'} ⊙ (1 ⊗ E') ⊙ R_{A'}`. Composition is diagrammatic (`f ≫ g` is
the paper's `f ⊙ g`); `X ⊗ f` is `𝟙 X ⊗ₘ f`; `a•, L•, R•` are `assocInv, lunitInv, runitInv`; the
associators of `B` between the cells are inserted by `≪⊗≫`. In Pstrągowski's letters the datum is the
dual pair `p = d.upperToOneDualizableData.toDualPair : DualPair A A'` with his letters UNPERMUTED
(`L = A`, `R = A'`, `p.coev = C'`, `p.ev = E'`, by `rfl`): the cusp on `L = A` has target `T`, the cusp on
`R = A'` has target `T'`. (On the lower side the letters are permuted, `L = A'`.)

## Names: the node's letters → this module

| node | here |
|---|---|
| `X°1 = C' ⊙ (1 ⊗ M) ⊙ (1 ⊗ T) ⊙ b' ⊙ E'` (inner pair after the box) | `doubleLoopAfterMirror d M` |
| `X°6 = C' ⊙ (1 ⊗ T) ⊙ (1 ⊗ M) ⊙ b' ⊙ E'` (inner pair before the box) | `doubleLoopBeforeMirror d M` |
| the strand transport `τ°^{mir}_M = (t2°) ; (t3°) ; (t4°) ; (t5°) ; (t6°) : X°1 ⇒ X°6` | `strandTransportMirror d M` |
| (t2°) `b'_{(1,T)}` | `braidNat (𝟙 d.dual) d.T` |
| (t3°) `ζ_E^A ; (ζ_E^{A'})⁻¹`, the zigzag exchange at `E'` for `p` | `zigzagExchangeEvMirror d` (`DualPair.zetaEvL ≪≫ zetaEvR.symm` of `p`, between the five-fold splittings `tensorRightFivefold`, `tensorLeftFivefold`; the roles of the two halves are exchanged relative to the lower side) |
| (t4°) `b'⁻¹_{(T',U)}` | `(braidNat d.TDual (𝟙 A)).symm` |
| (t5°) `ξ^{mir}_{T',M}`, the tensorator exchange of `T'` and `M` | `blockInterchange d.TDual M` |
| (t6°) `ζ_C^{A'} ; (ζ_C^A)⁻¹`, the zigzag exchange at `C'` for `p` | `zigzagExchangeCoevMirror d` (`zetaCoevR ≪≫ zetaCoevL.symm`) |
| `Σ°⁺_M : X°1 ⇒ Y°1`, `Σ°⁻_M : X°6 ⇒ Y°1'` (unit box `1 ⊗ U` inserted by `r°⁻¹` resp. `l°⁻¹` and `ι⁻¹_{A',A}`, `1 ⊗ T` split into its five factors by `ψ⁻¹`) | `sigmaPlusMirror d M`, `sigmaMinusMirror d M` (`(Bicategory.rightUnitor _).symm` resp. `(Bicategory.leftUnitor _).symm`, `((tensorFun B).mapId (A', A)).symm`, `tensorLeftFivefold`) |
| `Y°1`, `Y°1'`, the words after (k1°) | `openedWordMirror d d M (𝟙 A)`, `openedWordMirror d d (𝟙 A) M` |
| `κ°°_{A,A}(M,U) = (k2°) ; … ; (k20°)`, `κ°°_{A,A}(U,M)` | `kappaCoreMirror d d M (𝟙 A)`, `kappaCoreMirror d d (𝟙 A) M` (the cells `k2°`-`k20°` of `kappaMirror`, verbatim; `kappaMirror_eq_kappaCoreMirror`) |
| `Ω^m = Φ^{mir}_{A,A}(M,U)`, `Ω'^m = Φ^{mir}_{A,A}(U,M)` | `necklaceMirror d d M (𝟙 A)`, `necklaceMirror d d (𝟙 A) M` |
| `σ°_{A,A}(M,U)`, `σ°_{A,A}(U,M)` | `sigmaMirror d d M (𝟙 A)`, `sigmaMirror d d (𝟙 A) M` (cells `s1Mirror`, `s2Mirror`, (s3°) `cyclicShiftMirrorBraid A A' A A' = Θ^{mir}_{A,A} = Θ^m_L ≪≫ (Θ^m_R).symm` with its syllepsis components `ν_{A'⊗A,A'}` (L5^m) and `ν_{A',A⊗A'}` (R7^m), `s4Mirror`) |
| `P^{mir}_{A,A}` | `cyclicShiftMirror A d.dual A d.dual` |
| the necklace route `τ'^{mir}_M = Σ°⁺ ; κ°°(M,U) ; σ°(M,U) ; κ°°(U,M)⁻¹ ; (Σ°⁻)⁻¹` | `necklaceRouteMirror d M` |
| `τ''^{mir}_M = Σ°⁻ ; κ°°(U,M) ; σ°(U,M) ; κ°°(M,U)⁻¹ ; (Σ°⁺)⁻¹` | `necklaceRouteInvMirror d M` |
| CLAIM (a) `τ°^{mir}_M = τ'^{mir}_M` | `strandTransportMirror_eq_necklaceRouteMirror` (`sorry`) |
| CLAIM (b) `(τ°^{mir}_M)⁻¹ = τ''^{mir}_M` | `strandTransportMirror_inv_eq_necklaceRouteInvMirror` (`sorry`) |
| the involutivity `σ°(U,M) = σ°(M,U)⁻¹` (the node's note; not a node) | the hypothesis of `necklaceRouteInvMirror_eq_symm_of_sigma_involutive` and `strandTransportMirror_inv_eq_of_sigma_involutive` (proved: (b) from (a) and the involutivity) |

The cells of the node's REDUCED FORM, in the library: (E1) the tensorator `(tensorFun B).mapComp`,
`tensorLeftComp`/`tensorRightComp` (`ψ = tensorLeftMerge`, `Cattrace.Bicategory.Monoidal.TensorInterchangeLeft`),
the unit constraint `(tensorFun B).mapId`; (E2) the crossings `braidNat f g` at atoms, opened at tensor
1-cells by the hexagon variations `hexRVar₁` (second-argument forms (c)/(d), `braidNat_tensor_snd_right`,
`_snd_left`, for (t2°), (s2°), (s4°)) and `hexSVar₁` (first-argument forms (a)/(b), `braidNat_tensor_fst_right`,
`_fst_left`, for (t4°), (s1°)) of `BraidingNaturalityTensorFactor` (the mirror of the lower assignment), the
unit crossings `braidUnitRunitIso`, `braidUnitRunitInvIso` (`ShadowRearrangementUpper`, from `braidUnitBetaIso` of
`BraidingUnit`), `unitorsAgreeIso` (`UnitorsAgree`); (E3) `assocNat`, `assocInvNat`, `runitEquiv`, `lunitNat`,
`pentRev`, `leftTwoUnitorAssocInv`, `runitInvTensor`, `pentagonInvPairMirror`; (E4) the syllepsis `syllepsis X Y`
inside `cyclicShiftMirrorBraid`, and `braidNat_conjugate` (`BraidingConjugate`) for the expected mechanism;
the naturality of `braidNat` in 2-cells (`BraidingNaturality`).

## Import direction

The parent node `lem_shadow_zigzag_transport_eq_rearrangement_upper` lists this node as a proof
dependency, so its module (the mirror of G4's `Cattrace.Paper.ShadowZigzagTransport`: the full mirrored
transport `τ^{mir}_M = zigzagTransportMirror d M` with (t1°), (t7°), its β-transport `zigzagTransportUpper`,
and `gammaPrimeMirror`, `gammaDoublePrimeMirror`, `gammaPrimeUpper`, `gammaDoublePrimeUpper`) imports this
module, not conversely. Hence (t3°), (t6°) are built here from the ζ-cells of the upper pair, and
`strandTransportMirror d M` is the (t2°)-(t6°) part of that transport.

## Layout (re-cut of 2026-10-30, G1)

This module holds the DEFINITIONS and the proved helpers of the node `lem_pair_swap_eq_strand_transport_mirror`; the node's two
`sorry` theorems, `strandTransportMirror_eq_necklaceRouteMirror` and `strandTransportMirror_inv_eq_necklaceRouteInvMirror`
(CLAIMS (a) and (b) of the table above), are in `Cattrace.Paper.PairSwapStrandTransportMirror`, the node's statement module,
which imports this one. Reason (`dag/README.md`, layout rule (1)): the word-equation module
`Cattrace.Paper.PairSwapWordEquationMirror` (node `lem_pair_swap_word_equation_mirror`, G1) states its equations with
`kappaCoreMirror`, `sigmaPlusMirror`, `sigmaMinusMirror`, `strandTransportMirror` and `sigmaMirror`, and the proofs of the two
claims use those equations; so the theorem module must import the word-equation module, and the word-equation module must
import these definitions, which is a cycle unless the definitions live apart. The five-fold splittings come from
`Cattrace.Paper.PairSwapStrandTransportDefs` (the lower Defs module, imported above in place of the former
`Cattrace.Paper.PairSwapStrandTransport`). Everything below is the text of the former single module byte for byte, except
that import line and the two theorem blocks that moved out (record: `coord/changes/pairswap_defs_recut.md`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

/-! ### The mirrored opening `κ°°` without the splitting cell (k1°) -/

section Opened

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The opened word `Y°1 = C'_R ⊙ (1 ⊗ M) ⊙ (1 ⊗ R•_S) ⊙ (1 ⊗ (U_S ⊗ C'_S)) ⊙ (1 ⊗ a•_{S,S',S}) ⊙ (1 ⊗ (E'_S ⊗ U_S)) ⊙
(1 ⊗ L_S) ⊙ (1 ⊗ N) ⊙ b_{R',R} ⊙ E'_R` (`1 = U_{R'}`), the target of the cell `k1Mirror` of `kappaMirror` (the seven
whiskered factors of `1 ⊗ (M ⊙ T_S ⊙ N)`), in the bracketing in which `kappaMirror` leaves it. For
`dR = dS = d`, `N = 𝟙 A` it is the node's `Y°1`, for `M = 𝟙 A` its `Y°1'`. The mirror of `openedWordLower`. -/
abbrev openedWordMirror : unitObj B ⟶ unitObj B :=
  dR.coev ≫ (((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S)) ≫
    ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
      (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
      braid dR.dual R ≫ dR.ev))

/-- The mirrored opening `κ°°_{R,S}(M, N) : Y°1 ≅ Φ^{mir}_{R,S}(M, N)` of the mirrored necklace WITHOUT the
splitting cell (k1°): the node's `κ°° := (k2°) ; … ; (k20°)` of `def_shadow_rearrangement_either_side_upper`,
i.e. the cells `k2°`-`k20°` of `ShadowDatum.kappaMirror` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`),
copied verbatim with their whiskerings and glued by `≪⊗≫`, so that
`kappaMirror = eqToIso _ ≪⊗≫ k1° ≪⊗≫ kappaCoreMirror` holds by `rfl` (`kappaMirror_eq_kappaCoreMirror`). The
node separates (k1°) from the rest because its route `τ'^{mir}` starts after the unit box is inserted and
the block split (`Σ°^±`). The mirror of `kappaCoreLower`. -/
def kappaCoreMirror : openedWordMirror dR dS M N ≅ necklaceMirror dR dS M N :=
    -- k2°
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M)
      ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k3°
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M)
      ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k4°
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
      ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k5°
    whiskerRightIso (k5Mirror dR)
      (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫
        (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        braid dR.dual R ≫ dR.ev) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (k6Mirror dR dS)
        ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
          braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k7°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev)
      (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k8°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (k8Mirror dR dS M)
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
          (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k9°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
              (whiskerRightIso (k9Mirror dR N) (braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- k10°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerRightIso (k10Mirror dR dS N)
              ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- k11°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerRightIso (k11Mirror dR dS N)
            ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫
              braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- k12°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerRightIso (k12Mirror dR dS N)
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
            (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- k13°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N))
        (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k14°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerRightIso (k14Mirror dR dS) dR.ev)))) ≪⊗≫
    -- k15°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual)
              (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    -- k16°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (k16Mirror dR dS)
                    ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) dR.ev))))))))) ≪⊗≫
    -- k18°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (k18Mirror dR))))))))) ≪⊗≫
    -- k19°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B)))))))))) ≪⊗≫
    -- k20°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) unitorsAgreeIso)))))))) ≪⊗≫
    Iso.refl _

/-- `kappaMirror` is `eqToIso ; k1° ; kappaCoreMirror`, by definition (the tail of the composite is a
subterm, since `≪⊗≫` associates to the right). The mirror of `kappaLower_eq_kappaCoreLower`. -/
theorem kappaMirror_eq_kappaCoreMirror :
    kappaMirror dR dS M N =
      eqToIso (mirrorShadowFunctor_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫
        whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
        kappaCoreMirror dR dS M N :=
  rfl

end Opened

/-! ### The mirrored strand transport `τ°^{mir}_M` and the necklace routes `τ'^{mir}_M`, `τ''^{mir}_M` -/

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- (t3°) The zigzag exchange at `E'` for the upper pair `p = (A, A', E', C')`: `(T ⊗ 1) ⊙ E' ⇒ (U_A ⊗ T') ⊙ E'`,
the node's `ζ_E^A ; (ζ_E^{A'})⁻¹` (`lem_coherent_dual_pair_zigzag_ev` read for the upper datum): the block `T ⊗ 1`
split into its five whiskered factors (`tensorRightFivefold`, the cells the node suppresses), the structural
isomorphism `ζ_E^A = DualPair.zetaEvL p` (the cusp-on-`L = A` half) to the meeting word
`Z_E^{up} ⊙ r_I = p.zigzagEvWord` (the inner `E'` and the outer `E'` interchanged, through `e ⊗ e`, with the
unit cells at `I`, the `a`-cells, the 2-unitors and `π` of Pstrągowski's Figure fig:axiom_1 FOR THIS PAIR IN
`B`), the inverse of `ζ_E^{A'} = DualPair.zetaEvR p` (the cusp-on-`R = A'` half) back from it, and the five
factors of `U_A ⊗ T'` merged again (`tensorLeftFivefold⁻¹`). The roles of the two halves are exchanged
relative to the lower `zigzagExchangeEv` (`zetaEvR ≪≫ zetaEvL.symm` there), because Pstrągowski's letters
are unpermuted on this side; the cells are `B`'s own for the pair, not the dictionary images of the lower
ones (they differ by coherence cells of `B`, the modules' "The mirror"). No cusp occurs. -/
def zigzagExchangeEvMirror : (d.T ⊗ₘ 𝟙 d.dual) ≫ d.ev ≅ (𝟙 A ⊗ₘ d.TDual) ≫ d.ev :=
  whiskerRightIso
      (tensorRightFivefold (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A) (d.ev ⊗ₘ 𝟙 A)
        (lunit A) d.dual)
      d.ev ≪≫
    d.upperToOneDualizableData.toDualPair.zetaEvL ≪≫
    d.upperToOneDualizableData.toDualPair.zetaEvR.symm ≪≫
    whiskerRightIso
      (tensorLeftFivefold A (lunitInv d.dual) (d.coev ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)
        (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm
      d.ev

/-- (t6°) The zigzag exchange at `C'` for the upper pair: `C' ⊙ (T' ⊗ U_A) ⇒ C' ⊙ (1 ⊗ T)`, the node's
`ζ_C^{A'} ; (ζ_C^A)⁻¹` (`lem_coherent_dual_pair_zigzag_coev` read for the upper datum): the block `T' ⊗ U_A` split
into its five whiskered factors (`tensorRightFivefold`), `ζ_C^{A'} = DualPair.zetaCoevR p` (the cusp-on-`R = A'`
half) to the meeting word `Z_C^{up} = p.zigzagCoevWord` (the two coevaluations interchanged, through `c ⊗ c`,
Figure fig:axiom_2 for this pair in `B`), the inverse of `ζ_C^A = DualPair.zetaCoevL p` (the cusp-on-`L = A`
half), and the five factors of `1 ⊗ T` merged again (`tensorLeftFivefold⁻¹`). Roles exchanged relative to
the lower `zigzagExchangeCoev` (`zetaCoevL ≪≫ zetaCoevR.symm` there). No cusp occurs. -/
def zigzagExchangeCoevMirror : d.coev ≫ (d.TDual ⊗ₘ 𝟙 A) ≅ d.coev ≫ (𝟙 d.dual ⊗ₘ d.T) :=
  whiskerLeftIso d.coev
      (tensorRightFivefold (lunitInv d.dual) (d.coev ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)
        (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual) A) ≪≫
    d.upperToOneDualizableData.toDualPair.zetaCoevR ≪≫
    d.upperToOneDualizableData.toDualPair.zetaCoevL.symm ≪≫
    whiskerLeftIso d.coev
      (tensorLeftFivefold d.dual (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A) (d.ev ⊗ₘ 𝟙 A)
        (lunit A)).symm

/-- The node's `X°1 = C' ⊙ (1 ⊗ M) ⊙ (1 ⊗ T) ⊙ b' ⊙ E'`: the double loop of `B(I, I)` with the inner pair
`(C', E')` (inside `T`) AFTER the box `M` on the strand `A1`, `M` and the inner pair on the upper strand `A`, the
strand `A'` below. Strands: the outer `C'` creates `a1 A1` (`a1 = A'` in the first slot), the inner `C'` creates
`a2 A2` to the right of `A1`, `M` acts on `A1`, the inner `E'` consumes `(A1, a2)`, `b' = b_{a1,A2}` crosses the two
survivors, the outer `E'` consumes `(A2, a1)`. It is `Sh°(M ⊙ T)` with the block `1 ⊗ (M ⊙ T)` split by (t1°).
The mirror of `doubleLoopAfter`. -/
abbrev doubleLoopAfterMirror : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 d.dual ⊗ₘ M) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ braid d.dual A ≫ d.ev

/-- The node's `X°6 = C' ⊙ (1 ⊗ T) ⊙ (1 ⊗ M) ⊙ b' ⊙ E'`: the double loop with the inner pair BEFORE the box
`M`; it is `Sh°(T ⊙ M)` with the block `1 ⊗ (T ⊙ M)` split by (t7°)⁻¹. The mirror of `doubleLoopBefore`. -/
abbrev doubleLoopBeforeMirror : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev

/-- **The mirrored strand transport** `τ°^{mir}_M : X°1 ≅ X°6`, the node's composite
`(t2°) ; (t3°) ; (t4°) ; (t5°) ; (t6°)` of the cells of the mirrored zigzag transport `τ^{mir}_M` of
`lem_shadow_zigzag_transport_eq_rearrangement_upper` (whose (t1°), (t7°) are the tensorators `ψ⁻¹`, `ψ`
splitting and merging `1 ⊗ (M ⊙ T)`, `1 ⊗ (T ⊙ M)`): the inner block `1 ⊗ T` through the crossing
(`b'_{(1,T)} = braidNat (𝟙 d.dual) d.T`), the zigzag exchange at `E'` (`zigzagExchangeEvMirror`), `U_A ⊗ T'` back
through the crossing (`b'⁻¹_{(T',U)} = (braidNat d.TDual (𝟙 A)).symm`), `T' ⊗ U_A` past `M`
(`ξ^{mir}_{T',M} = blockInterchange d.TDual M`), the zigzag exchange at `C'` (`zigzagExchangeCoevMirror`), each
whiskered by the factors it does not touch and glued by `≪⊗≫` (the associators of `B`). Every cell is a
structural isomorphism of `B`; no cusp occurs; no strand crosses another strand twice. The mirror of
`strandTransport`, cell for cell (`braidNat f g ↔ braidNat g f`, `(blockInterchange M T').symm ↔
blockInterchange T' M`). -/
def strandTransportMirror : doubleLoopAfterMirror d M ≅ doubleLoopBeforeMirror d M :=
  Iso.refl _ ≪⊗≫
    -- (t2°)
    whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M)
      (whiskerRightIso (braidNat (𝟙 d.dual) d.T) d.ev)) ≪⊗≫
    -- (t3°)
    whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M)
      (whiskerLeftIso (braid d.dual A) (zigzagExchangeEvMirror d))) ≪⊗≫
    -- (t4°)
    whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M)
      (whiskerRightIso (braidNat d.TDual (𝟙 A)).symm d.ev)) ≪⊗≫
    -- (t5°)
    whiskerLeftIso d.coev
      (whiskerRightIso (blockInterchange d.TDual M) (braid d.dual A ≫ d.ev)) ≪⊗≫
    -- (t6°)
    whiskerRightIso (zigzagExchangeCoevMirror d) ((𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A ≫ d.ev)) ≪⊗≫
    Iso.refl _

/-- `Σ°⁺_M : X°1 ≅ Y°1` (the node's statement and `lem_shadow_zigzag_transport_eq_rearrangement_upper`
step 4): the unit box `1 ⊗ U_A` inserted after the block, `(1 ⊗ T) ⇒ (1 ⊗ T) ⊙ U_{A'⊗A} ⇒ (1 ⊗ T) ⊙ (1 ⊗ U_A)`
(`r°⁻¹` of `B` and the inverse unit constraint `ι⁻¹_{A',A} = ((tensorFun B).mapId (A', A)).symm`), then `1 ⊗ T`
split into its five whiskered factors (`tensorLeftFivefold`, four `ψ⁻¹` in the order of (k1°)), whiskered
by `C'`, `1 ⊗ M` and `b' ⊙ E'`. In the Gray skeleton `Σ°⁺_M` is an identity (strict unit strand). The mirror of
`sigmaPlus` (the unit axioms of `⊗` are used at `(1, T)` in place of `(T, 1)`). -/
def sigmaPlusMirror : doubleLoopAfterMirror d M ≅ openedWordMirror d d M (𝟙 A) :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M) (whiskerRightIso
    ((Bicategory.rightUnitor (𝟙 d.dual ⊗ₘ d.T)).symm ≪≫
      whiskerLeftIso (𝟙 d.dual ⊗ₘ d.T) ((tensorFun B).mapId (d.dual, A)).symm ≪≫
      whiskerRightIso
        (tensorLeftFivefold d.dual (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A)
          (d.ev ⊗ₘ 𝟙 A) (lunit A))
        (𝟙 d.dual ⊗ₘ 𝟙 A))
    (braid d.dual A ≫ d.ev))) ≪⊗≫ Iso.refl _

/-- `Σ°⁻_M : X°6 ≅ Y°1'`: the unit box `1 ⊗ U_A` inserted before the block, `(1 ⊗ T) ⇒ U_{A'⊗A} ⊙ (1 ⊗ T) ⇒
(1 ⊗ U_A) ⊙ (1 ⊗ T)` (`l°⁻¹` and `ι⁻¹_{A',A}`), then `1 ⊗ T` split into its five factors (`tensorLeftFivefold`),
whiskered by `C'` and `(1 ⊗ M) ⊙ b' ⊙ E'`; the mirror of `Σ°⁺_M` at the other end of the loop
(`(k1°)⁻¹ ; Sh°(l°_{T⊙M}) = (Σ°⁻_M)⁻¹ ; (t7°)` in the parent node's step 4). The mirror of `sigmaMinus`. -/
def sigmaMinusMirror : doubleLoopBeforeMirror d M ≅ openedWordMirror d d (𝟙 A) M :=
  whiskerLeftIso d.coev (whiskerRightIso
    ((Bicategory.leftUnitor (𝟙 d.dual ⊗ₘ d.T)).symm ≪≫
      whiskerRightIso ((tensorFun B).mapId (d.dual, A)).symm (𝟙 d.dual ⊗ₘ d.T) ≪≫
      whiskerLeftIso (𝟙 d.dual ⊗ₘ 𝟙 A)
        (tensorLeftFivefold d.dual (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A)
          (d.ev ⊗ₘ 𝟙 A) (lunit A)))
    ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- **The mirrored necklace route** `τ'^{mir}_M := Σ°⁺_M ; κ°°_{A,A}(M,U) ; σ°_{A,A}(M,U) ; κ°°_{A,A}(U,M)⁻¹ ;
(Σ°⁻_M)⁻¹ : X°1 ≅ X°6` (the node's statement, from `lem_shadow_zigzag_transport_eq_rearrangement_upper`
step 4): insert the unit box and split the block (`sigmaPlusMirror`), open the circuit to the mirrored
necklace `Φ^{mir}_{A,A}(M, U)` (`kappaCoreMirror`, the cells (k2°)-(k20°) of
`def_shadow_rearrangement_either_side_upper` with `R = S = A`, `N = U`), swap the two pairs
(`sigmaMirror d d M (𝟙 A)`: `b_{(C',C')}⁻¹`, `b_{((1⊗U),(1⊗M))}⁻¹`, `Θ^{mir}_{A,A}` with its two syllepsis components,
`b_{(E',E')}`), close the necklace around the other pair (`(kappaCoreMirror d d (𝟙 A) M).symm`), remove the
unit box (`(sigmaMinusMirror d M).symm`). It is the part of `γ'^{mir}_M = Sh°(M ◁ r°_T⁻¹) ; γ°_{M,U} ; Sh°(l°_{T⊙M})`
between (t1°) and (t7°). On this side the strands of the first pair cross those of the second pair twice
(in `b_{A'⊗A,A'⊗A}` of (s1°)-(s2°) and inside `P^{mir}_{A,A}` in (s3°)-(s4°)); the two `ν` of `Θ^{mir}_{A,A}` remove
the two full twists. The mirror of `necklaceRoute`. -/
def necklaceRouteMirror : doubleLoopAfterMirror d M ≅ doubleLoopBeforeMirror d M :=
  sigmaPlusMirror d M ≪≫ kappaCoreMirror d d M (𝟙 A) ≪≫ sigmaMirror d d M (𝟙 A) ≪≫
    (kappaCoreMirror d d (𝟙 A) M).symm ≪≫ (sigmaMinusMirror d M).symm

/-- `τ''^{mir}_M := Σ°⁻_M ; κ°°_{A,A}(U,M) ; σ°_{A,A}(U,M) ; κ°°_{A,A}(M,U)⁻¹ ; (Σ°⁺_M)⁻¹ : X°6 ≅ X°1` (the node's
claim (b)): the mirrored necklace route the other way around the loop, whose swap
`σ°(U,M) = sigmaMirror d d (𝟙 A) M` has the inner pair of `X°6` as its first factor (the box `M` on the other
factor). It is the part of `γ''^{mir}_M = Sh°(l°_{T⊙M}⁻¹) ; γ°_{U,M} ; Sh°(M ◁ r°_T)` between (t7°)⁻¹ and (t1°)⁻¹.
The mirror of `necklaceRouteInv`. -/
def necklaceRouteInvMirror : doubleLoopBeforeMirror d M ≅ doubleLoopAfterMirror d M :=
  sigmaMinusMirror d M ≪≫ kappaCoreMirror d d (𝟙 A) M ≪≫ sigmaMirror d d (𝟙 A) M ≪≫
    (kappaCoreMirror d d M (𝟙 A)).symm ≪≫ (sigmaPlusMirror d M).symm

/-- The algebra of the node's step 3: if the mirrored necklace swap is involutive,
`σ°_{A,A}(U,M) = σ°_{A,A}(M,U)⁻¹`, then the mirrored necklace route the other way is the inverse of the
mirrored necklace route, `τ''^{mir}_M = (τ'^{mir}_M)⁻¹` (cancellations in the hom-category `B(I, I)` only). The
involutivity itself is not a node: the node proves (b) directly. The mirror of
`necklaceRouteInv_eq_symm_of_sigma_involutive`. -/
theorem necklaceRouteInvMirror_eq_symm_of_sigma_involutive
    (h : sigmaMirror d d (𝟙 A) M = (sigmaMirror d d M (𝟙 A)).symm) :
    necklaceRouteInvMirror d M = (necklaceRouteMirror d M).symm := by
  simp only [necklaceRouteInvMirror, necklaceRouteMirror, h, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc]

/-- Claim (b) follows from claim (a) and the involutivity of the mirrored necklace swap (the node's note:
the alternative route to (b)). The mirror of `strandTransport_inv_eq_of_sigma_involutive`. -/
theorem strandTransportMirror_inv_eq_of_sigma_involutive
    (hA : (strandTransportMirror d M).hom = (necklaceRouteMirror d M).hom)
    (h : sigmaMirror d d (𝟙 A) M = (sigmaMirror d d M (𝟙 A)).symm) :
    (strandTransportMirror d M).inv = (necklaceRouteInvMirror d M).hom := by
  rw [necklaceRouteInvMirror_eq_symm_of_sigma_involutive d M h, Iso.symm_hom, Iso.ext hA]

end Core

end ShadowDatum

end Cattrace
