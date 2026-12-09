import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.BraidingConjugate
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.CoherentDualPairZigzagEv
import Cattrace.Paper.CoherentDualPairZigzagCoev

/-!
# The pair swap equals the strand transport (the coherence core of the zigzag transport, lower side)

DAG node `lem_pair_swap_eq_strand_transport`, the coherence core that G2 isolated from
`lem_shadow_zigzag_transport_eq_rearrangement`. Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`): not stated; it is the
coherence identity behind the unlabeled arrow `γ` of Figure 6.13 (`II-shadow_isomorphism.tex`) and the
region `A2 → A3` of Figure 6.15 (`II-shadow_isomorphism_unit.tex`, line 1111: "commute by the naturality of
the monoidal symmetry map and the unit maps"). Its two sides are the composites fixed in
`def_shadow_rearrangement_either_side` (the opening `κ`, the swap `σ` with `Θ_{A,A}` of
`lem_cyclic_shift_braiding_compat`; `Cattrace.Bicategory.Monoidal.ShadowRearrangement`) and in
`lem_shadow_zigzag_transport_eq_rearrangement` (the cells (t2)-(t6) of the zigzag transport, with the
zigzag exchanges of Pstrągowski's Swallowtail figures `fig:axiom_1/2_coherent_dual_pair`,
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`
lines 700-830; `Cattrace.Paper.CoherentDualPairZigzagEv`, `CoherentDualPairZigzagCoev`).

## Setting

`B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`), `d : ShadowDatum .lower A` a
lower datum with `A' = d.dual`, `C' = d.coev : I → A ⊗ A'`, `E' = d.ev : A' ⊗ A → I`; NO cusp is part of the
data: the fields `d.triangle`, `d.triangleDual` occur nowhere below, so everything is stated for every
lower datum, without a coherence hypothesis. `b = braid A A'`, `U = 𝟙 A`, `1 = 𝟙 A'`, `M : A ⟶ A`; triangle
1-cells `T = d.T = L•_A ⊙ (C' ⊗ U) ⊙ a_{A,A',A} ⊙ (U ⊗ E') ⊙ R_A` and
`T' = d.TDual = R•_{A'} ⊙ (1 ⊗ C') ⊙ a•_{A',A,A'} ⊙ (E' ⊗ 1) ⊙ L_{A'}`. Composition is diagrammatic (`f ≫ g` is
the paper's `f ⊙ g`); `X ⊗ f` is `𝟙 X ⊗ₘ f`; `a•, L•, R•` are `assocInv, lunitInv, runitInv`; the
associators of `B` between the cells are inserted by `≪⊗≫`. In Pstrągowski's letters the datum is the
dual pair `p = d.toOneDualizableData.toDualPair : DualPair A' A` (`p.coev = C'`, `p.ev = E'`, by `rfl`).

## Names: the node's letters → this module

| node | here |
|---|---|
| `X1 = C' ⊙ (M ⊗ 1) ⊙ (T ⊗ 1) ⊙ b ⊙ E'` (inner pair after the box) | `doubleLoopAfter d M` |
| `X6 = C' ⊙ (T ⊗ 1) ⊙ (M ⊗ 1) ⊙ b ⊙ E'` (inner pair before the box) | `doubleLoopBefore d M` |
| the strand transport `τ°_M = (t2) ; (t3) ; (t4) ; (t5) ; (t6) : X1 ⇒ X6` | `strandTransport d M` |
| (t2) `b_{(T,1)}` | `braidNat d.T (𝟙 d.dual)` |
| (t3) `ζ_E^A ; (ζ_E^{A'})⁻¹`, the zigzag exchange at `E'` | `zigzagExchangeEv d` (`DualPair.zetaEvR ≪≫ zetaEvL.symm` of `p`, between the five-fold splittings `tensorLeftFivefold`, `tensorRightFivefold`) |
| (t4) `b⁻¹_{(U,T')}` | `(braidNat (𝟙 A) d.TDual).symm` |
| (t5) `ξ_{M,T'}`, the tensorator exchange of `M` and `T'` | `(blockInterchange M d.TDual).symm` |
| (t6) `ζ_C^{A'} ; (ζ_C^A)⁻¹`, the zigzag exchange at `C'` | `zigzagExchangeCoev d` (`zetaCoevL ≪≫ zetaCoevR.symm`) |
| `Σ⁺_M : X1 ⇒ Y1`, `Σ⁻_M : X6 ⇒ Y1'` (unit box `U ⊗ 1` inserted by `r°⁻¹` resp. `l°⁻¹` and `ι⁻¹_{A,A'}`, `T ⊗ 1` split into its five factors by `φ⁻¹`) | `sigmaPlus d M`, `sigmaMinus d M` (`(Bicategory.rightUnitor _).symm` resp. `(Bicategory.leftUnitor _).symm`, `((tensorFun B).mapId (A, A')).symm`, `tensorRightFivefold`) |
| `Y1`, `Y1'`, the words after (k1) | `openedWordLower d d M (𝟙 A)`, `openedWordLower d d (𝟙 A) M` |
| `κ°_{A,A}(M,U) = (k2) ; (k3) ; (k4) ; (k5)`, `κ°_{A,A}(U,M)` | `kappaCoreLower d d M (𝟙 A)`, `kappaCoreLower d d (𝟙 A) M` (the cells `k2`-`k20` of `kappaLower`, verbatim; `kappaLower_eq_kappaCoreLower`) |
| `Ω = Φ_{A,A}(M,U)`, `Ω' = Φ_{A,A}(U,M)` | `necklaceLower d d M (𝟙 A)`, `necklaceLower d d (𝟙 A) M` |
| `σ_{A,A}(M,U)`, `σ_{A,A}(U,M)` | `sigmaLower d d M (𝟙 A)`, `sigmaLower d d (𝟙 A) M` (cells `s1`, `s2`, (s3) `cyclicShiftBraid A A' A A' = Θ_{A,A} = Θ_L ≪≫ Θ_R.symm` with its syllepsis components `ν_{A',A⊗A'}` (L5) and `ν_{A'⊗A,A'}` (R7), `s4`) |
| `P_{A,A}` | `cyclicShift A d.dual A d.dual` |
| the necklace route `τ'_M = Σ⁺ ; κ°(M,U) ; σ(M,U) ; κ°(U,M)⁻¹ ; (Σ⁻)⁻¹` | `necklaceRoute d M` |
| `τ''_M = Σ⁻ ; κ°(U,M) ; σ(U,M) ; κ°(M,U)⁻¹ ; (Σ⁺)⁻¹` | `necklaceRouteInv d M` |
| CLAIM (a) `τ°_M = τ'_M` | `strandTransport_eq_necklaceRoute` (`sorry`) |
| CLAIM (b) `(τ°_M)⁻¹ = τ''_M` | `strandTransport_inv_eq_necklaceRouteInv` (`sorry`) |
| the involutivity `σ(U,M) = σ(M,U)⁻¹` (the node's note; not a node) | the hypothesis of `necklaceRouteInv_eq_symm_of_sigma_involutive` and `strandTransport_inv_eq_of_sigma_involutive` (proved: (b) from (a) and the involutivity) |

The cells of the node's REDUCED FORM, in the library: (E1) the tensorator `(tensorFun B).mapComp`,
`tensorLeftComp`/`tensorRightComp` (`φ = tensorRightMerge`, `Cattrace.Bicategory.Monoidal.TensorInterchange`),
the unit constraint `(tensorFun B).mapId`; (E2) the crossings `braidNat f g` at atoms, opened at tensor
1-cells by the hexagon variations `hexSVar₁`, `hexRVar₁` (`braidNat_tensor_fst_right`, `_fst_left`,
`_snd_right`, `_snd_left` of `BraidingNaturalityTensorFactor`), the unit crossings `braidUnitLunitIso`,
`braidUnitLunitInvIso` (`BraidingUnit`), `unitorsAgreeIso` (`UnitorsAgree`); (E3) `assocNat`, `assocInvNat`,
`lunitEquiv`, `runitNat`, `pentagonator`, `rightTwoUnitor`, `lunitInvTensor`, `pentagonInvPair`; (E4) the
syllepsis `syllepsis X Y` inside `cyclicShiftBraid`, and `braidNat_conjugate` (`BraidingConjugate`) for the
expected mechanism; the naturality of `braidNat` in 2-cells (`BraidingNaturality`).

## Import direction

The parent node lists this node as a proof dependency, so G4's `Cattrace.Paper.ShadowZigzagTransport`
(the full transport `γ°_M = zigzagTransport d M` with (t1), (t7), and `gammaPrime`, `gammaDoublePrime`)
imports this module, not conversely. Hence (t3), (t6) and the five-fold splittings are built here from
the ζ-cells, with bodies identical to that module's `zigzagEvExchange`, `zigzagCoevExchange`,
`tensorLeftSplit₅`, `tensorRightSplit₅` (so `zigzagEvExchange d = zigzagExchangeEv d` etc. hold by `rfl`
there), under other names to avoid the clash; and `strandTransport d M` is the (t2)-(t6) part of
`zigzagTransport d M`, which equals `eqToIso _ ≪≫ ((t1) ≪⊗≫ strandTransport d M ≪⊗≫ (t7)) ≪≫ (eqToIso _).symm`
up to the reassociation that `≪⊗≫` performs.

## Layout (re-cut of 2026-10-30, G1)

This module holds the DEFINITIONS and the proved helpers of the node `lem_pair_swap_eq_strand_transport`; the node's two
`sorry` theorems, `strandTransport_eq_necklaceRoute` and `strandTransport_inv_eq_necklaceRouteInv` (CLAIMS (a) and (b) of the
table above), are in `Cattrace.Paper.PairSwapStrandTransport`, the node's statement module, which imports this one. Reason
(`dag/README.md`, layout rule (1)): the word-equation module `Cattrace.Paper.PairSwapWordEquation` (node
`lem_pair_swap_word_equation`, G2) states its equations with `kappaCoreLower`, `sigmaPlus`, `sigmaMinus`, `strandTransport` and
`sigmaLower`, and the proofs of the two claims use those equations; so the theorem module must import the word-equation module,
and the word-equation module must import these definitions, which is a cycle unless the definitions live apart. Everything
below is the text of the former single module byte for byte, except that the two theorem blocks moved out (record:
`coord/changes/pairswap_defs_recut.md`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- Splitting a five-factor 1-cell whiskered on the left by the 0-cell `X` into its five whiskered
factors: `U_X ⊗ (s₁ ⊙ s₂ ⊙ s₃ ⊙ s₄ ⊙ s₅) ≅ (U_X ⊗ s₁) ⊙ (U_X ⊗ s₂) ⊙ (U_X ⊗ s₃) ⊙ (U_X ⊗ s₄) ⊙ (U_X ⊗ s₅)`,
four inverse tensorators `tensorLeftComp` (the node's `φ⁻¹` of `lem_tensor_interchange_unit_strand_assoc`
on the other side; the cells `DualPair.tensorLCuspR`, `tensorRCuspL` of
`Cattrace.Bicategory.Monoidal.CoherentDualPair` apply them after the cusp, here there is no cusp). Body
identical to `tensorLeftSplit₅` of `Cattrace.Paper.ShadowZigzagTransport`, which imports this module. -/
def tensorLeftFivefold (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃)
    (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) :
    𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ≅
      (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) :=
  (tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅)).symm ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ s₁) ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅)).symm ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ s₂) ((tensorLeftComp X s₃ (s₄ ≫ s₅)).symm ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ s₃) (tensorLeftComp X s₄ s₅).symm))

/-- Splitting a five-factor 1-cell whiskered on the right by the 0-cell `W`:
`(s₁ ⊙ s₂ ⊙ s₃ ⊙ s₄ ⊙ s₅) ⊗ U_W ≅ (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ⊙ (s₃ ⊗ U_W) ⊙ (s₄ ⊗ U_W) ⊙ (s₅ ⊗ U_W)`, four inverse
tensorators `tensorRightComp`, i.e. four of the node's `φ⁻¹ = (tensorRightMerge _ _ W)⁻¹`
(`lem_tensor_interchange_unit_strand_assoc`), in the nesting of (k1) of
`def_shadow_rearrangement_either_side` (`ShadowDatum.k1`). Body identical to `tensorRightSplit₅` of
`Cattrace.Paper.ShadowZigzagTransport`. -/
def tensorRightFivefold {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃)
    (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (W : B) :
    (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ⊗ₘ 𝟙 W ≅
      (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) ≫ (s₃ ⊗ₘ 𝟙 W) ≫ (s₄ ⊗ₘ 𝟙 W) ≫ (s₅ ⊗ₘ 𝟙 W) :=
  (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅) W).symm ≪≫
    whiskerLeftIso (s₁ ⊗ₘ 𝟙 W) ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅) W).symm ≪≫
      whiskerLeftIso (s₂ ⊗ₘ 𝟙 W) ((tensorRightComp s₃ (s₄ ≫ s₅) W).symm ≪≫
        whiskerLeftIso (s₃ ⊗ₘ 𝟙 W) (tensorRightComp s₄ s₅ W).symm))

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

/-! ### The opening `κ°` without the splitting cell (k1) -/

section Opened

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- The opened word `Y1 = C'_R ⊙ (M ⊗ 1) ⊙ (L•_S ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ⊙ (a_{S,S',S} ⊗ 1) ⊙ ((U_S ⊗ E'_S) ⊗ 1) ⊙
(R_S ⊗ 1) ⊙ (N ⊗ 1) ⊙ b_{R,R'} ⊙ E'_R`, the target of the cell `k1` of `kappaLower` (the seven whiskered
factors of `(M ⊙ T_S ⊙ N) ⊗ 1`), in the bracketing in which `kappaLower` leaves it. For `dR = dS = d`,
`N = 𝟙 A` it is the node's `Y1`, for `M = 𝟙 A` its `Y1'`. -/
abbrev openedWordLower : unitObj B ⟶ unitObj B :=
  dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫
    (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
      ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
      braid R dR.dual ≫ dR.ev))

/-- The opening `κ°_{R,S}(M, N) : Y1 ≅ Φ_{R,S}(M, N)` of the necklace WITHOUT the splitting cell (k1): the
node's `κ° := (k2) ; (k3) ; (k4) ; (k5)` of `def_shadow_rearrangement_either_side`, i.e. the cells `k2`-`k20`
of `ShadowDatum.kappaLower` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), copied verbatim with
their whiskerings and glued by `≪⊗≫`, so that `kappaLower = eqToIso _ ≪⊗≫ k1 ≪⊗≫ kappaCoreLower` holds by
`rfl` (`kappaLower_eq_kappaCoreLower`). The node `lem_pair_swap_eq_strand_transport` separates (k1) from
the rest because its route `τ'` starts after the unit box is inserted and the block split (`Σ^±`). -/
def kappaCoreLower : openedWordLower dR dS M N ≅ necklaceLower dR dS M N :=
    -- k2
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M)
      (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
        braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k3
    whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M)
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k4
    whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
      (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k5
    whiskerRightIso (k5 dR)
      (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
        braid R dR.dual ≫ dR.ev) ≪⊗≫
    -- k6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
      (whiskerRightIso (k6 dR dS)
        (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k7
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev)
      (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k8
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (k8 dR dS M)
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k9
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
            (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
              (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- k10
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
            (whiskerRightIso (k10 dR dS N)
              ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- k11
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
          (whiskerRightIso (k11 dR dS N)
            (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫
              braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- k12
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerRightIso (k12 dR dS N)
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- k13
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
        (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k14
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫
    -- k15
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S)
              ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
    -- k16
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerRightIso (k16 dR dS)
                    ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫
    -- k17
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev)
                    (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫
    -- k18
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫
    -- k19
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫
    -- k20
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm)))))))) ≪⊗≫
    Iso.refl _

/-- `kappaLower` is `eqToIso ; k1 ; kappaCoreLower`, by definition (the tail of the composite is a
subterm, since `≪⊗≫` associates to the right). -/
theorem kappaLower_eq_kappaCoreLower :
    kappaLower dR dS M N =
      eqToIso (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫
        whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS M N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
        kappaCoreLower dR dS M N :=
  rfl

end Opened

/-! ### The strand transport `τ°_M` and the necklace routes `τ'_M`, `τ''_M` -/

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- (t3) The zigzag exchange at `E'`: `(1 ⊗ T) ⊙ E' ⇒ (T' ⊗ U_A) ⊙ E'`, the node's `ζ_E^A ; (ζ_E^{A'})⁻¹`
(`lem_coherent_dual_pair_zigzag_ev`): the block `1 ⊗ T` split into its five whiskered factors
(`tensorLeftFivefold`, the cells the node suppresses), the structural isomorphism `ζ_E^A = DualPair.zetaEvR`
to the meeting word `Z_E ⊙ l_I = p.zigzagEvWord` (the inner `E'` and the outer `E'` interchanged, through
`e ⊗ e`, with the unit cells at `I`, three `a`-cells and `π` of Pstrągowski's Figure fig:axiom_1), the
inverse of `ζ_E^{A'} = DualPair.zetaEvL` back from it, and the five factors of `T' ⊗ U_A` merged again
(`tensorRightFivefold⁻¹`). No cusp occurs. Body identical to `zigzagEvExchange` of
`Cattrace.Paper.ShadowZigzagTransport`. -/
def zigzagExchangeEv : (𝟙 d.dual ⊗ₘ d.T) ≫ d.ev ≅ (d.TDual ⊗ₘ 𝟙 A) ≫ d.ev :=
  whiskerRightIso
      (tensorLeftFivefold d.dual (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
        (runit A))
      d.ev ≪≫
    d.toOneDualizableData.toDualPair.zetaEvR ≪≫
    d.toOneDualizableData.toDualPair.zetaEvL.symm ≪≫
    whiskerRightIso
      (tensorRightFivefold (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev) (assocInv d.dual A d.dual)
        (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual) A).symm
      d.ev

/-- (t6) The zigzag exchange at `C'`: `C' ⊙ (U_A ⊗ T') ⇒ C' ⊙ (T ⊗ 1)`, the node's `ζ_C^{A'} ; (ζ_C^A)⁻¹`
(`lem_coherent_dual_pair_zigzag_coev`): the block `U_A ⊗ T'` split into its five whiskered factors
(`tensorLeftFivefold`), `ζ_C^{A'} = DualPair.zetaCoevL` to the meeting word `Z_C = p.zigzagCoevWord` (the two
coevaluations interchanged, through `c ⊗ c`, Figure fig:axiom_2), the inverse of `ζ_C^A = DualPair.zetaCoevR`,
and the five factors of `T ⊗ 1` merged again (`tensorRightFivefold⁻¹`). No cusp occurs. Body identical to
`zigzagCoevExchange` of `Cattrace.Paper.ShadowZigzagTransport`. -/
def zigzagExchangeCoev : d.coev ≫ (𝟙 A ⊗ₘ d.TDual) ≅ d.coev ≫ (d.T ⊗ₘ 𝟙 d.dual) :=
  whiskerLeftIso d.coev
      (tensorLeftFivefold A (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev) (assocInv d.dual A d.dual)
        (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)) ≪≫
    d.toOneDualizableData.toDualPair.zetaCoevL ≪≫
    d.toOneDualizableData.toDualPair.zetaCoevR.symm ≪≫
    whiskerLeftIso d.coev
      (tensorRightFivefold (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev) (runit A)
        d.dual).symm

/-- The node's `X1 = C' ⊙ (M ⊗ 1) ⊙ (T ⊗ 1) ⊙ b ⊙ E'`: the double loop of `B(I, I)` with the inner pair
`(C', E')` (inside `T`) AFTER the box `M` on the strand `A1`. Strands: the outer `C'` creates `A1 a1`, the
inner `C'` creates `A2 a2`, `M` acts on `A1`, the inner `E'` consumes `(a2, A1)`, `b` crosses the two survivors,
the outer `E'` consumes them. It is `Sh(M ⊙ T)` with the block `(M ⊙ T) ⊗ 1` split by (t1). -/
abbrev doubleLoopAfter : unitObj B ⟶ unitObj B :=
  d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev

/-- The node's `X6 = C' ⊙ (T ⊗ 1) ⊙ (M ⊗ 1) ⊙ b ⊙ E'`: the double loop with the inner pair BEFORE the box
`M`; it is `Sh(T ⊙ M)` with the block `(T ⊙ M) ⊗ 1` split by (t7)⁻¹. -/
abbrev doubleLoopBefore : unitObj B ⟶ unitObj B :=
  d.coev ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev

/-- **The strand transport** `τ°_M : X1 ≅ X6`, the node's composite `(t2) ; (t3) ; (t4) ; (t5) ; (t6)` of the
cells of the zigzag transport `γ°_M` of `lem_shadow_zigzag_transport_eq_rearrangement` (whose (t1), (t7)
are the tensorators splitting and merging `(M ⊙ T) ⊗ 1`, `(T ⊙ M) ⊗ 1`): the inner block `T ⊗ 1` through
the crossing (`b_{(T,1)} = braidNat d.T (𝟙 d.dual)`), the zigzag exchange at `E'` (`zigzagExchangeEv`), `T' ⊗ U`
back through the crossing (`b⁻¹_{(U,T')} = (braidNat (𝟙 A) d.TDual).symm`), `U ⊗ T'` past `M`
(`ξ_{M,T'} = (blockInterchange M d.TDual).symm`), the zigzag exchange at `C'` (`zigzagExchangeCoev`), each
whiskered by the factors it does not touch (the same whiskerings as `zigzagTransport`) and glued by
`≪⊗≫` (the associators of `B`). Every cell is a structural isomorphism of `B`; no cusp occurs; no strand
crosses another strand twice. -/
def strandTransport : doubleLoopAfter d M ≅ doubleLoopBefore d M :=
  Iso.refl _ ≪⊗≫
    -- (t2)
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso (braidNat d.T (𝟙 d.dual)) d.ev)) ≪⊗≫
    -- (t3)
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (whiskerLeftIso (braid A d.dual) (zigzagExchangeEv d))) ≪⊗≫
    -- (t4)
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso (braidNat (𝟙 A) d.TDual).symm d.ev)) ≪⊗≫
    -- (t5)
    whiskerLeftIso d.coev
      (whiskerRightIso (blockInterchange M d.TDual).symm (braid A d.dual ≫ d.ev)) ≪⊗≫
    -- (t6)
    whiskerRightIso (zigzagExchangeCoev d) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≪⊗≫
    Iso.refl _

/-- `Σ⁺_M : X1 ≅ Y1` (the node's statement and `lem_shadow_zigzag_transport_eq_rearrangement` step 2): the
unit box `U ⊗ 1` inserted after the block, `(T ⊗ 1) ⇒ (T ⊗ 1) ⊙ U_{A⊗A'} ⇒ (T ⊗ 1) ⊙ (U ⊗ 1)` (`r°⁻¹` of `B`
and the inverse unit constraint `ι⁻¹_{A,A'} = ((tensorFun B).mapId (A, A')).symm`), then `T ⊗ 1` split into
its five whiskered factors (`tensorRightFivefold`, four `φ⁻¹` in the order of (k1)), whiskered by
`C'`, `M ⊗ 1` and `b ⊙ E'`. In the Gray skeleton `Σ⁺_M` is an identity (strict unit strand). -/
def sigmaPlus : doubleLoopAfter d M ≅ openedWordLower d d M (𝟙 A) :=
  whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (whiskerRightIso
    ((Bicategory.rightUnitor (d.T ⊗ₘ 𝟙 d.dual)).symm ≪≫
      whiskerLeftIso (d.T ⊗ₘ 𝟙 d.dual) ((tensorFun B).mapId (A, d.dual)).symm ≪≫
      whiskerRightIso
        (tensorRightFivefold (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
          (runit A) d.dual)
        (𝟙 A ⊗ₘ 𝟙 d.dual))
    (braid A d.dual ≫ d.ev))) ≪⊗≫ Iso.refl _

/-- `Σ⁻_M : X6 ≅ Y1'`: the unit box `U ⊗ 1` inserted before the block, `(T ⊗ 1) ⇒ U_{A⊗A'} ⊙ (T ⊗ 1) ⇒
(U ⊗ 1) ⊙ (T ⊗ 1)` (`l°⁻¹` and `ι⁻¹_{A,A'}`), then `T ⊗ 1` split into its five factors
(`tensorRightFivefold`), whiskered by `C'` and `(M ⊗ 1) ⊙ b ⊙ E'`; the mirror of `Σ⁺_M` at the other end of
the loop (`k1⁻¹ ; Sh(l°_{T⊙M}) = (Σ⁻_M)⁻¹ ; (t7)` in the parent node's step 2). -/
def sigmaMinus : doubleLoopBefore d M ≅ openedWordLower d d (𝟙 A) M :=
  whiskerLeftIso d.coev (whiskerRightIso
    ((Bicategory.leftUnitor (d.T ⊗ₘ 𝟙 d.dual)).symm ≪≫
      whiskerRightIso ((tensorFun B).mapId (A, d.dual)).symm (d.T ⊗ₘ 𝟙 d.dual) ≪≫
      whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 d.dual)
        (tensorRightFivefold (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
          (runit A) d.dual))
    ((M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- **The necklace route** `τ'_M := Σ⁺_M ; κ°_{A,A}(M,U) ; σ_{A,A}(M,U) ; κ°_{A,A}(U,M)⁻¹ ; (Σ⁻_M)⁻¹ : X1 ≅ X6`
(the node's statement, from `lem_shadow_zigzag_transport_eq_rearrangement` step 2): insert the unit box
and split the block (`sigmaPlus`), open the circuit to the necklace `Φ_{A,A}(M, U)` (`kappaCoreLower`, the
cells (k2)-(k5) of `def_shadow_rearrangement_either_side` with `R = S = A`, `N = U`), swap the two pairs
(`sigmaLower d d M (𝟙 A)`: `b_{(C',C')}⁻¹`, `b_{(M⊗1,U⊗1)}⁻¹`, `Θ_{A,A}` with its two syllepsis components,
`b_{(E',E')}`), close the necklace around the other pair (`(kappaCoreLower d d (𝟙 A) M).symm`), remove the
unit box (`(sigmaMinus d M).symm`). It is the part of `γ'_M = Sh(M ◁ r°_T⁻¹) ; γ_{M,U} ; Sh(l°_{T⊙M})` between
(t1) and (t7). On this side the strands of the first pair cross those of the second pair twice (in
`b_{A⊗A',A⊗A'}` of (s1)-(s2) and inside `P_{A,A}` in (s3)-(s4)); the two `ν` of `Θ_{A,A}` remove the two full
twists. -/
def necklaceRoute : doubleLoopAfter d M ≅ doubleLoopBefore d M :=
  sigmaPlus d M ≪≫ kappaCoreLower d d M (𝟙 A) ≪≫ sigmaLower d d M (𝟙 A) ≪≫
    (kappaCoreLower d d (𝟙 A) M).symm ≪≫ (sigmaMinus d M).symm

/-- `τ''_M := Σ⁻_M ; κ°_{A,A}(U,M) ; σ_{A,A}(U,M) ; κ°_{A,A}(M,U)⁻¹ ; (Σ⁺_M)⁻¹ : X6 ≅ X1` (the node's claim (b)):
the necklace route the other way around the loop, whose swap `σ(U,M) = sigmaLower d d (𝟙 A) M` has the
inner pair of `X6` as its first factor (the box `M` on the other factor). It is the part of
`γ''_M = Sh(l°_{T⊙M}⁻¹) ; γ_{U,M} ; Sh(M ◁ r°_T)` between (t7)⁻¹ and (t1)⁻¹. -/
def necklaceRouteInv : doubleLoopBefore d M ≅ doubleLoopAfter d M :=
  sigmaMinus d M ≪≫ kappaCoreLower d d (𝟙 A) M ≪≫ sigmaLower d d (𝟙 A) M ≪≫
    (kappaCoreLower d d M (𝟙 A)).symm ≪≫ (sigmaPlus d M).symm

/-- The algebra of the node's step 3: if the necklace swap is involutive, `σ_{A,A}(U,M) = σ_{A,A}(M,U)⁻¹`,
then the necklace route the other way is the inverse of the necklace route, `τ''_M = (τ'_M)⁻¹`
(cancellations in the hom-category `B(I, I)` only). The involutivity itself (`ν`'s modification axiom
and the symmetric axiom) is not a node: the node proves (b) directly. -/
theorem necklaceRouteInv_eq_symm_of_sigma_involutive
    (h : sigmaLower d d (𝟙 A) M = (sigmaLower d d M (𝟙 A)).symm) :
    necklaceRouteInv d M = (necklaceRoute d M).symm := by
  simp only [necklaceRouteInv, necklaceRoute, h, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- Claim (b) follows from claim (a) and the involutivity of the necklace swap (the node's note: the
alternative route to (b)). -/
theorem strandTransport_inv_eq_of_sigma_involutive
    (hA : (strandTransport d M).hom = (necklaceRoute d M).hom)
    (h : sigmaLower d d (𝟙 A) M = (sigmaLower d d M (𝟙 A)).symm) :
    (strandTransport d M).inv = (necklaceRouteInv d M).hom := by
  rw [necklaceRouteInv_eq_symm_of_sigma_involutive d M h, Iso.symm_hom, Iso.ext hA]

end Core

end ShadowDatum

end Cattrace
