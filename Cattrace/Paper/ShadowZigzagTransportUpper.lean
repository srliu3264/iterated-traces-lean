import Cattrace.Paper.ShadowZigzagTransport
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Paper.CoherentDualPairZigzagEv
import Cattrace.Paper.CoherentDualPairZigzagCoev
import Cattrace.Paper.PairSwapStrandTransportMirror
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells

/-!
# The zigzag transport of the triangle block equals the rearrangement `γ` (upper side)

DAG node `lem_shadow_zigzag_transport_eq_rearrangement_upper` (G1's split of the upper side of
`lem_shadow_zigzag_transport_eq_rearrangement`, under the maintainer's ruling "split by side"): the side of the
second shadow `⟨⟨−⟩⟩` of Theorem 6.18 (Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`, line
1244; the braiding before `M`), proved by the mirror dictionary on the mirror functor and transported by `β`.
The paper does not draw this side; its `γ` is the unlabeled arrow of Figure `fig:shadow_isomorphism` (PDF
Figure 6.13, p. 21), whose regions "commute by the naturality of the monoidal symmetry map and the unit maps"
(line 1111). The lower side is `Cattrace.Paper.ShadowZigzagTransport`, which this module mirrors declaration by
declaration.

## Setting

`B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`); `d : ShadowDatum .upper A` an upper
one-sided dualizability datum `(A', C', E', △, △')` for `A` (`Cattrace.Paper.ShadowEitherSide`; `A' = d.dual`,
`C' = d.coev : I → A' ⊗ A`, `E' = d.ev : A ⊗ A' → I`), with NO coherence of `△'` assumed and `△`, `△'` used nowhere;
triangle 1-cells `T = d.T = R•_A ⊙ (U_A ⊗ C') ⊙ a•_{A,A',A} ⊙ (E' ⊗ U_A) ⊙ L_A` and
`T' = d.TDual = L•_{A'} ⊙ (C' ⊗ U_{A'}) ⊙ a_{A',A,A'} ⊙ (U_{A'} ⊗ E') ⊙ R_{A'}`; `1 = U_{A'}`, `U = U_A`,
`b' = braid A' A : A' ⊗ A → A ⊗ A'`; `M : A → A`. The datum is Pstrągowski's dual pair
`p = d.upperToOneDualizableData.toDualPair : DualPair A A'` with his letters UNPERMUTED (`L = A`, `R = A'`,
`p.ev = E'`, `p.coev = C'`, all `rfl`), so the cusp on `L = A` has target `T` and the cusp on `R = A'` has target `T'`
(on the lower side the letters are permuted, `L = A'`). The upper shadow functor `Sh = shadowFunctor d`,
`Sh(M) = C' ⊙ b' ⊙ (M ⊗ 1) ⊙ E'`; the MIRROR FUNCTOR `Sh° = mirrorShadowFunctor d`, `Sh°(M) = C' ⊙ (1 ⊗ M) ⊙ b' ⊙ E'`;
the transport `β = shadowTransportIso d : Sh° ≅ Sh`, `β_M = C' ◁ (b'_{(1,M)} ▷ E')` with the associators of `⊙`,
natural in `M` (`shadowTransportIso_naturality`; `Cattrace.Paper.ShadowUpperTransport`, DAG node
`def_shadow_functor_upper_transport`); the upper rearrangement `γ^{up} = gammaUpper = β⁻¹ ; γ° ; β` with
`γ° = gammaMirror = κ° ; σ° ; κ°⁻¹` the mirrored necklace rearrangement on `Sh°`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`, DAG node `def_shadow_rearrangement_either_side_upper`).
Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `a•`, `L•`, `R•` are `assocInv`, `lunitInv`,
`runitInv`; `X ⊗ f` is `𝟙 X ⊗ₘ f`; isomorphisms are glued with `≪⊗≫`, which inserts only the associators of `B`.

## The mirrored zigzag transport `τ^{mir}_M : Sh°(M ⊙ T) ⇒ Sh°(T ⊙ M)` (`ShadowDatum.zigzagTransportMirror`)

The composite of seven structural isomorphisms (each whiskered into place), the lower `(t1)`-`(t7)` with every
tensor order reversed:

* (t1°) `(tensorLeftComp A' M T)⁻¹`: the mirror merge `ψ⁻¹_{M,T} : 1 ⊗ (M ⊙ T) ⇒ (1 ⊗ M) ⊙ (1 ⊗ T)`
  (`lem_tensor_unit_interchange_assoc`; the lower side's `φ` is not used on this side);
* (t2°) `braidNat (𝟙 A') T`: the pseudonaturality 2-cell `b'_{(1,T)} : (1 ⊗ T) ⊙ b' ⇒ b' ⊙ (T ⊗ 1)`;
* (t3°) `zigzagEvExchangeMirror`: the zigzag exchange at `E'`, `(T ⊗ 1) ⊙ E' ⇒ (U ⊗ T') ⊙ E'`, i.e.
  `ζ_E^A ; (ζ_E^{A'})⁻¹` with `ζ_E^A = p.zetaEvL` (the cusp-on-`L` half) and `ζ_E^{A'} = p.zetaEvR` (the cusp-on-`R`
  half), through the meeting word `Z_E^{up} ⊙ R_I = p.zigzagEvWord`;
* (t4°) `(braidNat T' (𝟙 A))⁻¹`: `b'_{(T',U)}⁻¹ : b' ⊙ (U ⊗ T') ⇒ (T' ⊗ U) ⊙ b'`;
* (t5°) `blockInterchange T' M`: the interchanger `ξ^{mir}_{T',M} : (1 ⊗ M) ⊙ (T' ⊗ U) ⇒ (T' ⊗ U) ⊙ (1 ⊗ M)`
  moving `T'` on the strand `A'` (below) past `M` on the strand `A` (above), the mirror of `(blockInterchange M T')⁻¹`;
* (t6°) `zigzagCoevExchangeMirror`: the zigzag exchange at `C'`, `C' ⊙ (T' ⊗ U) ⇒ C' ⊙ (1 ⊗ T)`, i.e.
  `ζ_C^{A'} ; (ζ_C^A)⁻¹` with `ζ_C^{A'} = p.zetaCoevR`, `ζ_C^A = p.zetaCoevL`, through `Z_C^{up} = p.zigzagCoevWord`;
* (t7°) `tensorLeftComp A' T M`: the mirror merge `ψ_{T,M} : (1 ⊗ T) ⊙ (1 ⊗ M) ⇒ 1 ⊗ (T ⊙ M)`.

**The roles of the two `ζ`-halves are exchanged** relative to the lower module (there `(t3) = zetaEvR ; zetaEvL⁻¹`
and `(t6) = zetaCoevL ; zetaCoevR⁻¹`): the block arriving first at `E'` is now the triangle of `A`, Pstrągowski's `L`.
The `ζ`'s are his cells for the pair `p` *in `B`* (`Cattrace.Paper.CoherentDualPairZigzagEv`, `…Coev`,
`ShadowDatum.insertTriangleEvR_eq_L_upper`, `insertTriangleCoevR_eq_L_upper`), not the dictionary images of the
lower cells (the modules' "The mirror" paragraphs), from which they differ by coherence cells of `B`; this changes
nothing in the proof (node note (2)). As on the lower side, (t3°) and (t6°) begin by splitting the block into its
five whiskered factors (`tensorRightSplit₅`) and end by merging the five factors of the other block
(`tensorLeftSplit₅⁻¹`), the cells the node suppresses; the cusp targets of `p` are definitionally these split words
(`DualPair.cuspLTensorRTarget p = (T ⊗ 1)_split`, `tensorLCuspRTarget p = (U ⊗ T')_split`,
`cuspRTensorLTarget p = (T' ⊗ U)_split`, `tensorRCuspLTarget p = (1 ⊗ T)_split`).

The UPPER ZIGZAG TRANSPORT `τ^{up}_M : Sh(M ⊙ T) ⇒ Sh(T ⊙ M)` is `β⁻¹_{M⊙T} ; τ^{mir}_M ; β_{T⊙M}`
(`zigzagTransportUpper`). Every cell is a structural isomorphism of `B`; no cusp occurs, so both transports are
defined for every upper datum.

## The rearrangement routes (`gammaPrimeMirror`, `gammaDoublePrimeMirror`; `gammaPrimeUpper`, `gammaDoublePrimeUpper`)

On the mirror functor: `γ'^{mir}_M := Sh°(M ◁ r°_T⁻¹) ; γ°_{M,U} ; Sh°(l°_{T⊙M})` and
`γ''^{mir}_M := Sh°(l°_{T⊙M}⁻¹) ; γ°_{U,M} ; Sh°(M ◁ r°_T)`, with `γ°_{M,U} = gammaMirror d d M (𝟙 A)`,
`γ°_{U,M} = gammaMirror d d (𝟙 A) M` (the `γ'^{mir}`, `γ''^{mir}` of `lem_shadow_triangle_rotation_upper` step 9). On the
upper functor: `γ'_M := Sh(M ◁ r°_T⁻¹) ; γ^{up}_{M,U} ; Sh(l°_{T⊙M})` and `γ''_M := Sh(l°_{T⊙M}⁻¹) ; γ^{up}_{U,M} ; Sh(M ◁ r°_T)`
(as in `lem_shadow_rearrangement_unit_contraction_upper`, `_left_upper`, `lem_shadow_triangle_rotation_upper`). By
the naturality of `β`, `γ'_M = β⁻¹_{M⊙T} ; γ'^{mir}_M ; β_{T⊙M}` and `γ''_M = β⁻¹_{T⊙M} ; γ''^{mir}_M ; β_{M⊙T}`
(`gammaPrimeUpper_eq_transport`, `gammaDoublePrimeUpper_eq_transport`, the node's step 3, proved here).

## The claims

Mirror form (what `lem_shadow_triangle_rotation_upper` steps 8-9 use): (M°) `τ^{mir}_M = γ'^{mir}_M` and
(M°') `(τ^{mir}_M)⁻¹ = γ''^{mir}_M` (`zigzagTransportMirror_eq_gammaPrimeMirror`,
`zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror`; `sorry`, their core being
`lem_pair_swap_eq_strand_transport_mirror`). Upper form, their `β`-conjugates: (U°) `τ^{up}_M = γ'_M` and
(U°') `(τ^{up}_M)⁻¹ = γ''_M` (`zigzagTransportUpper_eq_gammaPrimeUpper`, `zigzagTransportUpper_inv_eq_gammaDoublePrimeUpper`;
proved from the mirror form by the transport lemmas, no `sorry` of their own). All four hold for every upper datum,
without any coherence hypothesis (node step 10).

## What is genuinely used (node step 10)

Both sides are built from the structure of `B` only; the mirror dictionary (`⊗ ↦ ⊗ ∘ swap`, `a ↦ a⁻¹`, `L ↔ R`,
`λ ↔ ρ`, `b_{X,Y} ↦ b_{Y,X}`, `R ↔ S`, `Θ ↦ Θ^{mir}`, `φ ↦ ψ`, the forms (a)/(b) and (c)/(d) of
`lem_braiding_naturality_tensor_factor` exchanged) sends every datum and axiom of Stay's definition to one of the
same kind, so each lower step read through it is a step applying the mirrored axiom; the only cells that are not
dictionary images are the `ζ`'s (Pstrągowski's for `p` in `B`) and the transport `β`, which has no lower
counterpart. The core identity needs the syllepsis (the two `ν`'s of `Θ^{mir}`) and nothing of the symmetric axiom.
In the quasistrict model (`coord/HUMAN.md` option (B)) the structural cells of `a`, `L`, `R`, `π`, `λ`, `μ`, `ρ`, `R`,
`S`, `u`, `β_I`, `υ_I` are identities, `β` reduces to the single crossing cell `b'_{(1,M)}`, and only the tensorators,
the `b_{(f,g)}`, `ν` and the two interchangers remain.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- (t3°) The zigzag exchange at `E'` for the upper pair `p = d.upperToOneDualizableData.toDualPair : DualPair A A'`:
`(T ⊗ 1) ⊙ E' ⇒ (U ⊗ T') ⊙ E'`, the node's `ζ_E^A ; (ζ_E^{A'})⁻¹` (`lem_coherent_dual_pair_zigzag_ev` read for the upper
datum): the block `T ⊗ 1` split into its five whiskered factors (`tensorRightSplit₅`, the cells the node suppresses;
the split word is `p.cuspLTensorRTarget` by definition), the cusp-on-`L` half `ζ_E^A = DualPair.zetaEvL p` to the
meeting word `Z_E^{up} ⊙ R_I = p.zigzagEvWord` (the inner `E'` and the outer `E'` interchanged, through `e ⊗ e`), the
inverse of the cusp-on-`R` half `ζ_E^{A'} = DualPair.zetaEvR p` back from it (from `p.tensorLCuspRTarget ⊙ E'`), and the
five factors of `U ⊗ T'` merged again (`tensorLeftSplit₅⁻¹`). The two halves are in the roles exchanged relative to
the lower `zigzagEvExchange` (`zetaEvR ; zetaEvL⁻¹` there). No cusp occurs. -/
def zigzagEvExchangeMirror : (d.T ⊗ₘ 𝟙 d.dual) ≫ d.ev ≅ (𝟙 A ⊗ₘ d.TDual) ≫ d.ev :=
  whiskerRightIso
      (tensorRightSplit₅ (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A) (d.ev ⊗ₘ 𝟙 A) (lunit A)
        d.dual)
      d.ev ≪≫
    d.upperToOneDualizableData.toDualPair.zetaEvL ≪≫
    d.upperToOneDualizableData.toDualPair.zetaEvR.symm ≪≫
    whiskerRightIso
      (tensorLeftSplit₅ A (lunitInv d.dual) (d.coev ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)
        (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm
      d.ev

/-- (t6°) The zigzag exchange at `C'` for the upper pair `p`: `C' ⊙ (T' ⊗ U) ⇒ C' ⊙ (1 ⊗ T)`, the node's
`ζ_C^{A'} ; (ζ_C^A)⁻¹` (`lem_coherent_dual_pair_zigzag_coev` read for the upper datum): the block `T' ⊗ U` split into its
five whiskered factors (`tensorRightSplit₅`; the split word is `p.cuspRTensorLTarget`), the cusp-on-`R` half
`ζ_C^{A'} = DualPair.zetaCoevR p` to the meeting word `Z_C^{up} = p.zigzagCoevWord` (the two coevaluations interchanged,
through `c ⊗ c`), the inverse of the cusp-on-`L` half `ζ_C^A = DualPair.zetaCoevL p` (from `C' ⊙ p.tensorRCuspLTarget`),
and the five factors of `1 ⊗ T` merged again (`tensorLeftSplit₅⁻¹`). Roles exchanged relative to the lower
`zigzagCoevExchange` (`zetaCoevL ; zetaCoevR⁻¹` there). No cusp occurs. -/
def zigzagCoevExchangeMirror : d.coev ≫ (d.TDual ⊗ₘ 𝟙 A) ≅ d.coev ≫ (𝟙 d.dual ⊗ₘ d.T) :=
  whiskerLeftIso d.coev
      (tensorRightSplit₅ (lunitInv d.dual) (d.coev ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)
        (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual) A) ≪≫
    d.upperToOneDualizableData.toDualPair.zetaCoevR ≪≫
    d.upperToOneDualizableData.toDualPair.zetaCoevL.symm ≪≫
    whiskerLeftIso d.coev
      (tensorLeftSplit₅ d.dual (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A) (d.ev ⊗ₘ 𝟙 A)
        (lunit A)).symm

/-- The **mirrored zigzag transport** `τ^{mir}_M : Sh°(M ⊙ T) ≅ Sh°(T ⊙ M)` on the mirror functor (DAG node
`lem_shadow_zigzag_transport_eq_rearrangement_upper`, the DEFINITION in its statement; the `τ^{mir}` of
`lem_shadow_triangle_rotation_upper` step 8): the triangle block `1 ⊗ T` is carried around the loop, through the
crossing `b'` (t2°), exchanged at `E'` for the triangle `T'` of `A'` (t3°), back through the crossing (t4°), past `M`
(t5°), exchanged at `C'` for the triangle `T` of `A` again (t6°), with the mirror merges splitting and merging the
strand `A'` at both ends (t1°), (t7°). The seven cells, in order (module docstring): (t1°) `(tensorLeftComp A' M T)⁻¹`,
(t2°) `braidNat (𝟙 A') T`, (t3°) `zigzagEvExchangeMirror`, (t4°) `(braidNat T' (𝟙 A))⁻¹`, (t5°) `blockInterchange T' M`,
(t6°) `zigzagCoevExchangeMirror`, (t7°) `tensorLeftComp A' T M`, each whiskered by the other factors of the word and
glued by `≪⊗≫` (the associators of `B`). Through the words `X°0 = Sh°(M ⊙ T)`, `X°1 = C' ⊙ (1 ⊗ M) ⊙ (1 ⊗ T) ⊙ b' ⊙ E'`,
`X°2 = C' ⊙ (1 ⊗ M) ⊙ b' ⊙ (T ⊗ 1) ⊙ E'`, `X°3 = C' ⊙ (1 ⊗ M) ⊙ b' ⊙ (U ⊗ T') ⊙ E'`, `X°4 = C' ⊙ (1 ⊗ M) ⊙ (T' ⊗ U) ⊙ b' ⊙ E'`,
`X°5 = C' ⊙ (T' ⊗ U) ⊙ (1 ⊗ M) ⊙ b' ⊙ E'`, `X°6 = C' ⊙ (1 ⊗ T) ⊙ (1 ⊗ M) ⊙ b' ⊙ E'`, `X°7 = Sh°(T ⊙ M)`. Every cell is a
structural isomorphism of `B`; no cusp occurs, so the transport is defined for every upper datum. -/
def zigzagTransportMirror :
    (mirrorShadowFunctor d).obj (M ≫ d.T) ≅ (mirrorShadowFunctor d).obj (d.T ≫ M) :=
  eqToIso (mirrorShadowFunctor_obj d (M ≫ d.T)) ≪≫
    (-- (t1°)
    whiskerLeftIso d.coev
      (whiskerRightIso (tensorLeftComp d.dual M d.T).symm (braid d.dual A ≫ d.ev)) ≪⊗≫
    -- (t2°)
    whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M)
      (whiskerRightIso (braidNat (𝟙 d.dual) d.T) d.ev)) ≪⊗≫
    -- (t3°)
    whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M)
      (whiskerLeftIso (braid d.dual A) (zigzagEvExchangeMirror d))) ≪⊗≫
    -- (t4°)
    whiskerLeftIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ M)
      (whiskerRightIso (braidNat d.TDual (𝟙 A)).symm d.ev)) ≪⊗≫
    -- (t5°)
    whiskerLeftIso d.coev
      (whiskerRightIso (blockInterchange d.TDual M) (braid d.dual A ≫ d.ev)) ≪⊗≫
    -- (t6°)
    whiskerRightIso (zigzagCoevExchangeMirror d) ((𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A ≫ d.ev)) ≪⊗≫
    -- (t7°)
    whiskerLeftIso d.coev
      (whiskerRightIso (tensorLeftComp d.dual d.T M) (braid d.dual A ≫ d.ev))) ≪≫
    (eqToIso (mirrorShadowFunctor_obj d (d.T ≫ M))).symm

/-- The **upper zigzag transport** `τ^{up}_M : Sh(M ⊙ T) ≅ Sh(T ⊙ M)` on the upper shadow functor:
`β⁻¹_{M⊙T} ; τ^{mir}_M ; β_{T⊙M}`, the mirrored transport conjugated by the transport `β : Sh° ≅ Sh`
(`shadowTransportIso`), as `gammaUpper` is `gammaMirror` conjugated. -/
def zigzagTransportUpper : (shadowFunctor d).obj (M ≫ d.T) ≅ (shadowFunctor d).obj (d.T ≫ M) :=
  (shadowTransportIso d (M ≫ d.T)).symm ≪≫ zigzagTransportMirror d M ≪≫
    shadowTransportIso d (d.T ≫ M)

/-- `γ'^{mir}_M := Sh°(M ◁ r°_T⁻¹) ; γ°_{M,U} ; Sh°(l°_{T⊙M}) : Sh°(M ⊙ T) ≅ Sh°(T ⊙ M)` on the mirror functor: the
mirrored rearrangement `γ°_{M,U} = gammaMirror d d M (𝟙 A) : Sh°(M ⊙ (T ⊙ U)) ≅ Sh°(U ⊙ (T ⊙ M))` of
`def_shadow_rearrangement_either_side_upper` at the degenerate second argument `U = 𝟙 A`, conjugated by the unitors
of `B(A, A)` carried by `Sh°`; the mirror of `gammaPrime`, and the `γ'^{mir}` of `lem_shadow_triangle_rotation_upper`. -/
def gammaPrimeMirror :
    (mirrorShadowFunctor d).obj (M ≫ d.T) ≅ (mirrorShadowFunctor d).obj (d.T ≫ M) :=
  (mirrorShadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T).symm) ≪≫ gammaMirror d d M (𝟙 A) ≪≫
    (mirrorShadowFunctor d).mapIso (λ_ (d.T ≫ M))

/-- `γ''^{mir}_M := Sh°(l°_{T⊙M}⁻¹) ; γ°_{U,M} ; Sh°(M ◁ r°_T) : Sh°(T ⊙ M) ≅ Sh°(M ⊙ T)` on the mirror functor, with
`γ°_{U,M} = gammaMirror d d (𝟙 A) M` at the degenerate first argument; the mirror of `gammaDoublePrime`. -/
def gammaDoublePrimeMirror :
    (mirrorShadowFunctor d).obj (d.T ≫ M) ≅ (mirrorShadowFunctor d).obj (M ≫ d.T) :=
  (mirrorShadowFunctor d).mapIso (λ_ (d.T ≫ M)).symm ≪≫ gammaMirror d d (𝟙 A) M ≪≫
    (mirrorShadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T))

/-- `γ'_M := Sh(M ◁ r°_T⁻¹) ; γ^{up}_{M,U} ; Sh(l°_{T⊙M}) : Sh(M ⊙ T) ≅ Sh(T ⊙ M)` on the upper shadow functor, with the
upper rearrangement `γ^{up}_{M,U} = gammaUpper d d M (𝟙 A)` (the composite of `lem_shadow_rearrangement_unit_contraction_upper`
and `lem_shadow_triangle_rotation_upper`). -/
def gammaPrimeUpper : (shadowFunctor d).obj (M ≫ d.T) ≅ (shadowFunctor d).obj (d.T ≫ M) :=
  (shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T).symm) ≪≫ gammaUpper d d M (𝟙 A) ≪≫
    (shadowFunctor d).mapIso (λ_ (d.T ≫ M))

/-- `γ''_M := Sh(l°_{T⊙M}⁻¹) ; γ^{up}_{U,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ≅ Sh(M ⊙ T)` on the upper shadow functor, with
`γ^{up}_{U,M} = gammaUpper d d (𝟙 A) M` (`lem_shadow_rearrangement_unit_contraction_left_upper`). -/
def gammaDoublePrimeUpper : (shadowFunctor d).obj (d.T ≫ M) ≅ (shadowFunctor d).obj (M ≫ d.T) :=
  (shadowFunctor d).mapIso (λ_ (d.T ≫ M)).symm ≪≫ gammaUpper d d (𝟙 A) M ≪≫
    (shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T))

/-- Naturality of the transport `β` in the inverse direction: `Sh(α) ; β_{M'}⁻¹ = β_M⁻¹ ; Sh°(α)` for `α : M ⇒ M'`
(from `shadowTransportIso_naturality` by cancelling `β_M`; the node's step 3). -/
@[reassoc]
theorem shadowTransportIso_inv_naturality {M M' : A ⟶ A} (α : M ⟶ M') :
    (shadowFunctor d).map α ≫ (shadowTransportIso d M').inv =
      (shadowTransportIso d M).inv ≫ (mirrorShadowFunctor d).map α := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← shadowTransportIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Step 3 of the node**: `γ'_M = β⁻¹_{M⊙T} ; γ'^{mir}_M ; β_{T⊙M}`, the upper rearrangement route is the `β`-conjugate of
the mirror one. Proof: `γ^{up}_{M,U} = β⁻¹_{M⊙(T⊙U)} ; γ°_{M,U} ; β_{U⊙(T⊙M)}` by definition (`gammaUpper_eq`), and the
two unitor cells pass the components of `β` by its naturality (`shadowTransportIso_inv_naturality` at
`M ◁ r°_T⁻¹ : M ⊙ T ⇒ M ⊙ (T ⊙ U)`, `shadowTransportIso_naturality` at `l°_{T⊙M} : U ⊙ (T ⊙ M) ⇒ T ⊙ M`). -/
theorem gammaPrimeUpper_eq_transport :
    gammaPrimeUpper d M =
      (shadowTransportIso d (M ≫ d.T)).symm ≪≫ gammaPrimeMirror d M ≪≫
        shadowTransportIso d (d.T ≫ M) := by
  ext
  simp only [gammaPrimeUpper, gammaPrimeMirror, gammaUpper_eq, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [shadowTransportIso_inv_naturality_assoc, ← shadowTransportIso_naturality]

/-- **Step 3 of the node, for `γ''`**: `γ''_M = β⁻¹_{T⊙M} ; γ''^{mir}_M ; β_{M⊙T}` (naturality of `β` at `l°_{T⊙M}⁻¹` and at
`M ◁ r°_T`). -/
theorem gammaDoublePrimeUpper_eq_transport :
    gammaDoublePrimeUpper d M =
      (shadowTransportIso d (d.T ≫ M)).symm ≪≫ gammaDoublePrimeMirror d M ≪≫
        shadowTransportIso d (M ≫ d.T) := by
  ext
  simp only [gammaDoublePrimeUpper, gammaDoublePrimeMirror, gammaUpper_eq, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [shadowTransportIso_inv_naturality_assoc, ← shadowTransportIso_naturality]

/-! ### The reduction of (M°), (M°') to `lem_pair_swap_eq_strand_transport_mirror`

The lemmas of this section are public (the maintainer's rule: a helper two modules need is made public by its owner):
the upper unit-contraction and triangle-rotation proofs reuse the unit-box identities, the exchange-cell identifications
and the glue of `τ^{mir}`. -/

/-- (I1'): inside the shadow, `Sh°(M ◁ r°_T⁻¹)`'s cell followed by (k1°) is (t1°) followed by the unit box
and the five-fold split (the cell of `Σ°⁺_M`), up to the associators of `B`. -/
theorem map₂_rho_inv_comp_k1Mirror :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ (ρ_ d.T).inv)) ≫ (k1Mirror d d M (𝟙 A)).hom =
      (tensorLeftComp d.dual M d.T).inv ≫
        (𝟙 d.dual ⊗ₘ M) ◁ ((ρ_ (𝟙 d.dual ⊗ₘ d.T)).inv ≫
          (𝟙 d.dual ⊗ₘ d.T) ◁ ((tensorFun B).mapId (d.dual, A)).inv ≫
          (tensorLeftFivefold d.dual (runitInv A) (𝟙 A ⊗ₘ d.coev) (assocInv A d.dual A)
            (d.ev ⊗ₘ 𝟙 A) (lunit A)).hom ▷ (𝟙 d.dual ⊗ₘ 𝟙 A)) ⊗≫ 𝟙 _ := by
  simp only [k1Mirror, tensorLeftFivefold, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Category.comp_id]
  rw [← Category.assoc, tensorLeftComp_inv_natural_right, Category.assoc, ← whiskerLeft_comp_assoc,
    ← Category.assoc ((tensorFun B).map₂ _), tensorLeftComp_inv_unit]
  simp only [whiskerLeft_comp, Category.assoc]

/-- (I2'): the mirror at the other end, `Sh°(l°_{T⊙M}⁻¹)`'s cell followed by (k1°)[U, M]. -/
theorem map₂_lambda_inv_comp_k1Mirror :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ (d.T ≫ M)).inv) ≫ (k1Mirror d d (𝟙 A) M).hom =
      (tensorLeftComp d.dual d.T M).inv ≫
        ((λ_ (𝟙 d.dual ⊗ₘ d.T)).inv ≫ ((tensorFun B).mapId (d.dual, A)).inv ▷ (𝟙 d.dual ⊗ₘ d.T) ≫
          (𝟙 d.dual ⊗ₘ 𝟙 A) ◁ (tensorLeftFivefold d.dual (runitInv A) (𝟙 A ⊗ₘ d.coev)
            (assocInv A d.dual A) (d.ev ⊗ₘ 𝟙 A) (lunit A)).hom) ▷ (𝟙 d.dual ⊗ₘ M) ⊗≫ 𝟙 _ := by
  simp only [k1Mirror, tensorLeftFivefold, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Category.comp_id]
  rw [← Category.assoc, tensorLeftComp_inv_unit_left]
  simp only [whiskerLeft_comp, Category.assoc]
  erw [← whisker_exchange_assoc]
  erw [← leftUnitor_inv_naturality_assoc]
  bicategory

theorem eqToIso_mirror_hom (X : A ⟶ A) :
    (eqToIso (mirrorShadowFunctor_obj d X)).hom =
      𝟙 (d.coev ≫ ((𝟙 d.dual ⊗ₘ X) ≫ (braid d.dual A ≫ d.ev))) := rfl
theorem eqToIso_mirror_inv (X : A ⟶ A) :
    (eqToIso (mirrorShadowFunctor_obj d X)).inv =
      𝟙 (d.coev ≫ ((𝟙 d.dual ⊗ₘ X) ≫ (braid d.dual A ≫ d.ev))) := rfl
theorem zigzagEvExchangeMirror_eq : zigzagEvExchangeMirror d = zigzagExchangeEvMirror d := rfl
theorem zigzagCoevExchangeMirror_eq : zigzagCoevExchangeMirror d = zigzagExchangeCoevMirror d := rfl

/-- U1 (node step 4), explicit form: `Sh°(M ◁ r°_T⁻¹) ; κ°(M,U) = (t1°) ; a° ; Σ°⁺_M ; κ°°(M,U)`. -/
theorem mapRhoInv_comp_kappaMirror' :
    d.coev ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ (ρ_ d.T).inv)) ▷ (braid d.dual A ≫ d.ev)) ≫
        (kappaMirror d d M (𝟙 A)).hom =
      d.coev ◁ ((tensorLeftComp d.dual M d.T).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).hom ≫
        (sigmaPlusMirror d M).hom ≫ (kappaCoreMirror d d M (𝟙 A)).hom := by
  rw [kappaMirror_eq_kappaCoreMirror]
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eqToIso_mirror_hom]
  calc _ = d.coev ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ (ρ_ d.T).inv)) ≫
            (k1Mirror d d M (𝟙 A)).hom) ▷ (braid d.dual A ≫ d.ev)) ⊗≫
          (kappaCoreMirror d d M (𝟙 A)).hom := by
        bicategory
    _ = _ := by
        rw [map₂_rho_inv_comp_k1Mirror]
        simp only [sigmaPlusMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
          Category.comp_id]
        bicategory

@[reassoc]
theorem mapRhoInv_comp_kappaMirror :
    (mirrorShadowFunctor d).map (M ◁ (ρ_ d.T).inv) ≫ (kappaMirror d d M (𝟙 A)).hom =
      d.coev ◁ ((tensorLeftComp d.dual M d.T).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).hom ≫
        (sigmaPlusMirror d M).hom ≫ (kappaCoreMirror d d M (𝟙 A)).hom :=
  mapRhoInv_comp_kappaMirror' d M

/-- U2' (node step 4, the other end), explicit form. -/
theorem mapLambdaInv_comp_kappaMirror' :
    d.coev ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ (d.T ≫ M)).inv) ▷ (braid d.dual A ≫ d.ev)) ≫
        (kappaMirror d d (𝟙 A) M).hom =
      d.coev ◁ ((tensorLeftComp d.dual d.T M).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).hom ≫
        (sigmaMinusMirror d M).hom ≫ (kappaCoreMirror d d (𝟙 A) M).hom := by
  rw [kappaMirror_eq_kappaCoreMirror]
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eqToIso_mirror_hom]
  calc _ = d.coev ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ (d.T ≫ M)).inv) ≫
            (k1Mirror d d (𝟙 A) M).hom) ▷ (braid d.dual A ≫ d.ev)) ⊗≫
          (kappaCoreMirror d d (𝟙 A) M).hom := by
        bicategory
    _ = _ := by
        rw [map₂_lambda_inv_comp_k1Mirror]
        simp only [sigmaMinusMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
          Category.comp_id]
        bicategory

@[reassoc]
theorem mapLambdaInv_comp_kappaMirror :
    (mirrorShadowFunctor d).map (λ_ (d.T ≫ M)).inv ≫ (kappaMirror d d (𝟙 A) M).hom =
      d.coev ◁ ((tensorLeftComp d.dual d.T M).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).hom ≫
        (sigmaMinusMirror d M).hom ≫ (kappaCoreMirror d d (𝟙 A) M).hom :=
  mapLambdaInv_comp_kappaMirror' d M

/-- (G): `τ^{mir}_M` is `(t1°) ; a° ; τ°^{mir}_M ; a°⁻¹ ; (t7°)`, the glue of `≪⊗≫` made explicit. -/
theorem zigzagTransportMirror_hom_eq :
    (zigzagTransportMirror d M).hom =
      d.coev ◁ ((tensorLeftComp d.dual M d.T).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).hom ≫
        (strandTransportMirror d M).hom ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).inv ≫
        d.coev ◁ ((tensorLeftComp d.dual d.T M).hom ▷ (braid d.dual A ≫ d.ev)) := by
  simp only [zigzagTransportMirror, strandTransportMirror, zigzagEvExchangeMirror_eq,
    zigzagCoevExchangeMirror_eq, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso_mirror_hom, eqToIso_mirror_inv, Category.assoc,
    Category.id_comp, Category.comp_id]
  bicategory

/-- U1 inverted: `κ°(M,U)⁻¹ ; Sh°(M ◁ r°_T) = κ°°(M,U)⁻¹ ; (Σ°⁺_M)⁻¹ ; a°⁻¹ ; (t1°)⁻¹`. -/
theorem kappaMirror_inv_comp_mapRho :
    (kappaMirror d d M (𝟙 A)).inv ≫ (mirrorShadowFunctor d).map (M ◁ (ρ_ d.T).hom) =
      (kappaCoreMirror d d M (𝟙 A)).inv ≫ (sigmaPlusMirror d M).inv ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).inv ≫
        d.coev ◁ ((tensorLeftComp d.dual M d.T).hom ▷ (braid d.dual A ≫ d.ev)) := by
  have h : (mirrorShadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T).symm) ≪≫
        kappaMirror d d M (𝟙 A) =
      whiskerLeftIso d.coev (whiskerRightIso (tensorLeftComp d.dual M d.T).symm
          (braid d.dual A ≫ d.ev)) ≪≫
        whiskerLeftIso d.coev (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)) ≪≫
        sigmaPlusMirror d M ≪≫ kappaCoreMirror d d M (𝟙 A) := by
    ext
    simpa only [Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, Category.assoc] using mapRhoInv_comp_kappaMirror d M
  have h' := congrArg Iso.inv h
  simpa only [Iso.trans_inv, Functor.mapIso_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.symm_inv, Category.assoc] using h'

/-- U2 (node step 4, inverted): `κ°(U,M)⁻¹ ; Sh°(l°_{T⊙M}) = κ°°(U,M)⁻¹ ; (Σ°⁻_M)⁻¹ ; a°⁻¹ ; (t7°)`. -/
theorem kappaMirror_inv_comp_mapLambda :
    (kappaMirror d d (𝟙 A) M).inv ≫ (mirrorShadowFunctor d).map (λ_ (d.T ≫ M)).hom =
      (kappaCoreMirror d d (𝟙 A) M).inv ≫ (sigmaMinusMirror d M).inv ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).inv ≫
        d.coev ◁ ((tensorLeftComp d.dual d.T M).hom ▷ (braid d.dual A ≫ d.ev)) := by
  have h : (mirrorShadowFunctor d).mapIso (λ_ (d.T ≫ M)).symm ≪≫ kappaMirror d d (𝟙 A) M =
      whiskerLeftIso d.coev (whiskerRightIso (tensorLeftComp d.dual d.T M).symm
          (braid d.dual A ≫ d.ev)) ≪≫
        whiskerLeftIso d.coev (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)) ≪≫
        sigmaMinusMirror d M ≪≫ kappaCoreMirror d d (𝟙 A) M := by
    ext
    simpa only [Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, Category.assoc] using mapLambdaInv_comp_kappaMirror d M
  have h' := congrArg Iso.inv h
  simpa only [Iso.trans_inv, Functor.mapIso_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.symm_inv, Category.assoc] using h'

/-- (G'): the inverse of `τ^{mir}_M` with the glue made explicit. -/
theorem zigzagTransportMirror_inv_eq :
    (zigzagTransportMirror d M).inv =
      d.coev ◁ ((tensorLeftComp d.dual d.T M).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).hom ≫
        (strandTransportMirror d M).inv ≫
        d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).inv ≫
        d.coev ◁ ((tensorLeftComp d.dual M d.T).hom ▷ (braid d.dual A ≫ d.ev)) := by
  simp only [zigzagTransportMirror, strandTransportMirror, zigzagEvExchangeMirror_eq,
    zigzagCoevExchangeMirror_eq, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso_mirror_hom, eqToIso_mirror_inv, Category.assoc,
    Category.id_comp, Category.comp_id]
  bicategory


/-- **(M°) The mirrored zigzag transport equals the mirrored rearrangement**, `τ^{mir}_M = γ'^{mir}_M` as 2-cells
`Sh°(M ⊙ T) ⇒ Sh°(T ⊙ M)` of `B(I, I)` (DAG node `lem_shadow_zigzag_transport_eq_rearrangement_upper`, claim (M°); what
`lem_shadow_triangle_rotation_upper` step 9 uses): on the upper side too, the necklace rearrangement (open both pairs,
swap them by the braiding, close the other pair, now with the mirrored cells and `Θ^{mir}`) equals the transport of the
triangle block around the loop through the two crossings and the two zigzag exchanges. Stated for every upper datum,
without a coherence hypothesis: no cusp occurs in either side (node step 10).

**Proof plan** (the node's ten steps; the proof is left `sorry`, its core being the open node
`lem_pair_swap_eq_strand_transport_mirror`).

1. *The chain of `τ^{mir}_M`.* `(t1°) ; … ; (t7°)` through `X°0, …, X°7` (docstring of `zigzagTransportMirror`), with the
   splitting cells inside (t3°), (t6°). The atoms are `C'`, `E'`, `M`; strands (first tensor factor below): the outer
   `C'` creates `a1 A1`, `M` acts on `A1`, the `C'` inside `T` creates `a2 A2`, the inner `E'` consumes `(A1, a2)`,
   `b' = b_{a1,A2}` crosses the two survivors, the outer `E'` consumes `(A2, a1)`. The cusps occur nowhere.
2. *The chain of `γ'^{mir}_M`.* `Sh°(M ◁ r°_T⁻¹) ; κ°(M,U) ; σ°(M,U) ; κ°(U,M)⁻¹ ; Sh°(l°_{T⊙M})` (`gammaPrimeMirror`,
   `gammaMirror_eq`) through the words `Y°0, …, Y°12` of `kappaMirror` (the cells `k1Mirror`-`k20°`: (k1°) the mirror
   merges `ψ⁻¹` splitting `1 ⊗ (M ⊙ (T ⊙ U))` into seven factors; (k2°) the inner `C'` to the front, merged with the
   outer one; (k3°) `M` out of the inner tensor and the unit box `1 ⊗ U` beside it; (k4°) the inner `E'` through the
   crossing and merged with the outer one, assembling `P^{mir}_{A,A} = cyclicShiftMirror A A' A A'`) and `sigmaMirror`
   (`s1Mirror`, `s2Mirror`, `Θ^{mir}_{A,A}` of `lem_cyclic_shift_braiding_compat_mirror`, `s4Mirror`). Every `Y°i` is the
   same closed circuit drawn differently.
3. *Reduction of the upper form to the mirror form.* `gammaPrimeUpper_eq_transport`, `gammaDoublePrimeUpper_eq_transport`
   and the definition of `zigzagTransportUpper`: (U°) ⇔ (M°), (U°') ⇔ (M°') (both sides conjugated by the same
   invertible `β`'s). Steps 4-9 prove (M°), (M°').
4. *Removing the unit box* (mirror of lower step 2): `Sh°(M ◁ r°_T⁻¹) ; (k1°) = (t1°) ; Σ°⁺_M`, with `Σ°⁺_M` the insertion
   of the unit box `(1 ⊗ T) ⇒ (1 ⊗ T) ⊙ (1 ⊗ U)` (`r°⁻¹`, `ι⁻¹_{A',A}`) and the five-fold split of `1 ⊗ T`, by the
   naturality of the tensorator in its second pair (`lem_tensorator_natural`) and the right unit axiom of `⊗` at the
   1-cell `(1, T)` of `B × B` (`mathlib_pseudofunctor_right_unitor`; `r°_1 = l°_1`); its mirror at the end
   (`mathlib_pseudofunctor_left_unitor`): `(k1°)[U,M]⁻¹ ; Sh°(l°_{T⊙M}) = (Σ°⁻_M)⁻¹ ; (t7°)`. So (M°) is equivalent to
   (★°) `(t2°) ; (t3°) ; (t4°) ; (t5°) ; (t6°) = Σ°⁺_M ; κ°°(M,U) ; σ°(M,U) ; κ°°(U,M)⁻¹ ; (Σ°⁻_M)⁻¹ : X°1 ⇒ X°6`.
5. *Decomposing the block crossings (t2°), (t4°)* (mirror of lower step 3): by the compositor and unit axioms of the
   pseudonatural transformation `b` (`StrongTrans.naturality_comp`, `naturality_id`) along the five factors of `T`,
   resp. `T'`, into the crossings of the atoms `U ⊗ C'`, `E' ⊗ U` (tensor in the SECOND argument of `b`, forms (c)/(d)
   of `lem_braiding_naturality_tensor_factor`, opened by the hexagon modification `R`) and of the structural factors;
   in (t4°) the atoms `C' ⊗ 1`, `1 ⊗ E'` of `T'` cross in the FIRST argument (forms (a)/(b), opened by `S`). Result:
   `(t2°) ; … ; (t6°)` is a composite of (E1) tensorator/unit cells, (E2) single-strand atom crossings, (E3) structural
   cells and the two zigzag exchanges; no syllepsis.
6. *Decomposing the swap `σ°(M,U)`* (mirror of lower step 4): (s1°) `b_{(C',C')}⁻¹` into `b_{(U_I,C')}` and the
   single-strand crossings `b_{(C',U_{A'})}`, `b_{(C',U_A)}` (first-argument forms, `S`); (s2°) `b_{((1⊗U),(1⊗M))}⁻¹` into
   `b_{(U_A,M)}`-, `b_{(U_{A'},M)}`-type crossings (`R`); (s3°) `Θ^{mir}_{A,A} = Θ^m_L ; (Θ^m_R)⁻¹` as
   `lem_cyclic_shift_braiding_compat_mirror` constructs it, with the two syllepsis components `ν_{A'⊗A,A'}`,
   `ν_{A',A⊗A'}`; (s4°) `b_{(E',E')}⁻¹` likewise (`R`). `κ°°(M,U)`, `κ°°(U,M)⁻¹` are (E1), (E3) cells and one crossing each
   (`k14Mirror`).
7. *The zigzag exchanges are interchangers* (mirror of lower step 5, with Pstrągowski's cells for `p`):
   `(t3°) = p.zetaEvL ; p.zetaEvR⁻¹` is the composite of the unit cells at `I` (`evUnitL`, `evUnitR`, `υ_I`), the
   2-unitors, the `a`-cells, the pentagonator `π_{A,A',A,A'}` and the tensorator cells `evInterchangeFst`,
   `evInterchangeSnd⁻¹` (the two evaluations pass each other); `(t6°) = p.zetaCoevR ; p.zetaCoevL⁻¹` likewise for the
   two coevaluations (`coevInterchangeFst`, `coevInterchangeSnd`). Neither contains a crossing or a cusp: (E1)+(E3)
   composites.
8. *The core identity.* After steps 5-7 both sides of (★°) are composites of elementary cells (E1)-(E4) between `X°1`
   and `X°6`; their equality is `lem_pair_swap_eq_strand_transport_mirror` (a): the two `ν`'s of `Θ^{mir}` cancel the two
   full twists created when the first pair crosses the second pair in (s1°)-(s4°), while on the left no strand crosses
   another twice. Granting it, (★°) holds and (M°) follows by step 4; (U°) by step 3.
9. *The inverse*: see `zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror`.
10. *What is used*: the structure of `B` only (module docstring); no cusp, no coherence of the datum. -/
theorem zigzagTransportMirror_eq_gammaPrimeMirror :
    (zigzagTransportMirror d M).hom = (gammaPrimeMirror d M).hom := by
  have e1 : (gammaPrimeMirror d M).hom =
      ((mirrorShadowFunctor d).map (M ◁ (ρ_ d.T).inv) ≫ (kappaMirror d d M (𝟙 A)).hom) ≫
        ((sigmaMirror d d M (𝟙 A)).hom ≫ ((kappaMirror d d (𝟙 A) M).inv ≫
          (mirrorShadowFunctor d).map (λ_ (d.T ≫ M)).hom)) := by
    simp only [gammaPrimeMirror, gammaMirror, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      whiskerLeftIso_hom, Category.assoc]
  have e2 : ((mirrorShadowFunctor d).map (M ◁ (ρ_ d.T).inv) ≫ (kappaMirror d d M (𝟙 A)).hom) ≫
        ((sigmaMirror d d M (𝟙 A)).hom ≫ ((kappaMirror d d (𝟙 A) M).inv ≫
          (mirrorShadowFunctor d).map (λ_ (d.T ≫ M)).hom)) =
      (d.coev ◁ ((tensorLeftComp d.dual M d.T).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        (d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).hom ≫
        ((sigmaPlusMirror d M).hom ≫ (kappaCoreMirror d d M (𝟙 A)).hom))) ≫
        ((sigmaMirror d d M (𝟙 A)).hom ≫ ((kappaCoreMirror d d (𝟙 A) M).inv ≫
          ((sigmaMinusMirror d M).inv ≫
          (d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).inv ≫
          d.coev ◁ ((tensorLeftComp d.dual d.T M).hom ▷ (braid d.dual A ≫ d.ev)))))) := by
    rw [mapRhoInv_comp_kappaMirror, kappaMirror_inv_comp_mapLambda]
    rfl
  rw [e1, e2, zigzagTransportMirror_hom_eq, strandTransportMirror_eq_necklaceRouteMirror]
  simp only [necklaceRouteMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

/-- **(M°') The inverse of the mirrored zigzag transport equals `γ''^{mir}_M`**, `(τ^{mir}_M)⁻¹ = γ''^{mir}_M` as 2-cells
`Sh°(T ⊙ M) ⇒ Sh°(M ⊙ T)` (DAG node `lem_shadow_zigzag_transport_eq_rearrangement_upper`, claim (M°')): the transport of
the triangle block the other way around the loop (through `C'` first) equals the mirrored necklace route whose swap
`σ°(U,M)` has the inner pair of `Sh°(T ⊙ M)` as its first factor. Stated without a coherence hypothesis.

**Proof plan** (the node's step 9): by step 4 read backwards (the same two unit axioms of `⊗` and
`lem_tensorator_natural`), `γ''^{mir}_M = (t7°)⁻¹ ; Σ°⁻_M ; κ°°(U,M) ; σ°(U,M) ; κ°°(M,U)⁻¹ ; (Σ°⁺_M)⁻¹ ; (t1°)⁻¹`, while
`(τ^{mir}_M)⁻¹ = (t7°)⁻¹ ; … ; (t1°)⁻¹`; so the claim is equivalent to (★'°)
`(t6°)⁻¹ ; (t5°)⁻¹ ; (t4°)⁻¹ ; (t3°)⁻¹ ; (t2°)⁻¹ = Σ°⁻_M ; κ°°(U,M) ; σ°(U,M) ; κ°°(M,U)⁻¹ ; (Σ°⁺_M)⁻¹ : X°6 ⇒ X°1`, decomposed
as in steps 5-7 (the same cells, inverted and in the opposite order; `σ°(U,M)` has the shape of `σ°(M,U)` with the box
`M` on the other pair, `s2Mirror` now `b_{((1⊗M),(1⊗U))}⁻¹`), whose elementary form is
`lem_pair_swap_eq_strand_transport_mirror` (b). Then (U°') follows by step 3. -/
theorem zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror :
    (zigzagTransportMirror d M).inv = (gammaDoublePrimeMirror d M).hom := by
  have e1 : (gammaDoublePrimeMirror d M).hom =
      ((mirrorShadowFunctor d).map (λ_ (d.T ≫ M)).inv ≫ (kappaMirror d d (𝟙 A) M).hom) ≫
        ((sigmaMirror d d (𝟙 A) M).hom ≫ ((kappaMirror d d M (𝟙 A)).inv ≫
          (mirrorShadowFunctor d).map (M ◁ (ρ_ d.T).hom))) := by
    simp only [gammaDoublePrimeMirror, gammaMirror, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      whiskerLeftIso_hom, Category.assoc]
  have e2 : ((mirrorShadowFunctor d).map (λ_ (d.T ≫ M)).inv ≫ (kappaMirror d d (𝟙 A) M).hom) ≫
        ((sigmaMirror d d (𝟙 A) M).hom ≫ ((kappaMirror d d M (𝟙 A)).inv ≫
          (mirrorShadowFunctor d).map (M ◁ (ρ_ d.T).hom))) =
      (d.coev ◁ ((tensorLeftComp d.dual d.T M).inv ▷ (braid d.dual A ≫ d.ev)) ≫
        (d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ d.T) (𝟙 d.dual ⊗ₘ M) (braid d.dual A ≫ d.ev)).hom ≫
        ((sigmaMinusMirror d M).hom ≫ (kappaCoreMirror d d (𝟙 A) M).hom))) ≫
        ((sigmaMirror d d (𝟙 A) M).hom ≫ ((kappaCoreMirror d d M (𝟙 A)).inv ≫
          ((sigmaPlusMirror d M).inv ≫
          (d.coev ◁ (α_ (𝟙 d.dual ⊗ₘ M) (𝟙 d.dual ⊗ₘ d.T) (braid d.dual A ≫ d.ev)).inv ≫
          d.coev ◁ ((tensorLeftComp d.dual M d.T).hom ▷ (braid d.dual A ≫ d.ev)))))) := by
    rw [mapLambdaInv_comp_kappaMirror, kappaMirror_inv_comp_mapRho]
    rfl
  rw [e1, e2, zigzagTransportMirror_inv_eq, strandTransportMirror_inv_eq_necklaceRouteInvMirror]
  simp only [necklaceRouteInvMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

/-- **(U°) The upper zigzag transport equals the upper rearrangement**, `τ^{up}_M = γ'_M` as 2-cells `Sh(M ⊙ T) ⇒ Sh(T ⊙ M)`
on the upper shadow functor (the lower node's statement for the upper functor): the `β`-conjugate of (M°),
`zigzagTransportMirror_eq_gammaPrimeMirror`, through `gammaPrimeUpper_eq_transport` (the node's step 3). No `sorry` of
its own. -/
theorem zigzagTransportUpper_eq_gammaPrimeUpper :
    (zigzagTransportUpper d M).hom = (gammaPrimeUpper d M).hom := by
  rw [gammaPrimeUpper_eq_transport]
  simp only [zigzagTransportUpper, Iso.trans_hom, Iso.symm_hom,
    zigzagTransportMirror_eq_gammaPrimeMirror]

/-- **(U°') The inverse of the upper zigzag transport equals `γ''_M`**, `(τ^{up}_M)⁻¹ = γ''_M`: the `β`-conjugate of (M°'),
`zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror`, through `gammaDoublePrimeUpper_eq_transport` (the node's step 3).
No `sorry` of its own. -/
theorem zigzagTransportUpper_inv_eq_gammaDoublePrimeUpper :
    (zigzagTransportUpper d M).inv = (gammaDoublePrimeUpper d M).hom := by
  rw [gammaDoublePrimeUpper_eq_transport]
  simp only [zigzagTransportUpper, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror]

end ShadowDatum

end Cattrace
