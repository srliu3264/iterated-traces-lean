import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareBox
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareBridges
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareTransport
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareMidNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareSplit
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkClosed
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The zigzag square of the head square: `headZigzagSquare`

Two theorems, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). The statement of record is the proposition
`ShadowEventsUpper.HeadZigzagSquare dR dS M N` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`, unchanged: one of the
block squares from which `kappaHeadSquarePrime_of_squares` (the same module) obtains the head square. Raw events: `dR`, `dS` are
upper events at `R`, `S` (a dual 0-cell, a source and a sink, no relation between them), `M : R ⟶ S` and `N : S ⟶ R` are the boxes; no
datum, no triangle 2-cell. In the cut this square carries the letter (RA) — the block square of the right side of the head square
that holds the comparison `ζ_S` of the two zigzags — and the declaration docstrings below use that letter; k1 there is the split
`ShadowEvents.k1` of the lower opening (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`).

## In words

`R'`, `S'` are the dual 0-cells, `c_S`, `e_S` the source and the sink of `dS`, `c″ = c_S ⊙ (U_{S'} ⊗ N)` the source with the box `N` read in
(`headSrc dS N`), `ζ_S` the structural comparison of the upper zigzag of `(c_S, e_S)` with the lower zigzag of the braided pair
(`dS.zigzagIso`, of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`).

* **`headZigzagSquare dR dS M N : HeadZigzagSquare dR dS M N`** — under `− ⊗ U_{R'}`, behind `M`: `ζ_S` in the box, the split
  `ShadowEvents.k1` and the box `N` carried through the sink half of the lower zigzag (`ShadowEvents.k9`, `k10`, `k11` at the braided
  events; together `headZigzagChain`) equal `N` carried through the sink half of the upper zigzag and read into the source
  (`headBoxN`), the sink half in sink form at the third object `R` (`sinkHalfSnkUnder`), the source slide at `c″` (`sourcePassSrcSnk`)
  and the box `N` through the pair crossing `b_{S',−}` (`headThetaN`).
* `headZigzagBox dS N` — the same equation before `M ◁ −` and `− ⊗ U_{R'}`, as an equation of 2-isomorphisms from the upper zigzag
  followed by `N`: `ζ_S ▷ N` is `nThroughSinkUpper dS N`, then the chain `headZigzagUpChain` of the three cells `Cattrace.ZigzagBraided.zbMidSnkGen R e_S`,
  `Cattrace.ZigzagBraided.zbSrcSnk S c″` and the 2-isomorphism that `headThetaN` holds between its outer tensorators, then the inverse of the chain
  `headZigzagLowPush` of the three 2-isomorphisms that `k9`, `k10`, `k11` hold between their tensorators (the two chains:
  `Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareTransport`).

## The class

Both theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the proposition and its cells are typed; they are in the
namespace `Cattrace.ShadowEventsUpper`, as the proposition.

## Proof

`headZigzagBox`: (1) `Cattrace.ZigzagBraided.zigzagBraidedEqSnk c_S e_S` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkClosed`) replaces
`ζ_S` by ζ in sink form, `Cattrace.ZigzagBraided.zigzagBraidedSnkGen c_S e_S`; (2) `Cattrace.ZigzagBraided.zigzagBraidedSnkGen_isModif c_S e_S N`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareBox`) — ζ in sink form is a modification in its third object
along `N`, the box read into the source — expresses it whiskered by `N` through ζ in sink form at `c″` and the squares of the two
zigzags; (3) `Cattrace.ZigzagBraided.zigzagBraidedSnkGen_eq_mid` regroups ζ in sink form at `c″` through `zbMidSnkGen R e_S`, and
`Cattrace.ZigzagBraided.whiskerNatRight_zbSinkNat`, `Cattrace.ZigzagBraided.whiskerNatLeft_zbSinkNat_braided` write the squares in the letters of `nThroughSinkUpper` and of
`k10`, `k11` (the three: `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareBridges`); (4) the two sides then hold the
same cells in the same order, and bicategorical coherence (the tactic `bicategory`) closes the equation.

`headZigzagSquare`: the first cells of the two sides are `M ◁ (ζ_S ▷ N)` and `M ◁ nThroughSinkUpper dS N` under `− ⊗ U_{R'}`. By
`headZigzagBox` and `trWhisk_whiskerLeftIso_weak`, `trWhisk_trans_weak`, `trWhisk_symm_weak`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1`) the first is expressed by the second, the upper
chain and the inverse of the lower chain, each under `− ⊗ U_{R'}`; `headZigzagLowPush_transports` and `headZigzagUpChain_transports`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareTransport`) carry the chains through the splits of
`ShadowEvents.k1` and of `headBoxSplit`, where they become the cells `k9`, `k10`, `k11` and `sinkHalfSnkUnder`, `sourcePassSrcSnk`, the
core of `headThetaN`; bicategorical coherence compares the result with the two sides as the cut types them.

In the modules of this proof (this one and the six `HeadZigzagSquare…` modules it imports) the unit cell `u` of the braiding
enters through its naturality `braidUnitU_naturality N` (`Cattrace.Bicategory.Monoidal.BraidingUnit`, in the sink slide), the cell
`braidUnitInvZeta S` is the same cell on both sides of the source slide, and the syllepsis enters through its modification axiom
`syllepsis_naturality`. The comparison of ζ with ζ in sink form is the cited theorem `Cattrace.ZigzagBraided.zigzagBraidedEqSnk`, with its own proof.

## Source and consumer

The statement is the cut's; no document states it. The consumer is `kappaHeadRightSide_of_blocks`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`), which takes it as its hypothesis `hRA`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- **(RA) in the box**: `ζ_S ▷ N` through the sink form of ζ at the third object `R` with the box read into the source. -/
theorem headZigzagBox (dS : ShadowEventsUpper S) (N : S ⟶ R) :
    whiskerRightIso dS.zigzagIso N =
      nThroughSinkUpper dS N ≪≫
        headZigzagUpChain (Cattrace.ZigzagBraided.zbMidSnkGen R dS.ev) (Cattrace.ZigzagBraided.zbSrcSnk S (headSrc dS N))
          (tensorRightComp (headSrc dS N) (braid dS.dual R) S ≪≫
            (tensorFun B).map₂Iso (Iso.prod (headBoxCross dS N) (Iso.refl (𝟙 S))) ≪≫
            (tensorRightComp dS.braided.coev (N ⊗ₘ 𝟙 dS.dual) S).symm) ≪≫
        (headZigzagLowPush (q := lunitInv S) (c := dS.braided.coev ⊗ₘ 𝟙 S) (runitNat N).symm
          (blockInterchange N dS.braided.ev)
          (whiskerLeftIso (assoc S dS.dual S) (tensorIdRight N dS.dual S).symm ≪≫
            (assocNat N (𝟙 dS.dual) (𝟙 S)).symm)).symm := by
  have hmod := Cattrace.ZigzagBraided.zigzagBraidedSnkGen_isModif dS.coev dS.ev N
  unfold IsModif at hmod
  have hζ : dS.zigzagIso = Cattrace.ZigzagBraided.zigzagBraidedSnkGen dS.coev dS.ev := Cattrace.ZigzagBraided.zigzagBraidedEqSnk dS.coev dS.ev
  have h1 : (Cattrace.ZigzagBraided.zigzagBraidedSnkGen dS.coev dS.ev).hom ▷ N =
      (Cattrace.ZigzagBraided.zbUpperNat dS.coev dS.ev N).inv ≫
        𝟙 S ◁ (Cattrace.ZigzagBraided.zigzagBraidedSnkGen (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N)) dS.ev).hom ≫
        (Cattrace.ZigzagBraided.zbLowerNat dS.coev dS.ev N).hom := by
    rw [hmod, Iso.inv_hom_id_assoc]
  apply Iso.ext
  rw [hζ]
  simp only [whiskerRightIso_hom, Iso.trans_hom]
  rw [h1, Cattrace.ZigzagBraided.zigzagBraidedSnkGen_eq_mid]
  unfold Cattrace.ZigzagBraided.zbUpperNat Cattrace.ZigzagBraided.zbLowerNat Cattrace.ZigzagBraided.zbMidSnkSrcNat Cattrace.ZigzagBraided.zbSrcNat Cattrace.ZigzagBraided.zbSrcBraidedNat nThroughSinkUpper
    headZigzagUpChain headZigzagLowPush headBoxCross
  rw [Cattrace.ZigzagBraided.whiskerNatRight_zbSinkNat, Cattrace.ZigzagBraided.whiskerNatLeft_zbSinkNat_braided]
  unfold compNat
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, idNat_hom, idNat_inv,
    Category.assoc]
  bicategory

/-- **(RA), the zigzag square**: `ζ_S` in the box, the split k1 and `N` carried through the sink half of the lower zigzag equal
`N` carried through the sink half of the upper zigzag, the sink half in sink form at the third object `R`, the source slide and
the box `N` through the pair crossing. -/
theorem headZigzagSquare (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R) :
    HeadZigzagSquare dR dS M N := by
  have hbox := headZigzagBox dS N
  have hL := headZigzagLowPush_transports (W := dR.dual) (q := lunitInv S) (c := dS.braided.coev ⊗ₘ 𝟙 S)
    (runitNat N).symm (blockInterchange N dS.braided.ev)
    (whiskerLeftIso (assoc S dS.dual S) (tensorIdRight N dS.dual S).symm ≪≫ (assocNat N (𝟙 dS.dual) (𝟙 S)).symm)
  have hR := headZigzagUpChain_transports (W := dR.dual) (Cattrace.ZigzagBraided.zbMidSnkGen R dS.ev) (Cattrace.ZigzagBraided.zbSrcSnk S (headSrc dS N))
    (tensorRightComp (headSrc dS N) (braid dS.dual R) S ≪≫
      (tensorFun B).map₂Iso (Iso.prod (headBoxCross dS N) (Iso.refl (𝟙 S))) ≪≫
      (tensorRightComp dS.braided.coev (N ⊗ₘ 𝟙 dS.dual) S).symm)
  have e1 := (Iso.inv_comp_eq _).mpr hL.symm
  have e3 := (congrArg (fun t => _ ≫ t) e1).trans hR
  have key := congrArg
    (fun t : zigUpperN dS N ⊗ₘ 𝟙 dR.dual ⟶
        (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.braided.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) =>
      (M ⊗ₘ 𝟙 dR.dual) ◁ ((trWhisk (nThroughSinkUpper dS N) dR.dual).hom ≫ t) ⊗≫
        𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N ≫ headSinkLow dR dS)) e3
  have key₂ := congrArg (fun t => (tensorRightComp M (dS.T ≫ N) dR.dual).inv ≫ t) key
  beta_reduce at key₂
  have hwl := @trWhisk_whiskerLeftIso_weak B _ _
  have htr := @trWhisk_trans_weak B _ _
  have hsy := @trWhisk_symm_weak B _ _
  unfold trWhisk at hwl htr hsy
  unfold HeadZigzagSquare
  apply Iso.ext
  unfold headZigzagChain headBoxN ShadowEvents.headBoxChain headBoxSplit ShadowEvents.k1 ShadowEvents.k9
    ShadowEvents.k10 ShadowEvents.k11 sinkHalfSnkUnder sourcePassSrcSnk headThetaN
  rw [hbox]
  simp only [hwl]
  rw [htr (nThroughSinkUpper dS N), htr (headZigzagUpChain _ _ _), hsy (headZigzagLowPush _ _ _)]
  simp only [trSplit, trWhisk, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, id_whiskerRight,
    whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc] at key₂ ⊢
  refine Eq.trans ?_ (key₂.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
