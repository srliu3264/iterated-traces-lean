import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBackAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBackLetters
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp

/-!
# The sink-back square: the slide side of the tail is the lower sink phase at the braided events

One theorem, proved, no `sorry` (proved by SHEAF G1 hand SK for G4, 2026-12-02):

`sinkBackSquare (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) : SinkBackSquare dR dS`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`, where it
is labelled (N-ρ)): `rhoMid dR dS ≪≫ topTail dR dS = slideKappa dR dS`, 2-isomorphisms from `delta4Mid R R' S S' ⊙ tailRest dR dS` to the word
`slideTarget dR dS`, where `slideKappa dR dS` is the coherence isomorphism between these two words. Raw events: no datum, no triangle 2-cell
of a duality.

**In words.** `R' = dR.dual`, `S' = dS.dual`, `V = S ⊗ S'`; `e_S = dS.ev`, `e_R = dR.ev` the sinks; `ê_S = b_{S',S} ⊙ e_S`,
`ê_R = b_{R',R} ⊙ e_R` the braided sinks (the sinks of `dS.braided`, `dR.braided`); `b` the braiding, `a`, `a•` the associator and its adjoint
inverse, `U_X` the identity 1-cell, `R_X`, `L_X` the unitors, `I` the unit 0-cell, `⊙` the composition of 1-cells in diagrammatic order.
* `rhoMid dR dS` is the cell `ρ = tailRestIso dR dS` behind `delta4Mid R R' S S' = b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ a•_{R⊗S',S,R'}`
  (the middle word of the cell `δ₄` of the declaration docstring). `ρ` is: the braided sink `ê_S` split into `b_{S',S}` and `e_S` under
  `(U_R ⊗ −) ⊗ U_{R'}` (two tensorators); then `sinkBack e_S e_R` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`) — the word
  `(U_R ⊗ e_S) ⊙ R_R` carried back over `R'` by the braiding, and the cells of `sinkBackTail e_S e_R`.
* `topTail dR dS` is: steps 5 and 6 of the slide core (`braidUnsplit`, `slideTail`;
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`), whiskered by the two sinks; the tensorator `neckSnk dS dR` merging the two
  pair braidings into the braided sinks (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`); the lower sink phase
  `ShadowEvents.sinkPhase dR.braided dS.braided` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase`) inverted.

So the square says: behind `b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S})`, the slide side — `ρ`, `braidUnsplit`, `slideTail`, `neckSnk dS dR` — IS
the lower sink phase at the braided events, whose seven cells are: k14 (the braiding's cell at `a_{R,S',S} ⊙ (U_R ⊗ ê_S) ⊙ R_R`, second slot
`U_{R'}`), the pentagon pair `pentagonInvPair R' R S' S`, k16 (the associator past `U_{R'} ⊗ (U_R ⊗ ê_S)`), `(rightTwoUnitor R' R)⁻¹`, k18
(the right unitor past `ê_R`), the merge `unitBlockMerge ê_R ê_S`, and `υ_I⁻¹ : R_I ⟹ L_I`.

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak`, the class of the proposition. No syllepsis and no axiom of the
symmetry is used: the braiding enters through its composition axiom and its 2-naturality only.

**Proof.** `SinkBackAbstract.sinkBack_abs` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBackAbstract`; any bicategory, one
letter per 1-cell and per cell) gives the equality of the slide side and the sink phase on the tail behind `a•_{R⊗S',S,R'}`, from three
regions and one triangle identity:
* the braid region — `SinkBackAbstract.sinkBack_abs_braid` with the passes of the letters `a_{R,S',S}`, `U_R ⊗ b_{S',S}`, `U_R ⊗ e_S`, `R_R`
  across `R'` (`SinkBackLetters.braidPass₂` twice, `braidPass₃`, `braidPass_split`;
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBackLetters`): the split of `ê_S`, the head of `sinkBack` and `braidUnsplit`
  compose to k14 followed by the split of `ê_S` behind the braiding;
* the associator region — the landed `k16Gen_comp R' R b_{S',S} e_S` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`): k16
  at the composite `ê_S` is the cell at `b_{S',S}` (in `slideTail`) and the cell at `e_S` (in `sinkBackTail`), between a split and a merge;
* the unit block — `SinkBackAbstract.sinkBack_abs_unit` with `SinkBackLetters.runitNat_comp_inv_chain`, the landed
  `unitBlockMerge_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`), `unitBlockMerge_comp_left`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`), `blockUnitMerge_compTensorRightId`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`) and `SinkBackLetters.tensorIdCompRight_tensorIdCompLeft`: the unit cells of
  `sinkBackTail`, the merge of the two pair braidings (in `slideTail`) and `neckSnk dS dR` compose to k18 and `unitBlockMerge ê_R ê_S`. The one
  place where the two sinks cross is here: the interchange of `e_S` with `b_{R',R}` in `sinkBackTail` is cancelled against the merges inside
  `unitBlockMerge ê_R ê_S`;
* the pair `(assocCounit R' R V)⁻¹` (in `sinkBackTail`), `(assocUnit R' R V)⁻¹` (in `slideTail`) is removed by the landed left triangle identity
  `assocUnit_assocCounit_left R' R V` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`).
The pentagon pair, `(rightTwoUnitor R' R)⁻¹` and `υ_I⁻¹` are the same cells on both sides. The abstract equality, whiskered behind
`a•_{R⊗S',S,R'}`, has `ShadowEvents.sinkPhase dR.braided dS.braided` on its right (by unfolding the sink phase). In the proposition the slide
side is followed by the sink phase inverted: the two cancel, and what is left of both sides is coherence (the tactic `bicategory`).

**Source.** No document states it. It is one of the four squares from which `slideSinkSquare_of_squares` (the statement module) gives
the sink square of the junction of the bridge between the mirror necklace and the lower necklace, in the direct route for the weak
big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- **(N-ρ)**: `ρ` behind the middle word of `δ₄`, steps 5, 6 of the slide core, the tensorator of the necklace's sink bridge and
the lower sink phase at the braided events inverted compose to the coherence isomorphism `slideKappa`. -/
theorem sinkBackSquare : SinkBackSquare dR dS := by
  -- region (A): the braid
  have hA := SinkBackAbstract.sinkBack_abs_braid (SP1 := _) (SP2 := _)
    (Nu := (braidNat (assoc R dS.dual S) (𝟙 dR.dual)).hom)
    (Nv := (braidNat (𝟙 R ⊗ₘ braid dS.dual S) (𝟙 dR.dual)).hom)
    (Nw := (braidNat (𝟙 R ⊗ₘ dS.ev) (𝟙 dR.dual)).hom)
    (Nt := (braidNat (runit R) (𝟙 dR.dual)).hom)
    (Nvw := (braidNat (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) (𝟙 dR.dual)).hom)
    (SBH := _) (BU := _) (K14 := _)
    (hSBH := SinkBackLetters.braidPass₂ dR.dual (𝟙 R ⊗ₘ dS.ev) (runit R))
    (hBU := SinkBackLetters.braidPass₂ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ braid dS.dual S))
    (hK14 := SinkBackLetters.braidPass₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) (runit R))
    (hN := SinkBackLetters.braidPass_split dR.dual (𝟙 R ⊗ₘ braid dS.dual S) (𝟙 R ⊗ₘ dS.ev)
      (tensorLeftComp R (braid dS.dual S) dS.ev).symm)
  -- region (D): the unit block
  have hD := SinkBackAbstract.sinkBack_abs_unit
    (RNc := (runitNat (braid dR.dual R)).inv) (RNf := (runitNat dR.ev).inv)
    (UBce := (unitBlockMerge (braid dR.dual R) dS.ev).hom) (BUce := blockUnitMerge (braid dR.dual R) dS.ev)
    (UBfe := (unitBlockMerge dR.ev dS.ev).hom)
    (MB := (unitBlockMerge (braid dR.dual R) (braid dS.dual S)).hom) (NS := (neckSnk dS dR).hom)
    (M3 := tensorLeftComp (dR.dual ⊗ R) (braid dS.dual S) dS.ev)
    (TR := tensorRightComp (braid dR.dual R) dR.ev (unitObj B))
    (CT := (compTensorRightId dS.ev (braid dR.dual R) dR.ev).hom)
    (TL := (tensorIdCompLeft (braid dR.dual R ≫ dR.ev) (braid dS.dual S) dS.ev).hom)
    (TRr := (tensorIdCompRight dS.ev (braid dR.dual R) dR.ev).hom)
    (UBcfe := (unitBlockMerge (braid dR.dual R ≫ dR.ev) dS.ev).hom)
    (DL := _) (K18 := (runitNat (braid dR.dual R ≫ dR.ev)).inv)
    (K19 := (unitBlockMerge (braid dR.dual R ≫ dR.ev) (braid dS.dual S ≫ dS.ev)).hom)
    (hDL := rfl)
    (hK18 := SinkBackLetters.runitNat_comp_inv_chain (braid dR.dual R) dR.ev)
    (hK19 := (unitBlockMerge_comp_right (braid dR.dual R ≫ dR.ev) (braid dS.dual S) dS.ev).trans (by bicategory))
    (hUB := (unitBlockMerge_comp_left (braid dR.dual R) dR.ev dS.ev).trans (by bicategory))
    (hCT := by
      refine Eq.trans ?_ ((blockUnitMerge_compTensorRightId (braid dR.dual R) dR.ev dS.ev).trans ?_) <;> bicategory)
    (hTL := by
      refine Eq.trans ?_
        ((SinkBackLetters.tensorIdCompRight_tensorIdCompLeft (braid dR.dual R) dR.ev (braid dS.dual S) dS.ev).trans ?_) <;>
      bicategory)
  -- region (C): the associator
  have hk := k16Gen_comp dR.dual R (braid dS.dual S) dS.ev
  simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at hk
  -- the abstract square
  have key := SinkBackAbstract.sinkBack_abs (SP1 := _) (SBH := _) (BU := _) (K14 := _) (SP2 := _)
    (π := pentagonInvPair dR.dual R dS.dual S) (η := assocUnit dR.dual R (S ⊗ dS.dual))
    (ε := assocCounit dR.dual R (S ⊗ dS.dual))
    (K16b := (assocNat (𝟙 dR.dual) (𝟙 R) (braid dS.dual S)).inv ≫
      (tensorIdLeft dR.dual R (braid dS.dual S)).hom ▷ assoc dR.dual R (S ⊗ dS.dual))
    (K16e := (assocNat (𝟙 dR.dual) (𝟙 R) dS.ev).inv ≫ (tensorIdLeft dR.dual R dS.ev).hom ▷ assoc dR.dual R (unitObj B))
    (K16be := (assocNat (𝟙 dR.dual) (𝟙 R) (braid dS.dual S ≫ dS.ev)).inv ≫
      (tensorIdLeft dR.dual R (braid dS.dual S ≫ dS.ev)).hom ▷ assoc dR.dual R (unitObj B))
    (M3 := (tensorLeftComp (dR.dual ⊗ R) (braid dS.dual S) dS.ev).hom)
    (U2 := (rightTwoUnitor dR.dual R).inv) (DL := _) (υ := (unitorsAgreeIso (B := B)).inv)
    (MB := (unitBlockMerge (braid dR.dual R) (braid dS.dual S)).hom) (NS := (neckSnk dS dR).hom)
    (K18 := (runitNat (braid dR.dual R ≫ dR.ev)).inv)
    (K19 := (unitBlockMerge (braid dR.dual R ≫ dR.ev) (braid dS.dual S ≫ dS.ev)).hom)
    (hA := hA)
    (hC := by
      refine Eq.trans ?_ hk.symm
      bicategory)
    (hD := hD)
    (tri := assocUnit_assocCounit_left dR.dual R (S ⊗ dS.dual))
  -- the slide side behind `a•_{R⊗S',S,R'}` is the lower sink phase at the braided events
  have hK := (congrArg (fun θ =>
      𝟙 (ShadowEvents.halfOpenTail dR.braided dS.braided) ⊗≫ assocInv (R ⊗ dS.dual) S dR.dual ◁ θ ⊗≫
        𝟙 (cyclicShift R dR.dual S dS.dual ≫ (dR.braided.ev ⊗ₘ dS.braided.ev) ≫ lunit (unitObj B))) key).trans
    (show _ = (ShadowEvents.sinkPhase dR.braided dS.braided).hom by
      simp only [ShadowEvents.sinkPhase, ShadowEvents.k14, ShadowEvents.k16, ShadowEvents.k18, bicategoricalIsoComp,
        Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
  have hK' := congrArg (fun θ =>
    𝟙 (delta4Mid R dR.dual S dS.dual ≫ tailRest dR dS) ⊗≫
      (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S)) ◁ θ ⊗≫
      (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S)) ◁
        (ShadowEvents.sinkPhase dR.braided dS.braided).inv ⊗≫
      𝟙 (slideTarget dR dS)) hK
  beta_reduce at hK'
  unfold SinkBackSquare
  apply Iso.ext
  simp only [rhoMid, topTail, slideKappa, tailRestIso, sinkBack, sinkBackTail, slideCoreStep₅, slideCoreStep₆, braidUnsplit,
    slideTail, k16Gen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine Eq.trans ?_ (hK'.trans ?_)
  · bicategory
  · calc _ = 𝟙 (delta4Mid R dR.dual S dS.dual ≫ tailRest dR dS) ⊗≫
            (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S)) ◁
              ((ShadowEvents.sinkPhase dR.braided dS.braided).hom ≫ (ShadowEvents.sinkPhase dR.braided dS.braided).inv) ⊗≫
            𝟙 (slideTarget dR dS) := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory

end ShadowEventsUpper

end Cattrace
