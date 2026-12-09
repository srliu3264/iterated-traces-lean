import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.SinksPastBlockAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Exchanged
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The passenger square of the tail junction, proved: `sinksPastBlockSquare`; the junction from its primed form

Three theorems (one private), proved, no `sorry` (proved by SHEAF G4 hand UD, 2026-12-02), in a symmetric weak monoidal bicategory. Throughout,
`dR : ShadowEventsUpper R` and `dS : ShadowEventsUpper S` are RAW upper shadow events (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; no triangle
2-cell is assumed): `R' = dR.dual`, `S' = dS.dual`, `e_R = dR.ev` and `e_S = dS.ev` are the sinks, `dR.braided.ev = b_{R',R} ⊙ e_R` and
`dS.braided.ev = b_{S',S} ⊙ e_S` the braided sinks; `b` is the braiding, `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `I` the unit 0-cell,
`⊙` composition in diagrammatic order.

**The letters (P), (J), (J′).** They are the names that the statement module (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) gives
three of its propositions, and the declaration docstrings below use them: (P) is `SinksPastBlockSquare dR dS`, the passenger square of the junction;
(J) is `TailJunction dR dS`, the equation `tailBridgeSlidesB dR dS = tailBridgeFrames dR dS`; (J′) is `TailJunctionPrime dR dS`, the equation
`tailSlidePrime dR dS = tailFramesPrime dR dS`.

* `braidNat_braidedSinks_hom` (private) — the composition law of the braiding at the two braided sinks: the cell `b_{(dS.braided.ev, dR.braided.ev)}`
  is, in this order, the inverse of the tensorator `neckSnk dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`; whiskered by `b_{I,I}`), the
  cell `b_{(e_S, e_R)}`, the cell `b_{(b_{S',S}, b_{R',R})}` and the tensorator `neckSnk dS dR`, each whiskered. Proof: the landed
  `braidNat_comp_conj_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`) at two identity 2-isomorphisms,
  `xtb_map₂Iso_prod_refl_refl` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2`), `squarePaste_hom`
  (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`), the definition of `neckSnk`, and coherence.
* `sinksPastBlockSquare dR dS : SinksPastBlockSquare dR dS` — the passenger square (P): `neckTail dR dS ≪≫ (sigmaTail dR dS)⁻¹` equals
  `sinksPastBlock dR dS` (the two sinks carried past the block crossing), then the landed cell `thetaMirrorViaLowerPhiFrames R R' S S'`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Exchanged`) whiskered, then the tensorator `neckSnk dS dR` whiskered; `neckTail`,
  `sigmaTail`, `sinksPastBlock` are cells of the statement module. Proof: the abstract lemma `Cattrace.SinksPastBlockAbstract.sinksPastBlock_abs`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.SinksPastBlockAbstract`; any bicategory) at the cells `cyclicShiftMirrorAsBraided R R' S S'`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`), `neckSnk dR dS`, `neckSnk dS dR`, `unitorsAgreeIso`
  (`Cattrace.Bicategory.Monoidal.UnitorsAgree`), `braidUnitLunitIso` (`Cattrace.Bicategory.Monoidal.BraidingUnit`), the three pseudonaturality cells
  of the private theorem and `cyclicShiftBraid R R' S S'` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`), with the private theorem as its
  hypothesis; the two ends are matched by coherence after the cells of the statement are unfolded.
* `tailJunction_of_junctionPrime dR dS : TailJunctionPrime dR dS → TailJunction dR dS` — (J) from (J′): the pasting lemma `tailJunction_of_prime` of
  the statement module with the passenger square (P) discharged.

**The class.** The three theorems bind `SymmetricMonoidalBicategoryWeak B`, as the statement module does.

**Source.** No document states them; the three propositions are those of the statement module, unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- The composition axiom of the braiding at the two braided sinks, between the two tensorators. Raw events. -/
private theorem braidNat_braidedSinks_hom :
    (braidNat dS.braided.ev dR.braided.ev).hom =
      𝟙 _ ⊗≫ (neckSnk dR dS).inv ▷ braid (unitObj B) (unitObj B) ⊗≫
        (braid dS.dual S ⊗ₘ braid dR.dual R) ◁ (braidNat dS.ev dR.ev).hom ⊗≫
        (braidNat (braid dS.dual S) (braid dR.dual R)).hom ▷ (dR.ev ⊗ₘ dS.ev) ⊗≫
        braid (dS.dual ⊗ S) (dR.dual ⊗ R) ◁ (neckSnk dS dR).hom ⊗≫
        𝟙 (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.braided.ev ⊗ₘ dS.braided.ev)) := by
  have h : braidNat dS.braided.ev dR.braided.ev = _ :=
    braidNat_comp_conj_weak (Iso.refl (braid dS.dual S ≫ dS.ev)) (Iso.refl (braid dR.dual R ≫ dR.ev))
  rw [h, xtb_map₂Iso_prod_refl_refl, xtb_map₂Iso_prod_refl_refl]
  simp only [neckSnk, squarePaste_hom, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- **(P)**: the passenger square of the junction — `neckTail ; sigmaTail⁻¹` is the two sinks carried past the block crossing, G1's
`thetaMirrorViaLowerPhiFrames R R' S S'` in place, and the tensorator merging the pair braidings into the braided sinks. Raw events,
no triangle 2-cell. -/
theorem sinksPastBlockSquare : SinksPastBlockSquare dR dS := by
  have key := Cattrace.SinksPastBlockAbstract.sinksPastBlock_abs (cyclicShiftMirrorAsBraided R dR.dual S dS.dual) (neckSnk dR dS)
    (neckSnk dS dR) (unitorsAgreeIso (B := B)) (braidUnitLunitIso (B := B)) (braidNat dS.braided.ev dR.braided.ev)
    (braidNat dS.ev dR.ev) (braidNat (braid dS.dual S) (braid dR.dual R)) (cyclicShiftBraid R dR.dual S dS.dual)
    (braidNat_braidedSinks_hom dR dS)
  unfold SinksPastBlockSquare
  apply Iso.ext
  simp only [neckTail, sigmaTail, sinksPastBlock, thetaMirrorViaLowerPhiFrames, ShadowEvents.s4, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

/-- **(J) from (J′)**: the pasting lemma `tailJunction_of_prime` with the passenger square (P) discharged. Raw events. -/
theorem tailJunction_of_junctionPrime (hJ : TailJunctionPrime dR dS) : TailJunction dR dS :=
  tailJunction_of_prime dR dS (sinksPastBlockSquare dR dS) hJ

end ShadowEventsUpper

end Cattrace
