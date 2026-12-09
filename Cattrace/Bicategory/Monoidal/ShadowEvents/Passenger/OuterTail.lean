import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterMoves
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.Suffix
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The OUTER sink passenger through the tail of `κ`

Three theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PK, 2026-12-02).
Two data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

(k14)–(k20) are the cells 14 to 20 of `κ` (`kappaLower`); `kappaTail₁₄` is their composite, the tail of `κ`.

* `kappaTail₁₄_hom_suffix`: the tail is the suffix cell `Passenger.kappaSuffixHom dR.ev dS.ev`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.Suffix`) whiskered by the
  three letters in front of it — the definitions of the seven tails `kappaTail₁₄`, …, `kappaTail₂₀` and of `evalGen`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGen`) unfolded, with `k14_eq_braidPassCell` and `k16_eq_k16Gen` (the cell `k16` is the
  generic cell
  `k16Gen` at the events; `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInner`); coherence.
* `kpoTail₁₄_hom`: the tail route `kpoTail₁₄` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute`) is `Passenger.sufTail₁₄`.
* `kpo_tail₁₄`, the passenger square of the tail, the passenger in the sink of the FIRST datum:
  `(kpoPass₁₄ dR dS z M N).hom ≫ (kappaTail₁₄ dR dS M (N ≫ z)).hom =
    (kappaTail₁₄ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom`
  — the passenger isomorphism in front of the tail (`kpoPass₁₄`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterMoves`), then the tail
  at the box `N ≫ z`, is the
  tail at the sink with the passenger, then the necklace passenger isomorphism `neckPassSnkOut`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`). Proof: the
  suffix square `Passenger.suffix_pass` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.Suffix`); the merge of the passenger with the box
  letter passes the suffix cell
  (`Passenger.passTail_cell`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross`); `neckPassSnkOut` is the route
  `Passenger.sufRoute₂₁` followed by the box merge
  `kpoMerge₁₄` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute`), by unfolding and coherence.

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

/-- **The tail (k14)–(k20) of `κ` is the suffix cell, whiskered.** -/
theorem kappaTail₁₄_hom_suffix (M : R ⟶ S) (N : S ⟶ R) :
    (kappaTail₁₄ dR dS M N).hom =
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
        Passenger.kappaSuffixHom dR.ev dS.ev)) := by
  simp only [kappaTail₁₄, kappaTail₁₅, kappaTail₁₆, kappaTail₁₇, kappaTail₁₈, kappaTail₁₉, kappaTail₂₀,
    Passenger.kappaSuffixHom, evalGen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

variable (z : R ⟶ R)

/-- The route of the passenger in the word of (k14) (`kpoTail₁₄`, letter by letter) is the route of the suffix development. -/
theorem kpoTail₁₄_hom : (kpoTail₁₄ dR dS z).hom = (Passenger.sufTail₁₄ z dR.ev dS.ev).hom := by
  simp only [kpoTail₁₄, kpoCross₁₃, kpoCross₁₂, kpoCross₁₁, kpoCross₁₀, kpoCross₉, Passenger.sufTail₁₄, Passenger.sufRoute₁₄,
    Passenger.passCross, Passenger.cubeSrc, squarePaste_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

variable (M : R ⟶ S) (N : S ⟶ R)

/-- **The passenger square of the tail (k14)–(k20)**, outer sink. -/
theorem kpo_tail₁₄ :
    (kpoPass₁₄ dR dS z M N).hom ≫ (kappaTail₁₄ dR dS M (N ≫ z)).hom =
      (kappaTail₁₄ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (neckPassSnkOut dR dS z M N).hom := by
  have hs := Passenger.suffix_pass z dR.ev dS.ev
  rw [← kpoTail₁₄_hom] at hs
  have h0 := Passenger.passTail_cell ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpoMerge₁₄ dR dS z M N) (kpoTail₁₄ dR dS z)
    (Passenger.sufRoute₂₁ z dR.ev dS.ev) (Passenger.kappaSuffixHom dR.ev dS.ev)
    (Passenger.kappaSuffixHom ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev) dS.ev) hs
  rw [kappaTail₁₄_hom_suffix, kappaTail₁₄_hom_suffix]
  show (kpoPass₁₄ dR dS z M N).hom ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
        Passenger.kappaSuffixHom dR.ev dS.ev)) =
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
        Passenger.kappaSuffixHom ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev) dS.ev)) ≫
      (neckPassSnkOut dR dS z M N).hom
  calc _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁
          ((Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpoMerge₁₄ dR dS z M N) (kpoTail₁₄ dR dS z)).hom ≫
            (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ Passenger.kappaSuffixHom dR.ev dS.ev)) := by
        simp only [kpoPass₁₄, whiskerLeftIso_hom, whiskerLeft_comp]
    _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁
          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ Passenger.kappaSuffixHom ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev) dS.ev ≫
            (Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpoMerge₁₄ dR dS z M N)
              (Passenger.sufRoute₂₁ z dR.ev dS.ev)).hom)) := by
        rw [h0]
    _ = _ := by
        simp only [neckPassSnkOut, Passenger.passTail, Passenger.sufRoute₂₁, Passenger.sufChi₂₁, Passenger.passCross, kpoMerge₁₄,
          bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.ShadowEvents
