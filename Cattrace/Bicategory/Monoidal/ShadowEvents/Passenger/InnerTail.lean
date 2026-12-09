import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerMoves
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterTail
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerRoute
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.Suffix
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SuffixIn
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The INNER sink passenger through the tail of `κ`

One theorem, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PK, 2026-12-02).
Two data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : S ⟶ S`.

(k14)–(k20) are the cells 14 to 20 of `κ` (`kappaLower`); `kappaTail₁₄` is their composite, the tail of `κ`. The theorem is the passenger
square of that tail, the passenger in the sink of the SECOND datum:
`kpi_tail₁₄ : (kpiPass₁₄ dR dS z M N).hom ≫ (kappaTail₁₄ dR dS (M ≫ z) N).hom =
  (kappaTail₁₄ dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N).hom ≫ (neckPassSnkIn dR dS z M N).hom`
— the passenger isomorphism in front of the tail (`kpiPass₁₄`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerMoves`), then the tail at
the box `M ≫ z`, is the
tail at the sink with the passenger, then the necklace passenger isomorphism `neckPassSnkIn`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`).

Proof. The tail is the suffix cell `Passenger.kappaSuffixHom`, whiskered (`kappaTail₁₄_hom_suffix`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterTail`); the
suffix square `Passenger.suffix_pass_in` with its routes `Passenger.sufInTail₁₄`, `Passenger.sufInRoute₂₁`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SuffixIn`);
the merge of the passenger with the box letter passes the suffix cell (`Passenger.passTail_cell`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross`); and
`neckPassSnkIn` is the route `Passenger.sufInRoute₂₁` followed by the box merge `kpiMerge₁₄` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerRoute`), by
unfolding and coherence.

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (z : S ⟶ S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The passenger square of the tail (k14)–(k20)**, inner sink. -/
theorem kpi_tail₁₄ :
    (kpiPass₁₄ dR dS z M N).hom ≫ (kappaTail₁₄ dR dS (M ≫ z) N).hom =
      (kappaTail₁₄ dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N).hom ≫ (neckPassSnkIn dR dS z M N).hom := by
  have hs := Passenger.suffix_pass_in z dR.ev dS.ev
  have h0 := Passenger.passTail_cell ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpiMerge₁₄ dR dS z M N)
    (Passenger.sufInTail₁₄ z dR.ev dS.ev) (Passenger.sufInRoute₂₁ z dR.ev dS.ev) (Passenger.kappaSuffixHom dR.ev dS.ev)
    (Passenger.kappaSuffixHom dR.ev ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) hs
  rw [kappaTail₁₄_hom_suffix, kappaTail₁₄_hom_suffix]
  show (kpiPass₁₄ dR dS z M N).hom ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ≫ z) ⊗ₘ 𝟙 dR.dual)) ◁
        Passenger.kappaSuffixHom dR.ev dS.ev)) =
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
        Passenger.kappaSuffixHom dR.ev ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev))) ≫
      (neckPassSnkIn dR dS z M N).hom
  calc _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁
          ((Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpiMerge₁₄ dR dS z M N)
              (Passenger.sufInTail₁₄ z dR.ev dS.ev)).hom ≫
            ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ≫ z) ⊗ₘ 𝟙 dR.dual)) ◁ Passenger.kappaSuffixHom dR.ev dS.ev)) := by
        simp only [kpiPass₁₄, whiskerLeftIso_hom, whiskerLeft_comp]
    _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁
          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ Passenger.kappaSuffixHom dR.ev ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev) ≫
            (Passenger.passTail ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (kpiMerge₁₄ dR dS z M N)
              (Passenger.sufInRoute₂₁ z dR.ev dS.ev)).hom)) := by
        rw [h0]
    _ = _ := by
        simp only [neckPassSnkIn, Passenger.passTail, Passenger.sufInRoute₂₁, Passenger.sufInChi₂₁, Passenger.passCross, kpiMerge₁₄,
          bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.ShadowEvents
