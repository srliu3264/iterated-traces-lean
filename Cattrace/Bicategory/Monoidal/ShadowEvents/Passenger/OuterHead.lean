import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterExch
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The OUTER sink passenger through the first step of `κ`

One theorem, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PK, 2026-12-02; the
text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_moves.py`). Two data `dR : ShadowEvents R`,
`dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

(k1) is the first cell of `κ` (`kappaLower`), the split of the box; `kappaStep₁` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`)
is that cell whiskered,
followed by the re-bracketing to the source word of the next tail. The theorem is its passenger square, the passenger in the sink of
the FIRST datum:
`kpo_sq₁ : (kpoPass₁ dR dS z M N).hom ≫ (kappaStep₁ dR dS M (N ≫ z)).hom =
  (kappaStep₁ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₂ dR dS z M N).hom`
— the passenger isomorphism in front of the first step (`kpoPass₁`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells`), then the
step at the box `N ≫ z`,
is the step at the sink with the passenger, then the passenger isomorphism in front of the second step (`kpoPass₂`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterExch`).

Proof. The crossing of the braiding passes the split by the interchange law (`whisker_exchange`), and the merge of the passenger with
the whole box, re-bracketed and split, is the split followed by the merge with the last letter: `k1_pass_comp`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells`).

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

variable (z : R ⟶ R) (M : R ⟶ S) (N : S ⟶ R)

/-- **The passenger square of the step (k1)**, outer sink: `k1_pass_comp` and one exchange. -/
theorem kpo_sq₁ :
    (kpoPass₁ dR dS z M N).hom ≫ (kappaStep₁ dR dS M (N ≫ z)).hom =
      (kappaStep₁ (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) dS M N).hom ≫ (kpoPass₂ dR dS z M N).hom := by
  have hk := k1_pass_comp dR dS z M N
  show (kpoPass₁ dR dS z M N).hom ≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS M (N ≫ z)) (braid R dR.dual ≫ dR.ev)) ≪⊗≫ Iso.refl (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ z) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS M N) (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ≪⊗≫ Iso.refl (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))))).hom ≫
      (kpoPass₂ dR dS z M N).hom
  simp only [kpoPass₁, kpoPass₂, kpoMerge₉, Passenger.passTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  calc _ = dR.coev ◁ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ◁ (kpoCross₉ dR z).hom ⊗≫
          ((tensorRightComp (M ≫ (dS.T ≫ N)) z dR.dual).hom ≫ ((tensorFun B).map₂Iso (Iso.prod (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) (Iso.refl (𝟙 dR.dual)))).hom ≫
            (k1 dR dS M (N ≫ z)).hom) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = dR.coev ◁ ((((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ◁ (kpoCross₉ dR z).hom ≫ (k1 dR dS M N).hom ▷ ((z ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫
          ((M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp N z dR.dual).hom))))))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        rw [hk]
        bicategory
    _ = dR.coev ◁ (((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) ≫ _ ◁ (kpoCross₉ dR z).hom) ⊗≫
          ((M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp N z dR.dual).hom))))))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace.ShadowEvents
