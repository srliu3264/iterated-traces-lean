import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SrcCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The OUTER source passenger through the steps (k9)–(k12), (k14)–(k20) of `κ`: exchanges

Eleven theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PS2, successor of hands PK
and PS, 2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_src.py`). Two data
`dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

The passenger `z` sits in the source `C'_R ⊙ (z ⊗ U)` of the first datum (`withSource`; `C'_R` its source `dR.coev`) and joins the box `M` from
the left. (k_j) is the j-th cell of `κ` (`kappaLower`), `kappaStep_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`) that cell
whiskered; `ksoPass_j`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute`) is the passenger isomorphism on the source word of the tail (k_j).

After (k8) the passenger isomorphism involves the letters up to the box only, and the cells (k9)–(k12), (k14)–(k20) act behind the box:
each passenger square `kso_sq_j` (`kso_sq₉`, …, `kso_sq₁₂`, `kso_sq₁₄`, …, `kso_sq₂₀`) — the passenger isomorphism, then the step at the
box `z ≫ M`, is the step at the source with the passenger, then the next passenger isomorphism — is the interchange law
(`whisker_exchange`).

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

set_option linter.unusedSimpArgs false

/-- **The passenger square of the step (k9)**, outer source: an exchange. -/
theorem kso_sq₉ :
    (ksoPass₉ dR dS z M N).hom ≫ (kappaStep₉ dR dS (z ≫ M) N).hom =
      (kappaStep₉ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₀ dR dS z M N).hom := by
  show (ksoPass₉ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₁₀ dR dS z M N).hom
  simp only [ksoPass₉, ksoPass₁₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ dR.ev))))) ≫ (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k10)**, outer source: an exchange. -/
theorem kso_sq₁₀ :
    (ksoPass₁₀ dR dS z M N).hom ≫ (kappaStep₁₀ dR dS (z ≫ M) N).hom =
      (kappaStep₁₀ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₁ dR dS z M N).hom := by
  show (ksoPass₁₀ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k10 dR dS N) ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k10 dR dS N) ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₁₁ dR dS z M N).hom
  simp only [ksoPass₁₀, ksoPass₁₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k11)**, outer source: an exchange. -/
theorem kso_sq₁₁ :
    (ksoPass₁₁ dR dS z M N).hom ≫ (kappaStep₁₁ dR dS (z ≫ M) N).hom =
      (kappaStep₁₁ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₂ dR dS z M N).hom := by
  show (ksoPass₁₁ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerRightIso (k11 dR dS N) (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerRightIso (k11 dR dS N) (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₁₂ dR dS z M N).hom
  simp only [ksoPass₁₁, ksoPass₁₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k12)**, outer source: an exchange. -/
theorem kso_sq₁₂ :
    (ksoPass₁₂ dR dS z M N).hom ≫ (kappaStep₁₂ dR dS (z ≫ M) N).hom =
      (kappaStep₁₂ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₃ dR dS z M N).hom := by
  show (ksoPass₁₂ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k12 dR dS N) ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k12 dR dS N) ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₁₃ dR dS z M N).hom
  simp only [ksoPass₁₂, ksoPass₁₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k14)**, outer source: an exchange. -/
theorem kso_sq₁₄ :
    (ksoPass₁₄ dR dS z M N).hom ≫ (kappaStep₁₄ dR dS (z ≫ M) N).hom =
      (kappaStep₁₄ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₅ dR dS z M N).hom := by
  show (ksoPass₁₄ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))).hom ≫
      (ksoPass₁₅ dR dS z M N).hom
  simp only [ksoPass₁₄, ksoPass₁₅, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((k14 dR dS).hom ▷ (dR.ev)))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((k14 dR dS).hom ▷ (dR.ev))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k15)**, outer source: an exchange. -/
theorem kso_sq₁₅ :
    (ksoPass₁₅ dR dS z M N).hom ≫ (kappaStep₁₅ dR dS (z ≫ M) N).hom =
      (kappaStep₁₅ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₆ dR dS z M N).hom := by
  show (ksoPass₁₅ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))).hom ≫
      (ksoPass₁₆ dR dS z M N).hom
  simp only [ksoPass₁₅, ksoPass₁₆, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k16)**, outer source: an exchange. -/
theorem kso_sq₁₆ :
    (ksoPass₁₆ dR dS z M N).hom ≫ (kappaStep₁₆ dR dS (z ≫ M) N).hom =
      (kappaStep₁₆ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₇ dR dS z M N).hom := by
  show (ksoPass₁₆ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerRightIso (k16 dR dS) ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerRightIso (k16 dR dS) ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev))).hom ≫
      (ksoPass₁₇ dR dS z M N).hom
  simp only [ksoPass₁₆, ksoPass₁₇, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k17)**, outer source: an exchange. -/
theorem kso_sq₁₇ :
    (ksoPass₁₇ dR dS z M N).hom ≫ (kappaStep₁₇ dR dS (z ≫ M) N).hom =
      (kappaStep₁₇ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₈ dR dS z M N).hom := by
  show (ksoPass₁₇ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev))).hom ≫
      (ksoPass₁₈ dR dS z M N).hom
  simp only [ksoPass₁₇, ksoPass₁₈, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (((rightTwoUnitor dR.dual R).symm).hom ▷ (dR.ev))))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (((rightTwoUnitor dR.dual R).symm).hom ▷ (dR.ev)))))))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k18)**, outer source: an exchange. -/
theorem kso_sq₁₈ :
    (ksoPass₁₈ dR dS z M N).hom ≫ (kappaStep₁₈ dR dS (z ≫ M) N).hom =
      (kappaStep₁₈ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₉ dR dS z M N).hom := by
  show (ksoPass₁₈ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))).hom ≫
      (ksoPass₁₉ dR dS z M N).hom
  simp only [ksoPass₁₈, ksoPass₁₉, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((k18 dR).hom)))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((k18 dR).hom))))))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k19)**, outer source: an exchange. -/
theorem kso_sq₁₉ :
    (ksoPass₁₉ dR dS z M N).hom ≫ (kappaStep₁₉ dR dS (z ≫ M) N).hom =
      (kappaStep₁₉ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₂₀ dR dS z M N).hom := by
  show (ksoPass₁₉ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)))).hom ≫
      (ksoPass₂₀ dR dS z M N).hom
  simp only [ksoPass₁₉, ksoPass₂₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ (runit (unitObj B))))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ (runit (unitObj B)))))))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k20)**, outer source: an exchange. -/
theorem kso_sq₂₀ :
    (ksoPass₂₀ dR dS z M N).hom ≫ (kappaStep₂₀ dR dS (z ≫ M) N).hom =
      (kappaStep₂₀ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₂₁ dR dS z M N).hom := by
  show (ksoPass₂₀ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm)))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm)))))))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫
      (ksoPass₂₁ dR dS z M N).hom
  simp only [ksoPass₂₀, ksoPass₂₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _ ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ dS.ev) ◁ ((unitorsAgreeIso.symm).hom)))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ dS.ev) ◁ ((unitorsAgreeIso.symm).hom))))))) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.ShadowEvents
