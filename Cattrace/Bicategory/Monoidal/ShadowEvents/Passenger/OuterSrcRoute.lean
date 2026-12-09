import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SrcCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The OUTER source passenger on the source words of the tails of `κ`

Twenty-two cells and five theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PS2,
successor of hands PK and PS, 2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_src.py`). Two
data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

The passenger `z` sits in the source `C'_R ⊙ (z ⊗ U)` of the first datum (`withSource`; `C'_R` its source `dR.coev`) and joins the box `M` from
the left. (k1)–(k20) are the twenty cells of `κ` (`kappaLower`); the tail (k_j) is the composite of the cells from (k_j) on (`kappaTail_j`).

* `ksoPass_j dR dS z M N` (j = 5, …, 21) is the passenger isomorphism on the source word of the tail (k_j), and for j = 21 on the
  necklace: `Passenger.passHead` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror`) of the box letter, its merge and the LEFT ROUTE
  of the letters in front
  of the box — `Passenger.passCrossL` (same module) from the identity of the source, or from `Passenger.leftRoute`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross`) once the source has been tensored —, whiskered by the rest of the word
  and re-bracketed.
  `ksoPassG_j` (j = 1, …, 5) is the same on the source words of the tails (k1)–(k5) with the source a letter `c'` that gives the
  passenger up by a given isomorphism.
* The two cells of `κ` that need the datum: `kso_k1_comp` — the split (k1) at the box with its passenger: the passenger merged with
  the whole box, re-bracketed and split by (k1) at `z ⊙ M` (`tensorRightComp_head_assoc`,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SrcCells`; `kpoSplitT`,
  `k1_eq_kpoSplitT` of `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterHeadCells`); `kso_k6_nat` — (k6) is natural for the passenger: the cube `k8Gen_cube`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes`).
* The ends: `ksoPassG₁_eq_frame` — `ksoPassG₁` at the source `C'_R ⊙ (z ⊗ U)` is the left end of the proposition `KappaPassOuterSrc`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame`), `shPassSrc z X ; sh_R(a⁻¹)` (`shPassSrc`:
  `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`); `ksoPassG₅_eq` — `ksoPassG₅` at
  that source is `ksoPass₅`; `ksoPass₂₁_eq_neck` — `ksoPass₂₁` is the necklace passenger isomorphism `neckPassSrcOut` of the source
  frame.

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

/-- **(k1) at the box with its passenger**: the passenger merged with the whole box, re-bracketed, and split by (k1) at `z ⊙ M`, is
(k1) at `M` followed by the merge of the passenger with the first letter. -/
theorem kso_k1_comp :
    (tensorRightComp z (M ≫ (dS.T ≫ N)) dR.dual ≪≫ (tensorFun B).map₂Iso (Iso.prod (α_ z M (dS.T ≫ N)).symm (Iso.refl (𝟙 dR.dual)))).hom ≫ (k1 dR dS (z ≫ M) N).hom =
      (z ⊗ₘ 𝟙 dR.dual) ◁ (k1 dR dS M N).hom ≫ (α_ _ _ _).inv ≫ (tensorRightComp z M dR.dual).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) := by
  have hp := tensorRightComp_head_assoc z M (dS.T ≫ N) dR.dual
  rw [k1_eq_kpoSplitT, k1_eq_kpoSplitT]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, Category.comp_id]
  calc _ = ((tensorRightComp z (M ≫ (dS.T ≫ N)) dR.dual).hom ≫ (tensorFun B).map₂ ((α_ z M (dS.T ≫ N)).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
            (tensorRightComp (z ≫ M) (dS.T ≫ N) dR.dual).inv) ⊗≫ ((z ≫ M) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp dS.T N dR.dual).inv ≫ (kpoSplitT dR dS).hom ▷ (N ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (z ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp M (dS.T ≫ N) dR.dual).inv ⊗≫
          ((tensorRightComp z M dR.dual).hom ▷ ((dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ M) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp dS.T N dR.dual).inv ≫ (kpoSplitT dR dS).hom ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ 𝟙 _ := by
        rw [hp]
        bicategory
    _ = 𝟙 _ ⊗≫ (z ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp M (dS.T ≫ N) dR.dual).inv ⊗≫
          (((z ⊗ₘ 𝟙 dR.dual) ≫ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((tensorRightComp dS.T N dR.dual).inv ≫ (kpoSplitT dR dS).hom ▷ (N ⊗ₘ 𝟙 dR.dual)) ≫ (tensorRightComp z M dR.dual).hom ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **(k6) is natural for the passenger**: the passenger crosses `a•_{I,R,R'} ⊙ ((C'_S ⊗ U_R) ⊗ U)`, then (k6), is (k6), then the
passenger crosses `(C'_S ⊗ U_{R⊗R'}) ⊙ a•_{S⊗S',R,R'}`. The landed cube `k8Gen_cube` at `u = C'_S`, `s = z`. -/
theorem kso_k6_nat :
    (Passenger.crossPaste (k8Gen (unitObj B) z dR.dual).symm (k3Gen dS.coev z dR.dual)).hom ≫ (k6 dR dS).hom ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ z) ⊗ₘ 𝟙 dR.dual) =
      (𝟙 (unitObj B) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) ◁ (k6 dR dS).hom ≫ (Passenger.crossPaste (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (k8Gen (S ⊗ dS.dual) z dR.dual).symm).hom :=
  Passenger.crossNat_of_cube (k6 dR dS) (k8Gen (unitObj B) z dR.dual).symm (k3Gen dS.coev z dR.dual) (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (k8Gen_cube dS.coev z dR.dual)

/-- The passenger iso of the outer source on the source word of the tail (k1), the source a letter `c'` that gives the
passenger letter up by `χ₀`. -/
def ksoPassG₁ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    c' ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      dR.coev ≫ ((((z ≫ M) ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Iso.refl (c' ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (tensorRightComp z (M ≫ (dS.T ≫ N)) dR.dual ≪≫ (tensorFun B).map₂Iso (Iso.prod (α_ z M (dS.T ≫ N)).symm (Iso.refl (𝟙 dR.dual)))) χ₀)
      ((braid R dR.dual) ≫ ((dR.ev))) ≪⊗≫
    Iso.refl (dR.coev ≫ ((((z ≫ M) ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))

/-- The passenger iso of the outer source on the source word of the tail (k2), the source a letter `c'` that gives the
passenger letter up by `χ₀`. -/
def ksoPassG₂ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    c' ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      dR.coev ≫ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (c' ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual) χ₀)
      ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))))) ≪⊗≫
    Iso.refl (dR.coev ≫ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k3), the source a letter `c'` that gives the
passenger letter up by `χ₀`. -/
def ksoPassG₃ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (unitObj B) z M dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀))
      (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k4), the source a letter `c'` that gives the
passenger letter up by `χ₀`. -/
def ksoPassG₄ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    c' ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (c' ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀)))
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k5), the source a letter `c'` that gives the
passenger letter up by `χ₀`. -/
def ksoPassG₅ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    (c' ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Iso.refl ((c' ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.passCrossL (lunitInv (R ⊗ dR.dual)) (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm χ₀))))
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))

/-- The passenger iso of the outer source on the source word of the tail (k5). -/
def ksoPass₅ :
    ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Iso.refl (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.passCrossL (lunitInv (R ⊗ dR.dual)) (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))))))
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))

/-- The passenger iso of the outer source on the source word of the tail (k6). -/
def ksoPass₆ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))))
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k7). -/
def ksoPass₇ :
    lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.passCrossL (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))))
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k8). -/
def ksoPass₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))))
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k9). -/
def ksoPass₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (S ⊗ dS.dual) S dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)))

/-- The passenger iso of the outer source on the source word of the tail (k10). -/
def ksoPass₁₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (S ⊗ dS.dual) S dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k11). -/
def ksoPass₁₁ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (S ⊗ dS.dual) S dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k12). -/
def ksoPass₁₂ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (S ⊗ dS.dual) S dR.dual) ≫ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k13). -/
def ksoPass₁₃ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerRightIso (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the outer source on the source word of the tail (k14). -/
def ksoPass₁₄ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev))

/-- The passenger iso of the outer source on the source word of the tail (k15). -/
def ksoPass₁₅ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))

/-- The passenger iso of the outer source on the source word of the tail (k16). -/
def ksoPass₁₆ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((assoc dR.dual R (dS.dual ⊗ S)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ ((dR.ev)))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))

/-- The passenger iso of the outer source on the source word of the tail (k17). -/
def ksoPass₁₇ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((rightTwoUnitorTgt dR.dual R) ≫ ((dR.ev))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev))

/-- The passenger iso of the outer source on the source word of the tail (k18). -/
def ksoPass₁₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((runit (dR.dual ⊗ R)) ≫ ((dR.ev))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev))

/-- The passenger iso of the outer source on the source word of the tail (k19). -/
def ksoPass₁₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ ((runit (unitObj B)))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))

/-- The passenger iso of the outer source on the source word of the tail (k20). -/
def ksoPass₂₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ ((runit (unitObj B))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)))

/-- The passenger iso of the outer source on the necklace. -/
def ksoPass₂₁ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))
      ((cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ ((lunit (unitObj B))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))

/-- `ksoPassG₁` at the source `C'_R ⊙ (z ⊗ U)` is the left end of `KappaPassOuterSrc`: `shPassSrc z X ; sh_R(a⁻¹)`. -/
theorem ksoPassG₁_eq_frame :
    ksoPassG₁ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) =
      dR.shPassSrc z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ z M (dS.T ≫ N)).symm := by
  apply Iso.ext
  simp only [ksoPassG₁, shPassSrc, shMapIso, Passenger.passHead, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  bicategory

/-- `ksoPassG₅` at the source `C'_R ⊙ (z ⊗ U)` is `ksoPass₅` (the same cells; the two re-bracketings agree by coherence). -/
theorem ksoPassG₅_eq : ksoPassG₅ dR dS z M N (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) = ksoPass₅ dR dS z M N := by
  apply Iso.ext
  simp only [ksoPassG₅, ksoPass₅, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  bicategory

/-- `ksoPass₂₁` is the necklace passenger iso `neckPassSrcOut` of the source frame. -/
theorem ksoPass₂₁_eq_neck : ksoPass₂₁ dR dS z M N = neckPassSrcOut dR dS z M N := by
  apply Iso.ext
  simp only [ksoPass₂₁, neckPassSrcOut, Passenger.passHead, Passenger.leftRoute, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  bicategory

end Cattrace.ShadowEvents
