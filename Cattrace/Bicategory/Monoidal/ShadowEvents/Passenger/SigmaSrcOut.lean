import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaSrcCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The swap `σ` with the passenger in the source of the FIRST datum: `SigmaPassSrcOutIn`, proved

Three theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PS2, successor
of hands PK and PS, 2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_sigma_src.py`). Two
data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

`sigmaPassSrcOutIn : SigmaPassSrcOutIn dR dS M N z`, the proposition stated in
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame`:
`sigmaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N ≪≫ neckPassSrcIn dS dR z N M =
  neckPassSrcOut dR dS z M N ≪≫ sigmaLower dR dS (z ≫ M) N`.
In words: the swap `σ` of the two data (`sigmaLower`) carries one necklace passenger isomorphism to the other. The passenger `z` sits in
the source of the FIRST datum (`withSource`) and joins the box `M`.

The four cells of `σ`, each against the passenger:
* (s1) inserts `b_{I,I}` after `L•_I` and moves it past the pair of sources; at the composite source the mover is the pasting of the
  mover at the sources and of the crossing of the passenger letter, the tensorators of the source factor exchanged: `sgso_s1_pass`,
  by `Passenger.leftRoute_insert` at `braidNat_inv_compTensorRightId`; then `Passenger.passHead_cell`;
* (s2), `b⁻¹` at the pair of boxes, the passenger letter first: the cell absorbs the route letter `b` and exchanges the merges:
  `sgso_s2_comp` (`b⁻¹` at the composite box `z ≫ M`: `braidNat_inv_tensorIdComp_first`), then `Passenger.passHead_absorb_assoc`;
* (s3), the cyclic-shift braid `Θ` (`cyclicShiftBraid`), and (s4) act after the box: two exchanges.

The two generic facts `braidNat_inv_compTensorRightId`, `braidNat_inv_tensorIdComp_first` are in
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaSrcCells`;
`Passenger.passHead_cell` is in `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror`,
`Passenger.leftRoute_insert` and `Passenger.passHead_absorb_assoc` in
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross`. The only syllepsis is `Θ`'s own component, the same on both sides.

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

variable (z : R ⟶ R)

/-- **(s1) with the passenger**: the passenger out of the source factor, then (s1), is (s1) at the composite source, then the passenger
out of the swapped source factor and through the braiding. -/
theorem sgso_s1_pass :
    (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))).hom ≫ (s1 dR dS).hom ▷ (𝟙 (S ⊗ dS.dual) ⊗ₘ (z ⊗ₘ 𝟙 dR.dual)) =
      (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ≫ (Passenger.leftRouteThrough (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual)))).hom :=
  Passenger.leftRoute_insert (lunitInv (unitObj B)) braidUnitLunitInvIso (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) (braidNat dR.coev dS.coev) (braidNat (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) dS.coev) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual)))
    (braidNat_inv_compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))

variable (M : R ⟶ S) (N : S ⟶ R)

/-- **(s2) at the box with its passenger**: `b⁻¹` at the composite box is the pasting of `b⁻¹` at the passenger letter and at the boxes,
the merges exchanged. -/
theorem sgso_s2_comp :
    (s2 dR dS (z ≫ M) N).hom =
      (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ◁ (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))).inv ≫ (α_ _ _ _).inv ≫ (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual))).inv ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (α_ _ _ _).hom ≫
        ((z ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (S ⊗ dS.dual)) ◁ (s2 dR dS M N).hom ≫ (α_ _ _ _).inv ≫ (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))).hom ▷ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) :=
  braidNat_inv_tensorIdComp_first (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual)

set_option linter.unusedSimpArgs false

/-- **`σ` carries one necklace source passenger iso to the other** (`SigmaPassSrcOutIn` of the source frame). -/
theorem sigmaPassSrcOutIn : SigmaPassSrcOutIn dR dS M N z := by
  unfold SigmaPassSrcOutIn
  apply Iso.ext
  have h₁ : (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ≫ (s1 dR dS).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) =
      (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRouteThrough (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual))))).hom :=
    Passenger.passHead_cell ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) _ _ _ _ (sgso_s1_pass dR dS z)
  have h₂ : (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.passCrossL (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom ≫ (α_ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ◁ (s2 dR dS (z ≫ M) N).hom =
      (α_ (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) ◁ (s2 dR dS M N).hom ≫ (α_ (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (braid (S ⊗ dR.dual) (R ⊗ dS.dual))).inv ≫ (Passenger.passHead ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ≫ (α_ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) (((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (braid (S ⊗ dR.dual) (R ⊗ dS.dual))).hom :=
    Passenger.passHead_absorb_assoc (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (s2 dR dS M N) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual))) (s2 dR dS (z ≫ M) N) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual))))
      (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))) (sgso_s2_comp dR dS z M N)
  show (Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
      whiskerRightIso (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) (whiskerRightIso (s2 dR dS M N) (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerRightIso (cyclicShiftBraid R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (s4 dR dS)))) ≪⊗≫
      Iso.refl (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))).hom ≫ (neckPassSrcIn dS dR z N M).hom =
    (neckPassSrcOut dR dS z M N).hom ≫ (sigmaLower dR dS (z ≫ M) N).hom
  simp only [neckPassSrcIn, neckPassSrcOut, sigmaLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  symm
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ≫ (s1 dR dS).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual))) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS (z ≫ M) N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.leftRouteThrough, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRouteThrough (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual))))).hom) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS (z ≫ M) N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        rw [h₁]
    _ = 𝟙 _ ⊗≫ (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ ((Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.passCrossL (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) (braidNat (z ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom ≫ (α_ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ◁ (s2 dR dS (z ≫ M) N).hom) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.leftRouteThrough, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ ((α_ (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) (braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) ◁ (s2 dR dS M N).hom ≫ (α_ (lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (braid (S ⊗ dR.dual) (R ⊗ dS.dual))).inv ≫ (Passenger.passHead ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ≫ (α_ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) (((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (braid (S ⊗ dR.dual) (R ⊗ dS.dual))).hom) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        rw [h₂]
    _ = 𝟙 _ ⊗≫ (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ ((Passenger.passHead ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ ((lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫ (((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.leftRouteThrough, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ (((lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ (Passenger.passHead ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ ((cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ lunitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ ((Passenger.passHead ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ (cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ ((lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫ (((z ≫ M) ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom)) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.leftRouteThrough, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ lunitInv (unitObj B) ◁ (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ lunitInv (unitObj B) ◁ (((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ (((lunitInv (unitObj B) ≫ ((dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (s4 dR dS).hom) ≫ (Passenger.passHead ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (tensorIdCompRight (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z M dR.dual) (Iso.refl (N ⊗ₘ 𝟙 dS.dual)))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorRightId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ (cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.leftRouteThrough, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.ShadowEvents
