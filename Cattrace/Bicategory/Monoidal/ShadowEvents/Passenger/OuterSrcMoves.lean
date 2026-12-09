import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SrcCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp

/-!
# The OUTER source passenger through the steps (k1)–(k8), (k13) of `κ`

Nine theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (proved by SHEAF G4 hand PS2, successor of hands PK
and PS, 2026-12-02; the text is generated, by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_outer_src.py`). Two data
`dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

The passenger `z` sits in the source `C'_R ⊙ (z ⊗ U)` of the first datum (`withSource`; `C'_R` its source `dR.coev`) and joins the box `M` from
the left. (k_j) is the j-th cell of `κ` (`kappaLower`), `kappaStep_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`) that cell
whiskered; `ksoPassG_j`,
`ksoPass_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute`) are the passenger isomorphisms on the source words of the tails.

The passenger squares `kso_sq_j` (`kso_sq₁`, …, `kso_sq₈`, `kso_sq₁₃`): the passenger isomorphism in front of the step, then the step at
the box `z ≫ M`, is the step at the source with the passenger, then the next passenger isomorphism. Each is one abstract square of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross` at a lemma about the cell, whiskered by the rest of the word:
(k1) `Passenger.passHead_split` at `kso_k1_comp`; (k2), (k3) `Passenger.passHead_move_assoc` at `k2Gen_comp_pass`, `k3Gen_comp_pass`;
(k4) `Passenger.passCrossL_cell` at `lunitInvTensor_crossNat`; (k5) `Passenger.leftRoute_natComp` at `lunitInvNat_comp_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`); (k6) `Passenger.passCrossL_cell` at `kso_k6_nat`; (k7)
`Passenger.leftRoute_merge` at
`unitBlockMerge_comp_right_interchange` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight`); (k8) `Passenger.passHead_absorb_assoc`
at `k8Gen_comp_pass`; (k13) `Passenger.passHead_merge` at `unitBlockMerge_pass_merge`. The lemmas `k2Gen_comp_pass`,
`k3Gen_comp_pass`, `k8Gen_comp_pass`, `lunitInvTensor_crossNat`, `unitBlockMerge_pass_merge` are in `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SrcCells`;
`kso_k1_comp`, `kso_k6_nat` in `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcRoute`.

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

/-- **The passenger square of the step (k1)**, outer source, the source a letter `c'` with `χ₀`: `Passenger.passHead_split` at `kso_k1_comp`. -/
theorem kso_sq₁ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    (ksoPassG₁ dR dS z M N c' χ₀).hom ≫ (kappaStep₁ dR dS (z ≫ M) N).hom =
      (kappaStep₁ (dR.withSource c') dS M N).hom ≫ (ksoPassG₂ dR dS z M N c' χ₀).hom := by
  have h : (Passenger.passHead ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (tensorRightComp z (M ≫ (dS.T ≫ N)) dR.dual ≪≫ (tensorFun B).map₂Iso (Iso.prod (α_ z M (dS.T ≫ N)).symm (Iso.refl (𝟙 dR.dual)))) χ₀).hom ≫ dR.coev ◁ (k1 dR dS (z ≫ M) N).hom =
      c' ◁ (k1 dR dS M N).hom ≫ (α_ (c') (M ⊗ₘ 𝟙 dR.dual) ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ≫ (Passenger.passHead (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual) χ₀).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (α_ (dR.coev) ((z ≫ M) ⊗ₘ 𝟙 dR.dual) ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).hom :=
    Passenger.passHead_split ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) (k1 dR dS M N) (k1 dR dS (z ≫ M) N) (tensorRightComp z (M ≫ (dS.T ≫ N)) dR.dual ≪≫ (tensorFun B).map₂Iso (Iso.prod (α_ z M (dS.T ≫ N)).symm (Iso.refl (𝟙 dR.dual)))) (tensorRightComp z M dR.dual)
      χ₀ (kso_k1_comp dR dS z M N)
  show (ksoPassG₁ dR dS z M N c' χ₀).hom ≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS (z ≫ M) N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫ Iso.refl (dR.coev ≫ ((((z ≫ M) ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso c' (whiskerRightIso (k1 dR dS M N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫ Iso.refl (c' ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPassG₂ dR dS z M N c' χ₀).hom
  simp only [ksoPassG₁, ksoPassG₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (tensorRightComp z (M ≫ (dS.T ≫ N)) dR.dual ≪≫ (tensorFun B).map₂Iso (Iso.prod (α_ z M (dS.T ≫ N)).symm (Iso.refl (𝟙 dR.dual)))) χ₀).hom ≫ dR.coev ◁ (k1 dR dS (z ≫ M) N).hom) ▷ ((braid R dR.dual) ≫ ((dR.ev))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (c' ◁ (k1 dR dS M N).hom ≫ (α_ (c') (M ⊗ₘ 𝟙 dR.dual) ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ≫ (Passenger.passHead (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual) χ₀).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (α_ (dR.coev) ((z ≫ M) ⊗ₘ 𝟙 dR.dual) ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).hom) ▷ ((braid R dR.dual) ≫ ((dR.ev))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k2)**, outer source, the source a letter `c'` with `χ₀`: `Passenger.passHead_move_assoc` at `k2Gen_comp_pass`. -/
theorem kso_sq₂ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    (ksoPassG₂ dR dS z M N c' χ₀).hom ≫ (kappaStep₂ dR dS (z ≫ M) N).hom =
      (kappaStep₂ (dR.withSource c') dS M N).hom ≫ (ksoPassG₃ dR dS z M N c' χ₀).hom := by
  have h : (Passenger.passHead (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual) χ₀).hom ▷ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (α_ (dR.coev) ((z ≫ M) ⊗ₘ 𝟙 dR.dual) (lunitInv S ⊗ₘ 𝟙 dR.dual)).hom ≫ dR.coev ◁ (k2 dR (z ≫ M)).hom ≫ (α_ (dR.coev) (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)).inv =
      (α_ (c') (M ⊗ₘ 𝟙 dR.dual) (lunitInv S ⊗ₘ 𝟙 dR.dual)).hom ≫ c' ◁ (k2 dR M).hom ≫ (α_ (c') (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)).inv ≫ (Passenger.passHead ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (unitObj B) z M dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀)).hom :=
    Passenger.passHead_move_assoc (M ⊗ₘ 𝟙 dR.dual) (lunitInv S ⊗ₘ 𝟙 dR.dual) (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k2 dR M) (k2Gen dR.dual z) (k2 dR (z ≫ M)) (tensorRightComp z M dR.dual) (passMerge₃ (unitObj B) z M dR.dual)
      χ₀ (k2Gen_comp_pass dR.dual z M)
  show (ksoPassG₂ dR dS z M N c' χ₀).hom ≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2 dR (z ≫ M)) (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso c' (whiskerRightIso (k2 dR M) (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl (c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPassG₃ dR dS z M N c' χ₀).hom
  simp only [ksoPassG₂, ksoPassG₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual) χ₀).hom ▷ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (α_ (dR.coev) ((z ≫ M) ⊗ₘ 𝟙 dR.dual) (lunitInv S ⊗ₘ 𝟙 dR.dual)).hom ≫ dR.coev ◁ (k2 dR (z ≫ M)).hom ≫ (α_ (dR.coev) (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)).inv) ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ (c') (M ⊗ₘ 𝟙 dR.dual) (lunitInv S ⊗ₘ 𝟙 dR.dual)).hom ≫ c' ◁ (k2 dR M).hom ≫ (α_ (c') (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)).inv ≫ (Passenger.passHead ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (unitObj B) z M dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀)).hom) ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k3)**, outer source, the source a letter `c'` with `χ₀`: `Passenger.passHead_move_assoc` at `k3Gen_comp_pass`. -/
theorem kso_sq₃ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    (ksoPassG₃ dR dS z M N c' χ₀).hom ≫ (kappaStep₃ dR dS (z ≫ M) N).hom =
      (kappaStep₃ (dR.withSource c') dS M N).hom ≫ (ksoPassG₄ dR dS z M N c' χ₀).hom := by
  have h : (Passenger.passHead ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (unitObj B) z M dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀)).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ ((dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual)) ◁ (k3 dR dS (z ≫ M)).hom ≫ (α_ ((dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)).inv =
      (α_ ((c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual)) ◁ (k3 dR dS M).hom ≫ (α_ ((c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)).inv ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀))).hom :=
    Passenger.passHead_move_assoc ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k3 dR dS M) (k3Gen dS.coev z dR.dual) (k3 dR dS (z ≫ M)) (passMerge₃ (unitObj B) z M dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual)
      (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀) (k3Gen_comp_pass dS.coev z M dR.dual)
  show (ksoPassG₃ dR dS z M N c' χ₀).hom ≫
      (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS (z ≫ M)) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso c' (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (c' ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPassG₄ dR dS z M N c' χ₀).hom
  simp only [ksoPassG₃, ksoPassG₄, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (unitObj B) z M dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀)).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ ((dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((𝟙 (unitObj B) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual)) ◁ (k3 dR dS (z ≫ M)).hom ≫ (α_ ((dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)).inv) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ ((c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual)) ◁ (k3 dR dS M).hom ≫ (α_ ((c' ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual))) ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)).inv ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀))).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k4)**, outer source, the source a letter `c'` with `χ₀`: `Passenger.passCrossL_cell` at `lunitInvTensor_crossNat` (the landed `lunitInvTensor_natural_left`). -/
theorem kso_sq₄ (c' : unitObj B ⟶ R ⊗ dR.dual) (χ₀ : c' ≅ dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)) :
    (ksoPassG₄ dR dS z M N c' χ₀).hom ≫ (kappaStep₄ dR dS (z ≫ M) N).hom =
      (kappaStep₄ (dR.withSource c') dS M N).hom ≫ (ksoPassG₅ dR dS z M N c' χ₀).hom := by
  have h : (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀))).hom ≫ ((dR.coev ◁ (lunitInvTensor R dR.dual).hom) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) =
      ((c' ◁ (lunitInvTensor R dR.dual).hom) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL ((lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual)) (Passenger.crossPaste (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (k8Gen (unitObj B) z dR.dual).symm) χ₀))).hom :=
    Passenger.passHead_cell ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) _ _ _ _ (Passenger.passCrossL_whisker ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) _ _ _ _
      (Passenger.passCrossL_cell (lunitInvTensor R dR.dual) (k2Gen dR.dual z) (Passenger.crossPaste (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (k8Gen (unitObj B) z dR.dual).symm) (lunitInvTensor_crossNat z dR.dual) χ₀))
  show (ksoPassG₄ dR dS z M N c' χ₀).hom ≫
      (whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))).hom =
    (whiskerLeftIso c' (whiskerRightIso (lunitInvTensor R dR.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl ((c' ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))).hom ≫
      (ksoPassG₅ dR dS z M N c' χ₀).hom
  simp only [ksoPassG₄, ksoPassG₅, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (lunitInv R ⊗ₘ 𝟙 dR.dual) (k2Gen dR.dual z) χ₀))).hom ≫ ((dR.coev ◁ (lunitInvTensor R dR.dual).hom) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (((c' ◁ (lunitInvTensor R dR.dual).hom) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL ((lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual)) (Passenger.crossPaste (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (k8Gen (unitObj B) z dR.dual).symm) χ₀))).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k5)**, outer source: `Passenger.leftRoute_natComp` at `lunitInvNat_comp_hom`. -/
theorem kso_sq₅ :
    (ksoPass₅ dR dS z M N).hom ≫ (kappaStep₅ dR dS (z ≫ M) N).hom =
      (kappaStep₅ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₆ dR dS z M N).hom := by
  have h : (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.passCrossL (lunitInv (R ⊗ dR.dual)) (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))))).hom ≫ (((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual)) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) =
      (((DualPair.lunitInvNat (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).symm.hom ▷ (assocInv (unitObj B) R dR.dual)) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual)))))).hom :=
    Passenger.passHead_cell ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) _ _ _ _ (Passenger.passCrossL_whisker ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) _ _ _ _
      (Passenger.passCrossL_whisker (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm _ _ _ _ (Passenger.leftRoute_natComp (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (lunitInv (unitObj B)) (k5 dR) (DualPair.lunitInvNat (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).symm (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))
        (lunitInvNat_comp_hom dR.coev (z ⊗ₘ 𝟙 dR.dual)))))
  show (ksoPass₅ dR dS z M N).hom ≫
      (whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerRightIso ((DualPair.lunitInvNat (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).symm) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₆ dR dS z M N).hom
  simp only [ksoPass₅, ksoPass₆, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.passCrossL (lunitInv (R ⊗ dR.dual)) (DualPair.lunitInvNat (z ⊗ₘ 𝟙 dR.dual)).symm (Iso.refl (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))))).hom ≫ (((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual)) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((((DualPair.lunitInvNat (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).symm.hom ▷ (assocInv (unitObj B) R dR.dual)) ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (k3Gen dS.coev z dR.dual) (Passenger.passCrossL (assocInv (unitObj B) R dR.dual) (k8Gen (unitObj B) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual)))))).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k6)**, outer source: `Passenger.passCrossL_cell` at `kso_k6_nat` (the landed cube `k8Gen_cube`). -/
theorem kso_sq₆ :
    (ksoPass₆ dR dS z M N).hom ≫ (kappaStep₆ dR dS (z ≫ M) N).hom =
      (kappaStep₆ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₇ dR dS z M N).hom := by
  have h : (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((assocInv (unitObj B) R dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) (Passenger.crossPaste (k8Gen (unitObj B) z dR.dual).symm (k3Gen dS.coev z dR.dual)) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom ≫ ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) =
      ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))) ◁ (k6 dR dS).hom) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (S ⊗ dS.dual) R dR.dual)) (Passenger.crossPaste (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (k8Gen (S ⊗ dS.dual) z dR.dual).symm) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom :=
    Passenger.passHead_cell ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) _ _ _ _
      (Passenger.passCrossL_cell (k6 dR dS) (Passenger.crossPaste (k8Gen (unitObj B) z dR.dual).symm (k3Gen dS.coev z dR.dual)) (Passenger.crossPaste (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (k8Gen (S ⊗ dS.dual) z dR.dual).symm) (kso_k6_nat dR dS z) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))
  show (ksoPass₆ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₇ dR dS z M N).hom
  simp only [ksoPass₆, ksoPass₇, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((assocInv (unitObj B) R dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) (Passenger.crossPaste (k8Gen (unitObj B) z dR.dual).symm (k3Gen dS.coev z dR.dual)) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom ≫ ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))) ◁ (k6 dR dS).hom) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (S ⊗ dS.dual) R dR.dual)) (Passenger.crossPaste (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (k8Gen (S ⊗ dS.dual) z dR.dual).symm) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k7)**, outer source: `Passenger.leftRoute_merge` at the landed `unitBlockMerge_comp_right_interchange`. -/
theorem kso_sq₇ :
    (ksoPass₇ dR dS z M N).hom ≫ (kappaStep₇ dR dS (z ≫ M) N).hom =
      (kappaStep₇ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₈ dR dS z M N).hom := by
  have h : (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.passCrossL (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual)))))).hom ≫ ((((α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ dR.coev) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))).hom ≫ lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom) ▷ (assocInv (S ⊗ dS.dual) R dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) =
      ((((α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))).hom ≫ lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).hom) ▷ (assocInv (S ⊗ dS.dual) R dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom :=
    Passenger.passHead_cell ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) _ _ _ _ (Passenger.passCrossL_whisker (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm _ _ _ _
      (Passenger.leftRoute_merge (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual)) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (unitBlockMerge dS.coev dR.coev) (unitBlockMerge dS.coev (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))
        (unitBlockMerge_comp_right_interchange dR.coev (z ⊗ₘ 𝟙 dR.dual) dS.coev)))
  show (ksoPass₇ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫
      (ksoPass₈ dR dS z M N).hom
  simp only [ksoPass₇, ksoPass₈, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.passCrossL (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (blockInterchange dS.coev (z ⊗ₘ 𝟙 dR.dual)) (Passenger.leftRoute (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) dR.coev (z ⊗ₘ 𝟙 dR.dual)))))).hom ≫ ((((α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ dR.coev) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))).hom ≫ lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom) ▷ (assocInv (S ⊗ dS.dual) R dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual))) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (((((α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))).hom ≫ lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).hom) ▷ (assocInv (S ⊗ dS.dual) R dR.dual)) ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k8)**, outer source: `Passenger.passHead_absorb_assoc` at `k8Gen_comp_pass`. -/
theorem kso_sq₈ :
    (ksoPass₈ dR dS z M N).hom ≫ (kappaStep₈ dR dS (z ≫ M) N).hom =
      (kappaStep₈ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₉ dR dS z M N).hom := by
  have h : (Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) (assocInv (S ⊗ dS.dual) R dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ◁ (k8 dR dS (z ≫ M)).hom =
      (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))) (assocInv (S ⊗ dS.dual) R dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))) ◁ (k8 dR dS M).hom ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))) (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (S ⊗ dS.dual) S dR.dual)).inv ≫ (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ (assocInv (S ⊗ dS.dual) S dR.dual) ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (assocInv (S ⊗ dS.dual) S dR.dual)).hom :=
    Passenger.passHead_absorb_assoc (assocInv (S ⊗ dS.dual) R dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (S ⊗ dS.dual) S dR.dual) (k8 dR dS M) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (k8 dR dS (z ≫ M)) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (passMerge₉ (S ⊗ dS.dual) z M dR.dual)
      (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))) (k8Gen_comp_pass (S ⊗ dS.dual) z M dR.dual)
  show (ksoPass₈ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dS (z ≫ M)) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)))).hom ≫
      (ksoPass₉ dR dS z M N).hom
  simp only [ksoPass₈, ksoPass₉, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (passMerge₃ (S ⊗ dS.dual) z M dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k8Gen (S ⊗ dS.dual) z dR.dual).symm (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual))))).hom ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) (assocInv (S ⊗ dS.dual) R dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (z ≫ M)) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ◁ (k8 dR dS (z ≫ M)).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))) (assocInv (S ⊗ dS.dual) R dR.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))) ◁ (k8 dR dS M).hom ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))) (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (S ⊗ dS.dual) S dR.dual)).inv ≫ (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ (assocInv (S ⊗ dS.dual) S dR.dual) ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (assocInv (S ⊗ dS.dual) S dR.dual)).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- **The passenger square of the step (k13)**, outer source: `Passenger.passHead_merge` at `unitBlockMerge_pass_merge`. -/
theorem kso_sq₁₃ :
    (ksoPass₁₃ dR dS z M N).hom ≫ (kappaStep₁₃ dR dS (z ≫ M) N).hom =
      (kappaStep₁₃ (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N).hom ≫ (ksoPass₁₄ dR dS z M N).hom := by
  have h : (Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) ((z ≫ M) ⊗ₘ 𝟙 dR.dual)).hom =
      (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))) (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom :=
    Passenger.passHead_merge (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))
      (unitBlockMerge_pass_merge (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) (tensorRightComp z M dR.dual))
  show (ksoPass₁₃ dR dS z M N).hom ≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev))).hom =
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev))).hom ≫
      (ksoPass₁₄ dR dS z M N).hom
  simp only [ksoPass₁₃, ksoPass₁₄, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((Passenger.passHead (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (passMerge₉ (S ⊗ dS.dual) z M dR.dual) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom ▷ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) (𝟙 (S ⊗ dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) ((z ≫ M) ⊗ₘ 𝟙 dR.dual)).hom) ▷ ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))))) (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))).hom ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual)))) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ≫ (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual))) (Passenger.leftRoute (lunitInv (unitObj B)) (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)))).hom) ▷ ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        simp only [Passenger.passHead, Passenger.passCrossL, Passenger.leftRoute, Passenger.crossPaste, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.ShadowEvents
