import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The OUTER sink passenger at the head of `κ`: the left end of `KappaPassOuterSnk` and the split of the box

Two cells and four theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand PK, 2026-12-02). The generic lemma
`tensorRightComp_pass_assoc` is typed over `MonoidalBicategoryWeak`; the rest is typed over and bound to
`SymmetricMonoidalBicategoryWeak`, with two data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R` and
a passenger `z : R ⟶ R`.

The left end of the proposition `KappaPassOuterSnk dR dS M N z` (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`) is
`shPassSnk z X ; sh_R(a)` with
`X = M ⊙ (T_S ⊙ N)` (`shPassSnk`: `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`; `R'` the dual `dR.dual`): the passenger leaves the sink through the braiding
(`kpoCross₉`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterRoute`), joins the whole box `X ⊗ U_{R'}` (the tensorator
`tensorRightComp X z R'`) and is
re-bracketed to `M ⊙ (T_S ⊙ (N ⊙ z))`. `kpoPass₁` is this isomorphism on the source word of `κ` (`kappaLower`), and
`kpoPass₁_eq_frame` says that it IS that left end.

(k1) is the first cell of `κ`: it splits `X ⊗ U_{R'}` into its seven letters by tensorators; `kpoSplitT` is its inner part, the
split of `T_S ⊗ U_{R'}` into five letters, which does not see the boxes (`k1_eq_kpoSplitT`). With the passenger, `k1_pass_comp`: the
merge of `z` with the whole box, the re-bracketing and (k1) at `N ⊙ z` is (k1) at `N` followed by the merge of `z` with the last letter
`N ⊗ U_{R'}`. It follows from `tensorRightComp_pass_assoc` — the associativity of the tensorator of `− ⊗ U_W` twice,
`tensorRightComp_comp_assoc` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms`), and its naturality,
`tensorRightComp_natural_right` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`) —, and the split `kpoSplitT` passes by the interchange law.

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The tensorator of `− ⊗ U_W` at `(M ⊙ (T ⊙ N)) ⊙ z` re-bracketed to `M ⊙ (T ⊙ (N ⊙ z))` and split off `M` and `T` again is the split
of `M` and `T` followed by the tensorator at `N ⊙ z`: `tensorRightComp_comp_assoc` at `(M, T ⊙ N, z)` and at `(T, N, z)`, and
`tensorRightComp_natural_right`. -/
theorem tensorRightComp_pass_assoc {X Y Y' Z : B} (M : X ⟶ Y) (T : Y ⟶ Y') (N : Y' ⟶ Z) (z : Z ⟶ Z) (W : B) :
    (tensorRightComp (M ≫ (T ≫ N)) z W).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (α_ M (T ≫ N) z ≪≫ whiskerLeftIso M (α_ T N z)) (Iso.refl (𝟙 W)))).hom ≫
        (tensorRightComp M (T ≫ (N ≫ z)) W).inv ≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp T (N ≫ z) W).inv =
      (tensorRightComp M (T ≫ N) W).inv ▷ (z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp T N W).inv ▷ (z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
          (T ⊗ₘ 𝟙 W) ◁ (tensorRightComp N z W).hom) := by
  have e : ((tensorFun B).map₂Iso (Iso.prod (α_ M (T ≫ N) z ≪≫ whiskerLeftIso M (α_ T N z)) (Iso.refl (𝟙 W)))).hom =
      (tensorFun B).map₂ ((α_ M (T ≫ N) z).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorFun B).map₂ ((M ◁ (α_ T N z).hom ×ₘ 𝟙 (𝟙 W) :
          ((M ≫ ((T ≫ N) ≫ z)) ×ₘ 𝟙 W) ⟶ ((M ≫ (T ≫ (N ≫ z))) ×ₘ 𝟙 W))) := by
    simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)
  have h1 := tensorRightComp_comp_assoc (W := W) M (T ≫ N) z
  have h2 := tensorRightComp_comp_assoc (W := W) T N z
  have n := tensorRightComp_natural_right M (α_ T N z).hom W
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← reassoc_of% n, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, h2]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (z : R ⟶ R) (M : R ⟶ S) (N : S ⟶ R)

/-- The split of `T_S ⊗ U_{R'}` into its five letters: the inner part of (k1), which does not see the boxes. -/
def kpoSplitT :
    dS.T ⊗ₘ 𝟙 dR.dual ≅
      (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) :=
  (tensorRightComp (lunitInv S)
      ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ ((𝟙 S ⊗ₘ dS.ev) ≫ runit S))) dR.dual).symm ≪≫
    whiskerLeftIso (lunitInv S ⊗ₘ 𝟙 dR.dual)
      ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ ((𝟙 S ⊗ₘ dS.ev) ≫ runit S))
          dR.dual).symm ≪≫
        whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
          ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).symm ≪≫
            whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
              (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).symm))

/-- (k1) with the split of `T_S ⊗ U_{R'}` named: by definition. -/
theorem k1_eq_kpoSplitT :
    k1 dR dS M N =
      ((tensorRightComp M (dS.T ≫ N) dR.dual).symm ≪≫
        whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual)
          ((tensorRightComp dS.T N dR.dual).symm ≪≫ whiskerRightIso (kpoSplitT dR dS) (N ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
        Iso.refl _ := rfl

/-- **(k1) at the box with its passenger**: the passenger merged with the whole box, re-bracketed, and split by (k1) at `N ⊙ z`, is (k1)
at `N` followed by the merge of the passenger with the last letter. By `tensorRightComp_pass_assoc` and one interchange. -/
theorem k1_pass_comp :
    (tensorRightComp (M ≫ (dS.T ≫ N)) z dR.dual).hom ≫
        ((tensorFun B).map₂Iso
          (Iso.prod (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) (Iso.refl (𝟙 dR.dual)))).hom ≫
        (k1 dR dS M (N ≫ z)).hom =
      (k1 dR dS M N).hom ▷ (z ⊗ₘ 𝟙 dR.dual) ⊗≫
        (M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁
            (tensorRightComp N z dR.dual).hom))))) := by
  have hp := tensorRightComp_pass_assoc M dS.T N z dR.dual
  rw [k1_eq_kpoSplitT, k1_eq_kpoSplitT]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
    Category.assoc, Category.comp_id]
  calc _ = ((tensorRightComp (M ≫ (dS.T ≫ N)) z dR.dual).hom ≫
            ((tensorFun B).map₂Iso
              (Iso.prod (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) (Iso.refl (𝟙 dR.dual)))).hom ≫
            (tensorRightComp M (dS.T ≫ (N ≫ z)) dR.dual).inv ≫
            (M ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp dS.T (N ≫ z) dR.dual).inv) ⊗≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ ((kpoSplitT dR dS).hom ▷ ((N ≫ z) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M (dS.T ≫ N) dR.dual).inv ▷ (z ⊗ₘ 𝟙 dR.dual) ⊗≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp dS.T N dR.dual).inv ▷ (z ⊗ₘ 𝟙 dR.dual)) ⊗≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ ((dS.T ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp N z dR.dual).hom ≫
            (kpoSplitT dR dS).hom ▷ ((N ≫ z) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := by
        rw [hp]
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M (dS.T ≫ N) dR.dual).inv ▷ (z ⊗ₘ 𝟙 dR.dual) ⊗≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp dS.T N dR.dual).inv ▷ (z ⊗ₘ 𝟙 dR.dual)) ⊗≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ ((kpoSplitT dR dS).hom ▷ ((N ⊗ₘ 𝟙 dR.dual) ≫ (z ⊗ₘ 𝟙 dR.dual)) ≫
            _ ◁ (tensorRightComp N z dR.dual).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The passenger iso of the outer sink on the source word of the tail (k1): the passenger leaves the sink through the braiding, joins
the whole box, and the box is re-bracketed. -/
def kpoPass₁ :
    dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ≅
      dR.coev ≫ (((M ≫ (dS.T ≫ (N ≫ z))) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  whiskerLeftIso dR.coev
    (Passenger.passTail ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) (tensorRightComp (M ≫ (dS.T ≫ N)) z dR.dual) (kpoCross₉ dR z) ≪≫
      whiskerRightIso
        ((tensorFun B).map₂Iso
          (Iso.prod (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) (Iso.refl (𝟙 dR.dual))))
        (braid R dR.dual ≫ dR.ev))

/-- `kpoPass₁` is the left end of `KappaPassOuterSnk`: `shPassSnk z X ; sh_R(a)`. -/
theorem kpoPass₁_eq_frame :
    kpoPass₁ dR dS z M N =
      dR.shPassSnk z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ M (dS.T ≫ N) z ≪≫ whiskerLeftIso M (α_ dS.T N z)) := by
  apply Iso.ext
  simp only [kpoPass₁, shPassSnk, shMapIso, Passenger.passTail, kpoCross₉, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]

end Cattrace.ShadowEvents
