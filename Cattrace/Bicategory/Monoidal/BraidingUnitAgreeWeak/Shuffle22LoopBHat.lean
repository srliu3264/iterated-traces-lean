import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatLUU
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualConstituents

/-!
# The braiding letters `b̂_{(L_I,U⊗U)}`, `b̂_{(U⊗U,L_I)}` at the canonical trivialisations — region B3c, evaluation of the stock loops, part 3

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`. `bHatLU₂ b₂'ā bb` (`Shuffle22UnitLettersSrc`) is the class of
`braidNat (L_I, U⊗U) ▷ a : ((L_I⊗(U⊗U)) ⊙ b₂') ⊙ a ≅ (b₂₂ ⊙ ((U⊗U)⊗L_I)) ⊙ a` between `ρbS b₂'ā` (collapse `b₂' ⊙ a`, then `τLUU`) and
`ρbT bb` (`bb`, then `assocNat (U,U,L_I)`), at BU's canonical `b₂'ā = b₂'āTriv β` and `bb = braidTensorUnitBothTriv β`. The braiding letters
cancel against their inverses inside the trivialisations: `b₂'āTriv β` is the right cancellation of `yRight β` along `L_I⊗U` (NL,
`UnitResidualConstituents`), `braidTensorUnitBothTriv β` the right cancellation of `yBoth β` along `L_I⊗L_I` (`braidTensorUnitBothTriv_hom_eq`),
and `braidNat (L_I,U⊗U) ▷ (L_I⊗U)` is the pasting of `braidNat (L_I,L_I)` against `braidNat (U,L_I)` through the tensorators
(`braidNat_comp` at `(L_I ⊙ U, (U⊗U) ⊙ L_I)` and `braidNat_natural` at `(ρ_ L_I, ι ▷ L_I ; λ_)`: `braidNat_L_UU_whiskerRight`).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`. Parent-clean (imports Shuffle22LoopAHatLUU,
UnitResidualConstituents; NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LU" => (lunit I ⊗ₘ 𝟙 I)
local notation "UL" => (𝟙 I ⊗ₘ lunit I)
local notation "LL" => (lunit I ⊗ₘ lunit I)
local notation "L2" => (lunit I ⊗ₘ (𝟙 I ⊗ₘ 𝟙 I))
local notation "U2L" => ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ lunit I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))

/-! ### `bb = braidTensorUnitBothTriv β` as a right cancellation along `L_I ⊗ L_I` -/

/-- The adjoint equivalence `L_I ⊗ L_I : (I⊗I)⊗(I⊗I) ⟶ I⊗I` with the unit `tensorEquivUnit η^L η^L` of BU's `braidTensorUnitBothIso`,
its counit adjointified (the twin of NL's `tensorLunitEquivLeft`). -/
def tensorLunitEquivBoth : Bicategory.Equivalence ((I ⊗ I) ⊗ (I ⊗ I)) (I ⊗ I) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (tensorEquivUnit lunitUnitI lunitUnitI)
    (tensorEquivCounit (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I))

/-- `Y_B : b₂₂ ⊙ (L_I⊗L_I) ⟶ 𝟙 ⊙ (L_I⊗L_I)`: `b_{(L_I,L_I)}⁻¹ ; ((L_I⊗L_I) ◁ β) ; ρ_ ; λ_⁻¹`, the cell whose right cancellation along `L_I⊗L_I` is
`braidTensorUnitBothTriv β`. -/
def yBoth (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braid (I ⊗ I) (I ⊗ I) ≫ LL ⟶ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ LL :=
  (braidNat (lunit I) (lunit I)).inv ≫ LL ◁ β.hom ≫ (ρ_ LL).hom ≫ (λ_ LL).inv

/-- `braidTensorUnitBothTriv β` is the right cancellation of `Y_B` along `L_I ⊗ L_I` (coherence). -/
theorem braidTensorUnitBothTriv_hom_eq (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    (braidTensorUnitBothTriv β).hom = Bicategory.rightCancel (tensorEquivUnit lunitUnitI lunitUnitI) (yBoth β) := by
  unfold braidTensorUnitBothTriv braidTensorUnitBothIso yBoth Bicategory.rightCancel varSrcLast
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, comp_whiskerRight]
  bicategory

/-- The letter against its inverse inside `bb`: `b_{(L_I,L_I)} ; (bb ▷ (L_I⊗L_I)) = ((L_I⊗L_I) ◁ β) ; ρ_ ; λ_⁻¹`. -/
theorem braidNat_bb_whiskerRight (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    (braidNat (lunit I) (lunit I)).hom ≫ (braidTensorUnitBothTriv β).hom ▷ LL =
      LL ◁ β.hom ≫ (ρ_ LL).hom ≫ (λ_ LL).inv := by
  rw [braidTensorUnitBothTriv_hom_eq]
  have h : Bicategory.rightCancel (tensorEquivUnit lunitUnitI lunitUnitI) (yBoth β) ▷ LL = yBoth β :=
    (tensorLunitEquivBoth (B := B)).whiskerRight_rightCancel (yBoth β)
  rw [h]
  unfold yBoth
  rw [Iso.hom_inv_id_assoc]

/-! ### `braidNat (L_I, U⊗U) ▷ (L_I⊗U)` as a pasting of `braidNat (L_I,L_I)` and `braidNat (U,L_I)` -/

/-- **(K)** `b_{(L_I,U⊗U)} ▷ (L_I⊗U)` through the pasting `(L_I⊗(U⊗U)) ◁ b_{(U,L_I)}⁻¹`, the tensorators, `(ρ_ L_I ⊗ (ι ▷ L_I ; λ_)) ▷ b`,
`b_{(L_I,L_I)}`, and back (`braidNat_comp (L_I) (𝟙 I) (U⊗U) (L_I)`, `braidNat_natural`). -/
theorem braidNat_L_UU_whiskerRight :
    (braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I)).hom ▷ LU =
      (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫
        ((tensorFun B).mapComp (lunit I ×ₘ (𝟙 I ⊗ₘ 𝟙 I)) (𝟙 I ×ₘ lunit I)).inv ▷ braid I I ≫
        (tensorFun B).map₂ ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
          ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I)) ▷ braid I I ≫
        (braidNat (lunit I) (lunit I)).hom ≫
        braid (I ⊗ I) (I ⊗ I) ◁ (tensorFun B).map₂
          ((((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I) ×ₘ (ρ_ (lunit I)).inv) :
          (lunit I ×ₘ lunit I) ⟶ (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I))) ≫
        braid (I ⊗ I) (I ⊗ I) ◁ ((tensorFun B).mapComp ((𝟙 I ⊗ₘ 𝟙 I) ×ₘ lunit I) (lunit I ×ₘ 𝟙 I)).hom ≫ (α_ _ _ _).inv := by
  have hc := congrArg Iso.hom (braidNat_comp (B := B) (lunit I) (𝟙 I) (𝟙 I ⊗ₘ 𝟙 I) (lunit I))
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom] at hc
  have hn : (tensorFun B).map₂ ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
          ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I)) ▷ braid I I ≫
        (braidNat (lunit I) (lunit I)).hom =
      (braidNat (lunit I ≫ 𝟙 I) ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)).hom ≫
        braid (I ⊗ I) (I ⊗ I) ◁ (tensorFun B).map₂
          ((((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) ×ₘ (ρ_ (lunit I)).hom :
            (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I)) ⟶ (lunit I ×ₘ lunit I)) :=
    braidNat_natural (B := B) (f := lunit I ≫ 𝟙 I) (f₁ := lunit I) (g := (𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) (g₁ := lunit I)
      (ρ_ (lunit I)).hom (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom)
  have hpair : (tensorFun B).map₂
        ((((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) ×ₘ (ρ_ (lunit I)).hom :
          (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I)) ⟶ (lunit I ×ₘ lunit I)) ≫
      (tensorFun B).map₂ ((((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I) ×ₘ (ρ_ (lunit I)).inv) :
          (lunit I ×ₘ lunit I) ⟶ (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I))) =
      𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hn' : (tensorFun B).map₂ ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
          ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I)) ▷ braid I I ≫
      (braidNat (lunit I) (lunit I)).hom ≫
      braid (I ⊗ I) (I ⊗ I) ◁ (tensorFun B).map₂
        ((((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I) ×ₘ (ρ_ (lunit I)).inv) :
          (lunit I ×ₘ lunit I) ⟶ (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I))) =
      (braidNat (lunit I ≫ 𝟙 I) ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)).hom := by
    rw [reassoc_of% hn, ← whiskerLeft_comp, hpair, whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% hn', hc]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Category.comp_id,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc]

/-! ### The references of `b̂_{(L_I,U⊗U)}` factored through the tail `a` -/

/-- `σ_S : ((L_I⊗(U⊗U)) ⊙ a•) ⊙ a ≅ a₃ ⊙ (U⊗(U⊗L_I))`: the collapse `a• ⊙ a ≅ 𝟙`, then `τLUU`. -/
def σS : (L2 ≫ Lā B) ≫ La B ≅ La₃ B ≫ UUL :=
  α_ _ _ _ ≪≫ whiskerLeftIso L2 (assocCounit I I I) ≪≫ ρ_ L2 ≪≫ τLUU

/-- `ζ : (U⊗U)⊗L_I ≅ (L_I⊗(U⊗U)) ⊙ a•`: `assocNat (U,U,L_I)` mated along `a` (`η^a`, then `assocNat ▷ a•`), read back through `τLUU⁻¹ ▷ a•`. -/
def ζ : U2L ≅ L2 ≫ Lā B :=
  (ρ_ U2L).symm ≪≫ whiskerLeftIso U2L (assocUnit I I I) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 I) (𝟙 I) (lunit I)) (Lā B) ≪≫ whiskerRightIso τLUU.symm (Lā B)

/-- `ζ ▷ a ; σ_S = assocNat (U,U,L_I)` (the triangle identity of `a`, `assocUnit_assocCounit_left`). -/
theorem ζ_hom_whiskerRight : ζ.hom ▷ La B ≫ σS.hom = (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom := by
  have hT := assocUnit_assocCounit_left (B := B) I I I
  simp only [ζ, σS, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  calc _ = (ρ_ U2L).inv ▷ La B ≫ (U2L ◁ (assocUnit I I I).hom) ▷ La B ≫ (α_ _ _ _).inv ▷ La B ≫
          ((assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ Lā B) ▷ La B ≫ (α_ _ _ _).hom ≫
          (τLUU.inv ▷ (Lā B ≫ La B) ≫ L2 ◁ (assocCounit I I I).hom) ≫ (ρ_ L2).hom ≫ τLUU.hom := by
        bicategory
    _ = (ρ_ U2L).inv ▷ La B ≫ (U2L ◁ (assocUnit I I I).hom) ▷ La B ≫ (α_ _ _ _).inv ▷ La B ≫
          ((assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ Lā B) ▷ La B ≫ (α_ _ _ _).hom ≫
          ((La₃ B ≫ UUL) ◁ (assocCounit I I I).hom ≫ τLUU.inv ▷ 𝟙 _) ≫ (ρ_ L2).hom ≫ τLUU.hom := by
        rw [whisker_exchange]
    _ = (ρ_ U2L).inv ▷ La B ≫ (U2L ◁ (assocUnit I I I).hom) ▷ La B ≫ (α_ _ _ _).inv ▷ La B ≫
          (α_ _ _ _).hom ≫ ((assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ (Lā B ≫ La B) ≫
            (La₃ B ≫ UUL) ◁ (assocCounit I I I).hom) ≫ (ρ_ _).hom := by
        simp only [Category.assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
        bicategory
    _ = (ρ_ U2L).inv ▷ La B ≫ (U2L ◁ (assocUnit I I I).hom) ▷ La B ≫ (α_ _ _ _).inv ▷ La B ≫
          (α_ _ _ _).hom ≫ ((U2L ≫ La B) ◁ (assocCounit I I I).hom ≫
            (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ 𝟙 _) ≫ (ρ_ _).hom := by
        rw [whisker_exchange]
    _ = U2L ◁ ((λ_ (La B)).inv ≫ (assocUnit I I I).hom ▷ La B ≫ (α_ _ _ _).hom ≫ La B ◁ (assocCounit I I I).hom ≫
          (ρ_ (La B)).hom) ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom := by
        simp only [Category.assoc, rightUnitor_naturality]
        bicategory
    _ = _ := by
        rw [reassoc_of% hT]
        simp

/-- `ρbS b₂'ā = ((L_I⊗(U⊗U)) ◁ b₂'ā) ▷ a ; σ_S`. -/
theorem ρbS_eq (b₂'ā : Lb₂' B ≅ Lā B) :
    ρbS b₂'ā = whiskerRightIso (whiskerLeftIso L2 b₂'ā) (La B) ≪≫ σS := by
  ext
  simp only [ρbS, σS, cRS, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  bicategory

/-- `ρbT bb = ((bb ▷ ((U⊗U)⊗L_I)) ; λ_ ; ζ) ▷ a ; σ_S`. -/
theorem ρbT_eq (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    ρbT bb = whiskerRightIso (whiskerRightIso bb U2L ≪≫ λ_ U2L ≪≫ ζ) (La B) ≪≫ σS := by
  ext
  simp only [ρbT, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [ζ_hom_whiskerRight]

/-! ### The tensorator residue -/

/-- **(R3)** `tensorIdRight L_I ▷ (U⊗L_I)` through the tensorators of (K): the pseudofunctor axioms of `⊗` alone
(`map₂_whisker_right`, `lunitNat_id`). -/
theorem tensorIdRight_whiskerRight_UL :
    (tensorIdRight (lunit I) I I).hom ▷ UL =
      ((tensorFun B).mapComp (lunit I ×ₘ (𝟙 I ⊗ₘ 𝟙 I)) (𝟙 I ×ₘ lunit I)).inv ≫
        (tensorFun B).map₂ ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
          ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I)) ≫
        (tensorFun B).map₂
          ((((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I) ×ₘ (ρ_ (lunit I)).inv) :
            (lunit I ×ₘ lunit I) ⟶ (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I))) ≫
        ((tensorFun B).mapComp ((𝟙 I ⊗ₘ 𝟙 I) ×ₘ lunit I) (lunit I ×ₘ 𝟙 I)).hom ≫
        (whiskerNatRight (lunitNat (𝟙 I)) (lunit I)).hom := by
  have hw : (tensorFun B).map₂ (𝟙 (lunit I) ×ₘ ((tensorFun B).mapId (I, I)).hom) ▷ UL =
      ((tensorFun B).mapComp (lunit I ×ₘ (𝟙 I ⊗ₘ 𝟙 I)) (𝟙 I ×ₘ lunit I)).inv ≫
        (tensorFun B).map₂ ((𝟙 (lunit I) ×ₘ ((tensorFun B).mapId (I, I)).hom) ▷ (𝟙 I ×ₘ lunit I)) ≫
        ((tensorFun B).mapComp (lunit I ×ₘ 𝟙 (I ⊗ I)) (𝟙 I ×ₘ lunit I)).hom := by
    rw [(tensorFun B).map₂_whisker_right]
    simp
  rw [lunitNat_id]
  simp only [whiskerNatRight, tensorIdRight, unitSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.refl_inv, Iso.hom_inv_id_assoc, whiskerLeft_id]
  rw [hw]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_ <;> simp

/-- The tensorator of (K) on the source side: `(L_I⊗(U⊗U)) ⊙ (U⊗L_I) ⟶ L_I⊗L_I`. -/
def tK₁ : L2 ≫ UL ⟶ LL :=
  ((tensorFun B).mapComp (lunit I ×ₘ (𝟙 I ⊗ₘ 𝟙 I)) (𝟙 I ×ₘ lunit I)).inv ≫
    (tensorFun B).map₂ ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
      ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I))

/-- The tensorator of (K) on the target side: `L_I⊗L_I ⟶ ((U⊗U)⊗L_I) ⊙ (L_I⊗U)`. -/
def tK₂ : LL ⟶ U2L ≫ LU :=
  (tensorFun B).map₂ ((((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I) ×ₘ (ρ_ (lunit I)).inv) :
      (lunit I ×ₘ lunit I) ⟶ (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I))) ≫
    ((tensorFun B).mapComp ((𝟙 I ⊗ₘ 𝟙 I) ×ₘ lunit I) (lunit I ×ₘ 𝟙 I)).hom

/-- (K) with the tensorators named. -/
theorem braidNat_L_UU_whiskerRight' :
    (braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I)).hom ▷ LU =
      (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫ tK₁ ▷ braid I I ≫
        (braidNat (lunit I) (lunit I)).hom ≫ braid (I ⊗ I) (I ⊗ I) ◁ tK₂ ≫ (α_ _ _ _).inv := by
  rw [braidNat_L_UU_whiskerRight]
  simp only [tK₁, tK₂, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- (R3) with the tensorators named. -/
theorem tensorIdRight_whiskerRight_UL' :
    (tensorIdRight (lunit I) I I).hom ▷ UL = tK₁ ≫ tK₂ ≫ (whiskerNatRight (lunitNat (𝟙 I)) (lunit I)).hom := by
  rw [tensorIdRight_whiskerRight_UL]
  simp only [tK₁, tK₂, Category.assoc]

/-! ### The unit residue -/

/-- **(C1)** NL's residue: `vTF⁻¹ ; a• ◁ θ₂⁻¹ ; refAInvLU = θ₁` (`μ_{I,I}` cancels against `θ₂`'s, `λ_{I,I}` against `refAInvLU`'s, one exchange of
`ε^a` with `θ₁`). -/
theorem vTF_inv_theta₂_refAInvLU :
    (varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).inv ≫ Lā B ◁ unitorsAgreeStep₂.inv ≫ refAInvLU.hom =
      unitorsAgreeStep₁.hom := by
  simp only [varTgtFirst, refAInvLU, leftTwoUnitorAssocInv, unitorsAgreeStep₂, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  simp only [whiskerLeft_inv_hom_assoc]
  rw [← comp_whiskerLeft_assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **(R2)** the λ-side residue: `(L_I⊗(U⊗U)) ◁ θ₁ ; tensorIdRight ▷ L_{I⊗I} ; λ_{I,I⊗I} ▷ L_{I⊗I}` is the route through the tensorators of (K),
`(U⊗U)⊗L_I ◁ λ_{I,I}`, `assocNat (U,U,L_I) ▷ L_{I⊗I}` and `a₃ ◁ (κ₅ ▷ L_{I⊗I})`: the modification axiom of `λ` at `(𝟙 I, L_I)`
(`leftTwoUnitor_naturality`), `lunitNat_natural` at `θ₁`, the specification of `lunitRightCancel (I⊗I)`, and (R3). -/
theorem residue_R2 :
    L2 ◁ unitorsAgreeStep₁.hom ≫ (tensorIdRight (lunit I) I I).hom ▷ lunit (I ⊗ I) ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ lunit (I ⊗ I) =
      tK₁ ≫ tK₂ ≫ U2L ◁ (leftTwoUnitor I I).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ lunit (I ⊗ I) ≫
        (α_ _ _ _).hom ≫ La₃ B ◁ (κ₅.hom ▷ lunit (I ⊗ I)) ≫ (α_ _ _ _).inv := by
  have hM := leftTwoUnitor_naturality (B := B) (𝟙 I) (lunit I)
  simp only [leftTwoUnitorSrcNat, leftTwoUnitorTgtNat, compNat, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at hM
  have hlRC : (lunitRightCancel (I ⊗ I)).hom ▷ lunit (I ⊗ I) = (lunitNat (lunit (I ⊗ I))).hom :=
    ((lunitEquiv B).app (I ⊗ I)).whiskerRight_rightCancel _
  have hnat := Cattrace.MonoidalBicategory.DualPair.lunitNat_natural (B := B) unitorsAgreeStep₁.hom
  have hκ : κ₅.hom ▷ lunit (I ⊗ I) = (lunitNat UL).hom ≫ lunit (I ⊗ (I ⊗ I)) ◁ unitorsAgreeStep₁.hom := by
    simp only [κ₅, tensorLeftIso₁₁, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, hlRC]
    exact hnat
  rw [hκ]
  calc L2 ◁ unitorsAgreeStep₁.hom ≫ (tensorIdRight (lunit I) I I).hom ▷ lunit (I ⊗ I) ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ lunit (I ⊗ I)
      = ((tensorIdRight (lunit I) I I).hom ≫ (leftTwoUnitor I (I ⊗ I)).hom) ▷ UL ≫ (La₃ B ≫ lunit (I ⊗ (I ⊗ I))) ◁ unitorsAgreeStep₁.hom := by
        rw [← whisker_exchange]
        simp only [comp_whiskerRight]
    _ = (tK₁ ≫ tK₂ ≫ (whiskerNatRight (lunitNat (𝟙 I)) (lunit I)).hom ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ UL) ≫
          (La₃ B ≫ lunit (I ⊗ (I ⊗ I))) ◁ unitorsAgreeStep₁.hom := by
        rw [comp_whiskerRight, tensorIdRight_whiskerRight_UL']
        simp only [Category.assoc]
    _ = (tK₁ ≫ tK₂ ≫ U2L ◁ (leftTwoUnitor I I).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ lunit (I ⊗ I) ≫
          (α_ _ _ _).hom ≫ La₃ B ◁ (lunitNat UL).hom ≫ (α_ _ _ _).inv) ≫
          (La₃ B ≫ lunit (I ⊗ (I ⊗ I))) ◁ unitorsAgreeStep₁.hom := by
        rw [← hM]
    _ = _ := by
        simp only [Category.assoc, whiskerLeft_comp]
        bicategory

/-- **(R1)** the full unit residue of `b̂_{(L_I,U⊗U)}`: `tK₁ ; tK₂ ; ζ ▷ (L_I⊗U) ; α ; (L_I⊗(U⊗U)) ◁ refAInvLU = (L_I⊗(U⊗U)) ◁ θ₁`
(the triangle identity of `a`, then (R2)). -/
theorem residue_R1 :
    tK₁ ≫ tK₂ ≫ ζ.hom ▷ LU ≫ (α_ _ _ _).hom ≫ L2 ◁ refAInvLU.hom = L2 ◁ unitorsAgreeStep₁.hom := by
  have hT := assocUnit_assocCounit_left_id (B := B) I I I
  have h2 := residue_R2 (B := B)
  have hτ : τLUU.inv = La₃ B ◁ κ₅.hom ≫ (leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv := by
    simp [τLUU]
  have hY : refAInvLU.hom = Lā B ◁ (leftTwoUnitor I I).hom ≫ (α_ _ _ _).inv ≫ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ≫
      (λ_ _).hom := by
    simp [refAInvLU, leftTwoUnitorAssocInv]
  have hin : (λ_ LU).inv ≫ (assocUnit I I I).hom ▷ LU ≫ (α_ _ _ _).hom ≫ La B ◁ refAInvLU.hom = (leftTwoUnitor I I).hom := by
    rw [hY]
    calc _ = (λ_ LU).inv ≫ (𝟙 ((I ⊗ I) ⊗ I) ◁ (leftTwoUnitor I I).hom ≫ (assocUnit I I I).hom ▷ (La B ≫ lunit (I ⊗ I))) ≫
            (α_ _ _ _).hom ≫ La B ◁ ((α_ _ _ _).inv ≫ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) := by
          rw [whisker_exchange]
          simp only [whiskerLeft_comp, Category.assoc]
          bicategory
      _ = (leftTwoUnitor I I).hom ≫ ((λ_ (La B)).inv ≫ (assocUnit I I I).hom ▷ La B ≫ (α_ _ _ _).hom ≫
            La B ◁ (assocCounit I I I).hom ≫ (ρ_ (La B)).hom) ▷ lunit (I ⊗ I) := by
          bicategory
      _ = _ := by
          rw [hT, id_whiskerRight, Category.comp_id]
  simp only [ζ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [hτ]
  calc _ = tK₁ ≫ tK₂ ≫ (ρ_ U2L).inv ▷ LU ≫ (U2L ◁ (assocUnit I I I).hom) ▷ LU ≫ (α_ _ _ _).inv ▷ LU ≫
          ((assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ Lā B) ▷ LU ≫ (α_ _ _ _).hom ≫
          ((La₃ B ◁ κ₅.hom ≫ (leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv) ▷ (Lā B ≫ LU) ≫
            L2 ◁ refAInvLU.hom) := by
        simp only [comp_whiskerRight, Category.assoc]
        bicategory
    _ = tK₁ ≫ tK₂ ≫ (ρ_ U2L).inv ▷ LU ≫ (U2L ◁ (assocUnit I I I).hom) ▷ LU ≫ (α_ _ _ _).inv ▷ LU ≫
          ((assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ Lā B) ▷ LU ≫ (α_ _ _ _).hom ≫
          ((La₃ B ≫ UUL) ◁ refAInvLU.hom ≫
            (La₃ B ◁ κ₅.hom ≫ (leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv) ▷ lunit (I ⊗ I)) := by
        rw [whisker_exchange]
    _ = tK₁ ≫ tK₂ ≫ (ρ_ U2L).inv ▷ LU ≫ (U2L ◁ (assocUnit I I I).hom) ▷ LU ≫ (α_ _ _ _).inv ▷ LU ≫ (α_ _ _ _).hom ≫
          ((assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ (Lā B ≫ LU) ≫ (La₃ B ≫ UUL) ◁ refAInvLU.hom) ≫
          (La₃ B ◁ κ₅.hom ≫ (leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv) ▷ lunit (I ⊗ I) := by
        bicategory
    _ = tK₁ ≫ tK₂ ≫ (ρ_ U2L).inv ▷ LU ≫ (U2L ◁ (assocUnit I I I).hom) ▷ LU ≫ (α_ _ _ _).inv ▷ LU ≫ (α_ _ _ _).hom ≫
          ((U2L ≫ La B) ◁ refAInvLU.hom ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ lunit (I ⊗ I)) ≫
          (La₃ B ◁ κ₅.hom ≫ (leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv) ▷ lunit (I ⊗ I) := by
        rw [whisker_exchange]
    _ = tK₁ ≫ tK₂ ≫ U2L ◁ ((λ_ LU).inv ≫ (assocUnit I I I).hom ▷ LU ≫ (α_ _ _ _).hom ≫ La B ◁ refAInvLU.hom) ≫
          (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          La₃ B ◁ (κ₅.hom ▷ lunit (I ⊗ I)) ≫ (α_ _ _ _).inv ≫
          ((leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv) ▷ lunit (I ⊗ I) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory
    _ = (tK₁ ≫ tK₂ ≫ U2L ◁ (leftTwoUnitor I I).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ lunit (I ⊗ I) ≫
          (α_ _ _ _).hom ≫ La₃ B ◁ (κ₅.hom ▷ lunit (I ⊗ I)) ≫ (α_ _ _ _).inv) ≫
          ((leftTwoUnitor I (I ⊗ I)).inv ≫ (tensorIdRight (lunit I) I I).inv) ▷ lunit (I ⊗ I) := by
        rw [hin]
        simp only [Category.assoc]
    _ = _ := by
        rw [← h2]
        simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- **The braiding content of `b̂_{(L_I,U⊗U)}`**: `(L_I⊗(U⊗U)) ◁ b₂'āTriv β = b_{(L_I,U⊗U)} ; (bb ▷ ((U⊗U)⊗L_I)) ; λ_ ; ζ`. -/
theorem L2_b₂'āTriv_eq (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    whiskerLeftIso L2 (b₂'āTriv β) =
      braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I) ≪≫ whiskerRightIso (braidTensorUnitBothTriv β) U2L ≪≫ λ_ U2L ≪≫ ζ := by
  ext
  -- `− ▷ (L_I⊗U)` is injective on 2-cells
  have hinj : ∀ {P : B} {g h : P ⟶ (I ⊗ I) ⊗ I} (X Y : g ⟶ h), X ▷ LU = Y ▷ LU → X = Y := by
    intro P g h X Y hXY
    have := congrArg (Bicategory.rightCancel (whiskerRightEquivUnit lunitUnitI I)) hXY
    exact (Bicategory.rightCancel_whiskerRight (whiskerRightEquivUnit lunitUnitI I) X).symm.trans
      (this.trans (Bicategory.rightCancel_whiskerRight (whiskerRightEquivUnit lunitUnitI I) Y))
  apply hinj
  -- the letters against their inverses inside the trivialisations
  have hR : (b₂'āTriv β).hom ▷ LU = (braidNat (𝟙 I) (lunit I)).inv ≫ UL ◁ β.hom ≫ (ρ_ UL).hom ≫
      (varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).inv ≫ Lā B ◁ unitorsAgreeStep₂.inv := by
    rw [← braidNat_b₂'āTriv_whiskerRight, Iso.inv_hom_id_assoc]
  have hB := braidNat_bb_whiskerRight (B := B) β
  -- the unit residue
  have hREST : L2 ◁ ((varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).inv ≫ Lā B ◁ unitorsAgreeStep₂.inv) ≫ (α_ _ _ _).inv =
      tK₁ ≫ tK₂ ≫ ζ.hom ▷ LU := by
    refine (Iso.cancel_iso_hom_right _ _ (α_ L2 (Lā B) LU ≪≫ whiskerLeftIso L2 refAInvLU)).mp ?_
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc, residue_R1]
    rw [← whiskerLeft_comp, Category.assoc, vTF_inv_theta₂_refAInvLU]
  have hex1 : braid (I ⊗ I) (I ⊗ I) ◁ tK₂ ≫ (braidTensorUnitBothTriv β).hom ▷ (U2L ≫ LU) =
      (braidTensorUnitBothTriv β).hom ▷ LL ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ tK₂ := whisker_exchange _ _
  have hex2 : (L2 ≫ UL) ◁ β.hom ≫ tK₁ ▷ 𝟙 (I ⊗ I) = tK₁ ▷ braid I I ≫ LL ◁ β.hom := whisker_exchange _ _
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight]
  rw [whisker_assoc, hR, braidNat_L_UU_whiskerRight']
  calc _ = (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫ (L2 ≫ UL) ◁ β.hom ≫ (ρ_ (L2 ≫ UL)).hom ≫
          (L2 ◁ ((varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).inv ≫ Lā B ◁ unitorsAgreeStep₂.inv) ≫ (α_ _ _ _).inv) := by
        simp only [whiskerLeft_comp, Category.assoc]
        bicategory
    _ = (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫ (L2 ≫ UL) ◁ β.hom ≫ (ρ_ (L2 ≫ UL)).hom ≫
          (tK₁ ≫ tK₂ ≫ ζ.hom ▷ LU) := by
        rw [hREST]
    _ = (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫ ((L2 ≫ UL) ◁ β.hom ≫ tK₁ ▷ 𝟙 (I ⊗ I)) ≫
          (ρ_ LL).hom ≫ (λ_ LL).inv ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ tK₂ ≫ (α_ _ _ _).inv ≫ (λ_ U2L).hom ▷ LU ≫ ζ.hom ▷ LU := by
        simp only [Category.assoc]
        bicategory
    _ = (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫ tK₁ ▷ braid I I ≫
          ((braidNat (lunit I) (lunit I)).hom ≫ (braidTensorUnitBothTriv β).hom ▷ LL) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ tK₂ ≫
          (α_ _ _ _).inv ≫ (λ_ U2L).hom ▷ LU ≫ ζ.hom ▷ LU := by
        rw [hex2, hB]
        simp only [Category.assoc]
    _ = (α_ _ _ _).hom ≫ L2 ◁ (braidNat (𝟙 I) (lunit I)).inv ≫ (α_ _ _ _).inv ≫ tK₁ ▷ braid I I ≫
          (braidNat (lunit I) (lunit I)).hom ≫ (braid (I ⊗ I) (I ⊗ I) ◁ tK₂ ≫ (braidTensorUnitBothTriv β).hom ▷ (U2L ≫ LU)) ≫
          (α_ _ _ _).inv ≫ (λ_ U2L).hom ▷ LU ≫ ζ.hom ▷ LU := by
        rw [hex1]
        simp only [Category.assoc]
    _ = _ := by
        simp only [Category.assoc]
        bicategory

/-- **`b̂_{(L_I,U⊗U)}` at the canonical trivialisations is `0`.** -/
theorem bHatLU₂_at (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    bHatLU₂ (b₂'āTriv β) (braidTensorUnitBothTriv β) = 0 := by
  unfold bHatLU₂
  rw [ρbS_eq, ρbT_eq, L2_b₂'āTriv_eq]
  have e : whiskerRightIso (braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I) ≪≫ whiskerRightIso (braidTensorUnitBothTriv β) U2L ≪≫ λ_ U2L ≪≫ ζ)
        (La B) ≪≫ σS =
      whiskerRightIso (braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I)) (La B) ≪≫
        (whiskerRightIso (whiskerRightIso (braidTensorUnitBothTriv β) U2L ≪≫ λ_ U2L ≪≫ ζ) (La B) ≪≫ σS) := by
    ext
    simp
  rw [e, relClass_self_src]
  rfl

end Cattrace.BraidedMonoidalBicategory.Shuffle22
