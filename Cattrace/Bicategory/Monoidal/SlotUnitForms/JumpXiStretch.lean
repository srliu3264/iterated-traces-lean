import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotUnitForms.OpenBlock
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Fuse
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseStages
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiCore

/-!
# JumpBundle v2: the Ξ-stretch core L1'' (`jumpsUnderSource_eq_srcAcross`) and the bundle law L1

The slot's two jumps of a pair `S : I → z₁ ⊗ z₂` under a two-strand source `E : I → v₁ ⊗ v₂` (γ₁'s Jumps 6-13) against
the source carried across the pair's crossing. Contents, in order:

* **L1** `jumpUnderStrand_tensor`: the jump under a bundle `v₁ ⊗ v₂` is the two jumps under `v₂`, `v₁`, up to the end books
  (`bundleBook₁/₂`, `c5_bookOf`) — stages I-III of the square calculus (`IsModif`, `sqOf`, `squarePaste`), sections
  WhiskeredJumpOf … Total.
* The tails `tailTwo`, `tailOne`, `tail_comp`; `srcAcrossBlock₂_eq_acrossSq`, `srcAcrossBlockOne_eq_acrossSq`
  (the bricks as `acrossSq`); `srcRegroup_eq_insOne` (the two-strand regroup through the one-strand one and the pentagonator).
* Section XiReduction: the two sides of L1'' (`xiL₂`, `xiR₂`) transported to the one-strand sides (`xiL₁`, `xiR₁`) of
  L1''₁: `xiL_transport` (`srcAcrossBlock₂_eq_one`, whisker exchange), `xiR_transport` (`jumpUnderStrand_isModif` (R1,
  `SlotUnitForms.JumpStrandNat`), the end books, `mergeEnd_isModif` (R5a), `crossBlock₃_assoc_eq` (R5c),
  `mergeEndOuter_isModif` (R5b) — R5a/R5b/R5c proved by G2, see their docstrings), and `xiL₁_eq_xiR₁`.
* **L1''** `jumpsUnderSource_eq_srcAcross` = `xiL_transport` + L1''₁ (`jumpsUnderSource_eq_srcAcross₁`,
  `SlotUnitForms.JumpXiCore`, proved by G2) + `xiR_transport`. Instance: `lem_gamma1_slot_eq_xi_core_1` (`g1eAXiCore1`).
* **L1''(T)** `jumpsUnderSource_eq_srcAcrossT`, the stacked twin (pair at depth 2 below the stacking `T = Tw.eval`), is
  proved in `SlotUnitForms.JumpXiStretchT` (v3), which imports this module; its reduction (`xiR_transportT` proved, `mergeEndT_isModif`/`mergeEndOuterT_isModif` by G2,
  `srcAcrossCore_comp`/`srcAcrossCore_natural`, the stacked associator brick `assocAcrossT` and R5cT, `xiL_transportT`)
  is in G3's scratch and the farm-outs `JumpXiLT_stmt.lean` (G1) and `JumpXiRT_stmt.lean` (G2). Instance:
  `lem_gamma1_slot_eq_xi_core_2` (`g1eAXiCore2`).

Authors: G3 (L1, the transports, L1''), G2 (R5a, R5b, R5c; L1''₁ in JumpXiCore). Source: the paper's Jumps 6-13 of γ₁'s
slot word (lem_slot_unit_forms conventions).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-! ### Whiskering a jump shape by a strand (generic in the cells) -/

section WhiskeredJumpOf

variable (W : B) {X Y Y' P Q : B} {f : X ⟶ Y} {g : Y ⟶ P} {l : P ⟶ Q} {r : Q ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q}
  {f' : X ⟶ Y'}

/-- `U_W ⊗ −` on a jump shape is the jump shape of the whiskered cells (`tlComp₂₃_jumpUnderCell` generalized). -/
theorem tlComp₂₃_jumpOf (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f') :
    tlComp₂₃ W (jumpOf ν n z) =
      jumpOf (whiskerLeftEquivCounit W ν) (whiskerNatLeft (𝟙 W) n) (tlComp₂₁ W z) := by
  apply Iso.ext
  simp only [tlComp₂₃, tlWhisk, tensorLeftComp₃, jumpOf, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, id_whiskerRight,
    Category.comp_id, Category.id_comp, Category.assoc]
  repeat rw [map₂_id_prod_comp]
  repeat (first | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight])
  rw [map₂_id_prod_rightUnitor_inv, map₂_id_prod_counit_inv]
  repeat (first | rw [map₂_id_prod_associator_hom] | rw [map₂_id_prod_associator_inv])
  rw [map₂_id_prod_square, map₂_id_prod_merge]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [iso_rightUnitor_inv_whiskerLeft_cancel, whiskerLeft_assoc_cancel, whiskerLeft_assocInv_exchange_cancel]

/-- `− ⊗ U_W` on a jump shape is the jump shape of the whiskered cells (`trComp₂₃_jumpUnderCell` generalized). -/
theorem trComp₂₃_jumpOf (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f') :
    trComp₂₃ (jumpOf ν n z) W =
      jumpOf (whiskerRightEquivCounit ν W) (whiskerNatRight n (𝟙 W)) (trComp₂₁ z W) := by
  apply Iso.ext
  simp only [trComp₂₃, trWhisk, tensorRightComp₃, jumpOf, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, id_whiskerRight,
    Category.comp_id, Category.id_comp, Category.assoc]
  repeat rw [map₂_prod_id_comp]
  repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_prod_id_whiskerRight])
  rw [map₂_prod_id_rightUnitor_inv, map₂_prod_id_counit_inv]
  repeat (first | rw [map₂_prod_id_associator_hom] | rw [map₂_prod_id_associator_inv])
  rw [map₂_prod_id_square, map₂_prod_id_merge]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [iso_rightUnitor_inv_whiskerLeft_cancel, whiskerLeft_assoc_cancel, whiskerLeft_assocInv_exchange_cancel]

end WhiskeredJumpOf

/-! ### `− ⊗ U_W` distributes over the jump vocabulary -/

section WhiskerDistrib

variable (W : B)

end WhiskerDistrib

end
end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section TrWhiskUnitCells

variable (W : B)

/-- `map₂ (λ ×ₘ 𝟙)` through the tensorator (`tensorRightMerge_id_left`). -/
theorem map₂_prod_id_leftUnitor_hom {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp (𝟙 Y) f W).inv ≫ ((tensorFun B).mapId (Y, W)).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (λ_ (f ⊗ₘ 𝟙 W)).hom := by
  have h := tensorRightMerge_id_left (B := B) f W
  rw [tensorRightMerge_eq_tensorRightComp_hom] at h
  rw [← h, Iso.inv_hom_id_assoc]

/-- `map₂ (ε ×ₘ 𝟙)` for a counit `ε : s' ≫ s ≅ 𝟙`: through `whiskerRightEquivCounit`. -/
theorem map₂_prod_id_counit_hom {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp s' s W).inv ≫ (whiskerRightEquivCounit ε W).hom ≫ ((tensorFun B).mapId (Z, W)).inv := by
  simp [whiskerRightEquivCounit]

end TrWhiskUnitCells

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section WhiskerDistrib

variable (W : B)


variable {P Q : B} {l : P ⟶ Q} {r : Q ⟶ P}

/-- `− ⊗ U_W` on a counit preceded by an isomorphism of the letter. -/
theorem whiskerRightEquivCounit_whiskerRight_trans {lh : P ⟶ Q} (Sh : l ≅ lh) (ν' : lh ≫ r ≅ 𝟙 P) :
    whiskerRightEquivCounit (whiskerRightIso Sh r ≪≫ ν') W =
      whiskerRightIso (trWhisk Sh W) (r ⊗ₘ 𝟙 W) ≪≫ whiskerRightEquivCounit ν' W := by
  ext
  simp only [whiskerRightEquivCounit, trWhisk, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- `− ⊗ U_W` on a counit preceded by an isomorphism of the return. -/
theorem whiskerRightEquivCounit_whiskerLeft_trans {rh : Q ⟶ P} (R : r ≅ rh) (ν₂ : l ≫ rh ≅ 𝟙 P) :
    whiskerRightEquivCounit (whiskerLeftIso l R ≪≫ ν₂) W =
      whiskerLeftIso (l ⊗ₘ 𝟙 W) (trWhisk R W) ≪≫ whiskerRightEquivCounit ν₂ W := by
  ext
  simp only [whiskerRightEquivCounit, trWhisk, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- `− ⊗ U_W` on the counit of a two-letter path: the tensorators of the path and of the return, then `nuComp` of the
whiskered counits. -/
theorem whiskerRightEquivCounit_nuComp {Q₁ : B} {l₁ : P ⟶ Q₁} {r₁ : Q₁ ⟶ P} {l₂ : Q₁ ⟶ Q} {r₂ : Q ⟶ Q₁}
    (ν₁ : l₁ ≫ r₁ ≅ 𝟙 P) (ν₂ : l₂ ≫ r₂ ≅ 𝟙 Q₁) :
    whiskerRightEquivCounit (nuComp ν₁ ν₂) W =
      whiskerRightIso (tensorRightComp l₁ l₂ W).symm ((r₂ ≫ r₁) ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso ((l₁ ⊗ₘ 𝟙 W) ≫ (l₂ ⊗ₘ 𝟙 W)) (tensorRightComp r₂ r₁ W).symm ≪≫
        nuComp (whiskerRightEquivCounit ν₁ W) (whiskerRightEquivCounit ν₂ W) := by
  ext
  simp only [whiskerRightEquivCounit, nuComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp]
  repeat rw [map₂_prod_id_comp]
  repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_prod_id_whiskerRight])
  rw [map₂_prod_id_leftUnitor_hom]
  repeat (first | rw [map₂_prod_id_associator_hom] | rw [map₂_prod_id_associator_inv])
  rw [map₂_prod_id_counit_hom, map₂_prod_id_counit_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, 
    whiskerLeft_hom_inv_assoc, 
    whiskerLeft_hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id]
  bicategory


-- `whiskerNatRight_id_hom`: Hex.lean (library).

variable {X Y Y' : B} {f : X ⟶ Y} {g : Y ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q} {f' : X ⟶ Y'}

/-- `− ⊗ U_W` on a square preceded by an isomorphism of the letter. -/
theorem whiskerNatRight_whiskerLeft_trans {lh : P ⟶ Q} (Sh : l ≅ lh) (n : g ≫ lh ≅ k ≫ g') :
    whiskerNatRight (whiskerLeftIso g Sh ≪≫ n) (𝟙 W) =
      whiskerLeftIso (g ⊗ₘ 𝟙 W) (trWhisk Sh W) ≪≫ whiskerNatRight n (𝟙 W) := by
  ext
  simp only [whiskerNatRight_id_hom, trWhisk, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- `− ⊗ U_W` on a square followed by an isomorphism of the moved letter. -/
theorem whiskerNatRight_trans_whiskerRight {kh : Y ⟶ Y'} (n : g ≫ l ≅ kh ≫ g') (Sh : k ≅ kh) :
    whiskerNatRight (n ≪≫ whiskerRightIso Sh.symm g') (𝟙 W) =
      whiskerNatRight n (𝟙 W) ≪≫ whiskerRightIso (trWhisk Sh W).symm (g' ⊗ₘ 𝟙 W) := by
  ext
  simp only [whiskerNatRight_id_hom, trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `− ⊗ U_W` on a square followed by an isomorphism of `g'`. -/
theorem whiskerNatRight_trans_whiskerLeft {g₁ : Y' ⟶ Q} (n : g ≫ l ≅ k ≫ g₁) (τ : g₁ ≅ g') :
    whiskerNatRight (n ≪≫ whiskerLeftIso k τ) (𝟙 W) =
      whiskerNatRight n (𝟙 W) ≪≫ whiskerLeftIso (k ⊗ₘ 𝟙 W) (trWhisk τ W) := by
  ext
  simp only [whiskerNatRight_id_hom, trWhisk, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

open MonoidalBicategory (compNat) in
/-- `− ⊗ U_W` on a pasted square: the tensorators of the path and of the moved path, around the pasting of the
whiskered squares. -/
theorem whiskerNatRight_compNat {Q₁ Y₁ Y₂ : B} {l₁ : P ⟶ Q₁} {l₂ : Q₁ ⟶ Q} {k₁ : Y ⟶ Y₁} {g₁ : Y₁ ⟶ Q₁}
    {k₂ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Q} (n₁ : g ≫ l₁ ≅ k₁ ≫ g₁) (n₂ : g₁ ≫ l₂ ≅ k₂ ≫ g₂) :
    whiskerNatRight (compNat n₁ n₂) (𝟙 W) =
      whiskerLeftIso (g ⊗ₘ 𝟙 W) (tensorRightComp l₁ l₂ W).symm ≪≫
        compNat (whiskerNatRight n₁ (𝟙 W)) (whiskerNatRight n₂ (𝟙 W)) ≪≫
        whiskerRightIso (tensorRightComp k₁ k₂ W) (g₂ ⊗ₘ 𝟙 W) := by
  ext
  simp only [whiskerNatRight_id_hom, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  repeat rw [map₂_prod_id_comp]
  repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_prod_id_whiskerRight])
  repeat (first | rw [map₂_prod_id_associator_hom] | rw [map₂_prod_id_associator_inv])
  rw [map₂_prod_id_square, map₂_prod_id_square]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, 
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, 
    Iso.hom_inv_id, 
    Category.comp_id]

/-- `(trComp₂₁ h W).hom` through the tensorator. -/
theorem trComp₂₁_hom' {a : X ⟶ Y} {b : Y ⟶ Y'} {c : X ⟶ Y'} (h : a ≫ b ≅ c) :
    (trComp₂₁ h W).hom = (tensorRightComp a b W).hom ≫ (tensorFun B).map₂ (h.hom ×ₘ 𝟙 (𝟙 W)) := by
  simp only [trComp₂₁, trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  rfl

/-- `− ⊗ U_W` on an absorbing cell preceded by an isomorphism of `f`. -/
theorem trComp₂₁_whiskerRight_trans {f₁ : X ⟶ Y} (ρ' : f ≅ f₁) (z : f₁ ≫ k ≅ f') :
    trComp₂₁ (whiskerRightIso ρ' k ≪≫ z) W = whiskerRightIso (trWhisk ρ' W) (k ⊗ₘ 𝟙 W) ≪≫ trComp₂₁ z W := by
  ext
  simp only [trComp₂₁_hom', trWhisk, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- `− ⊗ U_W` on an absorbing cell preceded by an isomorphism of the moved letter. -/
theorem trComp₂₁_whiskerLeft_trans {kh : Y ⟶ Y'} (Sh : k ≅ kh) (z : f ≫ kh ≅ f') :
    trComp₂₁ (whiskerLeftIso f Sh ≪≫ z) W = whiskerLeftIso (f ⊗ₘ 𝟙 W) (trWhisk Sh W) ≪≫ trComp₂₁ z W := by
  ext
  simp only [trComp₂₁_hom', trWhisk, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [map₂_prod_id_comp, map₂_prod_id_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- `− ⊗ U_W` on the absorbing cell of a two-letter moved path: the tensorator of the path, then `zComp` of the
whiskered cells. -/
theorem trComp₂₁_zComp {Y₁ Y₂ : B} {k₁ : Y ⟶ Y₁} {k₂ : Y₁ ⟶ Y₂} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} (z₁ : f ≫ k₁ ≅ f₁)
    (z₂ : f₁ ≫ k₂ ≅ f₂) :
    trComp₂₁ (zComp z₁ z₂) W =
      whiskerLeftIso (f ⊗ₘ 𝟙 W) (tensorRightComp k₁ k₂ W).symm ≪≫ zComp (trComp₂₁ z₁ W) (trComp₂₁ z₂ W) := by
  ext
  simp only [trComp₂₁_hom', zComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat rw [map₂_prod_id_comp]
  repeat rw [map₂_prod_id_whiskerRight]
  repeat rw [map₂_prod_id_associator_inv]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- `− ⊗ U_W` on an absorbing cell of the form `α_ ≪≫ p ◁ z ≪≫ e` (the letter absorbed under a prefix `p`). -/
theorem trComp₂₁_assoc_whiskerLeft {X₀ : B} (p : X₀ ⟶ X) (z : f ≫ k ≅ f') {f'' : X₀ ⟶ Y'} (e : p ≫ f' ≅ f'') :
    trComp₂₁ (α_ p f k ≪≫ whiskerLeftIso p z ≪≫ e) W =
      whiskerRightIso (tensorRightComp p f W).symm (k ⊗ₘ 𝟙 W) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (p ⊗ₘ 𝟙 W) (trComp₂₁ z W) ≪≫ trComp₂₁ e W := by
  ext
  simp only [trComp₂₁_hom', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat rw [map₂_prod_id_comp]
  repeat rw [map₂_prod_id_whiskerLeft]
  repeat rw [map₂_prod_id_associator_hom]
  simp only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]


/-- `− ⊗ U_W` on a counit preceded by any isomorphism `e : l ≫ r ≅ l' ≫ r'` (read as a square). -/
theorem whiskerRightEquivCounit_trans {l' : P ⟶ Q} {r' : Q ⟶ P} (e : l ≫ r ≅ l' ≫ r') (ν : l' ≫ r' ≅ 𝟙 P) :
    whiskerRightEquivCounit (e ≪≫ ν) W = whiskerNatRight e (𝟙 W) ≪≫ whiskerRightEquivCounit ν W := by
  ext
  simp only [whiskerRightEquivCounit, whiskerNatRight_id_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [map₂_prod_id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- `− ⊗ U_W` on a composite of squares. -/
theorem whiskerNatRight_trans {Y₁ : B} {k₁ : Y ⟶ Y₁} {g₁ : Y₁ ⟶ Q} (n₁ : g ≫ l ≅ k₁ ≫ g₁) (n₂ : k₁ ≫ g₁ ≅ k ≫ g') :
    whiskerNatRight (n₁ ≪≫ n₂) (𝟙 W) = whiskerNatRight n₁ (𝟙 W) ≪≫ whiskerNatRight n₂ (𝟙 W) := by
  ext
  simp only [whiskerNatRight_id_hom, Iso.trans_hom, Category.assoc]
  rw [map₂_prod_id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- `− ⊗ U_W` on the square `κ ▷ l`. -/
theorem whiskerNatRight_of_whiskerRightIso {g₁ : Y ⟶ P} (κ : g ≅ g₁) :
    whiskerNatRight (whiskerRightIso κ l) (𝟙 W) = whiskerRightIso (trWhisk κ W) (l ⊗ₘ 𝟙 W) := by
  ext
  simp only [whiskerNatRight_id_hom, trWhisk, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [map₂_prod_id_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `− ⊗ U_W` on the square `g ◁ Sh`. -/
theorem whiskerNatRight_of_whiskerLeftIso {lh : P ⟶ Q} (Sh : l ≅ lh) :
    whiskerNatRight (whiskerLeftIso g Sh) (𝟙 W) = whiskerLeftIso (g ⊗ₘ 𝟙 W) (trWhisk Sh W) := by
  ext
  simp only [whiskerNatRight_id_hom, trWhisk, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [map₂_prod_id_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `− ⊗ U_W` on the associator read as a square. -/
theorem whiskerNatRight_of_associator {X₀ : B} (p : X₀ ⟶ X) (a : X ⟶ Y) (b : Y ⟶ Y') :
    whiskerNatRight (α_ p a b) (𝟙 W) =
      whiskerRightIso (tensorRightComp p a W).symm (b ⊗ₘ 𝟙 W) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (p ⊗ₘ 𝟙 W) (tensorRightComp a b W) := by
  ext
  simp only [whiskerNatRight_id_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [map₂_prod_id_associator_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `− ⊗ U_W` on an absorbing cell preceded by any isomorphism `e : f ≫ k ≅ f₁ ≫ k₁` (a square). -/
theorem trComp₂₁_trans {Y₁ : B} {f₁ : X ⟶ Y₁} {k₁ : Y₁ ⟶ Y'} (e : f ≫ k ≅ f₁ ≫ k₁) (z : f₁ ≫ k₁ ≅ f') :
    trComp₂₁ (e ≪≫ z) W = whiskerNatRight e (𝟙 W) ≪≫ trComp₂₁ z W := by
  ext
  simp only [trComp₂₁_hom', whiskerNatRight_id_hom, Iso.trans_hom, Category.assoc]
  rw [map₂_prod_id_comp]
  simp only [Iso.inv_hom_id_assoc]

/-- `− ⊗ U_W` on an absorbing cell followed by an isomorphism of the result. -/
theorem trComp₂₁_trans_iso (z : f ≫ k ≅ f') {f'' : X ⟶ Y'} (e : f' ≅ f'') :
    trComp₂₁ (z ≪≫ e) W = trComp₂₁ z W ≪≫ trWhisk e W := by
  ext
  simp only [trComp₂₁_hom', trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  rw [map₂_prod_id_comp]

/-- `− ⊗ U_W` on the right unitor read as an absorbing cell: the unit constraint and the right unitor. -/
theorem trComp₂₁_rightUnitor (p : X ⟶ Y) :
    trComp₂₁ (ρ_ p) W = whiskerLeftIso (p ⊗ₘ 𝟙 W) ((tensorFun B).mapId (Y, W)) ≪≫ ρ_ (p ⊗ₘ 𝟙 W) := by
  ext
  have h := tensorRightMerge_id_right (B := B) p W
  rw [tensorRightMerge_eq_tensorRightComp_hom] at h
  simp only [trComp₂₁_hom', Iso.trans_hom, whiskerLeftIso_hom]
  exact h

end WhiskerDistrib

section JumpShapeVariants

variable {X Y Y' P Q : B} {f : X ⟶ Y} {g : Y ⟶ P} {l : P ⟶ Q} {r : Q ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q} {f' : X ⟶ Y'}

omit [SyllepticMonoidalBicategory B] in
/-- `jumpOf_cancel_left` without the isomorphism of `g`. -/
theorem jumpOf_cancel_left' {lh : P ⟶ Q} (Sh : l ≅ lh) (ν' : lh ≫ r ≅ 𝟙 P) (n' : g ≫ lh ≅ k ≫ g') (z : f ≫ k ≅ f') :
    jumpOf (whiskerRightIso Sh r ≪≫ ν') (whiskerLeftIso g Sh ≪≫ n') z = jumpOf ν' n' z := by
  have h := jumpOf_cancel_left Sh ν' (Iso.refl g) n' z
  simpa only [whiskerRightIso_refl', Iso.refl_trans] using h

omit [SyllepticMonoidalBicategory B] in
/-- `jumpOf_cancel_right` with the moved-letter isomorphism in the other direction and without `τ`, `ρ'`. -/
theorem jumpOf_cancel_right' (ν : l ≫ r ≅ 𝟙 P) {kh : Y ⟶ Y'} (Sh : kh ≅ k) (n₁ : g ≫ l ≅ kh ≫ g')
    (z' : f ≫ kh ≅ f') :
    jumpOf ν (n₁ ≪≫ whiskerRightIso Sh g') (whiskerLeftIso f Sh.symm ≪≫ z') = jumpOf ν n₁ z' := by
  have h := jumpOf_cancel_right ν Sh.symm n₁ (Iso.refl g') (Iso.refl f) z'
  simpa only [whiskerRightIso_refl', whiskerLeftIso_refl', Iso.refl_trans, Iso.trans_refl, Iso.symm_symm_eq] using h


omit [SyllepticMonoidalBicategory B] in
theorem whiskerLeft_inv_hom_whiskerRight_assoc' {a b c d : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ≅ h) (k : c ⟶ d)
    {m : (a ⟶ d)} (rest : (f ≫ h) ≫ k ⟶ m) :
    (f ◁ η.inv) ▷ k ≫ (f ◁ η.hom) ▷ k ≫ rest = rest := by
  rw [← comp_whiskerRight_assoc, whiskerLeft_inv_hom, id_whiskerRight, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem whiskerLeft_hom_inv_whiskerRight_assoc' {a b c d : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ≅ h) (k : c ⟶ d)
    {m : (a ⟶ d)} (rest : (f ≫ g) ≫ k ⟶ m) :
    (f ◁ η.hom) ▷ k ≫ (f ◁ η.inv) ▷ k ≫ rest = rest := by
  rw [← comp_whiskerRight_assoc, whiskerLeft_hom_inv, id_whiskerRight, Category.id_comp]


end JumpShapeVariants

end
end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section TrWhiskIsoCells

theorem map₂_prod_id_iso_hom {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) (W : B) :
    (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 W)) = (trWhisk e W).hom := rfl

theorem map₂_prod_id_iso_inv {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) (W : B) :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W)) = (trWhisk e W).inv := rfl


theorem trWhisk_symm' {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') (W : B) : trWhisk h.symm W = (trWhisk h W).symm :=
  Iso.ext rfl

end TrWhiskIsoCells

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section


set_option maxHeartbeats 800000 in
/-- **S1 under `− ⊗ U_T`** (statement to be read off): the jump of `S` under the bundle, whiskered by the stacking. -/
theorem jumpUnderCellR_tensor (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderCellR T (u ⊗ t) S =
      (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ (trWhisk (tensorIdLeft u t S) T).symm ≪≫
      (trWhisk (runitInvOfTensor u t) T ▷ᵢ (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≪≫
      ((((tensorRightComp (𝟙 u ⊗ₘ runitInv t) (assocInv u t (unitObj B)) T).symm ▷ᵢ (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≪≫
      α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) (assocInv u t (unitObj B) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≪≫
      ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ◁ᵢ
      trComp₂₃
      ((assocInvNat (𝟙 u) (𝟙 t) S).symm ≪≫ (λ_ ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ≫ assocInv u t (z₁ ⊗ z₂))).symm)
      T ≪≫
      (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) (𝟙 (u ⊗ t ⊗ unitObj B) ⊗ₘ 𝟙 T)
      (((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T))).symm ≪≫
      (((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ◁ᵢ (tensorFun B).mapId (u ⊗ t ⊗ unitObj B, T) ≪≫
      ρ_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T)) ▷ᵢ
      (((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T))) ≪≫
      (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).symm ≪≫
      ((trComp₂₃ (jumpUnderCellL u t S) T ≪≫
      (α_ ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).symm ≪≫
      (((trWhisk (middleTwoUnitorRev' u t) T ▷ᵢ ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≪≫
      (tensorRightComp (runitInv u ⊗ₘ 𝟙 t) (assoc u (unitObj B) t) T).symm ▷ᵢ
      ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≪≫
      α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (unitObj B) t ⊗ₘ 𝟙 T)
      ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≪≫
      ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      trComp₂₃
      ((assocNat (𝟙 u) S (𝟙 t)).symm ≪≫
      (λ_ (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t)).symm)
      T ≪≫
      (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (𝟙 ((u ⊗ unitObj B) ⊗ t) ⊗ₘ 𝟙 T)
      ((((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T))).symm ≪≫
      (((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      (tensorFun B).mapId ((u ⊗ unitObj B) ⊗ t, T) ≪≫
      ρ_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)) ▷ᵢ
      ((((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T))) ≪≫
      (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).symm ≪≫
      ((trComp₂₃ (jumpUnderCellR t u S) T ≪≫
      (α_ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).symm ≪≫
      trComp₂₃
      (jumpOf (assocUnit (z₁ ⊗ z₂) u t).symm (assocNat S (𝟙 u) (𝟙 t))
      (lunitInvTensor' u t).symm)
      T ▷ᵢ
      ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≪≫
      α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T)
      (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T))
      ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T)
      ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      tensorRightComp (assocInv (z₁ ⊗ z₂) u t) (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)
      T) ▷ᵢ
      (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ≪≫
      α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T)
      (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫
      (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T))
      (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      tensorRightComp (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t))
      (assoc u (z₁ ⊗ z₂) t) T) ▷ᵢ
      ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ≪≫
      α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T)
      (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫
      ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t ⊗ₘ
      𝟙 T))
      ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)
      ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      tensorRightComp
      ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t)
      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) T) ▷ᵢ
      (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≪≫
      α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T)
      (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫
      (((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫
      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ
      𝟙 T))
      (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      (((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫
      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ
      𝟙 T)
      (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      tensorRightComp
      (((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫
      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t))
      (assocInv u t (z₁ ⊗ z₂)) T) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ
      ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ᵢ
      (trWhisk
      (hexRVar₁ (z₁ ⊗ z₂) u t ≪⊗≫
      Iso.refl
      ((((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫
      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t)) ≫
      assocInv u t (z₁ ⊗ z₂)))
      T).symm) ≪≫
      (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ᵢ trWhisk (tensorIdRight S u t) T ▷ᵢ (braid (z₁ ⊗ z₂) (u ⊗ t) ⊗ₘ 𝟙 T) := by
  conv_lhs =>
    rw [jumpUnderCellR_eq_jumpOf, syllepsis_tensor_var₁, syllepsisVar₁Split_eq_nuComp, braidNat_id_tensor_eq_iso,
      braidUnitInvZeta_tensor, braidUnitInvZetaSplit_eq_zComp]
    rw [whiskerRightEquivCounit_trans, whiskerNatRight_of_whiskerRightIso, whiskerRightEquivCounit_trans,
      whiskerNatRight_of_whiskerLeftIso, whiskerRightEquivCounit_nuComp, whiskerRightEquivCounit_nuComp,
      whiskerRightEquivCounit_nuComp, whiskerRightEquivCounit_nuComp]
    rw [whiskerNatRight_trans, whiskerNatRight_of_whiskerRightIso, whiskerNatRight_trans,
      whiskerNatRight_of_whiskerLeftIso, whiskerNatRight_trans, whiskerNatRight_compNat, whiskerNatRight_compNat,
      whiskerNatRight_compNat, whiskerNatRight_compNat, whiskerNatRight_trans, whiskerNatRight_of_whiskerRightIso,
      whiskerNatRight_of_whiskerLeftIso]
    simp only [trWhisk_symm']
    rw [trComp₂₁_trans, whiskerNatRight_of_whiskerRightIso, trComp₂₁_trans, whiskerNatRight_of_whiskerLeftIso,
      trComp₂₁_zComp, trComp₂₁_zComp, trComp₂₁_zComp, trComp₂₁_zComp, trComp₂₁_assoc_whiskerLeft, trComp₂₁_rightUnitor,
      trComp₂₁_trans, whiskerNatRight_of_whiskerRightIso, trComp₂₁_assoc_whiskerLeft, trComp₂₁_rightUnitor]
    rw [jumpOf_cancel_left, jumpOf_pull_kappa, jumpOf_cancel_right, jumpOf_pull_tau, jumpOf_pull_rho, jumpOf_pull_nu]
    rw [jumpOf_cancel_left', jumpOf_pull_nu, jumpOf_cancel_right', jumpOf_comp]
    rw [jumpOf_cancel_left', jumpOf_pull_nu, jumpOf_cancel_right', jumpOf_comp]
    rw [jumpOf_cancel_left', jumpOf_pull_nu, jumpOf_cancel_right', jumpOf_comp]
    rw [jumpOf_cancel_left', jumpOf_pull_nu, jumpOf_cancel_right', jumpOf_comp]
    rw [jumpOf_pull_rho, jumpOf_whiskerLeft, ← trComp₂₃_jumpOf, jumpOf_assoc_mate]
    rw [jumpOf_pull_rho, jumpOf_pull_rho, jumpOf_whiskerLeft,
      ← trComp₂₃_jumpOf T (assocCounit u (z₁ ⊗ z₂) t) (assocInvNat (𝟙 u) S (𝟙 t)) (assocUnit u (unitObj B) t).symm,
      jumpOf_assocInv_mate]
    rw [← trComp₂₃_jumpOf, ← trComp₂₃_jumpOf,
      ← trComp₂₃_jumpOf T (assocUnit (z₁ ⊗ z₂) u t).symm (assocNat S (𝟙 u) (𝟙 t)) (lunitInvTensor' u t).symm,
      ← jumpUnderCellL_eq_jumpOf, ← jumpUnderCellR_eq_jumpOf]
    simp only [Iso.symm_symm_eq]

/-! ### The pseudonaturality of `a` at `(U_u, a ≫ b, U_T)` is the pasting of the factors' squares -/

/-- `a_{(U_u, a ⊙ b, U_T)}` is `a_{(U_u,a,U_T)}` pasted with `a_{(U_u,b,U_T)}`, through the tensorators of `U_u ⊗ −`
and `− ⊗ U_T` (`assocNat_comp` at identities, the unit laws of `⊗` absorbed). -/
theorem assocNat_id_comp_id (u : B) {Y Z W : B} (a : Y ⟶ Z) (b : Z ⟶ W) (T : B) :
    assocNat (𝟙 u) (a ≫ b) (𝟙 T) =
      whiskerRightIso (trWhisk (tensorLeftComp u a b).symm T ≪≫
          (tensorRightComp (𝟙 u ⊗ₘ a) (𝟙 u ⊗ₘ b) T).symm) (assoc u W T) ≪≫
        squarePaste (assocNat (𝟙 u) a (𝟙 T)) (assocNat (𝟙 u) b (𝟙 T)) ≪≫
        whiskerLeftIso (assoc u Y T)
          (tensorLeftComp u (a ⊗ₘ 𝟙 T) (b ⊗ₘ 𝟙 T) ≪≫ tlWhisk u (tensorRightComp a b T)) := by
  have N := assocNat_natural (B := B) (λ_ (𝟙 u)).hom (𝟙 (a ≫ b)) (λ_ (𝟙 T)).hom
  have H := assocNat_comp (B := B) (𝟙 u) (𝟙 u) a b (𝟙 T) (𝟙 T)
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, trWhisk, tlWhisk, tensorLeftComp,
    tensorRightComp, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.trans_inv, Iso.symm_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [H] at N
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp, Iso.trans_inv, 
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv] at N
  let Λ : ((𝟙 u ≫ 𝟙 u) ⊗ₘ (a ≫ b)) ⊗ₘ (𝟙 T ≫ 𝟙 T) ≅ (𝟙 u ⊗ₘ (a ≫ b)) ⊗ₘ 𝟙 T :=
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)) (Iso.refl (a ≫ b)))) (λ_ (𝟙 T)))
  have hΛ : Λ.hom = (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 u)).hom ×ₘ 𝟙 (a ≫ b)) ×ₘ (λ_ (𝟙 T)).hom) := rfl
  have hA : (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 u)).hom ×ₘ 𝟙 (a ≫ b)) ×ₘ (λ_ (𝟙 T)).hom) ≫
      (tensorFun B).map₂ (((tensorFun B).map₂ ((λ_ (𝟙 u)).inv ×ₘ 𝟙 (a ≫ b)) ≫
        ((tensorFun B).mapComp (𝟙 u ×ₘ a) (𝟙 u ×ₘ b)).hom) ×ₘ 𝟙 (𝟙 T)) ≫
      (tensorFun B).map₂ (𝟙 ((𝟙 u ⊗ₘ a) ≫ (𝟙 u ⊗ₘ b)) ×ₘ (λ_ (𝟙 T)).inv) =
      (tensorFun B).map₂ ((((tensorFun B).mapComp (𝟙 u ×ₘ a) (𝟙 u ×ₘ b)).hom ×ₘ 𝟙 (𝟙 T ≫ 𝟙 T) :
        (((𝟙 u ≫ 𝟙 u) ⊗ₘ (a ≫ b)) ×ₘ (𝟙 T ≫ 𝟙 T)) ⟶ (((𝟙 u ⊗ₘ a) ≫ (𝟙 u ⊗ₘ b)) ×ₘ (𝟙 T ≫ 𝟙 T)))) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only []
      simp
      rw [← PrelaxFunctor.map₂_comp_assoc]
      have : ((ρ_ (𝟙 u)).hom ×ₘ 𝟙 (a ≫ b)) ≫ ((ρ_ (𝟙 u)).inv ×ₘ 𝟙 (a ≫ b)) = 𝟙 _ :=
        Prod.ext (by simp) (by simp)
      rw [this, PrelaxFunctor.map₂_id, Category.id_comp]
    · simp
  have hB : (tensorFun B).map₂ ((λ_ (𝟙 u)).hom ×ₘ 𝟙 ((a ⊗ₘ 𝟙 T) ≫ (b ⊗ₘ 𝟙 T))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 u) ×ₘ (((tensorFun B).mapComp (a ×ₘ 𝟙 T) (b ×ₘ 𝟙 T)).inv ≫
        (tensorFun B).map₂ (𝟙 (a ≫ b) ×ₘ (λ_ (𝟙 T)).hom))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 u ≫ 𝟙 u) ×ₘ ((tensorFun B).mapComp (a ×ₘ 𝟙 T) (b ×ₘ 𝟙 T)).inv :
        ((𝟙 u ≫ 𝟙 u) ×ₘ ((a ⊗ₘ 𝟙 T) ≫ (b ⊗ₘ 𝟙 T))) ⟶ ((𝟙 u ≫ 𝟙 u) ×ₘ ((a ≫ b) ⊗ₘ (𝟙 T ≫ 𝟙 T))))) ≫
        (tensorFun B).map₂ ((λ_ (𝟙 u)).hom ×ₘ (tensorFun B).map₂ (𝟙 (a ≫ b) ×ₘ (λ_ (𝟙 T)).hom)) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [← cancel_epi (Λ.hom ▷ assoc u W T), hΛ, N]
  simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp]
  rw [reassoc_of% hA, hB]

/-! ### The tl/tr swap: `(U_u ⊗ J) ⊗ U_T` against `U_u ⊗ (J ⊗ U_T)` through the associator's square -/

/-- **(M8)** A two-to-three rewriting `J` whiskered by `U_u ⊗ −` then `− ⊗ U_T`, transported along the square
`a_{(U_u, a' ⊙ b' ⊙ c', U_T)}`, equals the square `a_{(U_u, a ⊙ b, U_T)}` followed by `J` whiskered by `− ⊗ U_T` then
`U_u ⊗ −`; the tensorators `tensorRightComp₃`, `tensorLeftComp₃` (and their 2-cell forms) mediate between the whiskered
composites and the composite whiskered (`assocNat_natural` at the 2-cell `J`). The squares split along the letters by
`assocNat_id_comp_id`. -/
theorem tl_tr_swap₂₃ (u : B) {Y Z W Z₁' Z₂' : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'}
    {c' : Z₂' ⟶ W} (J : a ≫ b ≅ a' ≫ b' ≫ c') (T : B) :
    whiskerRightIso (trComp₂₃ (tlComp₂₃ u J) T ≪≫ tensorRightComp₃ (𝟙 u ⊗ₘ a') (𝟙 u ⊗ₘ b') (𝟙 u ⊗ₘ c') T ≪≫
          trWhisk (tensorLeftComp₃ u a' b' c') T) (assoc u W T) ≪≫
        assocNat (𝟙 u) (a' ≫ b' ≫ c') (𝟙 T) ≪≫
        whiskerLeftIso (assoc u Y T) (tlWhisk u (tensorRightComp₃ a' b' c' T).symm ≪≫
          (tensorLeftComp₃ u (a' ⊗ₘ 𝟙 T) (b' ⊗ₘ 𝟙 T) (c' ⊗ₘ 𝟙 T)).symm) =
      whiskerRightIso (tensorRightComp (𝟙 u ⊗ₘ a) (𝟙 u ⊗ₘ b) T ≪≫ trWhisk (tensorLeftComp u a b) T) (assoc u W T) ≪≫
        assocNat (𝟙 u) (a ≫ b) (𝟙 T) ≪≫
        whiskerLeftIso (assoc u Y T) (tlWhisk u (tensorRightComp a b T).symm ≪≫
          (tensorLeftComp u (a ⊗ₘ 𝟙 T) (b ⊗ₘ 𝟙 T)).symm ≪≫ tlComp₂₃ u (trComp₂₃ J T)) := by
  have N := assocNat_natural (B := B) (𝟙 (𝟙 u)) J.hom (𝟙 (𝟙 T))
  rw [map₂_id_prod_iso_hom u J, map₂_prod_id_iso_hom (tlWhisk u J) T, map₂_prod_id_iso_hom J T,
    map₂_id_prod_iso_hom u (trWhisk J T)] at N
  ext
  simp only [trComp₂₃, tlComp₂₃, tensorRightComp₃, tensorLeftComp₃, trWhisk, tlWhisk, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  repeat rw [map₂_prod_id_comp]
  repeat rw [map₂_id_prod_comp]
  repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_id_prod_whiskerLeft])
  repeat (first | rw [map₂_id_prod_iso_hom] | rw [map₂_id_prod_iso_inv] | rw [map₂_prod_id_iso_hom] |
    rw [map₂_prod_id_iso_inv])
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, 
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_whiskerRight_assoc']
  rw [reassoc_of% N]

end
end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section TensorWhiskIsoDistrib

/-! ### `U_W ⊗ −` and `− ⊗ U_W` on isomorphisms, at the isomorphism level -/

section WhiskIsoDistrib

variable (W : B)

theorem trWhisk_trans' {Y Z : B} {x y z : Y ⟶ Z} (e : x ≅ y) (f : y ≅ z) :
    trWhisk (e ≪≫ f) W = trWhisk e W ≪≫ trWhisk f W := by
  ext; simp only [trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact map₂_prod_id_comp W e.hom f.hom

theorem trWhisk_whiskerRightIso {X' Y' Z : B} {x x' : X' ⟶ Y'} (e : x ≅ x') (y : Y' ⟶ Z) :
    trWhisk (whiskerRightIso e y) W =
      (tensorRightComp x y W).symm ≪≫ whiskerRightIso (trWhisk e W) (y ⊗ₘ 𝟙 W) ≪≫ tensorRightComp x' y W := by
  ext; simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact map₂_prod_id_whiskerRight W e.hom y

theorem trWhisk_whiskerLeftIso {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (e : y ≅ y') :
    trWhisk (whiskerLeftIso x e) W =
      (tensorRightComp x y W).symm ≪≫ whiskerLeftIso (x ⊗ₘ 𝟙 W) (trWhisk e W) ≪≫ tensorRightComp x y' W := by
  ext; simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact map₂_prod_id_whiskerLeft W x e.hom

theorem trWhisk_associator {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    trWhisk (α_ f g h) W =
      (tensorRightComp (f ≫ g) h W).symm ≪≫ whiskerRightIso (tensorRightComp f g W).symm (h ⊗ₘ 𝟙 W) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 W) (tensorRightComp g h W) ≪≫ tensorRightComp f (g ≫ h) W := by
  ext; simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact map₂_prod_id_associator_hom W f g h


/-- `U_W ⊗ −` on a two-to-three rewriting, through `tlComp₂₃` and the tensorators. -/
theorem tlWhisk_eq_tlComp₂₃ {Y Z Z₁' Z₂' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b' ≫ c') :
    tlWhisk W h = (tensorLeftComp W a b).symm ≪≫ tlComp₂₃ W h ≪≫ tensorLeftComp₃ W a' b' c' := by
  ext; simp [tlComp₂₃]


-- `whiskerLeftIso_trans'`, `whiskerRightIso_trans'`: SlotUnitForms.lean (library).

end WhiskIsoDistrib

end TensorWhiskIsoDistrib

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section


/-- **(M8')** A two-to-three rewriting `J` whiskered by `− ⊗ U_t` then `− ⊗ U_T`, transported along the square
`a_{(a' ⊙ b' ⊙ c', U_t, U_T)}` and the unit constraint `U_t ⊗ U_T ≅ U_{t ⊗ T}`, equals the square `a_{(a ⊙ b, U_t, U_T)}`
with the unit constraint followed by `J` whiskered by `− ⊗ U_{t ⊗ T}` (`assocNat_natural` at `J`, `tensorIdRight_natural`). -/
theorem tr_tr_assoc₂₃ {Y Z W Z₁' Z₂' : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ W}
    (J : a ≫ b ≅ a' ≫ b' ≫ c') (t T : B) :
    whiskerRightIso (trComp₂₃ (trComp₂₃ J t) T ≪≫ tensorRightComp₃ (a' ⊗ₘ 𝟙 t) (b' ⊗ₘ 𝟙 t) (c' ⊗ₘ 𝟙 t) T ≪≫
          trWhisk (tensorRightComp₃ a' b' c' t) T) (assoc W t T) ≪≫
        assocNat (a' ≫ b' ≫ c') (𝟙 t) (𝟙 T) ≪≫
        whiskerLeftIso (assoc Y t T) (tensorIdRight (a' ≫ b' ≫ c') t T ≪≫
          (tensorRightComp₃ a' b' c' (t ⊗ T)).symm) =
      whiskerRightIso (tensorRightComp (a ⊗ₘ 𝟙 t) (b ⊗ₘ 𝟙 t) T ≪≫ trWhisk (tensorRightComp a b t) T) (assoc W t T) ≪≫
        assocNat (a ≫ b) (𝟙 t) (𝟙 T) ≪≫
        whiskerLeftIso (assoc Y t T) (tensorIdRight (a ≫ b) t T ≪≫ (tensorRightComp a b (t ⊗ T)).symm ≪≫
          trComp₂₃ J (t ⊗ T)) := by
  have N := assocNat_natural (B := B) J.hom (𝟙 (𝟙 t)) (𝟙 (𝟙 T))
  have hid : (tensorFun B).map₂ (𝟙 (𝟙 t) ×ₘ 𝟙 (𝟙 T)) = 𝟙 (𝟙 t ⊗ₘ 𝟙 T) := by
    rw [← prod_id]; exact (tensorFun B).map₂_id _
  have hR : (tensorFun B).map₂ (J.hom ×ₘ 𝟙 (𝟙 t ⊗ₘ 𝟙 T)) =
      (tensorIdRight (a ≫ b) t T).hom ≫ (trWhisk J (t ⊗ T)).hom ≫ (tensorIdRight (a' ≫ b' ≫ c') t T).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact tensorIdRight_natural J.hom t T
  rw [hid, hR, map₂_prod_id_iso_hom J t, map₂_prod_id_iso_hom (trWhisk J t) T] at N
  ext
  simp only [trComp₂₃, tensorRightComp₃, trWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  repeat rw [map₂_prod_id_comp]
  repeat rw [map₂_prod_id_whiskerLeft]
  repeat (first | rw [map₂_prod_id_iso_hom] | rw [map₂_prod_id_iso_inv])
  simp only [comp_whiskerRight, Category.assoc, 
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_whiskerRight_assoc']
  rw [reassoc_of% N]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]

/-! ### The bundle jump (L1): two jumps and a stacked merge = the jump of the bundle
`U_u ⊗ (U_t ⊗ ins_T S)` → jump under `t`, jump under `u`, `mergeUnder₂` equals: rebracket to `a• ⊙ (U_{u⊗t} ⊗ ins_T S) ⊙ a`
(`bundleBook₁`), the jump under the bundle `u ⊗ t` (`jumpUnderStrand (u ⊗ t)`), `a•` past the insertion and the
rebracketing of the crossing to the stacked block (`bundleBook₂`). Inputs: `syllepsis_tensor_left` (L1a) for `ν`,
`hexSVar₁_isModif` for `b_{(U,S)}`, `braidUnitZeta_tensor` for `ζ`; the rest is bookkeeping. -/

/-- `U_u ⊗ (U_t ⊗ s) ≅ a•_{u,t,T} ⊙ (U_{u⊗t} ⊗ s) ⊙ a` for `s = ins_T S`: the counit of `a`, the naturality of `a` at
`(U_u, U_t, s)` and the unit constraint `U_u ⊗ U_t ≅ U_{u⊗t}`. -/
def bundleBook₁ (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    𝟙 u ⊗ₘ (𝟙 t ⊗ₘ srcIns T S) ≅
      assocInv u t T ≫ ((𝟙 (u ⊗ t) ⊗ₘ srcIns T S) ≫ assoc u t (z₁ ⊗ (z₂ ⊗ T))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit u t T).symm (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ srcIns T S)) ≪⊗≫
    whiskerLeftIso (assocInv u t T) ((assocNat (𝟙 u) (𝟙 t) (srcIns T S)).symm ≪≫
      whiskerRightIso (tensorIdLeft u t (srcIns T S)) (assoc u t (z₁ ⊗ (z₂ ⊗ T))))

/-! ### L1, Stage I in square form: the pre-letters under the bundle

Every move of `jumpUnderStrand (u ⊗ t) T S` is compared with the corresponding move of `U_u ⊗ jumpUnderStrand t T S`
through squares `a_{u,t,·} ⊙ (tu-word) ≅ (ut-word) ⊙ a_{u,t,·}` whose vertical sides are the associators
(`IsModif`, with the words horizontal); `IsModif.comp`, `.whiskerLeft`, `.whiskerRight` paste the pieces. -/

section StageI

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The square of the letter `(U_t ⊗ S) ⊗ U_T` under the bundle, between the two pentagon sources. -/
def sqMidS : ((assoc u t (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc u (t ⊗ unitObj B) T) ≫ (𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)) ≅
    ((𝟙 (u ⊗ t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ ((assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc u (t ⊗ (z₁ ⊗ z₂)) T) :=
  squarePaste (whiskerNatRight (slotKappa u t S) (𝟙 T)).symm (assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)).symm

/-- The square of the insertion `ins_T S` under the bundle. -/
abbrev sqIns : assoc u t T ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ srcIns T S)) ≅
    (𝟙 (u ⊗ t) ⊗ₘ srcIns T S) ≫ assoc u t (z₁ ⊗ (z₂ ⊗ T)) :=
  (slotKappa u t (srcIns T S)).symm

/-- The square after the split into the three letters. -/
abbrev sqSplit := compNat (slotKappa u t (lunitInv T)).symm
  (compNat (slotKappa u t (S ⊗ₘ 𝟙 T)).symm (slotKappa u t (assoc z₁ z₂ T)).symm)

/-- The square after `middleTwoUnitorRev'`. -/
abbrev sqAfterUnit := compNat (sqRunitInv u t T) (compNat (pentSq u t (unitObj B) T)
  (compNat (slotKappa u t (S ⊗ₘ 𝟙 T)).symm (slotKappa u t (assoc z₁ z₂ T)).symm))

/-- The square after the `assocNat` letter: the state before the jump. -/
abbrev sqPre := compNat (sqRunitInv u t T) (compNat (sqMidS u t T S)
  (compNat (pentSq u t (z₁ ⊗ z₂) T) (slotKappa u t (assoc z₁ z₂ T)).symm))

/-- `slotKappa` of a composite is the pasting of the two `slotKappa`s, as a modification: the two splittings
(`tensorLeftComp` under the bundle, `tensorLeftComp` under `y₂` then under `y₁`) satisfy the axiom. -/
theorem slotKappa_comp_isModif (y₁ y₂ : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    IsModif (slotKappa y₁ y₂ (G₁ ≫ G₂)).symm (compNat (slotKappa y₁ y₂ G₁).symm (slotKappa y₁ y₂ G₂).symm)
      (tlWhisk y₁ (tensorLeftComp y₂ G₁ G₂).symm ≪≫ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ G₁) (𝟙 y₂ ⊗ₘ G₂)).symm).hom
      (tensorLeftComp (y₁ ⊗ y₂) G₁ G₂).symm.hom := by
  unfold IsModif
  rw [slotKappa_comp]
  simp only [compNat_hom, squarePaste, tlComp₂₁, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, 
    tlWhisk_symm, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- Piece 1: the split of the insertion into its three letters (`slotKappa` of a composite is the pasting). -/
theorem stageI_split :
    IsModif (sqIns u t T S) (sqSplit u t T S)
      (tlWhisk u (tensorLeftComp₃ t (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪≫
        (tensorLeftComp₃ u (𝟙 t ⊗ₘ lunitInv T) (𝟙 t ⊗ₘ (S ⊗ₘ 𝟙 T)) (𝟙 t ⊗ₘ assoc z₁ z₂ T)).symm).hom
      (tensorLeftComp₃ (u ⊗ t) (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm.hom := by
  have h := (slotKappa_comp_isModif u t (lunitInv T) ((S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)).comp
    ((slotKappa_comp_isModif u t (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).whiskerLeft (slotKappa u t (lunitInv T)).symm)
  have e₁ : (tlWhisk u (tensorLeftComp₃ t (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪≫
      (tensorLeftComp₃ u (𝟙 t ⊗ₘ lunitInv T) (𝟙 t ⊗ₘ (S ⊗ₘ 𝟙 T)) (𝟙 t ⊗ₘ assoc z₁ z₂ T)).symm).hom =
      (tlWhisk u (tensorLeftComp t (lunitInv T) ((S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)).symm ≪≫
        (tensorLeftComp u (𝟙 t ⊗ₘ lunitInv T) (𝟙 t ⊗ₘ ((S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T))).symm).hom ≫
      (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunitInv T)) ◁ (tlWhisk u (tensorLeftComp t (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪≫
        (tensorLeftComp u (𝟙 t ⊗ₘ (S ⊗ₘ 𝟙 T)) (𝟙 t ⊗ₘ assoc z₁ z₂ T)).symm).hom := by
    simp only [tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      tlWhisk_symm, tlWhisk_trans, tlWhisk_whiskerLeftIso, Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc]
  have e₂ : (tensorLeftComp₃ (u ⊗ t) (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm.hom =
      (tensorLeftComp (u ⊗ t) (lunitInv T) ((S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)).symm.hom ≫
      (𝟙 (u ⊗ t) ⊗ₘ lunitInv T) ◁ (tensorLeftComp (u ⊗ t) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm.hom := by
    simp [tensorLeftComp₃]
  rw [e₁, e₂]
  exact h

/-- Piece 3: the `assocNat` letter under the bundle (`pentagonator_isModif_unit_unit` in square form). -/
theorem stageI_assocNat :
    IsModif (compNat (pentSq u t (unitObj B) T) (slotKappa u t (S ⊗ₘ 𝟙 T)).symm)
      (compNat (sqMidS u t T S) (pentSq u t (z₁ ⊗ z₂) T))
      (tlComp₂₂ u (assocNat (𝟙 t) S (𝟙 T)).symm).hom (assocNat (𝟙 (u ⊗ t)) S (𝟙 T)).symm.hom := by
  have key : IsModif (compNat (sqMidS u t T S) (pentSq u t (z₁ ⊗ z₂) T))
      (compNat (pentSq u t (unitObj B) T) (slotKappa u t (S ⊗ₘ 𝟙 T)).symm)
      (whiskerNatLeft (𝟙 u) (assocNat (𝟙 t) S (𝟙 T))).hom (assocNat (𝟙 (u ⊗ t)) S (𝟙 T)).hom := by
    have h := (pentagonator_isModif_unit_unit u t S T).eq
    simp only [compNat_hom, Category.assoc, whiskerLeft_comp] at h
    have h' : ((𝟙 (u ⊗ t) ⊗ₘ S) ⊗ₘ 𝟙 T) ◁ (pentagonator u t (z₁ ⊗ z₂) T).hom ≫
        (α_ _ _ _).inv ≫ (assocNat (𝟙 (u ⊗ t)) S (𝟙 T)).hom ▷ assoc u t ((z₁ ⊗ z₂) ⊗ T) =
        ((α_ _ _ _).inv ≫ (whiskerNatRight (slotKappa u t S) (𝟙 T)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (α_ _ _ _).inv ≫ _ ◁ ((assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)).hom ▷ _) ≫ _ ◁ (α_ _ _ _).hom ≫
          _ ◁ (_ ◁ (whiskerNatLeft (𝟙 u) (assocNat (𝟙 t) S (𝟙 T))).hom) ≫ _ ◁ (α_ _ _ _).inv ≫
          (α_ _ _ _).inv ≫ (pentagonator u t (unitObj B) T).hom ▷ _) ≫
          (α_ _ _ _).hom ≫ _ ◁ (slotKappa u t (S ⊗ₘ 𝟙 T)).inv ≫ (α_ _ _ _).inv := by
      rw [← h]; simp
    unfold IsModif
    simp only [compNat_hom, sqMidS, squarePaste, pentSq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    rw [h']
    simp only [Category.assoc]
    simp only [← Category.assoc]
    rw [cancel_mono, cancel_mono, cancel_mono, cancel_mono]
    simp only [Category.assoc]
    rw [← IsIso.inv_comp_eq, ← IsIso.inv_comp_eq, ← IsIso.inv_comp_eq, ← IsIso.inv_comp_eq, ← IsIso.inv_comp_eq,
      ← IsIso.inv_comp_eq, ← IsIso.inv_comp_eq, ← IsIso.inv_comp_eq]
    simp only [IsIso.Iso.inv_inv, IsIso.Iso.inv_hom, inv_whiskerLeft, inv_whiskerRight]
    bicategory
  have := key.symm
  rw [whiskerNatLeft_id_eq] at this
  simpa only [tlComp₂₂_symm, Iso.symm_hom] using this

/-- The move above of Stage I, as printed from the pasting. -/
def stageIMoveUt :=
  (tensorLeftComp₃ (u ⊗ t) (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm.hom ≫
          (middleTwoUnitorRev' (u ⊗ t) T).hom ▷ ((𝟙 (u ⊗ t) ⊗ₘ (S ⊗ₘ 𝟙 T)) ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫
          (α_ _ _ _).hom ≫ (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (α_ _ _ _).inv ≫
          (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ ((assocNat (𝟙 (u ⊗ t)) S (𝟙 T)).symm.hom ▷ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫
          (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (α_ _ _ _).hom

/-- The three pre-letter pieces pasted: the square of the insertion against the square before the jump, with the
`u ⊗ t`-moves `tensorLeftComp₃⁻¹`, `middleTwoUnitorRev'`, `assocNat⁻¹` above and their `t`-under-`u` versions below
(associators of `compNat` re-nest between the pieces). -/
theorem stageI_isModif :
    IsModif (sqIns u t T S) (sqPre u t T S)
      (stageIMoveTu u t T S) (stageIMoveUt u t T S) :=
  (stageI_split u t T S).comp
    (((stageI_unit u t T).whiskerRight
        (compNat (slotKappa u t (S ⊗ₘ 𝟙 T)).symm (slotKappa u t (assoc z₁ z₂ T)).symm)).comp
      ((IsModif.associator (sqRunitInv u t T) (pentSq u t (unitObj B) T) _).comp
        (((IsModif.associator_inv (pentSq u t (unitObj B) T) (slotKappa u t (S ⊗ₘ 𝟙 T)).symm
            (slotKappa u t (assoc z₁ z₂ T)).symm).whiskerLeft (sqRunitInv u t T)).comp
          ((((stageI_assocNat u t T S).whiskerRight (slotKappa u t (assoc z₁ z₂ T)).symm).whiskerLeft
              (sqRunitInv u t T)).comp
            ((IsModif.associator (sqMidS u t T S) (pentSq u t (z₁ ⊗ z₂) T)
              (slotKappa u t (assoc z₁ z₂ T)).symm).whiskerLeft (sqRunitInv u t T))))))

end StageI

/-! ### From squares with the associators vertical to their books -/

section Book

variable {X Y Z Z' : B}

/-- A modification between squares with the associators vertical is an equation between their books:
`book n ⊙ (a• ◁ θ' ▷ a') = θ ⊙ book n'`. -/
theorem IsModif.book_eq {s s' : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')} {t t' : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'}
    {n : assoc X Y Z ≫ s ≅ t ≫ assoc X Y Z'} {n' : assoc X Y Z ≫ s' ≅ t' ≫ assoc X Y Z'} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif n n' θ θ') :
    (c5_bookOf n).hom ≫ assocInv X Y Z ◁ (θ' ▷ assoc X Y Z') = θ ≫ (c5_bookOf n').hom := by
  simp only [c5_bookOf, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp, ← h.eq, whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- The iso form of `IsModif.book_eq`. -/
theorem IsModif.book_trans {s s' : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')} {t t' : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'}
    {n : assoc X Y Z ≫ s ≅ t ≫ assoc X Y Z'} {n' : assoc X Y Z ≫ s' ≅ t' ≫ assoc X Y Z'} {θ : s ≅ s'} {θ' : t ≅ t'}
    (h : IsModif n n' θ.hom θ'.hom) :
    c5_bookOf n ≪≫ whiskerLeftIso (assocInv X Y Z) (whiskerRightIso θ' (assoc X Y Z')) = θ ≪≫ c5_bookOf n' :=
  Iso.ext (IsModif.book_eq h)

/-- `bundleBook₁` is the book of the square of the insertion. -/
theorem bundleBook₁_eq_bookOf (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    bundleBook₁ u t T S = c5_bookOf (sqIns u t T S) := by
  ext; simp [bundleBook₁, c5_bookOf, slotKappa, bicategoricalIsoComp]

end Book

/-! ### Stage II toolkit: the squares of the middle letters and of the first letters under the bundle -/

section SquareFamilies

variable (u t T : B)

/-- `sqMid` is natural in the letter: a 2-cell `e : X ≅ X'` gives the modification `U_u ⊗ (e ⊗ U_T)` / `(U_u ⊗ e) ⊗ U_T`. -/
theorem sqMid_isModif {t t' : B} {X X' : t ⟶ t'} (e : X ≅ X') :
    IsModif (sqMid u T X) (sqMid u T X') (tlWhisk u (trWhisk e T)).hom (trWhisk (tlWhisk u e) T).hom := by
  unfold IsModif
  have h := assocNat_natural (𝟙 (𝟙 u)) e.hom (𝟙 (𝟙 T))
  simp only [sqMid, Iso.symm_hom, tlWhisk, trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← cancel_mono (assocNat (𝟙 u) X' (𝟙 T)).hom, ← cancel_epi (assocNat (𝟙 u) X (𝟙 T)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact h.symm

/-- `sqMid` of a composite is the pasting of the two squares, the two splittings being the modification. -/
theorem sqMid_comp {t t' t'' : B} (X : t ⟶ t') (Y : t' ⟶ t'') :
    IsModif (sqMid u T (X ≫ Y)) (compNat (sqMid u T X) (sqMid u T Y))
      (tlWhisk u (tensorRightComp X Y T).symm ≪≫ (tensorLeftComp u (X ⊗ₘ 𝟙 T) (Y ⊗ₘ 𝟙 T)).symm).hom
      (trWhisk (tensorLeftComp u X Y).symm T ≪≫ (tensorRightComp (𝟙 u ⊗ₘ X) (𝟙 u ⊗ₘ Y) T).symm).hom := by
  refine IsModif.of_conj_sides _ _ ?_
  have hc : compNat (sqMid u T X) (sqMid u T Y) =
      (squarePaste (assocNat (𝟙 u) X (𝟙 T)) (assocNat (𝟙 u) Y (𝟙 T))).symm := by
    rw [← Iso.symm_symm_eq (compNat (sqMid u T X) (sqMid u T Y)), compNat_symm_eq_squarePaste]
    simp only [sqMid, Iso.symm_symm_eq]
  rw [hc]
  simp only [sqMid]
  rw [assocNat_id_comp_id]
  ext
  simp [tlWhisk_symm]

/-- `sqLeft` is natural in the letter: `e : X ≅ X'` gives the modification `e ⊗ U_{t⊗T}` / `(e ⊗ U_t) ⊗ U_T`. -/
theorem sqLeft_isModif {u u' : B} {X X' : u ⟶ u'} (e : X ≅ X') :
    IsModif (sqLeft t T X) (sqLeft t T X') (trWhisk e (t ⊗ T)).hom (trWhisk (trWhisk e t) T).hom := by
  unfold IsModif
  have h := assocNat_natural e.hom (𝟙 (𝟙 t)) (𝟙 (𝟙 T))
  have h3 : (tensorFun B).map₂ (𝟙 (𝟙 t) ×ₘ 𝟙 (𝟙 T)) = 𝟙 (𝟙 t ⊗ₘ 𝟙 T) := by rw [← PrelaxFunctor.map₂_id]; rfl
  rw [h3] at h
  have h' := tensorIdRight_natural e.hom t T
  have h1 : (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (t ⊗ T))) ≫ (tensorIdRight X' t T).inv =
      (tensorIdRight X t T).inv ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 t ⊗ₘ 𝟙 T)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h', Iso.inv_hom_id_assoc]
  have h2 : (assocNat X (𝟙 t) (𝟙 T)).inv ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 t)) ×ₘ 𝟙 (𝟙 T)) ▷
        assoc u' t T =
      assoc u t T ◁ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 t ⊗ₘ 𝟙 T)) ≫ (assocNat X' (𝟙 t) (𝟙 T)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [sqLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [h2, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h1]

/-- The tensorator of `− ⊗ U_t ⊗ U_T` at a composite, as it appears on the left edge of `transport_comp_assoc`. -/
theorem trComp_tensorRightComp_symm {u u' u'' : B} (X : u ⟶ u') (Y : u' ⟶ u'') :
    (tensorRightComp (X ⊗ₘ 𝟙 t) (Y ⊗ₘ 𝟙 t) T ≪≫ trWhisk (tensorRightComp X Y t) T).symm =
      (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (X ≫ Y)) (λ_ (𝟙 t)).symm) ≪≫
          (tensorFun B).mapComp (X ×ₘ 𝟙 t) (Y ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm) ≪≫
        (tensorFun B).mapComp ((X ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((Y ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) := by
  ext
  simp only [trWhisk, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  all_goals (dsimp; simp)

/-- The tensorator on the right edge of `transport_comp_assoc` at a composite first letter, through `tensorIdRight`,
is `tensorRightComp` with the two `tensorIdRight`s (the unit axiom of `⊗` at `(U_t, U_T)`). -/
theorem tensorIdRight_symm_trans_tensorRightComp {u u' u'' : B} (X : u ⟶ u') (Y : u' ⟶ u'') :
    (tensorIdRight (X ≫ Y) t T).symm ≪≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (X ≫ Y)) ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm
            (λ_ (𝟙 T)).symm) ≪≫ (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))) ≪≫
          (tensorFun B).mapComp (X ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (Y ×ₘ (𝟙 t ⊗ₘ 𝟙 T))) =
      (tensorRightComp X Y (t ⊗ T)).symm ≪≫
        (whiskerRightIso (tensorIdRight X t T).symm (Y ⊗ₘ 𝟙 (t ⊗ T)) ≪≫
          whiskerLeftIso (X ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)) (tensorIdRight Y t T).symm) := by
  ext
  simp only [tensorIdRight, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc, whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · dsimp; simp
  · dsimp
    have u := (tensorFun B).mapComp_id_right_hom (𝟙 t ×ₘ 𝟙 T)
    erw [u]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    have e : ((λ_ (𝟙 t)).inv ×ₘ (λ_ (𝟙 T)).inv) = (ρ_ (𝟙 t ×ₘ 𝟙 T)).inv := by
      rw [unitors_inv_equal, unitors_inv_equal]; rfl
    rw [e, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp, rightUnitor_inv_naturality_assoc,
      unitors_inv_equal]

/-- `sqLeft` of a composite is the pasting of the two squares, the two splittings being the modification. -/
theorem sqLeft_comp {u u' u'' : B} (X : u ⟶ u') (Y : u' ⟶ u'') :
    IsModif (sqLeft t T (X ≫ Y)) (compNat (sqLeft t T X) (sqLeft t T Y))
      (tensorRightComp X Y (t ⊗ T)).symm.hom
      (trWhisk (tensorRightComp X Y t).symm T ≪≫ (tensorRightComp (X ⊗ₘ 𝟙 t) (Y ⊗ₘ 𝟙 t) T).symm).hom := by
  refine IsModif.of_conj_sides _ _ ?_
  have h : assocNat (X ≫ Y) (𝟙 t) (𝟙 T) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (X ≫ Y))
            (λ_ (𝟙 t)).symm) ≪≫ (tensorFun B).mapComp (X ×ₘ 𝟙 t) (Y ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm) ≪≫
          (tensorFun B).mapComp ((X ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((Y ⊗ₘ 𝟙 t) ×ₘ 𝟙 T)) (assoc u'' t T) ≪≫
        squarePaste (assocNat X (𝟙 t) (𝟙 T)) (assocNat Y (𝟙 t) (𝟙 T)) ≪≫
        whiskerLeftIso (assoc u t T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (X ≫ Y))
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))) ≪≫
          (tensorFun B).mapComp (X ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (Y ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).symm :=
    transport_comp_assoc X Y (.atom none) (.atom (some t)) (.atom (some T))
  rw [← trComp_tensorRightComp_symm] at h
  have k := congrArg Iso.hom (tensorIdRight_symm_trans_tensorRightComp (t := t) (T := T) X Y)
  have hc : compNat (assocNat X (𝟙 t) (𝟙 T)).symm (assocNat Y (𝟙 t) (𝟙 T)).symm =
      (squarePaste (assocNat X (𝟙 t) (𝟙 T)) (assocNat Y (𝟙 t) (𝟙 T))).symm := by
    rw [← Iso.symm_symm_eq (compNat _ _), compNat_symm_eq_squarePaste]; simp only [Iso.symm_symm_eq]
  unfold sqLeft
  rw [compNat_conj_top_first, compNat_conj_top_second, h, hc]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.symm_symm_eq, trWhisk_symm'] at k ⊢
  rw [← whiskerLeft_comp_assoc (assoc u t T) (tensorIdRight (X ≫ Y) t T).inv, k]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- **Stage II, the jump under `t` (M8 in square form).** `U_u ⊗ (jumpUnderCell t S ⊗ U_T)` (the strand's jump, under `u`)
and `(U_u ⊗ jumpUnderCell t S) ⊗ U_T` (the bundle's) are a modification between the pastings of the `sqMid` squares of
the letters `R•_t`, `U_t ⊗ S` and `L•_t`, `S ⊗ U_t`, `b_{Z,t}`. -/
theorem stageII_tjump {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (sqMid u T (runitInv t)) (sqMid u T (𝟙 t ⊗ₘ S)))
      (compNat (sqMid u T (lunitInv t)) (compNat (sqMid u T (S ⊗ₘ 𝟙 t)) (sqMid u T (braid (z₁ ⊗ z₂) t))))
      (tlComp₂₃ u (jumpUnderCellR T t S)).hom (trComp₂₃ (jumpUnderCellL u t S) T).hom := by
  have h := (sqMid_comp u T (runitInv t) (𝟙 t ⊗ₘ S)).symm.comp
    ((sqMid_isModif u T (jumpUnderCell t S)).comp
      ((sqMid_comp u T (lunitInv t) ((S ⊗ₘ 𝟙 t) ≫ braid (z₁ ⊗ z₂) t)).comp
        ((sqMid_comp u T (S ⊗ₘ 𝟙 t) (braid (z₁ ⊗ z₂) t)).whiskerLeft (sqMid u T (lunitInv t)))))
  convert h using 2
  · rw [← trComp₂₃_jumpUnderCell]
    simp only [tlComp₂₃, trComp₂₃, tensorRightComp₃, tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_inv, tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerLeftIso, Category.assoc,
      whiskerLeft_comp, Iso.hom_inv_id_assoc]
  · rw [← tlComp₂₃_jumpUnderCell]
    simp only [trComp₂₃, tlComp₂₃, tensorRightComp₃, tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_inv, trWhisk_trans', trWhisk_symm', trWhisk_whiskerLeftIso, Category.assoc,
      whiskerLeft_comp, Iso.hom_inv_id_assoc]

/-- **Stage II, the jump under `u` (M8' in square form).** `jumpUnderCell u S ⊗ U_{t⊗T}` (the strand's jump at the
stacked `t ⊗ T`) and `(jumpUnderCell u S ⊗ U_t) ⊗ U_T` (the bundle's) are a modification between the pastings of the
`sqLeft` squares of the letters `R•_u`, `U_u ⊗ S` and `L•_u`, `S ⊗ U_u`, `b_{Z,u}`. -/
theorem stageII_ujump {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (sqLeft t T (runitInv u)) (sqLeft t T (𝟙 u ⊗ₘ S)))
      (compNat (sqLeft t T (lunitInv u)) (compNat (sqLeft t T (S ⊗ₘ 𝟙 u)) (sqLeft t T (braid (z₁ ⊗ z₂) u))))
      (jumpUnderCellR (t ⊗ T) u S).hom (trComp₂₃ (jumpUnderCellR t u S) T).hom := by
  have h := (sqLeft_comp t T (runitInv u) (𝟙 u ⊗ₘ S)).symm.comp
    ((sqLeft_isModif t T (jumpUnderCell u S)).comp
      ((sqLeft_comp t T (lunitInv u) ((S ⊗ₘ 𝟙 u) ≫ braid (z₁ ⊗ z₂) u)).comp
        ((sqLeft_comp t T (S ⊗ₘ 𝟙 u) (braid (z₁ ⊗ z₂) u)).whiskerLeft (sqLeft t T (lunitInv u)))))
  convert h using 2
  · rw [← trComp₂₃_jumpUnderCell]
    simp only [trComp₂₃, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv]
  · rw [← trComp₂₃_jumpUnderCell]
    simp only [trComp₂₃, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv, trWhisk_trans', trWhisk_symm', trWhisk_whiskerLeftIso, Category.assoc, whiskerLeft_comp,
      Iso.hom_inv_id_assoc]

end SquareFamilies

/-! ### The bundle's whiskered jump as five segments (the flat normal form of `jumpUnderCellR_tensor`) -/

section Segments

/-- Segment 1 of `(jumpUnderCellR T (u ⊗ t) S).hom`: the letter preparation (`tensorIdLeft`, `runitInvOfTensor`,
`assocInvNat (𝟙 u) (𝟙 t) S`, whiskered by `U_T`, with their tensorators). -/
def s1tPrep (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :=
    (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (trWhisk (tensorIdLeft u t S) T).inv ≫
    (trWhisk (runitInvOfTensor u t) T).hom ▷ (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≫
    (tensorRightComp (𝟙 u ⊗ₘ runitInv t) (assocInv u t (unitObj B)) T).inv ▷ (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≫
    (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) (assocInv u t (unitObj B) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T)).hom ≫
    ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ◁ (trComp₂₃ ((assocInvNat (𝟙 u) (𝟙 t) S).symm ≪≫ (λ_ ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ≫ assocInv u t (z₁ ⊗ z₂))).symm) T).hom ≫
    (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) (𝟙 (u ⊗ t ⊗ unitObj B) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T))).inv ≫
    (((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ◁ ((tensorFun B).mapId (u ⊗ t ⊗ unitObj B, T)).hom) ▷ (((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≫
    (ρ_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T)).hom ▷ (((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≫
    (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).inv

/-- Segment 3: between the two jumps (`middleTwoUnitorRev' u t`, `assocNat (𝟙 u) S (𝟙 t)`, whiskered by `U_T`). -/
def s1tMid (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :=
    (α_ ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).inv ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (trWhisk (middleTwoUnitorRev' u t) T).hom ▷ ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (tensorRightComp (runitInv u ⊗ₘ 𝟙 t) (assoc u (unitObj B) t) T).inv ▷ ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (unitObj B) t ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (trComp₂₃ ((assocNat (𝟙 u) S (𝟙 t)).symm ≪≫ (λ_ (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t)).symm) T).hom) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (𝟙 ((u ⊗ unitObj B) ⊗ t) ⊗ₘ 𝟙 T) ((((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T))).inv ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((tensorFun B).mapId ((u ⊗ unitObj B) ⊗ t, T)).hom) ▷ ((((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (ρ_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ ((((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).inv ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)

/-- Segment 5: after the jump under `u` (`lunitInvTensor' u t`, `assocNat S (𝟙 u) (𝟙 t)`, `tensorIdRight S u t`,
`hexRVar₁`, whiskered by `U_T`, with their tensorators). -/
def s1tPost (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :=
    (α_ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).inv ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (trComp₂₃ (jumpOf (assocUnit (z₁ ⊗ z₂) u t).symm (assocNat S (𝟙 u) (𝟙 t)) (lunitInvTensor' u t).symm) T).hom ▷ ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    s1tPostTail u t T S


/-- `jumpUnderCellR T (u ⊗ t) S` as the five segments: preparation, the jump under `t` (whiskered), the middle letters,
the jump under `u` (whiskered), the rest (`jumpUnderCellR_tensor` flattened). -/
theorem jumpUnderCellR_hom_eq (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (jumpUnderCellR T (u ⊗ t) S).hom =
      s1tPrep u t T S ≫
      (trComp₂₃ (jumpUnderCellL u t S) T).hom ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
      s1tMid u t T S ≫
      (trComp₂₃ (jumpUnderCellR t u S) T).hom ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
      s1tPost u t T S := by
  rw [jumpUnderCellR_tensor]
  simp only [s1tPrep, s1tMid, s1tPost, s1tPostTail, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc,
    comp_whiskerRight, bicategoricalIsoComp, 
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, 
    BicategoricalCoherence.assoc'_iso]


end Segments

end
end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section UnitorTwins

/-- `ρ_ f ⊗ U_T` through the tensorators: `tensorRightComp f (𝟙 Z) T`, `mapId`, `ρ_`. -/
theorem trWhisk_rightUnitor {Y Z : B} (f : Y ⟶ Z) (T : B) :
    trWhisk (ρ_ f) T =
      (tensorRightComp f (𝟙 Z) T).symm ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 T) ((tensorFun B).mapId (Z, T)) ≪≫ ρ_ _ := by
  rw [← Iso.symm_eq_iff]
  ext
  simp only [trWhisk, Iso.symm_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, Category.assoc]
  exact map₂_prod_id_rightUnitor_inv (W := T) f

/-- `λ_ f ⊗ U_T` through the tensorators: `tensorRightComp (𝟙 Y) f T`, `mapId`, `λ_`. -/
theorem trWhisk_leftUnitor {Y Z : B} (f : Y ⟶ Z) (T : B) :
    trWhisk (λ_ f) T =
      (tensorRightComp (𝟙 Y) f T).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (Y, T)) (f ⊗ₘ 𝟙 T) ≪≫ λ_ _ :=
  Iso.ext (by simpa [trWhisk] using map₂_prod_id_leftUnitor_hom (W := T) f)

/-- A two-to-two move whiskered by `U_T` through `trComp₂₃` with an inserted `𝟙`: removing the letter `𝟙 ⊗ U_T` by
`mapId` and `λ_` gives `trComp₂₂`. -/
theorem trComp₂₃_leftUnitor_symm {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (n : a ≫ b ≅ a' ≫ b') (T : B) :
    (trComp₂₃ (n ≪≫ (λ_ (a' ≫ b')).symm) T).hom ≫
        ((tensorFun B).mapId (Y, T)).hom ▷ ((a' ⊗ₘ 𝟙 T) ≫ (b' ⊗ₘ 𝟙 T)) ≫ (λ_ _).hom =
      (trComp₂₂ n T).hom := by
  simp only [trComp₂₃, trComp₂₂, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, trWhisk_trans', trWhisk_symm', trWhisk_leftUnitor,
    Iso.hom_inv_id_assoc]
  have ex : ((tensorFun B).mapId (Y, T)).inv ▷ ((a' ≫ b') ⊗ₘ 𝟙 T) ≫ (𝟙 Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp a' b' T).inv =
      𝟙 (Y ⊗ T) ◁ (tensorRightComp a' b' T).inv ≫
        ((tensorFun B).mapId (Y, T)).inv ▷ ((a' ⊗ₘ 𝟙 T) ≫ (b' ⊗ₘ 𝟙 T)) :=
    (whisker_exchange _ _).symm
  rw [reassoc_of% ex, inv_hom_whiskerRight_assoc, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The solved form of `trComp₂₃_leftUnitor_symm`. -/
theorem trComp₂₃_leftUnitor_symm' {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (n : a ≫ b ≅ a' ≫ b') (T : B) :
    (trComp₂₃ (n ≪≫ (λ_ (a' ≫ b')).symm) T).hom =
      (trComp₂₂ n T).hom ≫ (λ_ _).inv ≫ ((tensorFun B).mapId (Y, T)).inv ▷ ((a' ⊗ₘ 𝟙 T) ≫ (b' ⊗ₘ 𝟙 T)) := by
  rw [← trComp₂₃_leftUnitor_symm n T]; simp

/-- Removing an inserted letter `𝟙 ⊗ U_T` (from `trComp₂₃` with `λ⁻¹`) by `mapId` and `ρ_` after an associator is the
identity (the triangle identity and the cancellation of `mapId`). -/
theorem whiskerLeft_mapId_removal {P X T R : B} (A : P ⟶ X ⊗ T) (Y : X ⊗ T ⟶ R) :
    A ◁ (λ_ Y).inv ≫ A ◁ ((tensorFun B).mapId (X, T)).inv ▷ Y ≫ (α_ A (𝟙 X ⊗ₘ 𝟙 T) Y).inv ≫
      (A ◁ ((tensorFun B).mapId (X, T)).hom) ▷ Y ≫ (ρ_ A).hom ▷ Y = 𝟙 (A ≫ Y) := by
  have e : A ◁ ((tensorFun B).mapId (X, T)).inv ▷ Y ≫ (α_ A (𝟙 X ⊗ₘ 𝟙 T) Y).inv =
      (α_ A (𝟙 (X ⊗ T)) Y).inv ≫ (A ◁ ((tensorFun B).mapId (X, T)).inv) ▷ Y :=
    associator_inv_naturality_middle _ _ _
  rw [reassoc_of% e, ← comp_whiskerRight_assoc, whiskerLeft_inv_hom, id_whiskerRight, Category.id_comp]
  bicategory

end UnitorTwins

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section Segments


/-- The preparation segment with the `𝟙 ⊗ U_T` letter removed: `tensorIdLeft⁻¹`, `runitInvOfTensor`, the tensorator,
and `assocInvNat (𝟙 u) (𝟙 t) S` as a `trComp₂₂`. -/
theorem s1tPrep_eq (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    s1tPrep u t T S =
      (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (trWhisk (tensorIdLeft u t S) T).inv ≫
      (trWhisk (runitInvOfTensor u t) T).hom ▷ (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≫
      (tensorRightComp (𝟙 u ⊗ₘ runitInv t) (assocInv u t (unitObj B)) T).inv ▷ (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) ≫
      (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) (assocInv u t (unitObj B) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T)).hom ≫
      ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ◁ (trComp₂₂ (assocInvNat (𝟙 u) (𝟙 t) S).symm T).hom ≫
      (α_ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).inv := by
  simp only [s1tPrep, trComp₂₃_leftUnitor_symm', whiskerLeft_comp, Category.assoc]
  congr 5
  have e := whiskerLeft_mapId_removal ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T)
    (((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T))
  rw [reassoc_of% e]

/-- The middle segment with the `𝟙 ⊗ U_T` letter removed: `middleTwoUnitorRev' u t` as a `trComp₁₂` and
`assocNat (𝟙 u) S (𝟙 t)` as a `trComp₂₂`, whiskered. -/
theorem s1tMid_eq (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    s1tMid u t T S =
      (α_ ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).inv ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
      (trComp₁₂ (middleTwoUnitorRev' u t) T).hom ▷ ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷
        (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
      (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (unitObj B) t ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
      (((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (trComp₂₂ (assocNat (𝟙 u) S (𝟙 t)).symm T).hom) ▷
        ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
      (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).inv ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) := by
  simp only [s1tMid, trComp₂₃_leftUnitor_symm', trComp₁₂, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  congr 6
  have e := congrArg (fun z => z ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T))
    (whiskerLeft_mapId_removal ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
      ((((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)))
  simp only [comp_whiskerRight, id_whiskerRight] at e
  rw [reassoc_of% e]

omit [SyllepticMonoidalBicategory B] in
/-- An iso on the bottom edge of the second square of `compNat` comes out at the end, whiskered by the bottom edge
of the first square. -/
theorem compNat_conj_bottom_second {P Q R S' T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S'} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ t₂' : T ⟶ U} {y : U ⟶ S'} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (e : t₂ ≅ t₂') :
    compNat n (m ≪≫ whiskerRightIso e y) = compNat n m ≪≫ whiskerRightIso (whiskerLeftIso t₁ e) y := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  rw [associator_inv_naturality_middle]

/-- `sqMidS` is `sqMidS'` with `tensorIdLeft ⊗ U_T` on its bundle-side letter. -/
theorem sqMidS_eq (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    sqMidS u t T S =
      sqMidS' u t T S ≪≫ whiskerRightIso (trWhisk (tensorIdLeft u t S) T)
        ((assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc u (t ⊗ (z₁ ⊗ z₂)) T) := by
  unfold sqMidS slotKappa
  rw [whiskerNatRight_whiskerRightIso, Iso.trans_symm]
  have e : (whiskerRightIso (trWhisk (tensorIdLeft u t S).symm T) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).symm =
      whiskerRightIso (trWhisk (tensorIdLeft u t S) T) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) :=
    Iso.ext (by simp [trWhisk_symm'])
  rw [e, squarePaste_conj_w]

/-- **(S1core) The letter `R•_{u⊗t} ⊗ U_T` as `(U_u ⊗ R•_t) ⊗ U_T` and `a•_{u,t,I} ⊗ U_T`**: `runitInvOfTensor`
whiskered takes `sqRunitInv` to the square of `R•_t` pasted with the connector-only square of `a•_{u,t,I} ⊗ U_T`. -/
theorem stageII_prepRunit (u t T : B) :
    IsModif (sqRunitInv u t T)
      (compNat (sqMid u T (runitInv t)) (sqIdLeft (assoc u (t ⊗ unitObj B) T) (assocCounitWhisk u t (unitObj B) T)))
      (ρ_ _).inv (trComp₁₂ (runitInvOfTensor u t) T).hom := by
  unfold IsModif
  simp only [compNat_hom, sqRunitInv, sqMid, sqIdLeft, assocCounitWhisk, runitInvTensorAssoc, trComp₁₂, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, trWhisk_trans', trWhisk_symm',
    trWhisk_whiskerLeftIso, trWhisk_whiskerRightIso, trWhisk_associator, trWhisk_rightUnitor, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, inv_hom_whiskerRight_assoc, associator_naturality_left_assoc,
    hom_inv_whiskerRight, Category.comp_id]
  bicategory

section NestedCancel

omit [SyllepticMonoidalBicategory B] in
theorem wL_wR_inv_hom_assoc {P Q R S' : B} (f : P ⟶ Q) {g g' : Q ⟶ R} (η : g ≅ g') (k : R ⟶ S') {V : P ⟶ S'}
    (m : f ≫ g' ≫ k ⟶ V) : f ◁ (η.inv ▷ k) ≫ f ◁ (η.hom ▷ k) ≫ m = m := by
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wL_wR_hom_inv_assoc {P Q R S' : B} (f : P ⟶ Q) {g g' : Q ⟶ R} (η : g ≅ g') (k : R ⟶ S') {V : P ⟶ S'}
    (m : f ≫ g ≫ k ⟶ V) : f ◁ (η.hom ▷ k) ≫ f ◁ (η.inv ▷ k) ≫ m = m := by
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wR_wR_inv_hom_assoc {P Q R S' : B} {g g' : P ⟶ Q} (η : g ≅ g') (a : Q ⟶ R) (b : R ⟶ S') {V : P ⟶ S'}
    (m : (g' ≫ a) ≫ b ⟶ V) : (η.inv ▷ a) ▷ b ≫ (η.hom ▷ a) ▷ b ≫ m = m := by
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight,
    Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wR_wR_hom_inv_assoc {P Q R S' : B} {g g' : P ⟶ Q} (η : g ≅ g') (a : Q ⟶ R) (b : R ⟶ S') {V : P ⟶ S'}
    (m : (g ≫ a) ≫ b ⟶ V) : (η.hom ▷ a) ▷ b ≫ (η.inv ▷ a) ▷ b ≫ m = m := by
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, id_whiskerRight,
    Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wL_wR_wR_inv_hom_assoc {P Q R S' U' : B} (f : P ⟶ Q) {g g' : Q ⟶ R} (η : g ≅ g') (a : R ⟶ S') (b : S' ⟶ U')
    {V : P ⟶ U'} (m : f ≫ (g' ≫ a) ≫ b ⟶ V) : f ◁ ((η.inv ▷ a) ▷ b) ≫ f ◁ ((η.hom ▷ a) ▷ b) ≫ m = m := by
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wL_wR_wR_hom_inv_assoc {P Q R S' U' : B} (f : P ⟶ Q) {g g' : Q ⟶ R} (η : g ≅ g') (a : R ⟶ S') (b : S' ⟶ U')
    {V : P ⟶ U'} (m : f ≫ (g ≫ a) ≫ b ⟶ V) : f ◁ ((η.hom ▷ a) ▷ b) ≫ f ◁ ((η.inv ▷ a) ▷ b) ≫ m = m := by
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wR_wL_inv_hom_assoc {P Q R S' : B} (a : P ⟶ Q) {g g' : Q ⟶ R} (η : g ≅ g') (b : R ⟶ S') {V : P ⟶ S'}
    (m : (a ≫ g') ≫ b ⟶ V) : (a ◁ η.inv) ▷ b ≫ (a ◁ η.hom) ▷ b ≫ m = m := by
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
theorem wR_wL_hom_inv_assoc {P Q R S' : B} (a : P ⟶ Q) {g g' : Q ⟶ R} (η : g ≅ g') (b : R ⟶ S') {V : P ⟶ S'}
    (m : (a ≫ g) ≫ b ⟶ V) : (a ◁ η.hom) ▷ b ≫ (a ◁ η.inv) ▷ b ≫ m = m := by
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]

end NestedCancel

/-- `whiskerNatRight n (𝟙 T)` as an iso through the tensorators. -/
theorem whiskerNatRight_id_eq' {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) (T : B) :
    whiskerNatRight n (𝟙 T) = tensorRightComp x s' T ≪≫ trWhisk n T ≪≫ (tensorRightComp s y T).symm :=
  Iso.ext (by simpa [trWhisk] using whiskerNatRight_id_hom T n)

/-- **(C1) The letter preparation of the bundle's jump as a modification**: `s1tPrep` (above; nothing below but the
unitor) takes the pasting of `sqRunitInv` and `sqMidS` to the pasting of the two `sqMid` squares of the letters
`R•_t`, `U_t ⊗ S` with the connector-only square of `a•_{u,t,Z} ⊗ U_T`. -/
theorem stageII_prep (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (sqRunitInv u t T) (sqMidS u t T S))
      (compNat (compNat (sqMid u T (runitInv t)) (sqMid u T (𝟙 t ⊗ₘ S)))
        (sqIdLeft (assoc u (t ⊗ (z₁ ⊗ z₂)) T) (assocCounitWhisk u t (z₁ ⊗ z₂) T)))
      (ρ_ _).inv (s1tPrep u t T S) := by
  have h0 : IsModif (compNat (sqRunitInv u t T) (sqMidS u t T S)) (compNat (sqRunitInv u t T) (sqMidS' u t T S))
      (Iso.refl _).hom (whiskerLeftIso (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) (trWhisk (tensorIdLeft u t S) T).symm).hom := by
    refine IsModif.of_conj_sides _ _ ?_
    rw [sqMidS_eq, compNat_conj_bottom_second]
    simp only [Iso.trans_assoc, ← whiskerRightIso_trans', ← whiskerLeftIso_trans', Iso.self_symm_id,
      whiskerLeftIso_refl', whiskerRightIso_refl', Iso.trans_refl, Iso.refl_symm, Iso.refl_trans]
  have h := h0.comp (((stageII_prepRunit u t T).whiskerRight (sqMidS' u t T S)).comp
    ((IsModif.associator (sqMid u T (runitInv t)) _ (sqMidS' u t T S)).comp
    (((stageII_prepAssoc u t T S).whiskerLeft (sqMid u T (runitInv t))).comp
    (IsModif.associator_inv (sqMid u T (runitInv t)) (sqMid u T (𝟙 t ⊗ₘ S)) _))))
  convert h using 2
  · simp only [Iso.refl_hom, Category.id_comp]
    bicategory
  · rw [s1tPrep_eq]
    simp only [whiskerLeftIso_hom, Iso.symm_hom, trComp₁₂, Iso.trans_hom, comp_whiskerRight,
      Category.assoc]

end Segments

/-! ### C3: the `S`-letter after the jump under `u` (the pentagon modification at `(S, U_u, U_t, U_T)`) -/

section StageIII

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

end StageIII

section StageIIPaste

variable (u t T z₁ z₂ : B)

/-- The square at the end of Stage II (after the jump under `u`): the `sqLeft` squares of `L•_u`, `S ⊗ U_u`, `b_{Z,u}`,
the pentagon square `pentSq' u Z t T`, the `sqMid` square of `b_{Z,t}`, and the rest. -/
abbrev sqAfterU (S : unitObj B ⟶ z₁ ⊗ z₂) := (compNat (compNat (compNat (compNat (sqLeft t T (lunitInv u)) (compNat (sqLeft t T (S ⊗ₘ 𝟙 u)) (sqLeft t T (braid (z₁ ⊗ z₂) u)))) (pentSq' u (z₁ ⊗ z₂) t T)) (sqMid u T (braid (z₁ ⊗ z₂) t))) (sqRest u t T z₁ z₂))

/-- The move above of Stage II, as printed from the pasting. -/
def stageIIMoveUt (S : unitObj B ⟶ z₁ ⊗ z₂) :=
  (α_ (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ((𝟙 (u ⊗ t) ⊗ₘ S) ⊗ₘ 𝟙 T) (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T))).inv ≫ s1tPrep u t T S ▷ (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ (((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ≫ ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T))).hom ≫ (trComp₂₃ (jumpUnderCellL u t S) T).hom ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).inv ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (trComp₁₂ (middleTwoUnitorRev' u t) T).hom ▷ ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (unitObj B) t ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (trComp₂₂ (assocNat (𝟙 u) S (𝟙 t)).symm T).hom) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).inv ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (trComp₂₃ (jumpUnderCellR t u S) T).hom ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T))

/-- **Stage II pasted**: from `sqPre` to `sqAfterU` along the bundle's whiskered jump (prep, the jump under `t`, the
middle letters, the jump under `u`; the rest of the flat chain `s1tPost` is Stage III) and the strand side's moves. -/
theorem stageII_isModif (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (sqPre u t T S) (sqAfterU u t T z₁ z₂ S)
      (stageIIMoveTu u t T z₁ z₂ S) (stageIIMoveUt u t T z₁ z₂ S) :=
  (IsModif.associator_inv (sqRunitInv u t T) (sqMidS u t T S) (sqTail u t T z₁ z₂)).comp
    (((stageII_prep u t T S).whiskerRight (sqTail u t T z₁ z₂)).comp
    ((IsModif.associator (compNat (sqMid u T (runitInv t)) (sqMid u T (𝟙 t ⊗ₘ S)))
        (sqIdLeft (assoc u (t ⊗ (z₁ ⊗ z₂)) T) (assocCounitWhisk u t (z₁ ⊗ z₂) T)) (sqTail u t T z₁ z₂)).comp
    (((stageII_tjump u t T S).whiskerRight (sqRest u t T z₁ z₂)).comp
    (((IsModif.associator_inv (sqMid u T (lunitInv t)) (sqMid u T (S ⊗ₘ 𝟙 t))
        (sqMid u T (braid (z₁ ⊗ z₂) t))).whiskerRight (sqRest u t T z₁ z₂)).comp
    (((((stageII_unit u t T).whiskerRight (sqMid u T (S ⊗ₘ 𝟙 t))).whiskerRight
        (sqMid u T (braid (z₁ ⊗ z₂) t))).whiskerRight (sqRest u t T z₁ z₂)).comp
    ((((IsModif.associator (sqLeft t T (runitInv u)) (pentSq' u (unitObj B) t T)
        (sqMid u T (S ⊗ₘ 𝟙 t))).whiskerRight (sqMid u T (braid (z₁ ⊗ z₂) t))).whiskerRight (sqRest u t T z₁ z₂)).comp
    (((((stageII_sletter u t T S).whiskerLeft (sqLeft t T (runitInv u))).whiskerRight
        (sqMid u T (braid (z₁ ⊗ z₂) t))).whiskerRight (sqRest u t T z₁ z₂)).comp
    ((((IsModif.associator_inv (sqLeft t T (runitInv u)) (sqLeft t T (𝟙 u ⊗ₘ S))
        (pentSq' u (z₁ ⊗ z₂) t T)).whiskerRight (sqMid u T (braid (z₁ ⊗ z₂) t))).whiskerRight (sqRest u t T z₁ z₂)).comp
    ((((stageII_ujump u t T S).whiskerRight (pentSq' u (z₁ ⊗ z₂) t T)).whiskerRight
        (sqMid u T (braid (z₁ ⊗ z₂) t))).whiskerRight (sqRest u t T z₁ z₂))))))))))

set_option maxHeartbeats 1600000 in
/-- The bundle-side move of `stageII_isModif` is the flat chain of `jumpUnderCellR_hom_eq` up to its last segment,
whiskered by the tail `a_{u⊗t,Z,T} ⊙ (U_{u⊗t} ⊗ a_{z₁,z₂,T})` (coherence). -/
theorem stageII_ut_eq (S : unitObj B ⟶ z₁ ⊗ z₂) :
    ((α_ (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ((𝟙 (u ⊗ t) ⊗ₘ S) ⊗ₘ 𝟙 T) (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T))).inv ≫ s1tPrep u t T S ▷ (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ (((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ≫ ((𝟙 u ⊗ₘ 𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T))).hom ≫ (trComp₂₃ (jumpUnderCellL u t S) T).hom ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).inv ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (trComp₁₂ (middleTwoUnitorRev' u t) T).hom ▷ ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (unitObj B) t ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (trComp₂₂ (assocNat (𝟙 u) S (𝟙 t)).symm T).hom) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).inv ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (trComp₂₃ (jumpUnderCellR t u S) T).hom ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T))) =
      (α_ _ _ _).inv ≫
      (s1tPrep u t T S ≫ (trComp₂₃ (jumpUnderCellL u t S) T).hom ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ s1tMid u t T S ≫ (trComp₂₃ (jumpUnderCellR t u S) T).hom ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ▷
        (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ _ _ _).hom := by
  simp only [s1tMid_eq, comp_whiskerRight, Category.assoc]
  bicategory

end StageIIPaste



/-! ### Squares from books: the inverse of `c5_bookOf` -/

section SqOf

variable {X Y Z Z' : B}

/-- `c5_bookOf` inverts `sqOf` (the right triangle identity of `a ⊣ a•`). -/
theorem bookOf_sqOf {s : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')} {t : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'}
    (e : s ≅ assocInv X Y Z ≫ (t ≫ assoc X Y Z')) : c5_bookOf (sqOf e) = e := by
  ext
  simp only [c5_bookOf, sqOf, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    whiskerLeft_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  conv_rhs => rw [← Category.comp_id e.hom]
  congr 1
  have T := assoc_right_triangle' X Y Z
  calc _ = (λ_ _).inv ≫ (α_ _ _ _).inv ≫ ((assocCounit X Y Z).inv ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫
        assocInv X Y Z ◁ (assocUnit X Y Z).inv) ▷ (t ≫ assoc X Y Z') ≫ (ρ_ _).hom ▷ _ := by bicategory
    _ = 𝟙 _ := by rw [T]; bicategory

end SqOf

section EndSquare

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- **L1 from one modification**: the strand side's chain and the bundle jump are the two moves of a modification
from the square of the insertion to the square of `bundleBook₂`. -/
theorem jumpUnderStrand_tensor_of_isModif
    (h : IsModif (sqIns u t Tw.eval S) (sqEnd u t Tw S)
      (tlComp₁₂ u (jumpUnderStrand t Tw.eval S) ≪≫
        (whiskerRightIso (jumpUnderStrand u (t ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (srcIns (u ⊗ (t ⊗ Tw.eval)) S) (mergeUnder₂ z₁ z₂ u t Tw)).hom
      (jumpUnderStrand (u ⊗ t) Tw.eval S).hom) :
    tlComp₁₂ u (jumpUnderStrand t Tw.eval S) ≪≫
      (whiskerRightIso (jumpUnderStrand u (t ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (u ⊗ (t ⊗ Tw.eval)) S) (mergeUnder₂ z₁ z₂ u t Tw) =
    bundleBook₁ u t Tw.eval S ≪≫
      whiskerLeftIso (assocInv u t Tw.eval)
        (whiskerRightIso (jumpUnderStrand (u ⊗ t) Tw.eval S) (assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫
      bundleBook₂ u t Tw S := by
  have e := IsModif.book_trans h
  rw [bookOf_sqOf, ← bundleBook₁_eq_bookOf] at e
  rw [← Iso.trans_assoc (bundleBook₁ u t Tw.eval S), e]
  simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end EndSquare

/-! ### Stage III, the squares: the `L•`-letter, the unit at `(Z,u,t) ⊗ U_T`, the bundle's `L•`-letter -/

section StageIIISquares

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- `sqC3after` is the pentagon square `π_{I,u,t,T}` (nothing below, `a_{I,u,t} ⊗ U_T` above) pasted with `sqC3rest`. -/
theorem sqC3after_eq : sqC3after u t T S =
    whiskerLeftIso _ (λ_ _).symm ≪≫
      compNat (ρ_ _ ≪≫ (pentagonator (unitObj B) u t T).symm) (sqC3rest u t T S) ≪≫
      whiskerRightIso (whiskerLeftIso _ (ρ_ _)) _ := rfl

omit [SyllepticMonoidalBicategory B] in
/-- A square moved along `ζ : s' ≅ s ⊙ q` (`whiskerLeftIso x ζ ≪≫ α⁻¹ ≪≫ whiskerRightIso n q ≪≫ α`), pasted with the unit
square of `q ⊣ q'` (`α ≪≫ y ◁ᵢ η.symm ≪≫ ρ ≪≫ λ⁻¹`), is `n` conjugated by `ζ ▷ q' ⊙ α ⊙ (s ◁ η⁻¹) ⊙ ρ` (one whisker
exchange). -/
theorem compNat_sq_unit {P Q Q' R R' : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ R'} {y : R' ⟶ R} {s' : Q ⟶ Q'} {q : R ⟶ Q'}
    {q' : Q' ⟶ R} (n : x ≫ s ≅ t ≫ y) (ζ : s' ≅ s ≫ q) (η : 𝟙 R ≅ q ≫ q') :
    compNat (whiskerLeftIso x ζ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n q ≪≫ α_ _ _ _)
        (α_ _ _ _ ≪≫ whiskerLeftIso y η.symm ≪≫ ρ_ _ ≪≫ (λ_ _).symm) =
      whiskerLeftIso x (whiskerRightIso ζ q' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso s η.symm ≪≫ ρ_ _) ≪≫ n ≪≫
        whiskerRightIso (ρ_ t).symm y := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  calc _ = x ◁ (ζ.hom ▷ q') ≫ x ◁ (α_ s q q').hom ≫ (α_ x s (q ≫ q')).inv ≫ n.hom ▷ (q ≫ q') ≫
        (t ≫ y) ◁ η.inv ≫ (ρ_ (t ≫ y)).hom ≫ (ρ_ t).inv ▷ y := by bicategory
    _ = _ := by rw [← whisker_exchange_assoc]; bicategory

/-- The conjugating iso of `sqLunit` pasted with the unit square is `lunitInvTensor u (t⊗T)` backwards (the right
triangle identity of `a_{I,u,t⊗T} ⊣ a•`). -/
theorem sqLunit_zeta (u t T : B) :
    whiskerRightIso ((ρ_ (lunitInv (u ⊗ (t ⊗ T)))).symm ≪≫
          whiskerLeftIso (lunitInv (u ⊗ (t ⊗ T))) (assocCounit (unitObj B) u (t ⊗ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (lunitInvTensor u (t ⊗ T)).symm (assoc (unitObj B) u (t ⊗ T)))
        (assocInv (unitObj B) u (t ⊗ T)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (lunitInv u ⊗ₘ 𝟙 (t ⊗ T)) (assocUnit (unitObj B) u (t ⊗ T)).symm ≪≫ ρ_ _ =
    (lunitInvTensor u (t ⊗ T)).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight,
    Category.assoc]
  calc _ = (ρ_ (lunitInv (u ⊗ (t ⊗ T)))).inv ▷ assocInv (unitObj B) u (t ⊗ T) ≫
        (lunitInv (u ⊗ (t ⊗ T)) ◁ (assocCounit (unitObj B) u (t ⊗ T)).inv) ▷ assocInv (unitObj B) u (t ⊗ T) ≫
        (α_ _ _ _).inv ▷ assocInv (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫
        (lunitInvTensor u (t ⊗ T)).inv ▷ (assoc (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B) u (t ⊗ T)) ≫
        (lunitInv u ⊗ₘ 𝟙 (t ⊗ T)) ◁ (assocUnit (unitObj B) u (t ⊗ T)).inv ≫ (ρ_ _).hom := by bicategory
    _ = lunitInv (u ⊗ (t ⊗ T)) ◁ ((λ_ _).inv ≫
          (assocCounit (unitObj B) u (t ⊗ T)).inv ▷ assocInv (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫
          assocInv (unitObj B) u (t ⊗ T) ◁ (assocUnit (unitObj B) u (t ⊗ T)).inv ≫ (ρ_ _).hom) ≫
        (lunitInvTensor u (t ⊗ T)).inv := by
      rw [← whisker_exchange_assoc]; bicategory
    _ = _ := by rw [reassoc_of% (assoc_right_triangle' (unitObj B) u (t ⊗ T))]; simp

/-- **Stage III, step A (the `L•`-letter below)**: `lunitInvTensor u (t⊗T)` moves `sqLeft t T L•_u` to `sqLunit` pasted
with the unit square. -/
theorem stageIII_lunit :
    IsModif (sqLeft t T (lunitInv u)) (compNat (sqLunit u t T) (sqCounitI u t T))
      (lunitInvTensor u (t ⊗ T)).hom (ρ_ _).inv :=
  IsModif.of_conj_sides (lunitInvTensor u (t ⊗ T)) (ρ_ _).symm (by
    rw [sqLunit, sqCounitI, compNat_sq_unit, sqLunit_zeta])

/-- **Stage III, step B (the unit at `(Z,u,t) ⊗ U_T` above)**: inserting `a_{Z,u,t} ⊗ U_T ⊙ a•_{Z,u,t} ⊗ U_T` turns the
unit square pasted with `sqLeft t T (S ⊗ U_u)` into `sqC3before` pasted with `sqIdRightZ`. -/
theorem stageIII_unitZ :
    IsModif (compNat (sqCounitI u t T) (sqLeft t T (S ⊗ₘ 𝟙 u))) (compNat (sqC3before u t T S) (sqIdRightZ u t T))
      (ρ_ _).inv
      ((λ_ _).hom ≫ (ρ_ _).inv ≫ _ ◁ (assocUnitWhisk (z₁ ⊗ z₂) u t T).hom ≫ (α_ _ _ _).inv) := by
  unfold IsModif
  simp only [compNat, sqCounitI, sqC3before, sqIdRightZ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- `assocUnitWhisk` is the whiskered counit of `a ⊣ a•` backwards. -/
theorem assocUnitWhisk_eq (X Y Z W : B) :
    assocUnitWhisk X Y Z W = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).symm := by
  ext; simp [assocUnitWhisk, whiskerRightEquivCounit]

end StageIIISquares

section StageIIIMerge

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

end StageIIIMerge

section StageIIIPaste

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- `sqC3after` is the pentagon square `π_{I,u,t,T}` pasted with `sqC3rest`, up to unitors. -/
theorem stageIII_c3split (T : B) :
    IsModif (sqC3after u t T S) (compNat (ρ_ _ ≪≫ (pentagonator (unitObj B) u t T).symm) (sqC3rest u t T S))
      (λ_ _).inv (whiskerLeftIso _ (ρ_ _)).inv :=
  IsModif.of_conj_sides (λ_ _).symm (whiskerLeftIso _ (ρ_ _)).symm (by rw [sqC3after_eq]; ext; simp)

/-- The move above of Stage III, as printed from the pasting: the re-bracketing, step B's unit, C3's move
(`assocNat S U_u U_t ⊗ U_T`), the split, C4's move (`(lunitInvTensor' u t).symm ⊗ U_T`), C5's move (`stageIIIMergeUt`). -/
def stageIIIMoveUt :=
  (α_
            ((((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)) ≫
              (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval))
            ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval)
            ((assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
              assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
        (α_
              (((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval))
              (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval)
              (((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                  assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
          (α_ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)
                ((((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval))
                ((assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                  ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                    (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                      assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
            ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                (α_ (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)
                    ((assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                      ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                        (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                          assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
              (ρ_ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)).inv ▷
                  ((((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                    ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                      (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                        ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                          (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                            assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                (α_ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ Tw.eval))
                      ((((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                        ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                          (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                            ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                              (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
                  ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                      (α_ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ Tw.eval)) (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)
                          (((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                            (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                              ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                  assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).inv ≫
                    ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                        ((λ_ (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)).hom ≫
                            (ρ_ (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)).inv ≫
                              (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁ (assocUnitWhisk (z₁ ⊗ z₂) u t Tw.eval).hom ≫
                                (α_ (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) (assoc (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval)
                                    (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval)).inv) ▷
                          (((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                            (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                              ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                  assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                      ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                          (α_ ((((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ (assoc (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval))
                              (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval)
                              (((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                                (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                  ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                    (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                      assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
                        ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                            (whiskerNatRight (assocNat S (𝟙 u) (𝟙 t)) (𝟙 Tw.eval)).hom ▷
                              ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval) ≫
                                ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                                  (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                    ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                      (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                        assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                          ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                              ((assoc (unitObj B) u t ⊗ₘ 𝟙 Tw.eval) ◁ᵢ ρ_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval)).inv ▷
                                ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval) ≫
                                  ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                                    (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                      ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                        (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                          assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                            ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ◁
                                (α_ (assoc (unitObj B) u t ⊗ₘ 𝟙 Tw.eval)
                                    (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ 𝟙 (((z₁ ⊗ z₂) ⊗ u ⊗ t) ⊗ Tw.eval))
                                    ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval) ≫
                                      ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                                        (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                          ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                            (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                              assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
                              (α_ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) (assoc (unitObj B) u t ⊗ₘ 𝟙 Tw.eval)
                                    ((((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ 𝟙 (((z₁ ⊗ z₂) ⊗ u ⊗ t) ⊗ Tw.eval)) ≫
                                      (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval) ≫
                                        ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                                          (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                            ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                              (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                                assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫
                                                  (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval))).inv ≫
                                (trComp₂₁ (lunitInvTensor' u t).symm Tw.eval).hom ▷
                                    ((((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫ 𝟙 (((z₁ ⊗ z₂) ⊗ u ⊗ t) ⊗ Tw.eval)) ≫
                                      (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval) ≫
                                        ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
                                          (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                            ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
                                              (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫
                                                assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                                  stageIIIMergeUt u t Tw S

set_option maxHeartbeats 1600000 in
/-- **Stage III pasted**: from `sqAfterU` to `sqEnd`. -/
theorem stageIII_isModif :
    IsModif (sqAfterU u t Tw.eval z₁ z₂ S) (sqEnd u t Tw S) (stageIIIMoveTu u t Tw S) (stageIIIMoveUt u t Tw S) :=
  (IsModif.associator (compNat (compNat (sqLeft t Tw.eval (lunitInv u))
        (compNat (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u)) (sqLeft t Tw.eval (braid (z₁ ⊗ z₂) u))))
      (pentSq' u (z₁ ⊗ z₂) t Tw.eval)) (sqMid u Tw.eval (braid (z₁ ⊗ z₂) t)) (sqRest u t Tw.eval z₁ z₂)).comp
  ((IsModif.associator (compNat (sqLeft t Tw.eval (lunitInv u))
        (compNat (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u)) (sqLeft t Tw.eval (braid (z₁ ⊗ z₂) u))))
      (pentSq' u (z₁ ⊗ z₂) t Tw.eval) (compNat (sqMid u Tw.eval (braid (z₁ ⊗ z₂) t)) (sqRest u t Tw.eval z₁ z₂))).comp
  ((IsModif.associator (sqLeft t Tw.eval (lunitInv u))
      (compNat (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u)) (sqLeft t Tw.eval (braid (z₁ ⊗ z₂) u)))
      (compNat (pentSq' u (z₁ ⊗ z₂) t Tw.eval)
        (compNat (sqMid u Tw.eval (braid (z₁ ⊗ z₂) t)) (sqRest u t Tw.eval z₁ z₂)))).comp
  (((IsModif.associator (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u)) (sqLeft t Tw.eval (braid (z₁ ⊗ z₂) u))
      (compNat (pentSq' u (z₁ ⊗ z₂) t Tw.eval)
        (compNat (sqMid u Tw.eval (braid (z₁ ⊗ z₂) t)) (sqRest u t Tw.eval z₁ z₂)))).whiskerLeft
      (sqLeft t Tw.eval (lunitInv u))).comp
  (((stageIII_lunit u t Tw.eval).whiskerRight
      (compNat (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u)) (sqBraidRest u t Tw.eval z₁ z₂))).comp
  ((IsModif.associator (sqLunit u t Tw.eval) (sqCounitI u t Tw.eval)
      (compNat (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u)) (sqBraidRest u t Tw.eval z₁ z₂))).comp
  (((IsModif.associator_inv (sqCounitI u t Tw.eval) (sqLeft t Tw.eval (S ⊗ₘ 𝟙 u))
      (sqBraidRest u t Tw.eval z₁ z₂)).whiskerLeft (sqLunit u t Tw.eval)).comp
  ((((stageIII_unitZ u t Tw.eval S).whiskerRight (sqBraidRest u t Tw.eval z₁ z₂)).whiskerLeft
      (sqLunit u t Tw.eval)).comp
  (((IsModif.associator (sqC3before u t Tw.eval S) (sqIdRightZ u t Tw.eval)
      (sqBraidRest u t Tw.eval z₁ z₂)).whiskerLeft (sqLunit u t Tw.eval)).comp
  ((((stageIII_sletter u t Tw.eval S).whiskerRight
      (compNat (sqIdRightZ u t Tw.eval) (sqBraidRest u t Tw.eval z₁ z₂))).whiskerLeft (sqLunit u t Tw.eval)).comp
  ((((stageIII_c3split u t S Tw.eval).whiskerRight
      (compNat (sqIdRightZ u t Tw.eval) (sqBraidRest u t Tw.eval z₁ z₂))).whiskerLeft (sqLunit u t Tw.eval)).comp
  (((IsModif.associator (ρ_ _ ≪≫ (pentagonator (unitObj B) u t Tw.eval).symm) (sqC3rest u t Tw.eval S)
      (compNat (sqIdRightZ u t Tw.eval) (sqBraidRest u t Tw.eval z₁ z₂))).whiskerLeft (sqLunit u t Tw.eval)).comp
  ((IsModif.associator_inv (sqLunit u t Tw.eval) (ρ_ _ ≪≫ (pentagonator (unitObj B) u t Tw.eval).symm)
      (compNat (sqC3rest u t Tw.eval S)
        (compNat (sqIdRightZ u t Tw.eval) (sqBraidRest u t Tw.eval z₁ z₂)))).comp
  (((stageIII_lunitBundle u t Tw.eval).whiskerRight
      (compNat (sqC3rest u t Tw.eval S)
        (compNat (sqIdRightZ u t Tw.eval) (sqBraidRest u t Tw.eval z₁ z₂)))).comp
  (stageIII_merge u t Tw S))))))))))))))

end StageIIIPaste


section Total

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The move above of the whole modification: Stages I, II, III. -/
abbrev totalMoveUt := stageIMoveUt u t Tw.eval S ≫ stageIIMoveUt u t Tw.eval z₁ z₂ S ≫ stageIIIMoveUt u t Tw S

/-- The three stages pasted: from the square of the insertion to the square of `bundleBook₂`. -/
theorem total_isModif :
    IsModif (sqIns u t Tw.eval S) (sqEnd u t Tw S) (totalMoveTu u t Tw S) (totalMoveUt u t Tw S) :=
  (stageI_isModif u t Tw.eval S).comp ((stageII_isModif u t Tw.eval z₁ z₂ S).comp (stageIII_isModif u t Tw S))

set_option maxHeartbeats 4000000 in
/-- **(C7) The move above is the bundle jump.** `jumpUnderStrand_eq`, `jumpUnderCellR_hom_eq`, `s1tPost_eq`,
`stageII_ut_eq`; the atoms of `jumpOf` (atom 21) in the squares' order. -/
theorem stageIII_ut_eq : totalMoveUt u t Tw S = (jumpUnderStrand (u ⊗ t) Tw.eval S).hom := by
  rw [jumpUnderStrand_eq]
  simp only [totalMoveUt, stageIMoveUt, stageIIMoveUt, stageIIIMoveUt, stageIIIMergeUt, jusTail, assocUnitWhisk_eq,
    jumpUnderCellR_hom_eq, s1tPost, s1tMid_eq, trComp₂₃_jumpOf, bicategoricalIsoComp, bicategoricalComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, 
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    whiskerLeftIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Category.comp_id, Category.id_comp]
  simp only [jumpOf, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.comp_id]
  bicategory

end Total

/-- **(L1) The bundle jump**: the jumps of `S` under `t` and under `u` (stacking `Tw`) followed by the stacked merge equal
the jump under the bundle `u ⊗ t`, up to the bookkeeping `bundleBook₁`, `bundleBook₂`. -/
theorem jumpUnderStrand_tensor (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    tlComp₁₂ u (jumpUnderStrand t Tw.eval S) ≪≫
      (whiskerRightIso (jumpUnderStrand u (t ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (u ⊗ (t ⊗ Tw.eval)) S) (mergeUnder₂ z₁ z₂ u t Tw) =
    bundleBook₁ u t Tw.eval S ≪≫
      whiskerLeftIso (assocInv u t Tw.eval)
        (whiskerRightIso (jumpUnderStrand (u ⊗ t) Tw.eval S) (assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≪≫
      bundleBook₂ u t Tw S :=
  jumpUnderStrand_tensor_of_isModif u t Tw S (by
    have h := total_isModif u t Tw S
    rwa [stageIII_tu_eq, stageIII_ut_eq] at h)
/-! ### One-strand sources: the vocabulary of L1''₁ -/

section OneStrand

variable {v : B} (E : unitObj B ⟶ v)

/-- `assocNat (𝟙 u) − (𝟙 T)` is natural in the middle letter: along `μ : X' ≅ X` it is conjugated by
`trWhisk (tlWhisk u μ) T` and `tlWhisk u (trWhisk μ T)`. -/
theorem assocNat_mid_conj (u : B) {Y Z : B} {X' X : Y ⟶ Z} (μ : X' ≅ X) (T : B) :
    assocNat (𝟙 u) X (𝟙 T) =
      whiskerRightIso (trWhisk (tlWhisk u μ) T).symm (assoc u Z T) ≪≫ assocNat (𝟙 u) X' (𝟙 T) ≪≫
        whiskerLeftIso (assoc u Y T) (tlWhisk u (trWhisk μ T)) := by
  have hn := assocNat_natural (𝟙 (𝟙 u)) μ.hom (𝟙 (𝟙 T))
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlWhisk, trWhisk,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom]
  rw [← hn, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  have : (((tensorFun B).map₂ (𝟙 (𝟙 u) ×ₘ μ.inv) ×ₘ 𝟙 (𝟙 T) :
        ((𝟙 u ⊗ₘ X) ×ₘ 𝟙 T) ⟶ ((𝟙 u ⊗ₘ X') ×ₘ 𝟙 T))) ≫
      (((tensorFun B).map₂ (𝟙 (𝟙 u) ×ₘ μ.hom) ×ₘ 𝟙 (𝟙 T) :
        ((𝟙 u ⊗ₘ X') ×ₘ 𝟙 T) ⟶ ((𝟙 u ⊗ₘ X) ×ₘ 𝟙 T))) = 𝟙 _ := by
    refine Prod.ext ?_ (by simp)
    simp only [CategoryTheory.prod_comp_fst, CategoryTheory.prod_id]
    rw [← PrelaxFunctor.map₂_comp]
    have : (𝟙 (𝟙 u) ×ₘ μ.inv) ≫ (𝟙 (𝟙 u) ×ₘ μ.hom) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [this, PrelaxFunctor.map₂_id]
  rw [this, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Category.id_comp]

/-- `assocNat (𝟙 u) X (𝟙 T)` at a letter `X ≅ a ⊙ b` (through `ν`) is the pasting of the two squares, with the event
split by `trWhisk (tlComp₂₁ u ν) T` in front (`assocNat_mid_conj` and `assocNat_id_comp_id`, the tensorators merged). -/
theorem assocNat_mid_comp (u : B) {Y Z W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {X : Y ⟶ W} (ν : a ≫ b ≅ X) (T : B) :
    assocNat (𝟙 u) X (𝟙 T) =
      whiskerRightIso ((trWhisk (tlComp₂₁ u ν) T).symm ≪≫ (tensorRightComp (𝟙 u ⊗ₘ a) (𝟙 u ⊗ₘ b) T).symm)
          (assoc u W T) ≪≫
        squarePaste (assocNat (𝟙 u) a (𝟙 T)) (assocNat (𝟙 u) b (𝟙 T)) ≪≫
        whiskerLeftIso (assoc u Y T)
          (tensorLeftComp u (a ⊗ₘ 𝟙 T) (b ⊗ₘ 𝟙 T) ≪≫ tlWhisk u (tensorRightComp a b T) ≪≫ tlWhisk u (trWhisk ν T)) := by
  rw [assocNat_mid_conj u ν T, assocNat_id_comp_id, tlComp₂₁, trWhisk_trans', Iso.trans_symm]
  simp only [Iso.trans_assoc, whiskerRightIso_trans', whiskerLeftIso_trans', trWhisk_symm']

omit [SyllepticMonoidalBicategory B] in
/-- A right whiskering by a composite, followed by the inverse associator, is the nested right whiskering. -/
theorem whiskerRightIso_comp_assoc_symm {a b c d : B} {f f' : a ⟶ b} (e : f ≅ f') (g : b ⟶ c) (h : c ⟶ d) :
    whiskerRightIso e (g ≫ h) ≪≫ (α_ f' g h).symm = (α_ f g h).symm ≪≫ whiskerRightIso (whiskerRightIso e g) h :=
  Iso.ext (by simp)

/-- `srcRegroup` for a pair source `E : I ⟶ v₁ ⊗ v₂` is the one-strand regroup at `v = v₁ ⊗ v₂` followed by the pentagon
`π_{v₁,v₂,r,T}` (the two-strand nesting letters `a_{v₁,v₂⊗r,T} ⊙ (U ⊗ a)` against `a_{v,r,T} ⊙ a_{v₁,v₂,r⊗T}`) and the
regrouping of `insOne ⊙ a` into `srcIns`. -/
theorem srcRegroup_eq_insOne {v₁ v₂ : B} (E : unitObj B ⟶ v₁ ⊗ v₂) (r T : B) :
    srcRegroup E r T =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (insOneRegroup E r T) (assoc v₁ v₂ (r ⊗ T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (insOne E r ⊗ₘ 𝟙 T) (pentagonator v₁ v₂ r T).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorRightComp (lunitInv r ≫ (E ⊗ₘ 𝟙 r)) (assoc v₁ v₂ r) T ≪≫ trWhisk (α_ _ _ _) T)
          (assoc v₁ (v₂ ⊗ r) T ≫ (𝟙 v₁ ⊗ₘ assoc v₂ r T)) := by
  ext
  simp only [srcRegroup, insOneRegroup, tensorRightComp₃, trWhisk, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.comp_id, Category.id_comp,
    Bicategory.id_whiskerRight]
  rw [associator_naturality_left_assoc]
  rw [← reassoc_of% (whisker_exchange (insOneRegroupCore E r T).hom (pentagonator v₁ v₂ r T).inv)]
  simp only [insOneRegroupCore, bicategoricalIsoComp, 
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, 
    Iso.symm_hom, 
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    comp_whiskerRight, Category.assoc, Category.comp_id, Category.id_comp,
    Bicategory.id_whiskerRight]
  rw [map₂_prod_id_associator_hom]
  simp only [comp_whiskerRight, hom_inv_whiskerRight_assoc]
  rw [associator_inv_naturality_left_assoc, wR_wR_hom_inv_assoc]
  bicategory

end OneStrand

section XiTails

variable {z₁ z₂ : B} (w₁ w₄ : B)

omit [SyllepticMonoidalBicategory B] in
/-- Three 2-cells on the tail `G ⊙ P` pass a 2-cell `η : A ⟶ f ⊙ g` on the head (one `whisker_exchange`, the
associators normalized). -/
theorem exch3 {a b c d e₁ : B} {A : a ⟶ c} {f : a ⟶ b} {g : b ⟶ c} {G : c ⟶ d} {P : d ⟶ e₁}
    {h₁ h₂ h₃ : c ⟶ e₁} {q : a ⟶ e₁} (η : A ⟶ f ≫ g) (θ₁ : G ≫ P ⟶ h₁) (θ₂ : h₁ ⟶ h₂) (θ₃ : h₂ ⟶ h₃)
    (m : f ≫ (g ≫ h₃) ⟶ q) :
    (η ▷ G) ▷ P ≫ (α_ f g G).hom ▷ P ≫ (α_ f (g ≫ G) P).hom ≫ f ◁ (α_ g G P).hom ≫ f ◁ g ◁ θ₁ ≫ f ◁ g ◁ θ₂ ≫
        f ◁ g ◁ θ₃ ≫ m =
      (α_ A G P).hom ≫ A ◁ θ₁ ≫ A ◁ θ₂ ≫ A ◁ θ₃ ≫ η ▷ h₃ ≫ (α_ f g h₃).hom ≫ m := by
  have e : (α_ A G P).hom ≫ (η ▷ (G ≫ P) ≫ (f ≫ g) ◁ (θ₁ ≫ θ₂ ≫ θ₃)) ≫ (α_ f g h₃).hom ≫ m =
      (α_ A G P).hom ≫ (A ◁ (θ₁ ≫ θ₂ ≫ θ₃) ≫ η ▷ h₃) ≫ (α_ f g h₃).hom ≫ m := by
    rw [whisker_exchange]
  simp only [whiskerLeft_comp, Category.assoc] at e
  calc _ = (α_ A G P).hom ≫ η ▷ (G ≫ P) ≫ (f ≫ g) ◁ θ₁ ≫ (f ≫ g) ◁ θ₂ ≫ (f ≫ g) ◁ θ₃ ≫ (α_ f g h₃).hom ≫ m := by
        bicategory
    _ = _ := e

/-- The tail of the two-strand brick `srcAcrossBlock₂`: the letters after the braid, for the event `U_{w₁} ⊗ ins_{w₄} E`. -/
def tailTwo (v₁ v₂ : B) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    ((𝟙 w₁ ⊗ₘ srcIns w₄ E) ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫
        (assoc w₁ (v₁ ⊗ (v₂ ⊗ w₄)) (z₁ ⊗ z₂) ≫
          (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 v₁ ⊗ₘ assoc v₂ w₄ (z₁ ⊗ z₂))))) ≅
      assoc w₁ w₄ (z₁ ⊗ z₂) ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 w₁) (srcIns w₄ E) (𝟙 (z₁ ⊗ z₂)))
      (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 v₁ ⊗ₘ assoc v₂ w₄ (z₁ ⊗ z₂)))) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc w₁ w₄ (z₁ ⊗ z₂)) (tlComp₂₁ w₁ (srcRegroup E w₄ (z₁ ⊗ z₂)).symm)

/-- The tail of the one-strand brick `srcAcrossBlockOne`. -/
def tailOne {v : B} (E : unitObj B ⟶ v) :
    ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ (assoc w₁ (v ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ z₂))) ≅
      assoc w₁ w₄ (z₁ ⊗ z₂) ≫ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂))) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (z₁ ⊗ z₂))) (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ z₂)) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc w₁ w₄ (z₁ ⊗ z₂)) (tlComp₂₁ w₁ (insOneRegroup E w₄ (z₁ ⊗ z₂)).symm)

variable (v₁ v₂ : B) (E : unitObj B ⟶ v₁ ⊗ v₂)

theorem srcAcrossBlock₂_eq_acrossSq :
    srcAcrossBlock₂ w₁ v₁ v₂ w₄ E = (acrossSq z₁ z₂ (𝟙 w₁ ⊗ₘ srcIns w₄ E) (tailTwo w₁ w₄ v₁ v₂ E)).symm := rfl

theorem srcAcrossBlockOne_eq_acrossSq {v : B} (E : unitObj B ⟶ v) :
    srcAcrossBlockOne E w₁ w₄ = (acrossSq z₁ z₂ (𝟙 w₁ ⊗ₘ insOne E w₄) (tailOne w₁ w₄ E)).symm := rfl

set_option maxHeartbeats 2000000 in
/-- **The tails compose**: the two-strand tail, read through the splitting of the event
`U_{w₁} ⊗ srcIns w₄ E ≅ (U_{w₁} ⊗ insOne E w₄) ⊙ (U_{w₁} ⊗ a_{v₁,v₂,w₄})`, is the pasting of the one-strand tail and the
`assoc`-tail (`assocNat_id_comp_id` for the `assocNat` letter, `srcRegroup_eq_insOne` for the regroup, the pentagonator
exchanging with the one-strand letters). -/
theorem tail_comp :
    whiskerRightIso (trWhisk (tlComp₂₁ w₁ (α_ (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (assoc v₁ v₂ w₄))) (z₁ ⊗ z₂)) _ ≪≫
        tailTwo w₁ w₄ v₁ v₂ E =
      whiskerRightIso (tensorRightComp (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) (z₁ ⊗ z₂)).symm _ ≪≫
        squarePaste (tailOne w₁ w₄ E) (tailAssoc w₁ w₄ v₁ v₂) ≪≫
        whiskerLeftIso (assoc w₁ w₄ (z₁ ⊗ z₂))
          (tlComp₂₁ w₁ (α_ (lunitInv (w₄ ⊗ (z₁ ⊗ z₂))) (E ⊗ₘ 𝟙 (w₄ ⊗ (z₁ ⊗ z₂))) (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))))) := by
  unfold tailTwo tailOne tailAssoc
  rw [srcRegroup_eq_insOne, assocNat_mid_comp w₁ (α_ (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (assoc v₁ v₂ w₄)) (z₁ ⊗ z₂),
    ← Iso.trans_assoc, whiskerRightIso_comp_assoc_symm]
  simp only [Iso.trans_assoc, whiskerRightIso_trans', whiskerLeftIso_trans']
  rw [whiskerRightIso_trans_assoc, ← whiskerRightIso_trans', Iso.self_symm_id, whiskerRightIso_refl',
    whiskerRightIso_refl', Iso.refl_trans]
  simp only [tlComp₂₁, Iso.trans_symm, Iso.symm_symm_eq, tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerLeftIso,
    tlWhisk_whiskerRightIso, tlWhisk_associator, Iso.trans_assoc]
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc,]
  rw [associator_naturality_middle_assoc, wL_wR_hom_inv_assoc, associator_naturality_middle_assoc,
    wL_wR_hom_inv_assoc, associator_naturality_middle_assoc, wL_wR_hom_inv_assoc]
  rw [exch3]
  bicategory

end XiTails

/-! ### The reduction of L1'' to L1''₁: the two sides as named isos and the transports along `U_{w₁} ⊗ a_{v₁,v₂,·}` -/

section XiReduction

variable {z₁ z₂ : B} (w₁ w₄ : B) (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The left side of L1''₁ (one strand `v`, `E : I ⟶ v`). -/
def xiL₁ {v : B} (E : unitObj B ⟶ v) :=
  (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂))) ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) (srcAcrossBlockOne E w₁ w₄) ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E w₄)).symm _ ≪≫ α_ _ _ _)

/-- The right side of L1''₁. -/
def xiR₁ {v : B} (E : unitObj B ⟶ v) :=
  tlComp₂₂ w₁ (insOneBottomPast E (srcTop w₄ S)) ≪≫
    whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E w₄) (tlComp₁₂ w₁ (tlComp₁₂ v (jumpUnderTop w₄ S))) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v w₄ S)) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v ⊗ w₄) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₂ z₁ z₂ v w₄)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (mergeTop₃ z₁ z₂ w₁ v w₄))

theorem xiL₁_eq_xiR₁ {v : B} (E : unitObj B ⟶ v) : xiL₁ w₁ w₄ S E = xiR₁ w₁ w₄ S E :=
  jumpsUnderSource_eq_srcAcross₁ E w₁ w₄ S

variable (v₁ v₂ : B) (E : unitObj B ⟶ v₁ ⊗ v₂)

/-- The left side of L1'' (two strands `v₁ v₂`). -/
def xiL₂ :=
  (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) (srcAcrossBlock₂ w₁ v₁ v₂ w₄ E) ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ srcIns w₄ E)).symm _ ≪≫ α_ _ _ _)

/-- The right side of L1''. -/
def xiR₂ :=
  tlComp₂₂ w₁ (srcBottomPast E (srcTop w₄ S)) ≪≫
    whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E) (tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S)))) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S))) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ w₄) S)) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ w₄)) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄)))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₃ z₁ z₂ v₁ v₂ w₄)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄))

/-- The source words of L1'' and of L1''₁ at `v = v₁ ⊗ v₂` differ by the letter `U_{w₁} ⊗ a_{v₁,v₂,w₄⊗Z}`. -/
def xiSrcTransport :
    (𝟙 w₁ ⊗ₘ srcTop w₄ S) ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
      ((𝟙 w₁ ⊗ₘ srcTop w₄ S) ≫ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ z₂)))) ≫ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) :=
  whiskerLeftIso _ (tlComp₁₂ w₁ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm

/-- The target words: `U_{w₁} ⊗ a_{v₁,v₂,w₄⊗Z}` carried back across the block crossing (`crossBlock₃_assoc`), under
the insertion of `S` (`srcBottomPast`), into `E`'s insertion (`srcIns w₄ E = insOne E w₄ ⊙ a_{v₁,v₂,w₄}`). -/
def xiTgtTransport :
    ((𝟙 w₁ ⊗ₘ insOne E w₄) ≫ (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S ≫ crossBlock₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄)) ≫
        (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) ≅
      (𝟙 w₁ ⊗ₘ srcIns w₄ E) ≫ (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (crossBlock₃_assoc w₁ w₄ v₁ v₂) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ w₁ (α_ _ _ _)) _

/-- The three jumps of `S` under `w₄` and `w₁` with the merge, un-whiskered: `U_{w₁} ⊗ srcTop w₄ S ≅ ins_{w₁⊗w₄} S ⊙ ⟦Z ▷ (w₁ w₄)⟧`. -/
def jumpsS₀ : 𝟙 w₁ ⊗ₘ srcTop w₄ S ≅ srcIns (w₁ ⊗ w₄) S ≫ crossBlock₂ z₁ z₂ w₁ w₄ :=
  tlComp₁₂ w₁ (jumpUnderTop w₄ S) ≪≫ whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) (mergeTop₂ z₁ z₂ w₁ w₄)

/-- The four S-moves whiskered by a letter `L` after `w₁ ⊗ (w₄ ⊗ Z)` are `jumpsS₀` whiskered. -/
theorem jumpsS_whisker {Q : B} (L : w₁ ⊗ (w₄ ⊗ (z₁ ⊗ z₂)) ⟶ Q) :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) L ≪≫ α_ _ _ _) ≪≫
        (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) =
      whiskerRightIso (jumpsS₀ w₁ w₄ S) L ≪≫ α_ _ _ _ := by
  ext
  simp only [jumpsS₀, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  bicategory

/-- `srcBottomPast` is natural in the carried letter. -/
theorem srcBottomPast_natural_iso {R R' : B} {G G' : R ⟶ R'} (μ : G' ≅ G) :
    srcBottomPast S G =
      whiskerRightIso μ.symm (srcIns R' S) ≪≫ srcBottomPast S G' ≪≫
        whiskerLeftIso (srcIns R S) (tlWhisk z₁ (tlWhisk z₂ μ)) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← srcBottomPast_natural_right, inv_hom_whiskerRight_assoc]

theorem tlComp₁₂_symm_hom (X : B) {Y Z W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {c : Y ⟶ W} (h : a ≫ b ≅ c) :
    (tlComp₁₂ X h.symm).hom = (tlComp₂₁ X h).inv := by
  simp only [tlComp₁₂, tlComp₂₁, tlWhisk_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom]

omit [SyllepticMonoidalBicategory B] in
theorem wL_wR_cancel {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (x : g ≅ g') (h : c ⟶ d) {k : a ⟶ d}
    (R : (f ≫ g) ≫ h ⟶ k) :
    f ◁ (x.hom ▷ h) ≫ (α_ f g' h).inv ≫ (f ◁ x.inv) ▷ h ≫ R = (α_ f g h).inv ≫ R := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, id_whiskerRight, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
/-- A split of the tail letter moves past a 2-cell of the head letter (`whisker_exchange`, in the shape of
`xiL_transport`). -/
theorem exchA {a b c d e : B} {A : a ⟶ b} {I : a ⟶ c} {C : c ⟶ b} (j : A ⟶ I ≫ C) {X : b ⟶ e} {Y₁ : b ⟶ d}
    {Y₂ : d ⟶ e} (sp : X ⟶ Y₁ ≫ Y₂) {k : a ⟶ e} (R : (I ≫ C ≫ Y₁) ≫ Y₂ ⟶ k) :
    A ◁ sp ≫ (α_ A Y₁ Y₂).inv ≫ (j ▷ Y₁) ▷ Y₂ ≫ (α_ I C Y₁).hom ▷ Y₂ ≫ R =
      j ▷ X ≫ (α_ I C X).hom ≫ I ◁ C ◁ sp ≫ I ◁ (α_ C Y₁ Y₂).inv ≫ (α_ I (C ≫ Y₁) Y₂).inv ≫ R :=
  calc _ = (A ◁ sp ≫ j ▷ (Y₁ ≫ Y₂)) ≫ (α_ (I ≫ C) Y₁ Y₂).inv ≫ (α_ I C Y₁).hom ▷ Y₂ ≫ R := by bicategory
    _ = (j ▷ X ≫ (I ≫ C) ◁ sp) ≫ (α_ (I ≫ C) Y₁ Y₂).inv ≫ (α_ I C Y₁).hom ▷ Y₂ ≫ R := by
        rw [whisker_exchange]
    _ = _ := by bicategory

omit [SyllepticMonoidalBicategory B] in
/-- A 2-cell of the middle letter moves past a 2-cell of the tail (`whisker_exchange`, in the shape of
`xiL_transport`). -/
theorem exchB {a b b' c d e : B} (I : a ⟶ b) {A₁ : b ⟶ c} {G₁ : a ⟶ b'} {I' : b' ⟶ c} (p₁ : I ≫ A₁ ⟶ G₁ ≫ I')
    {T : c ⟶ e} {A₂ : c ⟶ d} {cB : d ⟶ e} (q : T ⟶ A₂ ≫ cB) {k : a ⟶ e} (R : ((G₁ ≫ I') ≫ A₂) ≫ cB ⟶ k) :
    I ◁ A₁ ◁ q ≫ I ◁ (α_ A₁ A₂ cB).inv ≫ (α_ I (A₁ ≫ A₂) cB).inv ≫ (α_ I A₁ A₂).inv ▷ cB ≫ (p₁ ▷ A₂) ▷ cB ≫ R =
      (α_ I A₁ T).inv ≫ p₁ ▷ T ≫ (α_ G₁ I' T).hom ≫ G₁ ◁ I' ◁ q ≫ G₁ ◁ (α_ I' A₂ cB).inv ≫
        (α_ G₁ (I' ≫ A₂) cB).inv ≫ (α_ G₁ I' A₂).inv ▷ cB ≫ R :=
  calc _ = (α_ I A₁ T).inv ≫ ((I ≫ A₁) ◁ q ≫ p₁ ▷ (A₂ ≫ cB)) ≫ (α_ (G₁ ≫ I') A₂ cB).inv ≫ R := by
        bicategory
    _ = (α_ I A₁ T).inv ≫ (p₁ ▷ T ≫ (G₁ ≫ I') ◁ q) ≫ (α_ (G₁ ≫ I') A₂ cB).inv ≫ R := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- `jumpsS_whisker` inside a longer chain. -/
theorem jumpsS_whisker' {Q : B} (L : w₁ ⊗ (w₄ ⊗ (z₁ ⊗ z₂)) ⟶ Q) {Y : w₁ ⊗ w₄ ⟶ Q}
    (rest : srcIns (w₁ ⊗ w₄) S ≫ (crossBlock₂ z₁ z₂ w₁ w₄ ≫ L) ≅ Y) :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) L ≪≫ α_ _ _ _) ≪≫
        (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
        rest =
      whiskerRightIso (jumpsS₀ w₁ w₄ S) L ≪≫ α_ _ _ _ ≪≫ rest := by
  rw [← Iso.trans_assoc (whiskerRightIso (jumpsS₀ w₁ w₄ S) L), ← jumpsS_whisker]
  simp only [Iso.trans_assoc]

/-- R1 in iso form. -/
theorem jumpUnderStrand_natural (w : B) {T T' : B} (a : T ⟶ T') :
    tlComp₂₂ w (srcBottomPast S a) ≪≫
        whiskerRightIso (jumpUnderStrand w T S) (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ a))) =
      whiskerLeftIso (𝟙 w ⊗ₘ a) (jumpUnderStrand w T' S) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPast S (𝟙 w ⊗ₘ a)) (crossUnder z₁ z₂ w T') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcIns (w ⊗ T) S) (crossUnder_natural w a) ≪≫ (α_ _ _ _).symm := by
  have h := jumpUnderStrand_isModif S w a
  unfold IsModif at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at h ⊢
  exact h.symm

/-- The two-strand chain of the right side of L1'' at the level of the strands `v₁ v₂` (no `w₁`): the top jump
under `v₂, v₁`, the jumps under `v₂` and `v₁`, the merges `(v₂, w₄)` under `v₁` and `(v₁ | v₂ w₄)`. -/
def inner₂ : 𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ srcTop w₄ S) ≅ srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S ≫ crossBlock₃ z₁ z₂ v₁ v₂ w₄ :=
  tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S)) ≪≫
    (whiskerRightIso (tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S)) _ ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand v₁ (v₂ ⊗ w₄) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄))) ≪≫
    whiskerLeftIso _ (mergeTop₃ z₁ z₂ v₁ v₂ w₄)

/-- `U_{v₁} ⊗ (U_{v₂} ⊗ s) ≅ a• ⊙ (U_{v₁⊗v₂} ⊗ s) ⊙ a` for `s = srcTop w₄ S` (the book of `slotKappa`). -/
def topBook₁ : 𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ srcTop w₄ S) ≅
    assocInv v₁ v₂ w₄ ≫ ((𝟙 (v₁ ⊗ v₂) ⊗ₘ srcTop w₄ S) ≫ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) :=
  c5_bookOf (slotKappa v₁ v₂ (srcTop w₄ S)).symm

/-- The letter `a_{v₁,v₂,w₄}` carried across the bundle's block crossing, which becomes the block crossing of the
three strands: a `rebr` (the same braid `b_{Z, v₁v₂w₄}`). -/
def blockSq₂₃ :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc v₁ v₂ w₄)) ≫ crossBlock₃ z₁ z₂ v₁ v₂ w₄ ≅
      crossBlock₂ z₁ z₂ (v₁ ⊗ v₂) w₄ ≫ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂)) :=
  rebr (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom v₁) (.atom v₂) (.atom w₄))))
      (wBlock₃ (.atom z₁) (.atom z₂) (.atom v₁) (.atom v₂) (.atom w₄)
        (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄))))))
    (.comp (wBlock₂ (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)
        (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄))))
      (.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂)))))

/-- The end book: the square of `a` past the insertion of `S` and across the block crossing (`blockSq₂₃`). -/
def topBook₂ :
    assocInv v₁ v₂ w₄ ≫ ((srcIns ((v₁ ⊗ v₂) ⊗ w₄) S ≫ crossBlock₂ z₁ z₂ (v₁ ⊗ v₂) w₄) ≫
        assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) ≅
      srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S ≫ crossBlock₃ z₁ z₂ v₁ v₂ w₄ :=
  (c5_bookOf (compNat (srcBottomPast S (assoc v₁ v₂ w₄)) (blockSq₂₃ w₄ v₁ v₂))).symm

/-- `tlComp₁₂` under a bundle `X ⊗ Y`: splitting a letter under `Y` then under `X` is splitting it under `X ⊗ Y`,
between the `slotKappa` squares (`slotKappa_symm_isModif`, `slotKappa_comp`). -/
theorem IsModif.tlComp₁₂_bundle (X Y : B) {R R' R'' : B} {a : R ⟶ R''} {a' : R ⟶ R'} {b' : R' ⟶ R''}
    (h : a ≅ a' ≫ b') :
    IsModif (slotKappa X Y a).symm (compNat (slotKappa X Y a').symm (slotKappa X Y b').symm)
      (tlComp₁₂ X (tlComp₁₂ Y h)).hom (tlComp₁₂ (X ⊗ Y) h).hom := by
  have h₁ := slotKappa_symm_isModif X Y h.hom
  have h₂ : IsModif (slotKappa X Y (a' ≫ b')).symm (compNat (slotKappa X Y a').symm (slotKappa X Y b').symm)
      (tlComp₂₁ X (tensorLeftComp Y a' b')).inv (tensorLeftComp (X ⊗ Y) a' b').inv := by
    refine IsModif.of_conj_eq _ _ ?_
    rw [slotKappa_comp]
    ext
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, compNat_hom, squarePaste, Category.assoc]
  refine IsModif.congr_cell (IsModif.trans' h₁ h₂) ?_ ?_
  · simp only [tlComp₁₂, tlComp₂₁, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      tlWhisk, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
      Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [map₂_id_prod_comp, Category.assoc]
  · simp only [tlComp₁₂, Iso.trans_hom, Iso.symm_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- The top jump under `v₂` then `v₁` against the top jump under `v₁ ⊗ v₂`: `tlComp₁₂` under the bundle. -/
theorem topJump_isModif :
    IsModif (slotKappa v₁ v₂ (srcTop w₄ S)).symm
      (compNat (slotKappa v₁ v₂ (srcIns w₄ S)).symm (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm)
      (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S))).hom (tlComp₁₂ (v₁ ⊗ v₂) (jumpUnderTop w₄ S)).hom :=
  IsModif.tlComp₁₂_bundle v₁ v₂ (jumpUnderTop w₄ S)

/-- L1 at `(v₁, v₂, .atom w₄)` as a modification, whiskered on the right by the top crossing under the bundle. -/
theorem jumpsL1_isModif :
    IsModif (compNat (sqIns v₁ v₂ w₄ S) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm)
      (compNat (sqEnd v₁ v₂ (.atom w₄) S) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm)
      ((tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S) ≪≫
          (whiskerRightIso (jumpUnderStrand v₁ (v₂ ⊗ w₄) S) _ ≪≫ α_ _ _ _) ≪≫
          whiskerLeftIso (srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S) (mergeUnder₂ z₁ z₂ v₁ v₂ (.atom w₄))).hom ▷
        (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄)))
      ((jumpUnderStrand (v₁ ⊗ v₂) w₄ S).hom ▷ (𝟙 (v₁ ⊗ v₂) ⊗ₘ crossTop z₁ z₂ w₄)) := by
  have h := total_isModif v₁ v₂ (.atom w₄) S
  rw [stageIII_tu_eq, stageIII_ut_eq] at h
  exact IsModif.compNat_left h _

/-- **(R5a) The merges against the bundle's merge**: `mergeBlockTop₂` under the insertion against
`mergeTop₂ (v₁⊗v₂) w₄` under the insertion, from the end square of L1 pasted with the `slotKappa` square of the top
crossing to the square of `topBook₂`. Everything is structural: the `srcBottomPast S a•` parts coincide and the rest
is a `rebr` identity (`bundleRebr`, `mergeBlockTop₂`, `mergeTop₂`, `blockRebr₂₃`, `slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)`)
by `rebr_eq_cell`. Proof by G2 (JumpXiR_G2_R5ab.lean, md5 fcb803908e0b880f972f24c93206e605). -/
theorem mergeEnd_isModif :
    IsModif
      (whiskerLeftIso (assoc v₁ v₂ w₄) (α_ (srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S) (crossBlock₂T z₁ z₂ v₁ v₂ w₄)
          (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))).symm ≪≫
        compNat (sqEnd v₁ v₂ (.atom w₄) S) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm ≪≫
        whiskerRightIso (α_ (srcIns ((v₁ ⊗ v₂) ⊗ w₄) S) (crossUnder z₁ z₂ (v₁ ⊗ v₂) w₄)
          (𝟙 (v₁ ⊗ v₂) ⊗ₘ crossTop z₁ z₂ w₄)) (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))))
      (compNat (srcBottomPast S (assoc v₁ v₂ w₄)) (blockSq₂₃ w₄ v₁ v₂))
      (srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S ◁ (mergeBlockTop₂ z₁ z₂ v₁ v₂ w₄).hom)
      (srcIns ((v₁ ⊗ v₂) ⊗ w₄) S ◁ (mergeTop₂ z₁ z₂ (v₁ ⊗ v₂) w₄).hom) := by
  -- the end square is the carry of `a` past the insertion pasted with the bookkeeping square `c5_Q₂` (`c5_sqEnd_eq`);
  -- re-associated, the modification axiom is one of the second squares (`IsModif.compNat_right`)
  have hn : (whiskerLeftIso (assoc v₁ v₂ w₄) (α_ (srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S) (crossBlock₂T z₁ z₂ v₁ v₂ w₄)
          (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))).symm ≪≫
        compNat (sqEnd v₁ v₂ (.atom w₄) S) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm ≪≫
        whiskerRightIso (α_ (srcIns ((v₁ ⊗ v₂) ⊗ w₄) S) (crossUnder z₁ z₂ (v₁ ⊗ v₂) w₄)
          (𝟙 (v₁ ⊗ v₂) ⊗ₘ crossTop z₁ z₂ w₄)) (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂)))) =
      compNat (srcBottomPast S (assoc v₁ v₂ w₄))
        (compNat (c5_Q₂ v₁ v₂ (.atom w₄)) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm) := by
    rw [c5_sqEnd_eq]
    exact (compNat_assoc' (srcBottomPast S (assoc v₁ v₂ w₄)) (c5_Q₂ v₁ v₂ (.atom w₄))
      (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm).symm
  rw [hn]
  refine IsModif.compNat_right _ ?_
  -- the rest is bookkeeping around the hexagon `(hexR Z (v₁ ⊗ v₂) w₄)⁻¹`, the same atom inside both merges:
  -- `mergeTop₂` at the bundle `v₁ ⊗ v₂` refined to the two-strand words (`rebr_subst`), `slotKappa` as the cell
  -- `assocNatR`, `compNat` of two bookkeeping cells (`c5_cellCompNat`), then the context lemmas of MergeAssoc
  have hs₁ : rebr (Word.comp (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom (v₁ ⊗ v₂)) (.atom w₄)) (.whiskerL (Obj.atom (v₁ ⊗ v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄)))) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom (v₁ ⊗ v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) (Obj.atom (v₁ ⊗ v₂)) (.atom w₄))).comp ((wHexRTgt ((Obj.atom z₁).tensor (.atom z₂)) (Obj.atom (v₁ ⊗ v₂)) (.atom w₄)).comp ((Word.assocInv (Obj.atom (v₁ ⊗ v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc (Obj.atom (v₁ ⊗ v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂)))))) (by exact id rfl) = rebr (Word.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)) (.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄)))) (((Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄))).comp ((wHexRTgt ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)).comp ((Word.assocInv ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂)))))) (by exact id rfl) :=
    (eq_of_heq (rebr_subst ((Obj.atom (some v₁)).tensor (Obj.atom (some v₂)) : Obj (Option B)) (v₁ ⊗ v₂) (Word.comp (wCrossUnder (.atom (some z₁)) (.atom (some z₂)) (Obj.atom (none : Option B)) (.atom (some w₄))) (.whiskerL (Obj.atom (none : Option B)) (wCrossTop (.atom (some z₁)) (.atom (some z₂)) (.atom (some w₄))))) (((Word.assocInv (.atom (some z₁)) (.atom (some z₂)) ((Obj.atom (none : Option B)).tensor (.atom (some w₄)))).comp (Word.assocInv ((Obj.atom (some z₁)).tensor (.atom (some z₂))) (Obj.atom (none : Option B)) (.atom (some w₄)))).comp ((wHexRTgt ((Obj.atom (some z₁)).tensor (.atom (some z₂))) (Obj.atom (none : Option B)) (.atom (some w₄))).comp ((Word.assocInv (Obj.atom (none : Option B)) (.atom (some w₄)) ((Obj.atom (some z₁)).tensor (.atom (some z₂)))).comp (Word.assoc (Obj.atom (none : Option B)) (.atom (some w₄)) ((Obj.atom (some z₁)).tensor (.atom (some z₂))))))) rfl rfl)).symm
  have hs₂ : rebr (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom (v₁ ⊗ v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) (Obj.atom (v₁ ⊗ v₂)) (.atom w₄))).comp ((wHexRSrc ((Obj.atom z₁).tensor (.atom z₂)) (Obj.atom (v₁ ⊗ v₂)) (.atom w₄)).comp ((Word.assocInv (Obj.atom (v₁ ⊗ v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc (Obj.atom (v₁ ⊗ v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂)))))) (wBlock₂ (.atom z₁) (.atom z₂) (Obj.atom (v₁ ⊗ v₂)) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom (v₁ ⊗ v₂)).tensor (.atom w₄)))) (by exact id rfl) = rebr (((Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄))).comp ((wHexRSrc ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)).comp ((Word.assocInv ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂)))))) (wBlock₂ (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄)))) (by exact id rfl) :=
    (eq_of_heq (rebr_subst ((Obj.atom (some v₁)).tensor (Obj.atom (some v₂)) : Obj (Option B)) (v₁ ⊗ v₂) (((Word.assocInv (.atom (some z₁)) (.atom (some z₂)) ((Obj.atom (none : Option B)).tensor (.atom (some w₄)))).comp (Word.assocInv ((Obj.atom (some z₁)).tensor (.atom (some z₂))) (Obj.atom (none : Option B)) (.atom (some w₄)))).comp ((wHexRSrc ((Obj.atom (some z₁)).tensor (.atom (some z₂))) (Obj.atom (none : Option B)) (.atom (some w₄))).comp ((Word.assocInv (Obj.atom (none : Option B)) (.atom (some w₄)) ((Obj.atom (some z₁)).tensor (.atom (some z₂)))).comp (Word.assoc (Obj.atom (none : Option B)) (.atom (some w₄)) ((Obj.atom (some z₁)).tensor (.atom (some z₂))))))) (wBlock₂ (.atom (some z₁)) (.atom (some z₂)) (Obj.atom (none : Option B)) (.atom (some w₄)) (.braid ((Obj.atom (some z₁)).tensor (.atom (some z₂))) ((Obj.atom (none : Option B)).tensor (.atom (some w₄))))) rfl rfl)).symm
  have hT : mergeTop₂ z₁ z₂ (v₁ ⊗ v₂) w₄ =
      rebrConj (Word.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)) (.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄)))) (wBlock₂ (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄)))) (ctxIso ((Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄))) (hexW ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)).symm ((Word.assocInv ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))))) := by
    rw [mergeTop₂_rebrConj]
    unfold rebrConj
    rw [hs₁, hs₂]
    rfl
  have hbκ : ((Word.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))).braids = ((Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (.atom w₄)))).comp (Word.whiskerL (.atom v₁) (Word.whiskerL (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))))).braids := rfl
  have hκ : slotKappa v₁ v₂ (crossTop z₁ z₂ w₄) = rebr ((Word.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))) ((Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (.atom w₄)))).comp (Word.whiskerL (.atom v₁) (Word.whiskerL (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))))) hbκ := by
    rw [rebr_eq_cell (Cell.assocNatR (.atom v₁) (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))) hbκ]
    rfl
  have hκ' : (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm = rebr ((Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (.atom w₄)))).comp (Word.whiskerL (.atom v₁) (Word.whiskerL (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))))) ((Word.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))) hbκ.symm := by
    rw [hκ]; exact rebr_symm _ _ _
  have compNat_rebr : ∀ {P Q R S' T U : Obj B} {x : Word P Q} {s₁ : Word Q R} {s₂ : Word R S'} {t₁ : Word P T}
      {y₁ : Word T R} {t₂ : Word T U} {y : Word U S'} (h₁ : (x.comp s₁).braids = (t₁.comp y₁).braids)
      (h₂ : (y₁.comp s₂).braids = (t₂.comp y).braids) (h : (x.comp (s₁.comp s₂)).braids = ((t₁.comp t₂).comp y).braids),
      compNat (rebr (x.comp s₁) (t₁.comp y₁) h₁) (rebr (y₁.comp s₂) (t₂.comp y) h₂) =
        rebr (x.comp (s₁.comp s₂)) ((t₁.comp t₂).comp y) h := by
    intro P Q R S' T U x s₁ s₂ t₁ y₁ t₂ y h₁ h₂ h
    exact (rebr_eq_cell (c5_cellCompNat (threeFoldBraid_quasistrictBookkeeping _ _ h₁).some
      (threeFoldBraid_quasistrictBookkeeping _ _ h₂).some) h).symm
  have hbc : ((Word.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom v₁) (.atom v₂) (.atom w₄)))).comp ((wBlock₂T (.atom z₁) (.atom z₂) (.atom v₁) (.atom v₂) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)))).comp (Word.whiskerL (.atom v₁) (Word.whiskerL (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄)))))).braids = ((Word.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)) (.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄)))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))).braids := rfl
  have e : whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc v₁ v₂ w₄)) (mergeBlockTop₂ z₁ z₂ v₁ v₂ w₄) ≪≫ blockSq₂₃ w₄ v₁ v₂ =
      compNat (c5_Q₂ v₁ v₂ (.atom w₄)) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm ≪≫
        whiskerRightIso (mergeTop₂ z₁ z₂ (v₁ ⊗ v₂) w₄) (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) := by
    rw [mergeBlockTop₂_rebrConj, hT, hκ']
    unfold c5_Q₂ blockSq₂₃
    show wlIso (Word.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom v₁) (.atom v₂) (.atom w₄)))) (rebrConj (Word.comp (wBlock₂T (.atom z₁) (.atom z₂) (.atom v₁) (.atom v₂) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)))) (Word.whiskerL (.atom v₁) (Word.whiskerL (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))))) (wBlock₃ (.atom z₁) (.atom z₂) (.atom v₁) (.atom v₂) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄))))) (ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom v₁) (.atom v₂) (.atom w₄)))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄)))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄))) (hexW ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)).symm ((Word.assocInv ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp ((Word.assoc ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))))) _ _) ≪≫ rebr ((Word.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom v₁) (.atom v₂) (.atom w₄)))).comp (wBlock₃ (.atom z₁) (.atom z₂) (.atom v₁) (.atom v₂) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄)))))) (Word.comp (wBlock₂ (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄)))) (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))) _ = compNat (rebr (Word.comp (Word.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom v₁) (.atom v₂) (.atom w₄)))) (wBlock₂T (.atom z₁) (.atom z₂) (.atom v₁) (.atom v₂) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂))))) (Word.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)) (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (.atom w₄))))) _) (rebr ((Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (.atom w₄)))).comp (Word.whiskerL (.atom v₁) (Word.whiskerL (.atom v₂) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))))) ((Word.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))) _) ≪≫ wrIso (rebrConj (Word.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)) (.whiskerL ((Obj.atom v₁).tensor (.atom v₂)) (wCrossTop (.atom z₁) (.atom z₂) (.atom w₄)))) (wBlock₂ (.atom z₁) (.atom z₂) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄)))) (ctxIso ((Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄))) (hexW ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)).symm ((Word.assocInv ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))))) _ _) (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))
    erw [compNat_rebr _ _ hbc, rebrConj_wlIso, rebrConj_wl_ctx, rebrConj_trans_rebr, rebrConj_wrIso, rebrConj_ctx_wr,
      rebr_trans_rebrConj]
    erw [rebrConj_ctx' (hexW ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)).symm ((Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄))).comp (Word.assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄))) (((Word.assocInv ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂))).comp (Word.assoc ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄) ((Obj.atom z₁).tensor (.atom z₂)))).comp (Word.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂)))))]
    rotate_left; exact id rfl; exact id rfl
  unfold IsModif
  exact congrArg Iso.hom e

/-- The letter `U_{w₁} ⊗ a_{v₁,v₂,w₄}` carried across the block crossing of `w₁` over the bundle, which becomes the block
crossing of the four strands: a `rebr`. -/
def blockSq₃₄ :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄))) ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄ ≅
      crossBlock₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄ ≫ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) :=
  rebr (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.whiskerL (.atom w₁)
        (.assoc (.atom v₁) (.atom v₂) (.atom w₄)))))
      (wBlock₄ (.atom z₁) (.atom z₂) (.atom w₁) (.atom v₁) (.atom v₂) (.atom w₄)
        (.braid ((Obj.atom z₁).tensor (.atom z₂))
          ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄)))))))
    (.comp (wBlock₃ (.atom z₁) (.atom z₂) (.atom w₁) ((Obj.atom v₁).tensor (.atom v₂)) (.atom w₄)
        (.braid ((Obj.atom z₁).tensor (.atom z₂))
          ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (.atom v₂)).tensor (.atom w₄)))))
      (.whiskerL (.atom w₁) (.assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (.atom z₂))))))

/-- **(R5c)** `crossBlock₃_assoc` (built from `acrossSq`: `slotKappaInv`, `braidNat (𝟙 Z) _`, `tailAssoc`) is the inverse of
the `rebr` `blockSq₃₄`: every piece is a `rebr` (`assocNat_id_id_eq_rebr`, `icW_id_left_eq_rebr`, `braidNat_id_eq_rebr`,
`pentagonator_eq_rebr`, `associator_eq_rebr`), so `rebr_eq_cell`. Proof by G2 (farm-out R5c of `JumpXiR_stmt.lean`,
`lean/.sandbox/G2/G3handoff/jumpxir/JumpXiR_G2_R5c.lean`, md5 cee8817e933645f1c0720b0b762750f9): the explicit bookkeeping
`Cell` inline, `braidNatR` at the braiding-free event with `hv` kept as a hypothesis. -/
theorem crossBlock₃_assoc_eq :
    crossBlock₃_assoc (z₁ := z₁) (z₂ := z₂) w₁ w₄ v₁ v₂ = (blockSq₃₄ (z₁ := z₁) (z₂ := z₂) w₁ w₄ v₁ v₂).symm := by
  -- the explicit bookkeeping cell of `acrossSq z₁ z₂ (U_{w₁} ⊗ a) tailAssoc`, piece by piece: `compNat` is
  -- `compAssoc⁻¹, compR, compAssoc, compL, compAssoc⁻¹`; `slotKappaInv` is `assocInvNatR`; `braidNat (𝟙 Z) _` is
  -- `braidNatR`; `tailAssoc` is `compAssoc⁻¹, compR assocNatM, compAssoc, compL (whiskerLComp, whiskerL pentagon,
  -- whiskerLComp⁻¹), compAssoc⁻¹`
  -- `crossBlock₃_assoc` is `acrossSq⁻¹` (the two `≪⊗≫` junctions are identities)
  have e : crossBlock₃_assoc (z₁ := z₁) (z₂ := z₂) w₁ w₄ v₁ v₂ =
      (acrossSq z₁ z₂ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) (tailAssoc w₁ w₄ v₁ v₂)).symm := by
    ext
    simp only [crossBlock₃_assoc, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id,
      id_whiskerRight, Iso.hom_inv_id]
  rw [e]
  unfold blockSq₃₄
  congr 1
  -- the strand event `U_{w₁} ⊗ a` has no braiding
  have hv : (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))).braids = [] := rfl
  rw [rebr_eq_cell
    (let Z : Obj B := (Obj.atom z₁).tensor (.atom z₂)
     let V : Obj B := (Obj.atom v₁).tensor (.atom v₂)
     let Wp : Obj B := (Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄)))
     let Wm : Obj B := (Obj.atom w₁).tensor (V.tensor (.atom w₄))
     let aV : Word (V.tensor (.atom w₄)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄))) :=
       .assoc (.atom v₁) (.atom v₂) (.atom w₄)
     let wG : Word Wm Wp := .whiskerL (.atom w₁) aV
     let P₂ : Word (((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄))).tensor Z)
         ((Obj.atom v₁).tensor (((Obj.atom v₂).tensor (.atom w₄)).tensor Z)) :=
       .assoc (.atom v₁) ((Obj.atom v₂).tensor (.atom w₄)) Z
     let P₃ : Word ((Obj.atom v₁).tensor (((Obj.atom v₂).tensor (.atom w₄)).tensor Z))
         ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor ((Obj.atom w₄).tensor Z))) :=
       .whiskerL (.atom v₁) (.assoc (.atom v₂) (.atom w₄) Z)
     let Q₁ : Word ((V.tensor (.atom w₄)).tensor Z) (V.tensor ((Obj.atom w₄).tensor Z)) := .assoc V (.atom w₄) Z
     let Q₂ : Word (V.tensor ((Obj.atom w₄).tensor Z)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor ((Obj.atom w₄).tensor Z))) :=
       .assoc (.atom v₁) (.atom v₂) ((Obj.atom w₄).tensor Z)
     let aW' : Word (Wp.tensor Z) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄))).tensor Z)) :=
       .assoc (.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (.atom w₄))) Z
     let aW : Word (Wm.tensor Z) ((Obj.atom w₁).tensor ((V.tensor (.atom w₄)).tensor Z)) := .assoc (.atom w₁) (V.tensor (.atom w₄)) Z
     let S₃ := aW'.comp (.whiskerL (.atom w₁) (P₂.comp P₃))
     let T₃ := aW.comp (.whiskerL (.atom w₁) Q₁)
     let Zw := Word.whiskerL (.atom w₁) Q₂
     let cTail : Cell ((wG.whiskerR Z).comp S₃) (T₃.comp Zw) :=
       .trans (.symm (.compAssoc (wG.whiskerR Z) aW' (.whiskerL (.atom w₁) (P₂.comp P₃))))
         (.trans (.compR (.assocNatM (.atom w₁) aV Z) (.whiskerL (.atom w₁) (P₂.comp P₃)))
           (.trans (.compAssoc aW (.whiskerL (.atom w₁) (aV.whiskerR Z)) (.whiskerL (.atom w₁) (P₂.comp P₃)))
             (.trans (.compL aW (.trans (.trans (.whiskerLComp (.atom w₁) (aV.whiskerR Z) (P₂.comp P₃))
                   (.whiskerL (.atom w₁) (.pentagon (.atom v₁) (.atom v₂) (.atom w₄) Z)))
                 (.symm (.whiskerLComp (.atom w₁) Q₁ Q₂))))
               (.symm (.compAssoc aW (.whiskerL (.atom w₁) Q₁) Zw)))))
     let cInner : Cell ((Word.whiskerL Z wG).comp ((Word.braid Z Wp).comp S₃)) (((Word.braid Z Wm).comp T₃).comp Zw) :=
       .trans (.symm (.compAssoc (.whiskerL Z wG) (.braid Z Wp) S₃))
         (.trans (.compR (.braidNatR Z wG hv) S₃)
           (.trans (.compAssoc (.braid Z Wm) (wG.whiskerR Z) S₃)
             (.trans (.compL (.braid Z Wm) cTail) (.symm (.compAssoc (.braid Z Wm) T₃ Zw)))))
     (Cell.trans (.symm (.compAssoc (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) wG)) (.assocInv (.atom z₁) (.atom z₂) Wp)
           ((Word.braid Z Wp).comp S₃)))
       (.trans (.compR (.assocInvNatR (.atom z₁) (.atom z₂) wG) ((Word.braid Z Wp).comp S₃))
         (.trans (.compAssoc (.assocInv (.atom z₁) (.atom z₂) Wm) (.whiskerL Z wG) ((Word.braid Z Wp).comp S₃))
           (.trans (.compL (.assocInv (.atom z₁) (.atom z₂) Wm) cInner)
             (.symm (.compAssoc (.assocInv (.atom z₁) (.atom z₂) Wm) ((Word.braid Z Wm).comp T₃) Zw))))) :
       Cell _ _)) rfl]
  rfl

set_option maxHeartbeats 400000 in
/-- **(R5b) The merges of `w₁` over the bundle against the merge of `w₁` over the three strands**: `mergeTop₄` under the
insertion against `mergeTop₃ w₁ (v₁⊗v₂) w₄` under the insertion, from the square of the `w₁`-jump's end (`srcBottomPast`
of `U_{w₁} ⊗ a`, `crossUnder_natural`) pasted with `U_{w₁} ⊗ blockSq₂₃`, to the square of `U_{w₁} ⊗ a` past the insertion and
across the four-strand block crossing (`blockSq₃₄`). The `srcBottomPast S (U_{w₁} ⊗ a)` letters coincide
(`IsModif.compNat_right`). The rest is not a pure `rebr` identity: the two hexagon atoms differ (`mergeTop₄` has
`hexRVar₁ Z w₁ (v₁ ⊗ (v₂ ⊗ w₄))`, `mergeTop₃` has `hexRVar₁ Z w₁ ((v₁ ⊗ v₂) ⊗ w₄)`), so the proof uses the modification
axiom `hexRVar₁_isModif (𝟙 Z) (𝟙 w₁) (assoc v₁ v₂ w₄)` with the squares turned into bookkeeping cells
(`whiskerNatRight_braidNat_id_id`, `compNat_conj_middle`, `tlComp₂₂_eq_whiskerNatLeft`) and pasted with the `rebr`
context squares of the two merges (`mergeTop₃` refined to the two-strand words by `rebr_subst`); final assembly by an
explicit `Eq.trans` chain. Proof by G2 (JumpXiR_G2_R5ab.lean, md5 fcb803908e0b880f972f24c93206e605). -/
theorem mergeEndOuter_isModif :
    IsModif
      (whiskerLeftIso (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) (α_ (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S)
          (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) (𝟙 w₁ ⊗ₘ crossBlock₃ z₁ z₂ v₁ v₂ w₄)).symm ≪≫
        compNat ((α_ _ _ _).symm ≪≫
            whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder_natural w₁ (assoc v₁ v₂ w₄)) ≪≫
            (α_ _ _ _).symm)
          (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂)) ≪≫
        whiskerRightIso (α_ (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder z₁ z₂ w₁ ((v₁ ⊗ v₂) ⊗ w₄))
          (𝟙 w₁ ⊗ₘ crossBlock₂ z₁ z₂ (v₁ ⊗ v₂) w₄)) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))))
      (compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (blockSq₃₄ w₁ w₄ v₁ v₂))
      (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S ◁ (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄).hom)
      (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S ◁ (mergeTop₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄).hom) := by
  -- (1) the first square is the carry of `U_{w₁} ⊗ a` past the insertion (`compNat` by definition); re-associated,
  -- the modification axiom is one of the second squares (`IsModif.compNat_right`)
  have hn : (whiskerLeftIso (𝟙 w₁ ⊗ₘ (assoc v₁ v₂ w₄)) (α_ (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S)
          (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) (𝟙 w₁ ⊗ₘ crossBlock₃ z₁ z₂ v₁ v₂ w₄)).symm ≪≫
        compNat ((α_ _ _ _).symm ≪≫
            whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ (assoc v₁ v₂ w₄))) (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder_natural w₁ (assoc v₁ v₂ w₄)) ≪≫
            (α_ _ _ _).symm)
          (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂)) ≪≫
        whiskerRightIso (α_ (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder z₁ z₂ w₁ ((v₁ ⊗ v₂) ⊗ w₄))
          (𝟙 w₁ ⊗ₘ crossBlock₂ z₁ z₂ (v₁ ⊗ v₂) w₄)) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂)))) =
      compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ (assoc v₁ v₂ w₄)))
        (compNat (crossUnder_natural w₁ (assoc v₁ v₂ w₄)) (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂))) :=
    (compNat_assoc' (srcBottomPast S (𝟙 w₁ ⊗ₘ (assoc v₁ v₂ w₄))) (crossUnder_natural w₁ (assoc v₁ v₂ w₄))
      (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂))).symm
  rw [hn]
  refine IsModif.compNat_right _ ?_
  -- (2) the braids of all the words involved agree
  have hb₂ : (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))).braids = (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))).braids := rfl
  have hbS : (Word.comp (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))).braids = (Word.comp (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))).braids := rfl
  have hbT : (Word.comp (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Word.comp (Word.assocInv ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.whiskerR (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.whiskerL (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) (Word.assocInv (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))).braids = (Word.comp (Word.comp (Word.assocInv ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.whiskerR (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.whiskerL (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.assocInv (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))))))) (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))).braids := rfl
  have hbPre : (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))).braids = (Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).braids := rfl
  have hbPost : (Word.comp (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))).braids = (Word.comp (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))).braids := rfl
  have hbM : (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))).braids = (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))).braids := rfl
  have hbB : (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))).braids = (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))).braids := rfl
  have hb4 : (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))).braids = (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).braids := rfl
  have hb3 : (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))).braids = (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).braids := rfl
  have hb4' : (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))).braids = (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))).braids := rfl
  have hb3' : (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))).braids = (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))).braids := rfl
  -- (3) the second square of the source is a bookkeeping cell: `crossUnder_natural` is five bookkeeping squares
  -- (`assocInvNatR`, `assocInvNatR`, `interchange`, `assocNatR`, `U_{w₁} ⊗ assocNatR`) pasted with `U_{w₁} ⊗ blockSq₂₃`
  have hn₂ : compNat (crossUnder_natural w₁ (assoc v₁ v₂ w₄)) (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂)) = (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) := by
    rw [rebr_eq_cell (c5_cellCompNat (c5_cellCompNat (Cell.assocInvNatR (Obj.atom z₁) (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (c5_cellCompNat (Cell.assocInvNatR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) (c5_cellCompNat (Cell.symm (Cell.interchange (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)) (Or.inr rfl))) (c5_cellCompNat (Cell.assocNatR (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) (Cell.trans (Cell.whiskerLComp (Obj.atom w₁) (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) (Cell.trans (Cell.whiskerL (Obj.atom w₁) (Cell.assocNatR (Obj.atom z₁) (Obj.atom z₂) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Cell.symm (Cell.whiskerLComp (Obj.atom w₁) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))))))))))) (Cell.trans (Cell.whiskerLComp (Obj.atom w₁) (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Cell.trans (Cell.whiskerL (Obj.atom w₁) (threeFoldBraid_quasistrictBookkeeping (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))) rfl).some) (Cell.symm (Cell.whiskerLComp (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))))))) hb₂]
    rfl
  -- (4) `mergeTop₃` at the bundle `v₁ ⊗ v₂`, refined to the two-strand words (`rebr_subst`)
  have hs₃ : rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom (v₁ ⊗ v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom (v₁ ⊗ v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom (v₁ ⊗ v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom (v₁ ⊗ v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom (v₁ ⊗ v₂)).tensor (Obj.atom w₄)))) (by exact id rfl) = rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (by exact id rfl) :=
    (eq_of_heq (rebr_subst ((Obj.atom (some v₁)).tensor (Obj.atom (some v₂)) : Obj (Option B)) (v₁ ⊗ v₂) (Word.comp (wCrossUnder (Obj.atom (some z₁)) (Obj.atom (some z₂)) (Obj.atom (some w₁)) ((Obj.atom (none : Option B)).tensor (Obj.atom (some w₄)))) (Word.whiskerL (Obj.atom (some w₁)) (wBlock₂ (Obj.atom (some z₁)) (Obj.atom (some z₂)) (Obj.atom (none : Option B)) (Obj.atom (some w₄)) (Word.braid ((Obj.atom (some z₁)).tensor (Obj.atom (some z₂))) ((Obj.atom (none : Option B)).tensor (Obj.atom (some w₄))))))) (wBlock₃ (Obj.atom (some z₁)) (Obj.atom (some z₂)) (Obj.atom (some w₁)) (Obj.atom (none : Option B)) (Obj.atom (some w₄)) (wHexR ((Obj.atom (some z₁)).tensor (Obj.atom (some z₂))) (Obj.atom (some w₁)) ((Obj.atom (none : Option B)).tensor (Obj.atom (some w₄))))) rfl rfl)).symm
  -- (5) the hexagon `R₁(Z, w₁, −)` is natural in its third argument along `a_{v₁,v₂,w₄}` (`hexRVar₁_isModif`); its two
  -- squares are bookkeeping cells once the unit constraints are moved into the slot forms (`slotKappaInv`,
  -- `blockInterchange` by `whiskerNatRight_braidNat_id_id`, `slotKappa`, `tlComp₂₂`)
  have eS : braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ (assoc v₁ v₂ w₄)) = (rebr (Word.comp (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))) hbS) := by
    rw [rebr_eq_cell (Cell.braidNatR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) rfl) hbS]
    rfl
  have hK' : whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁)) (assoc v₁ v₂ w₄) =
      (whiskerRightIso (tensorIdLeft (z₁ ⊗ z₂) w₁ (assoc v₁ v₂ w₄)) (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (v₁ ⊗ (v₂ ⊗ w₄))) ≪≫ (blockInterchange (braid (z₁ ⊗ z₂) w₁) (assoc v₁ v₂ w₄))) ≪≫
        whiskerLeftIso (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 ((v₁ ⊗ v₂) ⊗ w₄)) (tensorIdLeft w₁ (z₁ ⊗ z₂) (assoc v₁ v₂ w₄)).symm := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    exact whiskerNatRight_braidNat_id_id (z₁ ⊗ z₂) w₁ (assoc v₁ v₂ w₄)
  have eT' : compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁) (assoc v₁ v₂ w₄)) (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁)) (assoc v₁ v₂ w₄)) (compNat (assocNat (𝟙 w₁) (𝟙 (z₁ ⊗ z₂)) (assoc v₁ v₂ w₄)) (compNat (whiskerNatLeft (𝟙 w₁) (braidNat (𝟙 (z₁ ⊗ z₂)) (assoc v₁ v₂ w₄))) (assocInvNat (𝟙 w₁) (assoc v₁ v₂ w₄) (𝟙 (z₁ ⊗ z₂)))))) = compNat (slotKappaInv (z₁ ⊗ z₂) w₁ (assoc v₁ v₂ w₄)) (compNat (blockInterchange (braid (z₁ ⊗ z₂) w₁) (assoc v₁ v₂ w₄)) (compNat (slotKappa w₁ (z₁ ⊗ z₂) (assoc v₁ v₂ w₄)) (compNat (tlComp₂₂ w₁ (braidNat (𝟙 (z₁ ⊗ z₂)) (assoc v₁ v₂ w₄))) (assocInvNat (𝟙 w₁) (assoc v₁ v₂ w₄) (𝟙 (z₁ ⊗ z₂)))))) := by
    rw [hK', compNat_conj_middle, compNat_whiskerRight, ← compNat_whiskerRight (tensorIdLeft (z₁ ⊗ z₂) w₁ (assoc v₁ v₂ w₄)) (blockInterchange (braid (z₁ ⊗ z₂) w₁) (assoc v₁ v₂ w₄)),
      ← compNat_conj_middle (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁) (assoc v₁ v₂ w₄)) (tensorIdLeft (z₁ ⊗ z₂) w₁ (assoc v₁ v₂ w₄)), ← tlComp₂₂_eq_whiskerNatLeft]
    rfl
  have eT : compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁) (assoc v₁ v₂ w₄)) (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁)) (assoc v₁ v₂ w₄)) (compNat (assocNat (𝟙 w₁) (𝟙 (z₁ ⊗ z₂)) (assoc v₁ v₂ w₄)) (compNat (whiskerNatLeft (𝟙 w₁) (braidNat (𝟙 (z₁ ⊗ z₂)) (assoc v₁ v₂ w₄))) (assocInvNat (𝟙 w₁) (assoc v₁ v₂ w₄) (𝟙 (z₁ ⊗ z₂)))))) = (rebr (Word.comp (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Word.comp (Word.assocInv ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.whiskerR (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.whiskerL (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) (Word.assocInv (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))) (Word.comp (Word.comp (Word.assocInv ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.whiskerR (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.whiskerL (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.assocInv (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))))))) (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))) hbT) := by
    rw [eT', rebr_eq_cell (c5_cellCompNat (Cell.assocInvNatR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) (c5_cellCompNat (Cell.symm (Cell.interchange (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)) (Or.inr rfl))) (c5_cellCompNat (Cell.assocNatR (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) (c5_cellCompNat (Cell.trans (Cell.whiskerLComp (Obj.atom w₁) (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) (Cell.trans (Cell.whiskerL (Obj.atom w₁) (Cell.braidNatR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)) rfl)) (Cell.symm (Cell.whiskerLComp (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerR (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))))))) (Cell.assocInvNatM (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))))))) hbT]
    rfl
  have hH := IsModif.congr_sq (hexRVar₁_isModif (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁) (assoc v₁ v₂ w₄)) eS eT
  -- (6) the inverse hexagons in their contexts: the contexts are bookkeeping squares, pasted
  have hPre := IsModif.compNat_right (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) hbPre) (IsModif.compNat_left (IsModif.symm_iso hH) (rebr (Word.comp (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))) (Word.comp (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbPost))
  have eM : compNat (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) hbPre) (compNat (rebr (Word.comp (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Word.comp (Word.assocInv ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.whiskerR (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.comp (Word.whiskerL (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) (Word.assocInv (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))) (Word.comp (Word.comp (Word.assocInv ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.whiskerR (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.comp (Word.whiskerL (Obj.atom w₁) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.assocInv (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))))))) (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))) hbT) (rebr (Word.comp (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))) (Word.comp (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbPost)) = (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM) :=
    (rebr_eq_cell (c5_cellCompNat (threeFoldBraid_quasistrictBookkeeping _ _ hbPre).some
      (c5_cellCompNat (threeFoldBraid_quasistrictBookkeeping _ _ hbT).some
        (threeFoldBraid_quasistrictBookkeeping _ _ hbPost).some)) hbM).symm
  have eB : compNat (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) hbPre) (compNat (rebr (Word.comp (Word.whiskerL ((Obj.atom z₁).tensor (Obj.atom z₂)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄)))) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂)))) hbS) (rebr (Word.comp (Word.whiskerR (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂)))))))) (Word.comp (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbPost)) = blockSq₃₄ w₁ w₄ v₁ v₂ := by
    unfold blockSq₃₄
    exact (rebr_eq_cell (c5_cellCompNat (threeFoldBraid_quasistrictBookkeeping _ _ hbPre).some
      (c5_cellCompNat (threeFoldBraid_quasistrictBookkeeping _ _ hbS).some
        (threeFoldBraid_quasistrictBookkeeping _ _ hbPost).some)) hbB).symm
  have hCtx := IsModif.congr_sq hPre eM eB
  have iso_eq : ∀ {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R} {n : x ≫ s ≅ t ≫ y}
      {n' : x ≫ s' ≅ t' ≫ y} (θ : s ≅ s') (θ' : t ≅ t'), IsModif n n' θ.hom θ'.hom →
      whiskerLeftIso x θ ≪≫ n' = n ≪≫ whiskerRightIso θ' y := by
    intro P Q R S x s s' t t' y n n' θ θ' h
    unfold IsModif at h
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] using h
  have hex : whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval)) ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂ =
      (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval :=
    iso_eq (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval)) (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) hCtx
  -- (7) the bookkeeping halves of the two merges
  have hM₁ : whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM) =
      (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval := by
    rw [← rebr_compL (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4 hb4', ← rebr_compR (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))) hb3 hb3']
    exact (rebr_trans _ _ _ hb4' hbM).trans (rebr_trans _ _ _ hb₂ hb3').symm
  -- (8) assemble
  have e : whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ (assoc v₁ v₂ w₄)))) (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄) ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂ =
      (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ whiskerRightIso (mergeTop₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) := by
    unfold mergeTop₄ mergeTop₃
    rw [hs₃]
    show whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4 ≪≫ (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval))) ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂ =
      (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3 ≪≫ (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval
    have s1 : whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4 ≪≫ (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval))) ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂ =
        (whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval))) ≪≫
          blockSq₃₄ w₁ w₄ v₁ v₂ :=
      congrArg (fun q => q ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂) (whiskerLeftIso_trans' (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval)))
    have s2 : (whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval))) ≪≫
          blockSq₃₄ w₁ w₄ v₁ v₂ =
        whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ (whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval)) ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂) :=
      Iso.trans_assoc _ _ _
    have s3 : whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ (whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ (v₁ ⊗ (v₂ ⊗ w₄))).symm (Word.comp (Word.assoc (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.comp (Word.assoc (Obj.atom v₁) ((Obj.atom v₂).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom v₁) (Word.assoc (Obj.atom v₂) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))))).eval)) ≪≫ blockSq₃₄ w₁ w₄ v₁ v₂) =
        whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ ((rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) :=
      congrArg (fun q => whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ q) hex
    have s4 : whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ ((rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) =
        (whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM)) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval :=
      (Iso.trans_assoc _ _ _).symm
    have s5 : (whiskerLeftIso (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))).eval (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄))))) hb4) ≪≫ (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (wBlock₄ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))) (Word.comp (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hbM)) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval =
        ((rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval :=
      congrArg (fun q => q ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) hM₁
    have s6 : ((rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval =
        (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ (whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) :=
      Iso.trans_assoc _ _ _
    have s7 : (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ (whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval ≪≫ whiskerRightIso (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval) =
        (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ whiskerRightIso (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3 ≪≫ (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval :=
      congrArg (fun q => (rebr (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄))))) (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))) (Word.whiskerL (Obj.atom w₁) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom v₁) (Obj.atom v₂) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) ((Obj.atom v₁).tensor ((Obj.atom v₂).tensor (Obj.atom w₄)))))))) (Word.comp (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂)))))) hb₂) ≪≫ q) (whiskerRightIso_trans' (rebr (Word.comp (wCrossUnder (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄))) (Word.whiskerL (Obj.atom w₁) (wBlock₂ (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (Word.braid ((Obj.atom z₁).tensor (Obj.atom z₂)) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))))) (wBlock₃ (Obj.atom z₁) (Obj.atom z₂) (Obj.atom w₁) ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) (wHexR ((Obj.atom z₁).tensor (Obj.atom z₂)) (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))) hb3) (whiskerLeftIso (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom w₁).tensor (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)))).eval (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) w₁ ((v₁ ⊗ v₂) ⊗ w₄)).symm (Word.comp (Word.assoc (Obj.atom w₁) (((Obj.atom v₁).tensor (Obj.atom v₂)).tensor (Obj.atom w₄)) ((Obj.atom z₁).tensor (Obj.atom z₂))) (Word.whiskerL (Obj.atom w₁) (Word.assoc ((Obj.atom v₁).tensor (Obj.atom v₂)) (Obj.atom w₄) ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval)) (Word.whiskerL (Obj.atom w₁) (Word.assoc (Obj.atom v₁) (Obj.atom v₂) ((Obj.atom w₄).tensor ((Obj.atom z₁).tensor (Obj.atom z₂))))).eval).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  unfold IsModif
  exact (congrArg Iso.hom e).trans (congrArg
    (fun q => Iso.hom q ≫ (mergeTop₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄).hom ▷ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂)))) hn₂.symm)

/-- The core transport as one modification: from the `slotKappa` square of the top letter to the square of `a` past the
insertion and across the block crossing. -/
theorem innerTotal_isModif :
    IsModif (slotKappa v₁ v₂ (srcTop w₄ S)).symm
      (compNat (srcBottomPast S (assoc v₁ v₂ w₄)) (blockSq₂₃ w₄ v₁ v₂))
      (inner₂ w₄ S v₁ v₂).hom (jumpsS₀ (v₁ ⊗ v₂) w₄ S).hom := by
  have hA := topJump_isModif w₄ S v₁ v₂
  have hB := jumpsL1_isModif w₄ S v₁ v₂
  have hC := mergeEnd_isModif w₄ S v₁ v₂
  have hα : IsModif (compNat (sqEnd v₁ v₂ (.atom w₄) S) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm)
      (whiskerLeftIso (assoc v₁ v₂ w₄) (α_ (srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S) (crossBlock₂T z₁ z₂ v₁ v₂ w₄)
          (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))).symm ≪≫
        compNat (sqEnd v₁ v₂ (.atom w₄) S) (slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)).symm ≪≫
        whiskerRightIso (α_ (srcIns ((v₁ ⊗ v₂) ⊗ w₄) S) (crossUnder z₁ z₂ (v₁ ⊗ v₂) w₄)
          (𝟙 (v₁ ⊗ v₂) ⊗ₘ crossTop z₁ z₂ w₄)) (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))))
      (α_ _ _ _).hom (α_ _ _ _).hom :=
    IsModif.of_conj_sides _ _ rfl
  have htot := IsModif.trans' hA (IsModif.trans' hB (IsModif.trans' hα hC))
  have hE2 : (tlComp₁₂ (v₁ ⊗ v₂) (jumpUnderTop w₄ S)).hom ≫
      (jumpUnderStrand (v₁ ⊗ v₂) w₄ S).hom ▷ (𝟙 (v₁ ⊗ v₂) ⊗ₘ crossTop z₁ z₂ w₄) ≫ (α_ _ _ _).hom ≫
        srcIns ((v₁ ⊗ v₂) ⊗ w₄) S ◁ (mergeTop₂ z₁ z₂ (v₁ ⊗ v₂) w₄).hom = (jumpsS₀ (v₁ ⊗ v₂) w₄ S).hom := by
    simp only [jumpsS₀, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hm : crossUnder z₁ z₂ v₁ (v₂ ⊗ w₄) ◁ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄)).hom ≫
        (mergeTop₃ z₁ z₂ v₁ v₂ w₄).hom =
      (α_ (crossUnder z₁ z₂ v₁ (v₂ ⊗ w₄)) (𝟙 v₁ ⊗ₘ crossUnder z₁ z₂ v₂ w₄)
          (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))).inv ≫
        (mergeUnder₂ z₁ z₂ v₁ v₂ (.atom w₄)).hom ▷ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄)) ≫
        (mergeBlockTop₂ z₁ z₂ v₁ v₂ w₄).hom :=
    congrArg Iso.hom (mergeTop_assoc z₁ z₂ v₁ v₂ w₄)
  have hE1 : (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S))).hom ≫
      ((tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S)).hom ≫
          ((jumpUnderStrand v₁ (v₂ ⊗ w₄) S).hom ▷ (𝟙 v₁ ⊗ₘ crossUnder z₁ z₂ v₂ w₄) ≫ (α_ _ _ _).hom) ≫
          srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S ◁ (mergeUnder₂ z₁ z₂ v₁ v₂ (.atom w₄)).hom) ▷
        (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄)) ≫ (α_ _ _ _).hom ≫
        srcIns (v₁ ⊗ (v₂ ⊗ w₄)) S ◁ (mergeBlockTop₂ z₁ z₂ v₁ v₂ w₄).hom = (inner₂ w₄ S v₁ v₂).hom := by
    simp only [inner₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    rw [← whiskerLeft_comp, hm]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    try dsimp only [Obj.eval]
    bicategory
  exact IsModif.congr_cell htot hE1 hE2

/-- **The core transport of L1''**: the two-strand chain at `v₁ v₂` is the one-strand chain at `v₁ ⊗ v₂`
(`jumpsS₀`) conjugated by `a•_{v₁,v₂,w₄}` and `a_{v₁,v₂,w₄⊗Z}`, between the books of the top letter and of the end
word. Route: L1 (`jumpUnderStrand_tensor` at `(v₁, v₂, .atom w₄)`) for the two jumps and `mergeUnder₂`;
`slotKappa_symm_isModif`/`slotKappa_comp` for the top jump under `v₂, v₁` against the top jump under `v₁ ⊗ v₂`;
`mergeTop_assoc` for the merges; `blockRebr₂₃` against `bundleRebr`, `mergeBlockTop₂`, `mergeTop₂ (v₁⊗v₂) w₄` and
`slotKappa v₁ v₂ (crossTop z₁ z₂ w₄)` by `rebr_eq_cell`. -/
theorem innerTransport :
    inner₂ w₄ S v₁ v₂ =
      topBook₁ w₄ S v₁ v₂ ≪≫
        whiskerLeftIso (assocInv v₁ v₂ w₄)
          (whiskerRightIso (jumpsS₀ (v₁ ⊗ v₂) w₄ S) (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂)))) ≪≫
        topBook₂ w₄ S v₁ v₂ := by
  have e := IsModif.book_trans (innerTotal_isModif w₄ S v₁ v₂)
  rw [← Iso.trans_assoc (topBook₁ w₄ S v₁ v₂)]
  unfold topBook₁ topBook₂
  rw [e]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

omit [SyllepticMonoidalBicategory B] in
theorem IsModif.bookE_trans {P P' R S' : B} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {s s' : P' ⟶ R}
    {t t' : P ⟶ S'} {y : S' ⟶ R} {n : e ≫ s ≅ t ≫ y} {n' : e ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'}
    (h : IsModif n n' θ.hom θ'.hom) :
    bookOfE ε n ≪≫ whiskerLeftIso e' (whiskerRightIso θ' y) = θ ≪≫ bookOfE ε n' :=
  Iso.ext (IsModif.bookE_eq ε h)

/-- The right side's chain after the insertion of `E`, two strands: the lifted `inner₂`, the jump under `w₁`, `mergeTop₄`. -/
def outer₂ : 𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ srcTop w₄ S)) ≅
    srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄ :=
  tlComp₁₂ w₁ (inner₂ w₄ S v₁ v₂) ≪≫ whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ w₄)) S) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S) (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄)

/-- The right side's chain after the insertion of `E`, one strand `v₁ ⊗ v₂`: the lifted `jumpsS₀`, the jump under `w₁`,
`mergeTop₃`. -/
def outer₁ : 𝟙 w₁ ⊗ₘ (𝟙 (v₁ ⊗ v₂) ⊗ₘ srcTop w₄ S) ≅
    srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S ≫ crossBlock₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄ :=
  tlComp₁₂ w₁ (jumpsS₀ (v₁ ⊗ v₂) w₄ S) ≪≫ whiskerRightIso (jumpUnderStrand w₁ ((v₁ ⊗ v₂) ⊗ w₄) S) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (mergeTop₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄)

/-- The counit of `U_{w₁} ⊗ a ⊣ U_{w₁} ⊗ a•`. -/
abbrev wEps : (𝟙 w₁ ⊗ₘ assocInv v₁ v₂ w₄) ≫ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) ≅ 𝟙 (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) :=
  whiskerLeftEquivCounit w₁ (assocCounit v₁ v₂ w₄)

/-- The book of the top letter's square under `w₁`. -/
def outerBook₁ := bookOfE (wEps w₁ w₄ v₁ v₂) (tlComp₂₂ w₁ (slotKappa v₁ v₂ (srcTop w₄ S)).symm)

/-- The end book under `w₁`: `U_{w₁} ⊗ a` past the insertion of `S` and across the four-strand block crossing. -/
def outerBook₂ :=
  (bookOfE (wEps w₁ w₄ v₁ v₂)
    (compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (blockSq₃₄ w₁ w₄ v₁ v₂))).symm

/-- The outer transport as one modification: the lifted core (`IsModif.tlComp₁₂`), the `w₁`-jump's naturality (R1), the
merges (R5b). -/
theorem outerTotal_isModif :
    IsModif (tlComp₂₂ w₁ (slotKappa v₁ v₂ (srcTop w₄ S)).symm)
      (compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (blockSq₃₄ w₁ w₄ v₁ v₂))
      (outer₂ w₁ w₄ S v₁ v₂).hom (outer₁ w₁ w₄ S v₁ v₂).hom := by
  have h₁ := IsModif.tlComp₁₂ w₁ (innerTotal_isModif w₄ S v₁ v₂)
  have h₂ := IsModif.compNat_left (jumpUnderStrand_isModif S w₁ (assoc v₁ v₂ w₄))
    (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂))
  have h₃ : IsModif
      (compNat ((α_ _ _ _).symm ≪≫
          whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder_natural w₁ (assoc v₁ v₂ w₄)) ≪≫
          (α_ _ _ _).symm)
        (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂)))
      (whiskerLeftIso (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) (α_ (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S)
          (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) (𝟙 w₁ ⊗ₘ crossBlock₃ z₁ z₂ v₁ v₂ w₄)).symm ≪≫
        compNat ((α_ _ _ _).symm ≪≫
            whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄))) ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder_natural w₁ (assoc v₁ v₂ w₄)) ≪≫
            (α_ _ _ _).symm)
          (tlComp₂₂ w₁ (blockSq₂₃ w₄ v₁ v₂)) ≪≫
        whiskerRightIso (α_ (srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S) (crossUnder z₁ z₂ w₁ ((v₁ ⊗ v₂) ⊗ w₄))
          (𝟙 w₁ ⊗ₘ crossBlock₂ z₁ z₂ (v₁ ⊗ v₂) w₄)) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))))
      (α_ _ _ _).hom (α_ _ _ _).hom :=
    IsModif.of_conj_sides _ _ rfl
  have h₄ := mergeEndOuter_isModif w₁ w₄ S v₁ v₂
  have htot := IsModif.trans' h₁ (IsModif.trans' h₂ (IsModif.trans' h₃ h₄))
  refine IsModif.congr_cell htot ?_ ?_
  · simp only [outer₂, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  · simp only [outer₁, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]

/-- **The outer transport**: the two-strand chain under `w₁` is the one-strand chain conjugated by `U_{w₁} ⊗ a•` and
`U_{w₁} ⊗ a`, between the two books. -/
theorem outerTransport :
    outer₂ w₁ w₄ S v₁ v₂ =
      outerBook₁ w₁ w₄ S v₁ v₂ ≪≫
        whiskerLeftIso (𝟙 w₁ ⊗ₘ assocInv v₁ v₂ w₄)
          (whiskerRightIso (outer₁ w₁ w₄ S v₁ v₂) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂)))) ≪≫
        outerBook₂ w₁ w₄ S v₁ v₂ := by
  have e := IsModif.bookE_trans (wEps w₁ w₄ v₁ v₂) (outerTotal_isModif w₁ w₄ S v₁ v₂)
  rw [← Iso.trans_assoc (outerBook₁ w₁ w₄ S v₁ v₂)]
  unfold outerBook₁ outerBook₂
  rw [e]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `srcBottomPast E` at `v₁ ⊗ v₂` is `insOneBottomPast E` pasted with `slotKappa v₁ v₂` (`srcBottomPast_eq_compNat`,
`compNat_assoc`), between the two splittings of `srcIns`. -/
theorem srcBottomPast_eq_insOne_slotKappa {R R' : B} (G : R ⟶ R') :
    srcBottomPast E G =
      whiskerLeftIso G (α_ (lunitInv R') (E ⊗ₘ 𝟙 R') (assoc v₁ v₂ R')).symm ≪≫
        compNat (insOneBottomPast E G) (slotKappa v₁ v₂ G) ≪≫
        whiskerRightIso (α_ (lunitInv R) (E ⊗ₘ 𝟙 R) (assoc v₁ v₂ R)).symm.symm (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ G)) := by
  rw [insOneBottomPast, compNat_assoc, ← srcBottomPast_eq_compNat]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight, Category.comp_id]

/-- The right side of L1''₁ after the insertion of `E` (its moves 2–6, under `U_{w₁} ⊗ insOne E w₄`). -/
def rest₁ : 𝟙 w₁ ⊗ₘ (𝟙 (v₁ ⊗ v₂) ⊗ₘ srcTop w₄ S) ≅
    srcIns (w₁ ⊗ ((v₁ ⊗ v₂) ⊗ w₄)) S ≫ crossBlock₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄ :=
  tlComp₁₂ w₁ (tlComp₁₂ (v₁ ⊗ v₂) (jumpUnderTop w₄ S)) ≪≫
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand (v₁ ⊗ v₂) w₄ S)) _ ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand w₁ ((v₁ ⊗ v₂) ⊗ w₄) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₂ z₁ z₂ (v₁ ⊗ v₂) w₄))) ≪≫
    whiskerLeftIso _ (mergeTop₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄)

/-- The right side of L1'' after the insertion of `E` (its moves 2–8, under `U_{w₁} ⊗ srcIns w₄ E`). -/
def rest₂ : 𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ srcTop w₄ S)) ≅
    srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄ :=
  tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S))) ≪≫
    (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S))) _ ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ w₄) S)) _ ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ w₄)) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₃ z₁ z₂ v₁ v₂ w₄))) ≪≫
    whiskerLeftIso _ (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄)

theorem xiR₁_eq : xiR₁ w₁ w₄ S E = tlComp₂₂ w₁ (insOneBottomPast E (srcTop w₄ S)) ≪≫
    whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E w₄) (rest₁ w₁ w₄ S v₁ v₂) := by
  simp only [xiR₁, rest₁, whiskerLeftIso_trans', Iso.trans_assoc]

theorem xiR₂_eq : xiR₂ w₁ w₄ S v₁ v₂ E = tlComp₂₂ w₁ (srcBottomPast E (srcTop w₄ S)) ≪≫
    whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E) (rest₂ w₁ w₄ S v₁ v₂) := by
  simp only [xiR₂, rest₂, whiskerLeftIso_trans', Iso.trans_assoc]

omit [SyllepticMonoidalBicategory B] in
/-- A 2-cell of the head letter moves past two 2-cells of the tail (`whisker_exchange`, in the shape of `rest₁_eq`). -/
theorem exchD {a b c d : B} {A : a ⟶ b} {I : a ⟶ c} {C : c ⟶ b} (j : A ⟶ I ≫ C) {X X' Y : b ⟶ d}
    (ψ₁ : X ⟶ X') (ψ₂ : X' ⟶ Y) {k : a ⟶ d} (m : I ≫ (C ≫ Y) ⟶ k) :
    j ▷ X ≫ (α_ I C X).hom ≫ I ◁ (C ◁ ψ₁) ≫ I ◁ (C ◁ ψ₂) ≫ m = A ◁ ψ₁ ≫ A ◁ ψ₂ ≫ j ▷ Y ≫ (α_ I C Y).hom ≫ m :=
  calc _ = (j ▷ X ≫ (I ≫ C) ◁ (ψ₁ ≫ ψ₂)) ≫ (α_ I C Y).hom ≫ m := by bicategory
    _ = (A ◁ (ψ₁ ≫ ψ₂) ≫ j ▷ Y) ≫ (α_ I C Y).hom ≫ m := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The one-strand tail is `outer₁`: the lifted `jumpsS₀` with the `w₁`-jump moved past the merge. -/
theorem rest₁_eq : rest₁ w₁ w₄ S v₁ v₂ = outer₁ w₁ w₄ S v₁ v₂ := by
  ext
  simp only [rest₁, outer₁, jumpsS₀, tlComp₁₂, tlComp₂₁, tlWhisk_trans, tlWhisk_whiskerRightIso,
    tlWhisk_whiskerLeftIso, tlWhisk_associator, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [exchD]

omit [SyllepticMonoidalBicategory B] in
/-- Five tail 2-cells past a head 2-cell (the shape of `rest₂_eq`). -/
theorem exchD5 {a b c d : B} {A : a ⟶ b} {I : a ⟶ c} {C : c ⟶ b} (j : A ⟶ I ≫ C) {X₀ X₁ X₂ X₃ X₄ X₅ : b ⟶ d}
    (ψ₁ : X₀ ⟶ X₁) (ψ₂ : X₁ ⟶ X₂) (ψ₃ : X₂ ⟶ X₃) (ψ₄ : X₃ ⟶ X₄) (ψ₅ : X₄ ⟶ X₅) {k : a ⟶ d}
    (m : I ≫ (C ≫ X₅) ⟶ k) :
    j ▷ X₀ ≫ (α_ I C X₀).hom ≫ I ◁ (C ◁ ψ₁) ≫ I ◁ (C ◁ ψ₂) ≫ I ◁ (C ◁ ψ₃) ≫ I ◁ (C ◁ ψ₄) ≫ I ◁ (C ◁ ψ₅) ≫ m =
      A ◁ ψ₁ ≫ A ◁ ψ₂ ≫ A ◁ ψ₃ ≫ A ◁ ψ₄ ≫ A ◁ ψ₅ ≫ j ▷ X₅ ≫ (α_ I C X₅).hom ≫ m :=
  calc _ = (j ▷ X₀ ≫ (I ≫ C) ◁ (ψ₁ ≫ ψ₂ ≫ ψ₃ ≫ ψ₄ ≫ ψ₅)) ≫ (α_ I C X₅).hom ≫ m := by bicategory
    _ = (A ◁ (ψ₁ ≫ ψ₂ ≫ ψ₃ ≫ ψ₄ ≫ ψ₅) ≫ j ▷ X₅) ≫ (α_ I C X₅).hom ≫ m := by rw [← whisker_exchange]
    _ = _ := by bicategory

omit [SyllepticMonoidalBicategory B] in
/-- A tail 2-cell under the second letter past two head 2-cells (the shape of `rest₂_eq`). -/
theorem exchG {a b c d : B} {A A' : a ⟶ b} {D : a ⟶ c} {E : c ⟶ b} (η₁ : A ⟶ A') (η₂ : A' ⟶ D ≫ E) {X X' : b ⟶ d}
    (θ : X ⟶ X') {k : a ⟶ d} (m : D ≫ (E ≫ X') ⟶ k) :
    η₁ ▷ X ≫ η₂ ▷ X ≫ (α_ D E X).hom ≫ D ◁ (E ◁ θ) ≫ m = A ◁ θ ≫ η₁ ▷ X' ≫ η₂ ▷ X' ≫ (α_ D E X').hom ≫ m :=
  calc _ = ((η₁ ≫ η₂) ▷ X ≫ (D ≫ E) ◁ θ) ≫ (α_ D E X').hom ≫ m := by bicategory
    _ = (A ◁ θ ≫ (η₁ ≫ η₂) ▷ X') ≫ (α_ D E X').hom ≫ m := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The two-strand tail is `outer₂`: the lifted `inner₂` with the `w₁`-jump moved past the merges. -/
theorem rest₂_eq : rest₂ w₁ w₄ S v₁ v₂ = outer₂ w₁ w₄ S v₁ v₂ := by
  ext
  simp only [rest₂, outer₂, inner₂, tlComp₁₂, tlComp₂₁, tlWhisk_trans, tlWhisk_whiskerRightIso,
    tlWhisk_whiskerLeftIso, tlWhisk_associator, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, 
    whiskerLeft_hom_inv_assoc]
  rw [exchD5, exchG]

/-- **The `E`-letter**: the two-strand `srcBottomPast` under `w₁` is the source transport, the one-strand
`insOneBottomPast` under `w₁`, the `slotKappa` square under `w₁` and the merge of `insOne E w₄ ⊙ a` into `srcIns w₄ E`. -/
theorem eLetter_eq :
    tlComp₂₂ w₁ (srcBottomPast E (srcTop w₄ S)) =
      xiSrcTransport w₁ w₄ S v₁ v₂ E ≪≫
        whiskerRightIso (tlComp₂₂ w₁ (insOneBottomPast E (srcTop w₄ S))) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E w₄) (tlComp₂₂ w₁ (slotKappa v₁ v₂ (srcTop w₄ S))) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ w₁ (α_ (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (assoc v₁ v₂ w₄)))
          (𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ srcTop w₄ S))) := by
  rw [srcBottomPast_eq_insOne_slotKappa, tlComp₂₂_conj_letters, tlComp₂₂_compNat]
  ext
  simp only [xiSrcTransport, tlComp₁₂, tlComp₂₁, compNat, tlWhisk_symm, Iso.symm_symm_eq, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **The two-strand brick is the one-strand brick pasted with the `assoc`-brick**, after the event
`U_{w₁} ⊗ srcIns w₄ E` is split as `(U_{w₁} ⊗ insOne E w₄) ⊙ (U_{w₁} ⊗ a_{v₁,v₂,w₄})` (`acrossSq_natural`, `tail_comp`,
`acrossSq_conj_last`, `acrossSq_comp`). -/
theorem srcAcrossBlock₂_eq_one :
    srcAcrossBlock₂ w₁ v₁ v₂ w₄ E =
      whiskerLeftIso (crossBlock₂ z₁ z₂ w₁ w₄)
          (tlComp₂₁ w₁ (α_ (lunitInv (w₄ ⊗ (z₁ ⊗ z₂))) (E ⊗ₘ 𝟙 (w₄ ⊗ (z₁ ⊗ z₂)))
            (assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))))).symm ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcAcrossBlockOne E w₁ w₄) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) ≪≫
          α_ _ _ _ ≪≫
          whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ insOne E w₄)))
            (acrossSq z₁ z₂ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) (tailAssoc w₁ w₄ v₁ v₂)).symm ≪≫
          (α_ _ _ _).symm) ≪≫
        whiskerRightIso (tlComp₂₁ z₁ (tensorLeftComp z₂ (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)))
          (crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄) ≪≫
        whiskerRightIso (tlWhisk z₁ (tlWhisk z₂ (tlComp₂₁ w₁ (α_ (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (assoc v₁ v₂ w₄)))))
          (crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄) := by
  rw [srcAcrossBlock₂_eq_acrossSq,
    acrossSq_natural z₁ z₂ (tlComp₂₁ w₁ (α_ (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (assoc v₁ v₂ w₄))), tail_comp,
    ← Iso.trans_assoc (whiskerRightIso (tensorRightComp _ _ _).symm _), acrossSq_conj_last, acrossSq_comp,
    srcAcrossBlockOne_eq_acrossSq]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, squarePaste]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv]

set_option maxHeartbeats 2000000 in
/-- **(L1'' left, transported)**: the left side of L1'' is the left side of L1''₁ at `v = v₁ ⊗ v₂`, whiskered by
`U_{w₁} ⊗ a_{v₁,v₂,w₄⊗Z}`, between the two transports. The jumps of `S` and the merge commute with the `E`-letter
(whisker exchange); `srcAcrossBlock₂ = srcAcrossBlockOne ⊙ braidNat (𝟙 Z) (U_{w₁} ⊗ a)` by `braidNat_comp`
(SlotRemovalSteps l.1436); `srcBottomPast S (G ≫ a) = squarePaste …` by `srcBottomPast_comp` (SrcCarry l.241). -/
theorem xiL_transport :
    xiL₂ w₁ w₄ S v₁ v₂ E =
      xiSrcTransport w₁ w₄ S v₁ v₂ E ≪≫ whiskerRightIso (xiL₁ w₁ w₄ S E) _ ≪≫ xiTgtTransport w₁ w₄ S v₁ v₂ E := by
  -- Route (from the flat forms of both sides): (1) the E-letter split `tlWhisk w₁ α_ ≫ tensorLeftComp⁻¹` (xiSrcTransport)
  -- commutes past the four S-moves (whisker exchange); (2) the bricks: `srcRegroup E w₄ Z = insOneRegroup E w₄ Z` with the
  -- pentagonator (v₁ v₂ w₄ Z) under w₁; `assocNat (𝟙 w₁) (G ≫ H) (𝟙 Z)`, `braidNat (𝟙 Z) (G ≫ H)`, `tensorIdLeft z₁ z₂ (G ≫ H)`,
  -- `assocInvNat (𝟙 z₁) (𝟙 z₂) (G ≫ H)` split into the pieces at G = U_{w₁} ⊗ insOne E w₄ and H = U_{w₁} ⊗ a_{v₁,v₂,w₄}
  -- (`assocNat_comp`, `braidNat_comp` + `braidNat_natural`, `tensorIdLeft_symm_trans_tensorLeftComp`); (3) `srcBottomPast_comp`
  -- for `srcBottomPast S (G ≫ H)`, after exchanging `srcBottomPast S G⁻¹` past the `H`-brick pieces; (4) `bicategory`.
  simp only [xiL₂, xiL₁, xiSrcTransport, xiTgtTransport, jumpsS_whisker']
  rw [srcAcrossBlock₂_eq_one,
    srcBottomPast_natural_iso S (tlComp₂₁ w₁ (α_ (lunitInv w₄) (E ⊗ₘ 𝟙 w₄) (assoc v₁ v₂ w₄))),
    srcBottomPast_comp S (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)]
  ext
  simp only [crossBlock₃_assoc, bicategoricalIsoComp, squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, tlComp₁₂_symm_hom,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, id_whiskerRight,
    Category.comp_id, Category.id_comp]
  rw [wL_wR_cancel, wL_wR_cancel, exchA, exchB]
  bicategory

/-- **(L1'' right, transported)**: the right side of L1'' is the right side of L1''₁ at `v = v₁ ⊗ v₂`, whiskered by
`U_{w₁} ⊗ a_{v₁,v₂,w₄⊗Z}`, between the two transports. `srcBottomPast E = insOneBottomPast E ⊙ slotKappa v₁ v₂`
(`srcBottomPast_eq_compNat`); `mergeTop_assoc` at `(v₁, v₂, w₄)` turns the merges `(v₂,w₄), (v₁ | v₂w₄)` into
`mergeUnder₂ z₁ z₂ v₁ v₂ (.atom w₄)` then `mergeBlockTop₂`; L1 (`jumpUnderStrand_tensor` at `(v₁, v₂, .atom w₄)`) turns the
jumps under `v₂, v₁` and `mergeUnder₂` into the bundle jump under `v₁ ⊗ v₂` between `bundleBook₁/₂`; the books are
`sqOf`/`c5_bookOf` of `slotKappa`-squares (`sqOf_bookOf`), the jump under `w₁` is natural in the stacking along `a_{v₁,v₂,w₄}`
(functoriality of `⊗`, `assocNat` naturality), `mergeBlockTop₂`/`mergeTop₂ (v₁⊗v₂) w₄` and `mergeTop₄`/`mergeTop₃ w₁ (v₁⊗v₂) w₄`
are the same `rebr`s around the same hexagons up to `bundleRebr`/`braidNat (𝟙 Z) a` (rebr uniqueness). -/
theorem xiR_transport :
    xiR₂ w₁ w₄ S v₁ v₂ E =
      xiSrcTransport w₁ w₄ S v₁ v₂ E ≪≫ whiskerRightIso (xiR₁ w₁ w₄ S E) _ ≪≫ xiTgtTransport w₁ w₄ S v₁ v₂ E := by
  rw [xiR₂_eq, rest₂_eq, eLetter_eq, xiR₁_eq, rest₁_eq]
  have hT : xiTgtTransport w₁ w₄ S v₁ v₂ E =
      α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 w₁ ⊗ₘ insOne E w₄)
          (compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (blockSq₃₄ w₁ w₄ v₁ v₂)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ w₁ (α_ _ _ _)) _ := by
    unfold xiTgtTransport
    rw [crossBlock₃_assoc_eq]
    ext
    simp only [compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, Category.assoc]
  rw [hT]
  have hO : (outer₁ w₁ w₄ S v₁ v₂).hom ▷ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) =
      (tlComp₂₂ w₁ (slotKappa v₁ v₂ (srcTop w₄ S))).hom ≫
        (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) ◁ (outer₂ w₁ w₄ S v₁ v₂).hom ≫
        (compNat (srcBottomPast S (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄)) (blockSq₃₄ w₁ w₄ v₁ v₂)).hom := by
    have ax := (outerTotal_isModif w₁ w₄ S v₁ v₂).eq
    rw [tlComp₂₂_symm, Iso.symm_hom, Iso.eq_inv_comp] at ax
    exact ax.symm
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hO]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp]
  rw [← whisker_exchange]
  bicategory

end XiReduction


/-- **(L1'') The Ξ-stretch core: a pair jumps under the two strands of a source = the source carried across the pair's crossing.**
On the local word `U_{w₁} ⊗ (S on top of w₄) ⊙ U_{w₁} ⊗ (E inserted between w₁ and w₄)`: the slot's three steps (`S` jumps under
`w₄`, under `w₁`, hexagon merge → `⟦Z ▷ (w₁ w₄)⟧`), the transport brick (`E` carried back across the crossing inside its bundle)
and `E` past `S`'s insertion equal `E` past `S` on top (γ₁'s Jumps 6), then γ₁'s jumps under `w₄, v₂, v₁, w₁` and the three
merges (Jumps 7-13). Instance: g1eAXiSq1 (C1, `(w₁ v₁ v₂ w₄) = (A, A*, A, A*)`, `S = d.coev`, `E = d.evDual`). -/
theorem jumpsUnderSource_eq_srcAcross {z₁ z₂ : B} (w₁ v₁ v₂ w₄ : B) (S : unitObj B ⟶ z₁ ⊗ z₂)
    (E : unitObj B ⟶ v₁ ⊗ v₂) :
    (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≪≫ α_ _ _ _) ≪≫
      (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
      whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) (srcAcrossBlock₂ w₁ v₁ v₂ w₄ E) ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ srcIns w₄ E)).symm _ ≪≫ α_ _ _ _) =
    tlComp₂₂ w₁ (srcBottomPast E (srcTop w₄ S)) ≪≫
      whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E) (tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S)))) ≪≫
      whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S))) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ w₄) S)) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ w₄)) S) _ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
        (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄)))))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₃ z₁ z₂ v₁ v₂ w₄)))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄)) := by
  have h := xiL_transport w₁ w₄ S v₁ v₂ E
  rw [xiL₁_eq_xiR₁, ← xiR_transport] at h
  exact h

end

end BraidedMonoidalBicategory
end Cattrace

