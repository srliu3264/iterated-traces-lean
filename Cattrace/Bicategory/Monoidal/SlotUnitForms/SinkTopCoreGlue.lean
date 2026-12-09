import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenUnnest.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotBoxLowerNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.PentNatSletter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensorAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkTopCoreSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkTopCoreStA

/-! # The glue of `sinkTop_core` (G2 part `SinkTopCoreGlue`)

`sinkTop_core` (G3's `UpperOpenUnnest`: the sink `F : y₁ ⊗ y₂ → I` on the pair, regrouped at the pair rest and unnested, equals
the unit of `a`, the lowering of the box `P = a• ⊙ (F ⊗ U_r) ⊙ L_r`, the mate nest coherence `ν•` and the regroup at the full
rest) is the composite of three letter laws — Stay's unit axiom for `L` in the `a•`-form (`st_L`, LunitTensorAssoc), the
pentagonator's modification axiom at `F` (`pentNat_sletter_aInv`, PentNatSletter) and the associahedron on `(y₁, y₂, r, Y, T)`
in the `a•`-form (`st_A`, G1's) — glued by interchanges (`SinkTopCoreSteps`). This module holds the concrete side:

* `st_slotBoxLower'_comp`: `slotBoxLower'_comp` without its unit artifact (the right triangle of `a ⊣ a•`); the `a•` law
  `st_A` itself is `SinkTopCoreStA` (G1's proof);
* `st_nestAssocInvU`: `nestAssocInv` with the nest `Φ•` written out in its type (so that `bicategory` sees the same letters in
  the chains as in the unfolded goal);
* `st_sinkTop_lawL`, `st_sinkTop_lawF`, `st_sinkTop_lawA`: the three laws as `⊗≫`-chains of the letters of the goal;
* `st_sinkTop_lhs`, `st_sinkTop_rhs`: the two sides of `sinkTop_core`, unfolded (`sinkTopUnnest`, `sinkRegroup`, the
  distribution of `trWhisk` over the letters, `st_slotBoxLower'_comp`), as `⊗≫`-chains;
* `st_sinkTop_core_hom`: the hom-level `sinkTop_core`, by rewriting with the above — `sinkTop_core` is `Iso.ext` of it.

Sorry-free (with `SinkTopCoreStA`). Written by G2, 2026-10-26, from the generated chains. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

section StHelpers

/-- `slotBoxLower'_comp` without the unit artifact: the letter `f` passes `a•` (`assocInvNat f U U` backwards, the unit
constraint `tensorIdRight f y₂ R`) directly, the unit of `a_{y₁'}` inserted by `slotBoxLower'_comp` having cancelled the
counit inside `slotBoxLower' f R` by the right triangle of `a ⊣ a•`. -/
theorem st_slotBoxLower'_comp {y₁ y₁' y₁'' y₂ : B} (f : y₁ ⟶ y₁') (g : y₁' ⟶ y₁'') (R : B) :
    slotBoxLower' (y₂ := y₂) (f ≫ g) R =
      whiskerLeftIso (assocInv y₁ y₂ R)
          (whiskerRightIso (trWhisk (tensorRightComp f g y₂).symm R ≪≫ (tensorRightComp (f ⊗ₘ 𝟙 y₂) (g ⊗ₘ 𝟙 y₂) R).symm)
            (assoc y₁'' y₂ R)) ≪⊗≫
        whiskerRightIso ((assocInvNat f (𝟙 y₂) (𝟙 R)).symm ≪≫
            whiskerRightIso (tensorIdRight f y₂ R) (assocInv y₁' y₂ R))
          (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ≪⊗≫
        whiskerLeftIso (f ⊗ₘ 𝟙 (y₂ ⊗ R)) (slotBoxLower' g R) ≪⊗≫
        tensorRightComp f g (y₂ ⊗ R) := by
  rw [slotBoxLower'_comp]
  ext
  simp only [slotBoxLower', bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, trWhisk, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫
        assocInv y₁ y₂ R ◁ ((tensorFun B).map₂ ((tensorRightComp f g y₂).inv ×ₘ 𝟙 (𝟙 R)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 y₂) (g ⊗ₘ 𝟙 y₂) R).inv) ▷ assoc y₁'' y₂ R ⊗≫
        ((assocInv y₁ y₂ R ≫ ((f ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ (assocUnit y₁' y₂ R).hom ≫
          ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫ (tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ (assoc y₁' y₂ R ≫ assocInv y₁' y₂ R)) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ▷ (assocInv y₁' y₂ R ≫ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R ⊗≫
          (tensorIdRight g y₂ R).hom ▷ assocInv y₁'' y₂ R ▷ assoc y₁'' y₂ R ⊗≫
          (g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
        (tensorRightComp f g (y₂ ⊗ R)).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        assocInv y₁ y₂ R ◁ ((tensorFun B).map₂ ((tensorRightComp f g y₂).inv ×ₘ 𝟙 (𝟙 R)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 y₂) (g ⊗ₘ 𝟙 y₂) R).inv) ▷ assoc y₁'' y₂ R ⊗≫
        (((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫ (tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ 𝟙 ((y₁' ⊗ y₂) ⊗ R) ≫
          ((f ⊗ₘ 𝟙 (y₂ ⊗ R)) ≫ assocInv y₁' y₂ R) ◁ (assocUnit y₁' y₂ R).hom) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁' y₂ R).hom ▷ (assocInv y₁' y₂ R ≫ ((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R ⊗≫
          (tensorIdRight g y₂ R).hom ▷ assocInv y₁'' y₂ R ▷ assoc y₁'' y₂ R ⊗≫
          (g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
        (tensorRightComp f g (y₂ ⊗ R)).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫ (tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) (assocUnit y₁' y₂ R).hom]
    _ = 𝟙 _ ⊗≫
        assocInv y₁ y₂ R ◁ ((tensorFun B).map₂ ((tensorRightComp f g y₂).inv ×ₘ 𝟙 (𝟙 R)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 y₂) (g ⊗ₘ 𝟙 y₂) R).inv) ▷ assoc y₁'' y₂ R ⊗≫
        ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫ (tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocInv y₁' y₂ R ◁ (assocUnit y₁' y₂ R).hom ≫ (α_ _ _ _).inv ≫
          (assocCounit y₁' y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R ⊗≫
          (tensorIdRight g y₂ R).hom ▷ assocInv y₁'' y₂ R ▷ assoc y₁'' y₂ R ⊗≫
          (g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
        (tensorRightComp f g (y₂ ⊗ R)).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        assocInv y₁ y₂ R ◁ ((tensorFun B).map₂ ((tensorRightComp f g y₂).inv ×ₘ 𝟙 (𝟙 R)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 y₂) (g ⊗ₘ 𝟙 y₂) R).inv) ▷ assoc y₁'' y₂ R ⊗≫
        ((assocInvNat f (𝟙 y₂) (𝟙 R)).inv ≫ (tensorIdRight f y₂ R).hom ▷ assocInv y₁' y₂ R) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((ρ_ (assocInv y₁' y₂ R)).hom ≫ (λ_ (assocInv y₁' y₂ R)).inv) ▷ (((g ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁'' y₂ R) ⊗≫
        (f ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ ((assocInvNat g (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁'' y₂ R ⊗≫
          (tensorIdRight g y₂ R).hom ▷ assocInv y₁'' y₂ R ▷ assoc y₁'' y₂ R ⊗≫
          (g ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁'' y₂ R).hom) ⊗≫
        (tensorRightComp f g (y₂ ⊗ R)).hom ⊗≫ 𝟙 _ := by
        rw [BraidedMonoidalBicategory.assoc_right_triangle]
    _ = _ := by
        bicategory

end StHelpers

section SinkTopGlue

variable (y₁ y₂ : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r Y T : B)

local notation "uI" => unitObj B
local notation "yy" => y₁ ⊗ y₂
local notation "aa" => assoc r Y T
local notation "a1" => assocInv y₁ y₂ r
local notation "a2" => assocInv y₁ y₂ (r ⊗ Y)
local notation "a3" => assocInv (y₁ ⊗ y₂) r Y
local notation "a4" => assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)
local notation "a5" => assocInv y₁ y₂ (r ⊗ (Y ⊗ T))
local notation "a6" => assocInv (y₁ ⊗ y₂) r (Y ⊗ T)
local notation "a7" => assocInv ((y₁ ⊗ y₂) ⊗ r) Y T
local notation "aI1" => assocInv (unitObj B) r Y
local notation "aI2" => assocInv (unitObj B) (r ⊗ Y) T
local notation "aI3" => assocInv (unitObj B) r (Y ⊗ T)
local notation "aI4" => assocInv ((unitObj B) ⊗ r) Y T
local notation "Lr" => lunit r
local notation "LrY" => lunit (r ⊗ Y)
local notation "LrYT" => lunit (r ⊗ (Y ⊗ T))
local notation "Pq" => (F ⊗ₘ 𝟙 r) ≫ lunit r
local notation "Pw" => assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r
local notation "ΦY" => (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ≫ assocInv y₁ (y₂ ⊗ r) Y
local notation "ΦYT" => (𝟙 y₁ ⊗ₘ assocInv y₂ r (Y ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ r) (Y ⊗ T)
local notation "A₁" => assoc y₁ (y₂ ⊗ (r ⊗ Y)) T
local notation "A₂" => 𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T
local notation "A₃" => 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)
local notation "aY" => assoc (y₁ ⊗ (y₂ ⊗ r)) Y T
local notation "aYi" => assocInv (y₁ ⊗ (y₂ ⊗ r)) Y T

/-- `nestAssocInv y₁ y₂ r Y T` with the nest `Φ• = srcNestInv` written out in its type. -/
def st_nestAssocInvU : (ΦY ⊗ₘ 𝟙 T) ≫ aY ≅ (A₁ ≫ A₂ ≫ A₃) ≫ ΦYT := nestAssocInv y₁ y₂ r Y T

/-- **The `L` law of `sinkTop_core` as a chain of its letters**: `st_L r Y T` (LunitTensorAssoc), the cells distributed. -/
theorem st_sinkTop_lawL :
    𝟙 (aI2 ≫ (aI1 ⊗ₘ 𝟙 T) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aa) ⊗≫
        aI2 ◁ (tensorRightComp aI1 (Lr ⊗ₘ 𝟙 Y) T).hom ▷ aa ⊗≫
        aI2 ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ aa ⊗≫
        (lunitNat aa).inv ⊗≫
        𝟙 ((𝟙 uI ⊗ₘ aa) ≫ LrYT) =
    𝟙 (aI2 ≫ (aI1 ⊗ₘ 𝟙 T) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aa) ⊗≫
        (st_pent uI r Y T).hom ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        𝟙 ((𝟙 uI ⊗ₘ aa) ≫ LrYT) := by
  have h := st_L r Y T
  simp only [trWhisk, srcNestInv, srcNest, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

/-- **The `F` law of `sinkTop_core` as a chain of its letters**: `pentNat_sletter_aInv F r Y T` (PentNatSletter), its
`trWhisk`-cells distributed over the letters. -/
theorem st_sinkTop_lawF :
    𝟙 (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ≫ (a3 ⊗ₘ 𝟙 T) ≫ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp a3 ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat F (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) aI1 T).inv ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((tensorIdRight F r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (aI1 ⊗ₘ 𝟙 T) ⊗≫
        (assocInvNat F (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (aI1 ⊗ₘ 𝟙 T) ⊗≫
        (tensorIdRight F (r ⊗ Y) T).hom ▷ aI2 ▷ (aI1 ⊗ₘ 𝟙 T) ⊗≫
        (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (st_pent uI r Y T).hom ⊗≫
        𝟙 ((F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 uI ⊗ₘ aa) ≫ aI3 ≫ aI4) =
    𝟙 (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ≫ (a3 ⊗ₘ 𝟙 T) ≫ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        (st_pent yy r Y T).hom ▷ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ a6 ◁ (assocInvNat (F ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ a6 ◁ (tensorIdRight (F ⊗ₘ 𝟙 r) Y T).hom ▷ aI4 ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ (assocInvNat F (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ aI4 ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ (tensorIdRight F r (Y ⊗ T)).hom ▷ aI3 ▷ aI4 ⊗≫
        (blockInterchange F aa).hom ▷ aI3 ▷ aI4 ⊗≫
        𝟙 ((F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 uI ⊗ₘ aa) ≫ aI3 ≫ aI4) := by
  have h := pentNat_sletter_aInv F r Y T
  simp only [trWhisk, srcNestInv, srcNest, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id] at h
  repeat (first | rw [BraidedMonoidalBicategory.map₂_prod_id_comp] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv] at h)
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

/-- **The `a•` law of `sinkTop_core` as a chain of its letters**: `st_A y₁ y₂ r Y T`, its `trWhisk`-cells distributed, the
nest coherence as `st_nestAssocInvU`. -/
theorem st_sinkTop_lawA :
    𝟙 ((ΦY ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫
        (tensorRightComp a2 a3 T).inv ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ (a3 ⊗ₘ 𝟙 T) ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (st_pent yy r Y T).hom ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ a6 ▷ a7 ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ a6 ▷ a7 ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ a5 ≫ a6 ≫ a7) =
    𝟙 ((ΦY ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T).hom ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (tensorIdRight a1 Y T).hom ▷ a7 ⊗≫
        (st_nestAssocInvU y₁ y₂ r Y T).hom ▷ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ▷ a7 ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ a7 ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ a5 ≫ a6 ≫ a7) := by
  have h := congrArg Iso.hom (st_A y₁ y₂ r Y T)
  simp only [trWhisk, srcNestInv, srcNest, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id] at h
  repeat (first | rw [BraidedMonoidalBicategory.map₂_prod_id_comp] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom] at h | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv] at h)
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id] at h
  rw [show nestAssocInv y₁ y₂ r Y T = st_nestAssocInvU y₁ y₂ r Y T from rfl] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

set_option maxHeartbeats 1000000 in
/-- **The left side of `sinkTop_core` as a chain of its letters**: `sinkTopUnnest` and `sinkRegroup` unfolded, `trWhisk`
distributed over the letters, coherence. -/
theorem st_sinkTop_lhs :
    (whiskerRightIso (tensorRightComp (srcNestInv y₁ y₂ r Y) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) T ≪≫ trWhisk (sinkRegroup F r Y).symm T) (assoc r Y T) ≪≫ sinkTopUnnest y₁ y₂ F r Y T).hom =
    𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        ((ΦY ⊗ₘ 𝟙 T) ◁ ((tensorRightComp (a1 ⊗ₘ 𝟙 Y) (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) T).hom ▷ aa) ≫ ((tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ≫ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y))) ⊗ₘ 𝟙 T) ≫ aa)) ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (assocInv y₁ (y₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) T).inv ▷ aa ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp a2 a3 T).inv ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (a3 ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp a3 ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((assocInvNat F (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) aI1 T).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ ((F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp aI1 (Lr ⊗ₘ 𝟙 Y) T).hom ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorIdRight F r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((aI1 ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ ((F ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp (F ⊗ₘ 𝟙 (r ⊗ Y)) LrY T).hom ▷ aa ⊗≫
        (tensorRightComp a2 ((F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) T).hom ▷ aa ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ ((a2 ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ ((a2 ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ (r ⊗ Y) T) ◁ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ◁ (tensorRightComp a2 ((F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ (r ⊗ Y) T) ◁ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ◁ (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp (F ⊗ₘ 𝟙 (r ⊗ Y)) LrY T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ ((F ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ▷ (LrY ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (assocInvNat F (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (LrY ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdRight F (r ⊗ Y) T).hom ▷ aI2 ▷ (LrY ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (lunitNat aa).inv ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (blockInterchange F aa).inv ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := by
  conv_lhs => simp only [sinkTopUnnest, sinkRegroup, sinkBottomPast, tensorRightComp₃, trWhisk, srcNestInv, srcNest, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  conv_lhs => repeat (first | rw [BraidedMonoidalBicategory.map₂_prod_id_comp] | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft] | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight] | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom] | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
  conv_lhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
  bicategory

/-- **The right side of `sinkTop_core` as a chain of its letters**: `sinkRegroup` unfolded, `trWhisk` distributed,
`slotBoxLower'` of the three-letter box by `st_slotBoxLower'_comp`, the nest coherence as `st_nestAssocInvU`, coherence. -/
theorem st_sinkTop_rhs :
    (Iso.refl (((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ assoc r Y T) ≪⊗≫ whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T) ((((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T)) ≪⊗≫ whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (slotBoxLower' (y₂ := Y) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) T) ≪⊗≫ whiskerRightIso (nestAssocInv y₁ y₂ r Y T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 (Y ⊗ T)) ≪⊗≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) (sinkRegroup F r (Y ⊗ T)).symm ≪⊗≫ Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ lunit (r ⊗ (Y ⊗ T))))).hom =
    𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (((ΦY ⊗ₘ 𝟙 T) ◁ (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T).hom) ▷ (((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aa) ≫ ((ΦY ⊗ₘ 𝟙 T) ≫ (aY ≫ aYi)) ◁ ((tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa)) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ▷ ((Pq ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (tensorIdRight a1 Y T).hom ▷ a7 ▷ ((Pq ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ a7 ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ a7 ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocInvNat (F ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorIdRight (F ⊗ₘ 𝟙 r) Y T).hom ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorRightComp (F ⊗ₘ 𝟙 r) Lr (Y ⊗ T)).hom ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (tensorRightComp a1 Pq (Y ⊗ T)).hom ⊗≫
        (st_nestAssocInvU y₁ y₂ r Y T).hom ▷ (Pw ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ r (Y ⊗ T)) ◁ assocInv y₁ (y₂ ⊗ r) (Y ⊗ T) ◁ (tensorRightComp a1 Pq (Y ⊗ T)).inv ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ r (Y ⊗ T)) ◁ assocInv y₁ (y₂ ⊗ r) (Y ⊗ T) ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorRightComp (F ⊗ₘ 𝟙 r) Lr (Y ⊗ T)).inv ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ▷ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (assocInvNat F (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (tensorIdRight F r (Y ⊗ T)).hom ▷ aI3 ▷ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := by
  conv_lhs => simp only [sinkRegroup, sinkBottomPast, tensorRightComp₃, trWhisk, srcNestInv, srcNest, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  conv_lhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
  conv_lhs => rw [st_slotBoxLower'_comp (assocInv y₁ y₂ r) ((F ⊗ₘ 𝟙 r) ≫ lunit r) T, st_slotBoxLower'_comp (F ⊗ₘ 𝟙 r) (lunit r) T]
  conv_lhs => simp only [slotBoxLower', bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, trWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  conv_lhs => rw [show nestAssocInv y₁ y₂ r Y T = st_nestAssocInvU y₁ y₂ r Y T from rfl]
  bicategory

/-- **`sinkTop_core` at the level of homs**: the two sides as chains, the exchange lemmas of `SinkTopCoreSteps`, the three
letter laws. `sinkTop_core` is `Iso.ext` of this. -/
theorem st_sinkTop_core_hom :
    (whiskerRightIso (tensorRightComp (srcNestInv y₁ y₂ r Y) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) T ≪≫ trWhisk (sinkRegroup F r Y).symm T) (assoc r Y T) ≪≫ sinkTopUnnest y₁ y₂ F r Y T).hom = (Iso.refl (((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ assoc r Y T) ≪⊗≫ whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T) ((((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T)) ≪⊗≫ whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (slotBoxLower' (y₂ := Y) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) T) ≪⊗≫ whiskerRightIso (nestAssocInv y₁ y₂ r Y T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 (Y ⊗ T)) ≪⊗≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) (sinkRegroup F r (Y ⊗ T)).symm ≪⊗≫ Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ lunit (r ⊗ (Y ⊗ T))))).hom := by
  calc (whiskerRightIso (tensorRightComp (srcNestInv y₁ y₂ r Y) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) T ≪≫ trWhisk (sinkRegroup F r Y).symm T) (assoc r Y T) ≪≫ sinkTopUnnest y₁ y₂ F r Y T).hom
      = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        ((ΦY ⊗ₘ 𝟙 T) ◁ ((tensorRightComp (a1 ⊗ₘ 𝟙 Y) (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) T).hom ▷ aa) ≫ ((tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ≫ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y))) ⊗ₘ 𝟙 T) ≫ aa)) ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (assocInv y₁ (y₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) T).inv ▷ aa ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp a2 a3 T).inv ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (a3 ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp a3 ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((assocInvNat F (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) aI1 T).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ ((F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp aI1 (Lr ⊗ₘ 𝟙 Y) T).hom ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorIdRight F r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((aI1 ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ ((F ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp (F ⊗ₘ 𝟙 (r ⊗ Y)) LrY T).hom ▷ aa ⊗≫
        (tensorRightComp a2 ((F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) T).hom ▷ aa ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ ((a2 ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ ((a2 ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ (r ⊗ Y) T) ◁ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ◁ (tensorRightComp a2 ((F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ LrY) T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ (r ⊗ Y) T) ◁ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ◁ (a2 ⊗ₘ 𝟙 T) ◁ (tensorRightComp (F ⊗ₘ 𝟙 (r ⊗ Y)) LrY T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ ((F ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ▷ (LrY ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (assocInvNat F (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (LrY ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdRight F (r ⊗ Y) T).hom ▷ aI2 ▷ (LrY ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (lunitNat aa).inv ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (blockInterchange F aa).inv ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := st_sinkTop_lhs y₁ y₂ F r Y T
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp a2 a3 T).inv ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (a3 ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp a3 ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat F (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) aI1 T).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((tensorIdRight F r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (aI1 ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (assocInvNat F (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (aI1 ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdRight F (r ⊗ Y) T).hom ▷ aI2 ▷ (aI1 ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 (aI2 ≫ (aI1 ⊗ₘ 𝟙 T) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aa) ⊗≫
        aI2 ◁ (tensorRightComp aI1 (Lr ⊗ₘ 𝟙 Y) T).hom ▷ aa ⊗≫
        aI2 ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ aa ⊗≫
        (lunitNat aa).inv ⊗≫
        𝟙 ((𝟙 uI ⊗ₘ aa) ≫ LrYT)) ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (blockInterchange F aa).inv ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := st_sinkTop_steps₁
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp a2 a3 T).inv ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (a3 ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp a3 ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat F (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) aI1 T).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((tensorIdRight F r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (aI1 ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (assocInvNat F (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (aI1 ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdRight F (r ⊗ Y) T).hom ▷ aI2 ▷ (aI1 ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 (aI2 ≫ (aI1 ⊗ₘ 𝟙 T) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aa) ⊗≫
        (st_pent uI r Y T).hom ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        (𝟙 uI ⊗ₘ aa) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        𝟙 ((𝟙 uI ⊗ₘ aa) ≫ LrYT)) ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (blockInterchange F aa).inv ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := by rw [st_sinkTop_lawL]
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp a2 a3 T).inv ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (a3 ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (𝟙 (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ≫ (a3 ⊗ₘ 𝟙 T) ≫ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp a3 ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat F (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorRightComp (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 Y)) aI1 T).inv ⊗≫
        assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((tensorIdRight F r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (aI1 ⊗ₘ 𝟙 T) ⊗≫
        (assocInvNat F (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (aI1 ⊗ₘ 𝟙 T) ⊗≫
        (tensorIdRight F (r ⊗ Y) T).hom ▷ aI2 ▷ (aI1 ⊗ₘ 𝟙 T) ⊗≫
        (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (st_pent uI r Y T).hom ⊗≫
        𝟙 ((F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 uI ⊗ₘ aa) ≫ aI3 ≫ aI4)) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (blockInterchange F aa).inv ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := st_sinkTop_steps₂
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (tensorRightComp a2 a3 T).inv ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ (a3 ⊗ₘ 𝟙 T) ▷ ((((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (Lr ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ◁ (a3 ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (𝟙 (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T ≫ (a3 ⊗ₘ 𝟙 T) ≫ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        (st_pent yy r Y T).hom ▷ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ a6 ◁ (assocInvNat (F ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ a6 ◁ (tensorIdRight (F ⊗ₘ 𝟙 r) Y T).hom ▷ aI4 ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ (assocInvNat F (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ aI4 ⊗≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ aa) ◁ (tensorIdRight F r (Y ⊗ T)).hom ▷ aI3 ▷ aI4 ⊗≫
        (blockInterchange F aa).hom ▷ aI3 ▷ aI4 ⊗≫
        𝟙 ((F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 uI ⊗ₘ aa) ≫ aI3 ≫ aI4)) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ aI3 ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (F ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 uI ⊗ₘ aa) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (blockInterchange F aa).inv ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ▷ LrYT ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := by rw [st_sinkTop_lawF]
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (𝟙 ((ΦY ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv y₁ (y₂ ⊗ r) Y) (a1 ⊗ₘ 𝟙 Y) T).hom ⊗≫
        (tensorRightComp (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y ≫ (a1 ⊗ₘ 𝟙 Y)) T).hom ⊗≫
        (tensorFun B).map₂ ((pentRev y₁ y₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫
        (tensorRightComp a2 a3 T).inv ⊗≫
        (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T).hom ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ⊗≫
        A₁ ◁ (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)).hom ▷ assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ▷ (a2 ⊗ₘ 𝟙 T) ▷ (a3 ⊗ₘ 𝟙 T) ⊗≫
        A₁ ◁ A₂ ◁ (pentRev y₁ y₂ (r ⊗ Y) T).hom ▷ (a3 ⊗ₘ 𝟙 T) ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (st_pent yy r Y T).hom ⊗≫
        A₁ ◁ A₂ ◁ a4 ◁ (tensorIdLeft y₁ y₂ aa).inv ▷ a6 ▷ a7 ⊗≫
        A₁ ◁ A₂ ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) aa).inv ▷ a6 ▷ a7 ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ a5 ≫ a6 ≫ a7)) ▷ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ a6 ◁ (assocInvNat (F ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ a6 ◁ (tensorIdRight (F ⊗ₘ 𝟙 r) Y T).hom ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (assocInvNat F (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (tensorIdRight F r (Y ⊗ T)).hom ▷ aI3 ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ aI3 ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ aI3 ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ aI3 ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := st_sinkTop_steps₃
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (𝟙 ((ΦY ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T).hom ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (tensorIdRight a1 Y T).hom ▷ a7 ⊗≫
        (st_nestAssocInvU y₁ y₂ r Y T).hom ▷ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ▷ a7 ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ a7 ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ a5 ≫ a6 ≫ a7)) ▷ (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ a6 ◁ (assocInvNat (F ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ a6 ◁ (tensorIdRight (F ⊗ₘ 𝟙 r) Y T).hom ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (assocInvNat F (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (tensorIdRight F r (Y ⊗ T)).hom ▷ aI3 ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ aI3 ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ aI3 ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ aI3 ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := by rw [st_sinkTop_lawA]
    _ = 𝟙 (((ΦY ⊗ₘ 𝟙 T) ≫ ((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ aa) ⊗≫
        (((ΦY ⊗ₘ 𝟙 T) ◁ (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T).hom) ▷ (((Pw ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aa) ≫ ((ΦY ⊗ₘ 𝟙 T) ≫ (aY ≫ aYi)) ◁ ((tensorFun B).map₂ ((tensorRightComp a1 Pq Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (Pq ⊗ₘ 𝟙 Y) T).inv ▷ aa)) ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ▷ ((Pq ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (tensorIdRight a1 Y T).hom ▷ a7 ▷ ((Pq ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ a7 ◁ (tensorFun B).map₂ ((tensorRightComp (F ⊗ₘ 𝟙 r) Lr Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ a7 ◁ (tensorRightComp ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (Lr ⊗ₘ 𝟙 Y) T).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocInvNat (F ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorIdRight (F ⊗ₘ 𝟙 r) Y T).hom ▷ aI4 ▷ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorIdRight Lr Y T).hom ▷ assocInv r Y T ▷ aa ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorRightComp (F ⊗ₘ 𝟙 r) Lr (Y ⊗ T)).hom ⊗≫
        (ΦY ⊗ₘ 𝟙 T) ◁ aY ◁ (tensorRightComp a1 Pq (Y ⊗ T)).hom ⊗≫
        (st_nestAssocInvU y₁ y₂ r Y T).hom ▷ (Pw ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ r (Y ⊗ T)) ◁ assocInv y₁ (y₂ ⊗ r) (Y ⊗ T) ◁ (tensorRightComp a1 Pq (Y ⊗ T)).inv ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (𝟙 y₁ ⊗ₘ assocInv y₂ r (Y ⊗ T)) ◁ assocInv y₁ (y₂ ⊗ r) (Y ⊗ T) ◁ (a1 ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (tensorRightComp (F ⊗ₘ 𝟙 r) Lr (Y ⊗ T)).inv ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ (pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ ((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ▷ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (assocInvNat F (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (tensorIdRight F r (Y ⊗ T)).hom ▷ aI3 ▷ (Lr ⊗ₘ 𝟙 (Y ⊗ T)) ⊗≫
        A₁ ◁ A₂ ◁ A₃ ◁ a5 ◁ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
        𝟙 ((A₁ ≫ A₂ ≫ A₃) ≫ (a5 ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ LrYT)) := st_sinkTop_steps₄
    _ = (Iso.refl (((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ assoc r Y T) ≪⊗≫ whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T) ((((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T)) ≪⊗≫ whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (slotBoxLower' (y₂ := Y) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) T) ≪⊗≫ whiskerRightIso (nestAssocInv y₁ y₂ r Y T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 (Y ⊗ T)) ≪⊗≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) (sinkRegroup F r (Y ⊗ T)).symm ≪⊗≫ Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ lunit (r ⊗ (Y ⊗ T))))).hom := (st_sinkTop_rhs y₁ y₂ F r Y T).symm

end SinkTopGlue

end

end MonoidalBicategory

end Cattrace
