import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.ShadowTriangleRotation
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B1.Core

/-!
# Boxes on the second strands across the block crossing (`lem_right_composite_closed_core`, part HandRead.Support.ABoxes)

The generic lemma of row s2 of the right block A' (`hsR_As2`): the hand's `s2° = (braidNat (U ⊗ P) (U ⊗ N))⁻¹`, the two boxes on the
second strands of the pairs across the block crossing at once, equals through the right's dictionaries (the boxes split by
`blockUnitMerge`/`unitBlockMerge` and carried past the associators one by one, `k8°`, `k12°`) the engine's two transports
`N` across, `P` across (`Word.transport`, with the unit constraints of the idle companions). Mirror of the left's
`hsGen_braidNatTensorBoxes` (boxes on the first strands) with the dictionaries' order "split, then move" instead of "move, then split".
G4 worker, gen_boxes.py.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section
/-- `(k8°)⁻¹` generic: a box on the second strand of the first pair past the associator. -/
def hsRGenK8 (W₁ W₂ Z : B) (N : W₂ ⟶ W₂) :
    ((𝟙 W₁ ⊗ₘ N) ⊗ₘ 𝟙 Z) ≫ assoc W₁ W₂ Z ≅ assoc W₁ W₂ Z ≫ (𝟙 W₁ ⊗ₘ (N ⊗ₘ 𝟙 Z)) :=
  assocNat (𝟙 W₁) N (𝟙 Z)

/-- `(k12°)⁻¹` generic: a box on the second strand of the second pair past the associator. -/
def hsRGenK12 (W₁ W₂ Z₁ Z₂ : B) (P : Z₂ ⟶ Z₂) :
    (𝟙 (W₁ ⊗ W₂) ⊗ₘ (𝟙 Z₁ ⊗ₘ P)) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≅ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P))) :=
  ((assocNat (𝟙 W₁) (𝟙 W₂) (𝟙 Z₁ ⊗ₘ P)).symm ≪≫ whiskerRightIso (tensorIdLeft W₁ W₂ (𝟙 Z₁ ⊗ₘ P)) _).symm

/-- The block crossing with the engine's associators: `⟦(Z₁ Z₂) ▷ (W₁ W₂)⟧ = a• ⊙ b ⊙ a`. -/
abbrev hsRGenBoxesBs (Z₁ Z₂ W₁ W₂ : B) : Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂)) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand's segment before `s2°`: the block crossing, then the boxes `(U ⊗ N) ⊗ (U ⊗ P)`, then the associator. -/
abbrev hsRGenBoxesHand0 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : (Z₁ ⊗ Z₂) ⊗ (W₁ ⊗ W₂) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ ((𝟙 W₁ ⊗ₘ N) ⊗ₘ (𝟙 Z₁ ⊗ₘ P)) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand's segment after `s2°`: the boxes `(U ⊗ P) ⊗ (U ⊗ N)`, the block crossing, the associator. -/
abbrev hsRGenBoxesHand1 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : (Z₁ ⊗ Z₂) ⊗ (W₁ ⊗ W₂) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  ((𝟙 Z₁ ⊗ₘ P) ⊗ₘ (𝟙 W₁ ⊗ₘ N)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand cell `s2° = (braidNat (U ⊗ P) (U ⊗ N))⁻¹` in the segment. -/
def hsRGenBoxesHand (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    hsRGenBoxesHand0 Z₁ Z₂ W₁ W₂ P N ≅ hsRGenBoxesHand1 Z₁ Z₂ W₁ W₂ P N :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪≫ α_ _ _ _

/-- The engine's segment: the block crossing, then `N` on the second strand of the first pair, then `P` on the second strand of the second. -/
abbrev hsRGenBoxesWord0 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂)) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  hsRGenBoxesBs Z₁ Z₂ W₁ W₂ ≫ (𝟙 W₁ ⊗ₘ (N ⊗ₘ 𝟙 (Z₁ ⊗ Z₂))) ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))

/-- The engine's segment after `N` across the crossing. -/
abbrev hsRGenBoxesWord1 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂)) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) ≫ hsRGenBoxesBs Z₁ Z₂ W₁ W₂ ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))

/-- The engine's segment after `P` across the crossing too. -/
abbrev hsRGenBoxesWord2 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂)) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) ≫ (𝟙 Z₁ ⊗ₘ (P ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ≫ hsRGenBoxesBs Z₁ Z₂ W₁ W₂

/-- The engine's transport of `N` across the crossing (`Word.transport`, the hole on the second strand of the first pair). -/
def hsRGenBoxesAux1 (Z₁ Z₂ W₁ W₂ : B) (N : W₂ ⟶ W₂) :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) ≫ hsRGenBoxesBs Z₁ Z₂ W₁ W₂ ≅ hsRGenBoxesBs Z₁ Z₂ W₁ W₂ ≫ (𝟙 W₁ ⊗ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some Z₁)) (Obj.atom (some Z₂)) (Obj.tensor (Obj.atom (some W₁)) (Obj.atom (none : Option B))))
    (Word.comp (Word.braid (Obj.tensor (Obj.atom (some Z₁)) (Obj.atom (some Z₂))) (Obj.tensor (Obj.atom (some W₁)) (Obj.atom (none : Option B))))
      (Word.assoc (Obj.atom (some W₁)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some Z₁)) (Obj.atom (some Z₂))))))

/-- The engine's transport of `P` across the crossing (the hole on the second strand of the second pair). -/
def hsRGenBoxesAux2 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) :
    (𝟙 Z₁ ⊗ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) ≫ hsRGenBoxesBs Z₁ Z₂ W₁ W₂ ≅ hsRGenBoxesBs Z₁ Z₂ W₁ W₂ ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P))) :=
  Word.transport P (Word.comp (Word.assocInv (Obj.atom (some Z₁)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some W₁)) (Obj.atom (some W₂))))
    (Word.comp (Word.braid (Obj.tensor (Obj.atom (some Z₁)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some W₁)) (Obj.atom (some W₂))))
      (Word.assoc (Obj.atom (some W₁)) (Obj.atom (some W₂)) (Obj.tensor (Obj.atom (some Z₁)) (Obj.atom (none : Option B))))))

/-- Step 1: `N` across the crossing (its idle companion `U_{Z₁ ⊗ Z₂}` split by the unit constraint). -/
def hsRGenBoxesStep1 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : hsRGenBoxesWord0 Z₁ Z₂ W₁ W₂ P N ≅ hsRGenBoxesWord1 Z₁ Z₂ W₁ W₂ P N :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso (hsRGenBoxesBs Z₁ Z₂ W₁ W₂)
    (tlWhisk W₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (Z₁, Z₂)).symm)))) ≪≫ (hsRGenBoxesAux1 Z₁ Z₂ W₁ W₂ N).symm) _ ≪≫ α_ _ _ _

/-- Step 2: `P` across the crossing (its idle companion `U_{W₁ ⊗ W₂}` split by the unit constraint). -/
def hsRGenBoxesStep2 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) : hsRGenBoxesWord1 Z₁ Z₂ W₁ W₂ P N ≅ hsRGenBoxesWord2 Z₁ Z₂ W₁ W₂ P N :=
  whiskerLeftIso _ ((hsRGenBoxesAux2 Z₁ Z₂ W₁ W₂ P).symm ≪≫
    whiskerRightIso (tlWhisk Z₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (W₁, W₂)).symm)))).symm (hsRGenBoxesBs Z₁ Z₂ W₁ W₂))

/-- The dictionary before `s2°`: the unit of `a_{Z₁,Z₂,W}` in front, the boxes split (`blockUnitMerge`) and carried past `a_{W₁,W₂,Z}` one by one. -/
def hsRGenBoxesDict0 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    hsRGenBoxesHand0 Z₁ Z₂ W₁ W₂ P N ≅ assoc Z₁ Z₂ (W₁ ⊗ W₂) ≫ hsRGenBoxesWord0 Z₁ Z₂ W₁ W₂ P N :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc Z₁ Z₂ (W₁ ⊗ W₂))
    (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))
        (whiskerRightIso (blockUnitMerge (𝟙 W₁ ⊗ₘ N) (𝟙 Z₁ ⊗ₘ P)).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫
      whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ ((𝟙 W₁ ⊗ₘ N) ⊗ₘ 𝟙 (Z₁ ⊗ Z₂))) (hsRGenK12 W₁ W₂ Z₁ Z₂ P) ≪⊗≫
      whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))
        (whiskerRightIso (hsRGenK8 W₁ W₂ (Z₁ ⊗ Z₂) N) (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪⊗≫ Iso.refl _)

/-- The dictionary after `s2°`: the boxes split (`unitBlockMerge`), the unit of `a_{Z₁,Z₂,W}` behind them, the boxes carried past it one by one. -/
def hsRGenBoxesDict1 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    hsRGenBoxesHand1 Z₁ Z₂ W₁ W₂ P N ≅ assoc Z₁ Z₂ (W₁ ⊗ W₂) ≫ hsRGenBoxesWord2 Z₁ Z₂ W₁ W₂ P N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 Z₁ ⊗ₘ P) ⊗ₘ (𝟙 W₁ ⊗ₘ N)) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫
    whiskerRightIso (unitBlockMerge (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)).symm (assoc Z₁ Z₂ (W₁ ⊗ W₂) ≫ hsRGenBoxesBs Z₁ Z₂ W₁ W₂) ≪⊗≫
    whiskerLeftIso (𝟙 (Z₁ ⊗ Z₂) ⊗ₘ (𝟙 W₁ ⊗ₘ N)) (whiskerRightIso (hsRGenK8 Z₁ Z₂ (W₁ ⊗ W₂) P) (hsRGenBoxesBs Z₁ Z₂ W₁ W₂)) ≪⊗≫
    whiskerRightIso (hsRGenK12 Z₁ Z₂ W₁ W₂ N) ((𝟙 Z₁ ⊗ₘ (P ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ≫ hsRGenBoxesBs Z₁ Z₂ W₁ W₂) ≪⊗≫ Iso.refl _


/-! #### Small general facts: a correction on the second event before its square, the merges split with a unit fix on the other event
(the tensorator against a 2-cell on one factor is `DualPair.mapComp_hom_whiskerLeft_map₂`, `DualPair.mapComp_hom_map₂_whiskerRight`) -/

omit [SymmetricMonoidalBicategory B] in
/-- A correction `c : b₀ ≅ b` on the second event before its square comes out of the pasting to the front. -/
theorem squarePaste_whiskerRight_snd {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b₀ b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (c : b₀ ≅ b) (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (whiskerRightIso c w'' ≪≫ τ) = whiskerRightIso (whiskerLeftIso a c) w'' ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc]

/-- The split `unitBlockMerge g y` followed by a unit fix `κ : U_X ≅ m` on the idle strand of the FIRST event. -/
theorem unitBlockMerge_symm_fix_fst {X X' Y Y' : B} (g : X ⟶ X') (y : Y ⟶ Y') {m : X ⟶ X} (κ : 𝟙 X ≅ m) :
    (unitBlockMerge g y).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod κ (Iso.refl y))) (g ⊗ₘ 𝟙 Y') =
      (tensorFun B).map₂Iso (Iso.prod ((λ_ g).symm ≪≫ whiskerRightIso κ g) (ρ_ y).symm) ≪≫
        (tensorFun B).mapComp (m ×ₘ y) (g ×ₘ 𝟙 Y') := by
  ext
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [DualPair.mapComp_hom_map₂_whiskerRight, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The split `blockUnitMerge f g` followed by a unit fix `κ : U_{X'} ≅ m` on the idle strand of the SECOND event. -/
theorem blockUnitMerge_symm_fix_snd {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') {m : X' ⟶ X'} (κ : 𝟙 X' ≅ m) :
    (blockUnitMerge f g).symm ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 Y) ((tensorFun B).map₂Iso (Iso.prod κ (Iso.refl g))) =
      (tensorFun B).map₂Iso (Iso.prod ((ρ_ f).symm ≪≫ whiskerLeftIso f κ) (λ_ g).symm) ≪≫
        (tensorFun B).mapComp (f ×ₘ 𝟙 Y) (m ×ₘ g) := by
  ext
  simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [DualPair.mapComp_hom_whiskerLeft_map₂, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-! #### The idle companions: `U ⊗ P ≅ (U ⊗ U) ⊙ (U ⊗ P)`, `U ⊗ N ≅ (U ⊗ N) ⊙ (U ⊗ U)` as the unit constraint reads them -/

/-- `l⁻¹` then the unit constraint `U_{Z₁ ⊗ Z₂} ≅ U ⊗ U` on `U ⊗ P` is the split `(λ⁻¹, λ⁻¹)` through the tensorator. -/
theorem hsRGenBoxes_cZP (Z₁ Z₂ : B) (P : Z₂ ⟶ Z₂) :
    (λ_ (𝟙 Z₁ ⊗ₘ P)).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (Z₁, Z₂)).symm (𝟙 Z₁ ⊗ₘ P) = ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P)) := by
  have h := congrArg Iso.hom (lunit_inv_mapId_split (𝟙 Z₁) P (Iso.refl (𝟙 Z₂)))
  simp only [tlWhisk, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc] at h
  rw [show (𝟙 (𝟙 Z₁) ×ₘ 𝟙 (𝟙 Z₂) : (𝟙 Z₁, 𝟙 Z₂) ⟶ (𝟙 Z₁, 𝟙 Z₂)) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id] at h
  ext
  simpa using h

/-- `r⁻¹` then the unit constraint `U_{W₁ ⊗ W₂} ≅ U ⊗ U` on `U ⊗ N` is the split `(ρ⁻¹, ρ⁻¹)` through the tensorator. -/
theorem hsRGenBoxes_cWN (W₁ W₂ : B) (N : W₂ ⟶ W₂) :
    (ρ_ (𝟙 W₁ ⊗ₘ N)).symm ≪≫ whiskerLeftIso (𝟙 W₁ ⊗ₘ N) ((tensorFun B).mapId (W₁, W₂)).symm = ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂)) := by
  have h := congrArg Iso.hom (runit_inv_mapId_split (𝟙 W₁) N (Iso.refl (𝟙 W₂)))
  simp only [tlWhisk, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc] at h
  rw [show (𝟙 (𝟙 W₁) ×ₘ 𝟙 (𝟙 W₂) : (𝟙 W₁, 𝟙 W₂) ⟶ (𝟙 W₁, 𝟙 W₂)) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id] at h
  ext
  simpa using h

/-- `tensorIdLeft` inverted is the unit constraint inverted on the first factor. -/
theorem tensorIdLeft_symm_eq (X Y : B) {Z W : B} (s : Z ⟶ W) :
    (tensorIdLeft X Y s).symm = (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (X, Y)).symm (Iso.refl s)) := by
  ext; simp [tensorIdLeft]

/-- `(k12°)⁻¹` generic, written out: the unit constraint on the first pair, then `assocNat` at `(U, U, U ⊗ P)`. -/
theorem hsRGenK12_eq (W₁ W₂ Z₁ Z₂ : B) (P : Z₂ ⟶ Z₂) :
    hsRGenK12 W₁ W₂ Z₁ Z₂ P =
      whiskerRightIso (tensorIdLeft W₁ W₂ (𝟙 Z₁ ⊗ₘ P)).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪≫ assocNat (𝟙 W₁) (𝟙 W₂) (𝟙 Z₁ ⊗ₘ P) := by
  ext; simp [hsRGenK12]

/-- The hand's split of the boxes before the crossing (`unitBlockMerge⁻¹`, the unit constraint on the first event) is the split
tensorator of `assocNat (U, P, U ⊗ N)` at `(λ⁻¹, λ⁻¹, ρ⁻¹)`. -/
theorem hsRGenBoxes_S1 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    (unitBlockMerge (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)).symm ≪≫
        whiskerRightIso (tensorIdLeft Z₁ Z₂ (𝟙 W₁ ⊗ₘ N)).symm ((𝟙 Z₁ ⊗ₘ P) ⊗ₘ 𝟙 (W₁ ⊗ W₂)) = ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P)) (ρ_ (𝟙 W₁ ⊗ₘ N)).symm) ≪≫ (tensorFun B).mapComp ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ×ₘ (𝟙 W₁ ⊗ₘ N)) ((𝟙 Z₁ ⊗ₘ P) ×ₘ 𝟙 (W₁ ⊗ W₂))) := by
  rw [tensorIdLeft_symm_eq, unitBlockMerge_symm_fix_fst, hsRGenBoxes_cZP]

/-- The hand's split of the boxes after the crossing (`blockUnitMerge⁻¹`, the unit constraint on the second event) is the split
tensorator of `assocNat (U, N, U ⊗ P)` at `(ρ⁻¹, ρ⁻¹, λ⁻¹)`. -/
theorem hsRGenBoxes_S3 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    (blockUnitMerge (𝟙 W₁ ⊗ₘ N) (𝟙 Z₁ ⊗ₘ P)).symm ≪≫
        whiskerLeftIso ((𝟙 W₁ ⊗ₘ N) ⊗ₘ 𝟙 (Z₁ ⊗ Z₂)) (tensorIdLeft W₁ W₂ (𝟙 Z₁ ⊗ₘ P)).symm = ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂)) (λ_ (𝟙 Z₁ ⊗ₘ P)).symm) ≪≫ (tensorFun B).mapComp ((𝟙 W₁ ⊗ₘ N) ×ₘ 𝟙 (Z₁ ⊗ Z₂)) ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ×ₘ (𝟙 Z₁ ⊗ₘ P))) := by
  rw [tensorIdLeft_symm_eq, blockUnitMerge_symm_fix_snd, hsRGenBoxes_cWN]

/-- The joint cell's source tensorator followed by the engine's unit fix on `P`'s idle companion is the split tensorator at `U_W`. -/
theorem hsRGenBoxes_S2 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (tlWhisk Z₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (W₁, W₂)).symm)))).symm = ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm (ρ_ (𝟙 W₁ ⊗ₘ N)).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ 𝟙 (W₁ ⊗ W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ 𝟙 (W₁ ⊗ W₂)))) := by
  have hc := congrArg Iso.hom (hsRGenBoxes_cWN W₁ W₂ N)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at hc
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv, Category.assoc]
  rw [DualPair.mapComp_hom_whiskerLeft_map₂, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext (by simp) ?_
  simp only [CategoryTheory.prod_Hom, prod_comp, Bicategory.prod_whiskerLeft_snd]
  rw [Category.assoc, DualPair.mapComp_hom_whiskerLeft_map₂, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext (by simp) ?_
  simp only [CategoryTheory.prod_Hom, prod_comp, Bicategory.prod_whiskerLeft_snd]
  rw [← hc, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- The joint cell's target tensorator followed by the engine's unit fix on `N`'s idle companion is the split tensorator at `U_Z`. -/
theorem hsRGenBoxes_S4 (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ whiskerRightIso (tlWhisk W₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (Z₁, Z₂)).symm)))).symm (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P))) = ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm (λ_ (𝟙 Z₁ ⊗ₘ P)).symm) ≪≫ (tensorFun B).mapComp (N ×ₘ 𝟙 (Z₁ ⊗ Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ 𝟙 (Z₁ ⊗ Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) := by
  have hc := congrArg Iso.hom (hsRGenBoxes_cZP Z₁ Z₂ P)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at hc
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv, Category.assoc]
  rw [DualPair.mapComp_hom_map₂_whiskerRight, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext (by simp) ?_
  simp only [CategoryTheory.prod_Hom, prod_comp, Bicategory.prod_whiskerRight_snd]
  rw [Category.assoc, DualPair.mapComp_hom_map₂_whiskerRight, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext (by simp) ?_
  simp only [CategoryTheory.prod_Hom, prod_comp, Bicategory.prod_whiskerRight_snd]
  rw [← hc, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The joint cell of the block crossing at `(U ⊗ P) ⊗ (U ⊗ N)` (its pseudonaturality letter by letter) is the pasting of the two
transports `N` across, `P` across, between the tensorators that split `U ⊗ (P ⊗ (U ⊗ N))` into the two boxes at both ends (the three
letters split by `assocInvNat_split`, `braidNat_split`, `assocNat_split`; `squarePaste_hcomp` twice). -/
theorem hsRGenBoxes_joint (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    compNat (assocInvNat (𝟙 Z₁) P (𝟙 W₁ ⊗ₘ N)) (compNat (braidNat (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)) (assocNat (𝟙 W₁) N (𝟙 Z₁ ⊗ₘ P))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪≫ squarePaste (hsRGenBoxesAux1 Z₁ Z₂ W₁ W₂ N) (hsRGenBoxesAux2 Z₁ Z₂ W₁ W₂ P) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))).symm := by
  rw [assocInvNat_split (λ_ (𝟙 Z₁)).symm (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂)), braidNat_split ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂)), assocNat_split (ρ_ (𝟙 W₁)).symm (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))]
  dsimp only [compNat]
  rw [squarePaste_hcomp ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ×ₘ (𝟙 W₁ ⊗ₘ N)) ((𝟙 Z₁ ⊗ₘ P) ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂)) ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp ((𝟙 W₁ ⊗ₘ N) ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ×ₘ (𝟙 Z₁ ⊗ₘ P))) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 W₁ ⊗ₘ N)) (braidNat (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (assocNat (𝟙 W₁) N (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (assocNat (𝟙 W₁) (𝟙 W₂) (𝟙 Z₁ ⊗ₘ P))]
  rw [squarePaste_hcomp ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ×ₘ (𝟙 W₁ ⊗ₘ N)) ((𝟙 Z₁ ⊗ₘ P) ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 W₁ ⊗ₘ N)) (assocInvNat (𝟙 Z₁) P (𝟙 W₁ ⊗ₘ 𝟙 W₂)) _ _]
  rfl

/-- The dictionary before `s2°`, its box part regrouped: the split, then the two carries as one pasting. -/
theorem hsRGenBoxes_dict0_eq (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    hsRGenBoxesDict0 Z₁ Z₂ W₁ W₂ P N =
      (λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc Z₁ Z₂ (W₁ ⊗ W₂))
        (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))
          (whiskerRightIso (blockUnitMerge (𝟙 W₁ ⊗ₘ N) (𝟙 Z₁ ⊗ₘ P)).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪≫
            squarePaste (hsRGenK8 W₁ W₂ (Z₁ ⊗ Z₂) N) (hsRGenK12 W₁ W₂ Z₁ Z₂ P)) ≪⊗≫ Iso.refl _) := by
  ext
  simp only [hsRGenBoxesDict0, squarePaste, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The dictionary after `s2°`, its box part regrouped likewise. -/
theorem hsRGenBoxes_dict1_eq (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    hsRGenBoxesDict1 Z₁ Z₂ W₁ W₂ P N =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 Z₁ ⊗ₘ P) ⊗ₘ (𝟙 W₁ ⊗ₘ N)) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫
        whiskerRightIso (whiskerRightIso (unitBlockMerge (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)).symm (assoc Z₁ Z₂ (W₁ ⊗ W₂)) ≪≫
          squarePaste (hsRGenK12 Z₁ Z₂ W₁ W₂ N) (hsRGenK8 Z₁ Z₂ (W₁ ⊗ W₂) P)) (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [hsRGenBoxesDict1, squarePaste, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The split-then-carry of the boxes after the crossing is the carry of the whole block (`assocNat (U, N, U ⊗ P)`) followed by
the split tensorator at `U_Z`. -/
theorem hsRGenBoxes_dict0_core (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    whiskerRightIso (blockUnitMerge (𝟙 W₁ ⊗ₘ N) (𝟙 Z₁ ⊗ₘ P)).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪≫
        squarePaste (hsRGenK8 W₁ W₂ (Z₁ ⊗ Z₂) N) (hsRGenK12 W₁ W₂ Z₁ Z₂ P) =
      assocNat (𝟙 W₁) N (𝟙 Z₁ ⊗ₘ P) ≪≫ whiskerLeftIso (assoc W₁ W₂ (Z₁ ⊗ Z₂)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm (λ_ (𝟙 Z₁ ⊗ₘ P)).symm) ≪≫ (tensorFun B).mapComp (N ×ₘ 𝟙 (Z₁ ⊗ Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ 𝟙 (Z₁ ⊗ Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) := by
  rw [hsRGenK12_eq, squarePaste_whiskerRight_snd, assocNat_split (ρ_ (𝟙 W₁)).symm (ρ_ N).symm (λ_ (𝟙 Z₁ ⊗ₘ P)).symm]
  simp only [hsRGenK8]
  rw [← hsRGenBoxes_S3]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

/-- The split-then-carry of the boxes before the crossing is the carry of the whole block (`assocNat (U, P, U ⊗ N)`) followed by
the split tensorator at `U_W`. -/
theorem hsRGenBoxes_dict1_core (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    whiskerRightIso (unitBlockMerge (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)).symm (assoc Z₁ Z₂ (W₁ ⊗ W₂)) ≪≫
        squarePaste (hsRGenK12 Z₁ Z₂ W₁ W₂ N) (hsRGenK8 Z₁ Z₂ (W₁ ⊗ W₂) P) =
      assocNat (𝟙 Z₁) P (𝟙 W₁ ⊗ₘ N) ≪≫ whiskerLeftIso (assoc Z₁ Z₂ (W₁ ⊗ W₂)) ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm (ρ_ (𝟙 W₁ ⊗ₘ N)).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ 𝟙 (W₁ ⊗ W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ 𝟙 (W₁ ⊗ W₂)))) := by
  rw [hsRGenK12_eq, squarePaste_whiskerRight_fst, assocNat_split (λ_ (𝟙 Z₁)).symm (λ_ P).symm (ρ_ (𝟙 W₁ ⊗ₘ N)).symm]
  simp only [hsRGenK8]
  rw [← hsRGenBoxes_S1]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- A 2-cell `θ` and a unit `η : U ⟶ e` inserted before it: inserting after `θ` equals inserting before and whiskering `θ` by `e`. -/
theorem unit_insert_exchange {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) {e : X ⟶ X} (η : 𝟙 X ⟶ e) :
    θ ≫ (λ_ g).inv ≫ η ▷ g = (λ_ f).inv ≫ η ▷ f ≫ e ◁ θ := by
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange]

/-- **`braidNat` at a tensor of two boxes on the second strands = the two transports in sequence** (rung `hsR_As2`): the hand's
`s2° = (braidNat (U ⊗ P) (U ⊗ N))⁻¹` equals, through the dictionaries (the unit of `a_{Z₁,Z₂,W}` inserted before the crossing, the boxes
split and carried past the associators one by one), the engine's `N` across the crossing and `P` across it (`Word.transport`, with the
unit constraints of the idle companions). Proof: the dictionaries regrouped (`hsRGenBoxes_dict0_eq`, `hsRGenBoxes_dict1_eq`), their
split-then-carry parts read as the carry of the whole block followed by a split tensorator (`hsRGenBoxes_dict0_core`,
`hsRGenBoxes_dict1_core`, the tensorators matched with the engine's unit fixes by `hsRGenBoxes_S2`, `hsRGenBoxes_S4`); the carry of the
whole block through the inserted unit is the unit before the block and `assocInvNat⁻¹` (`assocNat_insert_demate`), the unit passes the
hand's cell (`unit_insert_exchange`) and cancels against the dictionary before; what remains is the joint cell of the three letters at
`(U ⊗ P) ⊗ (U ⊗ N)` inverted, which is the pasting of the two transports (`hsRGenBoxes_joint`); the engine's steps are that pasting with
the unit fixes in place. -/
theorem hsRGen_braidNatTensorBoxesSnd (Z₁ Z₂ W₁ W₂ : B) (P : Z₂ ⟶ Z₂) (N : W₂ ⟶ W₂) :
    (hsRGenBoxesHand Z₁ Z₂ W₁ W₂ P N).hom ≫ (hsRGenBoxesDict1 Z₁ Z₂ W₁ W₂ P N).hom =
      (hsRGenBoxesDict0 Z₁ Z₂ W₁ W₂ P N).hom ≫
        assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ (hsRGenBoxesStep1 Z₁ Z₂ W₁ W₂ P N ≪≫ hsRGenBoxesStep2 Z₁ Z₂ W₁ W₂ P N).hom := by
  have hJ := congrArg Iso.inv (hsRGenBoxes_joint Z₁ Z₂ W₁ W₂ P N)
  rw [← Iso.inv_comp_eq, hsRGenBoxes_dict0_eq, hsRGenBoxes_dict1_eq, hsRGenBoxes_dict0_core, hsRGenBoxes_dict1_core,
    ← hsRGenBoxes_S2, ← hsRGenBoxes_S4]
  calc _ = 𝟙 _ ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ ((assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ◁ ((tlWhisk W₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (Z₁, Z₂)).symm)))).hom ▷ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) ⊗≫ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ◁ ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))).inv ⊗≫ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) ◁ (assocNat (𝟙 W₁) N (𝟙 Z₁ ⊗ₘ P)).inv) ⊗≫ (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)).inv ▷ (hsRGenBoxesHand0 Z₁ Z₂ W₁ W₂ P N) ⊗≫ (hsRGenBoxesHand Z₁ Z₂ W₁ W₂ P N).hom ⊗≫ ((ρ_ ((𝟙 Z₁ ⊗ₘ P) ⊗ₘ (𝟙 W₁ ⊗ₘ N))).inv ≫ ((𝟙 Z₁ ⊗ₘ P) ⊗ₘ (𝟙 W₁ ⊗ₘ N)) ◁ (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 Z₁) P (𝟙 W₁ ⊗ₘ N)).hom ▷ assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ (α_ _ _ _).hom) ▷ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ (((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))).hom ▷ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ (((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) ◁ (tlWhisk Z₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (W₁, W₂)).symm)))).symm.hom) ▷ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ ((assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ◁ ((tlWhisk W₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (Z₁, Z₂)).symm)))).hom ▷ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) ⊗≫ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ◁ ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))).inv ⊗≫ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) ◁ (assocNat (𝟙 W₁) N (𝟙 Z₁ ⊗ₘ P)).inv) ⊗≫ (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)).inv ▷ (hsRGenBoxesHand0 Z₁ Z₂ W₁ W₂ P N) ⊗≫ ((hsRGenBoxesHand Z₁ Z₂ W₁ W₂ P N).hom ≫ (λ_ (hsRGenBoxesHand1 Z₁ Z₂ W₁ W₂ P N)).inv ≫ (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)).hom ▷ (hsRGenBoxesHand1 Z₁ Z₂ W₁ W₂ P N)) ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ ((assocInvNat (𝟙 Z₁) P (𝟙 W₁ ⊗ₘ N)).inv ▷ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ (((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))).hom ▷ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ (((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) ◁ (tlWhisk Z₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (W₁, W₂)).symm)))).symm.hom) ▷ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ 𝟙 _ := by
        rw [TwoDualizableData.assocNat_insert_demate]
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ◁ ((assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ◁ ((tlWhisk W₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (Z₁, Z₂)).symm)))).hom ▷ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))) ⊗≫ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ◁ ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm (λ_ P).symm) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ P))) ≪≫ (tensorFun B).mapComp (N ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ P)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (N ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ P)))).inv ⊗≫ (compNat (assocInvNat (𝟙 Z₁) P (𝟙 W₁ ⊗ₘ N)) (compNat (braidNat (𝟙 Z₁ ⊗ₘ P) (𝟙 W₁ ⊗ₘ N)) (assocNat (𝟙 W₁) N (𝟙 Z₁ ⊗ₘ P)))).inv ⊗≫ ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₁)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ P).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₁)).symm (ρ_ N).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ N) (𝟙 W₁ ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ N)) (P ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) (𝟙 Z₁ ×ₘ (P ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)))).hom ▷ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ⊗≫ ((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ N))) ◁ (tlWhisk Z₁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (W₁, W₂)).symm)))).symm.hom) ▷ (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ 𝟙 _ := by
        rw [unit_insert_exchange]
        simp only [hsRGenBoxesHand, compNat, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
        bicategory
  rw [hJ]
  simp only [hsRGenBoxesStep1, hsRGenBoxesStep2, squarePaste, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  bicategory

end

end BraidedMonoidalBicategory

end Cattrace
