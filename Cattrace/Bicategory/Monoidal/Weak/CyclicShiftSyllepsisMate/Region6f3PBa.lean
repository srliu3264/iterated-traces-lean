import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips

/-!
# Region 6f₃PBa: brick PB, the two moves

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick PB). After the opening of
`cyclicShiftPBLHS` (R5⁻¹, the fusion `tensorLeftComp₃ S` into `S ⊗ hexSTgt R' R S'` — the frame's first cells, shared with `cyclicShiftPBFrame`) the
rest of the left-hand side is: `S ⊗ hexS⁻¹`, the unfusion into the three letters of `S ⊗ hexSSrc R' R S'`, `pentRev S S' R' R` in its `pentRevShift`
form (`pentRevShift_whiskerLeft_cancel`: `pentRevShift` under the third letter, then the counit `whiskerLeftEquivCounit S (assocCounit S' R' R)`),
R2⁻¹, and `cyclicShiftSlideWPrep` in units form (`slideWPrep_eq_units`: the counit inverted, the fusion, `S ⊗ hexS`). Two moves:

* `pb_segA` — the counit passes R2⁻¹ (disjoint letters) and meets its inverse: `pentRevShift` and R2⁻¹ remain, under the three letters;
* `pb_segB` — the unfusion and the fusion meet across `pentRevShift` and R2⁻¹ (disjoint letters) and cancel; then `S ⊗ hexS⁻¹` and `S ⊗ hexS` meet
  and cancel: the frame cells `pentRevShift S S' R' R` and R2⁻¹ under `S ⊗ hexSTgt R' R S'` remain.

Both statements are the goal's own atoms (one `trace_state` dump of the opened goal); the proofs are `⊗≫`-block forms by `bicategory`, one
`whisker_exchange` per move and the cancellations.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (PB, move 1) In `cyclicShiftPBLHS` with `pentRev` in the `pentRevShift` form and `slideWPrep` in units form, the counit
`whiskerLeftEquivCounit S (assocCounit S' R' R)` of `pentRev`'s cancellation passes R2⁻¹ (disjoint letters) and meets its inverse from `slideWPrep`:
what remains is `pentRevShift` and R2⁻¹ under the three letters `S ⊗ a•_{R',R,S'}`, `S ⊗ b_{W,S'}`, `S ⊗ a•_{S',R',R}`. -/
theorem pb_segA (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ ((𝟙 S ⊗ₘ assocInv S' R' R) ◁ (pentRevShift S S' R' R).hom) ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (α_ (𝟙 S ⊗ₘ assocInv S' R' R) (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)).inv ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).hom ▷ (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (λ_ (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ((assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).hom ≫
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (α_ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).inv ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).inv ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R)) ◁ (assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R)) ◁ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R)) ((braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).hom ≫
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (α_ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (assocInv S S' (R' ⊗ R)) ((braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).hom ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).inv ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ◁ (ρ_ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')).inv) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (𝟙 (S ⊗ S' ⊗ R' ⊗ R))).inv ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).inv) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ assoc S' R' R))).hom ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ◁ (α_ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (𝟙 S ⊗ₘ assocInv S' R' R) (𝟙 S ⊗ₘ assoc S' R' R)).inv) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (𝟙 S ⊗ₘ assoc S' R' R)).inv ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) =
    𝟙 _ ⊗≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R))) ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ ((𝟙 S ⊗ₘ assocInv S' R' R) ◁ (pentRevShift S S' R' R).hom)) ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ⊗≫
        ((((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).hom) ▷ (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ 𝟙 (S ⊗ S' ⊗ R' ⊗ R)) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R))) ⊗≫
        (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).inv) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ ((𝟙 S ⊗ₘ assocInv S' R' R) ◁ (pentRevShift S S' R' R).hom)) ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ⊗≫
        ((((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ assoc S' R' R))) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R)) ≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).hom) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)) ⊗≫
        (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).inv) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ ((𝟙 S ⊗ₘ assocInv S' R' R) ◁ (pentRevShift S S' R' R).hom)) ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ⊗≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ assoc S' R' R))) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R)) ⊗≫
        ((((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).hom) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R' R)).inv) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
          bicategory

set_option maxHeartbeats 4000000 in
/-- (PB, move 2) The unfusion `(tensorLeftComp₃ S)⁻¹` of `R4⁻¹` and the fusion of `slideWPrep` meet across `pentRevShift` and R2⁻¹ (disjoint letters) and
cancel; then `S ⊗ hexS⁻¹` and `S ⊗ hexS` meet and cancel: the frame cells `pentRevShift` and R2⁻¹ under `S ⊗ hexSTgt R' R S'` remain. -/
theorem pb_segB (R R' S S' : B) :
    ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫
      (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).inv) ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).hom ≫
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (α_ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (𝟙 S ⊗ₘ assocInv S' R' R) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).hom ≫
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ◁ (𝟙 S ⊗ₘ assocInv S' R' R) ◁ (α_ (assocInv S (S' ⊗ R') R) (assocInv S S' R' ⊗ₘ 𝟙 R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).inv ≫
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ◁ (α_ (𝟙 S ⊗ₘ assocInv S' R' R) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).inv ≫
      (α_ (𝟙 S ⊗ₘ assocInv R' R S') (𝟙 S ⊗ₘ braid (R' ⊗ R) S') (((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).inv ≫
      (𝟙 _ ⊗≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R))) ⊗≫ 𝟙 _) ≫
      ((𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).hom) ▷ (𝟙 S ⊗ₘ assoc S' R' R) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).hom ▷ (𝟙 S ⊗ₘ assoc S' R' R) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).hom ▷ (𝟙 S ⊗ₘ assoc S' R' R) ▷ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫
      (α_ (𝟙 S ⊗ₘ hexSTgt R' R S') (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).hom ≫
      (α_ (𝟙 S ⊗ₘ hexSTgt R' R S') (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).inv =
    (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S') ≫ assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) ◁ (α_ (assocInv S (S' ⊗ R') R) (assocInv S S' R' ⊗ₘ 𝟙 R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).inv ≫
      (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫
      (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫
      (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫
      (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).inv ≫
      (α_ (𝟙 S ⊗ₘ hexSTgt R' R S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))).inv ≫
      ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) ◁ (assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫
      ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) ◁ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R ≫
      (α_ (𝟙 S ⊗ₘ hexSTgt R' R S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) ((braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).hom ≫
      (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R)) ((braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).hom ≫
      (α_ (𝟙 S ⊗ₘ hexSTgt R' R S') (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)).inv := by
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫ ((tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).inv ≫ (𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).inv) ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R))) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).hom ≫ (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).hom) ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)) ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).hom ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫ ((tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).inv ≫ (𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).inv) ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).hom ≫ (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).hom) ▷ ((assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (assocInv R' R S' ≫ braid (R' ⊗ R) S' ≫ assocInv S' R' R)) ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R)))) ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).hom ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫ (((tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).inv ≫ (𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).inv) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ◁ (tensorLeftComp S (braid (R' ⊗ R) S') (assocInv S' R' R)).hom ≫ (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R)).hom)) ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫ ((𝟙 S ⊗ₘ (assocInv R' R S' ≫ braid (R' ⊗ R) S' ≫ assocInv S' R' R)) ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R))) ≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).hom ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫ (((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).hom ▷ ((assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R)))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, id_whiskerRight]
          bicategory
    _ = 𝟙 _ ⊗≫ (((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).inv ≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexS R' R S'))).hom) ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ⊗≫ (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ ((pentRevShift S S' R' R).hom ▷ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (α_ (𝟙 S ⊗ₘ assoc S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (α_ (assocInv S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)).hom ≫ (𝟙 S ⊗ₘ assoc S' R' R) ◁ (assocInv S S' (R' ⊗ R) ◁ ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).inv ≫ (tensorIdRight (braid S S') R' R).hom ▷ assocInv (S' ⊗ S) R' R))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id, id_whiskerRight]
          bicategory

end BraidedMonoidalBicategory
end Cattrace
