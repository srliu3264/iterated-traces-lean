import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e6z
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5wR
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2

/-!
# Region 6f, Stage 2, frame brick PB' (P-side, P2.5) — the core identity

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''', brick PB', with CS's confirmation
of 09:0xZ over its earlier guess: the probe of 08:22Z). On the right factor `… ⊗ S` of `Y_M`'s P-side, the slide of `S` across `b_{Z,R'}`
(`cyclicShiftSlideZHex`, Region6e6z) leaves the fused letter `(hexS R S' R' ⊗ S)⁻¹` and its tail `μ_Z ⊗ S` (`cyclicShiftSlideZLetter`, the letter
`b_{Z,R'}` as `a_(R,S',R') ⊙ hexSSrc ⊙ a_(R',R,S')` up to the units `η⁻¹_(R,S',R')`, `ε_(R',R,S')`), which `blockStrandHalfToWord`'s opening
`tensorRightIso₃₃ (hexS R S' R') S` follows between the frames `a•_(R,S',R') ⊗ S`, `a•_(R',R,S') ⊗ S`. The brick says this cut is the pair of
right-whiskered unit cancellations on the OUTER frames and nothing else — no hexagon, no `L5` dressing (`assocInvNat`, `tensorIdLeft`), no `pentRev`
(CS's `L6 = (pentRev R S' R' S)⁻¹` produces the frames and stays outside the cut).

The four pieces: (L1) `tensorRightComp₃_trWhisk_unitDressedLetter` — the slot `(−) ⊗ U_W` on a letter dressed by two unit cancellations
(`unitDressedLetter`; `cyclicShiftSlideZLetter` is its instance, `trWhisk_slideZLetter_eq_counits`): the pseudofunctor laws of `tensorRight W` in the
landed slot letters (`tensorRight_map₂_comp_slot`, `_whiskerRight_weak`, `_whiskerLeft_weak`, `_associator(_inv)`, `_leftUnitor`, `_rightUnitor`), the
tensorator pairs cancelled, one interchange; (L2) `map₂Iso_eq_tensorRightIso₃₃` (Region5wR) reads the fused `(hexS ⊗ S)⁻¹` as the `₃₃` opening inverted
between fusions; (L3) the two right-whiskered triangles `whiskerRightEquiv_assocUnit_assocCounit_right` at `(R S' R' S)` and `(R' R S' S)`, solved for
the inner cancellations `(whiskerRightEquivUnit η)⁻¹`; (L4) the `₃₃` pair cancels after two pinned interchanges. The design had one triangle; the probe
showed two (one per frame), and that `L5` is untouched on both sides.

* `unitDressedLetter η b ε : a₁ ≫ (a₁' ≫ b ≫ a₂') ≫ a₂ ≅ b`, `unitDressedLetter_hom` (its structural form) — binder `Bicategory` only;
* `tensorRightComp₃_trWhisk_unitDressedLetter` — `tensorRightComp₃ a₁ (a₁' ≫ b ≫ a₂') a₂ W ≪≫ trWhisk (unitDressedLetter η b ε) W` is
  `[a₁] ◁ (tensorRightComp₃ a₁' b a₂' W)⁻¹ ▷ [a₂]`, `whiskerRightEquivCounit η.symm W ▷ …`, `[b] ◁ whiskerRightEquivCounit ε W` (binder
  `MonoidalBicategoryWeak`, namespace `Cattrace.MonoidalBicategory`);
* `trWhisk_slideZLetter_eq_counits` — the instance at `η_(R,S',R')`, `b_(R⊗S',R')`, `ε_(R',R,S')`;
* `cyclicShiftPBrickPSlide R R' S S'` — the slide side (the cut, source to target): the expand's three letters fused, `(hexS R S' R' ⊗ S)⁻¹`, the slide's
  tail (`tensorRightComp₃ a hexSSrc a S ≪≫ μ_Z ⊗ S`), `tensorRightIso₃₃ (hexS R S' R') S`;
* `cyclicShiftPBrickPFrame R R' S S'` — the frame side: `whiskerRightEquivCounit ε_(R,S',R') S ▷ …`, `… ◁ whiskerRightEquivCounit η⁻¹_(R',R,S') S`;
* `pBrickP_core : cyclicShiftPBrickPSlide R R' S S' = cyclicShiftPBrickPFrame R R' S S'`.

Θ-side (PB'Θ, the role swap at `(S, S', R, R')`): the same core at the letters of the Θ-slide, against `hexR R (S ⊗ R') S'`'s opening —
`tensorRightComp₃_trWhisk_unitDressedLetter` is stated for that reuse. Mirror (BB): the left-whiskered twins (`tlWhisk`, `whiskerLeftEquivCounit`,
`tensorLeftIso₃₃`), from the `tensorLeft` slot laws.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped CategoryTheory.Prod

section Letter
variable {B : Type u} [Bicategory.{w, v} B]

/-- A letter `b` dressed by two unit cancellations: `a₁ ≫ (a₁' ≫ b ≫ a₂') ≫ a₂ ≅ b` by `η⁻¹` on the left pair and `ε` on the right pair. -/
def unitDressedLetter {P Q M N : B} {a₁ : P ⟶ Q} {a₁' : Q ⟶ P} (η : 𝟙 P ≅ a₁ ≫ a₁') (b : P ⟶ M) {a₂' : M ⟶ N} {a₂ : N ⟶ M}
    (ε : a₂' ≫ a₂ ≅ 𝟙 M) : a₁ ≫ (a₁' ≫ b ≫ a₂') ≫ a₂ ≅ b :=
  Iso.refl _ ≪⊗≫ whiskerRightIso η.symm (b ≫ a₂' ≫ a₂) ≪⊗≫ whiskerLeftIso b ε ≪⊗≫ Iso.refl _

/-- The structural form of `unitDressedLetter`: the two cancellations as `η⁻¹ ▷ (b ≫ a₂')` under `▷ a₂` and `b ◁ ε`, between the associators and
unitors that place them. -/
theorem unitDressedLetter_hom {P Q M N : B} {a₁ : P ⟶ Q} {a₁' : Q ⟶ P} (η : 𝟙 P ≅ a₁ ≫ a₁') (b : P ⟶ M) {a₂' : M ⟶ N} {a₂ : N ⟶ M}
    (ε : a₂' ≫ a₂ ≅ 𝟙 M) :
    (unitDressedLetter η b ε).hom =
      (α_ a₁ (a₁' ≫ b ≫ a₂') a₂).inv ≫ (α_ a₁ a₁' (b ≫ a₂')).inv ▷ a₂ ≫ (η.inv ▷ (b ≫ a₂')) ▷ a₂ ≫ (λ_ (b ≫ a₂')).hom ▷ a₂ ≫
        (α_ b a₂' a₂).hom ≫ b ◁ ε.hom ≫ (ρ_ b).hom := by
  simp only [unitDressedLetter, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end Letter

section Slot
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot `(−) ⊗ U_W` on a unit-dressed letter: the three-letter fusion followed by `unitDressedLetter η b ε ⊗ U_W` is the dressing of the
whiskered letter `b ⊗ U_W` by the whiskered cancellations `whiskerRightEquivCounit η.symm W`, `whiskerRightEquivCounit ε W`, the inner word
re-split by `tensorRightComp₃`. -/
theorem tensorRightComp₃_trWhisk_unitDressedLetter {P Q M N : B} {a₁ : P ⟶ Q} {a₁' : Q ⟶ P} (η : 𝟙 P ≅ a₁ ≫ a₁') (b : P ⟶ M)
    {a₂' : M ⟶ N} {a₂ : N ⟶ M} (ε : a₂' ≫ a₂ ≅ 𝟙 M) (W : B) :
    tensorRightComp₃ a₁ (a₁' ≫ b ≫ a₂') a₂ W ≪≫ trWhisk (unitDressedLetter η b ε) W =
      whiskerLeftIso (a₁ ⊗ₘ 𝟙 W) (whiskerRightIso (tensorRightComp₃ a₁' b a₂' W).symm (a₂ ⊗ₘ 𝟙 W)) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit η.symm W) ((b ⊗ₘ 𝟙 W) ≫ (a₂' ⊗ₘ 𝟙 W) ≫ (a₂ ⊗ₘ 𝟙 W)) ≪⊗≫
        whiskerLeftIso (b ⊗ₘ 𝟙 W) (whiskerRightEquivCounit ε W) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [tensorRightComp₃, trWhisk, whiskerRightEquivCounit, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, unitDressedLetter_hom]
  repeat rw [tensorRight_map₂_comp_slot]
  rw [tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator_inv,
    tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_whiskerRight_weak,
    tensorRight_map₂_leftUnitor, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_rightUnitor]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ ((a₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp a₁' (b ≫ a₂') W).inv) ▷ (a₂ ⊗ₘ 𝟙 W) ⊗≫
        (α_ (a₁ ⊗ₘ 𝟙 W) (a₁' ⊗ₘ 𝟙 W) ((b ≫ a₂') ⊗ₘ 𝟙 W)).inv ▷ (a₂ ⊗ₘ 𝟙 W) ⊗≫
        (((tensorRightComp a₁ a₁' W).hom ≫ (tensorFun B).map₂ (η.inv ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId (P, W)).hom) ▷
            ((b ≫ a₂') ⊗ₘ 𝟙 W) ≫ 𝟙 (P ⊗ W) ◁ (tensorRightComp b a₂' W).inv) ▷ (a₂ ⊗ₘ 𝟙 W) ⊗≫
        (α_ (b ⊗ₘ 𝟙 W) (a₂' ⊗ₘ 𝟙 W) (a₂ ⊗ₘ 𝟙 W)).hom ⊗≫
        (b ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a₂' a₂ W).hom ≫ (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) ≫
          ((tensorFun B).mapId (M, W)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]; bicategory

end Slot

end MonoidalBicategory

namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (L1) The slide's letter iso `μ_Z = cyclicShiftSlideZLetter`, right-whiskered by `S` after the fusion of its three letters, is the two
right-whiskered unit cancellations on the split letters: `tensorRightComp₃_trWhisk_unitDressedLetter` at `η_(R,S',R')`, `b_(R⊗S',R')`,
`ε_(R',R,S')`. -/
theorem trWhisk_slideZLetter_eq_counits (R R' S S' : B) :
    tensorRightComp₃ (assoc R S' R') (hexSSrc R S' R') (assoc R' R S') S ≪≫ trWhisk (cyclicShiftSlideZLetter R R' S') S =
      whiskerLeftIso (assoc R S' R' ⊗ₘ 𝟙 S)
          (whiskerRightIso (tensorRightComp₃ (assocInv R S' R') (braid (R ⊗ S') R') (assocInv R' R S') S).symm
            (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocUnit R S' R').symm S)
          ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerLeftIso (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) (whiskerRightEquivCounit (assocCounit R' R S') S) ≪⊗≫
        Iso.refl _ :=
  tensorRightComp₃_trWhisk_unitDressedLetter (assocUnit R S' R') (braid (R ⊗ S') R') (assocCounit R' R S') S

/-- The slide side of brick PB' on the right factor `… ⊗ S`: the expand's three letters fused, `(hexS R S' R' ⊗ S)⁻¹`, the letter iso `μ_Z ⊗ S`
after the fusion with the slide's two `a ⊗ S`, then (between the frames `a•_(R,S',R') ⊗ S`, `a•_(R',R,S') ⊗ S`) the `₃₃` opening of
`hexS R S' R'` — as it occurs in `Y_M`'s P-side. -/
def cyclicShiftPBrickPSlide (R R' S S' : B) :
    (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫
        (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
        (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≅
      ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (tensorRightComp₃ (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S)
        ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (trWhisk (hexS R S' R') S).symm ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv R S' R' ⊗ₘ 𝟙 S)
      (whiskerRightIso
        (tensorRightComp₃ (assoc R S' R') (hexSSrc R S' R') (assoc R' R S') S ≪≫ trWhisk (cyclicShiftSlideZLetter R R' S') S)
        (assocInv R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    tensorRightIso₃₃ (hexS R S' R') S ≪⊗≫
    Iso.refl _

/-- The frame side of brick PB' on the right factor: no hexagon — the outer frame `a•_(R,S',R') ⊗ S` cancels the slide's `a_(R,S',R') ⊗ S` by the
right-whiskered `ε_(R,S',R')`, the slide's `a_(R',R,S') ⊗ S` cancels the outer `a•_(R',R,S') ⊗ S` by the right-whiskered `η⁻¹_(R',R,S')`. -/
def cyclicShiftPBrickPFrame (R R' S S' : B) :
    (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫
        (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
        (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≅
      ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' R') S)
      ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
        (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))
      (whiskerRightEquivCounit (assocUnit R' R S').symm S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **PB' core.** The slide side equals the frame side: (L2) the fused `(hexS ⊗ S)⁻¹` is the `₃₃` opening inverted up to fusions
(`map₂Iso_eq_tensorRightIso₃₃`), (L1) the letter iso is the two inner unit cancellations on split letters, (L3) two right-whiskered triangle
identities move the cancellations from the inner to the outer frames, (L4) the `₃₃` pair cancels. -/
theorem pBrickP_core (R R' S S' : B) : cyclicShiftPBrickPSlide R R' S S' = cyclicShiftPBrickPFrame R R' S S' := by
  -- (L3) the two triangles, solved for the inner cancellations
  have hT₁ : (assocInv R S' R' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R S' R') S).inv =
      (α_ _ _ _).inv ≫ (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫
        (λ_ _).hom ≫ (ρ_ _).inv := by
    have h := whiskerRightEquiv_assocUnit_assocCounit_right R S' R' S
    calc (assocInv R S' R' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R S' R') S).inv
        = (assocInv R S' R' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R S' R') S).inv ≫
            ((assocInv R S' R' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R S' R') S).hom ≫
              (α_ (assocInv R S' R' ⊗ₘ 𝟙 S) (assoc R S' R' ⊗ₘ 𝟙 S) (assocInv R S' R' ⊗ₘ 𝟙 S)).inv ≫
              (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ (assocInv R S' R' ⊗ₘ 𝟙 S)) ≫
            ((λ_ _).hom ≫ (ρ_ _).inv) := by
          rw [h]; simp
      _ = _ := by simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
  have hT₂ : (whiskerRightEquivCounit (assocCounit R' R S') S).hom ▷ (assocInv R' R S' ⊗ₘ 𝟙 S) =
      (α_ _ _ _).hom ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ≫
        (ρ_ _).hom ≫ (λ_ _).inv := by
    have h := whiskerRightEquiv_assocUnit_assocCounit_right R' R S' S
    calc (whiskerRightEquivCounit (assocCounit R' R S') S).hom ▷ (assocInv R' R S' ⊗ₘ 𝟙 S)
        = (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (assoc R' R S' ⊗ₘ 𝟙 S) (assocInv R' R S' ⊗ₘ 𝟙 S)).hom ≫
            (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ≫
            ((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).hom ≫
              (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (assoc R' R S' ⊗ₘ 𝟙 S) (assocInv R' R S' ⊗ₘ 𝟙 S)).inv ≫
              (whiskerRightEquivCounit (assocCounit R' R S') S).hom ▷ (assocInv R' R S' ⊗ₘ 𝟙 S)) := by
          simp only [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [h]
  unfold cyclicShiftPBrickPSlide cyclicShiftPBrickPFrame
  rw [trWhisk_slideZLetter_eq_counits, whiskerRightEquivCounit_symm_eq, whiskerRightEquivCounit_symm_eq]
  have hL2 : (trWhisk (hexS R S' R') S).symm =
      (tensorRightComp₃ (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).symm ≪≫
        (tensorRightIso₃₃ (hexS R S' R') S).symm ≪≫
        tensorRightComp₃ (assocInv R S' R') (braid (R ⊗ S') R') (assocInv R' R S') S := by
    rw [show trWhisk (hexS R S' R') S = (tensorFun B).map₂Iso (Iso.prod (hexS R S' R') (Iso.refl (𝟙 S))) from rfl,
      map₂Iso_eq_tensorRightIso₃₃, Iso.trans_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  rw [hL2]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ (((tensorRightComp₃ (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).hom ≫ (tensorRightComp₃ (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).inv) ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ (((tensorRightComp₃ (assocInv R S' R') (braid (R ⊗ S') R') (assocInv R' R S') S).hom ≫ (tensorRightComp₃ (assocInv R S' R') (braid (R ⊗ S') R') (assocInv R' R S') S).inv) ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R S' R') S).inv) ▷ ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).hom ▷ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R S' R') S).inv) ▷ ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).hom ▷ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        ((α_ _ _ _).inv ≫ (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ▷ ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) ◁ ((α_ _ _ _).hom ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        rw [hT₁, hT₂]
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ≫ (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ (((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)))) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))) ≫ 𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) ◁ ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)))) ⊗≫
        ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocCounit R S' R') S).hom ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)))]
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((tensorRightIso₃₃ (hexS R S' R') S).inv ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv) ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ≫ (tensorRightIso₃₃ (hexS R S' R') S).inv ▷ 𝟙 (((R' ⊗ R) ⊗ S') ⊗ S)) ⊗≫
        (tensorRightIso₃₃ (hexS R S' R') S).hom ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        rw [← whisker_exchange (tensorRightIso₃₃ (hexS R S' R') S).inv (whiskerRightEquivUnit (assocUnit R' R S') S).inv]
    _ = 𝟙 ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R S' R') S).hom ▷ ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv ⊗≫
        ((tensorRightIso₃₃ (hexS R S' R') S).inv ≫ (tensorRightIso₃₃ (hexS R S' R') S).hom) ⊗≫ 𝟙 (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
