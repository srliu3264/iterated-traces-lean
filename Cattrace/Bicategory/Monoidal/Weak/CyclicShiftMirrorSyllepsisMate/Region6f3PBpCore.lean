import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e6z
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHS

/-!
# Region 6f of the MIRROR mate identity, Stage 2, frame brick PB'ᵐ (Pᵐ-side) — the core identity

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore` (md5 2d98e8ed; generator `gen_region6f3PBpCore_mirror.py`), the LEFT-whiskered twin.
On the LEFT factor `S ⊗ …` of `Yᵐ_M`'s Pᵐ-side, the slide of `S` across `b_{R',Zᵐ}` (`cyclicShiftMirrorSlideZHex`, Region6e6zᵐ) leaves the fused letter
`(S ⊗ hexR R' S' R)⁻¹` and its tail `S ⊗ μ_Zᵐ` (`cyclicShiftMirrorSlideZLetter`, the letter `b_{R',Zᵐ}` as `a•_(R',S',R) ⊙ hexRSrc ⊙ a•_(S',R,R')` up to the units
`ε_(R',S',R)`, `η⁻¹_(S',R,R')`), which `strandBlockHalfToWord R' S S' R`'s opening `tensorLeftIso₃₃ S (hexR R' S' R)` follows between the frames `S ⊗ a_(R',S',R)`,
`S ⊗ a_(S',R,R')`. The brick says this cut is the pair of left-whiskered unit cancellations on the OUTER frames and nothing else.

The four pieces, the left twins of CR's: (L1) `tensorLeftComp₃_tlWhisk_unitDressedLetter` — the slot `U_W ⊗ (−)` on a letter dressed by two unit cancellations
(CR's `unitDressedLetter`, REUSED; `cyclicShiftMirrorSlideZLetter` is its instance, `tlWhisk_slideZLetterMirror_eq_counits`): the pseudofunctor laws of `tensorLeft W`
in the landed slot letters (`tensorLeft_map₂_id_comp`, `_whiskerRight_weak`, `_whiskerLeft_weak`, `_associator(_inv)`, `_leftUnitor`, `_rightUnitor`), the tensorator
pairs cancelled, one interchange; (L2) `map₂Iso_eq_tensorLeftIso₃₃` (SyllepsisCounitFormsWhisker) reads the fused `(S ⊗ hexR)⁻¹` as the `₃₃` opening inverted between
fusions; (L3) the two LEFT-whiskered triangles `whiskerLeftEquiv_assocUnit_assocCounit_left` at `(S R' S' R)` and `(S S' R R')` — the left zigzags, solved for
`a ◁ ε` and `η⁻¹ ▷ a` (CR's right-whiskered brick uses the right zigzags: the whiskering side exchanges the zigzag), so the inner cancellations move to the outer
frames; (L4) the `₃₃` pair cancels after two pinned interchanges. `whiskerLeftEquivUnit_symm_eq` turned out unnecessary (only `whiskerLeftEquivCounit_symm_eq` is used).

* `tensorLeftComp₃_tlWhisk_unitDressedLetter W η b ε` — `tensorLeftComp₃ W a₁ (a₁' ≫ b ≫ a₂') a₂ ≪≫ tlWhisk W (unitDressedLetter η b ε)` is
  `[a₁] ◁ (tensorLeftComp₃ W a₁' b a₂')⁻¹ ▷ [a₂]`, `whiskerLeftEquivCounit W η.symm ▷ …`, `[b] ◁ whiskerLeftEquivCounit W ε` (binder `MonoidalBicategoryWeak`,
  namespace `Cattrace.MonoidalBicategory`);
* `tlWhisk_slideZLetterMirror_eq_counits` — the instance at `ε•_(R',S',R)`, `b_(R',S'⊗R)`, `η•_(S',R,R')`;
* `cyclicShiftMirrorPBrickPSlide R R' S S'` — the slide side (the cut, source to target); `cyclicShiftMirrorPBrickPFrame R R' S S'` — the frame side:
  `whiskerLeftEquivCounit S η⁻¹_(R',S',R) ▷ …`, `… ◁ whiskerLeftEquivCounit S ε_(S',R,R')`;
* `pBrickPMirror_core : cyclicShiftMirrorPBrickPSlide R R' S S' = cyclicShiftMirrorPBrickPFrame R R' S S'`.

Dictionary of this module: `trWhisk e S ↦ tlWhisk S eᵐ`, `tensorRightComp₃ a b c S ↦ tensorLeftComp₃ S aᵐ bᵐ cᵐ`, `tensorRightIso₃₃ e S ↦ tensorLeftIso₃₃ S eᵐ`,
`whiskerRightEquivCounit ε S ↦ whiskerLeftEquivCounit S εᵐ` with unit ↔ counit (`assocCounit R S' R' ↦ (assocUnit R' S' R).symm`, `(assocUnit R' R S').symm ↦
assocCounit S' R R'`); letters `hexS R S' R' ↦ hexR R' S' R`, `hexSSrc R S' R' ↦ hexRSrc R' S' R`, `(x ⊗ₘ 𝟙 S) ↦ (𝟙 S ⊗ₘ xᵐ)`; CR's right zigzags ↦ the left zigzags.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped CategoryTheory.Prod

section Slot
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot `U_W ⊗ (−)` on a unit-dressed letter (the left twin of CR's `tensorRightComp₃_trWhisk_unitDressedLetter`): the three-letter fusion followed by
`U_W ⊗ unitDressedLetter η b ε` is the dressing of the whiskered letter `U_W ⊗ b` by the whiskered cancellations `whiskerLeftEquivCounit W η.symm`,
`whiskerLeftEquivCounit W ε`, the inner word re-split by `tensorLeftComp₃`. -/
theorem tensorLeftComp₃_tlWhisk_unitDressedLetter (W : B) {P Q M N : B} {a₁ : P ⟶ Q} {a₁' : Q ⟶ P} (η : 𝟙 P ≅ a₁ ≫ a₁') (b : P ⟶ M)
    {a₂' : M ⟶ N} {a₂ : N ⟶ M} (ε : a₂' ≫ a₂ ≅ 𝟙 M) :
    tensorLeftComp₃ W a₁ (a₁' ≫ b ≫ a₂') a₂ ≪≫ tlWhisk W (unitDressedLetter η b ε) =
      whiskerLeftIso (𝟙 W ⊗ₘ a₁) (whiskerRightIso (tensorLeftComp₃ W a₁' b a₂').symm (𝟙 W ⊗ₘ a₂)) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit W η.symm) ((𝟙 W ⊗ₘ b) ≫ (𝟙 W ⊗ₘ a₂') ≫ (𝟙 W ⊗ₘ a₂)) ≪⊗≫
        whiskerLeftIso (𝟙 W ⊗ₘ b) (whiskerLeftEquivCounit W ε) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [tensorLeftComp₃, tlWhisk, whiskerLeftEquivCounit, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, unitDressedLetter_hom]
  repeat rw [tensorLeft_map₂_id_comp]
  rw [tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator_inv,
    tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_whiskerRight_weak,
    tensorLeft_map₂_leftUnitor, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_rightUnitor]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ a₁) ◁ (tensorLeftComp W a₁' (b ≫ a₂')).inv) ▷ (𝟙 W ⊗ₘ a₂) ⊗≫
        (α_ (𝟙 W ⊗ₘ a₁) (𝟙 W ⊗ₘ a₁') (𝟙 W ⊗ₘ (b ≫ a₂'))).inv ▷ (𝟙 W ⊗ₘ a₂) ⊗≫
        (((tensorLeftComp W a₁ a₁').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η.inv) ≫ ((tensorFun B).mapId (W, P)).hom) ▷
            (𝟙 W ⊗ₘ (b ≫ a₂')) ≫ 𝟙 (W ⊗ P) ◁ (tensorLeftComp W b a₂').inv) ▷ (𝟙 W ⊗ₘ a₂) ⊗≫
        (α_ (𝟙 W ⊗ₘ b) (𝟙 W ⊗ₘ a₂') (𝟙 W ⊗ₘ a₂)).hom ⊗≫
        (𝟙 W ⊗ₘ b) ◁ ((tensorLeftComp W a₂' a₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε.hom) ≫
          ((tensorFun B).mapId (W, M)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]; bicategory

end Slot

end MonoidalBicategory

namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (L1ᵐ) The mirror slide's letter iso `μ_Zᵐ = cyclicShiftMirrorSlideZLetter`, left-whiskered by `S` after the fusion of its three letters, is the two
left-whiskered unit cancellations on the split letters: `tensorLeftComp₃_tlWhisk_unitDressedLetter` at `η = ε•_(R',S',R)`, `b_(R',S'⊗R)`, `ε = η•_(S',R,R')`
(`cyclicShiftMirrorSlideZLetter` is `unitDressedLetter (assocCounit R' S' R).symm (braid R' (S' ⊗ R)) (assocUnit S' R R').symm`). -/
theorem tlWhisk_slideZLetterMirror_eq_counits (R R' S S' : B) :
    tensorLeftComp₃ S (assocInv R' S' R) (hexRSrc R' S' R) (assocInv S' R R') ≪≫ tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S') =
      whiskerLeftIso (𝟙 S ⊗ₘ assocInv R' S' R)
          (whiskerRightIso (tensorLeftComp₃ S (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R')).symm
            (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R' S' R))
          ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
        whiskerLeftIso (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) (whiskerLeftEquivCounit S (assocUnit S' R R').symm) ≪⊗≫
        Iso.refl _ :=
  tensorLeftComp₃_tlWhisk_unitDressedLetter S (assocCounit R' S' R).symm (braid R' (S' ⊗ R)) (assocUnit S' R R').symm

/-- The slide side of brick PB'ᵐ on the LEFT factor `S ⊗ …`: the expand's three letters fused, `(S ⊗ hexR R' S' R)⁻¹`, the letter iso `S ⊗ μ_Zᵐ`
after the fusion with the slide's two `S ⊗ a•`, then (between the frames `S ⊗ a_(R',S',R)`, `S ⊗ a_(S',R,R')`) the `₃₃` opening of
`hexR R' S' R` (`strandBlockHalfToWord R' S S' R`'s cell) — as it occurs in `Yᵐ_M`'s Pᵐ-side. -/
def cyclicShiftMirrorPBrickPSlide (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫
        ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
        (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≅
      (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R))
      (whiskerRightIso (tensorLeftComp₃ S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R))
        ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R))
      (whiskerRightIso (tlWhisk S (hexR R' S' R)).symm ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R' S' R)
      (whiskerRightIso
        (tensorLeftComp₃ S (assocInv R' S' R) (hexRSrc R' S' R) (assocInv S' R R') ≪≫ tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S'))
        (𝟙 S ⊗ₘ assoc S' R R')) ≪⊗≫
    tensorLeftIso₃₃ S (hexR R' S' R) ≪⊗≫
    Iso.refl _

/-- The frame side of brick PB'ᵐ on the left factor: no hexagon — the outer frame `S ⊗ a_(R',S',R)` cancels the slide's `S ⊗ a•_(R',S',R)` by the
left-whiskered `η⁻¹_(R',S',R)`, the slide's `S ⊗ a•_(S',R,R')` cancels the outer `S ⊗ a_(S',R,R')` by the left-whiskered `ε_(S',R,R')`. -/
def cyclicShiftMirrorPBrickPFrame (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫
        ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
        (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≅
      (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit S (assocUnit R' S' R).symm)
      (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
        (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))
      (whiskerLeftEquivCounit S (assocCounit S' R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **PB'ᵐ core.** The slide side equals the frame side: (L2) the fused `(S ⊗ hexR)⁻¹` is the `₃₃` opening inverted up to fusions
(`map₂Iso_eq_tensorLeftIso₃₃`), (L1) the letter iso is the two inner unit cancellations on split letters, (L3) two LEFT-whiskered triangle
identities (the left zigzags, where CR's right-whiskered brick uses the right zigzags) move the cancellations from the inner to the outer frames,
(L4) the `₃₃` pair cancels. -/
theorem pBrickPMirror_core (R R' S S' : B) : cyclicShiftMirrorPBrickPSlide R R' S S' = cyclicShiftMirrorPBrickPFrame R R' S S' := by
  -- (L3) the two LEFT triangles (`whiskerLeftEquiv_assocUnit_assocCounit_left`), solved for the inner cancellations
  have hT₁ : (𝟙 S ⊗ₘ assoc R' S' R) ◁ (whiskerLeftEquivCounit S (assocCounit R' S' R)).hom =
      (α_ _ _ _).inv ≫ (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (𝟙 S ⊗ₘ assoc R' S' R) ≫
        (λ_ _).hom ≫ (ρ_ _).inv := by
    have h := whiskerLeftEquiv_assocUnit_assocCounit_left S R' S' R
    calc (𝟙 S ⊗ₘ assoc R' S' R) ◁ (whiskerLeftEquivCounit S (assocCounit R' S' R)).hom
        = (α_ _ _ _).inv ≫ (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (𝟙 S ⊗ₘ assoc R' S' R) ≫
            ((whiskerLeftEquivUnit S (assocUnit R' S' R)).hom ▷ (𝟙 S ⊗ₘ assoc R' S' R) ≫
              (α_ (𝟙 S ⊗ₘ assoc R' S' R) (𝟙 S ⊗ₘ assocInv R' S' R) (𝟙 S ⊗ₘ assoc R' S' R)).hom ≫
              (𝟙 S ⊗ₘ assoc R' S' R) ◁ (whiskerLeftEquivCounit S (assocCounit R' S' R)).hom) := by
          simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
      _ = _ := by rw [h]
  have hT₂ : (whiskerLeftEquivUnit S (assocUnit S' R R')).inv ▷ (𝟙 S ⊗ₘ assoc S' R R') =
      (α_ _ _ _).hom ≫ (𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom ≫
        (ρ_ _).hom ≫ (λ_ _).inv := by
    have h := whiskerLeftEquiv_assocUnit_assocCounit_left S S' R R'
    calc (whiskerLeftEquivUnit S (assocUnit S' R R')).inv ▷ (𝟙 S ⊗ₘ assoc S' R R')
        = (whiskerLeftEquivUnit S (assocUnit S' R R')).inv ▷ (𝟙 S ⊗ₘ assoc S' R R') ≫
            ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ (𝟙 S ⊗ₘ assoc S' R R') ≫
              (α_ (𝟙 S ⊗ₘ assoc S' R R') (𝟙 S ⊗ₘ assocInv S' R R') (𝟙 S ⊗ₘ assoc S' R R')).hom ≫
              (𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom) ≫
            ((ρ_ _).hom ≫ (λ_ _).inv) := by
          rw [h]; simp
      _ = _ := by simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  unfold cyclicShiftMirrorPBrickPSlide cyclicShiftMirrorPBrickPFrame
  rw [tlWhisk_slideZLetterMirror_eq_counits, whiskerLeftEquivCounit_symm_eq, whiskerLeftEquivCounit_symm_eq]
  have hL2 : (tlWhisk S (hexR R' S' R)).symm =
      (tensorLeftComp₃ S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).symm ≪≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).symm ≪≫
        tensorLeftComp₃ S (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') := by
    rw [show tlWhisk S (hexR R' S' R) = (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 S)) (hexR R' S' R)) from rfl,
      map₂Iso_eq_tensorLeftIso₃₃, Iso.trans_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  rw [hL2]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ (((tensorLeftComp₃ S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).hom ≫ (tensorLeftComp₃ S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).inv) ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ (((tensorLeftComp₃ S (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R')).hom ≫ (tensorLeftComp₃ S (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R')).inv) ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ◁ (whiskerLeftEquivCounit S (assocCounit R' S' R)).hom) ▷ ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).inv ▷ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ◁ (whiskerLeftEquivCounit S (assocCounit R' S' R)).hom) ▷ ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).inv ▷ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ⊗≫
        ((α_ _ _ _).inv ≫ (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ▷ ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) ◁ ((α_ _ _ _).hom ≫ (𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        rw [hT₁, hT₂]
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ≫ (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')))) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R'))) ≫ 𝟙 (S ⊗ ((R' ⊗ S') ⊗ R)) ◁ ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')))) ⊗≫
        ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        rw [whisker_exchange (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')))]
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom) ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom ≫ (tensorLeftIso₃₃ S (hexR R' S' R)).inv ▷ 𝟙 (S ⊗ (S' ⊗ (R ⊗ R')))) ⊗≫
        (tensorLeftIso₃₃ S (hexR R' S' R)).hom ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        rw [← whisker_exchange (tensorLeftIso₃₃ S (hexR R' S' R)).inv (whiskerLeftEquivCounit S (assocCounit S' R R')).hom]
    _ = 𝟙 ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        (whiskerLeftEquivUnit S (assocUnit R' S' R)).inv ▷ (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫
        ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom ⊗≫
        ((tensorLeftIso₃₃ S (hexR R' S' R)).inv ≫ (tensorLeftIso₃₃ S (hexR R' S' R)).hom) ⊗≫ 𝟙 ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
