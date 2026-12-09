import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideSnda
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror

/-!
# The Yang–Baxter cell of the kit opened into its cells, and transported along `V ⊗ −` and `− ⊗ V` (N-d of (u6), part b)

Generic bricks (G3 hand RC for G1, 2026-12-02; sub-node N-d `blockBraidSlideFstOpen_eq_path` of
`lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; public, cited by the head-form rules of part d and open to the mirror hands). The twin of
hand UE3's `BrickBlockSlideSnda` (the same three statements for `breenFramedIsoMirrorR` and the hexagon `R`), whose proof this module follows.

`breenFramedIsoMirror X Y Z` (`Weak/SyllepsisYangBaxterMirror`) is by definition the first-slot slide `braidNat (braid X Y) (𝟙 Z)` between the two
variations `hexSVarFirst Y X Z`, `hexSVarLast X Y Z` of the hexagon `S`; a variation is the hexagon behind, resp. in front of, an inserted pair
of the associator equivalence. So on the six letters
`a•_{X,Y,Z} · (b_{X,Y} ⊗ Z) · a_{Y,X,Z} · (Y ⊗ b_{X,Z}) · a•_{Y,Z,X} · (b_{Y,Z} ⊗ X)` the cell is five cells:
`(hexS Y X Z)⁻¹` on the last three letters, the inverse unit `η_{Y,X,Z}⁻¹ : a ⊙ a• ≅ 𝟙`, the slide, the inverse counit `ε_{Z,X,Y}⁻¹ : 𝟙 ≅ a• ⊙ a`,
`hexS X Y Z` on the first three letters.

* `blockBraidSlideFst_breenFramedIsoMirror_eq_cells` — that equation (definitions unfolded, one coherence computation);
* `blockBraidSlideFst_tensorLeft_breenFramedIsoMirror`, `blockBraidSlideFst_tensorRight_breenFramedIsoMirror` — the same after the letterwise
  transport along `V ⊗ −`, `− ⊗ V`: `tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)` is `(tensorLeftIso₃₃ V (hexS Y X Z))⁻¹`,
  `(whiskerLeftEquivUnit V η)⁻¹`, `whiskerNatLeft (𝟙 V) (braidNat (braid X Y) (𝟙 Z))`, `(whiskerLeftEquivCounit V ε)⁻¹`,
  `tensorLeftIso₃₃ V (hexS X Y Z)` on the transported letters, and the right twin. No theorem of the library related the transported cell to
  the transported slide (the landed `whiskerNatLeft/Right_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, relate it to the SECOND-slot slide
  through Breen's axiom).

Source: the agents' statements; the transport is the pseudofunctoriality of `⊗` in one variable (BrickTransportR1–R4); the atoms of the
transport for a three-letter cell and for a naturality square are hand UE3's `blockBraidSlideSnd_fstL_three`, `blockBraidSlideSnd_fstL_nat`,
`blockBraidSlideSnd_fstR_three`, `blockBraidSlideSnd_fstR_nat` (BrickBlockSlideSnda), cited. Neither Breen's axiom nor the syllepsis is used.
Edge cases: `X = Y` (the slide of `b_{X,X}`), `Z` or `V` the unit object: every cell stays well typed, nothing degenerates. Names: 0 hits in
`lean/Cattrace` (2026-12-02).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The kit's Yang–Baxter cell, opened.** `breenFramedIsoMirror X Y Z` is `(hexS Y X Z)⁻¹` on the last three letters, the inverse unit
`η_{Y,X,Z}⁻¹` of `a ⊣ a•`, the first-slot slide `braidNat (braid X Y) (𝟙 Z)` between two `a•`, the inverse counit `ε_{Z,X,Y}⁻¹`, `hexS X Y Z` on the
first three letters. Proof: the definitions `breenFramedIsoMirror`, `hexSVarFirst`, `hexSVarLast`, `varSrcFirst`, `varSrcLast` unfolded; the two
sides differ by associators and unitors only (one coherence computation). -/
theorem blockBraidSlideFst_breenFramedIsoMirror_eq_cells (X Y Z : B) :
    breenFramedIsoMirror X Y Z =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) (hexS Y X Z).symm ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocUnit Y X Z).symm (braid (Y ⊗ X) Z ≫ assocInv Z Y X)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z) (whiskerRightIso (braidNat (braid X Y) (𝟙 Z)) (assocInv Z Y X)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ braid (X ⊗ Y) Z) (whiskerRightIso (assocCounit Z X Y).symm ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ≪⊗≫
        whiskerRightIso (hexS X Y Z) (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ≪⊗≫
        Iso.refl _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≅
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) := by
  unfold breenFramedIsoMirror hexSVarFirst hexSVarLast
  ext
  simp only [varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp]
  bicategory

/-- **(B-left).** The kit's Yang–Baxter cell transported along `V ⊗ −`, opened: the transported inverse hexagon at `(Y, X, Z)`, the
transported pair of `a_{Y,X,Z}` removed, the transported slide `whiskerNatLeft (𝟙 V) (braidNat (braid X Y) (𝟙 Z))`, the transported pair of
`a•_{Z,X,Y}` inserted, the transported hexagon at `(X, Y, Z)`. Proof: `blockBraidSlideFst_breenFramedIsoMirror_eq_cells` under the letterwise
transport `fstL V` (BrickTransportR4: functorial in composition, whiskerings, associators, unitors), each cell by its atom lemma
(`fstL_six`, `blockBraidSlideSnd_fstL_three`, `blockBraidSlideSnd_fstL_nat` — hand UE3's, BrickBlockSlideSnda —, `fstL_unit`, `fstL_counit`). -/
theorem blockBraidSlideFst_tensorLeft_breenFramedIsoMirror (V X Y Z : B) :
    tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z) =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z)) (tensorLeftIso₃₃ V (hexS Y X Z)).symm ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z))) (whiskerRightIso (whiskerLeftEquivUnit V (assocUnit Y X Z)).symm ((𝟙 V ⊗ₘ braid (Y ⊗ X) Z) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Y Z)) (whiskerRightIso (whiskerNatLeft (𝟙 V) (braidNat (braid X Y) (𝟙 Z))) ((𝟙 V ⊗ₘ assocInv Z Y X))) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ braid (X ⊗ Y) Z)) (whiskerRightIso (whiskerLeftEquivCounit V (assocCounit Z X Y)).symm ((𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ≪⊗≫
        whiskerRightIso (tensorLeftIso₃₃ V (hexS X Y Z)) ((𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ≪⊗≫
        Iso.refl _ :
        (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≅
          (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) := by
  have h := congrArg (fun e => (fstL V e).hom) (blockBraidSlideFst_breenFramedIsoMirror_eq_cells X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, fstL_trans, fstL_symm, fstL_refl, fstL_whiskerLeft, fstL_whiskerRight, fstL_associator, fstL_leftUnitor, sobjL_comp, sobjL_letter, sobjL_id] at h
  simp only [fstL_six, blockBraidSlideSnd_fstL_three, blockBraidSlideSnd_fstL_nat, fstL_counit, fstL_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

/-- **(B-right).** The `− ⊗ V` twin of `blockBraidSlideFst_tensorLeft_breenFramedIsoMirror`: the transported slide is
`whiskerNatRight (braidNat (braid X Y) (𝟙 Z)) (𝟙 V)`. Proof: the same under `fstR V` (BrickTransportR3). -/
theorem blockBraidSlideFst_tensorRight_breenFramedIsoMirror (X Y Z V : B) :
    tensorRightIso₆₆ (breenFramedIsoMirror X Y Z) V =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V)) (tensorRightIso₃₃ (hexS Y X Z) V).symm ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit Y X Z) V).symm ((braid (Y ⊗ X) Z ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerNatRight (braidNat (braid X Y) (𝟙 Z)) (𝟙 V)) ((assocInv Z Y X ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit Z X Y) V).symm (((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerRightIso (tensorRightIso₃₃ (hexS X Y Z) V) ((assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V)) ≪⊗≫
        Iso.refl _ :
        (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫ (assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≅
          ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (blockBraidSlideFst_breenFramedIsoMirror_eq_cells X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft, fstR_whiskerRight, fstR_associator, fstR_leftUnitor, sobj_comp, sobj_letter, sobj_id] at h
  simp only [fstR_six, blockBraidSlideSnd_fstR_three, blockBraidSlideSnd_fstR_nat, fstR_counit, fstR_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

end BraidedMonoidalBicategory

end Cattrace
