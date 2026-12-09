import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBa

/-!
# Region 6f₃PBᵐ: brick PBᵐ — `cyclicShiftMirrorPBLHS` is the frame cell `cyclicShiftMirrorPBFrame`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PB` (md5 a26c2b42). The frame `cyclicShiftMirrorPBFrame` (stated 16:5xZ, GO 18:1xZ) is
the letterwise mirror of RB's `cyclicShiftPBFrame`, with the generic `pentRevShiftMirror` (module PentRevShiftMirror) in place of `pentRevShift`. The brick
`pbLHSMirror_eq_frame` is RB's proof transcribed: the pentagonator in its `pentRevShiftMirror` form (`pentRevShiftMirror_whiskerLeft_cancel`) and
`cyclicShiftMirrorSlideWPrep` in units form (`slideWPrepMirror_eq_units`), then the two moves `pbMirror_segA`, `pbMirror_segB` under the shared opening (R5ᵐ⁻¹
and the fusion). Used by the mirror of CS's Region6f3g (`Mᵐ₁₅`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **PBᵐ's frame** (the letterwise mirror of RB's `cyclicShiftPBFrame`, Region6f3PB): the naturality of `a` at `(R, b_{S',R'}, S)` inverted, the fusion
`tensorRightComp₃ … S` into `hexRTgt S' R R' ⊗ S`, `pentRevShiftMirror R R' S' S` (the mirror of RB's `pentRevShift S S' R' R`), the naturality of `a` at `(R, R', b_{S',S})`
inverted with the unit constraint `tensorIdLeft R R' (braid S' S)`. Stated 16:5xZ, GO 18:1xZ. -/
def cyclicShiftMirrorPBFrame (R R' S S' : B) :
    strandBlockWord S' R R' S ≅ ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocNat (𝟙 R) (braid S' R') (𝟙 S)).symm ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S)
      (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (hexRTgt S' R R' ⊗ₘ 𝟙 S) (whiskerRightIso (pentRevShiftMirror R R' S' S) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S)
      ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).symm ≪≫ whiskerRightIso (tensorIdLeft R R' (braid S' S)) (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- **(PBᵐ)** `cyclicShiftMirrorPBLHS` is the frame cell `cyclicShiftMirrorPBFrame`: the pentagonator in its `pentRevShiftMirror` form and
`cyclicShiftMirrorSlideWPrep` in units form, then the two moves `pbMirror_segA`, `pbMirror_segB` under the shared opening (R5ᵐ⁻¹ and the fusion). -/
theorem pbLHSMirror_eq_frame (R R' S S' : B) : cyclicShiftMirrorPBLHS R R' S S' = cyclicShiftMirrorPBFrame R R' S S' := by
  ext
  simp only [cyclicShiftMirrorPBLHS, cyclicShiftMirrorPBFrame, slideWPrepMirror_eq_units, strandBlockNestedRest, tensorRightIso₃₃,
    tensorRightComp₃, trWhisk, bicategoricalIsoComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  rw [← pentRevShiftMirror_whiskerLeft_cancel R R' S' S]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  iterate 9 congr 1
  rw [reassoc_of% (pbMirror_segA R R' S S')]
  exact pbMirror_segB R R' S S'

end BraidedMonoidalBicategory
end Cattrace
