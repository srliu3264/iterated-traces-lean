import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.BrickBreenBridge
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportHexS
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a

/-!
# Bricks YB-Rᵐ / YB-Lᵐ: the mirror chain's Yang–Baxter slide of a letter, transported along `V ⊗ −` and `− ⊗ V`

Generic bricks for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; both proved by LA's scripts
mirrored through the kit's left/right twins). The right-strand twins of SU2/LA's BrickYangBaxterTransport (lower module, md5
1d553d78): there the second-slot slide `braidNatSndViaBreen X Y₁ Y₂` (cell `breenFramedIsoMirror`, openings `hexRVar₁`) is transported by `whiskerNatRight · (𝟙 V)`
and `whiskerNatLeft (𝟙 V) ·`; here the first-slot slide `braidNatFstViaBreenR Y₂ Y₁ X` of the mirror node's right-strand letter slides (BrickBreenBridge:
cell `breenFramedIsoMirrorR`, openings `hexSVar₁`). The mirror reductions `cyclicShiftMirrorReduce₀/₅` and the mirrored kill bricks read the same
Yang–Baxter cell letter by letter, as `tensorLeftIso₆₆ V (breenFramedIsoMirrorR …).symm` / `tensorRightIso₆₆ (…) V`; the two bricks identify the two
readings. Every declaration is the letterwise mirror of the lower declaration at the same argument list (BB's `cs/s3/gm.py`):
`hexRVar₁TensorRight ↦ hexSVar₁TensorLeft`, `hexRVar₁TensorLeft ↦ hexSVar₁TensorRight`, `whiskerNatRight_braidNatSndViaBreen_eq ↦
whiskerNatLeft_braidNatFstViaBreenR_eq`, `whiskerNatLeft_braidNatSndViaBreen_eq ↦ whiskerNatRight_braidNatFstViaBreenR_eq`.
Imports: BrickBreenBridge (the definition `braidNatFstViaBreenR`; its theorem is not used here), BrickTransportHexS (`tlWhisk_hexSVar₁`,
`trWhisk_hexSVar₁`), lower Region6f1a (the six-letter tensorators).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- `hexSVar₁ Z Y X` transported along `V ⊗ −`, letter by letter: the block crossing `V ⊗ b_{Z⊗Y,X}` opened by `tensorLeftIso₃₃ V (hexS Z Y X)` between
the transported cell `whiskerLeftEquivCounit V (assocUnit Z Y X).symm` in front ((V1)) and `whiskerLeftEquivUnit V (assocCounit X Z Y).symm` behind ((V3)).
The letterwise mirror of SU2's `hexRVar₁TensorRight X Y Z V`, at the same arguments. -/
def hexSVar₁TensorLeft (X Y Z V : B) :
    (𝟙 V ⊗ₘ braid (Z ⊗ Y) X) ≅ (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc X Z Y) :=
  varSrcLast (whiskerLeftEquivUnit V ((assocCounit X Z Y).symm)) (varSrcFirst (whiskerLeftEquivCounit V ((assocUnit Z Y X).symm)) (tensorLeftIso₃₃ V (hexS Z Y X))) ≪⊗≫
    Iso.refl _

/-- `hexSVar₁ Z Y X` transported along `− ⊗ V`, letter by letter (the `tensorRightIso₃₃` twin). The letterwise mirror of SU2's
`hexRVar₁TensorLeft V X Y Z`, at the same arguments. -/
def hexSVar₁TensorRight (V X Y Z : B) :
    (braid (Z ⊗ Y) X ⊗ₘ 𝟙 V) ≅ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) :=
  varSrcLast (whiskerRightEquivUnit ((assocCounit X Z Y).symm) V) (varSrcFirst (whiskerRightEquivCounit ((assocUnit Z Y X).symm) V) (tensorRightIso₃₃ (hexS Z Y X) V)) ≪⊗≫
    Iso.refl _

/-- **YB-Rᵐ.** The mirror chain's first-slot Yang–Baxter slide `braidNatFstViaBreenR Y₂ Y₁ X` (BrickBreenBridge) transported along `V ⊗ −` by
`whiskerNatLeft (𝟙 V) ·` is its three cells transported letter by letter: the opening `hexSVar₁TensorLeft X Y₂ Y₁ V` under `V ⊗ (b_{Y₂,Y₁} ⊗ X)`, the
Yang–Baxter `tensorLeftIso₆₆ V (breenFramedIsoMirrorR Y₂ Y₁ X).symm`, the closing `(hexSVar₁TensorLeft X Y₁ Y₂ V)⁻¹` before `V ⊗ (X ⊗ b_{Y₂,Y₁})`.

Source: the letterwise mirror of SU2/LA's `whiskerNatRight_braidNatSndViaBreen_eq X Y₁ Y₂ V` (BrickYangBaxterTransport), at the same arguments
(`whiskerNatRight n (𝟙 V) ↦ whiskerNatLeft (𝟙 V) nᵐ`, `braidNatSndViaBreen X Y₁ Y₂ ↦ braidNatFstViaBreenR Y₂ Y₁ X`,
`breenFramedIsoMirror X Y₁ Y₂ ↦ breenFramedIsoMirrorR Y₂ Y₁ X`, `tensorRightIso₆₆ e V ↦ tensorLeftIso₆₆ V eᵐ`).

**Proof (in words).** LA's proof of `whiskerNatLeft_braidNatSndViaBreen_eq` (the `V ⊗ −` twin, BrickYangBaxterTransport l. 82–100) with the mirrored
cells: `whiskerNatLeft_id_eq_tlWhisk` turns `whiskerNatLeft (𝟙 V) n` into `tlWhisk V n`; unfold `braidNatFstViaBreenR` (three cells joined by `≪⊗≫`)
and push `tlWhisk V` through (`tlWhisk_trans`, `tlWhisk_whiskerLeftIso_weak`, `tlWhisk_whiskerRightIso_weak`, `tlWhisk_symm`); the middle cell is
`tlWhisk_eq_tensorLeftIso₆₆ V (breenFramedIsoMirrorR Y₂ Y₁ X).symm`, the two outer cells are `tlWhisk_hexSVar₁` (BrickTransportHexS; as `hT`:
`tlWhisk V (hexSVar₁ Z Y X) = hexSVar₁TensorLeft X Y Z V ≪≫ tensorLeftComp₅ V …`, by definition of `hexSVar₁TensorLeft`); the six-letter
re-association is `tlWhisk_assoc₆_last` with `tlWhisk_coh_whiskerLeft_refl`, and `tensorLeftComp₆_eq` splits the six-letter tensorator into the
five-letter one and the tensorator of the outer letter; after `ext` the tensorators cancel pairwise (`Iso.hom_inv_id`, `whiskerLeft_hom_inv_assoc`,
`hom_inv_whiskerRight_assoc`) by `simp only`. The six letters of `breenFramedIsoMirrorR`'s source and target are `a ⊙ (X ⊗ b) ⊙ a• ⊙ (b ⊗ Y) ⊙ a ⊙ (Z ⊗ b)`
and `(b ⊗ Z) ⊙ a ⊙ (Y ⊗ b) ⊙ a• ⊙ (b ⊗ X) ⊙ a` (mirror Region6f1a): the letter that `tensorLeftComp₆_eq` splits off is the first resp. the last, as in
LA's proof read in the mirror. No axiom of the braiding is used (the binder is the class of `braidNatFstViaBreenR`'s lemma only for uniformity with LA's). -/
theorem whiskerNatLeft_braidNatFstViaBreenR_eq (X Y₁ Y₂ V : B) :
    whiskerNatLeft (𝟙 V) (braidNatFstViaBreenR Y₂ Y₁ X) =
      whiskerLeftIso (𝟙 V ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X)) (hexSVar₁TensorLeft X Y₂ Y₁ V) ≪⊗≫
      tensorLeftIso₆₆ V (breenFramedIsoMirrorR Y₂ Y₁ X).symm ≪⊗≫
      whiskerRightIso (hexSVar₁TensorLeft X Y₁ Y₂ V).symm (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y₂ Y₁)) := by
  have hT : ∀ X Y Z : B, tlWhisk V (hexSVar₁ Z Y X) = hexSVar₁TensorLeft X Y Z V ≪≫ tensorLeftComp₅ V (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y) := fun X Y Z => tlWhisk_hexSVar₁ X Y Z V
  rw [whiskerNatLeft_id_eq_tlWhisk]
  simp only [braidNatFstViaBreenR, bicategoricalIsoComp, tlWhisk_trans]
  rw [tlWhisk_eq_tensorLeftIso₆₆ V (breenFramedIsoMirrorR Y₂ Y₁ X).symm, tlWhisk_assoc₆_last, tlWhisk_coh_whiskerLeft_refl]
  simp only [tlWhisk_whiskerLeftIso_weak, tlWhisk_whiskerRightIso_weak, tlWhisk_symm, hT]
  rw [tensorLeftComp₆_eq V (braid Y₂ Y₁ ⊗ₘ 𝟙 X)]
  ext
  simp only [bicategoricalCoherence_whiskerLeft_refl_eq, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]

/-- **YB-Lᵐ.** The `− ⊗ V` twin: `whiskerNatRight (braidNatFstViaBreenR Y₂ Y₁ X) (𝟙 V)` is the opening `hexSVar₁TensorRight V X Y₂ Y₁`, the Yang–Baxter
`tensorRightIso₆₆ (breenFramedIsoMirrorR Y₂ Y₁ X).symm V`, the closing `(hexSVar₁TensorRight V X Y₁ Y₂)⁻¹`.

Source: the letterwise mirror of `whiskerNatLeft_braidNatSndViaBreen_eq V X Y₁ Y₂` (BrickYangBaxterTransport), at the same arguments.

**Proof (in words).** LA's proof of `whiskerNatRight_braidNatSndViaBreen_eq` (BrickYangBaxterTransport l. 61–78) with the mirrored cells, as for
`whiskerNatLeft_braidNatFstViaBreenR_eq`: `whiskerNatRight_id_eq_trWhisk`, `trWhisk_trans_weak`, `trWhisk_eq_tensorRightIso₆₆`, `trWhisk_assoc₆_last`,
`trWhisk_coh_whiskerLeft_refl`, `trWhisk_whiskerLeftIso_weak`, `trWhisk_whiskerRightIso_weak`, `trWhisk_symm_weak`, `trWhisk_hexSVar₁`
(BrickTransportHexS), `tensorRightComp₆_eq`; `ext`; `simp only` with the pairwise cancellations. -/
theorem whiskerNatRight_braidNatFstViaBreenR_eq (V X Y₁ Y₂ : B) :
    whiskerNatRight (braidNatFstViaBreenR Y₂ Y₁ X) (𝟙 V) =
      whiskerLeftIso ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) (hexSVar₁TensorRight V X Y₂ Y₁) ≪⊗≫
      tensorRightIso₆₆ (breenFramedIsoMirrorR Y₂ Y₁ X).symm V ≪⊗≫
      whiskerRightIso (hexSVar₁TensorRight V X Y₁ Y₂).symm ((𝟙 X ⊗ₘ braid Y₂ Y₁) ⊗ₘ 𝟙 V) := by
  have hT : ∀ X Y Z : B, trWhisk (hexSVar₁ Z Y X) V = hexSVar₁TensorRight V X Y Z ≪≫ tensorRightComp₅ (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y) V := fun X Y Z => trWhisk_hexSVar₁ V X Y Z
  rw [whiskerNatRight_id_eq_trWhisk]
  simp only [braidNatFstViaBreenR, bicategoricalIsoComp, trWhisk_trans_weak]
  rw [trWhisk_eq_tensorRightIso₆₆ (breenFramedIsoMirrorR Y₂ Y₁ X).symm V, trWhisk_assoc₆_last, trWhisk_coh_whiskerLeft_refl]
  simp only [trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak, trWhisk_symm_weak, hT]
  rw [tensorRightComp₆_eq (braid Y₂ Y₁ ⊗ₘ 𝟙 X)]
  ext
  simp only [bicategoricalCoherence_whiskerLeft_refl_eq, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]

end BraidedMonoidalBicategory
end Cattrace
