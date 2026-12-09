import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a

/-!
# The Yang–Baxter cell of the mirror kit opened into its cells, and transported along `V ⊗ −` and `− ⊗ V` (N-c of (u6), part a)

Generic bricks (G3 hand UE3 for G1, 2026-12-02; sub-node N-c `blockBraidSlideSndOpen_eq_path` of
`lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; public, cited by the head-form rules of part c and by the mirror hands).

`breenFramedIsoMirrorR X Y Z` (mirror Region6f1a) is by definition the second-slot slide `braidNat (𝟙 X) (braid Y Z)` between the two
variations `hexRVarFirst X Z Y`, `hexRVarLast X Y Z` of the hexagon `R`; a variation is the hexagon behind an inserted counit pair, resp. in
front of an inserted unit pair, of the associator equivalence. So on the six letters
`a_{X,Y,Z} · (X ⊗ b_{Y,Z}) · a•_{X,Z,Y} · (b_{X,Z} ⊗ Y) · a_{Z,X,Y} · (Z ⊗ b_{X,Y})` the cell is five cells:
`(hexR X Z Y)⁻¹` on the last three letters, the counit `ε_{X,Z,Y}`, the slide, the unit `η_{Y,Z,X}`, `hexR X Y Z` on the first three letters.

* `blockBraidSlideSnd_breenFramedIsoMirrorR_eq_cells` — that equation (definitions unfolded, one coherence computation);
* `blockBraidSlideSnd_tensorLeft_breenFramedIsoMirrorR`, `blockBraidSlideSnd_tensorRight_breenFramedIsoMirrorR` — the same after the
  letterwise transport along `V ⊗ −`, `− ⊗ V`: `tensorLeftIso₆₆ V (breenFramedIsoMirrorR X Y Z)` is `(tensorLeftIso₃₃ V (hexR X Z Y))⁻¹`,
  `whiskerLeftEquivCounit V ε`, `whiskerNatLeft (𝟙 V) (braidNat (𝟙 X) (braid Y Z))`, `whiskerLeftEquivUnit V η`, `tensorLeftIso₃₃ V (hexR X Y Z)`
  on the transported letters, and the right twin. No theorem of the library related the transported cell to the transported slide.
* `blockBraidSlideSnd_fstL_three`, `blockBraidSlideSnd_fstL_nat`, `blockBraidSlideSnd_fstR_three`, `blockBraidSlideSnd_fstR_nat` — the two
  atoms the transports `fstL` / `fstR` (BrickTransportR4, R3) lacked: a three-letter cell goes to `tensorLeftIso₃₃` / `tensorRightIso₃₃`, a
  naturality square to `whiskerNatLeft (𝟙 V) ·` / `whiskerNatRight · (𝟙 V)`.

Source: the agents' statements; the transport is the pseudofunctoriality of `⊗` in one variable (BrickTransportR1–R4). Neither Breen's axiom
nor the syllepsis is used. Names: 0 hits in `lean/Cattrace` (2026-12-02).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- A three-letter cell transports along `V ⊗ −` to `tensorLeftIso₃₃` (the three-letter twin of `fstL_six`, BrickTransportR4). -/
theorem blockBraidSlideSnd_fstL_three (V : B) {Y₀ Y₁ Y₂ Y₃ Z₁ Z₂ : B} {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂}
    {t₃ : Z₂ ⟶ Y₃} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) : fstL V e = tensorLeftIso₃₃ V e := by
  dsimp only [fstL, sisoL_comp, sisoL_letter, sobjL_comp, sobjL_letter]
  ext
  simp [fstlOf, sigCompL, tensorLeftIso₃₃, tensorLeftComp₃]

/-- A naturality square transports along `V ⊗ −` to `whiskerNatLeft (𝟙 V) ·` (`whiskerNatLeft_id_eq_tlWhisk`, BrickTransportR1). -/
theorem blockBraidSlideSnd_fstL_nat (V : B) {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    fstL V n = whiskerNatLeft (𝟙 V) n := by
  dsimp only [fstL, sisoL_comp, sisoL_letter, sobjL_comp, sobjL_letter]
  rw [sigCompL_refl_refl, sigCompL_refl_refl, whiskerNatLeft_id_eq_tlWhisk]
  rfl

/-- A three-letter cell transports along `− ⊗ V` to `tensorRightIso₃₃` (the three-letter twin of `fstR_six`, BrickTransportR3). -/
theorem blockBraidSlideSnd_fstR_three (V : B) {Y₀ Y₁ Y₂ Y₃ Z₁ Z₂ : B} {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂}
    {t₃ : Z₂ ⟶ Y₃} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) : fstR V e = tensorRightIso₃₃ e V := by
  dsimp only [fstR, siso_comp, siso_letter, sobj_comp, sobj_letter]
  ext
  simp [fstOf, sigComp, tensorRightIso₃₃, tensorRightComp₃]

/-- A naturality square transports along `− ⊗ V` to `whiskerNatRight · (𝟙 V)` (`whiskerNatRight_id_eq_trWhisk`, BrickTransportR1). -/
theorem blockBraidSlideSnd_fstR_nat (V : B) {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    fstR V n = whiskerNatRight n (𝟙 V) := by
  dsimp only [fstR, siso_comp, siso_letter, sobj_comp, sobj_letter]
  rw [sigComp_refl_refl, sigComp_refl_refl, whiskerNatRight_id_eq_trWhisk]
  rfl

/-- **The mirror kit's Yang–Baxter cell, opened.** `breenFramedIsoMirrorR X Y Z` is `(hexR X Z Y)⁻¹` on the last three letters, the counit
`ε_{X,Z,Y}` of `a ⊣ a•`, the second-slot slide `braidNat (𝟙 X) (braid Y Z)` between two `a`, the unit `η_{Y,Z,X}`, `hexR X Y Z` on the first
three letters. Proof: the definitions `breenFramedIsoMirrorR`, `hexRVarFirst`, `hexRVarLast`, `varSrcFirst`, `varSrcLast` unfolded; the two
sides differ by associators and unitors only (one coherence computation). -/
theorem blockBraidSlideSnd_breenFramedIsoMirrorR_eq_cells (X Y Z : B) :
    breenFramedIsoMirrorR X Y Z =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) (hexR X Z Y).symm ≪⊗≫
        whiskerLeftIso (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) (whiskerRightIso (assocCounit X Z Y) (braid X (Z ⊗ Y) ≫ assoc Z Y X)) ≪⊗≫
        whiskerLeftIso (assoc X Y Z) (whiskerRightIso (braidNat (𝟙 X) (braid Y Z)) (assoc Z Y X)) ≪⊗≫
        whiskerLeftIso (assoc X Y Z ≫ braid X (Y ⊗ Z)) (whiskerRightIso (assocUnit Y Z X) ((braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X)) ≪⊗≫
        whiskerRightIso (hexR X Y Z) (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ≪⊗≫
        Iso.refl _ :
        assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≅
          (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) := by
  unfold breenFramedIsoMirrorR hexRVarFirst hexRVarLast
  ext
  simp only [varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp]
  bicategory

/-- **(B-left).** The mirror kit's Yang–Baxter cell transported along `V ⊗ −`, opened: the transported inverse hexagon at `(X, Z, Y)`, the
transported counit, the transported slide `whiskerNatLeft (𝟙 V) (braidNat (𝟙 X) (braid Y Z))`, the transported unit, the transported hexagon
at `(X, Y, Z)`. Proof: `blockBraidSlideSnd_breenFramedIsoMirrorR_eq_cells` under the letterwise transport `fstL V` (BrickTransportR4:
functorial in composition, whiskerings, associators, unitors), each cell by its atom lemma (`fstL_six`, `blockBraidSlideSnd_fstL_three`,
`blockBraidSlideSnd_fstL_nat`, `fstL_counit`, `fstL_unit`). -/
theorem blockBraidSlideSnd_tensorLeft_breenFramedIsoMirrorR (V X Y Z : B) :
    tensorLeftIso₆₆ V (breenFramedIsoMirrorR X Y Z) =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assoc X Y Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y)) (tensorLeftIso₃₃ V (hexR X Z Y)).symm ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assoc X Y Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) (whiskerRightIso (whiskerLeftEquivCounit V (assocCounit X Z Y)) ((𝟙 V ⊗ₘ braid X (Z ⊗ Y)) ≫ (𝟙 V ⊗ₘ assoc Z Y X))) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assoc X Y Z)) (whiskerRightIso (whiskerNatLeft (𝟙 V) (braidNat (𝟙 X) (braid Y Z))) ((𝟙 V ⊗ₘ assoc Z Y X))) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assoc X Y Z) ≫ (𝟙 V ⊗ₘ braid X (Y ⊗ Z))) (whiskerRightIso (whiskerLeftEquivUnit V (assocUnit Y Z X)) ((𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X))) ≪⊗≫
        whiskerRightIso (tensorLeftIso₃₃ V (hexR X Y Z)) ((𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X)) ≪⊗≫
        Iso.refl _ :
        (𝟙 V ⊗ₘ assoc X Y Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≅
          (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X)) := by
  have h := congrArg (fun e => (fstL V e).hom) (blockBraidSlideSnd_breenFramedIsoMirrorR_eq_cells X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, fstL_trans, fstL_symm, fstL_refl, fstL_whiskerLeft, fstL_whiskerRight, fstL_associator, fstL_leftUnitor, sobjL_comp, sobjL_letter, sobjL_id] at h
  simp only [fstL_six, blockBraidSlideSnd_fstL_three, blockBraidSlideSnd_fstL_nat, fstL_counit, fstL_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

/-- **(B-right).** The `− ⊗ V` twin of `blockBraidSlideSnd_tensorLeft_breenFramedIsoMirrorR`: the transported slide is
`whiskerNatRight (braidNat (𝟙 X) (braid Y Z)) (𝟙 V)`. Proof: the same under `fstR V` (BrickTransportR3). -/
theorem blockBraidSlideSnd_tensorRight_breenFramedIsoMirrorR (X Y Z V : B) :
    tensorRightIso₆₆ (breenFramedIsoMirrorR X Y Z) V =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V)) (tensorRightIso₃₃ (hexR X Z Y) V).symm ≪⊗≫
        whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Z Y) V) ((braid X (Z ⊗ Y) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 X) (braid Y Z)) (𝟙 V)) ((assoc Z Y X ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 V) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit Y Z X) V) (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerRightIso (tensorRightIso₃₃ (hexR X Y Z) V) ((assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V)) ≪⊗≫
        Iso.refl _ :
        (assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≅
          ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫ (assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (blockBraidSlideSnd_breenFramedIsoMirrorR_eq_cells X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft, fstR_whiskerRight, fstR_associator, fstR_leftUnitor, sobj_comp, sobj_letter, sobj_id] at h
  simp only [fstR_six, blockBraidSlideSnd_fstR_three, blockBraidSlideSnd_fstR_nat, fstR_counit, fstR_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

end BraidedMonoidalBicategory

end Cattrace
