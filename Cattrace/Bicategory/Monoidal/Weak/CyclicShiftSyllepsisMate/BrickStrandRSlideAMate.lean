import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevOtherHandMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# The slide cell of type A of a right strand is the vertical mate of its slide cell of type A′

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of KT (G3, on loan to G1)'s `BrickStrandSlideAiMate` (md5 5b2b47b1): `strandRSlideAssoc_eq_vmate X P Q T`: the eleven cells of `strandRSlideAssoc X P Q T` (the strand passes `a_{T,Q,P}`) are the fourteen cells of
`strandRSlideAssocInv X P Q T` inverted between the unit of `X ⊗ a• ⊣ X ⊗ a` and the counit of `a• ⊗ X ⊣ a ⊗ X` — a frame identity on the open
words, the seven squares mated one by one as in KT's proof (the four generic zigzag lemmas (Z1)–(Z4) are bare-bicategory and private in both
modules). Three places are not the letterwise transcription: the last square cites the other hand of `π`, the new generic brick
`pentRev_symm_eq_fullMate_mirror` (ThreeBlockCells/PentRevOtherHandMirror) with one rewrite `whiskerRightEquivUnit_symm_eq` in front of the
coherence step (the unit of `pentVar₂Mirror` is written as an inverted counit); the triangle lemmas get their unit and counit explicitly.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`; private `strandSlideAi_… ↦ strandRSlideA_…`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
/-! ### Generic: the vertical mate of a square built from a variation with a unit or a counit (zigzags) -/

/-- The letterwise mirror of `vmate_varTgtFirst_unit_symm` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem vmate_varTgtFirst_unit_symm {C : Type u} [Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (η : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P') (hT : e' ◁ η.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {y : S ⟶ R} {y' : R ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (θ : s ≅ e' ≫ t ≫ y) :
    vmate ε ηy (varTgtFirst η.symm θ) = varSrcLast ηy (α_ e' t y ≪≫ θ.symm) := by
  ext
  simp only [vmate_hom, varTgtFirst, varSrcLast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ ηy.hom ⊗≫ (e' ◁ (η.hom ▷ (t ≫ y))) ▷ y' ⊗≫
        ((e' ≫ e) ◁ θ.inv ≫ ε.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ ηy.hom ⊗≫ (e' ◁ (η.hom ▷ (t ≫ y))) ▷ y' ⊗≫
          (ε.hom ▷ (e' ≫ t ≫ y) ≫ 𝟙 P' ◁ θ.inv) ▷ y' ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ ηy.hom ⊗≫ ((e' ◁ η.hom ⊗≫ ε.hom ▷ e') ▷ (t ≫ y)) ▷ y' ⊗≫
          θ.inv ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- The letterwise mirror of `vmate_varSrcLast_counit_symm` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem vmate_varSrcLast_counit_symm {C : Type u} [Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 R)
    (hT : y' ◁ ηy.hom ⊗≫ εy.hom ▷ y' = (ρ_ y').hom ≫ (λ_ y').inv) {s : P' ⟶ R} {t : P ⟶ S} (θ : t ≅ e ≫ s ≫ y') :
    vmate ε ηy (varSrcLast εy.symm (α_ e s y' ≪≫ θ.symm)) =
      varTgtFirst ε θ := by
  ext
  simp only [vmate_hom, varTgtFirst, varSrcLast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ e' ◁ (t ◁ ηy.hom ≫ θ.hom ▷ (y ≫ y')) ⊗≫
        (e' ≫ e ≫ s) ◁ (εy.hom ▷ y') ⊗≫ ε.hom ▷ (s ≫ y') ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ e' ◁ (θ.hom ▷ 𝟙 S ≫ (e ≫ s ≫ y') ◁ ηy.hom) ⊗≫
          (e' ≫ e ≫ s) ◁ (εy.hom ▷ y') ⊗≫ ε.hom ▷ (s ≫ y') ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ e' ◁ θ.hom ⊗≫ (e' ≫ e ≫ s) ◁ (y' ◁ ηy.hom ⊗≫
          εy.hom ▷ y') ⊗≫ ε.hom ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- The letterwise mirror of `varTgtFirst_varTgtFirst_symm` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem varTgtFirst_varTgtFirst_symm {C : Type u} [Bicategory.{w, v} C] {P P' W : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (η : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P') (hT : e' ◁ η.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {t : P ⟶ W} {G' : P' ⟶ W} (θ : e' ≫ t ≅ G') :
    varTgtFirst ε (varTgtFirst η.symm θ.symm).symm =
      θ := by
  ext
  simp only [varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ e' ◁ (η.hom ▷ t) ⊗≫ ((e' ≫ e) ◁ θ.hom ≫ ε.hom ▷ G') ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ e' ◁ (η.hom ▷ t) ⊗≫ (ε.hom ▷ (e' ≫ t) ≫ 𝟙 P' ◁ θ.hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ◁ η.hom ⊗≫ ε.hom ▷ e') ▷ t ⊗≫ θ.hom ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- The letterwise mirror of `vmate_varSrcLast_varTgtFirst_symm` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem vmate_varSrcLast_varTgtFirst_symm {C : Type u} [Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (η : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P') (hTe : e' ◁ η.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {y : S ⟶ R} {y' : R ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 R)
    (hTy : y' ◁ ηy.hom ⊗≫ εy.hom ▷ y' = (ρ_ y').hom ≫ (λ_ y').inv) {s : P' ⟶ R} {t : P ⟶ S} (θ : e' ≫ t ≅ s ≫ y') :
    vmate ε ηy (varSrcLast εy.symm (α_ e s y' ≪≫ varTgtFirst η.symm θ.symm)) =
      θ :=
  (vmate_varSrcLast_counit_symm ε ηy εy hTy (varTgtFirst η.symm θ.symm).symm).trans (varTgtFirst_varTgtFirst_symm η ε hTe θ)

/-! ### The seven squares and their mates -/

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The letterwise mirror of `strandSlideAi_head_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_head_vmate (X P Q T : B) :
    vmate (whiskerRightEquivCounit ((assocUnit T Q P).symm) X) ((assocCounit T Q (P ⊗ X)).symm) (varSrcLast (assocUnit T Q (P ⊗ X)) (α_ (assocInv T Q P ⊗ₘ 𝟙 X) (assoc (T ⊗ Q) P X) (assoc T Q (P ⊗ X)) ≪≫ varTgtFirst (whiskerRightEquivUnit ((assocCounit T Q P).symm) X).symm (pentagonator T Q P X).symm)) =
      pentagonator T Q P X :=
  vmate_varSrcLast_varTgtFirst_symm (whiskerRightEquivUnit ((assocCounit T Q P).symm) X) (whiskerRightEquivCounit ((assocUnit T Q P).symm) X) (right_triangle_comp_of_explicit _ _ (whiskerLeftEquiv_assocUnit_assocCounit_right_mirror X P Q T)) ((assocCounit T Q (P ⊗ X)).symm) ((assocUnit T Q (P ⊗ X)).symm) (right_triangle_comp_of_explicit ((assocCounit T Q (P ⊗ X)).symm) ((assocUnit T Q (P ⊗ X)).symm) (assocUnit_assocCounit_right_mirror (P ⊗ X) Q T)) (pentagonator T Q P X)

/-- The letterwise mirror of `strandSlideAi_crossP_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_crossP_vmate (X P Q T : B) :
    vmate ((assocUnit T Q (P ⊗ X)).symm) ((assocCounit T Q (X ⊗ P)).symm) (whiskerLeftIso (assocInv T Q (P ⊗ X)) (tensorIdLeft T Q (braid P X)).symm ≪≫ (assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).symm) =
      (assocNat (𝟙 T) (𝟙 Q) (braid P X)).symm ≪≫ whiskerRightIso (tensorIdLeft T Q (braid P X)) (assoc T Q (X ⊗ P)) := by
  rw [vmate_whiskerLeftIso_trans, ← assocInvNat_symm_eq_vmate_weak_mirror, Iso.symm_symm_eq]

/-- The letterwise mirror of `strandSlideAi_pentVar₂_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_pentVar₂_vmate (X P Q T : B) :
    vmate ((assocUnit T Q (X ⊗ P)).symm) ((assocCounit T (Q ⊗ X) P).symm) (varTgtFirst (assocCounit T Q (X ⊗ P)) (pentVar₂Mirror T Q X P)) =
      varSrcLast ((assocCounit T (Q ⊗ X) P).symm) (α_ (assoc T Q (X ⊗ P)) (𝟙 T ⊗ₘ assocInv Q X P) (assocInv T (Q ⊗ X) P) ≪≫ (pentVar₂Mirror T Q X P).symm) :=
  vmate_varTgtFirst_unit_symm ((assocCounit T Q (X ⊗ P)).symm) ((assocUnit T Q (X ⊗ P)).symm) (right_triangle_comp_of_explicit ((assocCounit T Q (X ⊗ P)).symm) ((assocUnit T Q (X ⊗ P)).symm) (assocUnit_assocCounit_right_mirror (X ⊗ P) Q T)) ((assocCounit T (Q ⊗ X) P).symm) (pentVar₂Mirror T Q X P)

/-- The letterwise mirror of `strandSlideAi_pentVar₁_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_pentVar₁_vmate (X P Q T : B) :
    vmate ((assocUnit T (X ⊗ Q) P).symm) ((assocCounit (T ⊗ X) Q P).symm) (varSrcLast (assocUnit (T ⊗ X) Q P) (α_ (assocInv T (X ⊗ Q) P) (assocInv T X Q ⊗ₘ 𝟙 P) (assoc (T ⊗ X) Q P) ≪≫ (pentVar₁Mirror T X Q P).symm)) =
      varTgtFirst ((assocUnit T (X ⊗ Q) P).symm) (pentVar₁Mirror T X Q P) :=
  vmate_varSrcLast_counit_symm ((assocUnit T (X ⊗ Q) P).symm) ((assocCounit (T ⊗ X) Q P).symm) ((assocUnit (T ⊗ X) Q P).symm) (right_triangle_comp_of_explicit ((assocCounit (T ⊗ X) Q P).symm) ((assocUnit (T ⊗ X) Q P).symm) (assocUnit_assocCounit_right_mirror P Q (T ⊗ X))) (pentVar₁Mirror T X Q P)

/-- The letterwise mirror of `strandSlideAi_crossT_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_crossT_vmate (X P Q T : B) :
    vmate ((assocUnit (T ⊗ X) Q P).symm) ((assocCounit (X ⊗ T) Q P).symm) ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).symm ≪≫ whiskerRightIso (tensorIdRight (braid T X) Q P) (assocInv (X ⊗ T) Q P)) =
      whiskerLeftIso (assoc (T ⊗ X) Q P) (tensorIdRight (braid T X) Q P).symm ≪≫ (assocNat (braid T X) (𝟙 Q) (𝟙 P)).symm := by
  rw [vmate_trans_whiskerRightIso, ← assocInvNat_symm_eq_vmate_weak_mirror]

/-- The letterwise mirror of `strandSlideAi_tail_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_tail_vmate (X P Q T : B) :
    vmate ((assocUnit (X ⊗ T) Q P).symm) (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((α_ (assocInv (X ⊗ T) Q P) (assoc X T Q ⊗ₘ 𝟙 P) (assoc X (T ⊗ Q) P)).symm ≪≫ varTgtLast ((assocCounit X (T ⊗ Q) P).symm) (pentVar₂Mirror X T Q P ≪≫ (α_ (assoc X T (Q ⊗ P)) (𝟙 X ⊗ₘ assocInv T Q P) (assocInv X (T ⊗ Q) P)).symm)) =
      (pentagonator X T Q P).symm ≪≫ (α_ (assoc X T Q ⊗ₘ 𝟙 P) (assoc X (T ⊗ Q) P) (𝟙 X ⊗ₘ assoc T Q P)).symm := by
  rw [pentRev_symm_eq_fullMate_mirror, MonoidalBicategory.whiskerRightEquivUnit_symm_eq]
  ext
  simp only [vmate_hom, fullMate, pentVar₂Mirror, varTgtLast, varSrcFirst, compUnit₂, compCounit₂, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- The letterwise mirror of `strandSlideAi_blocks_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideA_blocks_vmate (X P Q T : B) :
    vmate (whiskerRightEquivCounit ((assocUnit T Q P).symm) X) (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) (compNat (varSrcLast (assocUnit T Q (P ⊗ X)) (α_ (assocInv T Q P ⊗ₘ 𝟙 X) (assoc (T ⊗ Q) P X) (assoc T Q (P ⊗ X)) ≪≫ varTgtFirst (whiskerRightEquivUnit ((assocCounit T Q P).symm) X).symm (pentagonator T Q P X).symm)) (compNat (whiskerLeftIso (assocInv T Q (P ⊗ X)) (tensorIdLeft T Q (braid P X)).symm ≪≫ (assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).symm) (compNat (varTgtFirst (assocCounit T Q (X ⊗ P)) (pentVar₂Mirror T Q X P)) (compNat ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).symm) (compNat (varSrcLast (assocUnit (T ⊗ X) Q P) (α_ (assocInv T (X ⊗ Q) P) (assocInv T X Q ⊗ₘ 𝟙 P) (assoc (T ⊗ X) Q P) ≪≫ (pentVar₁Mirror T X Q P).symm)) (compNat ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).symm ≪≫ whiskerRightIso (tensorIdRight (braid T X) Q P) (assocInv (X ⊗ T) Q P)) ((α_ (assocInv (X ⊗ T) Q P) (assoc X T Q ⊗ₘ 𝟙 P) (assoc X (T ⊗ Q) P)).symm ≪≫ varTgtLast ((assocCounit X (T ⊗ Q) P).symm) (pentVar₂Mirror X T Q P ≪≫ (α_ (assoc X T (Q ⊗ P)) (𝟙 X ⊗ₘ assocInv T Q P) (assocInv X (T ⊗ Q) P)).symm)))))))) =
      compNat (pentagonator T Q P X) (compNat ((assocNat (𝟙 T) (𝟙 Q) (braid P X)).symm ≪≫ whiskerRightIso (tensorIdLeft T Q (braid P X)) (assoc T Q (X ⊗ P))) (compNat (varSrcLast ((assocCounit T (Q ⊗ X) P).symm) (α_ (assoc T Q (X ⊗ P)) (𝟙 T ⊗ₘ assocInv Q X P) (assocInv T (Q ⊗ X) P) ≪≫ (pentVar₂Mirror T Q X P).symm)) (compNat ((assocNat (𝟙 T) (braid Q X) (𝟙 P)).symm) (compNat (varTgtFirst ((assocUnit T (X ⊗ Q) P).symm) (pentVar₁Mirror T X Q P)) (compNat (whiskerLeftIso (assoc (T ⊗ X) Q P) (tensorIdRight (braid T X) Q P).symm ≪≫ (assocNat (braid T X) (𝟙 Q) (𝟙 P)).symm) ((pentagonator X T Q P).symm ≪≫ (α_ (assoc X T Q ⊗ₘ 𝟙 P) (assoc X (T ⊗ Q) P) (𝟙 X ⊗ₘ assoc T Q P)).symm)))))) := by
  rw [vmate_compNat _ (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((assocCounit T Q (P ⊗ X)).symm) ((assocUnit T Q (P ⊗ X)).symm) (left_triangle_comp_of_explicit ((assocCounit T Q (P ⊗ X)).symm) ((assocUnit T Q (P ⊗ X)).symm) (assocUnit_assocCounit_left_mirror (P ⊗ X) Q T)), vmate_compNat _ (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((assocCounit T Q (X ⊗ P)).symm) ((assocUnit T Q (X ⊗ P)).symm) (left_triangle_comp_of_explicit ((assocCounit T Q (X ⊗ P)).symm) ((assocUnit T Q (X ⊗ P)).symm) (assocUnit_assocCounit_left_mirror (X ⊗ P) Q T)), vmate_compNat _ (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((assocCounit T (Q ⊗ X) P).symm) ((assocUnit T (Q ⊗ X) P).symm) (left_triangle_comp_of_explicit ((assocCounit T (Q ⊗ X) P).symm) ((assocUnit T (Q ⊗ X) P).symm) (assocUnit_assocCounit_left_mirror P (Q ⊗ X) T)), vmate_compNat _ (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((assocCounit T (X ⊗ Q) P).symm) ((assocUnit T (X ⊗ Q) P).symm) (left_triangle_comp_of_explicit ((assocCounit T (X ⊗ Q) P).symm) ((assocUnit T (X ⊗ Q) P).symm) (assocUnit_assocCounit_left_mirror P (X ⊗ Q) T)), vmate_compNat _ (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((assocCounit (T ⊗ X) Q P).symm) ((assocUnit (T ⊗ X) Q P).symm) (left_triangle_comp_of_explicit ((assocCounit (T ⊗ X) Q P).symm) ((assocUnit (T ⊗ X) Q P).symm) (assocUnit_assocCounit_left_mirror P Q (T ⊗ X))), vmate_compNat _ (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) ((assocCounit (X ⊗ T) Q P).symm) ((assocUnit (X ⊗ T) Q P).symm) (left_triangle_comp_of_explicit ((assocCounit (X ⊗ T) Q P).symm) ((assocUnit (X ⊗ T) Q P).symm) (assocUnit_assocCounit_left_mirror P Q (X ⊗ T))), strandRSlideA_head_vmate, strandRSlideA_crossP_vmate, strandRSlideA_pentVar₂_vmate, ← assocInvNat_symm_eq_vmate_weak_mirror (𝟙 P) (braid Q X) (𝟙 T), strandRSlideA_pentVar₁_vmate, strandRSlideA_crossT_vmate, strandRSlideA_tail_vmate]

/-! ### The two pastings and the mate identity -/

/-- The letterwise mirror of `strandSlideAssoc_eq_compNat` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideAssocInv_eq_compNat (X P Q T : B) :
    (strandRSlideAssocInv X P Q T ≪⊗≫ Iso.refl _ : (assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) =
      whiskerLeftIso (assocInv T Q P ⊗ₘ 𝟙 X) (⊗𝟙 : assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅
      assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ (assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ≪≫ compNat (varSrcLast (assocUnit T Q (P ⊗ X)) (α_ (assocInv T Q P ⊗ₘ 𝟙 X) (assoc (T ⊗ Q) P X) (assoc T Q (P ⊗ X)) ≪≫ varTgtFirst (whiskerRightEquivUnit ((assocCounit T Q P).symm) X).symm (pentagonator T Q P X).symm)) (compNat (whiskerLeftIso (assocInv T Q (P ⊗ X)) (tensorIdLeft T Q (braid P X)).symm ≪≫ (assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).symm) (compNat (varTgtFirst (assocCounit T Q (X ⊗ P)) (pentVar₂Mirror T Q X P)) (compNat ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).symm) (compNat (varSrcLast (assocUnit (T ⊗ X) Q P) (α_ (assocInv T (X ⊗ Q) P) (assocInv T X Q ⊗ₘ 𝟙 P) (assoc (T ⊗ X) Q P) ≪≫ (pentVar₁Mirror T X Q P).symm)) (compNat ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).symm ≪≫ whiskerRightIso (tensorIdRight (braid T X) Q P) (assocInv (X ⊗ T) Q P)) ((α_ (assocInv (X ⊗ T) Q P) (assoc X T Q ⊗ₘ 𝟙 P) (assoc X (T ⊗ Q) P)).symm ≪≫ varTgtLast ((assocCounit X (T ⊗ Q) P).symm) (pentVar₂Mirror X T Q P ≪≫ (α_ (assoc X T (Q ⊗ P)) (𝟙 X ⊗ₘ assocInv T Q P) (assocInv X (T ⊗ Q) P)).symm))))))) ≪≫ whiskerRightIso (⊗𝟙 : (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) (𝟙 X ⊗ₘ assocInv T Q P) := by
  ext
  simp only [strandRSlideAssocInv, compNat, varSrcLast, varTgtFirst, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `strandSlideAssocInv_eq_compNat` (BrickStrandSlideAiMate), at the same arguments. -/
private theorem strandRSlideAssoc_eq_compNat (X P Q T : B) :
    strandRSlideAssoc X P Q T = Iso.refl _ ≪⊗≫ ((whiskerLeftIso (assoc T Q P ⊗ₘ 𝟙 X) (⊗𝟙 : (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≅ assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)).symm ≪≫ compNat (pentagonator T Q P X) (compNat ((assocNat (𝟙 T) (𝟙 Q) (braid P X)).symm ≪≫ whiskerRightIso (tensorIdLeft T Q (braid P X)) (assoc T Q (X ⊗ P))) (compNat (varSrcLast ((assocCounit T (Q ⊗ X) P).symm) (α_ (assoc T Q (X ⊗ P)) (𝟙 T ⊗ₘ assocInv Q X P) (assocInv T (Q ⊗ X) P) ≪≫ (pentVar₂Mirror T Q X P).symm)) (compNat ((assocNat (𝟙 T) (braid Q X) (𝟙 P)).symm) (compNat (varTgtFirst ((assocUnit T (X ⊗ Q) P).symm) (pentVar₁Mirror T X Q P)) (compNat (whiskerLeftIso (assoc (T ⊗ X) Q P) (tensorIdRight (braid T X) Q P).symm ≪≫ (assocNat (braid T X) (𝟙 Q) (𝟙 P)).symm) ((pentagonator X T Q P).symm ≪≫ (α_ (assoc X T Q ⊗ₘ 𝟙 P) (assoc X (T ⊗ Q) P) (𝟙 X ⊗ₘ assoc T Q P)).symm))))))) ≪≫ whiskerRightIso (⊗𝟙 : assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ (assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P).symm (𝟙 X ⊗ₘ assoc T Q P)) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [strandRSlideAssoc, compNat, varSrcLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `strandSlideAssocInv_eq_vmate` (BrickStrandSlideAiMate), at the same arguments. -/
theorem strandRSlideAssoc_eq_vmate (X P Q T : B) :
    strandRSlideAssoc X P Q T = Iso.refl _ ≪⊗≫ vmate (whiskerRightEquivCounit ((assocUnit T Q P).symm) X) (whiskerLeftEquivUnit X ((assocCounit T Q P).symm)) (strandRSlideAssocInv X P Q T ≪⊗≫
      Iso.refl _ : (assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ≪⊗≫
      Iso.refl _ := by
  rw [strandRSlideAssocInv_eq_compNat, vmate_whiskerLeftIso_trans, vmate_trans_whiskerRightIso, strandRSlideA_blocks_vmate]
  exact strandRSlideAssoc_eq_compNat X P Q T

end BraidedMonoidalBicategory
end Cattrace

