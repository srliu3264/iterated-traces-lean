import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenCells
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBOpenCells

/-!
# Tools for the slot-pass squares by cast conjugation (RESIDUES, SCOPE_CONJ.md §5: `rcL_conjG1sB`)

Generic lemmas over a symmetric monoidal bicategory read quasistrictly: the whisker merges (strict), the depth wrapper `tlWhisk x` pushed
through whiskers (tensorators are casts), `tlComp₂₂` against `tlWhisk`, the pass bricks `sinkBottomPast`, `srcBottomPast`, `slotPast` as
cast-conjugates of their interchanger atom (`NecklaceSigma.Erase`: `CastConj`), the composite slot's interchanger split in inverse form, the
unit 1-cell cancellations for `simp`, the glue of conjugates across a seam cast (the composite interchanger's inverse split is G1's landed `rcLg1c_castConj_sigma_left_inv`, ConjPentLnACasts), and `xlc_wl_sq4R` (a square whose opened side is a four-chain,
under one more left whisker).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section


/-- `𝟙 x ⊗ −` on a cell whiskered on both sides: the whiskers come out (tensorators are casts). -/
theorem rcL_castConj_tlWhisk_whisker (x : B) {Y Z Z' W : B} (u : Y ⟶ Z) {a a' : Z ⟶ Z'} (e : a ≅ a') (v : Z' ⟶ W) :
    CastConj ((𝟙 x ⊗ₘ u) ◁ ((tlWhisk x e).hom ▷ (𝟙 x ⊗ₘ v))) (tlWhisk x (whiskerLeftIso u (whiskerRightIso e v))).hom := by
  rw [tlWhisk_whiskerLeftIso, tlWhisk_whiskerRightIso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  refine CastConj.comp_left (isCast_tensorLeftComp x _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (isCast_tensorLeftComp x _ _).inv) ?_
  refine CastConj.comp_right ?_ (IsCast.comp (IsCast.whiskerLeft _ (isCast_tensorLeftComp x _ _)) (isCast_tensorLeftComp x _ _))
  exact CastConj.refl _

/-- the same for the inverse cell. -/
theorem rcL_castConj_tlWhisk_whisker_inv (x : B) {Y Z Z' W : B} (u : Y ⟶ Z) {a a' : Z ⟶ Z'} (e : a ≅ a') (v : Z' ⟶ W) :
    CastConj ((𝟙 x ⊗ₘ u) ◁ ((tlWhisk x e).inv ▷ (𝟙 x ⊗ₘ v))) (tlWhisk x (whiskerLeftIso u (whiskerRightIso e v))).inv := by
  have h := (rcL_castConj_tlWhisk_whisker x u e v).inv (W := whiskerLeftIso (𝟙 x ⊗ₘ u) (whiskerRightIso (tlWhisk x e) (𝟙 x ⊗ₘ v)))
    (e := tlWhisk x (whiskerLeftIso u (whiskerRightIso e v)))
  simpa only [whiskerLeftIso_inv, whiskerRightIso_inv] using h

/-- the depth wrapper of the engine against the plain `𝟙 x ⊗ −` (the `key` of `tlComp₂₂_congr`). -/
theorem rcL_castConj_tlWhisk_tlComp₂₂ (x : B) {Y Z Z' W Z₁ Z₁' : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    {c : Y ⟶ Z₁} {d : Z₁ ⟶ W} {c' : Y ⟶ Z₁'} {d' : Z₁' ⟶ W} {σ : a ≫ b ≅ a' ≫ b'} {e : c ≫ d ≅ c' ≫ d'} (h : CastConj σ.hom e.hom) :
    CastConj (tlWhisk x σ).hom (tlComp₂₂ x e).hom := by
  refine CastConj.of_eq ?_ (show (tlComp₂₂ x e).hom = (tensorLeftComp x _ _).hom ≫ (tlWhisk x e).hom ≫ (tensorLeftComp x _ _).inv by
    simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom])
  exact CastConj.comp_left (isCast_tensorLeftComp x _ _) ((CastConj.tlWhisk_congr x h).comp_right (isCast_tensorLeftComp x _ _).inv)

/-- the source pass's inverse is its interchanger's inverse under the unit bookkeeping. -/
theorem rcL_castConj_srcBottomPast_inv {z₁ z₂ R R' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (G : R ⟶ R') :
    CastConj (whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange S G) (assoc z₁ z₂ R'))).inv (srcBottomPast S G).inv := by
  refine CastConj.inv ?_
  rw [srcBottomPast_eq_compNat]
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals first | rfl | kit_closure

theorem rcL_castConj_sinkBottomPast_inv {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ R') :
    CastConj (whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F G) (lunit R'))).inv (sinkBottomPast F G).inv := by
  refine CastConj.inv ?_
  rw [sinkBottomPast_eq_compNat]
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals first | rfl | kit_closure

theorem rcL_castConj_slotPast_inv {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    CastConj (whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange Z G) (assoc y₁ y₂ R'))).inv (slotPast Z G).inv := by
  refine CastConj.inv ?_
  rw [slotPast_eq_compNat]
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals first | rfl | kit_closure

/-- the unit 1-cell cancellations, reassociated (for `simp` after `Bicategory.Strict.assoc`). -/
theorem rcL_assoc_assocInv_cancel {X Y Z W : B} (h : (X ⊗ Y) ⊗ Z ⟶ W) : assoc X Y Z ≫ (assocInv X Y Z ≫ h) = h := by
  rw [← Bicategory.Strict.assoc, assoc_comp_assocInv, Bicategory.Strict.id_comp]
theorem rcL_assocInv_assoc_cancel {X Y Z W : B} (h : X ⊗ (Y ⊗ Z) ⟶ W) : assocInv X Y Z ≫ (assoc X Y Z ≫ h) = h := by
  rw [← Bicategory.Strict.assoc, assocInv_comp_assoc, Bicategory.Strict.id_comp]
theorem rcL_lunit_lunitInv_cancel {X W : B} (h : unitObj B ⊗ X ⟶ W) : lunit X ≫ (lunitInv X ≫ h) = h := by
  rw [← Bicategory.Strict.assoc, lunit_comp_lunitInv, Bicategory.Strict.id_comp]
theorem rcL_lunitInv_lunit_cancel {X W : B} (h : X ⟶ W) : lunitInv X ≫ (lunit X ≫ h) = h := by
  rw [← Bicategory.Strict.assoc, lunitInv_comp_lunit, Bicategory.Strict.id_comp]

/-- right merge of whiskers (strict). -/
theorem rcL_castConj_whiskerRight_whiskerRight {X Y Z Z' : B} {s t : X ⟶ Y} (θ : s ⟶ t) (u : Y ⟶ Z) (v : Z ⟶ Z') :
    CastConj (θ ▷ (u ≫ v)) ((θ ▷ u) ▷ v) := by
  refine ⟨Bicategory.Strict.assoc s u v, (Bicategory.Strict.assoc t u v).symm, ?_⟩
  rw [whiskerRight_comp]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- whisker associativity (strict). -/
theorem rcL_castConj_whisker_assoc {X Y Z Z' : B} (u : X ⟶ Y) {s t : Y ⟶ Z} (θ : s ⟶ t) (v : Z ⟶ Z') :
    CastConj (u ◁ (θ ▷ v)) ((u ◁ θ) ▷ v) := by
  refine ⟨(Bicategory.Strict.assoc u s v), (Bicategory.Strict.assoc u t v).symm, ?_⟩
  rw [whisker_assoc]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- the nest merge, reassociated. -/
theorem rcL_tensorHom_comp_id_tensorHom_assoc' {X X' Y Y' Y'' W : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') (h : X' ⊗ Y'' ⟶ W) :
    (g ⊗ₘ g') ≫ ((𝟙 X' ⊗ₘ f') ≫ h) = (g ⊗ₘ (g' ≫ f')) ≫ h := by
  rw [← Bicategory.Strict.assoc, tensorHom_comp_id_tensorHom]

/-- merging a nested whisker context into one left and one right whisker (strict). -/
theorem rcL_castConj_merge3 {X₀ X Y Z Z' W : B} (M : X₀ ⟶ X) (u : X ⟶ Y) {s t : Y ⟶ Z} (θ : s ⟶ t) (v : Z ⟶ Z') (T : Z' ⟶ W) :
    CastConj ((M ≫ u) ◁ (θ ▷ (v ≫ T))) (M ◁ ((u ◁ (θ ▷ v)) ▷ T)) := by
  have h1 := (rcL_castConj_whisker_assoc u (θ ▷ v) T).whiskerLeft M
  have h2 := ((rcL_castConj_whiskerRight_whiskerRight θ v T).whiskerLeft u).whiskerLeft M
  have h3 := CastConj.whiskerLeft_whiskerLeft M u (θ ▷ (v ≫ T))
  exact (h1.trans h2).trans h3

/-- a cast against the seam cast. -/
theorem rcL_castConj_eqToHom_of_isCast {X Y : B} {s t s' t' : X ⟶ Y} (p : s = t) (e₁ : s' = s) (e₂ : t = t') {κ : s' ⟶ t'} (hκ : IsCast κ) :
    CastConj (eqToHom p) κ := by
  obtain ⟨r, rfl⟩ := hκ; exact ⟨e₁, e₂, by simp⟩

/-- merging a context of depth two around a right-whiskered cell. -/
theorem rcL_castConj_merge4 {X₀ X Y Z Z' Z'' W : B} (M : X₀ ⟶ X) (u : X ⟶ Y) {s t : Y ⟶ Z} (θ : s ⟶ t) (v : Z ⟶ Z') (v' : Z' ⟶ Z'') (T : Z'' ⟶ W) :
    CastConj ((M ≫ u) ◁ (θ ▷ (v ≫ (v' ≫ T)))) ((M ◁ ((u ◁ (θ ▷ v)) ▷ v')) ▷ T) := by
  have ha := rcL_castConj_whisker_assoc M ((u ◁ (θ ▷ v)) ▷ v') T
  have hb := (rcL_castConj_whiskerRight_whiskerRight (u ◁ (θ ▷ v)) v' T).whiskerLeft M
  have hc := rcL_castConj_merge3 M u θ v (v' ≫ T)
  exact (ha.trans hb).trans hc

/-- composing conjugates with a seam cast between the Σ-words. -/
theorem rcL_castConj_comp_glue {X Y : B} {s t t₂ r s' t' r' : X ⟶ Y} {W₁ : s ⟶ t} {W₂ : t₂ ⟶ r} (q : t = t₂) {θ₁ : s' ⟶ t'} {θ₂ : t' ⟶ r'}
    (h₁ : CastConj W₁ θ₁) (h₂ : CastConj W₂ θ₂) : CastConj (W₁ ≫ eqToHom q ≫ W₂) (θ₁ ≫ θ₂) :=
  CastConj.comp h₁ (h₂.trans (CastConj.comp_left (IsCast.eqToHom q) (CastConj.refl _)).symm)

/-- A square whose opened side is a chain of four cells, under one more left whisker. -/
theorem xlc_wl_sq4R {a b c : B} (u : a ⟶ b) {f g f' g₁ g₂ g₃ g' : b ⟶ c} {X : f ≅ g} {FB : g ≅ g'} {FA : f ≅ f'} {Y₁ : f' ≅ g₁} {Y₂ : g₁ ≅ g₂}
    {Y₃ : g₂ ≅ g₃} {Y₄ : g₃ ≅ g'} (h : X ≪≫ FB = FA ≪≫ Y₁ ≪≫ Y₂ ≪≫ Y₃ ≪≫ Y₄) :
    whiskerLeftIso u X ≪≫ whiskerLeftIso u FB = whiskerLeftIso u FA ≪≫ whiskerLeftIso u Y₁ ≪≫ whiskerLeftIso u Y₂ ≪≫ whiskerLeftIso u Y₃ ≪≫ whiskerLeftIso u Y₄ := by
  have h' := congrArg Iso.hom h; simp only [Iso.trans_hom] at h'
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, ← Bicategory.whiskerLeft_comp, h']


end

end TwoDualizableData

end Cattrace
