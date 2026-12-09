import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR3

/-!
# Transport bridges, region 4: the fully split transport along `V ⊗ −`

The `V ⊗ −` twin of region 3 (G1 hand LA, 2026-11-18): splittings `Su : su ≅ 𝟙 V ⊗ₘ u`, `sigCompL`, `sigUnitL`, the fully split transport
`fstlOf Su Su' e = Su ≪≫ tlWhisk V e ≪≫ Su'.symm`, its calculus, the canonical splittings `SplitL V u` with `fstL V e`, and the atoms
(`tensorLeftIso₆₆`, `whiskerLeftEquivCounit V ε`, `whiskerLeftEquivUnit V η`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The splitting of a composite along `V ⊗ −`. -/
def sigCompL {V a b c : B} {u : a ⟶ b} {v : b ⟶ c} {su : V ⊗ a ⟶ V ⊗ b} {sv : V ⊗ b ⟶ V ⊗ c} (Su : su ≅ 𝟙 V ⊗ₘ u) (Sv : sv ≅ 𝟙 V ⊗ₘ v) :
    su ≫ sv ≅ 𝟙 V ⊗ₘ (u ≫ v) :=
  whiskerRightIso Su sv ≪≫ whiskerLeftIso (𝟙 V ⊗ₘ u) Sv ≪≫ tensorLeftComp V u v

/-- The splitting of an identity along `V ⊗ −`. -/
def sigUnitL (V a : B) : 𝟙 (V ⊗ a) ≅ 𝟙 V ⊗ₘ 𝟙 a :=
  ((tensorFun B).mapId (V, a)).symm

/-- The fully split transport of `e : u ≅ u'` along `V ⊗ −`. -/
def fstlOf {V a b : B} {u u' : a ⟶ b} {su su' : V ⊗ a ⟶ V ⊗ b} (Su : su ≅ 𝟙 V ⊗ₘ u) (Su' : su' ≅ 𝟙 V ⊗ₘ u') (e : u ≅ u') : su ≅ su' :=
  Su ≪≫ tlWhisk V e ≪≫ Su'.symm

theorem fstlOf_trans {V a b : B} {u u' u'' : a ⟶ b} {su su' su'' : V ⊗ a ⟶ V ⊗ b} (Su : su ≅ 𝟙 V ⊗ₘ u) (Su' : su' ≅ 𝟙 V ⊗ₘ u')
    (Su'' : su'' ≅ 𝟙 V ⊗ₘ u'') (e : u ≅ u') (f : u' ≅ u'') :
    fstlOf Su Su'' (e ≪≫ f) = fstlOf Su Su' e ≪≫ fstlOf Su' Su'' f := by
  simp only [fstlOf, tlWhisk_trans, Iso.trans_assoc, Iso.symm_self_id_assoc]

theorem fstlOf_symm {V a b : B} {u u' : a ⟶ b} {su su' : V ⊗ a ⟶ V ⊗ b} (Su : su ≅ 𝟙 V ⊗ₘ u) (Su' : su' ≅ 𝟙 V ⊗ₘ u') (e : u ≅ u') :
    fstlOf Su' Su e.symm = (fstlOf Su Su' e).symm := by
  ext
  simp [fstlOf, tlWhisk_symm]

theorem fstlOf_refl {V a b : B} {u : a ⟶ b} {su : V ⊗ a ⟶ V ⊗ b} (Su : su ≅ 𝟙 V ⊗ₘ u) : fstlOf Su Su (Iso.refl u) = Iso.refl su := by
  simp [fstlOf, tlWhisk_refl]

theorem fstlOf_whiskerLeft {V a b c : B} {w : a ⟶ b} {u u' : b ⟶ c} {sw : V ⊗ a ⟶ V ⊗ b} {su su' : V ⊗ b ⟶ V ⊗ c}
    (Sw : sw ≅ 𝟙 V ⊗ₘ w) (Su : su ≅ 𝟙 V ⊗ₘ u) (Su' : su' ≅ 𝟙 V ⊗ₘ u') (e : u ≅ u') :
    fstlOf (sigCompL Sw Su) (sigCompL Sw Su') (whiskerLeftIso w e) = whiskerLeftIso sw (fstlOf Su Su' e) := by
  ext
  simp only [fstlOf, sigCompL, tlWhisk_whiskerLeftIso_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, whiskerRight_conj_whiskerLeft]
  simp only [Category.assoc]

theorem fstlOf_whiskerRight {V a b c : B} {u u' : a ⟶ b} {w : b ⟶ c} {su su' : V ⊗ a ⟶ V ⊗ b} {sw : V ⊗ b ⟶ V ⊗ c}
    (Su : su ≅ 𝟙 V ⊗ₘ u) (Su' : su' ≅ 𝟙 V ⊗ₘ u') (Sw : sw ≅ 𝟙 V ⊗ₘ w) (e : u ≅ u') :
    fstlOf (sigCompL Su Sw) (sigCompL Su' Sw) (whiskerRightIso e w) = whiskerRightIso (fstlOf Su Su' e) sw := by
  ext
  simp only [fstlOf, sigCompL, tlWhisk_whiskerRightIso_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [whiskerLeft_conj_whiskerRight_assoc]
  simp only [comp_whiskerRight]

theorem fstlOf_associator {V a b c d : B} {u₁ : a ⟶ b} {u₂ : b ⟶ c} {u₃ : c ⟶ d} {s₁ : V ⊗ a ⟶ V ⊗ b} {s₂ : V ⊗ b ⟶ V ⊗ c} {s₃ : V ⊗ c ⟶ V ⊗ d}
    (S₁ : s₁ ≅ 𝟙 V ⊗ₘ u₁) (S₂ : s₂ ≅ 𝟙 V ⊗ₘ u₂) (S₃ : s₃ ≅ 𝟙 V ⊗ₘ u₃) :
    fstlOf (sigCompL (sigCompL S₁ S₂) S₃) (sigCompL S₁ (sigCompL S₂ S₃)) (α_ u₁ u₂ u₃) = α_ s₁ s₂ s₃ := by
  ext
  simp only [fstlOf, sigCompL, tlWhisk_associator_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc]
  rw [whiskerRight_conj_whiskerLeft_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, whiskerLeft_id, Category.id_comp, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight,
    whiskerLeft_id, Category.id_comp, associator_naturality_left_assoc, hom_inv_whiskerRight, Category.comp_id]

theorem fstlOf_leftUnitor {V a b : B} {u : a ⟶ b} {su : V ⊗ a ⟶ V ⊗ b} (Su : su ≅ 𝟙 V ⊗ₘ u) :
    fstlOf (sigCompL (sigUnitL V a) Su) Su (λ_ u) = λ_ su := by
  ext
  simp only [fstlOf, sigCompL, sigUnitL, tlWhisk_leftUnitor_weak, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [whiskerRight_conj_whiskerLeft'_assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

theorem fstlOf_rightUnitor {V a b : B} {u : a ⟶ b} {su : V ⊗ a ⟶ V ⊗ b} (Su : su ≅ 𝟙 V ⊗ₘ u) :
    fstlOf (sigCompL Su (sigUnitL V b)) Su (ρ_ u) = ρ_ su := by
  ext
  simp only [fstlOf, sigCompL, sigUnitL, tlWhisk_rightUnitor_weak, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

theorem sigCompL_refl_refl {V a b c : B} (u : a ⟶ b) (v : b ⟶ c) :
    sigCompL (Iso.refl (𝟙 V ⊗ₘ u)) (Iso.refl (𝟙 V ⊗ₘ v)) = tensorLeftComp V u v := by
  ext
  simp [sigCompL]

theorem fstlOf_counit {V a b : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) :
    fstlOf (tensorLeftComp V e' e) (sigUnitL V b) ε = whiskerLeftEquivCounit V ε := by
  ext
  simp [fstlOf, sigUnitL, whiskerLeftEquivCounit]

theorem fstlOf_unit {V a b : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') :
    fstlOf (sigUnitL V a) (tensorLeftComp V e e') η = whiskerLeftEquivUnit V η := by
  ext
  simp [fstlOf, sigUnitL, whiskerLeftEquivUnit]

/-- The canonical splitting of a 1-cell along `V ⊗ −`. -/
class SplitL (V : B) {a b : B} (u : a ⟶ b) where
  /-- The split 1-cell. -/
  obj : V ⊗ a ⟶ V ⊗ b
  /-- Its identification with `𝟙 V ⊗ₘ u`. -/
  iso : obj ≅ 𝟙 V ⊗ₘ u

/-- The canonical split 1-cell of `u` along `V ⊗ −`. -/
def sobjL (V : B) {a b : B} (u : a ⟶ b) [h : SplitL V u] : V ⊗ a ⟶ V ⊗ b := h.obj

/-- The canonical splitting isomorphism of `u` along `V ⊗ −`. -/
def sisoL (V : B) {a b : B} (u : a ⟶ b) [h : SplitL V u] : sobjL V u ≅ 𝟙 V ⊗ₘ u := h.iso

instance (priority := low) SplitL.letter (V : B) {a b : B} (u : a ⟶ b) : SplitL V u := ⟨𝟙 V ⊗ₘ u, Iso.refl _⟩

instance SplitL.comp (V : B) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) [SplitL V u] [SplitL V v] : SplitL V (u ≫ v) :=
  ⟨sobjL V u ≫ sobjL V v, sigCompL (sisoL V u) (sisoL V v)⟩

instance SplitL.id (V a : B) : SplitL V (𝟙 a) := ⟨𝟙 (V ⊗ a), sigUnitL V a⟩

@[simp] theorem sobjL_letter (V : B) {a b : B} (u : a ⟶ b) : sobjL V u = 𝟙 V ⊗ₘ u := rfl
@[simp] theorem sobjL_comp (V : B) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) [SplitL V u] [SplitL V v] : sobjL V (u ≫ v) = sobjL V u ≫ sobjL V v := rfl
@[simp] theorem sobjL_id (V a : B) : sobjL V (𝟙 a) = 𝟙 (V ⊗ a) := rfl
theorem sisoL_letter (V : B) {a b : B} (u : a ⟶ b) : sisoL V u = Iso.refl (𝟙 V ⊗ₘ u) := rfl
theorem sisoL_comp (V : B) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) [SplitL V u] [SplitL V v] : sisoL V (u ≫ v) = sigCompL (sisoL V u) (sisoL V v) := rfl
theorem sisoL_id (V a : B) : sisoL V (𝟙 a) = sigUnitL V a := rfl

/-- The fully split transport of `e` along `V ⊗ −` between the canonical splittings. -/
def fstL (V : B) {a b : B} {u u' : a ⟶ b} [SplitL V u] [SplitL V u'] (e : u ≅ u') : sobjL V u ≅ sobjL V u' :=
  fstlOf (sisoL V u) (sisoL V u') e

theorem fstL_trans (V : B) {a b : B} {u u' u'' : a ⟶ b} [SplitL V u] [SplitL V u'] [SplitL V u''] (e : u ≅ u') (f : u' ≅ u'') :
    fstL V (e ≪≫ f) = fstL V e ≪≫ fstL V f :=
  fstlOf_trans _ _ _ e f

theorem fstL_symm (V : B) {a b : B} {u u' : a ⟶ b} [SplitL V u] [SplitL V u'] (e : u ≅ u') : fstL V e.symm = (fstL V e).symm :=
  fstlOf_symm _ _ e

theorem fstL_refl (V : B) {a b : B} (u : a ⟶ b) [SplitL V u] : fstL V (Iso.refl u) = Iso.refl (sobjL V u) :=
  fstlOf_refl _

theorem fstL_whiskerLeft (V : B) {a b c : B} (w : a ⟶ b) {u u' : b ⟶ c} [SplitL V w] [SplitL V u] [SplitL V u'] (e : u ≅ u') :
    fstL V (whiskerLeftIso w e) = whiskerLeftIso (sobjL V w) (fstL V e) :=
  fstlOf_whiskerLeft _ _ _ e

theorem fstL_whiskerRight (V : B) {a b c : B} {u u' : a ⟶ b} (w : b ⟶ c) [SplitL V u] [SplitL V u'] [SplitL V w] (e : u ≅ u') :
    fstL V (whiskerRightIso e w) = whiskerRightIso (fstL V e) (sobjL V w) :=
  fstlOf_whiskerRight _ _ _ e

theorem fstL_associator (V : B) {a b c d : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) (u₃ : c ⟶ d) [SplitL V u₁] [SplitL V u₂] [SplitL V u₃] :
    fstL V (α_ u₁ u₂ u₃) = α_ (sobjL V u₁) (sobjL V u₂) (sobjL V u₃) :=
  fstlOf_associator _ _ _

theorem fstL_leftUnitor (V : B) {a b : B} (u : a ⟶ b) [SplitL V u] : fstL V (λ_ u) = λ_ (sobjL V u) :=
  fstlOf_leftUnitor _

theorem fstL_rightUnitor (V : B) {a b : B} (u : a ⟶ b) [SplitL V u] : fstL V (ρ_ u) = ρ_ (sobjL V u) :=
  fstlOf_rightUnitor _

theorem fstL_counit (V : B) {a b : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) : fstL V ε = whiskerLeftEquivCounit V ε := by
  dsimp only [fstL, sisoL_comp, sisoL_letter, sisoL_id, sobjL_comp, sobjL_letter, sobjL_id]
  rw [sigCompL_refl_refl, fstlOf_counit]

theorem fstL_unit (V : B) {a b : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') : fstL V η = whiskerLeftEquivUnit V η := by
  dsimp only [fstL, sisoL_comp, sisoL_letter, sisoL_id, sobjL_comp, sobjL_letter, sobjL_id]
  rw [sigCompL_refl_refl, fstlOf_unit]

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

theorem sigCompL_six {V Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) :
    sigCompL (Iso.refl (𝟙 V ⊗ₘ s₁)) (sigCompL (Iso.refl (𝟙 V ⊗ₘ s₂)) (sigCompL (Iso.refl (𝟙 V ⊗ₘ s₃)) (sigCompL (Iso.refl (𝟙 V ⊗ₘ s₄))
      (sigCompL (Iso.refl (𝟙 V ⊗ₘ s₅)) (Iso.refl (𝟙 V ⊗ₘ s₆)))))) = tensorLeftComp₆ V s₁ s₂ s₃ s₄ s₅ s₆ := by
  ext
  simp [sigCompL, tensorLeftComp₆, tensorLeftComp₃]

theorem fstlOf_six {V Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    fstlOf (tensorLeftComp₆ V s₁ s₂ s₃ s₄ s₅ s₆) (tensorLeftComp₆ V t₁ t₂ t₃ t₄ t₅ t₆) e = tensorLeftIso₆₆ V e := by
  ext
  simp [fstlOf, tensorLeftIso₆₆]

theorem tensorLeftIso₆₆_symm {V Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    tensorLeftIso₆₆ V e.symm = (tensorLeftIso₆₆ V e).symm := by
  ext
  simp [tensorLeftIso₆₆]

/-- A six-letter cell transports to `tensorLeftIso₆₆`. -/
theorem fstL_six (V : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    fstL V e = tensorLeftIso₆₆ V e := by
  dsimp only [fstL, sisoL_comp, sisoL_letter, sobjL_comp, sobjL_letter]
  rw [sigCompL_six, sigCompL_six, fstlOf_six]

end BraidedMonoidalBicategory
end Cattrace
