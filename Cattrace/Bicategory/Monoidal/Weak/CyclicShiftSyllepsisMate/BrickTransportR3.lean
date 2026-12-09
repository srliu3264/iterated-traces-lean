import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2

/-!
# Transport bridges, region 3: the fully split transport along `− ⊗ V`

Helpers for SU2's kill transports (`BrickKillYangBaxterTransport`; G1 hand LA, 2026-11-18). A *splitting* of a 1-cell `u : a ⟶ b` is a 1-cell
`su : a ⊗ V ⟶ b ⊗ V` with an isomorphism `Su : su ≅ u ⊗ U_V` (a letter is split as itself, `Iso.refl`; a composite `u ⊙ v` as
`sigComp Su Sv : su ⊙ sv ≅ (u ⊙ v) ⊗ U_V`, the two splittings whiskered and the tensorator; the identity as the unit constraint, `sigUnit`).
The *fully split transport* of `e : u ≅ u'` is `fstOf Su Su' e = Su ≪≫ trWhisk e V ≪≫ Su'.symm : su ≅ su'`. It is functorial (`fstOf_trans`,
`fstOf_symm`, `fstOf_refl`), commutes with whiskering by a split word (`fstOf_whiskerLeft`, `fstOf_whiskerRight`: one whisker exchange of the word's
splitting past the cell), and carries the associator and unitors of `B` to those of the split letters (`fstOf_associator`, `fstOf_leftUnitor`,
`fstOf_rightUnitor`). On the atoms it gives the letterwise cells of the kill transports: a six-letter cell between the six-letter splittings is
`tensorRightIso₆₆` (`fstOf_six`), a counit `ε : e' ⊙ e ≅ 𝟙` between the two-letter splitting and the unit constraint is `whiskerRightEquivCounit ε V`
(`fstOf_counit`), a unit `η : 𝟙 ≅ e ⊙ e'` is `whiskerRightEquivUnit η V` (`fstOf_unit`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace MonoidalBicategory

section Exchange

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-isomorphism of the left factor conjugates a left-whiskered cell to the other left factor. -/
@[reassoc]
theorem whiskerRight_conj_whiskerLeft {a b c : B} {s t : a ⟶ b} (X : s ≅ t) {A A' : b ⟶ c} (θ : A ⟶ A') :
    X.hom ▷ A ≫ t ◁ θ ≫ X.inv ▷ A' = s ◁ θ := by
  rw [← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `whiskerRight_conj_whiskerLeft` with the inverse in front. -/
@[reassoc]
theorem whiskerRight_conj_whiskerLeft' {a b c : B} {s t : a ⟶ b} (X : s ≅ t) {A A' : b ⟶ c} (θ : A ⟶ A') :
    X.inv ▷ A ≫ s ◁ θ ≫ X.hom ▷ A' = t ◁ θ := by
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id]

/-- A 2-isomorphism of the right factor conjugates a right-whiskered cell to the other right factor. -/
@[reassoc]
theorem whiskerLeft_conj_whiskerRight {a b c : B} {A A' : a ⟶ b} (θ : A ⟶ A') {s t : b ⟶ c} (X : s ≅ t) :
    A ◁ X.hom ≫ θ ▷ t ≫ A' ◁ X.inv = θ ▷ s := by
  rw [whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- `whiskerLeft_conj_whiskerRight` with the inverse in front. -/
@[reassoc]
theorem whiskerLeft_conj_whiskerRight' {a b c : B} {A A' : a ⟶ b} (θ : A ⟶ A') {s t : b ⟶ c} (X : s ≅ t) :
    A ◁ X.inv ≫ θ ▷ s ≫ A' ◁ X.hom = θ ▷ t := by
  rw [whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]

end Exchange

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The splitting of a composite from the splittings of its factors: both whiskered, then the tensorator. -/
def sigComp {V a b c : B} {u : a ⟶ b} {v : b ⟶ c} {su : a ⊗ V ⟶ b ⊗ V} {sv : b ⊗ V ⟶ c ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) (Sv : sv ≅ v ⊗ₘ 𝟙 V) :
    su ≫ sv ≅ (u ≫ v) ⊗ₘ 𝟙 V :=
  whiskerRightIso Su sv ≪≫ whiskerLeftIso (u ⊗ₘ 𝟙 V) Sv ≪≫ tensorRightComp u v V

/-- The splitting of an identity: the unit constraint of `⊗`. -/
def sigUnit (a V : B) : 𝟙 (a ⊗ V) ≅ 𝟙 a ⊗ₘ 𝟙 V :=
  ((tensorFun B).mapId (a, V)).symm

/-- The fully split transport of `e : u ≅ u'` along `− ⊗ V`, between the splittings `Su`, `Su'`. -/
def fstOf {V a b : B} {u u' : a ⟶ b} {su su' : a ⊗ V ⟶ b ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) (Su' : su' ≅ u' ⊗ₘ 𝟙 V) (e : u ≅ u') : su ≅ su' :=
  Su ≪≫ trWhisk e V ≪≫ Su'.symm

theorem fstOf_trans {V a b : B} {u u' u'' : a ⟶ b} {su su' su'' : a ⊗ V ⟶ b ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) (Su' : su' ≅ u' ⊗ₘ 𝟙 V)
    (Su'' : su'' ≅ u'' ⊗ₘ 𝟙 V) (e : u ≅ u') (f : u' ≅ u'') :
    fstOf Su Su'' (e ≪≫ f) = fstOf Su Su' e ≪≫ fstOf Su' Su'' f := by
  simp only [fstOf, trWhisk_trans_weak, Iso.trans_assoc, Iso.symm_self_id_assoc]

theorem fstOf_symm {V a b : B} {u u' : a ⟶ b} {su su' : a ⊗ V ⟶ b ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) (Su' : su' ≅ u' ⊗ₘ 𝟙 V) (e : u ≅ u') :
    fstOf Su' Su e.symm = (fstOf Su Su' e).symm := by
  ext
  simp [fstOf, trWhisk_symm_weak]

theorem fstOf_refl {V a b : B} {u : a ⟶ b} {su : a ⊗ V ⟶ b ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) : fstOf Su Su (Iso.refl u) = Iso.refl su := by
  simp [fstOf, trWhisk_refl_weak]

/-- The fully split transport of a left-whiskered cell is the transport whiskered by the split word. -/
theorem fstOf_whiskerLeft {V a b c : B} {w : a ⟶ b} {u u' : b ⟶ c} {sw : a ⊗ V ⟶ b ⊗ V} {su su' : b ⊗ V ⟶ c ⊗ V}
    (Sw : sw ≅ w ⊗ₘ 𝟙 V) (Su : su ≅ u ⊗ₘ 𝟙 V) (Su' : su' ≅ u' ⊗ₘ 𝟙 V) (e : u ≅ u') :
    fstOf (sigComp Sw Su) (sigComp Sw Su') (whiskerLeftIso w e) = whiskerLeftIso sw (fstOf Su Su' e) := by
  ext
  simp only [fstOf, sigComp, trWhisk_whiskerLeftIso_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, whiskerRight_conj_whiskerLeft]
  simp only [Category.assoc]

/-- The fully split transport of a right-whiskered cell. -/
theorem fstOf_whiskerRight {V a b c : B} {u u' : a ⟶ b} {w : b ⟶ c} {su su' : a ⊗ V ⟶ b ⊗ V} {sw : b ⊗ V ⟶ c ⊗ V}
    (Su : su ≅ u ⊗ₘ 𝟙 V) (Su' : su' ≅ u' ⊗ₘ 𝟙 V) (Sw : sw ≅ w ⊗ₘ 𝟙 V) (e : u ≅ u') :
    fstOf (sigComp Su Sw) (sigComp Su' Sw) (whiskerRightIso e w) = whiskerRightIso (fstOf Su Su' e) sw := by
  ext
  simp only [fstOf, sigComp, trWhisk_whiskerRightIso_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [whiskerLeft_conj_whiskerRight_assoc]
  simp only [comp_whiskerRight]

/-- The fully split transport of an associator is the associator of the split words. -/
theorem fstOf_associator {V a b c d : B} {u₁ : a ⟶ b} {u₂ : b ⟶ c} {u₃ : c ⟶ d} {s₁ : a ⊗ V ⟶ b ⊗ V} {s₂ : b ⊗ V ⟶ c ⊗ V} {s₃ : c ⊗ V ⟶ d ⊗ V}
    (S₁ : s₁ ≅ u₁ ⊗ₘ 𝟙 V) (S₂ : s₂ ≅ u₂ ⊗ₘ 𝟙 V) (S₃ : s₃ ≅ u₃ ⊗ₘ 𝟙 V) :
    fstOf (sigComp (sigComp S₁ S₂) S₃) (sigComp S₁ (sigComp S₂ S₃)) (α_ u₁ u₂ u₃) = α_ s₁ s₂ s₃ := by
  ext
  simp only [fstOf, sigComp, trWhisk_associator_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc]
  rw [whiskerRight_conj_whiskerLeft_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, whiskerLeft_id, Category.id_comp, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight,
    whiskerLeft_id, Category.id_comp, associator_naturality_left_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- The fully split transport of a left unitor. -/
theorem fstOf_leftUnitor {V a b : B} {u : a ⟶ b} {su : a ⊗ V ⟶ b ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) :
    fstOf (sigComp (sigUnit a V) Su) Su (λ_ u) = λ_ su := by
  ext
  simp only [fstOf, sigComp, sigUnit, trWhisk_leftUnitor_weak, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [whiskerRight_conj_whiskerLeft'_assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The fully split transport of a right unitor. -/
theorem fstOf_rightUnitor {V a b : B} {u : a ⟶ b} {su : a ⊗ V ⟶ b ⊗ V} (Su : su ≅ u ⊗ₘ 𝟙 V) :
    fstOf (sigComp Su (sigUnit b V)) Su (ρ_ u) = ρ_ su := by
  ext
  simp only [fstOf, sigComp, sigUnit, trWhisk_rightUnitor_weak, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Two split letters: `sigComp` of two identities is the tensorator. -/
theorem sigComp_refl_refl {V a b c : B} (u : a ⟶ b) (v : b ⟶ c) :
    sigComp (Iso.refl (u ⊗ₘ 𝟙 V)) (Iso.refl (v ⊗ₘ 𝟙 V)) = tensorRightComp u v V := by
  ext
  simp [sigComp]

/-- A counit `ε : e' ⊙ e ≅ 𝟙` between the two-letter splitting and the unit constraint: `whiskerRightEquivCounit ε V`. -/
theorem fstOf_counit {V a b : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) :
    fstOf (tensorRightComp e' e V) (sigUnit b V) ε = whiskerRightEquivCounit ε V := by
  ext
  simp [fstOf, sigUnit, whiskerRightEquivCounit]

/-- A unit `η : 𝟙 ≅ e ⊙ e'` between the unit constraint and the two-letter splitting: `whiskerRightEquivUnit η V`. -/
theorem fstOf_unit {V a b : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') :
    fstOf (sigUnit a V) (tensorRightComp e e' V) η = whiskerRightEquivUnit η V := by
  ext
  simp [fstOf, sigUnit, whiskerRightEquivUnit]

/-! ### Canonical splittings: a typeclass choosing the splitting of every word

`SplitR V u` is the canonical splitting of `u` along `− ⊗ V`: a composite is split as the composite of the splittings of its factors
(`sigComp`), an identity as the unit constraint (`sigUnit`), everything else — a letter — as itself. `fstR V e` is the fully split transport
between the canonical splittings; the lemmas below let `simp` compute it through `≪≫`, `.symm`, whiskers, associators and unitors, and on the
atoms of the kill bricks. -/

/-- The canonical splitting of a 1-cell along `− ⊗ V`. -/
class SplitR (V : B) {a b : B} (u : a ⟶ b) where
  /-- The split 1-cell. -/
  obj : a ⊗ V ⟶ b ⊗ V
  /-- Its identification with `u ⊗ₘ 𝟙 V`. -/
  iso : obj ≅ u ⊗ₘ 𝟙 V

/-- The canonical split 1-cell of `u`. -/
def sobj (V : B) {a b : B} (u : a ⟶ b) [h : SplitR V u] : a ⊗ V ⟶ b ⊗ V := h.obj

/-- The canonical splitting isomorphism of `u`. -/
def siso (V : B) {a b : B} (u : a ⟶ b) [h : SplitR V u] : sobj V u ≅ u ⊗ₘ 𝟙 V := h.iso

/-- A letter is split as itself. -/
instance (priority := low) SplitR.letter (V : B) {a b : B} (u : a ⟶ b) : SplitR V u := ⟨u ⊗ₘ 𝟙 V, Iso.refl _⟩

/-- A composite is split as the composite of the splittings. -/
instance SplitR.comp (V : B) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) [SplitR V u] [SplitR V v] : SplitR V (u ≫ v) :=
  ⟨sobj V u ≫ sobj V v, sigComp (siso V u) (siso V v)⟩

/-- An identity is split as the identity, through the unit constraint. -/
instance SplitR.id (V a : B) : SplitR V (𝟙 a) := ⟨𝟙 (a ⊗ V), sigUnit a V⟩

@[simp] theorem sobj_letter (V : B) {a b : B} (u : a ⟶ b) : sobj V u = u ⊗ₘ 𝟙 V := rfl
@[simp] theorem sobj_comp (V : B) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) [SplitR V u] [SplitR V v] : sobj V (u ≫ v) = sobj V u ≫ sobj V v := rfl
@[simp] theorem sobj_id (V a : B) : sobj V (𝟙 a) = 𝟙 (a ⊗ V) := rfl
theorem siso_letter (V : B) {a b : B} (u : a ⟶ b) : siso V u = Iso.refl (u ⊗ₘ 𝟙 V) := rfl
theorem siso_comp (V : B) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) [SplitR V u] [SplitR V v] : siso V (u ≫ v) = sigComp (siso V u) (siso V v) := rfl
theorem siso_id (V a : B) : siso V (𝟙 a) = sigUnit a V := rfl

/-- The fully split transport of `e` along `− ⊗ V` between the canonical splittings. -/
def fstR (V : B) {a b : B} {u u' : a ⟶ b} [SplitR V u] [SplitR V u'] (e : u ≅ u') : sobj V u ≅ sobj V u' :=
  fstOf (siso V u) (siso V u') e

theorem fstR_trans (V : B) {a b : B} {u u' u'' : a ⟶ b} [SplitR V u] [SplitR V u'] [SplitR V u''] (e : u ≅ u') (f : u' ≅ u'') :
    fstR V (e ≪≫ f) = fstR V e ≪≫ fstR V f :=
  fstOf_trans _ _ _ e f

theorem fstR_symm (V : B) {a b : B} {u u' : a ⟶ b} [SplitR V u] [SplitR V u'] (e : u ≅ u') : fstR V e.symm = (fstR V e).symm :=
  fstOf_symm _ _ e

theorem fstR_refl (V : B) {a b : B} (u : a ⟶ b) [SplitR V u] : fstR V (Iso.refl u) = Iso.refl (sobj V u) :=
  fstOf_refl _

theorem fstR_whiskerLeft (V : B) {a b c : B} (w : a ⟶ b) {u u' : b ⟶ c} [SplitR V w] [SplitR V u] [SplitR V u'] (e : u ≅ u') :
    fstR V (whiskerLeftIso w e) = whiskerLeftIso (sobj V w) (fstR V e) :=
  fstOf_whiskerLeft _ _ _ e

theorem fstR_whiskerRight (V : B) {a b c : B} {u u' : a ⟶ b} (w : b ⟶ c) [SplitR V u] [SplitR V u'] [SplitR V w] (e : u ≅ u') :
    fstR V (whiskerRightIso e w) = whiskerRightIso (fstR V e) (sobj V w) :=
  fstOf_whiskerRight _ _ _ e

theorem fstR_associator (V : B) {a b c d : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) (u₃ : c ⟶ d) [SplitR V u₁] [SplitR V u₂] [SplitR V u₃] :
    fstR V (α_ u₁ u₂ u₃) = α_ (sobj V u₁) (sobj V u₂) (sobj V u₃) :=
  fstOf_associator _ _ _

theorem fstR_leftUnitor (V : B) {a b : B} (u : a ⟶ b) [SplitR V u] : fstR V (λ_ u) = λ_ (sobj V u) :=
  fstOf_leftUnitor _

theorem fstR_rightUnitor (V : B) {a b : B} (u : a ⟶ b) [SplitR V u] : fstR V (ρ_ u) = ρ_ (sobj V u) :=
  fstOf_rightUnitor _

/-- A counit `ε : e' ⊙ e ≅ 𝟙` of two letters transports to `whiskerRightEquivCounit ε V`. -/
theorem fstR_counit (V : B) {a b : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) : fstR V ε = whiskerRightEquivCounit ε V := by
  dsimp only [fstR, siso_comp, siso_letter, siso_id, sobj_comp, sobj_letter, sobj_id]
  rw [sigComp_refl_refl, fstOf_counit]

/-- A unit `η : 𝟙 ≅ e ⊙ e'` of two letters transports to `whiskerRightEquivUnit η V`. -/
theorem fstR_unit (V : B) {a b : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') : fstR V η = whiskerRightEquivUnit η V := by
  dsimp only [fstR, siso_comp, siso_letter, siso_id, sobj_comp, sobj_letter, sobj_id]
  rw [sigComp_refl_refl, fstOf_unit]

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The six-letter splitting as iterated `sigComp`s of letters is `tensorRightComp₆`. -/
theorem sigComp_six {V Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) :
    sigComp (Iso.refl (s₁ ⊗ₘ 𝟙 V)) (sigComp (Iso.refl (s₂ ⊗ₘ 𝟙 V)) (sigComp (Iso.refl (s₃ ⊗ₘ 𝟙 V)) (sigComp (Iso.refl (s₄ ⊗ₘ 𝟙 V))
      (sigComp (Iso.refl (s₅ ⊗ₘ 𝟙 V)) (Iso.refl (s₆ ⊗ₘ 𝟙 V)))))) = tensorRightComp₆ s₁ s₂ s₃ s₄ s₅ s₆ V := by
  ext
  simp [sigComp, tensorRightComp₆, tensorRightComp₃]

/-- A six-letter cell between the six-letter splittings is `tensorRightIso₆₆`. -/
theorem fstOf_six {V Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    fstOf (tensorRightComp₆ s₁ s₂ s₃ s₄ s₅ s₆ V) (tensorRightComp₆ t₁ t₂ t₃ t₄ t₅ t₆ V) e = tensorRightIso₆₆ e V := by
  ext
  simp [fstOf, tensorRightIso₆₆]


/-- `tensorRightIso₆₆` of an inverse is the inverse. -/
theorem tensorRightIso₆₆_symm {V Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    tensorRightIso₆₆ e.symm V = (tensorRightIso₆₆ e V).symm := by
  ext
  simp [tensorRightIso₆₆]

/-- A six-letter cell transports to `tensorRightIso₆₆`. -/
theorem fstR_six (V : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    fstR V e = tensorRightIso₆₆ e V := by
  dsimp only [fstR, siso_comp, siso_letter, sobj_comp, sobj_letter]
  rw [sigComp_six, sigComp_six, fstOf_six]

end BraidedMonoidalBicategory
end Cattrace
