import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapCompUnit

/-!
# The ν-forms of Stay's sylleptic axioms whiskered by a 0-cell `W` (the syllepsis mate kit, part 4)

Node `lem_syllepsis_hex_counit_form`, the W-whiskered corollaries of `syllepsis_hexR_counit_form` / `syllepsis_hexS_counit_form`
(`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`), in the shape SW's ν-extraction regions D1/D2 of the residue (Σ) consume
(`lean/.sandbox/G4/sw_sigma_plan/PLAN.md` §1): the syllepsis of a tensor product under `U_W ⊗ −`, `whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))`,
split by the hexagons `tensorLeftIso₃₃ W (hexR X Y Z)`, `tensorLeftIso₃₃ W (hexS Y Z X)` into `whiskerLeftEquivCounit W` of the single-strand
syllepses, every letter of the frame a whiskered letter `𝟙 W ⊗ₘ (−)` — `syllepsis_hexR_counit_form_whiskerLeft`, and the S mirror
`syllepsis_hexS_counit_form_whiskerLeft`.

The proof is a transport, not new content: `whiskerLeftEquivCounit W` is the pseudofunctor `U_W ⊗ −` (`tensorLeft W`) on a counit, and the
W-free equation is carried through it letter by letter with the generic lemmas of the first section — `whiskerLeftEquivCounit_trans`
(a counit preceded by an isomorphism of its source), `tensorLeftIso₂₂_whiskerRightIso`, `tensorLeftIso₂₂_whiskerLeftIso`,
`map₂Iso_eq_tensorLeftIso₃₃` (the pseudofunctor's 2-cell against the split-letter form), `whiskerLeftEquivCounit_compCounit₂` (the counit of a
composite), `compCounit₂_conj_both` (conjugating the inner letters of a composite counit) — and two cancellations of the tensorators
(`tensorLeftComp₃_assocInv_cancel`, `tensorLeftComp₃_inv_cancel`), the rest being the interchange law and the coherence of `B`.

Conventions as in the kit: `[u] := 𝟙 W ⊗ₘ u`, `χ := tensorLeftComp W`, `χ₃ := tensorLeftComp₃ W`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Transport

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (W : B)

/-- A 2-isomorphism `e : s₁ ≫ s₂ ≅ t₁ ≫ t₂` whiskered on the left by the 0-cell `W` (Stay's "`W e`"): `𝟙 W ⊗ e` conjugated by the
tensorators `tensorLeftComp`, between the composites of the whiskered letters. -/
def tensorLeftIso₂₂ {Y Z V Z' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ V} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ V} (e : s₁ ≫ s₂ ≅ t₁ ≫ t₂) :
    (𝟙 W ⊗ₘ s₁) ≫ (𝟙 W ⊗ₘ s₂) ≅ (𝟙 W ⊗ₘ t₁) ≫ (𝟙 W ⊗ₘ t₂) :=
  tensorLeftComp W s₁ s₂ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e) ≪≫ (tensorLeftComp W t₁ t₂).symm

/-- The whiskered counit of `e ≪≫ ε` is `W e` followed by the whiskered counit of `ε`. -/
theorem whiskerLeftEquivCounit_trans {Y Z Z' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ Y} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ Y}
    (e : s₁ ≫ s₂ ≅ t₁ ≫ t₂) (ε : t₁ ≫ t₂ ≅ 𝟙 Y) :
    whiskerLeftEquivCounit W (e ≪≫ ε) = tensorLeftIso₂₂ W e ≪≫ whiskerLeftEquivCounit W ε := by
  ext
  simp only [whiskerLeftEquivCounit, tensorLeftIso₂₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- `W (e ▷ g) = (W e) ▷ [g]`. -/
theorem tensorLeftIso₂₂_whiskerRightIso {Y Z V : B} {s₁ t₁ : Y ⟶ Z} (e : s₁ ≅ t₁) (g : Z ⟶ V) :
    tensorLeftIso₂₂ W (whiskerRightIso e g) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e)) (𝟙 W ⊗ₘ g) := by
  ext
  simp only [tensorLeftIso₂₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerRightIso_hom]
  rw [tensorLeft_map₂_whiskerRight_weak]
  simp

/-- `W (f ◁ e) = [f] ◁ (W e)`. -/
theorem tensorLeftIso₂₂_whiskerLeftIso {Y Z V : B} (f : Y ⟶ Z) {s₂ t₂ : Z ⟶ V} (e : s₂ ≅ t₂) :
    tensorLeftIso₂₂ W (whiskerLeftIso f e) =
      whiskerLeftIso (𝟙 W ⊗ₘ f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e)) := by
  ext
  simp only [tensorLeftIso₂₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeftIso_hom]
  rw [tensorLeft_map₂_whiskerLeft_weak]
  simp

/-- The pseudofunctor's 2-cell `𝟙 W ⊗ e` on a three-letter word, through the split-letter form `tensorLeftIso₃₃`. -/
theorem map₂Iso_eq_tensorLeftIso₃₃ {Y Z V U Z' U' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ U} {s₃ : U ⟶ V} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ U'}
    {t₃ : U' ⟶ V} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e) =
      (tensorLeftComp₃ W s₁ s₂ s₃).symm ≪≫ tensorLeftIso₃₃ W e ≪≫ tensorLeftComp₃ W t₁ t₂ t₃ := by
  ext
  simp [tensorLeftIso₃₃]

/-- The whiskered counit of a composite (`compCounit₂`) is the composite of the whiskered counits, the letters re-split by the
tensorators (the counit twin of `whiskerLeftEquivUnit_compUnit₂`). -/
theorem whiskerLeftEquivCounit_compCounit₂ {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    whiskerLeftEquivCounit W (compCounit₂ ε₁ ε₂) =
      whiskerLeftIso (𝟙 W ⊗ₘ (t₂ ≫ t₁)) (tensorLeftComp W s₁ s₂).symm ≪≫
        whiskerRightIso (tensorLeftComp W t₂ t₁).symm ((𝟙 W ⊗ₘ s₁) ≫ (𝟙 W ⊗ₘ s₂)) ≪≫
        compCounit₂ (whiskerLeftEquivCounit W ε₁) (whiskerLeftEquivCounit W ε₂) := by
  have h1 : compCounit₂ ε₁ ε₂ = (compUnit₂ ε₂.symm ε₁.symm).symm := by
    have := compCounit₂_symm_symm_eq ε₂.symm ε₁.symm
    simpa only [Iso.symm_symm_eq] using this
  have h2 : (whiskerLeftEquivUnit W ε₁.symm).symm = whiskerLeftEquivCounit W ε₁ := by
    rw [← whiskerLeftEquivCounit_symm_eq, Iso.symm_symm_eq]
  have h3 : (whiskerLeftEquivUnit W ε₂.symm).symm = whiskerLeftEquivCounit W ε₂ := by
    rw [← whiskerLeftEquivCounit_symm_eq, Iso.symm_symm_eq]
  have h4 : (compUnit₂ (whiskerLeftEquivUnit W ε₂.symm) (whiskerLeftEquivUnit W ε₁.symm)).symm =
      compCounit₂ (whiskerLeftEquivCounit W ε₁) (whiskerLeftEquivCounit W ε₂) := by
    rw [← compCounit₂_symm_symm_eq, h2, h3]
  rw [h1, whiskerLeftEquivCounit_symm_eq, whiskerLeftEquivUnit_compUnit₂, Iso.trans_symm, Iso.trans_symm, h4]
  ext
  simp

omit [MonoidalBicategoryWeak B] in
/-- Conjugating the inner letters of a composite counit: for `φ : s₂ ≅ s₂'`, `ψ : t₂ ≅ t₂'`,
`compCounit₂ ε₁ ((t₂ ◁ φ) ; (ψ ▷ s₂') ; ε₂)` is `((ψ ▷ t₁) ▷ (s₁ ⊙ s₂)) ; ((t₂' ⊙ t₁) ◁ (s₁ ◁ φ)) ; compCounit₂ ε₁ ε₂`
(`compCounit₂_conj` with the source letter conjugated too; one interchange). -/
theorem compCounit₂_conj_both {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ s₂' : b ⟶ c} {t₂ t₂' : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂' ≫ s₂' ≅ 𝟙 c) (φ : s₂ ≅ s₂') (ψ : t₂ ≅ t₂') :
    compCounit₂ ε₁ (whiskerLeftIso t₂ φ ≪≫ whiskerRightIso ψ s₂' ≪≫ ε₂) =
      whiskerRightIso (whiskerRightIso ψ t₁) (s₁ ≫ s₂) ≪≫ whiskerLeftIso (t₂' ≫ t₁) (whiskerLeftIso s₁ φ) ≪≫
        compCounit₂ ε₁ ε₂ := by
  ext
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (t₂ ◁ ((α_ t₁ s₁ s₂).inv ≫ ε₁.hom ▷ s₂ ≫ (λ_ s₂).hom ≫ φ.hom) ≫ ψ.hom ▷ s₂') ⊗≫ ε₂.hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ψ.hom ▷ (t₁ ≫ s₁ ≫ s₂) ≫ t₂' ◁ ((α_ t₁ s₁ s₂).inv ≫ ε₁.hom ▷ s₂ ≫ (λ_ s₂).hom ≫ φ.hom)) ⊗≫ ε₂.hom := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ψ.hom ▷ (t₁ ≫ s₁ ≫ s₂) ⊗≫ t₂' ◁ ((α_ t₁ s₁ s₂).inv ≫ (ε₁.hom ▷ s₂ ≫ 𝟙 b ◁ φ.hom) ≫ (λ_ s₂').hom) ⊗≫
          ε₂.hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ψ.hom ▷ (t₁ ≫ s₁ ≫ s₂) ⊗≫ t₂' ◁ ((α_ t₁ s₁ s₂).inv ≫ ((t₁ ≫ s₁) ◁ φ.hom ≫ ε₁.hom ▷ s₂') ≫ (λ_ s₂').hom) ⊗≫
          ε₂.hom := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- `χ₃ ; W(α⁻¹) ; χ⁻¹ ; (χ⁻¹ ▷ [r]) = α⁻¹` on the whiskered letters: the tensorators of the three-letter word against the
pseudofunctor's associator law (`tensorLeft_map₂_associator_inv`). -/
theorem tensorLeftComp₃_map₂_associator_inv {Y Z U V : B} (p : Y ⟶ Z) (q : Z ⟶ U) (r : U ⟶ V) :
    (tensorLeftComp₃ W p q r).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ p q r).inv) ≫
        (tensorLeftComp W (p ≫ q) r).inv ≫ (tensorLeftComp W p q).inv ▷ (𝟙 W ⊗ₘ r) =
      (α_ (𝟙 W ⊗ₘ p) (𝟙 W ⊗ₘ q) (𝟙 W ⊗ₘ r)).inv := by
  rw [tensorLeft_map₂_associator_inv]
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `χ₃ ; χ⁻¹ ; ([p] ◁ χ⁻¹) = 𝟙`: the three-letter tensorator cancelled by its two factors. -/
theorem tensorLeftComp₃_inv_cancel {Y Z U V : B} (p : Y ⟶ Z) (q : Z ⟶ U) (r : U ⟶ V) :
    (tensorLeftComp₃ W p q r).hom ≫ (tensorLeftComp W p (q ≫ r)).inv ≫ (𝟙 W ⊗ₘ p) ◁ (tensorLeftComp W q r).inv = 𝟙 _ := by
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv]

/-- **The whiskered counit of a three-letter frame**: for the frame `(a°⁻¹ ▷ v) ; compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)` of the words
`u₁ ⊙ u₂ ⊙ u₃` and `v₁ ⊙ v₂ ⊙ v₃` (the shape of the bundles and strands of `Weak.SyllepsisCounitForms`), `whiskerLeftEquivCounit W` of
it is the same frame on the whiskered letters `[u_i]`, `[v_i]` with the whiskered counits, the two words re-split by the tensorators
`tensorLeftComp₃`. -/
theorem whiskerLeftEquivCounit_frame₃ {A B₁ B₂ C : B} {u₁ : A ⟶ B₁} {u₂ : B₁ ⟶ B₂} {u₃ : B₂ ⟶ C} {v₁ : C ⟶ B₂} {v₂ : B₂ ⟶ B₁}
    {v₃ : B₁ ⟶ A} (ε₁ : u₃ ≫ v₁ ≅ 𝟙 B₂) (ε₂ : u₂ ≫ v₂ ≅ 𝟙 B₁) (ε₃ : u₁ ≫ v₃ ≅ 𝟙 A) :
    whiskerLeftEquivCounit W (whiskerRightIso (α_ u₁ u₂ u₃).symm (v₁ ≫ v₂ ≫ v₃) ≪≫ compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)) =
      whiskerRightIso (tensorLeftComp₃ W u₁ u₂ u₃).symm (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≪≫
        whiskerLeftIso ((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) (tensorLeftComp₃ W v₁ v₂ v₃).symm ≪≫
        (whiskerRightIso (α_ (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).symm ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≪≫
          compCounit₂ (whiskerLeftEquivCounit W ε₁)
            (compCounit₂ (whiskerLeftEquivCounit W ε₂) (whiskerLeftEquivCounit W ε₃))) := by
  rw [whiskerLeftEquivCounit_trans, tensorLeftIso₂₂_whiskerRightIso, whiskerLeftEquivCounit_compCounit₂,
    whiskerLeftEquivCounit_compCounit₂, compCounit₂_conj_both]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorLeftComp₃]
  rw [tensorLeft_map₂_associator_inv]
  calc _ = 𝟙 _ ⊗≫ ((tensorLeftComp W u₁ (u₂ ≫ u₃)).inv ≫ (𝟙 W ⊗ₘ u₁) ◁ (tensorLeftComp W u₂ u₃).inv) ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          (α_ (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          ((tensorLeftComp W u₁ u₂).hom ▷ (𝟙 W ⊗ₘ u₃)) ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          ((tensorLeftComp W (u₁ ≫ u₂) u₃).hom ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫
            (𝟙 W ⊗ₘ ((u₁ ≫ u₂) ≫ u₃)) ◁ (tensorLeftComp W v₁ (v₂ ≫ v₃)).inv) ⊗≫
          (tensorLeftComp W (u₁ ≫ u₂) u₃).inv ▷ ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ (v₂ ≫ v₃))) ⊗≫
          ((tensorLeftComp W u₁ u₂).inv ▷ (𝟙 W ⊗ₘ u₃)) ▷ ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ (v₂ ≫ v₃))) ⊗≫
          (((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂)) ≫ (𝟙 W ⊗ₘ u₃)) ◁ ((𝟙 W ⊗ₘ v₁) ◁ (tensorLeftComp W v₂ v₃).inv) ⊗≫
          (compCounit₂ (whiskerLeftEquivCounit W ε₁)
            (compCounit₂ (whiskerLeftEquivCounit W ε₂) (whiskerLeftEquivCounit W ε₃))).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp W u₁ (u₂ ≫ u₃)).inv ≫ (𝟙 W ⊗ₘ u₁) ◁ (tensorLeftComp W u₂ u₃).inv) ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          (α_ (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          (((tensorLeftComp W u₁ u₂).hom ▷ (𝟙 W ⊗ₘ u₃)) ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫
            ((𝟙 W ⊗ₘ (u₁ ≫ u₂)) ≫ (𝟙 W ⊗ₘ u₃)) ◁ (tensorLeftComp W v₁ (v₂ ≫ v₃)).inv) ⊗≫
          ((tensorLeftComp W (u₁ ≫ u₂) u₃).hom ≫ (tensorLeftComp W (u₁ ≫ u₂) u₃).inv) ▷
            ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ (v₂ ≫ v₃))) ⊗≫
          ((tensorLeftComp W u₁ u₂).inv ▷ (𝟙 W ⊗ₘ u₃)) ▷ ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ (v₂ ≫ v₃))) ⊗≫
          (((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂)) ≫ (𝟙 W ⊗ₘ u₃)) ◁ ((𝟙 W ⊗ₘ v₁) ◁ (tensorLeftComp W v₂ v₃).inv) ⊗≫
          (compCounit₂ (whiskerLeftEquivCounit W ε₁)
            (compCounit₂ (whiskerLeftEquivCounit W ε₂) (whiskerLeftEquivCounit W ε₃))).hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp W u₁ (u₂ ≫ u₃)).inv ≫ (𝟙 W ⊗ₘ u₁) ◁ (tensorLeftComp W u₂ u₃).inv) ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          (α_ (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          (((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂)) ≫ (𝟙 W ⊗ₘ u₃)) ◁ (tensorLeftComp W v₁ (v₂ ≫ v₃)).inv ⊗≫
          (((tensorLeftComp W u₁ u₂).hom ▷ (𝟙 W ⊗ₘ u₃)) ≫ ((tensorLeftComp W u₁ u₂).inv ▷ (𝟙 W ⊗ₘ u₃))) ▷
            ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ (v₂ ≫ v₃))) ⊗≫
          (((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂)) ≫ (𝟙 W ⊗ₘ u₃)) ◁ ((𝟙 W ⊗ₘ v₁) ◁ (tensorLeftComp W v₂ v₃).inv) ⊗≫
          (compCounit₂ (whiskerLeftEquivCounit W ε₁)
            (compCounit₂ (whiskerLeftEquivCounit W ε₂) (whiskerLeftEquivCounit W ε₃))).hom := by
        rw [Iso.hom_inv_id, Bicategory.id_whiskerRight, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp W u₁ (u₂ ≫ u₃)).inv ≫ (𝟙 W ⊗ₘ u₁) ◁ (tensorLeftComp W u₂ u₃).inv) ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
          ((α_ (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫
            (((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂)) ≫ (𝟙 W ⊗ₘ u₃)) ◁
              ((tensorLeftComp W v₁ (v₂ ≫ v₃)).inv ≫ (𝟙 W ⊗ₘ v₁) ◁ (tensorLeftComp W v₂ v₃).inv)) ⊗≫
          (compCounit₂ (whiskerLeftEquivCounit W ε₁)
            (compCounit₂ (whiskerLeftEquivCounit W ε₂) (whiskerLeftEquivCounit W ε₃))).hom := by
        rw [hom_inv_whiskerRight, Bicategory.id_whiskerRight]; bicategory
    _ = _ := by
        rw [← whisker_exchange]; bicategory

end Transport

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Whiskered

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- `ν_{X,Y⊗Z}` under `U_W ⊗ −` in the hexagon frame on the whiskered letters: `syllepsisHexRBundle X Y Z` with every letter `[−] = 𝟙 W ⊗ₘ (−)`
and every counit `whiskerLeftEquivCounit W (−)`. -/
def syllepsisHexRBundleW (W X Y Z : B) :
    ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X)) ≫
      ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ≅ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerLeftEquivCounit W (assocUnit Y Z X).symm)
      (compCounit₂ (whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))) (whiskerLeftEquivCounit W (assocUnit X Y Z).symm))

/-- The single-strand syllepses `U_Y ⊗ ν_{X,Z}`, `ν_{X,Y} ⊗ U_Z` under `U_W ⊗ −` in the frame on the whiskered letters:
`syllepsisHexRStrands X Y Z` whiskered. -/
def syllepsisHexRStrandsW (W X Y Z : B) :
    ((𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z))) ≫
      ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 W ⊗ₘ assocInv Y X Z) ≫ (𝟙 W ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z))) ≅ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerLeftEquivCounit W (whiskerLeftEquivCounit Y (syllepsis X Z)))
      (compCounit₂ (whiskerLeftEquivCounit W (assocUnit Y X Z).symm)
        (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis X Y) Z)))

/-- `ν_{X⊗Y,Z}` under `U_W ⊗ −` in the hexagon frame on the whiskered letters (`syllepsisHexSBundle X Y Z` whiskered). -/
def syllepsisHexSBundleW (W X Y Z : B) :
    ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) ≫
      ((𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ≅ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerLeftEquivCounit W (assocCounit Z X Y))
      (compCounit₂ (whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)) (whiskerLeftEquivCounit W (assocCounit X Y Z)))

/-- The single-strand syllepses `ν_{X,Z} ⊗ U_Y`, `U_X ⊗ ν_{Y,Z}` under `U_W ⊗ −` (`syllepsisHexSStrands X Y Z` whiskered). -/
def syllepsisHexSStrandsW (W X Y Z : B) :
    ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))) ≫
      ((𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc X Z Y) ≫ (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y))) ≅ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis X Z) Y))
      (compCounit₂ (whiskerLeftEquivCounit W (assocCounit X Z Y))
        (whiskerLeftEquivCounit W (whiskerLeftEquivCounit X (syllepsis Y Z))))

/-- The assembly behind both W-forms: from the W-free equation of the frames (as isomorphisms), its `whiskerLeftEquivCounit W` image re-split
into letters, the common splitting cancelled. Generic in the two hexagon cells `HR : P ≅ P'`, `HS : Q ≅ Q'` of three-letter words. -/
private theorem whiskered_assembly {A B₁ B₂ C A₁ A₂ : B} {u₁ : A ⟶ B₁} {u₂ : B₁ ⟶ B₂} {u₃ : B₂ ⟶ C}
    {u₁' : A ⟶ A₁} {u₂' : A₁ ⟶ A₂} {u₃' : A₂ ⟶ C} {v₁ : C ⟶ B₂} {v₂ : B₂ ⟶ B₁} {v₃ : B₁ ⟶ A}
    {v₁' : C ⟶ A₂} {v₂' : A₂ ⟶ A₁} {v₃' : A₁ ⟶ A}
    (HR : u₁ ≫ u₂ ≫ u₃ ≅ u₁' ≫ u₂' ≫ u₃') (HS : v₁ ≫ v₂ ≫ v₃ ≅ v₁' ≫ v₂' ≫ v₃')
    (ε₁ : u₃ ≫ v₁ ≅ 𝟙 B₂) (ε₂ : u₂ ≫ v₂ ≅ 𝟙 B₁) (ε₃ : u₁ ≫ v₃ ≅ 𝟙 A)
    (ε₁' : u₃' ≫ v₁' ≅ 𝟙 A₂) (ε₂' : u₂' ≫ v₂' ≅ 𝟙 A₁) (ε₃' : u₁' ≫ v₃' ≅ 𝟙 A)
    (E : whiskerRightIso HR (v₁ ≫ v₂ ≫ v₃) ≪≫ whiskerLeftIso (u₁' ≫ u₂' ≫ u₃') HS ≪≫
        (whiskerRightIso (α_ u₁' u₂' u₃').symm (v₁' ≫ v₂' ≫ v₃') ≪≫ compCounit₂ ε₁' (compCounit₂ ε₂' ε₃')) =
      whiskerRightIso (α_ u₁ u₂ u₃).symm (v₁ ≫ v₂ ≫ v₃) ≪≫ compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)) (W : B) :
    (tensorLeftIso₃₃ W HR).hom ▷ ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
      ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁ (tensorLeftIso₃₃ W HS).hom ≫
      (whiskerRightIso (α_ (𝟙 W ⊗ₘ u₁') (𝟙 W ⊗ₘ u₂') (𝟙 W ⊗ₘ u₃')).symm ((𝟙 W ⊗ₘ v₁') ≫ (𝟙 W ⊗ₘ v₂') ≫ (𝟙 W ⊗ₘ v₃')) ≪≫
        compCounit₂ (whiskerLeftEquivCounit W ε₁')
          (compCounit₂ (whiskerLeftEquivCounit W ε₂') (whiskerLeftEquivCounit W ε₃'))).hom =
    (whiskerRightIso (α_ (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).symm ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≪≫
        compCounit₂ (whiskerLeftEquivCounit W ε₁)
          (compCounit₂ (whiskerLeftEquivCounit W ε₂) (whiskerLeftEquivCounit W ε₃))).hom := by
  have hE := congrArg (whiskerLeftEquivCounit W) E
  rw [whiskerLeftEquivCounit_trans, whiskerLeftEquivCounit_trans, tensorLeftIso₂₂_whiskerRightIso,
    tensorLeftIso₂₂_whiskerLeftIso, map₂Iso_eq_tensorLeftIso₃₃, map₂Iso_eq_tensorLeftIso₃₃,
    whiskerLeftEquivCounit_frame₃, whiskerLeftEquivCounit_frame₃] at hE
  have h := congrArg Iso.hom hE
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← cancel_epi ((tensorLeftComp₃ W u₁ u₂ u₃).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫
    ((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ◁ (tensorLeftComp₃ W v₁ v₂ v₃).inv)]
  simp only [Category.assoc]
  rw [← h]
  symm
  calc _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ W u₁ u₂ u₃).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
        (tensorLeftIso₃₃ W HR).hom ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
        ((tensorLeftComp₃ W u₁' u₂' u₃').hom ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫
          (𝟙 W ⊗ₘ (u₁' ≫ u₂' ≫ u₃')) ◁
            ((tensorLeftComp₃ W v₁ v₂ v₃).inv ≫ (tensorLeftIso₃₃ W HS).hom ≫ (tensorLeftComp₃ W v₁' v₂' v₃').hom)) ⊗≫
        (tensorLeftComp₃ W u₁' u₂' u₃').inv ▷ (𝟙 W ⊗ₘ (v₁' ≫ v₂' ≫ v₃')) ⊗≫
        ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁ (tensorLeftComp₃ W v₁' v₂' v₃').inv ⊗≫
        (α_ (𝟙 W ⊗ₘ u₁') (𝟙 W ⊗ₘ u₂') (𝟙 W ⊗ₘ u₃')).inv ▷ ((𝟙 W ⊗ₘ v₁') ≫ (𝟙 W ⊗ₘ v₂') ≫ (𝟙 W ⊗ₘ v₃')) ⊗≫
        (compCounit₂ (whiskerLeftEquivCounit W ε₁')
          (compCounit₂ (whiskerLeftEquivCounit W ε₂') (whiskerLeftEquivCounit W ε₃'))).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ W u₁ u₂ u₃).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
        (tensorLeftIso₃₃ W HR).hom ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
        ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁
            ((tensorLeftComp₃ W v₁ v₂ v₃).inv ≫ (tensorLeftIso₃₃ W HS).hom ≫ (tensorLeftComp₃ W v₁' v₂' v₃').hom) ⊗≫
        ((tensorLeftComp₃ W u₁' u₂' u₃').hom ≫ (tensorLeftComp₃ W u₁' u₂' u₃').inv) ▷ (𝟙 W ⊗ₘ (v₁' ≫ v₂' ≫ v₃')) ⊗≫
        ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁ (tensorLeftComp₃ W v₁' v₂' v₃').inv ⊗≫
        (α_ (𝟙 W ⊗ₘ u₁') (𝟙 W ⊗ₘ u₂') (𝟙 W ⊗ₘ u₃')).inv ▷ ((𝟙 W ⊗ₘ v₁') ≫ (𝟙 W ⊗ₘ v₂') ≫ (𝟙 W ⊗ₘ v₃')) ⊗≫
        (compCounit₂ (whiskerLeftEquivCounit W ε₁')
          (compCounit₂ (whiskerLeftEquivCounit W ε₂') (whiskerLeftEquivCounit W ε₃'))).hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ W u₁ u₂ u₃).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
        ((tensorLeftIso₃₃ W HR).hom ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫
          ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁ (tensorLeftComp₃ W v₁ v₂ v₃).inv) ⊗≫
        ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁ (tensorLeftIso₃₃ W HS).hom ⊗≫
        ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁
          ((tensorLeftComp₃ W v₁' v₂' v₃').hom ≫ (tensorLeftComp₃ W v₁' v₂' v₃').inv) ⊗≫
        (α_ (𝟙 W ⊗ₘ u₁') (𝟙 W ⊗ₘ u₂') (𝟙 W ⊗ₘ u₃')).inv ▷ ((𝟙 W ⊗ₘ v₁') ≫ (𝟙 W ⊗ₘ v₂') ≫ (𝟙 W ⊗ₘ v₃')) ⊗≫
        (compCounit₂ (whiskerLeftEquivCounit W ε₁')
          (compCounit₂ (whiskerLeftEquivCounit W ε₂') (whiskerLeftEquivCounit W ε₃'))).hom := by
        rw [Iso.hom_inv_id, Bicategory.id_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ W u₁ u₂ u₃).inv ▷ (𝟙 W ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ⊗≫
        ((𝟙 W ⊗ₘ u₁) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ◁ (tensorLeftComp₃ W v₁ v₂ v₃).inv ⊗≫
        (tensorLeftIso₃₃ W HR).hom ▷ ((𝟙 W ⊗ₘ v₁) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ⊗≫
        ((𝟙 W ⊗ₘ u₁') ≫ (𝟙 W ⊗ₘ u₂') ≫ (𝟙 W ⊗ₘ u₃')) ◁ (tensorLeftIso₃₃ W HS).hom ⊗≫
        (α_ (𝟙 W ⊗ₘ u₁') (𝟙 W ⊗ₘ u₂') (𝟙 W ⊗ₘ u₃')).inv ▷ ((𝟙 W ⊗ₘ v₁') ≫ (𝟙 W ⊗ₘ v₂') ≫ (𝟙 W ⊗ₘ v₃')) ⊗≫
        (compCounit₂ (whiskerLeftEquivCounit W ε₁')
          (compCounit₂ (whiskerLeftEquivCounit W ε₂') (whiskerLeftEquivCounit W ε₃'))).hom := by
        rw [Iso.hom_inv_id, Bicategory.whiskerLeft_id, ← whisker_exchange]; bicategory
    _ = _ := by
        bicategory

/-- **Stay's axiom (2) in counit form, whiskered by `W`** (node `lem_syllepsis_hex_counit_form`, the W-form SW's region D1 consumes):
`syllepsis_hexR_counit_form X Y Z` under `U_W ⊗ −`, every letter whiskered — `U_W ⊗ ν_{X,Y⊗Z}` in the whiskered hexagon frame equals the
whiskered hexagons `W R_{X,Y,Z}`, `W S_{Y,Z,X}` (`tensorLeftIso₃₃`) and the whiskered single-strand syllepses `U_W ⊗ (U_Y ⊗ ν_{X,Z})`,
`U_W ⊗ (ν_{X,Y} ⊗ U_Z)`. A transport of the W-free form through the pseudofunctor `U_W ⊗ −` (`whiskered_assembly`). -/
theorem syllepsis_hexR_counit_form_whiskerLeft (W X Y Z : B) :
    (tensorLeftIso₃₃ W (hexR X Y Z)).hom ▷
        ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ≫
      ((𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z))) ◁
        (tensorLeftIso₃₃ W (hexS Y Z X)).hom ≫
      (syllepsisHexRStrandsW W X Y Z).hom = (syllepsisHexRBundleW W X Y Z).hom := by
  unfold syllepsisHexRStrandsW syllepsisHexRBundleW
  exact whiskered_assembly (hexR X Y Z) (hexS Y Z X) _ _ _ _ _ _
    (Iso.ext (by simpa [syllepsisHexRStrands, syllepsisHexRBundle] using syllepsis_hexR_counit_form X Y Z)) W

/-- **Stay's axiom (3) in counit form, whiskered by `W`**: `syllepsis_hexS_counit_form X Y Z` under `U_W ⊗ −` (the W-form for `ν_{X⊗Y,Z}`
split at `X ⊗ Y`; SW's region D1 at `R' ⊗ R`). -/
theorem syllepsis_hexS_counit_form_whiskerLeft (W X Y Z : B) :
    (tensorLeftIso₃₃ W (hexS X Y Z)).hom ▷
        ((𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ≫
      ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))) ◁
        (tensorLeftIso₃₃ W (hexR Z X Y)).hom ≫
      (syllepsisHexSStrandsW W X Y Z).hom = (syllepsisHexSBundleW W X Y Z).hom := by
  unfold syllepsisHexSStrandsW syllepsisHexSBundleW
  exact whiskered_assembly (hexS X Y Z) (hexR Z X Y) _ _ _ _ _ _
    (Iso.ext (by simpa [syllepsisHexSStrands, syllepsisHexSBundle] using syllepsis_hexS_counit_form X Y Z)) W

end Whiskered

end BraidedMonoidalBicategory

end Cattrace
