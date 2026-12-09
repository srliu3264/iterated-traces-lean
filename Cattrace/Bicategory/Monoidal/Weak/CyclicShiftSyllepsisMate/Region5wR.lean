import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker

/-!
# Region 5wR of the lower mate identity: the ν-forms of Stay's sylleptic axioms whiskered on the RIGHT by a 0-cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; design `lean/.sandbox/G1/direct_plans/CS/DESIGN57.md` §7.2; G1 hand CR,
2026-11-18). The letter-for-letter mirror, through `− ⊗ U_W` in place of `U_W ⊗ −`, of G4 hand SW's kit part 4
`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker` (`syllepsis_hexR/hexS_counit_form_whiskerLeft`): the syllepsis of a tensor
product under `− ⊗ U_W`, `whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W`, split by the hexagons `tensorRightIso₃₃ (hexR X Y Z) W`,
`tensorRightIso₃₃ (hexS Y Z X) W` into `whiskerRightEquivCounit (−) W` of the single-strand syllepses, every letter of the frame a whiskered
letter `(−) ⊗ₘ 𝟙 W` — `syllepsis_hexR_counit_form_whiskerRight`, and the S mirror `syllepsis_hexS_counit_form_whiskerRight`. In the chain of
regions 6a–6d the right form is needed once, at `(X, Y, Z, W) = (R, S', S, R')` (S-form: Λ_L¹'s `whiskerRightEquivCounit (syllepsis (R ⊗ S') S) R'`,
KitL's last cell); the left forms of 6c/6d are SW's landed `…_whiskerLeft`.

The proof is SW's transport with the slot exchanged: the generic section mirrors the nine bricks of the left module over
`[MonoidalBicategoryWeak B]` — `tensorRightIso₂₂`, `whiskerRightEquivCounit_trans₂₂`, `tensorRightIso₂₂_whiskerRightIso`,
`tensorRightIso₂₂_whiskerLeftIso`, `map₂Iso_eq_tensorRightIso₃₃`, `whiskerRightEquivCounit_compCounit₂`, `tensorRightComp₃_map₂_associator_inv`,
`whiskerRightEquivCounit_frame₃` (the right twin of `tensorLeftComp₃_inv_cancel` is the landed `merge3_split`,
`Weak.ThreeBlockOpenings.SortBotLevelsBoxesTail`, not restated) — from the landed right-handed primitives `tensorRightComp`, `tensorRightComp₃`,
`tensorRightIso₃₃` (`Struct`), `tensorRight_map₂_whiskerLeft_weak`, `tensorRight_map₂_whiskerRight_weak` (`Weak.ThreeBlockCells.TensorSlotLift`),
`tensorRight_map₂_associator_inv` (`Weak.ThreeBlockCells.TensorSlotPasting`), `whiskerRightEquivUnit_compUnit₂`
(`Weak.ThreeBlockCells.TensorMapCompUnit`), `whiskerRightEquivCounit_symm_eq` (`Weak.ThreeBlockCells.FullMateDemate`), and SW's generic
`compCounit₂_conj_both`; then the assembly and the four whiskered frames `syllepsisHexR/SBundleWR`, `syllepsisHexR/SStrandsWR (X Y Z W)` (the
whiskering object LAST, as in `tensorRightComp s₁ s₂ W` and `whiskerRightEquivCounit ε W`), on the six-factor words grouped `(3) ≫ (3)` as in
the left forms.

Conventions as in the kit: `[u] := u ⊗ₘ 𝟙 W`, `χ := tensorRightComp − − W`, `χ₃ := tensorRightComp₃ − − − W`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section TransportRight

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A 2-isomorphism `e : s₁ ≫ s₂ ≅ t₁ ≫ t₂` whiskered on the right by the 0-cell `W` (Stay's "`e W`"): `e ⊗ 𝟙 W` conjugated by the
tensorators `tensorRightComp`, between the composites of the whiskered letters (the right twin of `tensorLeftIso₂₂`). -/
def tensorRightIso₂₂ {Y Z V Z' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ V} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ V} (e : s₁ ≫ s₂ ≅ t₁ ≫ t₂) (W : B) :
    (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) ≅ (t₁ ⊗ₘ 𝟙 W) ≫ (t₂ ⊗ₘ 𝟙 W) :=
  tensorRightComp s₁ s₂ W ≪≫ (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp t₁ t₂ W).symm

/-- The right-whiskered counit of `e ≪≫ ε` is `e W` followed by the right-whiskered counit of `ε` (the right twin of
`whiskerLeftEquivCounit_trans`; the quasistrict `whiskerRightEquivCounit_trans` of `SlotUnitForms/JumpXiStretch` is in `whiskerNatRight` form). -/
theorem whiskerRightEquivCounit_trans₂₂ {Y Z Z' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ Y} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ Y}
    (e : s₁ ≫ s₂ ≅ t₁ ≫ t₂) (ε : t₁ ≫ t₂ ≅ 𝟙 Y) (W : B) :
    whiskerRightEquivCounit (e ≪≫ ε) W = tensorRightIso₂₂ e W ≪≫ whiskerRightEquivCounit ε W := by
  ext
  simp only [whiskerRightEquivCounit, tensorRightIso₂₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- `(e ▷ g) W = (e W) ▷ [g]`. -/
theorem tensorRightIso₂₂_whiskerRightIso {Y Z V : B} {s₁ t₁ : Y ⟶ Z} (e : s₁ ≅ t₁) (g : Z ⟶ V) (W : B) :
    tensorRightIso₂₂ (whiskerRightIso e g) W =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))) (g ⊗ₘ 𝟙 W) := by
  ext
  simp only [tensorRightIso₂₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerRightIso_hom]
  rw [tensorRight_map₂_whiskerRight_weak]
  simp

/-- `(f ◁ e) W = [f] ◁ (e W)`. -/
theorem tensorRightIso₂₂_whiskerLeftIso {Y Z V : B} (f : Y ⟶ Z) {s₂ t₂ : Z ⟶ V} (e : s₂ ≅ t₂) (W : B) :
    tensorRightIso₂₂ (whiskerLeftIso f e) W =
      whiskerLeftIso (f ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))) := by
  ext
  simp only [tensorRightIso₂₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeftIso_hom]
  rw [tensorRight_map₂_whiskerLeft_weak]
  simp

/-- The pseudofunctor's 2-cell `e ⊗ 𝟙 W` on a three-letter word, through the split-letter form `tensorRightIso₃₃`. -/
theorem map₂Iso_eq_tensorRightIso₃₃ {Y Z V U Z' U' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ U} {s₃ : U ⟶ V} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ U'}
    {t₃ : U' ⟶ V} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) (W : B) :
    (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W))) =
      (tensorRightComp₃ s₁ s₂ s₃ W).symm ≪≫ tensorRightIso₃₃ e W ≪≫ tensorRightComp₃ t₁ t₂ t₃ W := by
  ext
  simp [tensorRightIso₃₃]

/-- The right-whiskered counit of a composite (`compCounit₂`) is the composite of the right-whiskered counits, the letters re-split by
the tensorators (the right twin of `whiskerLeftEquivCounit_compCounit₂`; from `whiskerRightEquivUnit_compUnit₂`). -/
theorem whiskerRightEquivCounit_compCounit₂ {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) (W : B) :
    whiskerRightEquivCounit (compCounit₂ ε₁ ε₂) W =
      whiskerLeftIso ((t₂ ≫ t₁) ⊗ₘ 𝟙 W) (tensorRightComp s₁ s₂ W).symm ≪≫
        whiskerRightIso (tensorRightComp t₂ t₁ W).symm ((s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W)) ≪≫
        compCounit₂ (whiskerRightEquivCounit ε₁ W) (whiskerRightEquivCounit ε₂ W) := by
  have h1 : compCounit₂ ε₁ ε₂ = (compUnit₂ ε₂.symm ε₁.symm).symm := by
    have := compCounit₂_symm_symm_eq ε₂.symm ε₁.symm
    simpa only [Iso.symm_symm_eq] using this
  have h2 : (whiskerRightEquivUnit ε₁.symm W).symm = whiskerRightEquivCounit ε₁ W := by
    rw [← whiskerRightEquivCounit_symm_eq, Iso.symm_symm_eq]
  have h3 : (whiskerRightEquivUnit ε₂.symm W).symm = whiskerRightEquivCounit ε₂ W := by
    rw [← whiskerRightEquivCounit_symm_eq, Iso.symm_symm_eq]
  have h4 : (compUnit₂ (whiskerRightEquivUnit ε₂.symm W) (whiskerRightEquivUnit ε₁.symm W)).symm =
      compCounit₂ (whiskerRightEquivCounit ε₁ W) (whiskerRightEquivCounit ε₂ W) := by
    rw [← compCounit₂_symm_symm_eq, h2, h3]
  rw [h1, whiskerRightEquivCounit_symm_eq, whiskerRightEquivUnit_compUnit₂, Iso.trans_symm, Iso.trans_symm, h4]
  ext
  simp

/-- `χ₃ ; (α⁻¹) W ; χ⁻¹ ; (χ⁻¹ ▷ [r]) = α⁻¹` on the right-whiskered letters: the tensorators of the three-letter word against the
pseudofunctor's associator law (`tensorRight_map₂_associator_inv`). -/
theorem tensorRightComp₃_map₂_associator_inv {Y Z U V : B} (p : Y ⟶ Z) (q : Z ⟶ U) (r : U ⟶ V) (W : B) :
    (tensorRightComp₃ p q r W).hom ≫ (tensorFun B).map₂ ((α_ p q r).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (p ≫ q) r W).inv ≫ (tensorRightComp p q W).inv ▷ (r ⊗ₘ 𝟙 W) =
      (α_ (p ⊗ₘ 𝟙 W) (q ⊗ₘ 𝟙 W) (r ⊗ₘ 𝟙 W)).inv := by
  rw [tensorRight_map₂_associator_inv]
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- **The right-whiskered counit of a three-letter frame**: for the frame `(a°⁻¹ ▷ v) ; compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)` of the words
`u₁ ⊙ u₂ ⊙ u₃` and `v₁ ⊙ v₂ ⊙ v₃` (the shape of the bundles and strands of `Weak.SyllepsisCounitForms`), `whiskerRightEquivCounit − W` of
it is the same frame on the whiskered letters `[u_i]`, `[v_i]` with the whiskered counits, the two words re-split by the tensorators
`tensorRightComp₃` (the right twin of `whiskerLeftEquivCounit_frame₃`). -/
theorem whiskerRightEquivCounit_frame₃ {A B₁ B₂ C : B} {u₁ : A ⟶ B₁} {u₂ : B₁ ⟶ B₂} {u₃ : B₂ ⟶ C} {v₁ : C ⟶ B₂} {v₂ : B₂ ⟶ B₁}
    {v₃ : B₁ ⟶ A} (ε₁ : u₃ ≫ v₁ ≅ 𝟙 B₂) (ε₂ : u₂ ≫ v₂ ≅ 𝟙 B₁) (ε₃ : u₁ ≫ v₃ ≅ 𝟙 A) (W : B) :
    whiskerRightEquivCounit (whiskerRightIso (α_ u₁ u₂ u₃).symm (v₁ ≫ v₂ ≫ v₃) ≪≫ compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)) W =
      whiskerRightIso (tensorRightComp₃ u₁ u₂ u₃ W).symm ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso ((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W) ≫ (u₃ ⊗ₘ 𝟙 W)) (tensorRightComp₃ v₁ v₂ v₃ W).symm ≪≫
        (whiskerRightIso (α_ (u₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W)).symm ((v₁ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₃ ⊗ₘ 𝟙 W)) ≪≫
          compCounit₂ (whiskerRightEquivCounit ε₁ W)
            (compCounit₂ (whiskerRightEquivCounit ε₂ W) (whiskerRightEquivCounit ε₃ W))) := by
  rw [whiskerRightEquivCounit_trans₂₂, tensorRightIso₂₂_whiskerRightIso, whiskerRightEquivCounit_compCounit₂,
    whiskerRightEquivCounit_compCounit₂, compCounit₂_conj_both]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorRightComp₃]
  rw [tensorRight_map₂_associator_inv]
  calc _ = 𝟙 _ ⊗≫ ((tensorRightComp u₁ (u₂ ≫ u₃) W).inv ≫ (u₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp u₂ u₃ W).inv) ▷
            ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          (α_ (u₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W)).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          ((tensorRightComp u₁ u₂ W).hom ▷ (u₃ ⊗ₘ 𝟙 W)) ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          ((tensorRightComp (u₁ ≫ u₂) u₃ W).hom ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≫
            (((u₁ ≫ u₂) ≫ u₃) ⊗ₘ 𝟙 W) ◁ (tensorRightComp v₁ (v₂ ≫ v₃) W).inv) ⊗≫
          (tensorRightComp (u₁ ≫ u₂) u₃ W).inv ▷ ((v₁ ⊗ₘ 𝟙 W) ≫ ((v₂ ≫ v₃) ⊗ₘ 𝟙 W)) ⊗≫
          ((tensorRightComp u₁ u₂ W).inv ▷ (u₃ ⊗ₘ 𝟙 W)) ▷ ((v₁ ⊗ₘ 𝟙 W) ≫ ((v₂ ≫ v₃) ⊗ₘ 𝟙 W)) ⊗≫
          (((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W)) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ ((v₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp v₂ v₃ W).inv) ⊗≫
          (compCounit₂ (whiskerRightEquivCounit ε₁ W)
            (compCounit₂ (whiskerRightEquivCounit ε₂ W) (whiskerRightEquivCounit ε₃ W))).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp u₁ (u₂ ≫ u₃) W).inv ≫ (u₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp u₂ u₃ W).inv) ▷
            ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          (α_ (u₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W)).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          (((tensorRightComp u₁ u₂ W).hom ▷ (u₃ ⊗ₘ 𝟙 W)) ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≫
            (((u₁ ≫ u₂) ⊗ₘ 𝟙 W) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ (tensorRightComp v₁ (v₂ ≫ v₃) W).inv) ⊗≫
          ((tensorRightComp (u₁ ≫ u₂) u₃ W).hom ≫ (tensorRightComp (u₁ ≫ u₂) u₃ W).inv) ▷
            ((v₁ ⊗ₘ 𝟙 W) ≫ ((v₂ ≫ v₃) ⊗ₘ 𝟙 W)) ⊗≫
          ((tensorRightComp u₁ u₂ W).inv ▷ (u₃ ⊗ₘ 𝟙 W)) ▷ ((v₁ ⊗ₘ 𝟙 W) ≫ ((v₂ ≫ v₃) ⊗ₘ 𝟙 W)) ⊗≫
          (((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W)) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ ((v₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp v₂ v₃ W).inv) ⊗≫
          (compCounit₂ (whiskerRightEquivCounit ε₁ W)
            (compCounit₂ (whiskerRightEquivCounit ε₂ W) (whiskerRightEquivCounit ε₃ W))).hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp u₁ (u₂ ≫ u₃) W).inv ≫ (u₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp u₂ u₃ W).inv) ▷
            ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          (α_ (u₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W)).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          (((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W)) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ (tensorRightComp v₁ (v₂ ≫ v₃) W).inv ⊗≫
          (((tensorRightComp u₁ u₂ W).hom ▷ (u₃ ⊗ₘ 𝟙 W)) ≫ ((tensorRightComp u₁ u₂ W).inv ▷ (u₃ ⊗ₘ 𝟙 W))) ▷
            ((v₁ ⊗ₘ 𝟙 W) ≫ ((v₂ ≫ v₃) ⊗ₘ 𝟙 W)) ⊗≫
          (((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W)) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ ((v₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp v₂ v₃ W).inv) ⊗≫
          (compCounit₂ (whiskerRightEquivCounit ε₁ W)
            (compCounit₂ (whiskerRightEquivCounit ε₂ W) (whiskerRightEquivCounit ε₃ W))).hom := by
        rw [Iso.hom_inv_id, Bicategory.id_whiskerRight, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp u₁ (u₂ ≫ u₃) W).inv ≫ (u₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp u₂ u₃ W).inv) ▷
            ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
          ((α_ (u₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W)).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≫
            (((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W)) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁
              ((tensorRightComp v₁ (v₂ ≫ v₃) W).inv ≫ (v₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp v₂ v₃ W).inv)) ⊗≫
          (compCounit₂ (whiskerRightEquivCounit ε₁ W)
            (compCounit₂ (whiskerRightEquivCounit ε₂ W) (whiskerRightEquivCounit ε₃ W))).hom := by
        rw [hom_inv_whiskerRight, Bicategory.id_whiskerRight]; bicategory
    _ = _ := by
        rw [← whisker_exchange]; bicategory

end TransportRight

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section WhiskeredRight

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- `ν_{X,Y⊗Z}` under `− ⊗ U_W` in the hexagon frame on the right-whiskered letters: `syllepsisHexRBundle X Y Z` with every letter
`[−] = (−) ⊗ₘ 𝟙 W` and every counit `whiskerRightEquivCounit (−) W` (the right twin of `syllepsisHexRBundleW`). -/
def syllepsisHexRBundleWR (X Y Z W : B) :
    ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (assoc Y Z X ⊗ₘ 𝟙 W)) ≫
      ((assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≅ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerRightEquivCounit (assocUnit Y Z X).symm W)
      (compCounit₂ (whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W) (whiskerRightEquivCounit (assocUnit X Y Z).symm W))

/-- The single-strand syllepses `U_Y ⊗ ν_{X,Z}`, `ν_{X,Y} ⊗ U_Z` under `− ⊗ U_W` in the frame on the right-whiskered letters
(`syllepsisHexRStrands X Y Z` whiskered; the right twin of `syllepsisHexRStrandsW`). -/
def syllepsisHexRStrandsWR (X Y Z W : B) :
    (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W)) ≫
      (((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 W) ≫ (assocInv Y X Z ⊗ₘ 𝟙 W) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≅ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerRightEquivCounit (whiskerLeftEquivCounit Y (syllepsis X Z)) W)
      (compCounit₂ (whiskerRightEquivCounit (assocUnit Y X Z).symm W)
        (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Y) Z) W))

/-- `ν_{X⊗Y,Z}` under `− ⊗ U_W` in the hexagon frame on the right-whiskered letters (`syllepsisHexSBundle X Y Z` whiskered; the right
twin of `syllepsisHexSBundleW`). -/
def syllepsisHexSBundleWR (X Y Z W : B) :
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W)) ≫
      ((assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≅ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerRightEquivCounit (assocCounit Z X Y) W)
      (compCounit₂ (whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W) (whiskerRightEquivCounit (assocCounit X Y Z) W))

/-- The single-strand syllepses `ν_{X,Z} ⊗ U_Y`, `U_X ⊗ ν_{Y,Z}` under `− ⊗ U_W` (`syllepsisHexSStrands X Y Z` whiskered; the right twin
of `syllepsisHexSStrandsW`). -/
def syllepsisHexSStrandsWR (X Y Z W : B) :
    (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫
      (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W)) ≅ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Z) Y) W)
      (compCounit₂ (whiskerRightEquivCounit (assocCounit X Z Y) W)
        (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) W))

/-- The assembly behind both right-whiskered forms: from the W-free equation of the frames (as isomorphisms), its
`whiskerRightEquivCounit − W` image re-split into letters, the common splitting cancelled (the right twin of SW's `whiskered_assembly`).
Generic in the two hexagon cells `HR : P ≅ P'`, `HS : Q ≅ Q'` of three-letter words. -/
private theorem whiskered_assembly_right {A B₁ B₂ C A₁ A₂ : B} {u₁ : A ⟶ B₁} {u₂ : B₁ ⟶ B₂} {u₃ : B₂ ⟶ C}
    {u₁' : A ⟶ A₁} {u₂' : A₁ ⟶ A₂} {u₃' : A₂ ⟶ C} {v₁ : C ⟶ B₂} {v₂ : B₂ ⟶ B₁} {v₃ : B₁ ⟶ A}
    {v₁' : C ⟶ A₂} {v₂' : A₂ ⟶ A₁} {v₃' : A₁ ⟶ A}
    (HR : u₁ ≫ u₂ ≫ u₃ ≅ u₁' ≫ u₂' ≫ u₃') (HS : v₁ ≫ v₂ ≫ v₃ ≅ v₁' ≫ v₂' ≫ v₃')
    (ε₁ : u₃ ≫ v₁ ≅ 𝟙 B₂) (ε₂ : u₂ ≫ v₂ ≅ 𝟙 B₁) (ε₃ : u₁ ≫ v₃ ≅ 𝟙 A)
    (ε₁' : u₃' ≫ v₁' ≅ 𝟙 A₂) (ε₂' : u₂' ≫ v₂' ≅ 𝟙 A₁) (ε₃' : u₁' ≫ v₃' ≅ 𝟙 A)
    (E : whiskerRightIso HR (v₁ ≫ v₂ ≫ v₃) ≪≫ whiskerLeftIso (u₁' ≫ u₂' ≫ u₃') HS ≪≫
        (whiskerRightIso (α_ u₁' u₂' u₃').symm (v₁' ≫ v₂' ≫ v₃') ≪≫ compCounit₂ ε₁' (compCounit₂ ε₂' ε₃')) =
      whiskerRightIso (α_ u₁ u₂ u₃).symm (v₁ ≫ v₂ ≫ v₃) ≪≫ compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)) (W : B) :
    (tensorRightIso₃₃ HR W).hom ▷ ((v₁ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₃ ⊗ₘ 𝟙 W)) ≫
      ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁ (tensorRightIso₃₃ HS W).hom ≫
      (whiskerRightIso (α_ (u₁' ⊗ₘ 𝟙 W) (u₂' ⊗ₘ 𝟙 W) (u₃' ⊗ₘ 𝟙 W)).symm ((v₁' ⊗ₘ 𝟙 W) ≫ (v₂' ⊗ₘ 𝟙 W) ≫ (v₃' ⊗ₘ 𝟙 W)) ≪≫
        compCounit₂ (whiskerRightEquivCounit ε₁' W)
          (compCounit₂ (whiskerRightEquivCounit ε₂' W) (whiskerRightEquivCounit ε₃' W))).hom =
    (whiskerRightIso (α_ (u₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W)).symm ((v₁ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₃ ⊗ₘ 𝟙 W)) ≪≫
        compCounit₂ (whiskerRightEquivCounit ε₁ W)
          (compCounit₂ (whiskerRightEquivCounit ε₂ W) (whiskerRightEquivCounit ε₃ W))).hom := by
  have hE : whiskerRightEquivCounit (whiskerRightIso HR (v₁ ≫ v₂ ≫ v₃) ≪≫ whiskerLeftIso (u₁' ≫ u₂' ≫ u₃') HS ≪≫
        (whiskerRightIso (α_ u₁' u₂' u₃').symm (v₁' ≫ v₂' ≫ v₃') ≪≫ compCounit₂ ε₁' (compCounit₂ ε₂' ε₃'))) W =
      whiskerRightEquivCounit (whiskerRightIso (α_ u₁ u₂ u₃).symm (v₁ ≫ v₂ ≫ v₃) ≪≫ compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)) W := by
    rw [E]
  rw [whiskerRightEquivCounit_trans₂₂, whiskerRightEquivCounit_trans₂₂, tensorRightIso₂₂_whiskerRightIso,
    tensorRightIso₂₂_whiskerLeftIso, map₂Iso_eq_tensorRightIso₃₃, map₂Iso_eq_tensorRightIso₃₃,
    whiskerRightEquivCounit_frame₃, whiskerRightEquivCounit_frame₃] at hE
  have h := congrArg Iso.hom hE
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← cancel_epi ((tensorRightComp₃ u₁ u₂ u₃ W).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≫
    ((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ (tensorRightComp₃ v₁ v₂ v₃ W).inv)]
  simp only [Category.assoc]
  rw [← h]
  symm
  calc _ = 𝟙 _ ⊗≫ (tensorRightComp₃ u₁ u₂ u₃ W).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
        (tensorRightIso₃₃ HR W).hom ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
        ((tensorRightComp₃ u₁' u₂' u₃' W).hom ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≫
          ((u₁' ≫ u₂' ≫ u₃') ⊗ₘ 𝟙 W) ◁
            ((tensorRightComp₃ v₁ v₂ v₃ W).inv ≫ (tensorRightIso₃₃ HS W).hom ≫ (tensorRightComp₃ v₁' v₂' v₃' W).hom)) ⊗≫
        (tensorRightComp₃ u₁' u₂' u₃' W).inv ▷ ((v₁' ≫ v₂' ≫ v₃') ⊗ₘ 𝟙 W) ⊗≫
        ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁ (tensorRightComp₃ v₁' v₂' v₃' W).inv ⊗≫
        (α_ (u₁' ⊗ₘ 𝟙 W) (u₂' ⊗ₘ 𝟙 W) (u₃' ⊗ₘ 𝟙 W)).inv ▷ ((v₁' ⊗ₘ 𝟙 W) ≫ (v₂' ⊗ₘ 𝟙 W) ≫ (v₃' ⊗ₘ 𝟙 W)) ⊗≫
        (compCounit₂ (whiskerRightEquivCounit ε₁' W)
          (compCounit₂ (whiskerRightEquivCounit ε₂' W) (whiskerRightEquivCounit ε₃' W))).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ u₁ u₂ u₃ W).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
        (tensorRightIso₃₃ HR W).hom ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
        ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁
            ((tensorRightComp₃ v₁ v₂ v₃ W).inv ≫ (tensorRightIso₃₃ HS W).hom ≫ (tensorRightComp₃ v₁' v₂' v₃' W).hom) ⊗≫
        ((tensorRightComp₃ u₁' u₂' u₃' W).hom ≫ (tensorRightComp₃ u₁' u₂' u₃' W).inv) ▷ ((v₁' ≫ v₂' ≫ v₃') ⊗ₘ 𝟙 W) ⊗≫
        ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁ (tensorRightComp₃ v₁' v₂' v₃' W).inv ⊗≫
        (α_ (u₁' ⊗ₘ 𝟙 W) (u₂' ⊗ₘ 𝟙 W) (u₃' ⊗ₘ 𝟙 W)).inv ▷ ((v₁' ⊗ₘ 𝟙 W) ≫ (v₂' ⊗ₘ 𝟙 W) ≫ (v₃' ⊗ₘ 𝟙 W)) ⊗≫
        (compCounit₂ (whiskerRightEquivCounit ε₁' W)
          (compCounit₂ (whiskerRightEquivCounit ε₂' W) (whiskerRightEquivCounit ε₃' W))).hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ u₁ u₂ u₃ W).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
        ((tensorRightIso₃₃ HR W).hom ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ≫
          ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁ (tensorRightComp₃ v₁ v₂ v₃ W).inv) ⊗≫
        ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁ (tensorRightIso₃₃ HS W).hom ⊗≫
        ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁
          ((tensorRightComp₃ v₁' v₂' v₃' W).hom ≫ (tensorRightComp₃ v₁' v₂' v₃' W).inv) ⊗≫
        (α_ (u₁' ⊗ₘ 𝟙 W) (u₂' ⊗ₘ 𝟙 W) (u₃' ⊗ₘ 𝟙 W)).inv ▷ ((v₁' ⊗ₘ 𝟙 W) ≫ (v₂' ⊗ₘ 𝟙 W) ≫ (v₃' ⊗ₘ 𝟙 W)) ⊗≫
        (compCounit₂ (whiskerRightEquivCounit ε₁' W)
          (compCounit₂ (whiskerRightEquivCounit ε₂' W) (whiskerRightEquivCounit ε₃' W))).hom := by
        rw [Iso.hom_inv_id, Bicategory.id_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ u₁ u₂ u₃ W).inv ▷ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 W) ⊗≫
        ((u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W) ≫ (u₃ ⊗ₘ 𝟙 W)) ◁ (tensorRightComp₃ v₁ v₂ v₃ W).inv ⊗≫
        (tensorRightIso₃₃ HR W).hom ▷ ((v₁ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₃ ⊗ₘ 𝟙 W)) ⊗≫
        ((u₁' ⊗ₘ 𝟙 W) ≫ (u₂' ⊗ₘ 𝟙 W) ≫ (u₃' ⊗ₘ 𝟙 W)) ◁ (tensorRightIso₃₃ HS W).hom ⊗≫
        (α_ (u₁' ⊗ₘ 𝟙 W) (u₂' ⊗ₘ 𝟙 W) (u₃' ⊗ₘ 𝟙 W)).inv ▷ ((v₁' ⊗ₘ 𝟙 W) ≫ (v₂' ⊗ₘ 𝟙 W) ≫ (v₃' ⊗ₘ 𝟙 W)) ⊗≫
        (compCounit₂ (whiskerRightEquivCounit ε₁' W)
          (compCounit₂ (whiskerRightEquivCounit ε₂' W) (whiskerRightEquivCounit ε₃' W))).hom := by
        rw [Iso.hom_inv_id, Bicategory.whiskerLeft_id, ← whisker_exchange]; bicategory
    _ = _ := by
        bicategory

/-- **Stay's axiom (3) in counit form, whiskered on the right by `W`** (6c's one right need, at `(R, S', S, R')`):
`syllepsis_hexS_counit_form X Y Z` under `− ⊗ U_W`, every letter whiskered — `ν_{X⊗Y,Z} ⊗ U_W` in the whiskered hexagon frame equals the
whiskered hexagons `S_{X,Y,Z} W`, `R_{Z,X,Y} W` (`tensorRightIso₃₃`) and the whiskered single-strand syllepses `(ν_{X,Z} ⊗ U_Y) ⊗ U_W`,
`(U_X ⊗ ν_{Y,Z}) ⊗ U_W`. A transport of the W-free form through the pseudofunctor `− ⊗ U_W` (`whiskered_assembly_right`); the right twin
of SW's `syllepsis_hexS_counit_form_whiskerLeft`. -/
theorem syllepsis_hexS_counit_form_whiskerRight (X Y Z W : B) :
    (tensorRightIso₃₃ (hexS X Y Z) W).hom ▷
        ((assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≫
      (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ◁
        (tensorRightIso₃₃ (hexR Z X Y) W).hom ≫
      (syllepsisHexSStrandsWR X Y Z W).hom = (syllepsisHexSBundleWR X Y Z W).hom := by
  unfold syllepsisHexSStrandsWR syllepsisHexSBundleWR
  exact whiskered_assembly_right (hexS X Y Z) (hexR Z X Y) _ _ _ _ _ _
    (Iso.ext (by simpa [syllepsisHexSStrands, syllepsisHexSBundle] using syllepsis_hexS_counit_form X Y Z)) W

/-- **Stay's axiom (2) in counit form, whiskered on the right by `W`**: `syllepsis_hexR_counit_form X Y Z` under `− ⊗ U_W`, every letter
whiskered — `ν_{X,Y⊗Z} ⊗ U_W` in the whiskered hexagon frame equals the whiskered hexagons `R_{X,Y,Z} W`, `S_{Y,Z,X} W` and the whiskered
single-strand syllepses `(U_Y ⊗ ν_{X,Z}) ⊗ U_W`, `(ν_{X,Y} ⊗ U_Z) ⊗ U_W`; the right twin of SW's `syllepsis_hexR_counit_form_whiskerLeft`. -/
theorem syllepsis_hexR_counit_form_whiskerRight (X Y Z W : B) :
    (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷
        ((assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫
      (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W)) ◁
        (tensorRightIso₃₃ (hexS Y Z X) W).hom ≫
      (syllepsisHexRStrandsWR X Y Z W).hom = (syllepsisHexRBundleWR X Y Z W).hom := by
  unfold syllepsisHexRStrandsWR syllepsisHexRBundleWR
  exact whiskered_assembly_right (hexR X Y Z) (hexS Y Z X) _ _ _ _ _ _
    (Iso.ext (by simpa [syllepsisHexRStrands, syllepsisHexRBundle] using syllepsis_hexR_counit_form X Y Z)) W

end WhiskeredRight

end BraidedMonoidalBicategory

end Cattrace
