import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits
import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# BlockSwapSortRows: the shared tools of part (B) of `rcL_blockSwap_eq_sort` (G3 RESIDUES, 2026-10-31; BLOCKSWAP_BRIEF_*.md)

The four engine swap bricks of the block swap that have Σ rows (`srcBottomPast`, `sinkBottomPast`, `srcEmptyPast`, `sinkTopEmptyPast`;
NecklaceSigma.Swaps, SinkSlideTopEmpty) as cast-conjugates (`CastConj`, NecklaceSigma.Erase) of their interchanger letter in the brick's own
frame — the two empty-stacking bricks are RESIDUE_R's landed `castConj_sinkSrcSwapAbove` / `castConj_sinkSrcSwapBelow_inv`
(…CompatRight.BlockSwapSigma, cited). Then the one-cell equalities that move the unit and associator 1-cells of the engine's nested words into the
flat spelling of the sorted word (quasistrict: every naturality cell is a cast, so its endpoints are equal 1-cells; the unnesting cells'
equalities are the landed `topInsertUnnest_src_eq_tgt`, `topPairUnnest_src_eq_tgt`, the associator's `tensorHom_assoc_comp_assoc`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-! ### The four rowed bricks as cast-conjugates of their letters (in the brick's own frame) -/

theorem bss_castConj_srcBottomPast {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    CastConj (lunitInv R ◁ ((blockInterchange S E).hom ▷ assoc z₁ z₂ R')) (srcBottomPast S E).hom := by
  rw [srcBottomPast_hom_eq_sigma]
  cast_conj
  all_goals kit_closure

theorem bss_castConj_sinkBottomPast {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    CastConj (assocInv y₁ y₂ R ◁ ((blockInterchange F E).hom ▷ lunit R')) (sinkBottomPast F E).hom := by
  rw [sinkBottomPast_hom_eq_sigma]
  cast_conj
  all_goals kit_closure

theorem bss_castConj_srcEmptyPast {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv (unitObj B) ◁ ((blockInterchange S' S).hom ▷ assoc z₁ z₂ Z)) (srcEmptyPast S S').hom := by
  rw [srcEmptyPast_hom_eq_sigma]
  cast_conj
  all_goals kit_closure

theorem bss_castConj_sinkTopEmptyPast {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    CastConj (assocInv y₁ y₂ R ◁ ((blockInterchange F E).hom ▷ lunit (unitObj B))) (sinkTopEmptyPast F E).hom := by
  rw [sinkTopEmptyPast_hom_eq_sigma]
  cast_conj
  all_goals kit_closure

/-! ### One-cell equalities: the engine's nested unit/associator bookkeeping against the flat spelling (every naturality cell is a cast) -/

/-- The endpoint equality carried by a cast iso. -/
theorem bss_eq_of_isCastIso {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) : f = g := h.choose

theorem bss_lunitInv_slide {X Y : B} (f : X ⟶ Y) : f ≫ lunitInv Y = lunitInv X ≫ (𝟙 (unitObj B) ⊗ₘ f) :=
  bss_eq_of_isCastIso (xqs_isCast_lunitInvNaturality f)

theorem bss_lunitInv_slide_assoc {X Y Z : B} (f : X ⟶ Y) (g : unitObj B ⊗ Y ⟶ Z) :
    f ≫ (lunitInv Y ≫ g) = lunitInv X ≫ ((𝟙 (unitObj B) ⊗ₘ f) ≫ g) := by
  rw [← Category.assoc, bss_lunitInv_slide, Category.assoc]

theorem bss_runitInv_slide {X Y : B} (f : X ⟶ Y) : f ≫ runitInv Y = runitInv X ≫ (f ⊗ₘ 𝟙 (unitObj B)) :=
  bss_eq_of_isCastIso (xqs_isCast_runitInvNaturality f)

theorem bss_runitInv_slide_assoc {X Y Z : B} (f : X ⟶ Y) (g : Y ⊗ unitObj B ⟶ Z) :
    f ≫ (runitInv Y ≫ g) = runitInv X ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ g) := by
  rw [← Category.assoc, bss_runitInv_slide, Category.assoc]

theorem bss_runit_slide {X Y : B} (f : X ⟶ Y) : runit X ≫ f = (f ⊗ₘ 𝟙 (unitObj B)) ≫ runit Y :=
  (bss_eq_of_isCastIso (isCast_runitNat f)).symm

theorem bss_runit_slide_assoc {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    runit X ≫ (f ≫ g) = (f ⊗ₘ 𝟙 (unitObj B)) ≫ (runit Y ≫ g) := by
  rw [← Category.assoc, bss_runit_slide, Category.assoc]

theorem bss_lunit_slide {X Y : B} (f : X ⟶ Y) : lunit X ≫ f = (𝟙 (unitObj B) ⊗ₘ f) ≫ lunit Y :=
  (bss_eq_of_isCastIso (isCast_lunitNat f)).symm

theorem bss_lunit_slide_assoc {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lunit X ≫ (f ≫ g) = (𝟙 (unitObj B) ⊗ₘ f) ≫ (lunit Y ≫ g) := by
  rw [← Category.assoc, bss_lunit_slide, Category.assoc]

theorem bss_tensorIdLeft_eq (X Y : B) {Z W : B} (s : Z ⟶ W) : (𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s = 𝟙 (X ⊗ Y) ⊗ₘ s :=
  bss_eq_of_isCastIso (isCast_tensorIdLeft X Y s)

/-- The associator slides past a nested event: `a ; (U_X ⊗ (U_Y ⊗ s)) = (U_{X⊗Y} ⊗ s) ; a` (`tensorHom_assoc_comp_assoc` at `(U_X, U_Y, s)`). -/
theorem bss_assoc_nested_slide (X Y : B) {Z W : B} (s : Z ⟶ W) :
    assoc X Y Z ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) = (𝟙 (X ⊗ Y) ⊗ₘ s) ≫ assoc X Y W := by
  rw [← bss_tensorIdLeft_eq X Y s, tensorHom_assoc_comp_assoc]

theorem bss_assoc_nested_slide_assoc (X Y : B) {Z W V : B} (s : Z ⟶ W) (g : X ⊗ (Y ⊗ W) ⟶ V) :
    assoc X Y Z ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ g) = (𝟙 (X ⊗ Y) ⊗ₘ s) ≫ (assoc X Y W ≫ g) := by
  rw [← Category.assoc, bss_assoc_nested_slide, Category.assoc]

theorem bss_tensorLeftComp_eq (X : B) {Y Z W : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) = 𝟙 X ⊗ₘ (s₁ ≫ s₂) :=
  bss_eq_of_isCastIso (isCast_tensorLeftComp X s₁ s₂)

theorem bss_tensorRightComp_eq {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) = (s₁ ≫ s₂) ⊗ₘ 𝟙 W :=
  bss_eq_of_isCastIso (isCast_tensorRightComp s₁ s₂ W)

end

end MonoidalBicategory

end Cattrace
