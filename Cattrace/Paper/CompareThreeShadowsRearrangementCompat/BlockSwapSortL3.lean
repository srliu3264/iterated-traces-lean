import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortRows
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# BlockSwapSortL3

Part (B) of `rcL_blockSwap_eq_sort`, steps 34–44 of `rcL_blockSwapOp` against the letters of the sorted word (BLOCKSWAP_BRIEF_*.md).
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

/-! ### Alignment (LEFT_HOLDER): the engine's whiskered brick against the flat framed letter

Each step `k` of `rcL_blockSwapOp` is `whiskerLeftIso^d (brick)`, the brick framed by associators over the rest of the word; the
sorted letter is `L•_I ◁ ((PRE ◁ (Σ ▷ SUF)) ▷ R_I)`. The brick is its letter in its own frame (`bss_castConj_*`, `castConj_sinkSrcSwapBelow_inv`);
merging the frames leaves two 1-cell equalities between the prefixes and between the suffixes, which the one-cell toolkit proves by `simp only`. -/

/-- `U_X ⊗ (U_Y ⊗ s)` then `a⁻¹` is `a⁻¹` then `U_{X⊗Y} ⊗ s` (`tensorHom_assoc_comp_assocInv` at `(U_X, U_Y, s)`, `bss_tensorIdLeft_eq`). -/
theorem bss_lh_assocInv_nested_slide (X Y : B) {Z W : B} (s : Z ⟶ W) :
    (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ assocInv X Y W = assocInv X Y Z ≫ (𝟙 (X ⊗ Y) ⊗ₘ s) := by
  rw [tensorHom_assoc_comp_assocInv, bss_tensorIdLeft_eq]

theorem bss_lh_assocInv_nested_slide_assoc (X Y : B) {Z W V : B} (s : Z ⟶ W) (g : (X ⊗ Y) ⊗ W ⟶ V) :
    (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ (assocInv X Y W ≫ g) = assocInv X Y Z ≫ ((𝟙 (X ⊗ Y) ⊗ₘ s) ≫ g) := by
  rw [← Category.assoc, bss_lh_assocInv_nested_slide, Category.assoc]

/-- The engine's nested source event `U_X ⊗ (R•_Y ; (U_Y ⊗ s))` then `a⁻¹` is `R•_{X⊗Y} ; (U_{X⊗Y} ⊗ s)` (the unitors and the
associator are `eqToHom`s). -/
theorem bss_lh_runitInv_nested_slide (X Y : B) {Z : B} (s : unitObj B ⟶ Z) :
    (𝟙 X ⊗ₘ (runitInv Y ≫ (𝟙 Y ⊗ₘ s))) ≫ assocInv X Y Z = runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s) := by
  rw [← bss_tensorLeftComp_eq, Category.assoc, bss_lh_assocInv_nested_slide, ← Category.assoc]
  congr 1
  simp only [runitInv_eqToHom, id_tensorHom_eqToHom, assocInv_eqToHom, eqToHom_trans]

theorem bss_lh_runitInv_nested_slide_assoc (X Y : B) {Z V : B} (s : unitObj B ⟶ Z) (g : (X ⊗ Y) ⊗ Z ⟶ V) :
    (𝟙 X ⊗ₘ (runitInv Y ≫ (𝟙 Y ⊗ₘ s))) ≫ (assocInv X Y Z ≫ g) = runitInv (X ⊗ Y) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ s) ≫ g) := by
  rw [← Category.assoc, bss_lh_runitInv_nested_slide, Category.assoc]

/-- The unitors of `I` agree (`lunit_eqToHom`, `runit_eqToHom`), and so do their inverses. -/
theorem bss_lh_runit_unit_eq_lunit : runit (unitObj B) = lunit (unitObj B) := by
  rw [lunit_eqToHom, runit_eqToHom]

theorem bss_lh_runitInv_unit_eq_lunitInv : runitInv (unitObj B) = lunitInv (unitObj B) := by
  rw [lunitInv_eqToHom, runitInv_eqToHom]

/-- `id_tensorHom_comp_lunit` under a tail. -/
theorem bss_lh_id_tensorHom_comp_lunit_assoc {X X' Z : B} (f : X ⟶ X') (g : X' ⟶ Z) :
    (𝟙 (unitObj B) ⊗ₘ f) ≫ (lunit X' ≫ g) = lunit X ≫ (f ≫ g) := by
  rw [← Category.assoc, id_tensorHom_comp_lunit, Category.assoc]

/-- **Alignment.** The engine's brick `(α_)⁻¹ ; brick ▷ rest ; α_` under the merged prefix `Lpre` is a cast-conjugate of the flat
`m ◁ ((PRE ◁ (σ ▷ SUF)) ▷ T)` as soon as the brick is its letter `σ` in the frame `a ◁ (− ▷ ℓ)` (`hb`) and the two contexts agree
as 1-cells (`hu`: the prefixes, `hv`: the suffixes). -/
theorem bss_lh_align {X Y Y₂ Y₂' Y₂'' Z Z' Zr Zℓ W : B} {m : X ⟶ Y} {PRE : Y ⟶ Z} {s t : Z ⟶ Z'} {σ : s ⟶ t} {SUF : Z' ⟶ Zr}
    {T : Zr ⟶ W} {Lpre : X ⟶ Y₂} {a : Y₂ ⟶ Z} {ℓ : Z' ⟶ Zℓ} {rest : Zℓ ⟶ W} {p₁ : Y₂ ⟶ Y₂'} {q₁ : Y₂' ⟶ Zℓ} {p₂ : Y₂ ⟶ Y₂''}
    {q₂ : Y₂'' ⟶ Zℓ} {brick : p₁ ≫ q₁ ⟶ p₂ ≫ q₂} (hb : CastConj (a ◁ (σ ▷ ℓ)) brick) (hu : m ≫ PRE = Lpre ≫ a)
    (hv : SUF ≫ T = ℓ ≫ rest) :
    CastConj (m ◁ ((PRE ◁ (σ ▷ SUF)) ▷ T)) (Lpre ◁ ((α_ p₁ q₁ rest).inv ≫ brick ▷ rest ≫ (α_ p₂ q₂ rest).hom)) := by
  have h1 := rcL_castConj_merge3 m PRE σ SUF T
  have h2 := rcL_castConj_merge3 Lpre a σ ℓ rest
  have h3 : CastConj (Lpre ◁ ((a ◁ (σ ▷ ℓ)) ▷ rest)) (Lpre ◁ ((α_ p₁ q₁ rest).inv ≫ brick ▷ rest ≫ (α_ p₂ q₂ rest).hom)) :=
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_right (hb.whiskerRight rest) (IsCastIso.associator _ _ _))).whiskerLeft Lpre
  have h4 : CastConj ((m ≫ PRE) ◁ (σ ▷ (SUF ≫ T))) ((Lpre ≫ a) ◁ (σ ▷ (ℓ ≫ rest))) :=
    CastConj.whiskerLeft_congr hu (CastConj.whiskerRight_congr (CastConj.refl σ) hv)
  exact h3.trans (h2.trans (CastConj.of_both h1 h4))

/-- The same for a bare brick at the end of the word (no rest, no associators; step 34): the flat letter has no suffix. -/
theorem bss_lh_align0 {X Y Y₂ Z Z' W : B} {m : X ⟶ Y} {PRE : Y ⟶ Z} {s t : Z ⟶ Z'} {σ : s ⟶ t} {T : Z' ⟶ W} {Lpre : X ⟶ Y₂}
    {a : Y₂ ⟶ Z} {ℓ : Z' ⟶ W} {b₁ b₂ : Y₂ ⟶ W} {brick : b₁ ⟶ b₂} (hb : CastConj (a ◁ (σ ▷ ℓ)) brick) (hu : m ≫ PRE = Lpre ≫ a)
    (hv : T = ℓ) :
    CastConj (m ◁ ((PRE ◁ σ) ▷ T)) (Lpre ◁ brick) := by
  have h1 : CastConj ((m ≫ PRE) ◁ (σ ▷ T)) (m ◁ ((PRE ◁ σ) ▷ T)) :=
    ((rcL_castConj_whisker_assoc PRE σ T).whiskerLeft m).trans (CastConj.whiskerLeft_whiskerLeft m PRE (σ ▷ T))
  have h2 : CastConj ((Lpre ≫ a) ◁ (σ ▷ ℓ)) (Lpre ◁ brick) :=
    (hb.whiskerLeft Lpre).trans (CastConj.whiskerLeft_whiskerLeft Lpre a (σ ▷ ℓ))
  have h4 : CastConj ((m ≫ PRE) ◁ (σ ▷ T)) ((Lpre ≫ a) ◁ (σ ▷ ℓ)) :=
    CastConj.whiskerLeft_congr hu (CastConj.whiskerRight_congr (CastConj.refl σ) hv)
  exact h2.trans (CastConj.of_both h1 h4)

/-! ### The eleven steps -/

/-- Step 34 (`C2` past `Ex`.): the sorted letter `Σ_{C2,Ex}` against the engine cell `(bare)` (depth 13). -/
theorem bss_step34 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual))) ◁ (blockInterchange d.coevDual d.ev).hom) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep34 d M N P).hom := by
  unfold rcLblockSwapOpStep34
  simp only [whiskerLeftIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align0 (bss_castConj_sinkTopEmptyPast d.coevDual d.ev) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · exact bss_lh_runit_unit_eq_lunit

/-- Step 35 (`C2` past `b`.): the sorted letter `Σ_{C2,b}` against the engine cell `sinkBottomPast` (depth 12). -/
theorem bss_step35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((blockInterchange d.coevDual (braid A d.dual)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep35 d M N P).hom := by
  unfold rcLblockSwapOpStep35
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit]

/-- Step 36 (`C2` past `Ed`.): the sorted letter `Σ_{C2,Ed}` against the engine cell `sinkBottomPast` (depth 11). -/
theorem bss_step36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((blockInterchange d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep36 d M N P).hom := by
  unfold rcLblockSwapOpStep36
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 37 (`C2` past `Cc`.): the sorted letter `Σ_{C2,Cc}` against the engine cell `sinkBottomPast` (depth 10). -/
theorem bss_step37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((blockInterchange d.coevDual (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep37 d M N P).hom := by
  unfold rcLblockSwapOpStep37
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 38 (`C2` past `N`.): the sorted letter `Σ_{C2,N}` against the engine cell `sinkBottomPast` (depth 9). -/
theorem bss_step38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((blockInterchange d.coevDual (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep38 d M N P).hom := by
  unfold rcLblockSwapOpStep38
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 39 (`C2` past `Ca`.): the sorted letter `Σ_{C2,Ca}` against the engine cell `sinkBottomPast` (depth 8). -/
theorem bss_step39 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((blockInterchange d.coevDual (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep39 d M N P).hom := by
  unfold rcLblockSwapOpStep39
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 40 (`C2` past `Eb`.): the sorted letter `Σ_{C2,Eb}` against the engine cell `sinkBottomPast` (depth 7). -/
theorem bss_step40 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((blockInterchange d.coevDual (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep40 d M N P).hom := by
  unfold rcLblockSwapOpStep40
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 41 (`C2` past `E6`.): the sorted letter `Σ_{C2,E6}` against the engine cell `sinkBottomPast` (depth 6). -/
theorem bss_step41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((blockInterchange d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep41 d M N P).hom := by
  unfold rcLblockSwapOpStep41
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 42 (`C2` past `C5`.): the sorted letter `Σ_{C2,C5}` against the engine cell `sinkBottomPast` (depth 5). -/
theorem bss_step42 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((blockInterchange d.coevDual (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep42 d M N P).hom := by
  unfold rcLblockSwapOpStep42
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 43 (`C2` past `M`.): the sorted letter `Σ_{C2,M}` against the engine cell `sinkBottomPast` (depth 4). -/
theorem bss_step43 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ◁ ((blockInterchange d.coevDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep43 d M N P).hom := by
  unfold rcLblockSwapOpStep43
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_castConj_sinkBottomPast d.coevDual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_runitInv_nested_slide,
      bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

/-- Step 44 (the sink `C2` past the bottom source `C1` of its rest (`sinkSrcSwapBelow` backwards).): the sorted letter `Σ_{C2,C1}` against the engine cell `sinkSrcSwapBelow` (depth 3). -/
theorem bss_step44 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B))) ◁ ((blockInterchange d.coevDual d.coev).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep44 d M N P).hom := by
  unfold rcLblockSwapOpStep44
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (castConj_sinkSrcSwapBelow_inv d.coevDual d.coev) ?_ ?_
  · simp only [Category.assoc]
    simp only [bss_runitInv_slide, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_runit_unit_eq_lunit, id_tensorHom_comp_lunit, bss_lh_id_tensorHom_comp_lunit_assoc]

end

end TwoDualizableData

end Cattrace
