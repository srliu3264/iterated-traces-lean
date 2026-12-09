import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortRows
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortL3
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# BlockSwapSortL4

Part (B) of `rcL_blockSwap_eq_sort`, steps 23–33 of `rcL_blockSwapOp` against the letters of the sorted word (BLOCKSWAP_BRIEF_*.md).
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

/-! ### The depth law as cast-conjugacies (LEFT_HOLDER)

The engine carries `P` as `Σ_{P, U_{A*} ⊗ sᵢ}` (the event nested under `A*`); the sorted letter is `Σ_{P ⊗ U_{A*}, sᵢ}`. The depth law
`blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj` (QuasistrictInterchangerLaws (D-iii)) relates them by `eqToHom` conjugation; read
with `assocInv_eqToHom` / `assoc_eqToHom` it is the frame `a⁻¹ ◁ (− ▷ a)` of `bss_lh_align`. At the ends of `S'` the nested event carries
its unitor (`(U_{A*} ⊗ E) ; R_{A*}` at step 23, `R•_{A*} ; (U_{A*} ⊗ C)` at step 33): `blockInterchange_comp_right_castConj` splits it and
`Σ_{P, R_{A*}}`, `Σ_{P, R•_{A*}}` are casts. The alignment lemma and the one-cell helpers are those of `BlockSwapSortL3`. -/

/-- The depth law as a cast-conjugacy: `Σ_{f ⊗ U_Z, k}` in the frame `a⁻¹ ◁ (− ▷ a)` is `Σ_{f, U_Z ⊗ k}`. -/
theorem bss_lh_depth {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    CastConj (assocInv X Z Y ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ assoc X' Z Y')) (blockInterchange f (𝟙 Z ⊗ₘ k)).hom := by
  have hx : CastConj ((eqToHom (tensorObj_assoc X Z Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y'))
      (blockInterchange f (𝟙 Z ⊗ₘ k)).hom := by
    refine ⟨(interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k).symm, interchanger_tensorHom_id_id_tensorHom_src_eq f Z k, ?_⟩
    rw [blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hy : CastConj ((eqToHom (tensorObj_assoc X Z Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y'))
      ((assocInv X Z Y ◁ (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom) ▷ assoc X' Z Y') :=
    CastConj.whiskerRight_congr (CastConj.whiskerLeft_congr (assocInv_eqToHom X Z Y).symm (CastConj.refl _)) (assoc_eqToHom X' Z Y').symm
  exact (CastConj.of_both hy hx).trans (rcL_castConj_whisker_assoc _ _ _)

/-- `a_{X,Y,I} ; (U_X ⊗ R_Y) = R_{X⊗Y}` (all three are `eqToHom`s). -/
theorem bss_lh_assoc_runit (X Y : B) : assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ runit Y) = runit (X ⊗ Y) := by
  simp only [assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom, eqToHom_trans]

theorem bss_lh_assoc_runit_assoc (X Y : B) {V : B} (g : X ⊗ Y ⟶ V) :
    assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ runit Y) ≫ g) = runit (X ⊗ Y) ≫ g := by
  rw [← Category.assoc, bss_lh_assoc_runit]

/-- `(U_X ⊗ R•_Y) ; a⁻¹_{X,Y,I} = R•_{X⊗Y}`. -/
theorem bss_lh_runitInv_assocInv (X Y : B) : (𝟙 X ⊗ₘ runitInv Y) ≫ assocInv X Y (unitObj B) = runitInv (X ⊗ Y) := by
  simp only [assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans]

/-- The engine's nested sink event `U_X ⊗ ((U_Y ⊗ s) ; R_Y)` after `a` is `(U_{X⊗Y} ⊗ s) ; R_{X⊗Y}`. -/
theorem bss_lh_assoc_sink_nested (X Y : B) {Z : B} (s : Z ⟶ unitObj B) :
    assoc X Y Z ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ s) ≫ runit Y)) = (𝟙 (X ⊗ Y) ⊗ₘ s) ≫ runit (X ⊗ Y) := by
  rw [id_tensorHom_comp, ← Category.assoc, bss_assoc_nested_slide, Category.assoc, bss_lh_assoc_runit]

theorem bss_lh_assoc_sink_nested_assoc (X Y : B) {Z V : B} (s : Z ⟶ unitObj B) (g : X ⊗ Y ⟶ V) :
    assoc X Y Z ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ s) ≫ runit Y)) ≫ g) = (𝟙 (X ⊗ Y) ⊗ₘ s) ≫ (runit (X ⊗ Y) ≫ g) := by
  rw [← Category.assoc, bss_lh_assoc_sink_nested, Category.assoc]

/-- Step 23's brick: the nested event carries `R_Z`; `Σ_{f, (U_Z ⊗ k) ; R_Z}` is the flat letter in the frame
`a⁻¹ ◁ (− ▷ (a ; (U_{X'} ⊗ R_Z)))` (`blockInterchange_comp_right_castConj`, `Σ_{f, R_Z}` a cast). -/
theorem bss_lh_depth_runit {X X' Y : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ unitObj B) :
    CastConj (assocInv X Z Y ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ (assoc X' Z (unitObj B) ≫ (𝟙 X' ⊗ₘ runit Z))))
      (blockInterchange f ((𝟙 Z ⊗ₘ k) ≫ runit Z)).hom := by
  have h₁ := CastConj.blockInterchange_comp_right_castConj f (𝟙 Z ⊗ₘ k) (runit Z)
  have h₂ : CastConj ((blockInterchange f (𝟙 Z ⊗ₘ k)).hom ▷ (𝟙 X' ⊗ₘ runit Z))
      ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ◁ (blockInterchange f (runit Z)).hom ≫
        (α_ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) (f ⊗ₘ 𝟙 (Z ⊗ unitObj B)) (𝟙 X' ⊗ₘ runit Z)).inv ≫
        (blockInterchange f (𝟙 Z ⊗ₘ k)).hom ▷ (𝟙 X' ⊗ₘ runit Z)) :=
    CastConj.comp_left (IsCast.whiskerLeft _ (isCast_blockInterchange_runit_snd f Z))
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _))
  have h₄ := (bss_lh_depth f Z k).whiskerRight (𝟙 X' ⊗ₘ runit Z)
  have h₅ : CastConj (assocInv X Z Y ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ (assoc X' Z (unitObj B) ≫ (𝟙 X' ⊗ₘ runit Z))))
      ((assocInv X Z Y ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ assoc X' Z (unitObj B))) ▷ (𝟙 X' ⊗ₘ runit Z)) :=
    (rcL_castConj_whisker_assoc _ _ _).trans ((rcL_castConj_whiskerRight_whiskerRight _ _ _).whiskerLeft _)
  exact (h₁.trans h₂).trans (h₄.trans h₅)

/-- Step 33's brick: the nested event carries `R•_Z`; `Σ_{f, R•_Z ; (U_Z ⊗ k)}` is the flat letter in the frame
`R•_{X⊗Z} ◁ (− ▷ a)` (`blockInterchange_comp_right_castConj`, `Σ_{f, R•_Z}` a cast, `bss_lh_runitInv_assocInv`). -/
theorem bss_lh_depth_runitInv {X X' Y' : B} (f : X ⟶ X') (Z : B) (k : unitObj B ⟶ Y') :
    CastConj (runitInv (X ⊗ Z) ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ assoc X' Z Y'))
      (blockInterchange f (runitInv Z ≫ (𝟙 Z ⊗ₘ k))).hom := by
  have h₁ := CastConj.blockInterchange_comp_right_castConj f (runitInv Z) (𝟙 Z ⊗ₘ k)
  have h₂ : CastConj ((𝟙 X ⊗ₘ runitInv Z) ◁ (blockInterchange f (𝟙 Z ⊗ₘ k)).hom)
      ((𝟙 X ⊗ₘ runitInv Z) ◁ (blockInterchange f (𝟙 Z ⊗ₘ k)).hom ≫
        (α_ (𝟙 X ⊗ₘ runitInv Z) (f ⊗ₘ 𝟙 (Z ⊗ unitObj B)) (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k))).inv ≫
        (blockInterchange f (runitInv Z)).hom ▷ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k))) :=
    CastConj.comp_right (CastConj.refl _)
      (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (isCast_blockInterchange_runitInv_snd f Z) _))
  have h₄ := (bss_lh_depth f Z k).whiskerLeft (𝟙 X ⊗ₘ runitInv Z)
  have h₅ := CastConj.whiskerLeft_whiskerLeft (𝟙 X ⊗ₘ runitInv Z) (assocInv X Z (unitObj B))
    ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ assoc X' Z Y')
  exact CastConj.of_both (CastConj.whiskerLeft_congr (bss_lh_runitInv_assocInv X Z) (CastConj.refl _)) ((h₁.trans h₂).trans (h₄.trans h₅))

/-! ### The eleven steps -/

/-- Step 23 (`P` past `Ex`.): the sorted letter `Σ_{P,Ex}` against the engine cell `blockInterchange` (depth 12). -/
theorem bss_step23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) d.ev).hom ▷ ((d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep23 d M N P).hom := by
  unfold rcLblockSwapOpStep23
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth_runit P d.dual d.ev) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [bss_lh_assoc_runit, bss_runit_slide]

/-- Step 24 (`P` past `b`.): the sorted letter `Σ_{P,b}` against the engine cell `blockInterchange` (depth 11). -/
theorem bss_step24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (braid A d.dual)).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep24 d M N P).hom := by
  unfold rcLblockSwapOpStep24
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 25 (`P` past `Ed`.): the sorted letter `Σ_{P,Ed}` against the engine cell `blockInterchange` (depth 10). -/
theorem bss_step25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep25 d M N P).hom := by
  unfold rcLblockSwapOpStep25
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 26 (`P` past `Cc`.): the sorted letter `Σ_{P,Cc}` against the engine cell `blockInterchange` (depth 9). -/
theorem bss_step26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep26 d M N P).hom := by
  unfold rcLblockSwapOpStep26
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 27 (`P` past `N`.): the sorted letter `Σ_{P,N}` against the engine cell `blockInterchange` (depth 8). -/
theorem bss_step27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep27 d M N P).hom := by
  unfold rcLblockSwapOpStep27
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 28 (`P` past `Ca`.): the sorted letter `Σ_{P,Ca}` against the engine cell `blockInterchange` (depth 7). -/
theorem bss_step28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep28 d M N P).hom := by
  unfold rcLblockSwapOpStep28
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 29 (`P` past `Eb`.): the sorted letter `Σ_{P,Eb}` against the engine cell `blockInterchange` (depth 6). -/
theorem bss_step29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep29 d M N P).hom := by
  unfold rcLblockSwapOpStep29
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 30 (`P` past `E6`.): the sorted letter `Σ_{P,E6}` against the engine cell `blockInterchange` (depth 5). -/
theorem bss_step30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep30 d M N P).hom := by
  unfold rcLblockSwapOpStep30
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide, bss_lh_assocInv_nested_slide_assoc,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 31 (`P` past `C5`.): the sorted letter `Σ_{P,C5}` against the engine cell `blockInterchange` (depth 4). -/
theorem bss_step31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep31 d M N P).hom := by
  unfold rcLblockSwapOpStep31
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_assocInv_nested_slide,
      bss_lh_runitInv_nested_slide_assoc, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 32 (`P` past `M`.): the sorted letter `Σ_{P,M}` against the engine cell `blockInterchange` (depth 3). -/
theorem bss_step32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep32 d M N P).hom := by
  unfold rcLblockSwapOpStep32
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth P d.dual _) ?_ ?_
  · simp only [Category.assoc, bss_lh_runitInv_nested_slide,
      bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

/-- Step 33 (`P` past `C1`.): the sorted letter `Σ_{P,C1}` against the engine cell `blockInterchange` (depth 2). -/
theorem bss_step33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ◁ ((blockInterchange (P ⊗ₘ 𝟙 d.dual) d.coev).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep33 d M N P).hom := by
  unfold rcLblockSwapOpStep33
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  refine bss_lh_align (bss_lh_depth_runitInv P d.dual d.coev) ?_ ?_
  · simp only [Category.assoc]
    simp only [bss_runitInv_slide, bss_runitInv_slide_assoc, bss_lh_runitInv_unit_eq_lunitInv]
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, bss_lh_assoc_sink_nested_assoc,
      bss_runit_slide]

end

end TwoDualizableData

end Cattrace
