import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCore
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCells
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# The evaluation link, part L1 cells: the pre-braid identities behind `pre_link`

For `lem_three_block_openings_eval_link_pre` (EVAL_LINK_PLAN.md §5 (I)). `EvalLinkPre.lean` states `pre_link`; this module proves what it
needs, in four groups.

* **The slot calculus.** `splitCell W w w' θ` reads a 2-cell `θ : w.eval ⟶ w'.eval` between bracketed words of the strands in the slot
  `− ⊗ U_W` with the words split into their letters (`splitRight`): `split⁻¹ ; ⊗(θ ×ₘ 𝟙) ; split`. Its calculus (`splitCell_comp`,
  `_whiskerLeft`, `_whiskerRight`, `_assoc`, `_two`, `_eqToHom`) computes it letter by letter: the bottom route's slot cells (bc's `k9Gen`,
  `k10Gen`, `k11Gen`, the `tensorRightComp` sandwiches of `slotToCarried`) are the `splitCell`s of the seven cells of `closeInterchange`
  (`closeInterchange_hom_nested`, `splitCell_theta₁` … `splitCell_thetaEnd`), and `coreSplit_eq` chains them.
* **The S-word of the top.** `preTop_eq`; `assocInvNat_bcS_split` (the naturality of `a•` at `bcS P` is `slotCloseSplit`, three `k8Gen⁻¹`
  and a re-merge `M_S` of the three carried letters); `mergeS_eq`, `mergeS_whisker_theta₁` (`M_S` cancels against θ's first cell).
* **The prefix.** `pentRev` against `pentShiftLeft` by the mates along `a• ⊗ U_W ⊣ a ⊗ U_W` (`mate_counit_cancel`, `mate_of_mate_shift`,
  `pentShiftLeft_hom_mate`, `pentRev_hom_eq_pentShiftLeft`); `rebracketPre_inv_eq`; `k12Gen_hom_comp_cancel` (`k12Gen` against the bottom's
  S1); `tensorRightComp_hom_eq_mapComp_inv` (the bottom's `χ⁻¹ ; λ`).
* **The assembly.** Both routes in one normal form: `preBot_normal`, `preTop_link_eq`, `top_normal`, `normal_eq` (one whisker exchange of the
  `cB`-merges past the prefix rebracketing, and `prefixCell_eq`). `pre_link` is then
  `rw [preBot_normal, preTop_link_eq, top_normal]; exact normal_eq dR dS dP`.

Binders: the generic parts over `[MonoidalBicategoryStruct B]` (`splitCell`, the tensorator lemmas), `[MonoidalBicategoryWeak B]` (the
pentagonator mates) or a bare bicategory (the mate triangles); the datum-specific parts over `[SymmetricMonoidalBicategoryWeak B]`. No cast.
-/

universe w v u w₁ w₂ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-! ### Strand cells carried into the split slot `− ⊗ U_W`

A 2-cell `θ : w.eval ⟶ w'.eval` between bracketed words of the strands, read in the slot `− ⊗ U_W` with the words split into
their factors (`splitRight`): `splitCell W w w' θ = split⁻¹ ; ⊗(θ ×ₘ 𝟙) ; split`. The calculus below (`splitCell_comp`,
`_whiskerLeft`, `_whiskerRight`, `_assoc`, `_two`) computes it letter by letter: the bottom route's slot cells (bc's `k9Gen`,
`k10Gen`, `k11Gen`, the `tensorRightComp` sandwiches of `slotToCarried`) are `splitCell`s of the cells of `closeInterchange`. -/

/-- The cell `θ : w.eval ⟶ w'.eval` of the strands in the slot `− ⊗ U_W`, between the split words. -/
def splitCell (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) : wordR W w ⟶ wordR W w' :=
  (splitRight W w).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w').hom

theorem splitCell_of (W : B) {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    splitCell W (.of f) (.of g) θ = (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) := by
  simp only [splitCell, splitRight_of]
  erw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

theorem splitCell_id (W : B) {X Y : B} (w : Word X Y) : splitCell W w w (𝟙 w.eval) = 𝟙 (wordR W w) := by
  simp only [splitCell]
  rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id, Category.id_comp, Iso.inv_hom_id]

theorem splitCell_comp (W : B) {X Y : B} (w w' w'' : Word X Y) (θ : w.eval ⟶ w'.eval) (θ' : w'.eval ⟶ w''.eval) :
    splitCell W w w'' (θ ≫ θ') = splitCell W w w' θ ≫ splitCell W w' w'' θ' := by
  have e : (tensorFun B).map₂ ((θ ≫ θ') ×ₘ 𝟙 (𝟙 W) : (w.eval ×ₘ 𝟙 W) ⟶ (w''.eval ×ₘ 𝟙 W)) =
      (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W) : (w.eval ×ₘ 𝟙 W) ⟶ (w'.eval ×ₘ 𝟙 W)) ≫
        (tensorFun B).map₂ (θ' ×ₘ 𝟙 (𝟙 W) : (w'.eval ×ₘ 𝟙 W) ⟶ (w''.eval ×ₘ 𝟙 W)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)
  simp only [splitCell, e, Category.assoc, Iso.hom_inv_id_assoc]

/-- A cell between the atomic words `w.eval`, `w'.eval` is the cell between the refined words, conjugated by the splits. -/
theorem splitCell_refine (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) :
    splitCell W (.of w.eval) (.of w'.eval) θ = (splitRight W w).hom ≫ splitCell W w w' θ ≫ (splitRight W w').inv := by
  simp only [splitCell, splitRight_of, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  erw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

theorem splitCell_whiskerLeft (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ w₂' : Word Y Z) (θ : w₂.eval ⟶ w₂'.eval) :
    splitCell W (.comp w₁ w₂) (.comp w₁ w₂') (w₁.eval ◁ θ) = wordR W w₁ ◁ splitCell W w₂ w₂' θ := by
  have h := splitRight_whiskerLeft W w₁ θ (splitCell W w₂ w₂' θ) (by simp [splitCell])
  unfold splitCell
  erw [h, Iso.inv_hom_id_assoc]
  rfl

/-- `tensorRightComp` as the inverse compositor followed by the unit twist: the two cells `χ⁻¹ ; λ` of the bottom route merge
`(f ⊗ U_W) ⊙ (g ⊗ U_W)` into `(f ⊙ g) ⊗ U_W`. -/
theorem tensorRightComp_hom_eq_mapComp_inv {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (tensorRightComp s₁ s₂ W).hom =
      ((tensorFun B).mapComp (s₁ ×ₘ 𝟙 W) (s₂ ×ₘ 𝟙 W)).inv ≫ (tensorFun B).map₂ (𝟙 (s₁ ≫ s₂) ×ₘ (λ_ (𝟙 W)).hom) := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- `k12Gen` followed by its two cells read backwards (the bottom route's `S1`) is the identity. -/
theorem k12Gen_hom_comp_cancel (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    (k12Gen A' A f W).hom ≫
      ((tensorIdRight (f ⊗ₘ 𝟙 A') A W).inv ▷ assocInv (Y ⊗ A') A W ≫ (assocInvNat (f ⊗ₘ 𝟙 A') (𝟙 A) (𝟙 W)).hom) = 𝟙 _ := by
  simp only [k12Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- `splitRight` against a 2-cell under `− ▷ w₂` in the box. -/
theorem splitRight_whiskerRight (W : B) {X Y Z : B} {w₁ w₁' : Word X Y} (w₂ : Word Y Z) (θ : w₁.eval ⟶ w₁'.eval)
    (θ' : wordR W w₁ ⟶ wordR W w₁')
    (h : (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w₁').hom = (splitRight W w₁).hom ≫ θ') :
    (tensorFun B).map₂ ((θ ▷ w₂.eval) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp w₁' w₂)).hom =
      (splitRight W (.comp w₁ w₂)).hom ≫ θ' ▷ wordR W w₂ :=
  wordSplitIso_whiskerRight (tensorRight W) θ θ' h w₂

theorem splitCell_whiskerRight (W : B) {X Y Z : B} (w₁ w₁' : Word X Y) (w₂ : Word Y Z) (θ : w₁.eval ⟶ w₁'.eval) :
    splitCell W (.comp w₁ w₂) (.comp w₁' w₂) (θ ▷ w₂.eval) = splitCell W w₁ w₁' θ ▷ wordR W w₂ := by
  have h := splitRight_whiskerRight W w₂ θ (splitCell W w₁ w₁' θ) (by simp [splitCell])
  unfold splitCell
  erw [h, Iso.inv_hom_id_assoc]
  rfl

theorem splitCell_assoc (W : B) {X Y Z V : B} (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    splitCell W (.comp (.comp w₁ w₂) w₃) (.comp w₁ (.comp w₂ w₃)) (α_ w₁.eval w₂.eval w₃.eval).hom =
      (α_ (wordR W w₁) (wordR W w₂) (wordR W w₃)).hom := by
  unfold splitCell
  erw [splitRight_assoc, Iso.inv_hom_id_assoc]

theorem splitCell_assoc_inv (W : B) {X Y Z V : B} (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    splitCell W (.comp w₁ (.comp w₂ w₃)) (.comp (.comp w₁ w₂) w₃) (α_ w₁.eval w₂.eval w₃.eval).inv =
      (α_ (wordR W w₁) (wordR W w₂) (wordR W w₃)).inv := by
  have h := splitCell_comp W (.comp (.comp w₁ w₂) w₃) (.comp w₁ (.comp w₂ w₃)) (.comp (.comp w₁ w₂) w₃)
    (α_ w₁.eval w₂.eval w₃.eval).hom (α_ w₁.eval w₂.eval w₃.eval).inv
  erw [Iso.hom_inv_id, splitCell_id, splitCell_assoc] at h
  have h' := congrArg (fun x => (α_ (wordR W w₁) (wordR W w₂) (wordR W w₃)).inv ≫ x) h
  erw [Category.comp_id, Iso.inv_hom_id_assoc] at h'
  exact h'.symm

/-- The split of a two-letter word is the tensorator `χ⁻¹`. -/
theorem splitRight_two (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    splitRight W (.comp (.of f) (.of g)) = (tensorRightComp f g W).symm := by
  ext
  rw [splitRight_comp_hom, splitRight_of, splitRight_of]
  erw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id]
  rfl

/-- A cell between two-letter words in the slot is bc's `tensorRightComp` sandwich. -/
theorem splitCell_two (W : B) {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (θ : f ≫ g ⟶ f' ≫ g') :
    splitCell W (.comp (.of f) (.of g)) (.comp (.of f') (.of g')) θ =
      (tensorRightComp f g W).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp f' g' W).inv := by
  unfold splitCell
  rw [splitRight_two, splitRight_two]
  rfl

/-- A cell out of a single letter in the slot: `⊗(θ ×ₘ 𝟙)` followed by the split of the target word. -/
theorem splitCell_of_left (W : B) {X Y : B} {f : X ⟶ Y} (w' : Word X Y) (θ : f ⟶ w'.eval) :
    splitCell W (.of f) w' θ = (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w').hom := by
  simp only [splitCell, splitRight_of]
  erw [Iso.refl_inv, Category.id_comp]
  rfl

/-- A cell into a single letter in the slot: the split of the source word, then `⊗(θ ×ₘ 𝟙)`. -/
theorem splitCell_of_right (W : B) {X Y : B} (w : Word X Y) {g : X ⟶ Y} (θ : w.eval ⟶ g) :
    splitCell W w (.of g) θ = (splitRight W w).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) := by
  simp only [splitCell, splitRight_of]
  erw [Iso.refl_hom, Category.comp_id]
  rfl

/-- A cell from two letters into one, in the slot: the tensorator, then `⊗(θ ×ₘ 𝟙)`. -/
theorem splitCell_two_of (W : B) {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (θ : f ≫ g ⟶ k) :
    splitCell W (.comp (.of f) (.of g)) (.of k) θ = (tensorRightComp f g W).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) := by
  unfold splitCell
  rw [splitRight_two, splitRight_of]
  erw [Iso.refl_hom, Category.comp_id]
  rfl

/-- `map₂` of a cast in the first slot is a cast. -/
theorem map₂_eqToHom_prod_id (W : B) {X Y : B} {f g : X ⟶ Y} (h : f = g) :
    (tensorFun B).map₂ (eqToHom h ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (g ×ₘ 𝟙 W)) =
      eqToHom (congrArg (fun k : X ⟶ Y => (tensorFun B).map (k ×ₘ 𝟙 W)) h) := by
  subst h
  simp only [eqToHom_refl]
  rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]

/-- A cast between two words with the same evaluation, in the slot: the re-split from one bracketing to the other. -/
theorem splitCell_eqToHom (W : B) {X Y : B} (w w' : Word X Y) (h : w.eval = w'.eval) :
    splitCell W w w' (eqToHom h) =
      (splitRight W w).inv ≫ eqToHom (congrArg (fun k : X ⟶ Y => (tensorFun B).map (k ×ₘ 𝟙 W)) h) ≫
        (splitRight W w').hom := by
  unfold splitCell
  rw [map₂_eqToHom_prod_id]

/-- `⊗(θ ×ₘ 𝟙)` for a cell between the words' composites, through `splitCell`. -/
theorem map₂_eq_splitCell (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) = (splitRight W w).hom ≫ splitCell W w w' θ ≫ (splitRight W w').inv := by
  simp [splitCell]

/-- The split of a right-nested three-letter word. -/
theorem splitRight_three_hom (W : B) {X Y Z V : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V) :
    (splitRight W (.comp (.of f) (.comp (.of g) (.of h)))).hom =
      (tensorRightComp f (g ≫ h) W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ (tensorRightComp g h W).inv := by
  rw [splitRight_comp_hom, splitRight_two, splitRight_of, Iso.symm_hom]
  erw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
  rfl

/-- The split of a right-nested four-letter word. -/
theorem splitRight_four_hom (W : B) {X Y Z V U : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V) (k : V ⟶ U) :
    (splitRight W (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom =
      (tensorRightComp f (g ≫ h ≫ k) W).inv ≫
        (f ⊗ₘ 𝟙 W) ◁ ((tensorRightComp g (h ≫ k) W).inv ≫ (g ⊗ₘ 𝟙 W) ◁ (tensorRightComp h k W).inv) := by
  rw [splitRight_comp_hom, splitRight_three_hom, splitRight_of]
  erw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
  rfl

/-- Splitting a three-factor word under `− ⊗ U_V` into its factors and merging it back is the identity. -/
theorem tensorRightComp_split₃_merge {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) (V : B) :
    (tensorRightComp s₁ (s₂ ≫ s₃) V).inv ≫ (s₁ ⊗ₘ 𝟙 V) ◁ (tensorRightComp s₂ s₃ V).inv ≫
        (tensorRightComp₃ s₁ s₂ s₃ V).hom = 𝟙 _ := by
  simp [tensorRightComp₃]

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- `preTop` with the P-word's split and merge cancelled: the naturality of `a•` at the S-word, then the tensorator
`tensorRightComp (U ⊗ bcS) bcP U_{R'}` (`χ⁻¹` and `λ`). -/
theorem preTop_eq :
    preTop dR dS dP =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷
            ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        𝟙 _ := by
  have h : preTop dR dS dP =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ◁
              (((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ≫
                (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv) ▷ braid R dR.dual ▷ dR.ev)) ≫
            ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷
              ((((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁
            ((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        𝟙 _ := by
    simp only [preTop, tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, tensorRightComp₃, whiskerLeftIso_hom]
    bicategory
  rw [h, whisker_exchange]
  have c := tensorRightComp_split₃_merge (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual
  calc _ = 𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷
            ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁
            ((((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ≫
                (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv) ≫
              (tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by rw [Category.assoc, c]; bicategory

/-- **S2 at the S-closing word.** The naturality of `a•_{Bx,−,R'}` at the three-factor word `blockClose dS P` (`a_{P,S',S} ⊙ (U_P ⊗ E'_S) ⊙ R_P`)
is bc's `slotCloseSplit` (the word split in the slot), the three `k8Gen⁻¹` of `slotToCarried` (`a•` past each factor), and the re-merge of the
three carried factors behind `a•_{Bx,W,R'}` (`assocInvNat_id_comp_id_hom` twice, the inner merge exchanged past the outer `a•`-move). -/
theorem assocInvNat_bcS_split :
    (assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom =
      (slotCloseSplit dR dS dP).hom ▷ assocInv (R ⊗ dP.dual) P dR.dual ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁
              ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
                (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
            (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
            (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ⊗≫
        𝟙 _ := by
  have e₁ := assocInvNat_id_comp_id_hom (X := R ⊗ dP.dual) (Z := dR.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)
  have e₂ := assocInvNat_id_comp_id_hom (X := R ⊗ dP.dual) (Z := dR.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)
  rw [e₂] at e₁
  erw [e₁, slotCloseSplit_hom]
  simp only [k8Gen, Iso.symm_inv]
  -- the inner merge (of the factors `U_P ⊗ E'_S`, `R_P`) exchanged past the outer `a•`-move at `a_{P,S',S}`
  have h : ∀ (m : ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual) ⟶
        (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) ⊗ₘ 𝟙 dR.dual),
      ((𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) dR.dual) ◁ m ≫
          (assocInvNat (𝟙 (R ⊗ dP.dual)) (assoc P dS.dual S) (𝟙 dR.dual)).hom ▷
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) ⊗ₘ 𝟙 dR.dual) =
        (assocInvNat (𝟙 (R ⊗ dP.dual)) (assoc P dS.dual S) (𝟙 dR.dual)).hom ▷
            (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ≫
          (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual)) ◁ m :=
    fun m => whisker_exchange (assocInvNat (𝟙 (R ⊗ dP.dual)) (assoc P dS.dual S) (𝟙 dR.dual)).hom m
  calc
    _ = ((tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ dP.dual)) ×ₘ (tensorRightComp (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P) dR.dual).inv) ≫
          (tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) (((𝟙 P ⊗ₘ dS.ev) ≫ runit P) ⊗ₘ 𝟙 dR.dual)).inv ≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ dP.dual)) ×ₘ (tensorRightComp (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).inv) ≫
              (tensorLeftComp (R ⊗ dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit P ⊗ₘ 𝟙 dR.dual)).inv)) ▷
          assocInv (R ⊗ dP.dual) P dR.dual ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInvNat (𝟙 (R ⊗ dP.dual)) (runit P) (𝟙 dR.dual)).hom ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (𝟙 P ⊗ₘ dS.ev) (𝟙 dR.dual)).hom ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (((𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) dR.dual) ◁
            ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
              (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
          (assocInvNat (𝟙 (R ⊗ dP.dual)) (assoc P dS.dual S) (𝟙 dR.dual)).hom ▷
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
            (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ⊗≫
        𝟙 _ := by
      bicategory
    _ = _ := by rw [h]; bicategory

/-! ### `closeInterchange` with its cells whiskered one letter at a time

The seven cells of θ (`closeInterchange`) between right-nested words of the strand letters, each whiskered letter by letter
(`bA ◁ bB ◁ bC ◁ …`) with the associator of `⊙` around its window only — the form the slot calculus `splitCell` computes. -/

/-- The cells of `closeInterchange dS dP`, whiskered one letter at a time between right-nested words (`bicategory`). -/
theorem closeInterchange_hom_nested :
    (closeInterchange dS dP).hom =
      -- c₁: the S-word split, then re-nested to the right
      ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ▷ blockClose dP R ≫
        (α_ (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))
          (blockClose dP R)).hom ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ◁ (α_ (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)
          (blockClose dP R)).hom) ≫
      -- c₂: the pentagonator at the slot's `a_{P,S',S}`, its four letters re-nested
      ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R) ≫
        (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom ≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁
          ((α_ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom ≫
          (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁
            (α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))
              ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom)) ≫
      -- c₃: `k16Gen` on the window `a_{Bx,P,S'⊗S} ⊙ (U ⊗ (U ⊗ E'_S))`
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁
        ((α_ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).inv ≫
          (k16Gen (R ⊗ dP.dual) P dS.ev).hom ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R) ≫
          (α_ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B))
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom) ≫
      -- c₄: the triangle `rightTwoUnitor⁻¹` on the window `a_{Bx,P,I} ⊙ (U ⊗ R_P)`
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁
        (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ◁
          ((α_ (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) (blockClose dP R)).inv ≫
            (rightTwoUnitor (R ⊗ dP.dual) P).inv ▷ blockClose dP R) ≫
      -- c₅: `runitNat⁻¹` on the window `R_V ⊙ bcP`
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁
        (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ◁ (runitNat (blockClose dP R)).inv ≫
      -- c₆: `blockInterchange` on the window `(U_V ⊗ E'_S) ⊙ (bcP ⊗ U_I)`
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁
        ((α_ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (blockClose dP R ⊗ₘ 𝟙 (unitObj B)) (runit R)).inv ≫
          (blockInterchange (blockClose dP R) dS.ev).hom ▷ runit R ≫
          (α_ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 R ⊗ₘ dS.ev) (runit R)).hom) ≫
      -- c₇: `tensorIdRight⁻¹` and `assocNat⁻¹` on the window `a_{V,S',S} ⊙ (bcP ⊗ U_{S'⊗S})`
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁
        ((α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)) ((𝟙 R ⊗ₘ dS.ev) ≫ runit R)).inv ≫
          (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (tensorIdRight (blockClose dP R) dS.dual S).inv ≫
              (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).inv) ▷ ((𝟙 R ⊗ₘ dS.ev) ≫ runit R) ≫
          (α_ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (assoc R dS.dual S) ((𝟙 R ⊗ₘ dS.ev) ≫ runit R)).hom) ≫
      -- the two letters of `ρ` re-nested to the left
      (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (closingCompBot dS dP)).inv := by
  simp only [closeInterchange, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  bicategory

/-! ### The cells of θ in the split slot: the bottom route's pieces -/

open Cattrace.Pseudofunctor.StrongTrans (Word)

/-- θ's third cell (`k16Gen` on its window) in the slot `− ⊗ U_{R'}`: bc's `tensorRightComp` sandwich of `slotToCarried`. -/
theorem splitCell_theta₃ :
    splitCell dR.dual
      (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))
        (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))
          (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R))))))))
      (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))
        (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))
          (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R))))))))
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁
        ((α_ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).inv ≫
          (k16Gen (R ⊗ dP.dual) P dS.ev).hom ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R) ≫
          (α_ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B))
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom)) =
    (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
      (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
        ((α_ _ _ _).inv ≫
          ((tensorRightComp (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) dR.dual).hom ≫
              (tensorFun B).map₂ ((k16Gen (R ⊗ dP.dual) P dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
              (tensorRightComp (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B)) dR.dual).inv) ▷
            (((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ≫
          (α_ _ _ _).hom) := by
  erw [splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_whiskerLeft,
    splitCell_comp _ _ (.comp (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))))
      (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))) _,
    splitCell_comp _ _ (.comp (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.of (assoc (R ⊗ dP.dual) P (unitObj B))))
      (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))) _,
    splitCell_assoc_inv, splitCell_whiskerRight, splitCell_two, splitCell_assoc]
  rfl

/-- θ's first cell (the S-word split, re-nested) in the slot. -/
theorem splitCell_theta₁ :
    splitCell dR.dual (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (.of (blockClose dP R))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))))
      ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ▷ blockClose dP R ≫
        (α_ (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (blockClose dP R)).hom ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ◁ (α_ (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) (blockClose dP R)).hom) =
    ((tensorFun B).map₂ ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) dR.dual).inv ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).inv) ▷ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual) ≫
      (α_ _ _ _).hom ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (α_ _ _ _).hom := by
  erw [splitCell_comp _ _ (.comp (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)))) (.of (blockClose dP R))) _, splitCell_comp _ _ (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.comp (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))) _,
    splitCell_whiskerRight, splitCell_of_left, splitRight_three_hom, splitCell_assoc, splitCell_whiskerLeft, splitCell_assoc]
  rfl

/-- θ's second cell (the pentagonator, its four letters re-nested) in the slot: bc's `map₂ (pentagonInvPair ×ₘ 𝟙)` and the
three `tensorRightComp⁻¹` of `slotToCarried`. -/
theorem splitCell_theta₂ :
    splitCell dR.dual (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R))))))))
      ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ (blockClose dP R))) ≫
        (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ (blockClose dP R)))).hom ≫
        (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ◁ ((α_ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ (blockClose dP R)))).hom ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ (α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ (blockClose dP R)))).hom)) =
    ((tensorFun B).map₂ ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) dR.dual).inv ≫
        ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) dR.dual).inv ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv)) ▷
        (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual) ≫ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual)) ≫
      (α_ _ _ _).hom ≫ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((α_ _ _ _).hom ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (α_ _ _ _).hom) := by
  erw [splitCell_comp _ _ (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R))))) _, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))))) _,
    splitCell_whiskerRight, splitCell_of_left, splitRight_four_hom, splitCell_assoc, splitCell_whiskerLeft,
    splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))))) _, splitCell_assoc, splitCell_whiskerLeft, splitCell_assoc]
  rfl

/-- θ's fourth cell (the triangle `rightTwoUnitor⁻¹`) in the slot: bc's `tensorRightComp ≫ map₂ (ρ⁻¹ ×ₘ 𝟙)`. -/
theorem splitCell_theta₄ :
    splitCell dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (runit ((R ⊗ dP.dual) ⊗ P))) (.of (blockClose dP R)))))))
      ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ◁
        ((α_ (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) (blockClose dP R)).inv ≫ (rightTwoUnitor (R ⊗ dP.dual) P).inv ▷ blockClose dP R)) =
    ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
      ((α_ _ _ _).inv ≫
        ((tensorRightComp (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫ (tensorFun B).map₂ ((rightTwoUnitor (R ⊗ dP.dual) P).inv ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual)) := by
  erw [splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_whiskerLeft,
    splitCell_comp _ _ (.comp (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R))) _, splitCell_assoc_inv, splitCell_whiskerRight, splitCell_two_of]
  rfl

/-- θ's fifth cell (`runitNat⁻¹`) in the slot: bc's `k9Gen` at `blockClose dP R`. -/
theorem splitCell_theta₅ :
    splitCell dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (runit ((R ⊗ dP.dual) ⊗ P))) (.of (blockClose dP R))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (unitObj B))) (.of (runit R))))))) ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ◁ (runitNat (blockClose dP R)).inv) =
    ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (k9Gen (blockClose dP R) dR.dual).hom := by
  erw [splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_two]
  rfl

/-- θ's sixth cell (`blockInterchange`) in the slot: bc's `k10Gen`. -/
theorem splitCell_theta₆ :
    splitCell dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (unitObj B))) (.of (runit R))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R)))))))
      ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁
        ((α_ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (blockClose dP R ⊗ₘ 𝟙 (unitObj B)) (runit R)).inv ≫ (blockInterchange (blockClose dP R) dS.ev).hom ▷ runit R ≫ (α_ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 R ⊗ₘ dS.ev) (runit R)).hom)) =
    ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁
      ((α_ _ _ _).inv ≫ (k10Gen dS.ev (blockClose dP R) dR.dual).hom ▷ ((runit R) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom) := by
  erw [splitCell_whiskerLeft, splitCell_whiskerLeft, splitCell_whiskerLeft,
    splitCell_comp _ _ (.comp (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.of (blockClose dP R ⊗ₘ 𝟙 (unitObj B)))) (.of (runit R))) _, splitCell_comp _ _ (.comp (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) (.of (𝟙 R ⊗ₘ dS.ev))) (.of (runit R))) _,
    splitCell_assoc_inv, splitCell_whiskerRight, splitCell_two, splitCell_assoc]
  rfl

/-- θ's seventh cell (`tensorIdRight⁻¹`, `assocNat⁻¹`) in the slot: bc's `k11Gen`. -/
theorem splitCell_theta₇ :
    splitCell dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (.comp (.of (assoc R dS.dual S)) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R)))))))
      ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁
        ((α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)) ((𝟙 R ⊗ₘ dS.ev) ≫ (runit R))).inv ≫
          ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (tensorIdRight (blockClose dP R) dS.dual S).inv ≫ (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).inv) ▷
            ((𝟙 R ⊗ₘ dS.ev) ≫ (runit R)) ≫
          (α_ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (assoc R dS.dual S) ((𝟙 R ⊗ₘ dS.ev) ≫ (runit R))).hom)) =
    ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
      ((α_ _ _ _).inv ≫ (k11Gen dS.dual S (blockClose dP R) dR.dual).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R) ⊗ₘ 𝟙 dR.dual)) ≫ (α_ _ _ _).hom) := by
  erw [splitCell_whiskerLeft, splitCell_whiskerLeft,
    splitCell_comp _ _ (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R)))) _, splitCell_comp _ _ (.comp (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (.of (assoc R dS.dual S))) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R)))) _,
    splitCell_assoc_inv, splitCell_whiskerRight, splitCell_two, splitCell_assoc]
  rfl

/-- θ's last cell (the two letters of `ρ` re-nested) in the slot, with the target read as the two-letter word `ρ ⊙ cB`: the
associator, the merge of `cB`'s four letters (bc's `χ₃` under `P'' ⊗ U_{R'}` and `χ⁻¹ ; λ`), and the merge of `ρ`'s two letters. -/
theorem splitCell_thetaEnd :
    splitCell dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (.comp (.of (assoc R dS.dual S)) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R))))))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (closingCompBot dS dP)))
      (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (closingCompBot dS dP)).inv =
    (α_ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc R dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R) ⊗ₘ 𝟙 dR.dual))).inv ≫
      (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫
        (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ≫
      (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) dR.dual).hom ▷ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) := by
  conv_lhs => rw [← Category.comp_id (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (closingCompBot dS dP)).inv]
  erw [splitCell_comp _ _ (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (.comp (.of (assoc R dS.dual S)) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R)))))) _, splitCell_assoc_inv]
  congr 1
  rw [← eqToHom_refl ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ≫
    closingCompBot dS dP) rfl]
  erw [splitCell_eqToHom, eqToHom_refl, Category.id_comp, Iso.inv_comp_eq, splitRight_two, splitRight_comp_hom, splitRight_two,
    splitRight_four_hom]
  dsimp only [Word.eval_comp, Word.eval_of, Iso.symm_hom, wordR_comp, wordR_of]
  simp only [Category.assoc]
  erw [Iso.eq_inv_comp, Iso.hom_inv_id]
  symm
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Category.comp_id,
    ← comp_whiskerRight, id_whiskerRight]
  skip

/-- The re-merge of the three carried `S`-factors (the tail of `assocInvNat_bcS_split`) is the inverse split of the word
`sA ⊙ (sE ⊙ sR)` followed by `tensorLeftComp₃`: the collected constraints at the two bracketings of `U_{Bx} ⊗ bcS`. -/
theorem mergeS_eq :
    ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
        (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
      (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
      (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual)) =
    (splitRight dR.dual (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))))).inv ≫
      (tensorFun B).map₂ ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual)) := by
  rw [whiskerLeft_comp, Category.assoc, tensorRightComp_natural_right_assoc]
  erw [Iso.eq_inv_comp]
  rw [splitRight_three_hom]
  dsimp only [Word.eval_comp, Word.eval_of, wordR_comp, wordR_of]
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.id_comp _)

/-- **The core of `pre_link`**: the slot cell of `θ = closeInterchange` between the two tensorator splits is the chain of the
bottom route's slot cells — `splitCell` along the seven cells of `closeInterchange_hom_nested`, each computed by `splitCell_theta*`. -/
theorem coreSplit_eq :
    (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ≫
        (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv =
      (((tensorFun B).map₂ ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) dR.dual).inv ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).inv) ▷ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual) ≫
      (α_ _ _ _).hom ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (α_ _ _ _).hom) ≫
      (((tensorFun B).map₂ ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) dR.dual).inv ≫
        ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) dR.dual).inv ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv)) ▷
        (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual) ≫ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual)) ≫
      (α_ _ _ _).hom ≫ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((α_ _ _ _).hom ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (α_ _ _ _).hom)) ≫
      ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
      (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
        ((α_ _ _ _).inv ≫
          ((tensorRightComp (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) dR.dual).hom ≫
              (tensorFun B).map₂ ((k16Gen (R ⊗ dP.dual) P dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
              (tensorRightComp (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B)) dR.dual).inv) ▷
            (((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ≫
          (α_ _ _ _).hom)) ≫
      (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
      ((α_ _ _ _).inv ≫
        ((tensorRightComp (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫ (tensorFun B).map₂ ((rightTwoUnitor (R ⊗ dP.dual) P).inv ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual))) ≫
      (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (k9Gen (blockClose dP R) dR.dual).hom) ≫
      (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁
      ((α_ _ _ _).inv ≫ (k10Gen dS.ev (blockClose dP R) dR.dual).hom ▷ ((runit R) ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom)) ≫
      (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
      ((α_ _ _ _).inv ≫ (k11Gen dS.dual S (blockClose dP R) dR.dual).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R) ⊗ₘ 𝟙 dR.dual)) ≫ (α_ _ _ _).hom)) ≫
      ((α_ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc R dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R) ⊗ₘ 𝟙 dR.dual))).inv ≫
      (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫
        (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ≫
      (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) dR.dual).hom ▷ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual)) := by
  have e : (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ≫
        (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv =
      splitCell dR.dual (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (.of (blockClose dP R))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (closingCompBot dS dP))) (closeInterchange dS dP).hom := by
    unfold splitCell
    rw [splitRight_two, splitRight_two]
    rfl
  rw [e, closeInterchange_hom_nested]
  erw [splitCell_comp _ _ (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R))))) _, splitCell_theta₁, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))))))) _, splitCell_theta₂, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (.of (blockClose dP R)))))))) _, splitCell_theta₃, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (runit ((R ⊗ dP.dual) ⊗ P))) (.of (blockClose dP R))))))) _, splitCell_theta₄, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (unitObj B))) (.of (runit R))))))) _, splitCell_theta₅, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R))))))) _, splitCell_theta₆, splitCell_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (.comp (.of (assoc R dS.dual S)) (.comp (.of (𝟙 R ⊗ₘ dS.ev)) (.of (runit R))))))) _, splitCell_theta₇, splitCell_thetaEnd]
  rfl

/-- The re-merge `M_S` of the three carried `S`-letters (the tail of `assocInvNat_bcS_split`), whiskered by `bcP R ⊗ U_{R'}`,
cancels against the first cell of `θ` in the slot (`splitCell_theta₁`), leaving the two associators. -/
theorem mergeS_whisker_theta₁ :
    (((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
        (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
      (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
      (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫
      ((tensorFun B).map₂ ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) dR.dual).inv ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).inv) ▷ ((blockClose dP R) ⊗ₘ 𝟙 dR.dual) ≫
      (α_ _ _ _).hom ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (α_ _ _ _).hom =
    (α_ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) (blockClose dP R ⊗ₘ 𝟙 dR.dual)).hom ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (α_ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual) (blockClose dP R ⊗ₘ 𝟙 dR.dual)).hom := by
  rw [mergeS_eq]
  dsimp only [Word.eval_comp, Word.eval_of, wordR_comp, wordR_of]
  rw [← Category.assoc, ← comp_whiskerRight]
  have hh := ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P))
      (Iso.refl (𝟙 dR.dual)) :
    ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) ×ₘ 𝟙 dR.dual ≅
      (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ≫ (𝟙 P ⊗ₘ dS.ev) ≫ runit P)) ×ₘ 𝟙 dR.dual)).hom_inv_id
  simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv] at hh
  rw [Category.assoc, reassoc_of% hh, ← splitRight_three_hom]
  erw [Iso.inv_hom_id]
  rw [id_whiskerRight, Category.id_comp]

end Cattrace.ShadowDatum

namespace Cattrace.MonoidalBicategory

/-! ### Mates along the adjoint equivalence `a• ⊗ U_W ⊣ a ⊗ U_W`: `pentRev` against `pentShiftLeft`

`pentShiftLeft X Y Z W : (U_X ⊗ a•) ⊙ a• ≅ a• ⊙ a• ⊙ (a ⊗ U_W)` is `pentRev X Y Z W : (U_X ⊗ a•) ⊙ a• ⊙ (a• ⊗ U_W) ≅ a• ⊙ a•` with
the last factor moved across by the mate correspondence of `a• ⊗ U_W ⊣ a ⊗ U_W`; the two generic lemmas are the triangle identities
in the form the `pre_link` assembly needs (`prefixRegroup` carries `pentShiftLeft` and the counit, `rebracketPre` carries `pentRev`).
The two generic mate lemmas, `pentShiftLeft_hom_mate` and `pentRev_hom_eq_pentShiftLeft` now live in `ThreeBlockCells.PentRevCells`
(in-place layering, 2026-11-15); `rebracketPre_inv_eq` stays here. -/

section PentRevShift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `rebracketPre⁻¹` as a chain: split `ρ ⊗ U_v` into its two letters, `pentRev` at the first, then `k6Gen` at the second. -/
theorem rebracketPre_inv_eq (x p t s v : B) :
    (rebracketPre x p t s v).inv =
      𝟙 _ ⊗≫
        (𝟙 x ⊗ₘ assocInv (p ⊗ t) s v) ◁ (assocInv x ((p ⊗ t) ⊗ s) v ◁
          (tensorRightComp (assocInv x (p ⊗ t) s) (assocInv x p t ⊗ₘ 𝟙 s) v).inv) ⊗≫
        (pentRev x (p ⊗ t) s v).hom ▷ ((assocInv x p t ⊗ₘ 𝟙 s) ⊗ₘ 𝟙 v) ⊗≫
        assocInv x (p ⊗ t) (s ⊗ v) ◁ (k6Gen (assocInv x p t) s v).hom ⊗≫ 𝟙 _ := by
  simp only [rebracketPre, k6Gen, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
  bicategory

end PentRevShift

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-! ### The assembly of `pre_link` -/

/-- The two forms of the prefix rebracketing `(U ⊗ a•) ⊙ a• ⊙ (a• ⊗ U) ⊙ ((a• ⊗ U) ⊗ U) ⟶ a• ⊙ (a• ⊗ U) ⊙ a•`: with `pentRev`
(as `rebracketPre⁻¹` carries it) and with `pentShiftLeft` and the counit (as `prefixRegroup` carries it). -/
theorem prefixCell_eq :
    (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentRev (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) = (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁ (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫ (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) := by
  rw [pentRev_hom_eq_pentShiftLeft]
  bicategory

/-- The slot part: the top's split of the S-word, the tensorator, `θ` in the slot and the split of `ρ ⊙ cB` equal the bottom's
`slotCloseSplit`, `slotToCarried`, `boxPastClose`, the merge of `cB`'s letters and the merge of `ρ`'s. -/
theorem slotIn_eq :
    (𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (      (slotCloseSplit dR dS dP).hom ▷ assocInv (R ⊗ dP.dual) P dR.dual ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁
              ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
                (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
            (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
            (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ⊗≫
        𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ≫ (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual))) =
      (𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) dR.dual).hom ▷ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual)) := by
  calc _ = 𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ ((slotCloseSplit dR dS dP).hom ▷ assocInv (R ⊗ dP.dual) P dR.dual) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ ((k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫
          assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
        (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
      (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
      (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ≫ (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv)) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual)) := by
        bicategory
    _ = _ := by
        rw [coreSplit_eq]
        simp only [Category.assoc]
        erw [reassoc_of% mergeS_whisker_theta₁]
        rw [slotToCarried_hom, boxPastClose_hom]
        bicategory

/-- The right-hand side of `pre_link`, with `preTop` unfolded and regrouped: the slot part under the outer prefix, then `rebracketPre⁻¹`. -/
theorem preTop_link_eq :
      preTop dR dS dP ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
        (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) =
      𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (      (slotCloseSplit dR dS dP).hom ▷ assocInv (R ⊗ dP.dual) P dR.dual ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁
              ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
                (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
            (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
            (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ⊗≫
        𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ≫ (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
  rw [preTop_eq, assocInvNat_bcS_split]
  bicategory

/-- The top side in normal form: the bottom's slot cells, the merges of `cB`, then the prefix rebracketing with `pentRev`. -/
theorem top_normal :
    𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (      (slotCloseSplit dR dS dP).hom ▷ assocInv (R ⊗ dP.dual) P dR.dual ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁
              ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
                (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) (runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫
            (tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)) dR.dual).hom ≫
            (tensorFun B).map₂ ((tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P)).hom ×ₘ 𝟙 (𝟙 dR.dual))) ⊗≫
        𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual))) ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R) dR.dual).hom ≫ (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) =
      𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ⊗≫ (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentRev (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
  rw [slotIn_eq, rebracketPre_inv_eq]
  calc _ = 𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (((tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) dR.dual).hom ≫ (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) dR.dual).inv) ▷ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ▷ braid R dR.dual ▷ dR.ev) ⊗≫
          (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentRev (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- The bottom route in normal form: the slot cells, the prefix rebracketing with `pentShiftLeft` (`k12Gen` cancelled against `S1`),
then the merges of `cB` (`χ₃`, and `χ⁻¹ ; λ` as one `tensorRightComp`). -/
theorem preBot_normal :
    preBot dR dS dP =
      𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁ (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫ (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ⊗≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
  unfold preBot
  rw [prefixRegroup_hom]
  calc _ = 𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁ (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫ (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ⊗≫
          assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((k12Gen dS.dual S (blockClose dP R) dR.dual).hom ≫ ((tensorIdRight (blockClose dP R ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat (blockClose dP R ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom)) ▷ ((((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev)) ⊗≫
          assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ⊗≫
          assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((tensorFun B).mapComp (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ×ₘ 𝟙 dR.dual) (blockClose dS R ×ₘ 𝟙 dR.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom)) ▷ braid R dR.dual ▷ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
        bicategory
    _ = _ := by
        rw [k12Gen_hom_comp_cancel, ← tensorRightComp_hom_eq_mapComp_inv]
        bicategory

/-- The two normal forms agree: the merges of `cB` pass the prefix rebracketing (whisker exchange), and `prefixCell_eq`. -/
theorem normal_eq :
    𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁ (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫ (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ⊗≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) =
      𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ⊗≫ (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentRev (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
  calc _ = 𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
          ((𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁ (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫ (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ ((((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev)) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
        bicategory
    _ = 𝟙 (closingWord dR dS dP) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((𝟙 (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual)) ⊗≫ (slotToCarried dR dS dP).hom ▷ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ⊗≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (boxPastClose dR dS dP).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ≫ (tensorRightComp ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R) dR.dual).hom) ▷ braid R dR.dual ▷ dR.ev) ≫ (𝟙 ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷ ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁ (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫ (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual)) ▷ (((closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) ⊗≫ 𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [← prefixCell_eq]
        bicategory

end Cattrace.ShadowDatum
