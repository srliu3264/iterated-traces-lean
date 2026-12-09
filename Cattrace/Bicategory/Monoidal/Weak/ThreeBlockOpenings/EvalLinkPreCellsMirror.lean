import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCoreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkMirrorCloseBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCells
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCellsMirror
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# The evaluation link, part L1 cells: the pre-braid identities behind `pre_link_mirror`

For `lem_three_block_openings_eval_link_pre` (EVAL_LINK_PLAN.md §5 (I)). `EvalLinkPre.lean` states `pre_link_mirror`; this module proves what it
needs, in four groups.

* **The slot calculus.** `splitCellL W w w' θ` reads a 2-cell `θ : w.eval ⟶ w'.eval` between bracketed words of the strands in the slot
  `− ⊗ U_W` with the words split into their letters (`splitLeft`): `split⁻¹ ; ⊗(θ ×ₘ 𝟙) ; split`. Its calculus (`splitCellL_comp`,
  `_whiskerLeft`, `_whiskerRight`, `_assoc`, `_two`, `_eqToHom`) computes it letter by letter: the bottom route's slot cells (bc's `k9MirrorGen`,
  `k10MirrorGen`, `k11MirrorGen`, the `tensorLeftComp` sandwiches of `slotToCarriedMirror`) are the `splitCellL`s of the seven cells of `closeInterchangeMirror`
  (`closeInterchange_hom_nested_mirror`, `splitCell_theta₁_mirror` … `splitCell_thetaEnd_mirror`), and `coreSplit_eq_mirror` chains them.
* **The S-word of the top.** `preTop_eq_mirror`; `assocInvNat_bcS_split_mirror` (the naturality of `a•` at `bcS P` is `slotCloseSplitMirror`, three `k8MirrorGen⁻¹`
  and a re-merge `M_S` of the three carried letters); `mergeS_eq_mirror`, `mergeS_whisker_theta₁_mirror` (`M_S` cancels against θ's first cell).
* **The prefix.** `pentagonator` against `pentShiftRight` by the mates along `a• ⊗ U_W ⊣ a ⊗ U_W` (`mate_counit_cancel`, `mate_of_mate_shift`,
  `pentShiftLeft_hom_mate_mirror`, `pentRev_hom_eq_pentShiftLeft_mirror`); `rebracketPre_inv_eq_mirror`; `k12Gen_hom_comp_cancel_mirror` (`k12MirrorGen` against the bottom's
  S1); `tensorRightComp_hom_eq_mapComp_inv_mirror` (the bottom's `χ⁻¹ ; λ`).
* **The assembly.** Both routes in one normal form: `preBot_normal_mirror`, `preTop_link_eq_mirror`, `top_normal_mirror`, `normal_eq_mirror` (one whisker exchange of the
  `cB`-merges past the prefix rebracketing, and `prefixCell_eq_mirror`). `pre_link_mirror` is then
  `rw [preBot_normal_mirror, preTop_link_eq_mirror, top_normal_mirror]; exact normal_eq_mirror dR dS dP`.

Binders: the generic parts over `[MonoidalBicategoryStruct B]` (`splitCellL`, the tensorator lemmas), `[MonoidalBicategoryWeak B]` (the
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
their factors (`splitLeft`): `splitCellL W w w' θ = split⁻¹ ; ⊗(θ ×ₘ 𝟙) ; split`. The calculus below (`splitCellL_comp`,
`_whiskerLeft`, `_whiskerRight`, `_assoc`, `_two`) computes it letter by letter: the bottom route's slot cells (bc's `k9MirrorGen`,
`k10MirrorGen`, `k11MirrorGen`, the `tensorLeftComp` sandwiches of `slotToCarriedMirror`) are `splitCellL`s of the cells of `closeInterchangeMirror`. -/

/-- A cell between the atomic words `w.eval`, `w'.eval` is the cell between the refined words, conjugated by the splits. -/
theorem splitCell_refine_mirror (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) :
    splitCellL W (.of w.eval) (.of w'.eval) θ = (splitLeft W w).hom ≫ splitCellL W w w' θ ≫ (splitLeft W w').inv := by
  erw [splitCellL_eq', splitCellL_eq']
  simp only [splitLeft_of, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  erw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

/-- `tensorLeftComp` as the inverse compositor followed by the unit twist: the two cells `χ⁻¹ ; λ` of the bottom route merge
`(f ⊗ U_W) ⊙ (g ⊗ U_W)` into `(f ⊙ g) ⊗ U_W`. -/
theorem tensorRightComp_hom_eq_mapComp_inv_mirror {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (tensorLeftComp W s₁ s₂).hom =
      ((tensorFun B).mapComp (𝟙 W ×ₘ s₁) (𝟙 W ×ₘ s₂)).inv ≫ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (s₁ ≫ s₂)) := by
  simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- `k12MirrorGen` followed by its two cells read backwards (the bottom route's `S1`) is the identity. -/
theorem k12Gen_hom_comp_cancel_mirror (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    (k12MirrorGen W A A' f).hom ≫
      ((tensorIdLeft W A (𝟙 A' ⊗ₘ f)).inv ▷ assoc W A (A' ⊗ Y) ≫ (assocNat (𝟙 W) (𝟙 A) (𝟙 A' ⊗ₘ f)).hom) = 𝟙 _ := by
  simp only [k12MirrorGen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end Cattrace.MonoidalBicategory

section K9K10Weak

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `(k9MirrorGen W f).hom` letter by letter: the tensorator `tensorLeftComp W L_X f`, `U_W ⊗ (L_f)⁻¹` and the tensorator back
(`k9MirrorGen` is the post-whiskering `postcompNaturality` of `L` by `W ⊗ −`, inverted; `tensorLeft_mapComp_eq`). -/
theorem k9MirrorGen_hom_eq (W : B) {X Y : B} (f : X ⟶ Y) :
    (k9MirrorGen W f).hom =
      (tensorLeftComp W (lunit X) f).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitNat f).inv) ≫
        (tensorLeftComp W (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)).inv := by
  show (((tensorLeft W).mapComp (lunit X) f).inv ≫ (tensorLeft W).map₂ (lunitNat f).inv) ≫
      ((tensorLeft W).mapComp (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)).hom = _
  rw [Category.assoc]
  exact congrArg₂ (fun a c => a ≫ (tensorLeft W).map₂ (lunitNat f).inv ≫ c) (tensorLeft_mapComp_inv_eq (Y := W) (lunit X) f)
    (congrArg Iso.hom (tensorLeft_mapComp_eq (Y := W) (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)))

/-- `(k10MirrorGen W E f).hom` letter by letter: the tensorator `tensorLeftComp W (E ⊗ U_X) (U_{V'} ⊗ f)`, `U_W ⊗ blockInterchange E f⁻¹`
and the tensorator back (`k10MirrorGen` is the post-whiskering of `blockInterchangeTrans E` by `W ⊗ −`, inverted). -/
theorem k10MirrorGen_hom_eq (W : B) {V V' : B} (E : V ⟶ V') {X Y : B} (f : X ⟶ Y) :
    (k10MirrorGen W E f).hom =
      (tensorLeftComp W (E ⊗ₘ 𝟙 X) (𝟙 V' ⊗ₘ f)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockInterchange E f).inv) ≫
        (tensorLeftComp W (𝟙 V ⊗ₘ f) (E ⊗ₘ 𝟙 Y)).inv := by
  show (((tensorLeft W).mapComp (E ⊗ₘ 𝟙 X) (𝟙 V' ⊗ₘ f)).inv ≫ (tensorLeft W).map₂ (blockInterchange E f).inv) ≫
      ((tensorLeft W).mapComp (𝟙 V ⊗ₘ f) (E ⊗ₘ 𝟙 Y)).hom = _
  rw [Category.assoc]
  exact congrArg₂ (fun a c => a ≫ (tensorLeft W).map₂ (blockInterchange E f).inv ≫ c)
    (tensorLeft_mapComp_inv_eq (Y := W) (E ⊗ₘ 𝟙 X) (𝟙 V' ⊗ₘ f))
    (congrArg Iso.hom (tensorLeft_mapComp_eq (Y := W) (𝟙 V ⊗ₘ f) (E ⊗ₘ 𝟙 Y)))

end Cattrace.MonoidalBicategory

end K9K10Weak

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `splitLeft` against a 2-cell under `− ▷ w₂` in the box. -/
theorem splitRight_whiskerRight_mirror (W : B) {X Y Z : B} {w₁ w₁' : Word X Y} (w₂ : Word Y Z) (θ : w₁.eval ⟶ w₁'.eval)
    (θ' : wordL W w₁ ⟶ wordL W w₁')
    (h : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (splitLeft W w₁').hom = (splitLeft W w₁).hom ≫ θ') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (θ ▷ w₂.eval)) ≫ (splitLeft W (.comp w₁' w₂)).hom =
      (splitLeft W (.comp w₁ w₂)).hom ≫ θ' ▷ wordL W w₂ :=
  wordSplitIso_whiskerRight (tensorLeft W) θ θ' h w₂

/-- The split of a two-letter word is the tensorator `χ⁻¹`. -/
theorem splitRight_two_mirror (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    splitLeft W (.comp (.of f) (.of g)) = (tensorLeftComp W f g).symm := by
  ext
  rw [splitLeft_comp_hom, splitLeft_of, splitLeft_of]
  erw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id]
  rfl

/-- `map₂` of a cast in the first slot is a cast. -/
theorem map₂_eqToHom_prod_id_mirror (W : B) {X Y : B} {f g : X ⟶ Y} (h : f = g) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ eqToHom h : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ g)) =
      eqToHom (congrArg (fun k : X ⟶ Y => (tensorFun B).map (𝟙 W ×ₘ k)) h) := by
  subst h
  simp only [eqToHom_refl]
  rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]

/-- The split of a right-nested three-letter word. -/
theorem splitRight_three_hom_mirror (W : B) {X Y Z V : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V) :
    (splitLeft W (.comp (.of f) (.comp (.of g) (.of h)))).hom =
      (tensorLeftComp W f (g ≫ h)).inv ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).inv := by
  rw [splitLeft_comp_hom, splitRight_two_mirror, splitLeft_of, Iso.symm_hom]
  erw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
  rfl

/-- Splitting a three-factor word under `− ⊗ U_V` into its factors and merging it back is the identity. -/
theorem tensorRightComp_split₃_merge_mirror {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) (V : B) :
    (tensorLeftComp V s₁ (s₂ ≫ s₃)).inv ≫ (𝟙 V ⊗ₘ s₁) ◁ (tensorLeftComp V s₂ s₃).inv ≫
        (tensorLeftComp₃ V s₁ s₂ s₃).hom = 𝟙 _ := by
  simp [tensorLeftComp₃]

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- `preTopMirror` with the P-word's split and merge cancelled: the naturality of `a•` at the S-word, then the tensorator
`tensorLeftComp (U ⊗ bcS) bcP U_{R'}` (`χ⁻¹` and `λ`). -/
theorem preTop_eq_mirror :
    preTopMirror dR dS dP =
      𝟙 _ ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((assocNat (𝟙 dR.dual) (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R))).hom ▷
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        𝟙 _ := by
  have h : preTopMirror dR dS dP =
      𝟙 _ ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ◁
              (((tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ≫
                (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ◁ (tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).inv) ▷ braid dR.dual R ▷ dR.ev)) ≫
            ((assocNat (𝟙 dR.dual) (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R))).hom ▷
              ((((𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev))) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ◁
            ((tensorLeftComp₃ dR.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R)).hom ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        𝟙 _ := by
    simp only [preTopMirror, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, tensorLeftComp₃, whiskerLeftIso_hom]
    bicategory
  rw [h, whisker_exchange]
  have c := tensorRightComp_split₃_merge_mirror (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual
  calc _ = 𝟙 _ ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((assocNat (𝟙 dR.dual) (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R))).hom ▷
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ◁
            ((((tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ≫
                (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ◁ (tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).inv) ≫
              (tensorLeftComp₃ dR.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R)).hom) ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by rw [Category.assoc, c]; bicategory

/-- **S2 at the S-closing word.** The naturality of `a•_{Bx,−,R'}` at the three-factor word `blockCloseMirror dS P` (`a_{P,S',S} ⊙ (U_P ⊗ E'_S) ⊙ R_P`)
is bc's `slotCloseSplitMirror` (the word split in the slot), the three `k8MirrorGen⁻¹` of `slotToCarriedMirror` (`a•` past each factor), and the re-merge of the
three carried factors behind `a•_{Bx,W,R'}` (`assocNat_id_comp_id_hom` twice, the inner merge exchanged past the outer `a•`-move). -/
theorem assocInvNat_bcS_split_mirror :
    (assocNat (𝟙 dR.dual) (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R))).hom =
      (slotCloseSplitMirror dR dS dP).hom ▷ assoc dR.dual P (dP.dual ⊗ R) ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).inv ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).inv ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        (k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).inv ▷
          ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁
              ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
                (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
            (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ⊗≫
        𝟙 _ := by
  have e₁ := assocNat_id_comp_id_hom (X := dR.dual) (Z := dP.dual ⊗ R) (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)
  have e₂ := assocNat_id_comp_id_hom (X := dR.dual) (Z := dP.dual ⊗ R) (dS.ev ⊗ₘ 𝟙 P) (lunit P)
  rw [e₂] at e₁
  erw [e₁, slotCloseSplitMirror_hom]
  simp only [k8MirrorGen, Iso.symm_inv]
  -- the inner merge (of the factors `U_P ⊗ E'_S`, `R_P`) exchanged past the outer `a•`-move at `a_{P,S',S}`
  have h : ∀ (m : (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ⟶
        𝟙 dR.dual ⊗ₘ 
        (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))),
      (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R)) ◁ m ≫
          (assocNat (𝟙 dR.dual) (assocInv S dS.dual P) (𝟙 (dP.dual ⊗ R))).hom ▷
            (𝟙 dR.dual ⊗ₘ (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) =
        (assocNat (𝟙 dR.dual) (assocInv S dS.dual P) (𝟙 (dP.dual ⊗ R))).hom ▷
            ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ≫
          (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ◁ m :=
    fun m => whisker_exchange (assocNat (𝟙 dR.dual) (assocInv S dS.dual P) (𝟙 (dP.dual ⊗ R))).hom m
  calc
    _ = ((tensorFun B).map₂ ((tensorLeftComp dR.dual (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 (dP.dual ⊗ R))) ≫
          (tensorRightComp (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)) (dP.dual ⊗ R)).inv ≫
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
            ((tensorFun B).map₂ ((tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 (dP.dual ⊗ R))) ≫
              (tensorRightComp (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) (𝟙 dR.dual ⊗ₘ lunit P) (dP.dual ⊗ R)).inv)) ▷
          assoc dR.dual P (dP.dual ⊗ R) ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (assocNat (𝟙 dR.dual) (lunit P) (𝟙 (dP.dual ⊗ R))).hom ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((assocNat (𝟙 dR.dual) (dS.ev ⊗ₘ 𝟙 P) (𝟙 (dP.dual ⊗ R))).hom ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        ((((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R)) ◁
            ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
          (assocNat (𝟙 dR.dual) (assocInv S dS.dual P) (𝟙 (dP.dual ⊗ R))).hom ▷
            (𝟙 dR.dual ⊗ₘ (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ⊗≫
        𝟙 _ := by
      bicategory
    _ = _ := by rw [h]; bicategory

/-! ### `closeInterchangeMirror` with its cells whiskered one letter at a time

The seven cells of θ (`closeInterchangeMirror`) between right-nested words of the strand letters, each whiskered letter by letter
(`bA ◁ bB ◁ bC ◁ …`) with the associator of `⊙` around its window only — the form the slot calculus `splitCellL` computes. -/

/-- The cells of `closeInterchangeMirror dS dP`, whiskered one letter at a time between right-nested words (`bicategory`). -/
theorem closeInterchange_hom_nested_mirror :
    (closeInterchangeMirror dS dP).hom =
      -- c₁: the S-word split, then re-nested to the right
      ((tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).inv ▷ blockCloseMirror dP R ≫
        (α_ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))
          (blockCloseMirror dP R)).hom ≫
        (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (α_ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (blockCloseMirror dP R)).hom) ≫
      -- c₂: the pentagonator at the slot's `a_{P,S',S}`, its four letters re-nested
      ((pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)).hom ▷
          (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R) ≫
        (α_ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
          ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))
          (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).hom ≫
        assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁
          ((α_ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))
            (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).hom ≫
          (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
            (α_ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))
              (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).hom)) ≫
      -- c₃: `k6Gen` on the window `a_{Bx,P,S'⊗S} ⊙ (U ⊗ (U ⊗ E'_S))`
      assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ◁
        ((α_ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).inv ≫
          (k6Gen dS.ev P (dP.dual ⊗ R)).hom ▷ ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R) ≫
          (α_ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (assocInv (unitObj B) P (dP.dual ⊗ R))
            ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).hom) ≫
      -- c₄: the triangle `leftTwoUnitorAssocInv⁻¹` on the window `a_{Bx,P,I} ⊙ (U ⊗ R_P)`
      assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ◁
        (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) ◁
          ((α_ (assocInv (unitObj B) P (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).inv ≫
            (leftTwoUnitorAssocInv P (dP.dual ⊗ R)).hom ▷ blockCloseMirror dP R) ≫
      -- c₅: `lunitNat⁻¹` on the window `R_V ⊙ bcP`
      assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ◁
        (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) ◁ (lunitNat (blockCloseMirror dP R)).inv ≫
      -- c₆: `blockInterchange` on the window `(U_V ⊗ E'_S) ⊙ (bcP ⊗ U_I)`
      assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ◁
        ((α_ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (𝟙 (unitObj B) ⊗ₘ blockCloseMirror dP R) (lunit R)).inv ≫
          (blockInterchange dS.ev (blockCloseMirror dP R)).inv ▷ lunit R ≫
          (α_ (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom) ≫
      -- c₇: `tensorIdLeft⁻¹` and `assocInvNat⁻¹` on the window `a_{V,S',S} ⊙ (bcP ⊗ U_{S'⊗S})`
      assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
        ((α_ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R) ((dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ≫
          (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ◁ (tensorIdLeft S dS.dual (blockCloseMirror dP R)).inv ≫
              (assocInvNat (𝟙 S) (𝟙 dS.dual) (blockCloseMirror dP R)).inv) ▷ ((dS.ev ⊗ₘ 𝟙 R) ≫ lunit R) ≫
          (α_ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (assocInv S dS.dual R) ((dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).hom) ≫
      -- the two letters of `ρ` re-nested to the left
      (α_ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (closingCompBotMirror dS dP)).inv := by
  simp only [closeInterchangeMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  bicategory

/-! ### The cells of θ in the split slot: the bottom route's pieces -/

open Cattrace.Pseudofunctor.StrongTrans (Word)

/-- θ's third cell (`k6Gen` on its window) in the slot `− ⊗ U_{R'}`: bc's `tensorLeftComp` sandwich of `slotToCarriedMirror`. -/
theorem splitCell_theta₃_mirror :
    splitCellL dR.dual
      (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))
        (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))
          (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))))))))
      (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))
        (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))))
          (.comp (.of (assocInv (unitObj B) P (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))))))))
      (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ◁
        ((α_ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).inv ≫
          (k6Gen dS.ev P (dP.dual ⊗ R)).hom ▷ ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R) ≫
          (α_ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (assocInv (unitObj B) P (dP.dual ⊗ R))
            ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)).hom)) =
    (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁
      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁
        ((α_ _ _ _).inv ≫
          ((tensorLeftComp dR.dual (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (k6Gen dS.ev P (dP.dual ⊗ R)).hom) ≫
              (tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (assocInv (unitObj B) P (dP.dual ⊗ R))).inv) ▷
            ((𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ≫
          (α_ _ _ _).hom) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft,
    splitCellL_comp _ _ (.comp (.comp (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))) (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))))
      (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))) _,
    splitCellL_comp _ _ (.comp (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.of (assocInv (unitObj B) P (dP.dual ⊗ R))))
      (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))) _,
    splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two, splitCellL_assoc]
  rfl

/-- θ's first cell (the S-word split, re-nested) in the slot. -/
theorem splitCell_theta₁_mirror :
    splitCellL dR.dual (.comp (.of (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))) (.comp (.of (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))))
      ((tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).inv ▷ blockCloseMirror dP R ≫
        (α_ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (blockCloseMirror dP R)).hom ≫ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (α_ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom) =
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).inv) ≫
        (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))).inv ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).inv) ▷ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R)) ≫
      (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (α_ _ _ _).hom := by
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) (.of (blockCloseMirror dP R))) _, splitCellL_comp _ _ (.comp (.of (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) (.of (blockCloseMirror dP R)))) _,
    splitCellL_whiskerRight, splitCellL_of_left, splitRight_three_hom_mirror, splitCellL_assoc, splitCellL_whiskerLeft, splitCellL_assoc]
  rfl

/-- θ's second cell (the pentagonator, its four letters re-nested) in the slot: bc's `map₂ (pentagonInvPairMirror ×ₘ 𝟙)` and the
three `tensorLeftComp⁻¹` of `slotToCarriedMirror`. -/
theorem splitCell_theta₂_mirror :
    splitCellL dR.dual (.comp (.of (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))))) (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))))))))
      ((pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)).hom ▷ (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (blockCloseMirror dP R))) ≫
        (α_ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (blockCloseMirror dP R)))).hom ≫
        (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((α_ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (blockCloseMirror dP R)))).hom ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (α_ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (blockCloseMirror dP R)))).hom)) =
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)).hom) ≫
        (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))).inv ≫
        (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ ((tensorLeftComp dR.dual (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))).inv ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (tensorLeftComp dR.dual (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).inv)) ▷
        ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R))) ≫
      (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ ((α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (α_ _ _ _).hom) := by
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))))) _, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))))) _,
    splitCellL_whiskerRight, splitCellL_of_left, splitLeft_four_hom, splitCellL_assoc, splitCellL_whiskerLeft,
    splitCellL_comp _ _ (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))))) _, splitCellL_assoc, splitCellL_whiskerLeft, splitCellL_assoc]
  rfl

/-- θ's fourth cell (the triangle `leftTwoUnitorAssocInv⁻¹`) in the slot: bc's `tensorLeftComp ≫ map₂ (ρ⁻¹ ×ₘ 𝟙)`. -/
theorem splitCell_theta₄_mirror :
    splitCellL dR.dual (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (assocInv (unitObj B) P (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))))))) (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (lunit (P ⊗ (dP.dual ⊗ R)))) (.of (blockCloseMirror dP R)))))))
      ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) ◁
        ((α_ (assocInv (unitObj B) P (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).inv ≫ (leftTwoUnitorAssocInv P (dP.dual ⊗ R)).hom ▷ blockCloseMirror dP R)) =
    (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) ◁ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ◁
      ((α_ _ _ _).inv ≫
        ((tensorLeftComp dR.dual (assocInv (unitObj B) P (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (leftTwoUnitorAssocInv P (dP.dual ⊗ R)).hom)) ▷ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R))) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft,
    splitCellL_comp _ _ (.comp (.comp (.of (assocInv (unitObj B) P (dP.dual ⊗ R))) (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) (.of (blockCloseMirror dP R))) _, splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two_of]
  rfl

/-- θ's fifth cell (`lunitNat⁻¹`) in the slot: bc's `k9MirrorGen` at `blockCloseMirror dP R`. -/
theorem splitCell_theta₅_mirror :
    splitCellL dR.dual (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (lunit (P ⊗ (dP.dual ⊗ R)))) (.of (blockCloseMirror dP R))))))) (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (𝟙 (unitObj B) ⊗ₘ blockCloseMirror dP R)) (.of (lunit R))))))) ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) ◁ (lunitNat (blockCloseMirror dP R)).inv) =
    (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) ◁ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ◁ (k9MirrorGen dR.dual (blockCloseMirror dP R)).hom := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_two]
  rw [k9MirrorGen_hom_eq]
  rfl

/-- θ's sixth cell (`blockInterchange`) in the slot: bc's `k10MirrorGen`. -/
theorem splitCell_theta₆_mirror :
    splitCellL dR.dual (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (𝟙 (unitObj B) ⊗ₘ blockCloseMirror dP R)) (.of (lunit R))))))) (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R)))))))
      ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁
        ((α_ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (𝟙 (unitObj B) ⊗ₘ blockCloseMirror dP R) (lunit R)).inv ≫ (blockInterchange dS.ev (blockCloseMirror dP R)).inv ▷ lunit R ≫ (α_ (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom)) =
    (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) ◁
      ((α_ _ _ _).inv ≫ (k10MirrorGen dR.dual dS.ev (blockCloseMirror dP R)).hom ▷ (𝟙 dR.dual ⊗ₘ (lunit R)) ≫ (α_ _ _ _).hom) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft,
    splitCellL_comp _ _ (.comp (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.of (𝟙 (unitObj B) ⊗ₘ blockCloseMirror dP R))) (.of (lunit R))) _, splitCellL_comp _ _ (.comp (.comp (.of (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R)) (.of (dS.ev ⊗ₘ 𝟙 R))) (.of (lunit R))) _,
    splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two, splitCellL_assoc]
  rw [k10MirrorGen_hom_eq]
  rfl

/-- θ's seventh cell (`tensorIdLeft⁻¹`, `assocInvNat⁻¹`) in the slot: bc's `k11MirrorGen`. -/
theorem splitCell_theta₇_mirror :
    splitCellL dR.dual (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R))))))) (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (.comp (.of (assocInv S dS.dual R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R)))))))
      ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
        ((α_ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R) ((dS.ev ⊗ₘ 𝟙 R) ≫ (lunit R))).inv ≫
          ((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁ (tensorIdLeft S dS.dual (blockCloseMirror dP R)).inv ≫ (assocInvNat (𝟙 S) (𝟙 dS.dual) (blockCloseMirror dP R)).inv) ▷
            ((dS.ev ⊗ₘ 𝟙 R) ≫ (lunit R)) ≫
          (α_ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (assocInv S dS.dual R) ((dS.ev ⊗ₘ 𝟙 R) ≫ (lunit R))).hom)) =
    (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁
      ((α_ _ _ _).inv ≫ (k11MirrorGen dR.dual S dS.dual (blockCloseMirror dP R)).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ (lunit R))) ≫ (α_ _ _ _).hom) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft,
    splitCellL_comp _ _ (.comp (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.of (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R))) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R)))) _, splitCellL_comp _ _ (.comp (.comp (.of (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (.of (assocInv S dS.dual R))) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R)))) _,
    splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two, splitCellL_assoc]
  rfl

/-- θ's last cell (the two letters of `ρ` re-nested) in the slot, with the target read as the two-letter word `ρ ⊙ cB`: the
associator, the merge of `cB`'s four letters (bc's `χ₃` under `P'' ⊗ U_{R'}` and `χ⁻¹ ; λ`), and the merge of `ρ`'s two letters. -/
theorem splitCell_thetaEnd_mirror :
    splitCellL dR.dual (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (.comp (.of (assocInv S dS.dual R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R))))))) (.comp (.of (openRebracketMirror R P dP.dual S dS.dual)) (.of (closingCompBotMirror dS dP)))
      (α_ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (closingCompBotMirror dS dP)).inv =
    (α_ (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual R)) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ (lunit R)))).inv ≫
      ((𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫
        (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ≫
      (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))).hom ▷ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) := by
  conv_lhs => rw [← Category.comp_id (α_ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (closingCompBotMirror dS dP)).inv]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) (.comp (.of (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (.comp (.of (assocInv S dS.dual R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R)))))) _, splitCellL_assoc_inv]
  congr 1
  rw [← eqToHom_refl ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫
    closingCompBotMirror dS dP) rfl]
  erw [splitCellL_eqToHom, eqToHom_refl, Category.id_comp, Iso.inv_comp_eq, splitRight_two_mirror, splitLeft_comp_hom, splitRight_two_mirror,
    splitLeft_four_hom]
  dsimp only [Word.eval_comp, Word.eval_of, Iso.symm_hom, wordL_comp, wordL_of]
  simp only [Category.assoc]
  erw [Iso.eq_inv_comp, Iso.hom_inv_id]
  symm
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Category.comp_id,
    ← comp_whiskerRight, id_whiskerRight]
  skip

/-- The re-merge of the three carried `S`-factors (the tail of `assocInvNat_bcS_split_mirror`) is the inverse split of the word
`sA ⊙ (sE ⊙ sR)` followed by `tensorRightComp₃`: the collected constraints at the two bracketings of `U_{Bx} ⊗ bcS`. -/
theorem mergeS_eq_mirror :
    (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
      (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom) =
    (splitLeft dR.dual (.comp (.of (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom) := by
  rw [whiskerLeft_comp, Category.assoc, reassoc_of% DualPair.tensorLeftComp_natural_right]
  erw [Iso.eq_inv_comp]
  rw [splitRight_three_hom_mirror]
  dsimp only [Word.eval_comp, Word.eval_of, wordL_comp, wordL_of]
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (Category.id_comp _) rfl

/-- **The core of `pre_link_mirror`**: the slot cell of `θ = closeInterchangeMirror` between the two tensorator splits is the chain of the
bottom route's slot cells — `splitCellL` along the seven cells of `closeInterchange_hom_nested_mirror`, each computed by `splitCell_theta*`. -/
theorem coreSplit_eq_mirror :
    (tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ≫
        (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv =
      (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).inv) ≫
        (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))).inv ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).inv) ▷ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R)) ≫
      (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (α_ _ _ _).hom) ≫
      (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)).hom) ≫
        (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))).inv ≫
        (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ ((tensorLeftComp dR.dual (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)))).inv ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (tensorLeftComp dR.dual (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).inv)) ▷
        ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R))) ≫
      (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ ((α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (α_ _ _ _).hom)) ≫
      ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁
      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁
        ((α_ _ _ _).inv ≫
          ((tensorLeftComp dR.dual (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (k6Gen dS.ev P (dP.dual ⊗ R)).hom) ≫
              (tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (assocInv (unitObj B) P (dP.dual ⊗ R))).inv) ▷
            ((𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ≫
          (α_ _ _ _).hom)) ≫
      ((𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) ◁ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ◁
      ((α_ _ _ _).inv ≫
        ((tensorLeftComp dR.dual (assocInv (unitObj B) P (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (leftTwoUnitorAssocInv P (dP.dual ⊗ R)).hom)) ▷ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R)))) ≫
      ((𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) ◁ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ◁ (k9MirrorGen dR.dual (blockCloseMirror dP R)).hom) ≫
      ((𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) ◁
      ((α_ _ _ _).inv ≫ (k10MirrorGen dR.dual dS.ev (blockCloseMirror dP R)).hom ▷ (𝟙 dR.dual ⊗ₘ (lunit R)) ≫ (α_ _ _ _).hom)) ≫
      ((𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁
      ((α_ _ _ _).inv ≫ (k11MirrorGen dR.dual S dS.dual (blockCloseMirror dP R)).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ (lunit R))) ≫ (α_ _ _ _).hom)) ≫
      ((α_ (𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual R)) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ (lunit R)))).inv ≫
      ((𝟙 dR.dual ⊗ₘ (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫
        (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ≫
      (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))).hom ▷ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP)) := by
  have e : (tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ≫
        (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv =
      splitCellL dR.dual (.comp (.of (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))) (.comp (.of (openRebracketMirror R P dP.dual S dS.dual)) (.of (closingCompBotMirror dS dP))) (closeInterchangeMirror dS dP).hom := by
    erw [splitCellL_eq']
    rw [splitRight_two_mirror, splitRight_two_mirror]
    rfl
  rw [e, closeInterchange_hom_nested_mirror]
  erw [splitCellL_comp _ _ (.comp (.of (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R))))) _, splitCell_theta₁_mirror, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))) (.comp (.of ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))))))) _, splitCell_theta₂_mirror, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (assocInv (unitObj B) P (dP.dual ⊗ R))) (.comp (.of (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (.of (blockCloseMirror dP R)))))))) _, splitCell_theta₃_mirror, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (lunit (P ⊗ (dP.dual ⊗ R)))) (.of (blockCloseMirror dP R))))))) _, splitCell_theta₄_mirror, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (𝟙 (unitObj B) ⊗ₘ blockCloseMirror dP R)) (.of (lunit R))))))) _, splitCell_theta₅_mirror, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))) (.comp (.of (𝟙 (S ⊗ dS.dual) ⊗ₘ blockCloseMirror dP R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R))))))) _, splitCell_theta₆_mirror, splitCellL_comp _ _ (.comp (.of (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (.comp (.of (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (.comp (.of (assocInv S dS.dual R)) (.comp (.of (dS.ev ⊗ₘ 𝟙 R)) (.of (lunit R))))))) _, splitCell_theta₇_mirror, splitCell_thetaEnd_mirror]
  rfl

/-- The re-merge `M_S` of the three carried `S`-letters (the tail of `assocInvNat_bcS_split_mirror`), whiskered by `bcP R ⊗ U_{R'}`,
cancels against the first cell of `θ` in the slot (`splitCell_theta₁_mirror`), leaving the two associators. -/
theorem mergeS_whisker_theta₁_mirror :
    ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
      (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).inv) ≫
        (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))).inv ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).inv) ▷ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dP R)) ≫
      (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (α_ _ _ _).hom =
    (α_ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)).hom ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ (α_ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)).hom := by
  rw [mergeS_eq_mirror]
  dsimp only [Word.eval_comp, Word.eval_of, wordL_comp, wordL_of]
  rw [← Category.assoc, ← comp_whiskerRight]
  have hh := ((tensorFun B).map₂Iso (Iso.prod
      (Iso.refl (𝟙 dR.dual)) (tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)) :
    𝟙 dR.dual ×ₘ 
    ((assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≅
      𝟙 dR.dual ×ₘ 
      ((assocInv S dS.dual P ≫ (dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R)))).hom_inv_id
  simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv] at hh
  rw [Category.assoc, reassoc_of% hh, ← splitRight_three_hom_mirror]
  erw [Iso.inv_hom_id]
  rw [id_whiskerRight, Category.id_comp]

end Cattrace.ShadowDatum

namespace Cattrace.MonoidalBicategory

/-! ### Mates along the adjoint equivalence `a• ⊗ U_W ⊣ a ⊗ U_W`: `pentagonator` against `pentShiftRight`

`pentShiftRight X Y Z W : (U_X ⊗ a•) ⊙ a• ≅ a• ⊙ a• ⊙ (a ⊗ U_W)` is `pentagonator X Y Z W : (U_X ⊗ a•) ⊙ a• ⊙ (a• ⊗ U_W) ≅ a• ⊙ a•` with
the last factor moved across by the mate correspondence of `a• ⊗ U_W ⊣ a ⊗ U_W`; the two generic lemmas are the triangle identities
in the form the `pre_link_mirror` assembly needs (`prefixRegroupMirror` carries `pentShiftRight` and the counit, `rebracketPreMirror` carries `pentagonator`).
`tensorLeft_mapAdjunction_unit_mapId`, `pentShiftLeft_hom_mate_mirror` and `pentRev_hom_eq_pentShiftLeft_mirror` now live in
`ThreeBlockCells.PentRevCellsMirror` (in-place layering, 2026-11-15); `rebracketPre_inv_eq_mirror` stays here. -/

section PentRevShift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `rebracketPreMirror⁻¹` as a chain: split `ρ ⊗ U_v` into its two letters, `pentagonator` at the first, then `k16Gen` at the second. -/
theorem rebracketPre_inv_eq_mirror (x p t s v : B) :
    (rebracketPreMirror x p t s v).inv =
      𝟙 _ ⊗≫
        (assoc v s (t ⊗ p) ⊗ₘ 𝟙 x) ◁ (assoc v (s ⊗ (t ⊗ p)) x ◁
          (tensorLeftComp v (assoc s (t ⊗ p) x) (𝟙 s ⊗ₘ assoc t p x)).inv) ⊗≫
        (pentagonator v s (t ⊗ p) x).hom ▷ (𝟙 v ⊗ₘ (𝟙 s ⊗ₘ assoc t p x)) ⊗≫
        assoc (v ⊗ s) (t ⊗ p) x ◁ (k16Gen v s (assoc t p x)).hom ⊗≫ 𝟙 _ := by
  simp only [rebracketPreMirror, k16Gen, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
  bicategory

end PentRevShift

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-! ### The assembly of `pre_link_mirror` -/

/-- The two forms of the prefix rebracketing `(U ⊗ a•) ⊙ a• ⊙ (a• ⊗ U) ⊙ ((a• ⊗ U) ⊗ U) ⟶ a• ⊙ (a• ⊗ U) ⊙ a•`: with `pentagonator`
(as `rebracketPreMirror⁻¹` carries it) and with `pentShiftRight` and the counit (as `prefixRegroupMirror` carries it). -/
theorem prefixCell_eq_mirror :
    (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentagonator dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) = (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁ (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫ ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) := by
  rw [pentRev_hom_eq_pentShiftLeft_mirror]
  bicategory

/-- The slot part: the top's split of the S-word, the tensorator, `θ` in the slot and the split of `ρ ⊙ cB` equal the bottom's
`slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`, the merge of `cB`'s letters and the merge of `ρ`'s. -/
theorem slotIn_eq_mirror :
    (𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (      (slotCloseSplitMirror dR dS dP).hom ▷ assoc dR.dual P (dP.dual ⊗ R) ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).inv ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).inv ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        (k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).inv ▷
          ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁
              ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
                (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
            (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ⊗≫
        𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ≫ (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv) ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP))) =
      (𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))).hom ▷ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP)) ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP)) := by
  calc _ = 𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ ((slotCloseSplitMirror dR dS dP).hom ▷ assoc dR.dual P (dP.dual ⊗ R)) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).inv) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).inv ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ ((k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).inv ▷
          ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫
          assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁ ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
      (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ≫ (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv)) ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP)) := by
        bicategory
    _ = _ := by
        rw [coreSplit_eq_mirror]
        simp only [Category.assoc]
        erw [reassoc_of% mergeS_whisker_theta₁_mirror]
        rw [slotToCarriedMirror_hom, boxPastCloseMirror_hom]
        bicategory

/-- The right-hand side of `pre_link_mirror`, with `preTopMirror` unfolded and regrouped: the slot part under the outer prefix, then `rebracketPreMirror⁻¹`. -/
theorem preTop_link_eq_mirror :
      preTopMirror dR dS dP ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
        (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) =
      𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (      (slotCloseSplitMirror dR dS dP).hom ▷ assoc dR.dual P (dP.dual ⊗ R) ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).inv ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).inv ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        (k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).inv ▷
          ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁
              ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
                (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
            (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ⊗≫
        𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ≫ (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv) ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
  rw [preTop_eq_mirror, assocInvNat_bcS_split_mirror]
  bicategory

/-- The top side in normal form: the bottom's slot cells, the merges of `cB`, then the prefix rebracketing with `pentagonator`. -/
theorem top_normal_mirror :
    𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (      (slotCloseSplitMirror dR dS dP).hom ▷ assoc dR.dual P (dP.dual ⊗ R) ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).inv ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).inv ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        (k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).inv ▷
          ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R))) ◁
              ((tensorLeftComp dR.dual ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
                (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).hom)) ≫
            (tensorLeftComp dR.dual (assocInv S dS.dual P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P) (dP.dual ⊗ R)).hom)) ⊗≫
        𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ≫ (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv) ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) =
      𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev) ⊗≫ (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentagonator dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
  rw [slotIn_eq_mirror, rebracketPre_inv_eq_mirror]
  calc _ = 𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (((tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))).hom ≫ (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))).inv) ▷ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ▷ braid dR.dual R ▷ dR.ev) ⊗≫
          (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentagonator dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- The bottom route in normal form: the slot cells, the prefix rebracketing with `pentShiftRight` (`k12MirrorGen` cancelled against `S1`),
then the merges of `cB` (`χ₃`, and `χ⁻¹ ; λ` as one `tensorLeftComp`). -/
theorem preBot_normal_mirror :
    preBotMirror dR dS dP =
      𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁ (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫ ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev) ⊗≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
  unfold preBotMirror
  rw [prefixRegroupMirror_hom]
  calc _ = 𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁ (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫ ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev) ⊗≫
          assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (((k12MirrorGen dR.dual S dS.dual (blockCloseMirror dP R)).hom ≫ ((tensorIdLeft dR.dual S (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).inv ▷ assoc dR.dual S (dS.dual ⊗ R) ≫ (assocNat (𝟙 dR.dual) (𝟙 S) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).hom)) ▷ ((((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev)) ⊗≫
          assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom) ▷ braid dR.dual R ▷ dR.ev) ⊗≫
          assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ ((((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (𝟙 dR.dual ×ₘ blockCloseMirror dS R)).inv ≫ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompBotMirror dS dP))) ▷ braid dR.dual R ▷ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
        bicategory
    _ = _ := by
        rw [k12Gen_hom_comp_cancel_mirror, ← tensorRightComp_hom_eq_mapComp_inv_mirror]
        bicategory

/-- The two normal forms agree: the merges of `cB` pass the prefix rebracketing (whisker exchange), and `prefixCell_eq_mirror`. -/
theorem normal_eq_mirror :
    𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁ (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫ ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev) ⊗≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) =
      𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev) ⊗≫ (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentagonator dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
  calc _ = 𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
          ((𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁ (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫ ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ ((((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev)) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
        bicategory
    _ = 𝟙 (closingWordMirror dR dS dP) ⊗≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 ((((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R)) ⊗≫ (slotToCarriedMirror dR dS dP).hom ▷ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ⊗≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (boxPastCloseMirror dR dS dP).hom ⊗≫ 𝟙 (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
          (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ◁ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp dR.dual (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (blockCloseMirror dS R)).hom) ▷ braid dR.dual R ▷ dR.ev) ≫ (𝟙 ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁ (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫ ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ⊗≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ▷ (((𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R) ≫ dR.ev)) ⊗≫ 𝟙 (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev) := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [← prefixCell_eq_mirror]
        bicategory

end Cattrace.ShadowDatum
