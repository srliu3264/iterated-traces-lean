import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlat

/-!
# The splitting cell `w1MirrorGen` as the collected tensorators along the pair word (upper side)

(G2 hand su; brick for `lem_three_block_openings_sort_bot_upper`, step S1°; the mirror of G4 hand SB's `SplitGenericCellsFlat` and of the
`− ⊗ 𝟙 W` section of `WordSplitAssoc`, under the dictionary of `def_shadow_functor_either_side`: the box in the slot `𝟙 W ⊗ₘ (−)`,
`tensorRight ↔ tensorLeft`, `tensorRightComp ↔ tensorLeftComp`, `L ↔ R`, `a ↔ a•`, tensor factors reversed. Design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 aab8048c §3 (ii), §5.)

* The aliases `wordL W w := wordSplit (tensorLeft W) w`, `splitLeft W w := wordSplitIso (tensorLeft W) w` carry the reduced objects
  `W ⊗ X` in their declared types (the kit's words live at `(tensorLeft W).obj X`, which `simp` and `bicategory` do not identify with
  `W ⊗ X`); `wordL_of`, `wordL_comp`, `splitLeft_of`, `splitLeft_comp_hom` unfold a split ONE NODE at a time in well-typed form, and
  `splitLeft_assoc`, `splitLeft_whiskerLeft`, `splitLeft_refine_left/right` are MS's pseudofunctor-generic facts (`WordSplitAssoc`,
  `StrongTransNaturalityFlat`) at `F = tensorLeft W`, by `exact`. One difference from the `tensorRight` section: `(tensorLeft W).mapComp f g`
  is `(tensorLeftComp W f g).symm` only up to `unitors_equal` (`TensorWith.tensorLeft_mapComp_eq`: `ρ_ (𝟙 W)` against `λ_ (𝟙 W)`), so
  `splitLeft_comp_hom` is a rewrite, not `rfl`.
* `w1MirrorGen_hom_eq`: the `hom` of `KappaMirrorGenericCells2.w1MirrorGen W dY M N` (six `tensorLeftComp⁻¹` splitting `𝟙 W ⊗ₘ (M ⊙ T_Y ⊙ N)`
  into its seven whiskered factors) is `splitLeft W (pairWordMirror dY M N)` — the tensorators collected along the tree
  `M ⊙ ((T₁ ⊙ (T₂ ⊙ (T₃ ⊙ (T₄ ⊙ T₅)))) ⊙ N)` of `pairWordMirror`, whose evaluation is `M ⊙ (T_Y ⊙ N)` by `rfl` — followed by the four
  associators `flatPairMirror` that flatten the tree to the right-nested seven-factor word. With it the splittings `k1Mirror = w1Mirror =
  w1MirrorGen` become words of the kit, so the facts about `wordSplitIso` apply to them (the proof of S1° in `SortBotSplitMirror`).

The abbreviations carry their boundaries written out (`triFiveMirror`, `flatPairMirror`, `splitPairWMirror`), for the reason given in
`SplitGenericCellsFlat` (a `splitRight`/`splitLeft` left with the target `wordR`/`wordL W w` leaks the spelling `(tensorLeft W).obj X` of
the objects into the neighbouring implicit arguments, after which `simp`, `rw` and `bicategory` refuse to work).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `w` mapped factor by factor by `𝟙 W ⊗ₘ −` (`wordSplit (tensorLeft W) w`), objects written out. Mirror of `wordR`. -/
abbrev wordL (W : B) {X Y : B} (w : Word X Y) : W ⊗ X ⟶ W ⊗ Y := wordSplit (tensorLeft W) w

/-- The tensorators splitting `𝟙 W ⊗ₘ w.eval` along the tree (`wordSplitIso (tensorLeft W) w`), 1-cells written out. Mirror of
`splitRight`. -/
abbrev splitLeft (W : B) {X Y : B} (w : Word X Y) : (𝟙 W ⊗ₘ w.eval) ≅ wordL W w :=
  wordSplitIso (tensorLeft W) w

@[simp] theorem wordL_of (W : B) {X Y : B} (f : X ⟶ Y) : wordL W (.of f) = 𝟙 W ⊗ₘ f := rfl

@[simp] theorem wordL_comp (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    wordL W (.comp w₁ w₂) = wordL W w₁ ≫ wordL W w₂ := rfl

@[simp] theorem splitLeft_of (W : B) {X Y : B} (f : X ⟶ Y) : splitLeft W (.of f) = Iso.refl (𝟙 W ⊗ₘ f) := rfl

/-- One node of `splitLeft`, in the reduced types: the tensorator `(tensorLeftComp W _ _)⁻¹` at the node, then the two halves
(`wordSplitIso_comp_hom` at `tensorLeft W`, the constraint read through `tensorLeft_mapComp_eq`). -/
theorem splitLeft_comp_hom (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (splitLeft W (.comp w₁ w₂)).hom =
      (tensorLeftComp W w₁.eval w₂.eval).inv ≫ (splitLeft W w₁).hom ▷ (𝟙 W ⊗ₘ w₂.eval) ≫
        wordL W w₁ ◁ (splitLeft W w₂).hom := by
  have h := wordSplitIso_comp_hom (tensorLeft W) w₁ w₂
  rw [tensorLeft_mapComp_eq] at h
  exact h

theorem splitLeft_refine_right (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (splitLeft W (.comp w₁ w₂)).hom =
      (splitLeft W (.comp w₁ (.of w₂.eval))).hom ≫ wordL W w₁ ◁ (splitLeft W w₂).hom :=
  wordSplitIso_refine_right (tensorLeft W) w₁ w₂

theorem splitLeft_refine_left (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (splitLeft W (.comp w₁ w₂)).hom =
      (splitLeft W (.comp (.of w₁.eval) w₂)).hom ≫ (splitLeft W w₁).hom ▷ wordL W w₂ :=
  wordSplitIso_refine_left (tensorLeft W) w₁ w₂

/-- `splitLeft` against the associator of the box: `⊗.map₂ (𝟙 ×ₘ a°) ; split (w₁ ⊙ (w₂ ⊙ w₃)) = split ((w₁ ⊙ w₂) ⊙ w₃) ; a°`. Mirror of
`splitRight_assoc`. -/
theorem splitLeft_assoc (W : B) {X Y Z V : B} (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ w₁.eval w₂.eval w₃.eval).hom) ≫ (splitLeft W (.comp w₁ (.comp w₂ w₃))).hom =
      (splitLeft W (.comp (.comp w₁ w₂) w₃)).hom ≫ (α_ (wordL W w₁) (wordL W w₂) (wordL W w₃)).hom :=
  wordSplitIso_assoc (tensorLeft W) w₁ w₂ w₃

/-- `splitLeft` against a 2-cell under `w₁ ◁ −` in the box. Mirror of `splitRight_whiskerLeft`. -/
theorem splitLeft_whiskerLeft (W : B) {X Y Z : B} (w₁ : Word X Y) {w₂ w₂' : Word Y Z} (θ : w₂.eval ⟶ w₂'.eval)
    (θ' : wordL W w₂ ⟶ wordL W w₂')
    (h : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (splitLeft W w₂').hom = (splitLeft W w₂).hom ≫ θ') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (w₁.eval ◁ θ)) ≫ (splitLeft W (.comp w₁ w₂')).hom =
      (splitLeft W (.comp w₁ w₂)).hom ≫ wordL W w₁ ◁ θ' :=
  wordSplitIso_whiskerLeft (tensorLeft W) w₁ θ θ' h

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The five letters of the mirrored triangle `T_Y = R•_Y ⊙ (U_Y ⊗ C'_Y) ⊙ a•_{Y,Y',Y} ⊙ (E'_Y ⊗ U_Y) ⊙ L_Y`, right-nested as `dY.T` unfolds.
Mirror of `triangleWord`. -/
def triangleWordMirror {Y : B} (dY : ShadowDatum .upper Y) : Word Y Y :=
  .comp (.of (runitInv Y)) (.comp (.of (𝟙 Y ⊗ₘ dY.coev)) (.comp (.of (assocInv Y dY.dual Y))
    (.comp (.of (dY.ev ⊗ₘ 𝟙 Y)) (.of (lunit Y)))))

/-- The pair word `M ⊙ (T_Y ⊙ N)`, its evaluation `M ≫ (dY.T ≫ N)` by `rfl`. Mirror of `pairWord`. -/
def pairWordMirror {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) : Word X Z :=
  .comp (.of M) (.comp (triangleWordMirror dY) (.of N))

/-- The five factors of the mirrored triangle in the slot `𝟙 W ⊗ₘ (−)`. Mirror of `triFive`. -/
abbrev triFiveMirror (W : B) {Y : B} (dY : ShadowDatum .upper Y) : W ⊗ Y ⟶ W ⊗ Y :=
  (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫ (𝟙 W ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
    (𝟙 W ⊗ₘ lunit Y)

/-- The four associators flattening the tree of `pairWordMirror` to the right-nested seven-factor word. Mirror of `flatPair`. -/
abbrev flatPairMirror (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (𝟙 W ⊗ₘ M) ≫ (triFiveMirror W dY ≫ (𝟙 W ⊗ₘ N)) ⟶
      (𝟙 W ⊗ₘ M) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫ (𝟙 W ⊗ₘ assocInv Y dY.dual Y) ≫
        (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ N) :=
  (𝟙 W ⊗ₘ M) ◁ flattenFive (𝟙 W ⊗ₘ runitInv Y) (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) (𝟙 W ⊗ₘ assocInv Y dY.dual Y)
    (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (𝟙 W ⊗ₘ N)

/-- `splitLeft` at the pair word, its boundary written out. Mirror of `splitPairW`. -/
abbrev splitPairWMirror (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (𝟙 W ⊗ₘ (M ≫ (dY.T ≫ N))) ≅ (𝟙 W ⊗ₘ M) ≫ (triFiveMirror W dY ≫ (𝟙 W ⊗ₘ N)) :=
  splitLeft W (pairWordMirror dY M N)

/-- The `hom` of `w1MirrorGen` is the collected tensorators along the pair word followed by the flattening associators. Mirror of
`w1Gen_hom_eq`. -/
theorem w1MirrorGen_hom_eq (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (w1MirrorGen W dY M N).hom = (splitPairWMirror W dY M N).hom ≫ flatPairMirror W dY M N := by
  simp only [w1MirrorGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    splitPairWMirror, pairWordMirror, triangleWordMirror, splitLeft_comp_hom, splitLeft_of, wordL_comp, wordL_of, Word.eval_comp,
    Word.eval_of, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc, flattenFive, flatPairMirror,
    triFiveMirror]
  bicategory

end Cattrace.ShadowDatum
