import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# The splitting cell `w1Gen` as the collected tensorators along the pair word

(G4 hand SB; brick for `lem_three_block_openings_sort_bot`, step S1.) `SplitGenericCells.w1Gen W dY M N` splits
`(M ⊙ T_Y ⊙ N) ⊗ 1_W` into its seven whiskered factors by six `tensorRightComp⁻¹` glued by `≪⊗≫`. Here the same cell is
written through MS's flattening kit: `w1Gen_hom_eq` says its `hom` is `splitRight W (pairWord dY M N)` — the tensorators collected
along the tree `M ⊙ ((T₁ ⊙ (T₂ ⊙ (T₃ ⊙ (T₄ ⊙ T₅)))) ⊙ N)` of `pairWord`, whose evaluation is `M ⊙ (T_Y ⊙ N)` by `rfl` —
followed by the four associators `flatPair` that flatten the tree to the right-nested seven-factor word. With it the
splittings of the pair words become words of the kit, so the facts about `wordSplitIso` (`WordSplitAssoc`: against the
associator, under a whiskering, refined letter by letter) apply to `k1 = w1 = w1Gen` (`SplitGenericCells`).

The abbreviations carry their boundaries written out (`triFive`, `flatPair`, `splitPairW`): the kit's words live at
`(tensorRight W).obj X`, and a `splitRight` whose target is left as `wordR W w` leaks that spelling of the objects into
the terms next to it, after which `simp`, `rw` and `bicategory` refuse to work (see `KappaGenericCellsComp`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

def triangleWord {Y : B} (dY : ShadowDatum .lower Y) : Word Y Y :=
  .comp (.of (lunitInv Y)) (.comp (.of (dY.coev ⊗ₘ 𝟙 Y)) (.comp (.of (assoc Y dY.dual Y))
    (.comp (.of (𝟙 Y ⊗ₘ dY.ev)) (.of (runit Y)))))

def pairWord {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) : Word X Z :=
  .comp (.of M) (.comp (triangleWord dY) (.of N))

abbrev flattenFive {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : B} (t₁ : a₀ ⟶ a₁) (t₂ : a₁ ⟶ a₂) (t₃ : a₂ ⟶ a₃) (t₄ : a₃ ⟶ a₄) (t₅ : a₄ ⟶ a₅)
    (g : a₅ ⟶ a₆) : (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) ≫ g ⟶ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ g :=
  (α_ t₁ (t₂ ≫ t₃ ≫ t₄ ≫ t₅) g).hom ≫ t₁ ◁ ((α_ t₂ (t₃ ≫ t₄ ≫ t₅) g).hom ≫ t₂ ◁ ((α_ t₃ (t₄ ≫ t₅) g).hom ≫
    t₃ ◁ (α_ t₄ t₅ g).hom))

abbrev triFive (W : B) {Y : B} (dY : ShadowDatum .lower Y) : Y ⊗ W ⟶ Y ⊗ W :=
  (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫
    (runit Y ⊗ₘ 𝟙 W)

abbrev flatPair (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (M ⊗ₘ 𝟙 W) ≫ (triFive W dY ≫ (N ⊗ₘ 𝟙 W)) ⟶
      (M ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 W) ≫
        ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (N ⊗ₘ 𝟙 W) :=
  (M ⊗ₘ 𝟙 W) ◁ flattenFive (lunitInv Y ⊗ₘ 𝟙 W) ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) (assoc Y dY.dual Y ⊗ₘ 𝟙 W)
    ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W) (N ⊗ₘ 𝟙 W)

/-- `splitRight` at the pair word, its boundary written out. -/
abbrev splitPairW (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((M ≫ (dY.T ≫ N)) ⊗ₘ 𝟙 W) ≅ (M ⊗ₘ 𝟙 W) ≫ (triFive W dY ≫ (N ⊗ₘ 𝟙 W)) :=
  splitRight W (pairWord dY M N)

theorem w1Gen_hom_eq (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (w1Gen W dY M N).hom = (splitPairW W dY M N).hom ≫ flatPair W dY M N := by
  simp only [w1Gen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    splitPairW, pairWord, triangleWord, splitRight_comp_hom, splitRight_of, wordR_comp, wordR_of, Word.eval_comp, Word.eval_of,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc, flattenFive, flatPair, triFive]
  bicategory

end Cattrace.ShadowDatum
