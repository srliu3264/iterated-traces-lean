import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The box-moving cells of `kappaBotMirror` at the composite box, decomposed (S2° of `lem_three_block_openings_sort_bot_upper_levels`)

(G2 hand su; the mirror of G4 hand SB's `SortBotBoxDecomp` under the dictionary of `def_shadow_functor_either_side`.)
`kappaBotMirror = kappaMirror dR dS M G` moves the composite box `G = N ⊙ (T_P ⊙ Q)` through the closing word of `S` at once, in the slot
`1_{R'} ⊗ (−)`, by `k9Mirror dR G`, `k10Mirror dR dS G`, `k11Mirror dR dS G`, `k12Mirror dR dS G` (`ShadowRearrangementUpper`). The sorting needs
these cells at the seven FACTORS of `G`: `k9Mirror_at_box` … `k12Mirror_at_box` write each as the splitting of `1 ⊗ G` along the pair word
`pairWordMirror dP N Q` (`SplitGenericCellsFlatMirror`), the seven generic cells at the factors pasted (`BoxMoveGenericCellsFlatMirror.k*FlatBMirror`,
here `k*FlatPairMirror`), and the merging on the other side — the rfl bridges `k*Mirror_eq_k*MirrorGen` (`KappaMirrorGenericCells(2)`) and
`k*MirrorGen_eval_hom` (`BoxMoveGenericCellsFlatMirror`), with every boundary written out (`triFiveLLMirror`, `triFiveLLLMirror`,
`splitPairLLMirror`, `splitPairLLLMirror`, `k*FlatPairMirror`), for the reason given in `SplitGenericCellsFlat`. `k13Mirror_at_box` does the same
for the join `k13° = blockUnitMerge (1 ⊗ M) (1' ⊗ G)`: the join at `N` (the cell of bc's `boxMoveNMirror`) with the rest of `G` carried along, by
the naturality of the join in its second block (`TensoratorCellsNatural.blockUnitMerge_natural_right`) and
`BlockUnitMergeComp.blockUnitMerge_comp_right`. Every cell genuine; registry `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The five factors of the mirrored closing word of `Y` carried as `𝟙 W ⊗ₘ (𝟙 V ⊗ₘ −)`. Mirror of `triFiveRR`. -/
abbrev triFiveLLMirror (V W : B) {Y : B} (dY : ShadowDatum .upper Y) : W ⊗ (V ⊗ Y) ⟶ W ⊗ (V ⊗ Y) :=
  (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ runitInv Y)) ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ dY.coev))) ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ assocInv Y dY.dual Y)) ≫
    (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y))) ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ lunit Y))

/-- The five factors carried as `𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ −))`. Mirror of `triFiveRRR`. -/
abbrev triFiveLLLMirror (A Y₁ W : B) {Y : B} (dY : ShadowDatum .upper Y) : W ⊗ (Y₁ ⊗ (A ⊗ Y)) ⟶ W ⊗ (Y₁ ⊗ (A ⊗ Y)) :=
  (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)))) ≫
    (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ assocInv Y dY.dual Y))) ≫ (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)))) ≫
    (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ lunit Y)))

/-- `splitLL` at the pair word, boundary written out. Mirror of `splitPairRR`. -/
abbrev splitPairLLMirror (V W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ (M ≫ (dY.T ≫ N)))) ≅ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ M)) ≫ (triFiveLLMirror V W dY ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ N))) :=
  splitLL V W (pairWordMirror dY M N)

/-- `splitLLL` at the pair word, boundary written out. Mirror of `splitPairRRR`. -/
abbrev splitPairLLLMirror (A Y₁ W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ (M ≫ (dY.T ≫ N))))) ≅
      (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ M))) ≫ (triFiveLLLMirror A Y₁ W dY ≫ (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ N)))) :=
  splitLLL A Y₁ W (pairWordMirror dY M N)

/-- `k9FlatBMirror` at the pair word: the seven cells `k9MirrorGen` at the factors, pasted; boundary written out. Mirror of `k9FlatPair`. -/
abbrev k9FlatPairMirror (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ M)) ≫ (triFiveLLMirror (unitObj B) W dY ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)))) ≫ (𝟙 W ⊗ₘ lunit Z) ≅
      (𝟙 W ⊗ₘ lunit X) ≫ ((𝟙 W ⊗ₘ M) ≫ (triFiveMirror W dY ≫ (𝟙 W ⊗ₘ N))) :=
  k9FlatBMirror W (pairWordMirror dY M N)

/-- Mirror of `k10FlatPair`. -/
abbrev k10FlatPairMirror (W : B) {V V' : B} (E : V ⟶ V') {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((𝟙 W ⊗ₘ (𝟙 V ⊗ₘ M)) ≫ (triFiveLLMirror V W dY ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ N)))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Z)) ≅
      (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ≫ ((𝟙 W ⊗ₘ (𝟙 V' ⊗ₘ M)) ≫ (triFiveLLMirror V' W dY ≫ (𝟙 W ⊗ₘ (𝟙 V' ⊗ₘ N)))) :=
  k10FlatBMirror W E (pairWordMirror dY M N)

/-- Mirror of `k11FlatPair`. -/
abbrev k11FlatPairMirror (W Y₁ A : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ M))) ≫ (triFiveLLLMirror A Y₁ W dY ≫ (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ N))))) ≫
        (𝟙 W ⊗ₘ assocInv Y₁ A Z) ≅
      (𝟙 W ⊗ₘ assocInv Y₁ A X) ≫
        ((𝟙 W ⊗ₘ (𝟙 (Y₁ ⊗ A) ⊗ₘ M)) ≫ (triFiveLLMirror (Y₁ ⊗ A) W dY ≫ (𝟙 W ⊗ₘ (𝟙 (Y₁ ⊗ A) ⊗ₘ N)))) :=
  k11FlatBMirror W Y₁ A (pairWordMirror dY M N)

/-- Mirror of `k12FlatPair`. -/
abbrev k12FlatPairMirror (W Y₁ A : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((𝟙 (W ⊗ Y₁) ⊗ₘ (𝟙 A ⊗ₘ M)) ≫ (triFiveLLMirror A (W ⊗ Y₁) dY ≫ (𝟙 (W ⊗ Y₁) ⊗ₘ (𝟙 A ⊗ₘ N)))) ≫ assoc W Y₁ (A ⊗ Z) ≅
      assoc W Y₁ (A ⊗ X) ≫
        ((𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ M))) ≫ (triFiveLLLMirror A Y₁ W dY ≫ (𝟙 W ⊗ₘ (𝟙 Y₁ ⊗ₘ (𝟙 A ⊗ₘ N))))) :=
  k12FlatBMirror W Y₁ A (pairWordMirror dY M N)

variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- S2° (k9°): `k9Mirror dR G` at the composite box `G = N ⊙ (T_P ⊙ Q)` is the seven `k9MirrorGen` at the factors of `G`, between the
splittings. Mirror of `k9_at_box`. -/
theorem k9Mirror_at_box :
    (k9Mirror dR (N ≫ (dP.T ≫ Q))).hom =
      (𝟙 dR.dual ⊗ₘ lunit S) ◁ (splitPairWMirror dR.dual dP N Q).hom ≫ (k9FlatPairMirror dR.dual dP N Q).inv ≫
        (splitPairLLMirror (unitObj B) dR.dual dP N Q).inv ▷ (𝟙 dR.dual ⊗ₘ lunit R) := by
  rw [k9Mirror_eq_k9MirrorGen]
  exact k9MirrorGen_eval_hom dR.dual (pairWordMirror dP N Q)

/-- Mirror of `k10_at_box`. -/
theorem k10Mirror_at_box :
    (k10Mirror dR dS (N ≫ (dP.T ≫ Q))).hom =
      (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ (splitPairLLMirror (unitObj B) dR.dual dP N Q).hom ≫
        (k10FlatPairMirror dR.dual dS.ev dP N Q).inv ≫
        (splitPairLLMirror (S ⊗ dS.dual) dR.dual dP N Q).inv ▷ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) := by
  rw [k10Mirror_eq_k10MirrorGen]
  exact k10MirrorGen_eval_hom dR.dual dS.ev (pairWordMirror dP N Q)

/-- Mirror of `k11_at_box`. -/
theorem k11Mirror_at_box :
    (k11Mirror dR dS (N ≫ (dP.T ≫ Q))).hom =
      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (splitPairLLMirror (S ⊗ dS.dual) dR.dual dP N Q).hom ≫
        (k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ≫
        (splitPairLLLMirror dS.dual S dR.dual dP N Q).inv ▷ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) := by
  rw [k11Mirror_eq_k11MirrorGen]
  exact k11MirrorGen_eval_hom dR.dual S dS.dual (pairWordMirror dP N Q)

/-- Mirror of `k12_at_box`. -/
theorem k12Mirror_at_box :
    (k12Mirror dR dS (N ≫ (dP.T ≫ Q))).hom =
      assoc dR.dual S (dS.dual ⊗ S) ◁ (splitPairLLLMirror dS.dual S dR.dual dP N Q).hom ≫
        (k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ≫
        (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ assoc dR.dual S (dS.dual ⊗ R) := by
  rw [k12Mirror_eq_k12MirrorGen]
  exact k12MirrorGen_eval_hom dR.dual S dS.dual (pairWordMirror dP N Q)

/-- S2° (k13°): the join `blockUnitMerge (1 ⊗ M) (1' ⊗ G)` at the composite box `G = N ⊙ (T_P ⊙ Q)` is the join at `N` (bc's `boxMoveNMirror`
cell) with the rest of `G` carried along: the tensorator splitting `1' ⊗ G` at `N`, the naturality of the join in its second block
(`blockUnitMerge_natural_right`), `blockUnitMerge_comp_right`. Mirror of `k13_at_box`. -/
theorem k13Mirror_at_box :
    (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom =
      ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
          (tensorFun B).map₂ ((𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).inv :
            (𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ⟶
              (𝟙 (dR.dual ⊗ S) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))))) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
          (tensorLeftComp (dR.dual ⊗ S) (𝟙 dS.dual ⊗ₘ N) (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q))).inv ≫
        (α_ _ _ _).inv ≫
        (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).hom ▷ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q))) ≫
        (compTensorLeftId (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q))).hom ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).hom :
          ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))) ⟶
            ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))))) := by
  have h := blockUnitMerge_natural_right (𝟙 dR.dual ⊗ₘ M) (tensorLeftComp dS.dual N (dP.T ≫ Q)).inv
  rw [blockUnitMerge_comp_right] at h
  have hinv : (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).inv :
        ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ⟶
          ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))))) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).hom :
        ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))) ⟶
          ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))))) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp]
    have e : (𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).inv :
          ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ⟶
            ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q))))) ≫
        (𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).hom :
          ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))) ⟶
            ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id]
  calc (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom
      = (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).inv :
            ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ⟶
              ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))))) ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (tensorLeftComp dS.dual N (dP.T ≫ Q)).hom :
            ((𝟙 dR.dual ⊗ₘ M) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (dP.T ≫ Q)))) ⟶
              ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))))) := by
        rw [hinv, Category.comp_id]
    _ = _ := by
        rw [← reassoc_of% h]

end Cattrace.ShadowDatum
