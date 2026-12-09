import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlat

/-!
# The two splittings of the three-block closed form agree in the slot (S1 of `lem_three_block_openings_sort_bot`)

(G4 hand SB.) The canonical opening splits `((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q)) ⊗ 1_{R'}` by `k1 dR dP F Q` then `w1 dR dS M N`
(bc's `splitIso`); the bottom route carries the associator `a°_1` of the box through `Sh_R` and splits by `k1 dR dS M G`
then `w1Gen` at `G = N ⊙ (T_P ⊙ Q)` (`ThreeBlockOpeningsSortBot.splitBottom`). `bottomSlot_eq` says the two slot contents
agree up to the coherence of `⊙`: both are the collected tensorators `splitClW` along the fourteen-letter tree
`(M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)`, by `splitRight_assoc` (twice, the inner one under `M ◁` by `splitRight_whiskerLeft`) and
the refinements `splitRight_refine_left` / one node of `splitRight_comp_hom` (`WordSplitAssoc`), the rest being
associators of `⊙` (`bicategory`). Every `splitRight` is wrapped in an abbreviation with its boundary written out
(`splitMidW`, `splitTW`, `splitClW`, `splitSNPQ`, `splitSG`), for the reason given in `SplitGenericCellsFlat`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The fourteen factors of `splitWord` in the slot (everything between `C'_R` and `b ⊙ E'_R`). -/
abbrev flatFourteen : R ⊗ dR.dual ⟶ R ⊗ dR.dual :=
  (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
    ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫
    ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
    (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual)

/-- The six factors of the pair `P` after `(N ⊗ 1)`. -/
abbrev flatSixP : P ⊗ dR.dual ⟶ R ⊗ dR.dual :=
  (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
    ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual)

/-- `splitRight` at `M ⊙ ((T_S ⊙ N) ⊙ (T_P ⊙ Q))`. -/
abbrev splitMidW : ((M ≫ ((dS.T ≫ N) ≫ (dP.T ≫ Q))) ⊗ₘ 𝟙 dR.dual) ≅
    (M ⊗ₘ 𝟙 dR.dual) ≫ ((triFive dR.dual dS ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))) :=
  splitRight dR.dual (.comp (.of M) (.comp (.comp (triangleWord dS) (.of N)) (.comp (triangleWord dP) (.of Q))))

/-- `splitRight` at `M ⊙ (T_S ⊙ (N ⊙ (T_P ⊙ Q)))`. -/
abbrev splitTW : ((M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q)))) ⊗ₘ 𝟙 dR.dual) ≅
    (M ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dS ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)))) :=
  splitRight dR.dual (.comp (.of M) (.comp (triangleWord dS) (pairWord dP N Q)))

/-- `splitRight` at `(M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)`. -/
abbrev splitClW : (((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≅
    ((M ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dS ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) :=
  splitRight dR.dual (.comp (pairWord dS M N) (.comp (triangleWord dP) (.of Q)))

/-- `splitRight` at `(T_S ⊙ N) ⊙ (T_P ⊙ Q)`. -/
abbrev splitSNPQ : (((dS.T ≫ N) ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≅
    (triFive dR.dual dS ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) :=
  splitRight dR.dual (.comp (.comp (triangleWord dS) (.of N)) (.comp (triangleWord dP) (.of Q)))

/-- `splitRight` at `T_S ⊙ (N ⊙ (T_P ⊙ Q))`. -/
abbrev splitSG : ((dS.T ≫ (N ≫ (dP.T ≫ Q))) ⊗ₘ 𝟙 dR.dual) ≅
    triFive dR.dual dS ≫ ((N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))) :=
  splitRight dR.dual (.comp (triangleWord dS) (pairWord dP N Q))

/-- The slot content of the bottom route's splitting: `Sh_R(a°)`'s two cells, `k1 dR dS M G` and `w1Gen` at `G` under the six factors. -/
abbrev bottomSlot : (((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ⟶ flatFourteen dR dS dP M N Q :=
  (tensorFun B).map₂ ((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
    (tensorFun B).map₂ ((M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
    (splitPairW dR.dual dS M (N ≫ (dP.T ≫ Q))).hom ≫ flatPair dR.dual dS M (N ≫ (dP.T ≫ Q)) ≫
    (M ⊗ₘ 𝟙 dR.dual) ◁ (lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
      ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (runit S ⊗ₘ 𝟙 dR.dual) ◁
        ((splitPairW dR.dual dP N Q).hom ≫ flatPair dR.dual dP N Q)

/-- The slot content of `splitIso`: `k1 dR dP F Q`, then `w1 dR dS M N` before the six factors of `P`. -/
abbrev canonicalSlot : (((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ⟶
    ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
      ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ flatSixP dR dP Q :=
  (splitPairW dR.dual dP (M ≫ (dS.T ≫ N)) Q).hom ≫ flatPair dR.dual dP (M ≫ (dS.T ≫ N)) Q ≫
    ((splitPairW dR.dual dS M N).hom ≫ flatPair dR.dual dS M N) ▷ flatSixP dR dP Q

set_option maxHeartbeats 1600000 in
/-- The two splittings agree in the slot. -/
theorem bottomSlot_eq : bottomSlot dR dS dP M N Q = canonicalSlot dR dS dP M N Q ⊗≫ 𝟙 (flatFourteen dR dS dP M N Q) := by
  have hA : (tensorFun B).map₂ ((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (splitMidW dR dS dP M N Q).hom =
      (splitClW dR dS dP M N Q).hom ≫
        (α_ (M ⊗ₘ 𝟙 dR.dual) (triFive dR.dual dS ≫ (N ⊗ₘ 𝟙 dR.dual)) (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))).hom :=
    splitRight_assoc dR.dual (.of M) (.comp (triangleWord dS) (.of N)) (.comp (triangleWord dP) (.of Q))
  have hA' : (tensorFun B).map₂ ((α_ dS.T N (dP.T ≫ Q)).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (splitSG dR dS dP N Q).hom =
      (splitSNPQ dR dS dP N Q).hom ≫
        (α_ (triFive dR.dual dS) (N ⊗ₘ 𝟙 dR.dual) (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))).hom :=
    splitRight_assoc dR.dual (triangleWord dS) (.of N) (.comp (triangleWord dP) (.of Q))
  have hB : (tensorFun B).map₂ ((M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (splitTW dR dS dP M N Q).hom =
      (splitMidW dR dS dP M N Q).hom ≫
        (M ⊗ₘ 𝟙 dR.dual) ◁ (α_ (triFive dR.dual dS) (N ⊗ₘ 𝟙 dR.dual) (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))).hom :=
    splitRight_whiskerLeft dR.dual (.of M)
      (w₂ := .comp (.comp (triangleWord dS) (.of N)) (.comp (triangleWord dP) (.of Q)))
      (w₂' := .comp (triangleWord dS) (pairWord dP N Q)) (α_ dS.T N (dP.T ≫ Q)).hom
      (α_ (triFive dR.dual dS) (N ⊗ₘ 𝟙 dR.dual) (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))).hom hA'
  have hT' : (splitTW dR dS dP M N Q).hom =
      (splitPairW dR.dual dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (M ⊗ₘ 𝟙 dR.dual) ◁ (triFive dR.dual dS ◁ (splitPairW dR.dual dP N Q).hom) := by
    simp only [splitTW, splitPairW, pairWord, triangleWord, splitRight_comp_hom, splitRight_of, wordR_comp, wordR_of,
      Word.eval_comp, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc, triFive, whiskerLeft_comp, comp_whiskerRight]
    try bicategory
  have hRef : (splitClW dR dS dP M N Q).hom =
      (splitPairW dR.dual dP (M ≫ (dS.T ≫ N)) Q).hom ≫
        (splitPairW dR.dual dS M N).hom ▷ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) :=
    splitRight_refine_left dR.dual (pairWord dS M N) (.comp (triangleWord dP) (.of Q))
  calc bottomSlot dR dS dP M N Q
      = (tensorFun B).map₂ ((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
          (tensorFun B).map₂ ((M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (splitTW dR dS dP M N Q).hom ≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ (flattenFive (lunitInv S ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual)
              ((N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))) ≫
            (lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
              ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (runit S ⊗ₘ 𝟙 dR.dual) ◁ flatPair dR.dual dP N Q) := by
        rw [hT']
        simp only [bottomSlot, splitPairW, pairWord, triangleWord, splitRight_comp_hom, splitRight_of, wordR_comp, wordR_of,
          Word.eval_comp, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
          Category.assoc, flattenFive, flatPair, triFive, whiskerLeft_comp, comp_whiskerRight]
        try bicategory
    _ = (splitClW dR dS dP M N Q).hom ≫
          (α_ (M ⊗ₘ 𝟙 dR.dual) (triFive dR.dual dS ≫ (N ⊗ₘ 𝟙 dR.dual)) (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))).hom ≫
          (M ⊗ₘ 𝟙 dR.dual) ◁ ((α_ (triFive dR.dual dS) (N ⊗ₘ 𝟙 dR.dual) (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))).hom ≫
            flattenFive (lunitInv S ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual)
              ((N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual))) ≫
            (lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
              ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (runit S ⊗ₘ 𝟙 dR.dual) ◁ flatPair dR.dual dP N Q) := by
        rw [reassoc_of% hB, reassoc_of% hA]
        simp only [Category.assoc, whiskerLeft_comp]
    _ = _ := by
        rw [hRef]
        simp only [canonicalSlot, flatSixP, splitPairW, pairWord, triangleWord, splitRight_comp_hom, splitRight_of, wordR_comp,
          wordR_of, Word.eval_comp, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.comp_id, Category.assoc, flattenFive, flatPair, triFive, whiskerLeft_comp, comp_whiskerRight,
          bicategoricalComp]
        bicategory

end Cattrace.ShadowDatum
