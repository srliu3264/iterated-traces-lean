import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror

/-!
# The two splittings of the mirrored three-block closed form agree in the slot (S1° of `lem_three_block_openings_sort_bot_upper`)

(G2 hand su; the mirror of G4 hand SB's `SortBotSplit` under the dictionary of `def_shadow_functor_either_side`: the box in the slot
`𝟙 R' ⊗ₘ (−)`, `tensorRightComp ↔ tensorLeftComp`, `L ↔ R`, `a ↔ a•`, `blockClose ↔ blockCloseMirror`, tensor factors reversed; design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 aab8048c §3 (ii), §5.) The canonical upper opening splits
`U_{R'} ⊗ ((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q))` by `k1Mirror dR dP F Q` then `w1Mirror dR dS M N` (bc's `splitIsoMirror`); the bottom route carries
the associator `a°_1` of the box through `Sh°_R` and splits by `k1Mirror dR dS M G` then `w1MirrorGen` at `G = N ⊙ (T_P ⊙ Q)`
(`ThreeBlockOpeningsSortBotUpper.splitBottomMirror`). `bottomSlotMirror_eq` says the two slot contents agree up to the coherence of `⊙`:
both are the collected tensorators `splitClWMirror` along the fourteen-letter tree `(M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)`, by `splitLeft_assoc`
(twice, the inner one under `M ◁` by `splitLeft_whiskerLeft`) and the refinements `splitLeft_refine_left` / one node of
`splitLeft_comp_hom` (`SplitGenericCellsFlatMirror`), the rest being associators of `⊙` (`bicategory`). Every `splitLeft` is wrapped in an
abbreviation with its boundary written out (`splitMidWMirror`, `splitTWMirror`, `splitClWMirror`, `splitSNPQMirror`, `splitSGMirror`), for
the reason given in `SplitGenericCellsFlat`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The fourteen factors of `splitWordMirror` in the slot (everything between `C'_R` and `b_{R',R} ⊙ E'_R`). Mirror of `flatFourteen`. -/
abbrev flatFourteenMirror : dR.dual ⊗ R ⟶ dR.dual ⊗ R :=
  (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
    (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫
    (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫
    (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q)

/-- The six factors of the pair `P` after `(1 ⊗ N)`. Mirror of `flatSixP`. -/
abbrev flatSixPMirror : dR.dual ⊗ P ⟶ dR.dual ⊗ R :=
  (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
    (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q)

/-- `splitLeft` at `M ⊙ ((T_S ⊙ N) ⊙ (T_P ⊙ Q))`. Mirror of `splitMidW`. -/
abbrev splitMidWMirror : (𝟙 dR.dual ⊗ₘ (M ≫ ((dS.T ≫ N) ≫ (dP.T ≫ Q)))) ≅
    (𝟙 dR.dual ⊗ₘ M) ≫ ((triFiveMirror dR.dual dS ≫ (𝟙 dR.dual ⊗ₘ N)) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))) :=
  splitLeft dR.dual (.comp (.of M) (.comp (.comp (triangleWordMirror dS) (.of N)) (.comp (triangleWordMirror dP) (.of Q))))

/-- `splitLeft` at `M ⊙ (T_S ⊙ (N ⊙ (T_P ⊙ Q)))`. Mirror of `splitTW`. -/
abbrev splitTWMirror : (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))) ≅
    (𝟙 dR.dual ⊗ₘ M) ≫ (triFiveMirror dR.dual dS ≫ ((𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)))) :=
  splitLeft dR.dual (.comp (.of M) (.comp (triangleWordMirror dS) (pairWordMirror dP N Q)))

/-- `splitLeft` at `(M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)`. Mirror of `splitClW`. -/
abbrev splitClWMirror : (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≅
    ((𝟙 dR.dual ⊗ₘ M) ≫ (triFiveMirror dR.dual dS ≫ (𝟙 dR.dual ⊗ₘ N))) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) :=
  splitLeft dR.dual (.comp (pairWordMirror dS M N) (.comp (triangleWordMirror dP) (.of Q)))

/-- `splitLeft` at `(T_S ⊙ N) ⊙ (T_P ⊙ Q)`. Mirror of `splitSNPQ`. -/
abbrev splitSNPQMirror : (𝟙 dR.dual ⊗ₘ ((dS.T ≫ N) ≫ (dP.T ≫ Q))) ≅
    (triFiveMirror dR.dual dS ≫ (𝟙 dR.dual ⊗ₘ N)) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) :=
  splitLeft dR.dual (.comp (.comp (triangleWordMirror dS) (.of N)) (.comp (triangleWordMirror dP) (.of Q)))

/-- `splitLeft` at `T_S ⊙ (N ⊙ (T_P ⊙ Q))`. Mirror of `splitSG`. -/
abbrev splitSGMirror : (𝟙 dR.dual ⊗ₘ (dS.T ≫ (N ≫ (dP.T ≫ Q)))) ≅
    triFiveMirror dR.dual dS ≫ ((𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))) :=
  splitLeft dR.dual (.comp (triangleWordMirror dS) (pairWordMirror dP N Q))

/-- The slot content of the bottom route's splitting: `Sh°_R(a°)`'s two cells, `k1Mirror dR dS M G` and `w1MirrorGen` at `G` under the six
factors. Mirror of `bottomSlot`. -/
abbrev bottomSlotMirror : (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ⟶ flatFourteenMirror dR dS dP M N Q :=
  (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom) ≫
    (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (M ◁ (α_ dS.T N (dP.T ≫ Q)).hom)) ≫
    (splitPairWMirror dR.dual dS M (N ≫ (dP.T ≫ Q))).hom ≫ flatPairMirror dR.dual dS M (N ≫ (dP.T ≫ Q)) ≫
    (𝟙 dR.dual ⊗ₘ M) ◁ (𝟙 dR.dual ⊗ₘ runitInv S) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ◁ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁
      (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ (𝟙 dR.dual ⊗ₘ lunit S) ◁
        ((splitPairWMirror dR.dual dP N Q).hom ≫ flatPairMirror dR.dual dP N Q)

/-- The slot content of `splitIsoMirror`: `k1Mirror dR dP F Q`, then `w1Mirror dR dS M N` before the six factors of `P`. Mirror of
`canonicalSlot`. -/
abbrev canonicalSlotMirror : (𝟙 dR.dual ⊗ₘ ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ⟶
    ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
      (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N)) ≫ flatSixPMirror dR dP Q :=
  (splitPairWMirror dR.dual dP (M ≫ (dS.T ≫ N)) Q).hom ≫ flatPairMirror dR.dual dP (M ≫ (dS.T ≫ N)) Q ≫
    ((splitPairWMirror dR.dual dS M N).hom ≫ flatPairMirror dR.dual dS M N) ▷ flatSixPMirror dR dP Q

set_option maxHeartbeats 1600000 in
/-- The two splittings agree in the slot. Mirror of `bottomSlot_eq`. -/
theorem bottomSlotMirror_eq :
    bottomSlotMirror dR dS dP M N Q = canonicalSlotMirror dR dS dP M N Q ⊗≫ 𝟙 (flatFourteenMirror dR dS dP M N Q) := by
  have hA : (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom) ≫ (splitMidWMirror dR dS dP M N Q).hom =
      (splitClWMirror dR dS dP M N Q).hom ≫
        (α_ (𝟙 dR.dual ⊗ₘ M) (triFiveMirror dR.dual dS ≫ (𝟙 dR.dual ⊗ₘ N)) (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))).hom :=
    splitLeft_assoc dR.dual (.of M) (.comp (triangleWordMirror dS) (.of N)) (.comp (triangleWordMirror dP) (.of Q))
  have hA' : (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (α_ dS.T N (dP.T ≫ Q)).hom) ≫ (splitSGMirror dR dS dP N Q).hom =
      (splitSNPQMirror dR dS dP N Q).hom ≫
        (α_ (triFiveMirror dR.dual dS) (𝟙 dR.dual ⊗ₘ N) (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))).hom :=
    splitLeft_assoc dR.dual (triangleWordMirror dS) (.of N) (.comp (triangleWordMirror dP) (.of Q))
  have hB : (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (M ◁ (α_ dS.T N (dP.T ≫ Q)).hom)) ≫ (splitTWMirror dR dS dP M N Q).hom =
      (splitMidWMirror dR dS dP M N Q).hom ≫
        (𝟙 dR.dual ⊗ₘ M) ◁ (α_ (triFiveMirror dR.dual dS) (𝟙 dR.dual ⊗ₘ N) (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))).hom :=
    splitLeft_whiskerLeft dR.dual (.of M)
      (w₂ := .comp (.comp (triangleWordMirror dS) (.of N)) (.comp (triangleWordMirror dP) (.of Q)))
      (w₂' := .comp (triangleWordMirror dS) (pairWordMirror dP N Q)) (α_ dS.T N (dP.T ≫ Q)).hom
      (α_ (triFiveMirror dR.dual dS) (𝟙 dR.dual ⊗ₘ N) (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))).hom hA'
  have hT' : (splitTWMirror dR dS dP M N Q).hom =
      (splitPairWMirror dR.dual dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (𝟙 dR.dual ⊗ₘ M) ◁ (triFiveMirror dR.dual dS ◁ (splitPairWMirror dR.dual dP N Q).hom) := by
    simp only [splitTWMirror, splitPairWMirror, pairWordMirror, triangleWordMirror, splitLeft_comp_hom, splitLeft_of, wordL_comp,
      wordL_of, Word.eval_comp, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc, triFiveMirror, whiskerLeft_comp, comp_whiskerRight]
  have hRef : (splitClWMirror dR dS dP M N Q).hom =
      (splitPairWMirror dR.dual dP (M ≫ (dS.T ≫ N)) Q).hom ≫
        (splitPairWMirror dR.dual dS M N).hom ▷ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) :=
    splitLeft_refine_left dR.dual (pairWordMirror dS M N) (.comp (triangleWordMirror dP) (.of Q))
  calc bottomSlotMirror dR dS dP M N Q
      = (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (M ◁ (α_ dS.T N (dP.T ≫ Q)).hom)) ≫ (splitTWMirror dR dS dP M N Q).hom ≫
          (𝟙 dR.dual ⊗ₘ M) ◁ (flattenFive (𝟙 dR.dual ⊗ₘ runitInv S) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))
              (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S)
              ((𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))) ≫
            (𝟙 dR.dual ⊗ₘ runitInv S) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ◁ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁
              (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ (𝟙 dR.dual ⊗ₘ lunit S) ◁ flatPairMirror dR.dual dP N Q) := by
        rw [hT']
        simp only [bottomSlotMirror, splitPairWMirror, pairWordMirror, triangleWordMirror, splitLeft_comp_hom, splitLeft_of, wordL_comp,
          wordL_of, Word.eval_comp, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
          Category.assoc, flattenFive, flatPairMirror, triFiveMirror, whiskerLeft_comp, comp_whiskerRight]
        try bicategory
    _ = (splitClWMirror dR dS dP M N Q).hom ≫
          (α_ (𝟙 dR.dual ⊗ₘ M) (triFiveMirror dR.dual dS ≫ (𝟙 dR.dual ⊗ₘ N)) (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))).hom ≫
          (𝟙 dR.dual ⊗ₘ M) ◁ ((α_ (triFiveMirror dR.dual dS) (𝟙 dR.dual ⊗ₘ N) (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))).hom ≫
            flattenFive (𝟙 dR.dual ⊗ₘ runitInv S) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))
              (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S)
              ((𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q))) ≫
            (𝟙 dR.dual ⊗ₘ runitInv S) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ◁ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁
              (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ (𝟙 dR.dual ⊗ₘ lunit S) ◁ flatPairMirror dR.dual dP N Q) := by
        rw [reassoc_of% hB, reassoc_of% hA]
        simp only [Category.assoc, whiskerLeft_comp]
    _ = _ := by
        rw [hRef]
        simp only [canonicalSlotMirror, flatSixPMirror, splitPairWMirror, pairWordMirror, triangleWordMirror, splitLeft_comp_hom,
          splitLeft_of, wordL_comp, wordL_of, Word.eval_comp, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
          Category.id_comp, Category.comp_id, Category.assoc, flattenFive, flatPairMirror, triFiveMirror, whiskerLeft_comp,
          comp_whiskerRight, bicategoricalComp]
        bicategory

end Cattrace.ShadowDatum
