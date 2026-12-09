import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareTensorator
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The identity of tensorators of the square of the lower source cells, at arbitrary letters

One theorem, proved, no `sorry` (proved by SHEAF G1 hand HS for G4, 2026-12-02). Generic in every letter: no event, no datum and no
braiding — the four braidings of the square are arbitrary 1-cells `bS`, `h`, `b`, `b'`, and the two pseudonaturality cells of the braiding
at the boxes are arbitrary 2-cells `βN : g1 ⊙ h ⟹ bS ⊙ g`, `βM : f1 ⊙ b' ⟹ b ⊙ p`. `⊙` is the composition of 1-cells in diagrammatic order,
`U` an identity 1-cell.

`MonoidalBicategory.headSourceCellsLower_tensorators`: for 1-cells `v : O₁ ⟶ V`, `u : O₂ ⟶ P`, the composites `C = v ⊙ bS`, `x = u ⊙ b` (the
sources of the left side), `c″ = v ⊙ g1`, `c_M = u ⊙ f1`, `x′ = c_M ⊙ b'` (those of the right side), and 2-isomorphisms `n : c″ ⊙ h ≅ C ⊙ g`
(the cell `βN` behind `v`: hypothesis `hn`) and `φ : x ⊙ p ≅ x′` (the cell `βM` inverted behind `u`: hypothesis `hφ`), two chains of 2-cells
`(U ⊗ x′) ⊙ (C ⊗ U) ⊙ (g ⊗ U) ⟹ (C ⊗ x) ⊙ (g ⊗ p)` agree:
* the LEFT chain, five cells: the interchange `blockInterchange C x′`; `(U ⊗ φ)⁻¹`; the split `(tensorLeftComp _ x p)⁻¹` of `U ⊗ (x ⊙ p)`; the
  merge `blockUnitMerge C x`; the merge `unitBlockMerge g p`;
* the RIGHT chain, seven cells: the square `n` lifted into the strand `− ⊗ U` (`rightStrandLift n _`), inverted; the merge
  `unitBlockMerge c″ x′`; `sp`; the merge `unitBlockMerge h b'`; `ss`; `nB`; `nS` — where `sp`, `ss`, `nB`, `nS` are 2-cells given with their
  texts as hypotheses: `sp` the split of `c″ ⊗ (c_M ⊙ b')` (`hsp`: `compTensorLeftId c″ c_M b'` inverted), `ss` the tensorator of `⊗` at `(v, u)`,
  `(g1, f1)` (`hss`), `nB` the 2-cell `βN ⊗ βM` between two tensorators (`hnB`), `nS` the inverse tensorator at `(v, u)`, `(bS, b)` (`hnS`).

**The class.** Typed over and binds `MonoidalBicategoryWeak`.

**Proof.** The abstract lemma `HeadSourceCellsLowerSquareAbstract.tensorators_abs`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareAbstract`; any bicategory), whose hypotheses are closed by the
landed `blockUnitMerge_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp`), `blockUnitMerge_natural_right`
and `unitBlockMerge_natural_left` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`), `unitBlockMerge_comp_left`, twice
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`), `rightStrandLift_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing`), by the three lemmas of
`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareTensorator` (`compTensorLeftId_compTensorRightId_mapComp` twice,
`compTensorRightId_natural_passive`, `Pseudofunctor.mapComp_conj_assoc` at `⊗`), and by the functoriality of `⊗` on 2-cells.

**Source.** No document states it; it is a formal consequence of the pseudofunctor axioms of `⊗`.

**The consumer.** `headSourceCellsLowerSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsLowerSquare`), for upper
events `dR`, `dS` with duals `R'`, `S'`, sources `c_R`, `c_S` and boxes `M : R ⟶ S`, `N : S ⟶ R`: at `v = c_S`, `bS = b_{S',S}`,
`g = N ⊗ U_{S'}`, `g1 = U_{S'} ⊗ N`, `h = b_{S',R}`, `βN = braidNat (𝟙 S') N`, and `u = c_R`, `b = b_{R',R}`, `p = M ⊗ U_{R'}`,
`f1 = U_{R'} ⊗ M`, `b' = b_{R',S}`, `βM = braidNat (𝟙 R') M`, with `n = headBoxCross dS N` and `sp`, `ss`, `nB`, `nS` the cells
`sourcePassSplit`, `headSrcSplit`, `neckBoxes`, `neckSrc` of the statement modules of the square (their texts hold by `rfl`). The declaration
docstring calls the theorem "the identity (T) of tensorators of the square (RB)": (RB) is the label of the proposition
`HeadSourceCellsLowerSquare` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`, and (T) names this identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The identity (T) of tensorators of the square (RB)**, at arbitrary letters. -/
theorem headSourceCellsLower_tensorators {O₁ O₂ V Z Z₁ Z₂ P Q Q' P₁ : B}
    (v : O₁ ⟶ V) (bS : V ⟶ Z) (g : Z ⟶ Z₁) (g1 : V ⟶ Z₂) (h : Z₂ ⟶ Z₁) (βN : g1 ≫ h ⟶ bS ≫ g)
    (u : O₂ ⟶ P) (b : P ⟶ Q) (p : Q ⟶ Q') (f1 : P ⟶ P₁) (b' : P₁ ⟶ Q') (βM : f1 ≫ b' ⟶ b ≫ p)
    (n : (v ≫ g1) ≫ h ≅ (v ≫ bS) ≫ g) (φ : (u ≫ b) ≫ p ≅ (u ≫ f1) ≫ b')
    (hn : n.hom = (α_ v g1 h).hom ≫ v ◁ βN ≫ (α_ v bS g).inv)
    (hφ : φ.inv = (α_ u f1 b').hom ≫ u ◁ βM ≫ (α_ u b p).inv)
    (sp : (v ≫ g1) ⊗ₘ ((u ≫ f1) ≫ b') ⟶ ((v ≫ g1) ⊗ₘ (u ≫ f1)) ≫ (𝟙 Z₂ ⊗ₘ b'))
    (ss : (v ≫ g1) ⊗ₘ (u ≫ f1) ⟶ (v ⊗ₘ u) ≫ (g1 ⊗ₘ f1))
    (nB : (g1 ⊗ₘ f1) ≫ (h ⊗ₘ b') ⟶ (bS ⊗ₘ b) ≫ (g ⊗ₘ p))
    (nS : (v ⊗ₘ u) ≫ (bS ⊗ₘ b) ⟶ (v ≫ bS) ⊗ₘ (u ≫ b))
    (hsp : sp = (compTensorLeftId (v ≫ g1) (u ≫ f1) b').inv)
    (hss : ss = ((tensorFun B).mapComp (v ×ₘ u) (g1 ×ₘ f1)).hom)
    (hnB : nB = ((tensorFun B).mapComp (g1 ×ₘ f1) (h ×ₘ b')).inv ≫ (tensorFun B).map₂ (βN ×ₘ βM) ≫
      ((tensorFun B).mapComp (bS ×ₘ b) (g ×ₘ p)).hom)
    (hnS : nS = ((tensorFun B).mapComp (v ×ₘ u) (bS ×ₘ b)).inv) :
    𝟙 ((𝟙 O₁ ⊗ₘ ((u ≫ f1) ≫ b')) ≫ ((v ≫ bS) ⊗ₘ 𝟙 Q') ≫ (g ⊗ₘ 𝟙 Q')) ⊗≫
        (blockInterchange (v ≫ bS) ((u ≫ f1) ≫ b')).hom ▷ (g ⊗ₘ 𝟙 Q') ⊗≫
        ((v ≫ bS) ⊗ₘ 𝟙 O₂) ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) φ)).inv ▷ (g ⊗ₘ 𝟙 Q') ⊗≫
        ((v ≫ bS) ⊗ₘ 𝟙 O₂) ◁ (tensorLeftComp Z (u ≫ b) p).inv ▷ (g ⊗ₘ 𝟙 Q') ⊗≫
        (blockUnitMerge (v ≫ bS) (u ≫ b)).hom ▷ ((𝟙 Z ⊗ₘ p) ≫ (g ⊗ₘ 𝟙 Q')) ⊗≫
        ((v ≫ bS) ⊗ₘ (u ≫ b)) ◁ (unitBlockMerge g p).hom ⊗≫ 𝟙 (((v ≫ bS) ⊗ₘ (u ≫ b)) ≫ (g ⊗ₘ p)) =
      𝟙 ((𝟙 O₁ ⊗ₘ ((u ≫ f1) ≫ b')) ≫ ((v ≫ bS) ⊗ₘ 𝟙 Q') ≫ (g ⊗ₘ 𝟙 Q')) ⊗≫
        (𝟙 O₁ ⊗ₘ ((u ≫ f1) ≫ b')) ◁ (rightStrandLift n Q').inv ⊗≫
        (unitBlockMerge (v ≫ g1) ((u ≫ f1) ≫ b')).hom ▷ (h ⊗ₘ 𝟙 Q') ⊗≫ sp ▷ (h ⊗ₘ 𝟙 Q') ⊗≫
        ((v ≫ g1) ⊗ₘ (u ≫ f1)) ◁ (unitBlockMerge h b').hom ⊗≫ ss ▷ (h ⊗ₘ b') ⊗≫ (v ⊗ₘ u) ◁ nB ⊗≫
        nS ▷ (g ⊗ₘ p) ⊗≫ 𝟙 (((v ≫ bS) ⊗ₘ (u ≫ b)) ≫ (g ⊗ₘ p)) := by
  subst hsp hss hnB hnS
  have hTA := compTensorLeftId_compTensorRightId_mapComp (v ≫ bS) (u ≫ b) g p
  have hTA2 := compTensorLeftId_compTensorRightId_mapComp (v ≫ g1) (u ≫ f1) h b'
  exact Cattrace.HeadSourceCellsLowerSquareAbstract.tensorators_abs
    (unitBlockMerge (v ≫ bS) ((u ≫ f1) ≫ b')).hom (blockUnitMerge (v ≫ bS) ((u ≫ f1) ≫ b'))
    (blockInterchange (v ≫ bS) ((u ≫ f1) ≫ b'))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) φ)) (tensorLeftComp Z (u ≫ b) p)
    (blockUnitMerge (v ≫ bS) (u ≫ b)) (unitBlockMerge g p).hom
    (blockUnitMerge (v ≫ bS) ((u ≫ b) ≫ p)).hom (compTensorLeftId (v ≫ bS) (u ≫ b) p)
    ((tensorFun B).map₂ (𝟙 (v ≫ bS) ×ₘ φ.inv))
    (compTensorRightId ((u ≫ b) ≫ p) (v ≫ bS) g).hom ((tensorFun B).mapComp ((v ≫ bS) ×ₘ (u ≫ b)) (g ×ₘ p)).hom
    (compTensorRightId ((u ≫ f1) ≫ b') (v ≫ bS) g).hom ((tensorFun B).map₂ (𝟙 ((v ≫ bS) ≫ g) ×ₘ φ.inv))
    (rightStrandLift n Q') (tensorRightComp (v ≫ bS) g Q') (tensorRightComp (v ≫ g1) h Q')
    ((tensorFun B).map₂Iso (Iso.prod n (Iso.refl (𝟙 Q'))))
    (unitBlockMerge (v ≫ g1) ((u ≫ f1) ≫ b')).hom (unitBlockMerge ((v ≫ g1) ≫ h) ((u ≫ f1) ≫ b')).hom
    (compTensorRightId ((u ≫ f1) ≫ b') (v ≫ g1) h).hom
    (unitBlockMerge ((v ≫ bS) ≫ g) ((u ≫ f1) ≫ b')).hom ((tensorFun B).map₂ (n.inv ×ₘ 𝟙 ((u ≫ f1) ≫ b')))
    (compTensorLeftId (v ≫ g1) (u ≫ f1) b').inv (unitBlockMerge h b').hom
    ((tensorFun B).mapComp ((v ≫ g1) ×ₘ (u ≫ f1)) (h ×ₘ b'))
    ((tensorFun B).mapComp (v ×ₘ u) (g1 ×ₘ f1)).hom
    (((tensorFun B).mapComp (g1 ×ₘ f1) (h ×ₘ b')).inv ≫ (tensorFun B).map₂ (βN ×ₘ βM) ≫
      ((tensorFun B).mapComp (bS ×ₘ b) (g ×ₘ p)).hom)
    ((tensorFun B).mapComp (v ×ₘ u) (bS ×ₘ b)).inv ((tensorFun B).map₂ (n.hom ×ₘ φ.inv))
    (by simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom])
    (blockUnitMerge_comp_right (v ≫ bS) (u ≫ b) p)
    (blockUnitMerge_natural_right (v ≫ bS) φ.inv)
    (by
      rw [← hTA, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp])
    (compTensorRightId_natural_passive φ.inv (v ≫ bS) g)
    (rightStrandLift_hom n Q')
    (unitBlockMerge_comp_left (v ≫ g1) h ((u ≫ f1) ≫ b'))
    (unitBlockMerge_comp_left (v ≫ bS) g ((u ≫ f1) ≫ b'))
    (unitBlockMerge_natural_left n.inv ((u ≫ f1) ≫ b'))
    (by
      rw [← hTA2, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp])
    (by
      have hc := Cattrace.Pseudofunctor.mapComp_conj_assoc (tensorFun B) (v ×ₘ u) (q := g1 ×ₘ f1) (s := h ×ₘ b')
        (q' := bS ×ₘ b) (s' := g ×ₘ p) (βN ×ₘ βM)
      simp only [whiskerLeft_comp, Category.assoc]
      refine hc.trans ?_
      congr 3
      exact Prod.ext (by simp [hn]) (by simp [hφ]))
    (by
      rw [← (tensorFun B).map₂_comp]
      congr 1
      exact Prod.ext (by simp) (by simp))

end MonoidalBicategory

end Cattrace
