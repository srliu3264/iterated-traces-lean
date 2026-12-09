import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.LowerCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotSplit
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.StrongTransNaturalityComposite

/-!
# The splitting of the bottom route (S1 of `lem_three_block_openings_sort_bot`), as its own module

`splitBottom` and `closedAssoc_trans_splitBottom`, MOVED verbatim from `Weak/ThreeBlockOpeningsSortBot.lean` (G4 hand SB, text protocol for G2; landed
72abeac5) so that the levels parts (`SortBotLevelsHead` …) can import them without importing the node's module, and the node's module can import the
assembly: the import cycle `SortBot ← Head ← … ← Assembly ← SortBot` is cut here. Names and statements unchanged; the docstrings are SB's.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


/-! ### S1: the splitting of the bottom route -/

/-- The splitting of the bottom route (S1 of `lem_three_block_openings_sort_bot`): `Cl'_1 = Sh_R(M ⊙ (T_S ⊙ G)) ≅ splitWord` by the
rfl-unfolding of `Sh_R`, `k1 dR dS M G` (the seven factors of the pair `S`, the box `G ⊗ 1_R` composite) and the splitting of
`G ⊗ 1_R` into the seven factors of the pair `P` (`SplitGenericCells.w1Gen dR.dual dP N Q`, under the six factors before it), glued by
`≪⊗≫` as `splitIso` is. The first cell `eqToIso (shadowFunctor_lower_obj dR _)` casts along `Paper/ShadowEitherSide.lean`'s
`@[simp] theorem shadowFunctor_lower_obj … := rfl` — the DEFINITIONAL unfolding `(shadowFunctor d).obj M = d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫
(braid A d.dual ≫ d.ev))` of `Sh_R`, not a quasistrict equation (the design's "rfl-unfolding of `Sh_R`, not a normalization", §1 item 1); it is
the same first cell as the landed `kappaLower` (`ShadowRearrangement`) and bc's `splitIso`, kept as `eqToIso` because the coherence
instance of `≪⊗≫` does not see through `Functor.obj`; after `Iso.ext` it is `eqToHom rfl = 𝟙`. -/
def splitBottom : closedForm' dR dS dP M N Q ≅ splitWord dR dS dP M N Q :=
  eqToIso (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))) ≪⊗≫
    whiskerLeftIso dR.coev
      (whiskerRightIso (k1 dR dS M (N ≫ (dP.T ≫ Q))) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (lunitInv S ⊗ₘ 𝟙 dR.dual)
      (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
        (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (runit S ⊗ₘ 𝟙 dR.dual)
          (whiskerRightIso (w1Gen dR.dual dP N Q) (braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1600000 in
/-- **S1**: `Sh_R(a°_1) ; splitBottom = splitIso` — the two ways of splitting `((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q)) ⊗ 1_R` into its fourteen
whiskered factors agree, the associator of `⊙` on the box being carried by `Sh_R` (`shadowFunctor_lower_map`, `⊗.map₂ (α_ ×ₘ 𝟙)`).
PROOF (as written below, after the words). After `Iso.ext`, both sides are `C'_R ◁ (θ ▷ (b_{R,R'} ⊙ E'_R))` for 2-cells `θ` from `((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)) ⊗ 1` to the
fourteen-factor word, glued by the associators of `⊙` (`bicategoricalIsoComp`). On the left `θ` is `⊗.map₂ (α_ ×ₘ 𝟙) ; ⊗.map₂ ((M ◁ α_) ×ₘ 𝟙)`
(the two associators of `closedAssoc`, `⊗.map₂` of a composite being the composite, `Prod.ext`) followed by the right-nested splittings of
`k1 dR dS M G` and `w1Gen dR.dual dP N Q`; `TensorSlotPasting.tensorRight_map₂_associator` writes each `⊗.map₂ (α_ ×ₘ 𝟙)` as the conjugate of the
associator of `⊙` by `tensorRightComp`s (and `TensorSlotLift.tensorRight_map₂_whiskerLeft_weak` carries `M ◁ α_` into the slot), whose
`tensorRightComp`s cancel against the first splittings of the left side (`χ_{M, T_S ⊙ G}`, `χ_{T_S, G}`, `χ_{N, T_P ⊙ Q}`), leaving exactly the
`tensorRightComp⁻¹` cells of `splitIso` (`k1 dR dP F Q` then `w1 dR dS M N`) up to one `whisker_exchange` (the splitting of `F ⊗ 1` against the
splitting of `(T_P ⊙ Q) ⊗ 1`, on disjoint factors) and the coherence of `⊙` (`bicategory`). In Lean the slot content of each side is a
composite of the kit's collected tensorators (`SplitGenericCellsFlat.w1Gen_hom_eq`: `k1 = w1 = w1Gen` is `splitRight` at the pair word
followed by four associators), and the two slot contents agree by `SortBotSplit.bottomSlot_eq` (`WordSplitAssoc.splitRight_assoc` twice,
`splitRight_whiskerLeft`, `splitRight_refine_left`, one node of `splitRight_comp_hom`); the rest is the coherence of `⊙`. -/
theorem closedAssoc_trans_splitBottom :
    closedAssoc dR dS dP M N Q ≪≫ splitBottom dR dS dP M N Q = splitIso dR dS dP M N Q := by
  have hm : (tensorFun B).map₂ ((((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ≫ M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) ×ₘ 𝟙 (𝟙 dR.dual) :
        ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ×ₘ 𝟙 dR.dual ⟶ (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q)))) ×ₘ 𝟙 dR.dual)) =
      (tensorFun B).map₂ (((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ×ₘ 𝟙 (𝟙 dR.dual) :
        ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ×ₘ 𝟙 dR.dual ⟶ (M ≫ ((dS.T ≫ N) ≫ (dP.T ≫ Q))) ×ₘ 𝟙 dR.dual)) ≫
        (tensorFun B).map₂ (((M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) ×ₘ 𝟙 (𝟙 dR.dual) :
        (M ≫ ((dS.T ≫ N) ≫ (dP.T ≫ Q))) ×ₘ 𝟙 dR.dual ⟶ (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q)))) ×ₘ 𝟙 dR.dual)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have e : ∀ (x : R ⟶ R), eqToHom (shadowFunctor_lower_obj dR x) = 𝟙 _ := fun x => rfl
  apply Iso.ext
  simp only [Iso.trans_hom, closedAssoc, Functor.mapIso_hom, whiskerLeftIso_hom, shadowFunctor_lower_map, splitBottom, splitIso,
    bicategoricalIsoComp, Iso.refl_hom, whiskerRightIso_hom, eqToIso.hom, e, k1_eq_w1Gen, w1_eq_w1Gen, Category.comp_id]
  rw [hm]
  simp only [w1Gen_hom_eq]
  calc _ = dR.coev ◁ (bottomSlot dR dS dP M N Q ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 (splitWord dR dS dP M N Q) := by
        simp only [bottomSlot, flatFourteen, bicategoricalComp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = dR.coev ◁ ((canonicalSlot dR dS dP M N Q ⊗≫ 𝟙 (flatFourteen dR dS dP M N Q)) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
          𝟙 (splitWord dR dS dP M N Q) := by rw [bottomSlot_eq]
    _ = _ := by
        simp only [canonicalSlot, flatSixP, flatFourteen, bicategoricalComp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Cattrace.ShadowDatum
