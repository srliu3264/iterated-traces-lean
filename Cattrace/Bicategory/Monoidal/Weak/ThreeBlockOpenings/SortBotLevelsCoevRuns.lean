import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp

/-!
# `coevPGen`'s four runs are the flattened cells at the word of the box (G1, step (B1); generic twins of hand MS's Part B2 runs)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (B). The box `F = M ⊙ (T_S ⊙ N)` as the bracketed word
`pairWordGen cS eS M N` (the generic twin of SB's `pairWord dS M N`: `triangleOneCell cS eS` for `dS.T`), and `coevPGen`'s four groups of cells
— the k2Gen run (f₇ … f₁), the k3Gen run (f₇ … f₁), the group (k4)-(k7), the k8Gen run (f₁ … f₇) — compared with the flattened families
`k2Flat`, `k3Flat`, `k8Flat` at that word: the tree of the factors on one side, `coevPGen`'s right-nested chain on the other, associators only.
Letter-for-letter generic twins of hand MS's `ThreeBlockOpeningsSortTopLevelsA` (`k2run`, `k3run`, `k47run`, `k8run`, `mergeSlot`,
`mergeBridge`), proofs MS's (`dsimp` the words, `bicategory` under `backward.isDefEq.respectTransparency false`, where the two spellings
`(tensorRight W).obj X` / `X ⊗ W` meet in the instance arguments). Then `coevPGen_eq_extract`: `coevPGen` is `coevExtract cR cP F` between the
split of the box in front and the split of the slot factors behind.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {R R' S S' P P' V : B}
  (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P') (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B)
  (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- The triangle `T_S = L•_S ⊙ (C'_S ⊗ U_S) ⊙ a ⊙ (U_S ⊗ E'_S) ⊙ R_S` as a right-nested word of five letters (twin of SB's `triangleWord dS`
with the coevaluation and evaluation free); `(triangleWordGen cS eS).eval = triangleOneCell cS eS` by `rfl`. -/
def triangleWordGen : Word S S :=
  .comp (.of (lunitInv S)) (.comp (.of (cS ⊗ₘ 𝟙 S)) (.comp (.of (assoc S S' S)) (.comp (.of (𝟙 S ⊗ₘ eS)) (.of (runit S)))))

/-- The box `F = M ⊙ (T_S ⊙ N)` as a word of seven letters (twin of SB's `pairWord dS M N`); `.eval = M ≫ (triangleOneCell cS eS ≫ N)` by `rfl`. -/
def pairWordGen : Word R P := .comp (.of M) (.comp (triangleWordGen cS eS) (.of N))

theorem pairWordGen_eval : (pairWordGen cS eS M N).eval = M ≫ (triangleOneCell cS eS ≫ N) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The k2Gen run: the flattened (k2) at the pair word under `C'_R` is `coevPGen`'s seven cells (`coevPGen_eq`, first group), between the tree and
the chain of the factors. -/
theorem k2RunGen :
    whiskerLeftIso cR (whiskerRightIso (k2Flat R' (pairWordGen cS eS M N)) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) =
      Iso.refl (cR ≫ ((((M ⊗ₘ 𝟙 R') ≫ (((lunitInv S ⊗ₘ 𝟙 R') ≫ (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((assoc S S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R'))))) ≫ (N ⊗ₘ 𝟙 R'))) ≫ (lunitInv P ⊗ₘ 𝟙 R')) ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
      (whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((runit S ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' N) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (runit S)) (((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (𝟙 S ⊗ₘ eS)) (((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (assoc S S' S)) (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (cS ⊗ₘ 𝟙 S)) (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (lunitInv S)) (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerRightIso (k2Gen R' M) (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
      Iso.refl (cR ≫ (((lunitInv R ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R'))))) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R')))) ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) := by
  ext
  dsimp only [k2Flat, k3Flat, k8Flat, wordR, wordLR, wordRL, wordSplit, Word.map_of, Word.map_comp, Word.eval_of, Word.eval_comp,
    CompCells.flatIso_of, CompCells.flatIso_comp, k2Cells_cell, k3Cells_cell, k8Cells_cell, pairWordGen, triangleWordGen, tensorRight_map,
    tensorLeft_map, tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.id_comp, Category.comp_id, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- The k3Gen run (`coevPGen_eq`, second group). -/
theorem k3RunGen :
    whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Flat cP (pairWordGen cS eS M N) R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl (cR ≫ ((lunitInv R ⊗ₘ 𝟙 R') ≫ (((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R'))))) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R'))) ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
      (whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP N R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (runit S) R') (((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (𝟙 S ⊗ₘ eS) R') (((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (assoc S S' S) R') (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (cS ⊗ₘ 𝟙 S) R') (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (lunitInv S) R') (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
       whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP M R') (((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
      Iso.refl (cR ≫ ((lunitInv R ⊗ₘ 𝟙 R') ≫ ((((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R'))))) ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R')))) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) := by
  ext
  dsimp only [k2Flat, k3Flat, k8Flat, wordR, wordLR, wordRL, wordSplit, Word.map_of, Word.map_comp, Word.eval_of, Word.eval_comp,
    CompCells.flatIso_of, CompCells.flatIso_comp, k2Cells_cell, k3Cells_cell, k8Cells_cell, pairWordGen, triangleWordGen, tensorRight_map,
    tensorLeft_map, tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.id_comp, Category.comp_id, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- The group (k4)-(k7) over the split box, tree vs chain (`coevPGen_eq`, third group). -/
theorem k47RunGen :
    (whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ wordLR (P ⊗ P') R' (pairWordGen cS eS M N) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ wordLR (P ⊗ P') R' (pairWordGen cS eS M N) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (wordLR (P ⊗ P') R' (pairWordGen cS eS M N) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ wordLR (P ⊗ P') R' (pairWordGen cS eS M N) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl (cR ≫ ((lunitInv R ⊗ₘ 𝟙 R') ≫ (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R'))))) ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R'))) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
      (whiskerLeftIso (cR) (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
       whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ cR)) (whiskerRightIso (k6Gen cP R R') (((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ ((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
      Iso.refl (lunitInv (unitObj B) ≫ ((cP ⊗ₘ cR) ≫ (assocInv (P ⊗ P') R R' ≫ ((((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R'))))) ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R'))) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) := by
  ext
  dsimp only [k2Flat, k3Flat, k8Flat, wordR, wordLR, wordRL, wordSplit, Word.map_of, Word.map_comp, Word.eval_of, Word.eval_comp,
    CompCells.flatIso_of, CompCells.flatIso_comp, k2Cells_cell, k3Cells_cell, k8Cells_cell, pairWordGen, triangleWordGen, tensorRight_map,
    tensorLeft_map, tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- The k8Gen run, first factor first (`coevPGen_eq`, fourth group). -/
theorem k8RunGen :
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Flat (P ⊗ P') (pairWordGen cS eS M N) R').symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl (lunitInv (unitObj B) ≫ ((cP ⊗ₘ cR) ≫ ((assocInv (P ⊗ P') R R' ≫ (((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R'))))) ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R')))) ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerRightIso (k8Gen (P ⊗ P') M R') (((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (lunitInv S) R') (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (cS ⊗ₘ 𝟙 S) R') (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (assoc S S' S) R') (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (𝟙 S ⊗ₘ eS) R') (((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (runit S) R') (((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
       whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') N R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))))) ≪⊗≫
      Iso.refl (lunitInv (unitObj B) ≫ ((cP ⊗ₘ cR) ≫ ((((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')))))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')))) ≫ assocInv (P ⊗ P') P R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) := by
  ext
  dsimp only [k2Flat, k3Flat, k8Flat, wordR, wordLR, wordRL, wordSplit, Word.map_of, Word.map_comp, Word.eval_of, Word.eval_comp,
    CompCells.flatIso_of, CompCells.flatIso_comp, k2Cells_cell, k3Cells_cell, k8Cells_cell, pairWordGen, triangleWordGen, tensorRight_map,
    tensorLeft_map, tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [k8Gen_hom_eq, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

/-- The merge of the seven slot factors `U ⊗ (fᵢ ⊗ 1)` (right-nested, `coevPGen`'s target) into `U ⊗ (F ⊗ 1)`: the re-association to the tree and
`splitRightLeft⁻¹`. -/
def mergeSlotGen : ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R'))) ≅ (𝟙 (P ⊗ P') ⊗ₘ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) :=
  (bicategoricalIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R'))) ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')))))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R'))))) ≪≫ (splitRightLeft (P ⊗ P') R' (pairWordGen cS eS M N)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Part A's final merge is `mergeSlotGen` under `L•_I ⊙ (C'_P ⊗ C'_R)`, up to the re-association. -/
theorem mergeBridgeGen :
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (splitRightLeft (P ⊗ P') R' (pairWordGen cS eS M N)).symm (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl (lunitInv (unitObj B) ≫ ((cP ⊗ₘ cR) ≫ (((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')))))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')))) ≫ (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (mergeSlotGen cS eS M N) (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) := by
  ext
  dsimp only [mergeSlotGen, k2Flat, k3Flat, k8Flat, wordR, wordLR, wordRL, wordSplit, Word.map_of, Word.map_comp, Word.eval_of, Word.eval_comp,
    CompCells.flatIso_of, CompCells.flatIso_comp, k2Cells_cell, k3Cells_cell, k8Cells_cell, pairWordGen, triangleWordGen, tensorRight_map,
    tensorLeft_map, tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.id_comp, comp_whiskerRight, whiskerLeft_comp]
  bicategory

/-- The split of the box `F ⊗ 1 = (M ⊙ (T_S ⊙ N)) ⊗ 1` into the right-nested chain of its seven factors: `splitRight` at the word
`pairWordGen cS eS M N` followed by the re-association of the tree (the generic twin of SB's `w1Gen`, built from the kit's split). -/
def boxSplitGen :
    ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R') ≅
      (M ⊗ₘ 𝟙 R') ≫ (lunitInv S ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫
        (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R') :=
  splitRight R' (pairWordGen cS eS M N) ≪≫
    bicategoricalIso ((M ⊗ₘ 𝟙 R') ≫ (((lunitInv S ⊗ₘ 𝟙 R') ≫ (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((assoc S S' S ⊗ₘ 𝟙 R') ≫
      (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R'))))) ≫ (N ⊗ₘ 𝟙 R'))) _

set_option backward.isDefEq.respectTransparency false in
/-- The split of `F ⊗ 1` into the tree of its seven factors (`splitRight`) is `boxSplitGen` (the chain), up to the re-association (twin of MS's `splitBridge`, with the explicit chain in place of `splitIso`'s (w1)). -/
theorem splitBridgeGen :
    whiskerLeftIso cR (whiskerRightIso (splitRight R' (pairWordGen cS eS M N)) ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) =
      Iso.refl (cR ≫ (((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R') ≫ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (boxSplitGen cS eS M N)
      ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫
        ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
      Iso.refl (cR ≫ (((M ⊗ₘ 𝟙 R') ≫ (((lunitInv S ⊗ₘ 𝟙 R') ≫ (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((assoc S S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R'))))) ≫ (N ⊗ₘ 𝟙 R'))) ≫ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, boxSplitGen, Category.comp_id]
  dsimp only [k2Flat, k3Flat, k8Flat, wordR, wordLR, wordRL, wordSplit, Word.map_of, Word.map_comp, Word.eval_of, Word.eval_comp,
    CompCells.flatIso_of, CompCells.flatIso_comp, k2Cells_cell, k3Cells_cell, k8Cells_cell, pairWordGen, triangleWordGen, tensorRight_map,
    tensorLeft_map, tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  bicategory


end Cattrace.MonoidalBicategory
