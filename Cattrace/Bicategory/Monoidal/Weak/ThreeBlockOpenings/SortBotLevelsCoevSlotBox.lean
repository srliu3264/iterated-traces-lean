import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The box split in the slot, and `coevPGen` through `coevExtract` at the composite box (G1, step (C), part 1)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). Two bookkeeping facts for step (C). `mergeSlotGen_inv_eq`: MS's merge
of the seven slot factors into `U_{P⊗P'} ⊗ (F ⊗ U)` (`mergeSlotGen`, built from `splitRightLeft` and a re-association) is `U_{P⊗P'} ⊗ boxSplitGen`
followed by the collected tensorators `wordSplitIso (tensorLeft _)` of the right-nested slot word — the constraints of the composite
pseudofunctor `(− ⊗ U) ⋙ (U ⊗ −)` are `U ⊗ (constraints of − ⊗ U)` then the constraints of `U ⊗ −` (`wordSplitIso_comp_pseudofunctor`), and the
re-association of the tree passes the constraints (`map₂_rconsIso_wordSplitIso`, `wordSplitIso_whiskerLeft`). `slot_boxSplit_eq` is its form
under `U ⊗ C'_R`: `tensorLeftComp⁻¹ ; (U ⊗ C'_R) ◁ mergeSlotGen⁻¹ ; splitLeftGen⁻¹ = U ⊗ (C'_R ◁ boxSplitGen)`. `coevPGen_hom_eq` solves
`extract_eq_coevPGen` for `coevPGen`: `coevPGen = C'_R ◁ boxSplitGen⁻¹ ; coevExtract C'_R C'_P F ▷ … ; L•_I ◁ (C'_P ⊗ C'_R) ◁ mergeSlotGen⁻¹`.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor.StrongTrans.Word

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Box

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- The seven letters of the split box `(M ⊙ T_S ⊙ N) ⊗ U_{R'}` as a right-nested word (`sPrefixWordGen` without its first letter `C'_R`). -/
def sBoxWordGen : Word (R ⊗ R') (P ⊗ R') :=
  .comp (.of (M ⊗ₘ 𝟙 R')) (.comp (.of (lunitInv S ⊗ₘ 𝟙 R')) (.comp (.of ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))
    (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))))

theorem sPrefixWordGen_eq : sPrefixWordGen cR cS eS M N = .comp (.of cR) (sBoxWordGen cS eS M N) := rfl

/-- `sBoxWordGen` is the right-nested re-association of the pair word mapped by `− ⊗ U_{R'}`. -/
theorem sBoxWordGen_eq :
    sBoxWordGen cS eS M N =
      .comp (.of (M ⊗ₘ 𝟙 R')) (rcons ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))) := rfl

/-- `boxSplitGen` is the split of the pair word followed by the re-association `M ⊗ U ◁ rconsIso` of the triangle's tree. -/
theorem boxSplitGen_hom_eq :
    (boxSplitGen cS eS M N).hom =
      (splitRight R' (pairWordGen cS eS M N)).hom ≫
        (M ⊗ₘ 𝟙 R') ◁ (rconsIso ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))).hom := by
  dsimp only [boxSplitGen]
  erw [Iso.trans_hom]
  congr 1
  dsimp only [rconsIso, rcons, triangleWordGen, Word.map, Word.eval, tensorRight_map, tensorRight_obj]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- **`mergeSlotGen⁻¹` is the slot image of `boxSplitGen` followed by the collected tensorators of the right-nested slot word.** -/
theorem mergeSlotGen_inv_eq :
    (mergeSlotGen (R' := R') (P' := P') cS eS M N).inv =
      (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (boxSplitGen (R' := R') cS eS M N).hom) ≫
        (wordSplitIso (tensorLeft (P ⊗ P')) (sBoxWordGen cS eS M N)).hom := by
  rw [← tensorLeft_map₂, boxSplitGen_hom_eq, PrelaxFunctor.map₂_comp, Category.assoc]
  have hw : (tensorLeft (P ⊗ P')).map₂
        ((M ⊗ₘ 𝟙 R') ◁ (rconsIso ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))).hom) ≫
        (wordSplitIso (tensorLeft (P ⊗ P'))
          (.comp (.of (M ⊗ₘ 𝟙 R')) (rcons ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))))).hom =
      (wordSplitIso (tensorLeft (P ⊗ P'))
          (.comp (.of (M ⊗ₘ 𝟙 R')) (.comp ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))))).hom ≫
        wordSplit (tensorLeft (P ⊗ P')) (.of (M ⊗ₘ 𝟙 R')) ◁
          (wordSplitRcons (tensorLeft (P ⊗ P')) ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))).hom :=
    wordSplitIso_whiskerLeft (tensorLeft (P ⊗ P')) (.of (M ⊗ₘ 𝟙 R'))
      (w₂ := .comp ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R')))
      (w₂' := rcons ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R')))
      (rconsIso ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))).hom
      (wordSplitRcons (tensorLeft (P ⊗ P')) ((triangleWordGen cS eS).map (tensorRight R')) (.of (N ⊗ₘ 𝟙 R'))).hom
      (map₂_rconsIso_wordSplitIso _ _ _)
  dsimp only [sBoxWordGen_eq]
  rw [hw]
  simp only [mergeSlotGen, Iso.trans_inv, Iso.symm_inv, splitRightLeft, wordSplitIso_comp_pseudofunctor, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.assoc]
  dsimp only [splitRight, pairWordGen, Word.map_comp, Word.map_of, tensorRight_map]
  congr 2
  dsimp only [triangleWordGen, wordSplitComp, Word.map, wordSplitRcons, rcons, wordSplit, Word.eval, tensorRight_map, tensorLeft_map,
    tensorRight_obj, tensorLeft_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_inv, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- **The box split in the slot under `U ⊗ C'_R`**: `tensorLeftComp⁻¹ ; (U ⊗ C'_R) ◁ mergeSlotGen⁻¹ ; splitLeftGen⁻¹ = U ⊗ (C'_R ◁ boxSplitGen)`. -/
theorem slot_boxSplit_eq :
    (tensorLeftComp (P ⊗ P') cR ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')).inv ≫
        (𝟙 (P ⊗ P') ⊗ₘ cR) ◁ (mergeSlotGen (R' := R') (P' := P') cS eS M N).inv ≫ (splitLeftGen cR cS eS M N (P ⊗ P')).inv =
      (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (cR ◁ (boxSplitGen (R' := R') cS eS M N).hom)) := by
  rw [tensorLeft_map₂_whiskerLeft_weak, mergeSlotGen_inv_eq, whiskerLeft_comp, Category.assoc]
  congr 2
  dsimp only [splitLeftGen, sPrefixWordGen_eq, wordSplitIso_comp, Word.eval_comp, Word.eval_of]
  dsimp only [sBoxWordGen, Word.eval]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, wordSplitIso_of, Iso.refl_inv, id_whiskerRight, Category.id_comp,
    tensorLeft_mapComp_eq, Iso.symm_inv, tensorLeft_map, wordSplit_of, Category.assoc, whiskerLeft_hom_inv_assoc]

end Box

section CoevP

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- The suffix `Ψ` of `splitWordGen` after the prefix `sPrefixGen`: `L•_P ⊗ U`, `(C'_P ⊗ U_P) ⊗ U`, the closing of `P`, the tail. -/
abbrev pSuffixGen : P ⊗ R' ⟶ V :=
  (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail

/-- **`coevPGen` through `coevExtract` at the composite box** (`extract_eq_coevPGen` solved for `coevPGen`): `C'_R ◁ boxSplitGen⁻¹`,
`coevExtract C'_R C'_P (M ⊙ T_S ⊙ N)` with the closing of `P` and the tail behind, `L•_I ◁ (C'_P ⊗ C'_R) ◁ mergeSlotGen⁻¹`. -/
theorem coevPGen_hom_eq :
    (coevPGen cR cS cP eS eP M N tail).hom =
      𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        (coevExtract cR cP (M ≫ (triangleOneCell cS eS ≫ N))).hom ▷
          ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).inv ▷ pCloseTailGen eP tail)) ⊗≫ 𝟙 _ := by
  have h := congrArg Iso.hom (extract_eq_coevPGen cR cS cP eS eP M N tail)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp,
    Category.comp_id] at h
  have h3 := congrArg (fun x : (cR ≫ ((((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R')) ≫
        (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ⟶
      lunitInv (unitObj B) ≫ ((cP ⊗ₘ cR) ≫ (((𝟙 (P ⊗ P') ⊗ₘ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R') ≫
        ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) =>
    (𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫ x ⊗≫
      lunitInv (unitObj B) ◁ ((cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).inv ▷ pCloseTailGen eP tail)) ⊗≫ 𝟙 _ :
        splitWordGen cR cS cP eS eP M N tail ⟶
          lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ (𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫
            (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
            (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ pCloseTailGen eP tail)) h
  have e₁ : cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ≫ cR ◁ ((boxSplitGen cS eS M N).hom ▷ pSuffixGen cP eP tail) =
      𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  have e₂ : lunitInv (unitObj B) ◁ ((cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).hom ▷ pCloseTailGen eP tail)) ≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).inv ▷ pCloseTailGen eP tail)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id, whiskerLeft_id]
  refine Eq.trans ?_ (h3.symm.trans ?_)
  · symm
    calc _ = 𝟙 _ ⊗≫ (cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ≫
            cR ◁ ((boxSplitGen cS eS M N).hom ▷ pSuffixGen cP eP tail)) ⊗≫ (coevPGen cR cS cP eS eP M N tail).hom ⊗≫
          (lunitInv (unitObj B) ◁ ((cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).hom ▷ pCloseTailGen eP tail)) ≫
            lunitInv (unitObj B) ◁ ((cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).inv ▷ pCloseTailGen eP tail))) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [e₁, e₂]; bicategory
  · simp only [coevExtract, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id]
    bicategory

end CoevP

end Cattrace.MonoidalBicategory
