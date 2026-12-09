import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxCutAsm1

/-!
# The box brick, left side at the cut (G1, step (E), B345)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The left side of `pextF₁_box` (the front at `sPrefixGen₂`, the slot
split, `blockInterchange⁻¹`, `blockUnitMerge`, the slot join, the two `assocInvNat`, `lunitInvUnitSplit⁻¹`) rewritten with
`pextF₁_sPrefixGen₂_eq` and `pextF₁_sPrefixGen₃_slot`: the common prefix of the two sides of the box brick (the move of the prefix, the two
interchanges of `M ⊗ U` with the front letters, the merges, `passFront` at `C'_S ⊙ (N ⊗ U)` in the slot) followed by the remainder of the
left side. Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Box

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- **(B345) The box brick** (hom level; statement moved here from `SortBotLevelsCoevBox`, proof = `box_lhs_cut`, `box_remainder_eq`, `nestedCoevRHS_cells_cut`): `pextF₁` at `sPrefixGen₂`, the slot split, `blockInterchange⁻¹`, `blockUnitMerge`, the slot join, the
two `assocInvNat`, `lunitInvUnitSplit⁻¹` equal `nestedCoevLHS`'s cells (9)–(18). -/
theorem pextF₁_box :
    (𝟙 _ ⊗≫ (pextF₁ cP (sPrefixGen₂ cR cS M N)).hom ▷ (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((splitLeftGen₂ cR cS M N (P ⊗ P')).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail))) ⊗≫
        lunitInv (unitObj B) ◁ ((blockInterchange cP (lunitInv (unitObj B))).inv ▷ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((blockUnitMerge cP (cS ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail))) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((cP ⊗ₘ (cS ⊗ₘ cR)) ◁
          (((tensorLeftComp (P ⊗ P') (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom)) ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail)))) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((cP ⊗ₘ (cS ⊗ₘ cR)) ◁ ((assocInvNat (𝟙 (P ⊗ P')) (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷
          ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail)))) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((assocInvNat cP cS cR).hom ▷
          (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail))) ⊗≫
        lunitInvUnitSplit.inv ▷
          (((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail) ⊗≫ 𝟙 _ :
      sPrefixGen₂ cR cS M N ≫ ((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail ⟶
        nestedCoevTarget cR cS cP eS eP M N tail) =
      (Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (lunitInv P ⊗ₘ 𝟙 S') ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorRightComp (N ⊗ₘ 𝟙 S') ((lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (S ⊗ R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerRightIso (blockInterchange ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorRightId cR cS ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S'))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (coevExtract cS cP N) (Iso.refl cR))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorIdCompRight cR (lunitInv (unitObj B)) ((cP ⊗ₘ cS) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso ((compTensorRightId cR (cP ⊗ₘ cS) ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso ((tensorRightComp (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (assocInv (P ⊗ P') P S') (R ⊗ R')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso ((blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).symm) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (blockUnitMerge (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
        Iso.refl _ :
        sPrefixGen₂ cR cS M N ≫ ((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail ≅
          nestedCoevTarget cR cS cP eS eP M N tail).hom := by
  rw [box_lhs_cut, nestedCoevRHS_cells_cut]
  exact (box_assemble_part_1 cR cS cP eS eP M N tail)

end Box

end Cattrace.MonoidalBicategory
