import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen

/-!
# The `S`-level isomorphism `sLevelGen` on the prefix (G1, step (B2): the cell lifted into the slot by `coevSGen ⊙ boxNGen`)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (B) of its proof. The cells of `coevSGen` and `boxNGen` that act
inside the slot `U_{P⊗P'} ⊗ (−)` (resp. `C'_P ⊗ (−)`) are the slot lifts of cells on the PREFIX `Φ = C'_R ⊙ (f₁ ⊗ 1) ⊙ ⋯ ⊙ (f₇ ⊗ 1) : I → P ⊗ R'`
of `splitWordGen`: `coevExtract cR cS M` (the seven cells k2–k8 at `M`), the merge of the `S`-closing word at `S` and its split, the box
moves `k9Gen`–`k12Gen` at `N`, the join `unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})` and the merge of the `S`-closing at the carried `P`.
`sLevelGen` is that chain of cells, UN-lifted, on the prefix: `Φ ≅ Φ' = L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})) ⊙ a•_{P⊗S',S,R'} ⊙
(blockCloseGen eS P ⊗ 1)`. Step (B2) shows `coevSGen ≪≫ boxNGen` is its slot lift (with the bookkeeping), step (C) moves it in front of the
`P`-extraction by `pext_natural`. Source: Campbell–Ponto, proof of Proposition 6.11 (the `S`-pair's moves of Figure 6.14).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {R R' S S' P P' : B}
  (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- The prefix of `splitWordGen`: `C'_R` and the seven factors of the box `F = M ⊙ T_S ⊙ N` at the strand `R'`. -/
abbrev sPrefixGen : unitObj B ⟶ P ⊗ R' :=
  cR ≫ (M ⊗ₘ 𝟙 R') ≫ (lunitInv S ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫
    (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R')

/-- The prefix after the `S`-level moves: the `S`-pair's coevaluation beside `C'_R`, the two boxes joined, the `S`-closing at the carried `P`. -/
abbrev sPrefixGen' : unitObj B ⟶ P ⊗ R' :=
  lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ S') S R' ≫ (blockCloseGen eS P ⊗ₘ 𝟙 R')

/-- **The `S`-level isomorphism on the prefix**: `coevExtract` at `M`, the merge of the `S`-closing word at `S` and its split (the un-lifted
`mergeS` of `coevSGen` and `splitS` of `boxNGen`), `k9Gen`–`k12Gen` at `N`, the join `unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})`, the merge of
the `S`-closing word at the carried `P` — the cells of `coevSGen ⊙ boxNGen` inside the slot, in their order, each under the factors before it. -/
def sLevelGen : sPrefixGen cR cS eS M N ≅ sPrefixGen' cR cS eS M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (coevExtract cR cS M)
      ((assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R')) ≪⊗≫
    -- the S-closing word merged at S (coevSGen's `mergeS`) and split again (boxNGen's `splitS`)
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R')
        (whiskerRightIso (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R') (N ⊗ₘ 𝟙 R'))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R')
        (whiskerRightIso (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').symm (N ⊗ₘ 𝟙 R'))))) ≪⊗≫
    -- N past R_S, U_S ⊗ E'_S, a_S, a•
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso (assoc S S' S ⊗ₘ 𝟙 R')
        (whiskerLeftIso ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') (k9Gen N R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso (assoc S S' S ⊗ₘ 𝟙 R')
        (whiskerRightIso (k10Gen eS N R') (runit P ⊗ₘ 𝟙 R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R')
        (whiskerRightIso (k11Gen S' S N R') (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerRightIso (k12Gen S' S N R')
        ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))))) ≪⊗≫
    -- the join of the two boxes
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR)
      (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R'))
        (assocInv (P ⊗ S') S R' ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))) ≪⊗≫
    -- the S-closing word merged at the carried P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (P ⊗ S') S R')
        (tensorRightComp₃ (assoc P S' S) (𝟙 P ⊗ₘ eS) (runit P) R')))) ≪⊗≫
    Iso.refl _

end Cattrace.MonoidalBicategory
