import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing

/-!
# The Boxes identity (H-C), part 4: closing vs tail

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj; BOXES_WORDS.md §2). The sub-identity (C2) of the core: hb's
(α) cells (the carried `S`-closing passes the four letters `a_{P,P',P}`, `U_P ⊗ E_P`, `R_P`, `Q` of the `P`-closing-and-`Q` word at the
strand `R'`, row by row), then (γ₁)–(γ₃) (`Q` passes `R_P`, `U_P ⊗ E_P`, `a_{P,P',P}` at the level `((−) ⊗ 1_{S'}) ⊗ 1_{S⊗R'}`), then
the merge of the `P`-closing at `R` into one box — equal `Q` passing the `P`-closing at the level `(−) ⊗ 1_{R'}` (`boxQGen`'s cells
2–4), the merge there (`boxQGen`'s cell 8), the closing passing the box `(Q ⊗ 1) ⊗ 1` and then the closed box `blockCloseGen eP R`
(`convCanonGen`'s `boxPastCloseGen` and `k12Gen`). Proof: `closingRows_eq_cpWord` (rows → letters), three cubes `closingPass_cube`
at `R_{(Q)}`, the interchange of `Q` and `E_P`, the naturality of `a` at `(Q, 1, 1)`, and `closingPass_comp` twice for the merged box.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Merges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- hb's merge of the three closing boxes at the level `((−) ⊗ 1_V) ⊗ 1_W` (`tensorRightComp₃` there and in the slot) is the two
`strandMergeRR` merges, inner first (`tensorRightComp_natural_right`). -/
theorem merge3_eq_two {X Y Z T : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ T) (V W : B) :
    (tensorRightComp₃ (s₁ ⊗ₘ 𝟙 V) (s₂ ⊗ₘ 𝟙 V) (s₃ ⊗ₘ 𝟙 V) W).hom ≫
        (tensorFun B).map₂ ((tensorRightComp₃ s₁ s₂ s₃ V).hom ×ₘ 𝟙 (𝟙 W)) =
      ((s₁ ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (strandMergeRR s₂ s₃ V W).hom ≫ (strandMergeRR s₁ (s₂ ≫ s₃) V W).hom := by
  simp only [tensorRightComp₃, strandMergeRR, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, whiskerLeft_comp]
  rw [map₂_prod_comp_id, tensorRightComp_natural_right_assoc]

/-- The three-fold tensorator against the two tensorators splitting the box again. -/
theorem merge3_split {X Y Z T : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ T) (V : B) :
    (tensorRightComp₃ s₁ s₂ s₃ V).hom ≫ (tensorRightComp s₁ (s₂ ≫ s₃) V).inv ≫ (s₁ ⊗ₘ 𝟙 V) ◁ (tensorRightComp s₂ s₃ V).inv =
      𝟙 _ := by
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv]

end Merges

section Tail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' P P' R R' : B} (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (Q : P ⟶ R)

set_option maxHeartbeats 1600000 in
/-- **Rows to letters** at the word `a_{P,P',P} ⊙ (U_P ⊗ E_P) ⊙ R_P ⊙ Q`: hb's sixteen (α) cells, row by row, equal `closingPass` at
each letter (`closingRows_eq_cpWord`). -/
theorem rowsToLetters :
    𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen ((assoc P P' P)) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((k9Gen ((𝟙 P ⊗ₘ eP)) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((k9Gen ((runit P)) R').hom ▷ ((Q ⊗ₘ 𝟙 R'))))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((k9Gen (Q) R').hom)))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS ((assoc P P' P)) R').hom ▷ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((k10Gen eS ((𝟙 P ⊗ₘ eP)) R').hom ▷ ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((k10Gen eS ((runit P)) R').hom ▷ (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (Q) R').hom ▷ ((runit (R) ⊗ₘ 𝟙 R'))))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S ((assoc P P' P)) R').hom ▷ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S ((𝟙 P ⊗ₘ eP)) R').hom ▷ ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S ((runit P)) R').hom ▷ (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S (Q) R').hom ▷ (((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))))) ⊗≫
      (k12Gen S' S ((assoc P P' P)) R').hom ▷ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S ((𝟙 P ⊗ₘ eP)) R').hom ▷ (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S ((runit P)) R').hom ▷ ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (Q) R').hom ▷ ((assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))))) ⊗≫
      𝟙 (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ carriedCloseGen eS R R') =
    𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom))) ⊗≫
      𝟙 (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ carriedCloseGen eS R R') := by
  have h := closingRows_eq_cpWord eS R'
    (.comp (.of (assoc P P' P)) (.comp (.of (𝟙 P ⊗ₘ eP)) (.comp (.of (runit P)) (.of Q))))
  simp only [closingRows, k9FlatB_comp_inv, k10FlatB_comp_inv, k11FlatB_comp_inv, k12FlatB_comp_inv, k9FlatB_of_inv, k10FlatB_of_inv,
    k11FlatB_of_inv, k12FlatB_of_inv, cpWord] at h
  dsimp only [wordR_of, wordR_comp, wordRR_of, wordRR_comp, wordRRR_of, wordRRR_comp] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · bicategory
  · bicategory

set_option maxHeartbeats 1600000 in
/-- **Closing vs tail** (C2). -/
theorem closingTail :
    𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') =
    𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ (rightStrandLift (runitNat Q).symm R').hom)) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ (tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ (blockCloseGen eP R ⊗ₘ 𝟙 R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (blockCloseGen eP R) R').hom ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
  calc _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((𝟙 (carriedCloseGen eS (P ⊗ unitObj B) R' ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫ (closingPass eS (runit P) R').hom ▷ (Q ⊗ₘ 𝟙 R') ⊗≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS Q R').hom ⊗≫ (rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ carriedCloseGen eS R R' ⊗≫ 𝟙 ((((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((𝟙 (carriedCloseGen eS (P ⊗ unitObj B) R' ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫ carriedCloseGen eS (P ⊗ unitObj B) R' ◁ (rightStrandLift (runitNat Q).symm R').hom ⊗≫ (closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ▷ ((runit R) ⊗ₘ 𝟙 R') ⊗≫ (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (runit R) R').hom ⊗≫ 𝟙 ((((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [closingPass_cube eS (runitNat Q).symm R']
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ unitObj B) R' ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ unitObj B) R' ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))))) ◁ ((closingPass eS (runit R) R').hom) ≫ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom)) ▷ (((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R'))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ unitObj B) R' ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom)) ▷ ((carriedCloseGen eS (R ⊗ unitObj B) R' ≫ ((runit R) ⊗ₘ 𝟙 R'))) ≫ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))))) ◁ ((closingPass eS (runit R) R').hom)) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom)) ▷ ((((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ≫ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (P ⊗ unitObj B) R'))) ◁ ((rightStrandLift (runitNat Q).symm R').hom)) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ (carriedCloseGen eS (R ⊗ unitObj B) R' ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R')))) ◁ ((rightStrandLift (runitNat Q).symm R').hom) ≫ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom)) ▷ ((((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ (carriedCloseGen eS (R ⊗ unitObj B) R' ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [← whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((𝟙 (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫ (closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ⊗≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (Q ⊗ₘ 𝟙 (unitObj B)) R').hom ⊗≫ (rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ carriedCloseGen eS (R ⊗ unitObj B) R' ⊗≫ 𝟙 ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (R ⊗ unitObj B) R'))) ▷ (((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((𝟙 (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫ carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ (rightStrandLift (blockInterchange Q eP) R').hom ⊗≫ (closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ⊗≫ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (𝟙 R ⊗ₘ eP) R').hom ⊗≫ 𝟙 ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (R ⊗ unitObj B) R'))) ▷ (((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [closingPass_cube eS (blockInterchange Q eP) R']
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((closingPass eS (assoc P P' P) R').hom) ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')))) ≫ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (P ⊗ (P' ⊗ P)) R')) ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R'))) ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom)) ≫ ((closingPass eS (assoc P P' P) R').hom) ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS (P ⊗ (P' ⊗ P)) R' ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [← whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((closingPass eS (assoc P P' P) R').hom) ▷ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ≫ (((runit R) ⊗ₘ 𝟙 R'))) ≫ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (P ⊗ (P' ⊗ P)) R')) ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      (((carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R'))) ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R'))) ≫ ((closingPass eS (assoc P P' P) R').hom) ▷ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R')) ≫ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [← whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom)) ≫ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom) ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom) ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((carriedCloseGen eS (R ⊗ unitObj B) R' ≫ ((runit R) ⊗ₘ 𝟙 R')))) ≫ ((((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R'))) ≫ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom) ▷ (((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (R ⊗ unitObj B) R') ≫ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom) ▷ ((carriedCloseGen eS (R ⊗ (P' ⊗ P)) R' ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R')) ≫ (((runit R) ⊗ₘ 𝟙 R'))) ≫ ((((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R')) ⊗≫ (closingPass eS (assoc P P' P) R').hom ▷ ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R') ⊗≫ (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (Q ⊗ₘ 𝟙 (P' ⊗ P)) R').hom ⊗≫ (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ carriedCloseGen eS (R ⊗ (P' ⊗ P)) R' ⊗≫ 𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (R ⊗ (P' ⊗ P)) R'))) ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 R')) ⊗≫ carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ⊗≫ (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ ((assoc R P' P) ⊗ₘ 𝟙 R') ⊗≫ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (assoc R P' P) R').hom ⊗≫ 𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (R ⊗ (P' ⊗ P)) R'))) ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [closingPass_cube eS (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R']
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ (((assoc R P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ (((assoc R P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [merge3_eq_two]
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ (((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom ≫ (tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv ≫ ((assoc R P' P) ⊗ₘ 𝟙 R') ◁ (tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv))) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ (((assoc R P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [merge3_split]
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv)) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ (((assoc R P' P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv))) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ (((assoc R P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv)) ⊗≫
      (((carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ◁ (((assoc R P' P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv)) ≫ ((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom) ▷ (((assoc R P' P) ⊗ₘ 𝟙 R') ≫ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv)) ⊗≫
      (((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom) ▷ (((assoc R P' P) ⊗ₘ 𝟙 R') ≫ ((((𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R'))) ≫ ((((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS ((R ⊗ P') ⊗ P) R')) ◁ (((assoc R P' P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      (((carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv) ≫ ((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom) ▷ ((((assoc R P' P) ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((R ⊗ P') ⊗ P) R' ◁ (((assoc R P' P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      (((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom) ▷ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R')) ≫ ((((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS ((R ⊗ P') ⊗ P) R')) ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv)) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((R ⊗ P') ⊗ P) R' ◁ (((assoc R P' P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((R ⊗ P') ⊗ P) R' ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv)) ⊗≫
      ((((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((carriedCloseGen eS ((R ⊗ P') ⊗ P) R' ≫ ((assoc R P' P) ⊗ₘ 𝟙 R')))) ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv) ≫ (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom)) ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom)) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R')) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((R ⊗ P') ⊗ P) R' ◁ ((tensorRightComp ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) R').inv)) ⊗≫
      ((((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc R P' P) R').hom)) ▷ ((((𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R')) ≫ (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (R ⊗ (P' ⊗ P)) R'))) ◁ ((tensorRightComp (𝟙 R ⊗ₘ eP) ((runit R)) R').inv)) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 R ⊗ₘ eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R')))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit R) R').hom))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR (𝟙 R ⊗ₘ eP) ((runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((strandMergeRR ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)) S' (S ⊗ R')).hom ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') := by
          rw [whisker_exchange]
    _ = _ := by
          rw [closingPass_comp eS R' ((assoc R P' P)) ((𝟙 R ⊗ₘ eP) ≫ (runit R)), closingPass_comp eS R' (𝟙 R ⊗ₘ eP) ((runit R))]
          bicategory

end Tail

end Cattrace.MonoidalBicategory
