import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosingMirror
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# MIRROR — The Boxes identity (H-C), part 4: closing vs tail

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsBoxesTail` (28b9d2ea), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj; BOXES_WORDS.md §2). The sub-identity (C2) of the core: hb's
(α) cells (the carried `S`-closing passes the four letters `a_{P,P',P}`, `U_P ⊗ E_P`, `L_P`, `Q` of the `P`-closing-and-`Q` word at the
strand `R'`, row by row), then (γ₁)–(γ₃) (`Q` passes `L_P`, `U_P ⊗ E_P`, `a_{P,P',P}` at the level `((−) ⊗ 1_{S'}) ⊗ 1_{S⊗R'}`), then
the merge of the `P`-closing at `R` into one box — equal `Q` passing the `P`-closing at the level `(−) ⊗ 1_{R'}` (`boxQGenMirror`'s cells
2–4), the merge there (`boxQGenMirror`'s cell 8), the closing passing the box `(Q ⊗ 1) ⊗ 1` and then the closed box `blockCloseMirrorGen eP R`
(`convCanonGen`'s `boxPastCloseGen` and `k12MirrorGen`). Proof: `closingRows_eq_cpWord` (rows → letters), three cubes `closingPass_cube`
at `R_{(Q)}`, the interchange of `Q` and `E_P`, the naturality of `a` at `(Q, 1, 1)`, and `closingPass_comp` twice for the merged box.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Merges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `merge3_eq_two` (`SortBotLevelsBoxesTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). hb's merge of the three closing boxes at the level `((−) ⊗ 1_V) ⊗ 1_W` (`tensorLeftComp₃` there and in the slot) is the two
`strandMergeLL` merges, inner first (`DualPair.tensorLeftComp_natural_right`). -/
theorem merge3_eq_two_mirror {X Y Z T : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ T) (V W : B) :
    (tensorLeftComp₃ W (𝟙 V ⊗ₘ s₁) (𝟙 V ⊗ₘ s₂) (𝟙 V ⊗ₘ s₃)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp₃ V s₁ s₂ s₃).hom) =
      (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ s₁)) ◁ (strandMergeLL s₂ s₃ V W).hom ≫ (strandMergeLL s₁ (s₂ ≫ s₃) V W).hom := by
  simp only [tensorLeftComp₃, strandMergeLL, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp]
  rw [map₂_prod_id_comp_mirror, reassoc_of% DualPair.tensorLeftComp_natural_right]

/-- Mirror of `merge3_split` (`SortBotLevelsBoxesTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The three-fold tensorator against the two tensorators splitting the box again. -/
theorem merge3_split_mirror {X Y Z T : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ T) (V : B) :
    (tensorLeftComp₃ V s₁ s₂ s₃).hom ≫ (tensorLeftComp V s₁ (s₂ ≫ s₃)).inv ≫ (𝟙 V ⊗ₘ s₁) ◁ (tensorLeftComp V s₂ s₃).inv =
      𝟙 _ := by
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv]

end Merges

section Tail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' P P' R R' : B} (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) (Q : P ⟶ R)

set_option maxHeartbeats 1600000 in
/-- Mirror of `rowsToLetters` (`SortBotLevelsBoxesTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **Rows to letters** at the word `a_{P,P',P} ⊙ (U_P ⊗ E_P) ⊙ L_P ⊙ Q`: hb's sixteen (α) cells, row by row, equal `closingPassMirror` at
each letter (`closingRowsMirror_eq_cpWord`). -/
theorem rowsToLettersMirror :
    𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ◁ ((k9MirrorGen R' (assocInv P P' P)).hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) ◁ ((k9MirrorGen R' (eP ⊗ₘ 𝟙 P)).hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((k9MirrorGen R' (lunit P)).hom ▷ (𝟙 R' ⊗ₘ Q)))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ◁ (k9MirrorGen R' Q).hom))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((k10MirrorGen R' eS (assocInv P P' P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R)))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ◁ ((k10MirrorGen R' eS (eP ⊗ₘ 𝟙 P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((k10MirrorGen R' eS (lunit P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R)))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ◁ ((k10MirrorGen R' eS Q).hom ▷ (𝟙 R' ⊗ₘ lunit R)))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((k11MirrorGen R' S S' (assocInv P P' P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ◁ ((k11MirrorGen R' S S' (eP ⊗ₘ 𝟙 P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R)))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ◁ ((k11MirrorGen R' S S' (lunit P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R))))) ⊗≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ◁ ((k11MirrorGen R' S S' Q).hom ▷ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R)))))) ⊗≫ (k12MirrorGen R' S S' (assocInv P P' P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((k12MirrorGen R' S S' (eP ⊗ₘ 𝟙 P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R))) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((k12MirrorGen R' S S' (lunit P)).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R)))) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ◁ ((k12MirrorGen R' S S' Q).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R))))) ⊗≫ 𝟙 (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ carriedCloseGenMirror eS R R') =
      𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
      (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
      (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫
      (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (lunit P) R').hom ▷ (𝟙 R' ⊗ₘ Q))) ⊗≫
      (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ◁ (closingPassMirror eS Q R').hom)) ⊗≫
      𝟙 (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ carriedCloseGenMirror eS R R') := by
  have h :=
      closingRowsMirror_eq_cpWord eS R' (.comp (.of (assocInv P P' P)) (.comp (.of (eP ⊗ₘ 𝟙 P)) (.comp (.of (lunit P)) (.of Q))))
  simp only [closingRowsMirror, k9FlatBMirror_comp_inv, k10FlatBMirror_comp_inv, k11FlatBMirror_comp_inv, k12FlatBMirror_comp_inv, k9FlatBMirror_of_inv, k10FlatBMirror_of_inv, k11FlatBMirror_of_inv, k12FlatBMirror_of_inv, cpWordMirror] at h
  dsimp only [wordL_of, wordL_comp, wordLL_of, wordLL_comp, wordLLL_of, wordLLL_comp] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  ·  bicategory
  ·  bicategory

set_option maxHeartbeats 1600000 in
/-- Mirror of `closingTail` (`SortBotLevelsBoxesTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **Closing vs tail** (C2). -/
theorem closingTailMirror :
    𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫ (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (lunit P) R').hom ▷ (𝟙 R' ⊗ₘ Q))) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ◁ (closingPassMirror eS Q R').hom)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((leftStrandLift (leftStrandLift (lunitNat Q).symm S') (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R')) ⊗≫ (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') =
      𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
      carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
      carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
      carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
      carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
      (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP R) ⊗≫
      (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (closingPassMirror eS (blockCloseMirrorGen eP R) R').hom ⊗≫
      𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
  calc _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
        (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
        (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫
        (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ (𝟙 (carriedCloseGenMirror eS (unitObj B ⊗ P) R' ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫ (closingPassMirror eS (lunit P) R').hom ▷ (𝟙 R' ⊗ₘ Q) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ◁ (closingPassMirror eS Q R').hom ⊗≫ (leftStrandLift (leftStrandLift (lunitNat Q).symm S') (R' ⊗ S)).hom ▷ carriedCloseGenMirror eS R R' ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R'))) ⊗≫
        (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R')) ⊗≫
        (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
        (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
        𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ (𝟙 (carriedCloseGenMirror eS (unitObj B ⊗ P) R' ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫ carriedCloseGenMirror eS (unitObj B ⊗ P) R' ◁ (leftStrandLift (lunitNat Q).symm R').hom ⊗≫ (closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ◁ (closingPassMirror eS (lunit R) R').hom ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R')) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [closingPassMirror_cube eS (lunitNat Q).symm R']
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ (carriedCloseGenMirror eS (unitObj B ⊗ P) R' ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R')) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ (carriedCloseGenMirror eS (unitObj B ⊗ P) R' ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))))) ◁ (closingPassMirror eS (lunit R) R').hom ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom) ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R')) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ (carriedCloseGenMirror eS (unitObj B ⊗ P) R' ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom) ▷ (carriedCloseGenMirror eS (unitObj B ⊗ R) R' ≫ (𝟙 R' ⊗ₘ (lunit R))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))))) ◁ (closingPassMirror eS (lunit R) R').hom) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom) ▷ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ carriedCloseGenMirror eS (unitObj B ⊗ P) R')) ◁ (leftStrandLift (lunitNat Q).symm R').hom) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS (unitObj B ⊗ R) R' ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ◁ (leftStrandLift (lunitNat Q).symm R').hom ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom) ▷ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ ((closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS (unitObj B ⊗ R) R' ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [← whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ⊗≫ (closingPassMirror eS (eP ⊗ₘ 𝟙 P) R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ◁ (closingPassMirror eS (𝟙 (unitObj B) ⊗ₘ Q) R').hom ⊗≫ (leftStrandLift (leftStrandLift (blockInterchange eP Q).symm S') (R' ⊗ S)).hom ▷ carriedCloseGenMirror eS (unitObj B ⊗ R) R' ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ carriedCloseGenMirror eS (unitObj B ⊗ R) R')) ▷ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ⊗≫ carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ (leftStrandLift (blockInterchange eP Q).symm R').hom ⊗≫ (closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ (closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ carriedCloseGenMirror eS (unitObj B ⊗ R) R')) ▷ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [closingPassMirror_cube eS (blockInterchange eP Q).symm R']
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          ((closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R') ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          ((carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom) ≫ (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (lunit R))))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R' ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [← whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          ((closingPassMirror eS (assocInv P P' P) R').hom ▷ (((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ (lunit R))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ carriedCloseGenMirror eS ((P ⊗ P') ⊗ P) R') ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          ((carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P))) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R))) ≫ (closingPassMirror eS (assocInv P P' P) R').hom ▷ (((𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R') ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [← whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom) ≫ (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit R))) ≫ carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          ((leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (carriedCloseGenMirror eS (unitObj B ⊗ R) R' ≫ (𝟙 R' ⊗ₘ (lunit R)))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R))) ≫ (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ carriedCloseGenMirror eS (unitObj B ⊗ R) R') ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (closingPassMirror eS (assocInv P P' P) R').hom ▷ ((𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ ((closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          ((leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ ((carriedCloseGenMirror eS ((P ⊗ P') ⊗ R) R' ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 R' ⊗ₘ (lunit R))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R)))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ⊗≫ (closingPassMirror eS (assocInv P P' P) R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ◁ (closingPassMirror eS (𝟙 (P ⊗ P') ⊗ₘ Q) R').hom ⊗≫ (leftStrandLift (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) S') (R' ⊗ S)).hom ▷ carriedCloseGenMirror eS ((P ⊗ P') ⊗ R) R' ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ≫ carriedCloseGenMirror eS ((P ⊗ P') ⊗ R) R')) ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q))) ⊗≫ carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ (leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ⊗≫ (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ (𝟙 R' ⊗ₘ (assocInv P P' R)) ⊗≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (closingPassMirror eS (assocInv P P' R) R').hom ⊗≫ 𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ≫ carriedCloseGenMirror eS ((P ⊗ P') ⊗ R) R')) ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          rw [closingPassMirror_cube eS (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R']
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (((tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (R' ⊗ S)) ×ₘ (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom)) ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          rw [merge3_eq_two_mirror]
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ ((tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom ≫ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv ≫ (𝟙 R' ⊗ₘ (assocInv P P' R)) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv)) ⊗≫
          (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          rw [merge3_split_mirror]
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv)) ⊗≫
          (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv) ⊗≫
          ((carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv) ≫ (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R))))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv) ⊗≫
          ((closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ (𝟙 R' ⊗ₘ ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R') ◁ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          ((carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv ≫ (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ≫ (𝟙 R' ⊗ₘ ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          ((closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ (𝟙 R' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R') ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' R)) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((closingPassMirror eS (assocInv P P' R) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ (𝟙 R' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R' ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' R)))) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (closingPassMirror eS (assocInv P P' R) R').hom) ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ◁ (leftStrandLift (lunitNat Q).symm R').hom)) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (assocInv P P' P)) ◁ ((leftStrandLift (blockInterchange eP Q).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((leftStrandLift (whiskerLeftIso (assocInv P P' P) (tensorIdLeft P P' Q).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 P') Q).symm) R').hom ▷ ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          carriedCloseGenMirror eS (P ⊗ (P' ⊗ P)) R' ◁ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ◁ (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)).hom) ⊗≫
          (closingPassMirror eS (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)) R').hom ▷ (𝟙 R' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (carriedCloseGenMirror eS (P ⊗ (P' ⊗ R)) R' ◁ (tensorLeftComp R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))).inv) ⊗≫
          (((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ (closingPassMirror eS (assocInv P P' R) R').hom) ▷ (𝟙 R' ⊗ₘ ((eP ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ≫ carriedCloseGenMirror eS ((P ⊗ P') ⊗ R) R')) ◁ (tensorLeftComp R' (eP ⊗ₘ 𝟙 R) (lunit R)).inv) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((closingPassMirror eS (eP ⊗ₘ 𝟙 R) R').hom ▷ (𝟙 R' ⊗ₘ (lunit R)))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ◁ (closingPassMirror eS (lunit R) R').hom)) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' R))) ◁ ((strandMergeLL (eP ⊗ₘ 𝟙 R) (lunit R) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R'))) ⊗≫
          (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ◁ ((strandMergeLL (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)) S' (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS R R')) ⊗≫
          𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ ((assocInv P P' R) ≫ (eP ⊗ₘ 𝟙 R) ≫ (lunit R)))) ≫ carriedCloseGenMirror eS R R') := by
          rw [whisker_exchange]
    _ = _ := by
          rw [closingPassMirror_comp eS R' (assocInv P P' R) ((eP ⊗ₘ 𝟙 R) ≫ (lunit R)), closingPassMirror_comp eS R' (eP ⊗ₘ 𝟙 R) (lunit R)]
          bicategory

end Tail

end Cattrace.MonoidalBicategory
