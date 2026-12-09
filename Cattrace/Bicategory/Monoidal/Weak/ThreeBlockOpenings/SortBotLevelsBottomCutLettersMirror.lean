import Cattrace.Bicategory.StrongTransNaturalityFlatVComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalfMirror

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part A (letters): the carried `S`-closing passing a word, as one family of cells

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutLetters` (d67f5aaf), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the closing cells `k*Cells ↦ k*CellsMirror` (`CompCells` of the mirrored slot pseudofunctors `tensorLeft`), `vcomp` generic).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (1)). The four box-moving families
`k9CellsMirror`, `k10CellsMirror eS`, `k11CellsMirror S' S`, `k12CellsMirror S' S` (`BoxMoveGenericCellsFlat`) compose vertically (`CompCells.vcomp`) into ONE family
`closingCells eS W`, whose component at `X` is the carried closing `a_{X⊗S',S,W} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ eS) ⊗ 1) ⊙ (L_X ⊗ 1)` and whose cell at a
letter `f` is the COLUMN `k9MirrorGen f ; k10MirrorGen eS f ; k11MirrorGen S' S f ; k12MirrorGen S' S f` (`closingColumn_inv`): the closing passes `f` completely. Its
flattening along a word is the ROW-major pasting of the four flattenings (`flatIso_vcomp`), the shape of the bottom route's `k9FlatPairMirror⁻¹ … k12FlatPairMirror⁻¹`,
and the column-major pasting of the letter columns (`flatIso_comp`), the shape of the canonical words' cells. Here, generic in the letters:
* `tailWordGen eP Q`, the word of the four tail letters `a•_P, U_P ⊗ eP, L_P, Q`; `closingFlatTail` and `k9FlatTail` … `k12FlatTail`, the flattenings
  of the families along it, boundaries written out (the kit's types name the objects through `tensorLeft`, which `simp` and `bicategory` do not see
  through; every unfolding is an `_eq` lemma with explicit objects, proven by `rfl`);
* `tailPassGen eS eP Q tail'`: `QhalfMirror`'s (α), the sixteen row-major cells as a standalone iso on the suffix; `tailPassGen_hom`: it is `closingFlatTail⁻¹`;
* `qPassJoinGen`: `QhalfMirror`'s (γ) and (δ) as one iso; `qhalfGen_hom_eq`: `qhalfGenMirror = (prefix ◁ tailPassGen) ⊗≫ qPassJoinGen`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Closing

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) (W : B)

/-- Mirror of `closingCells` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The carried `S`-closing as one family of cells on the letters: the vertical composite of `k12CellsMirror`, `k11CellsMirror`, `k10CellsMirror eS`, `k9CellsMirror`
(component at `X`: `a_{X⊗S',S,W} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ eS) ⊗ 1) ⊙ (L_X ⊗ 1)`), between `(− ⊗ 1_{S'}) ⊗ 1_{S⊗W}` and `− ⊗ 1_W`. -/
def closingCellsMirror :
    CompCells ((tensorLeft S').comp (tensorLeft (W ⊗ S))) (tensorLeft W) :=
  (k12CellsMirror W S S').vcomp ((k11CellsMirror W S S').vcomp ((k10CellsMirror W eS).vcomp (k9CellsMirror W)))

theorem closingCellsMirror_app (X : B) :
    (closingCellsMirror eS W).app X =
      assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) :=
  rfl

/-- Mirror of `closingColumn` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The column of `closingCellsMirror` at one letter `f`, boundary written out: the closing at `X` and `f ⊗ 1_W` against `(f ⊗ 1_{S'}) ⊗ 1_{S⊗W}`
and the closing at `Y`. -/
abbrev closingColumnMirror {X Y : B} (f : X ⟶ Y) :
    (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f)) ≫ (assoc W S (S' ⊗ Y) ≫ (𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ≅
      (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X)) ≫ (𝟙 W ⊗ₘ f) :=
  (closingCellsMirror eS W).cell f

/-- Mirror of `closingColumn_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `closingColumnMirror` unfolded (the kit's `vcomp` cells at one letter, explicit objects). -/
theorem closingColumnMirror_eq {X Y : B} (f : X ⟶ Y) :
    closingColumnMirror eS W f =
      ((α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f)) (assoc W S (S' ⊗ Y)) ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)))).symm ≪≫ whiskerRightIso (k12MirrorGen W S S' f).symm ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ≪≫ α_ (assoc W S (S' ⊗ X)) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ f))) ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ≪≫ whiskerLeftIso (assoc W S (S' ⊗ X)) ((α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ f))) (𝟙 W ⊗ₘ assocInv S S' Y) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))).symm ≪≫ whiskerRightIso (k11MirrorGen W S S' f).symm ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ≪≫ α_ (𝟙 W ⊗ₘ assocInv S S' X) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ f)) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S S' X) ((α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ f)) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y)).symm ≪≫ whiskerRightIso (k10MirrorGen W eS f).symm (𝟙 W ⊗ₘ lunit Y) ≪≫ α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) (𝟙 W ⊗ₘ lunit Y) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) (k9MirrorGen W f).symm ≪≫ (α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) (𝟙 W ⊗ₘ lunit X) (𝟙 W ⊗ₘ f)).symm) ≪≫ (α_ (𝟙 W ⊗ₘ assocInv S S' X) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X)) (𝟙 W ⊗ₘ f)).symm) ≪≫ (α_ (assoc W S (S' ⊗ X)) ((𝟙 W ⊗ₘ assocInv S S' X) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X))) (𝟙 W ⊗ₘ f)).symm) :=
  rfl

/-- Mirror of `closingColumn_inv` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The column at one letter, inverse form: the closing passes `f` by `k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen`, `k12MirrorGen`, each under the factors before it. -/
theorem closingColumnMirror_inv {X Y : B} (f : X ⟶ Y) :
    (closingColumnMirror eS W f).inv =
      𝟙 _ ⊗≫
      assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W f).hom)) ⊗≫
      assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS f).hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
      assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' f).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
      (k12MirrorGen W S S' f).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
      𝟙 _ := by
  rw [closingColumnMirror_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalComp, Category.assoc]
  bicategory

end Closing

section Tail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) (Q : P ⟶ R) (tail' : R' ⊗ R ⟶ V) (W : B)

/-- Mirror of `tailWordGen` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The word of the four tail letters `a•_P, U_P ⊗ eP, L_P, Q` (right-nested). -/
def tailWordGenMirror :
    Word (P ⊗ (P' ⊗ P)) R :=
  .comp (.of (assocInv P P' P)) (.comp (.of (eP ⊗ₘ 𝟙 P)) (.comp (.of (lunit P)) (.of Q)))

/-- Mirror of `closingFlatTail` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The flattening of `closingCellsMirror` along the tail word, boundary written out: the closing at `X₀ = (P ⊗ P') ⊗ P` and the four letters at `W`
against the four letters at `(· ⊗ 1_{S'}) ⊗ 1_{S⊗W}` and the closing at `R`. -/
abbrev closingFlatTailMirror :
    ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' P)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit P)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (assoc W S (S' ⊗ R) ≫ (𝟙 W ⊗ₘ assocInv S S' R) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R)) ≅
      (assoc W S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 W ⊗ₘ lunit (P ⊗ (P' ⊗ P)))) ≫ ((𝟙 W ⊗ₘ assocInv P P' P) ≫ (𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ lunit P) ≫ (𝟙 W ⊗ₘ Q)) :=
  (closingCellsMirror eS W).flatIso (tailWordGenMirror eP Q)

/-- Mirror of `k9FlatTail` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k9FlatBMirror` along the tail word, boundary written out. -/
abbrev k9FlatTailMirror :
    ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit P)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≫ (𝟙 W ⊗ₘ lunit R) ≅
      (𝟙 W ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ ((𝟙 W ⊗ₘ assocInv P P' P) ≫ (𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ lunit P) ≫ (𝟙 W ⊗ₘ Q)) :=
  (k9CellsMirror W).flatIso (tailWordGenMirror eP Q)

/-- Mirror of `k10FlatTail` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k10FlatBMirror eS` along the tail word, boundary written out. -/
abbrev k10FlatTailMirror :
    ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ lunit P)) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≅
      (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit P)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) :=
  (k10CellsMirror W eS).flatIso (tailWordGenMirror eP Q)

/-- Mirror of `k11FlatTail` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k11FlatBMirror S' S` along the tail word, boundary written out. -/
abbrev k11FlatTailMirror :
    ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' P))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) ≫ (𝟙 W ⊗ₘ assocInv S S' R) ≅
      (𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ lunit P)) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) :=
  (k11CellsMirror W S S').flatIso (tailWordGenMirror eP Q)

/-- Mirror of `k12FlatTail` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k12FlatBMirror S' S` along the tail word, boundary written out. -/
abbrev k12FlatTailMirror :
    ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' P)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit P)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ assoc W S (S' ⊗ R) ≅
      assoc W S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' P))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) :=
  (k12CellsMirror W S S').flatIso (tailWordGenMirror eP Q)

/-- Mirror of `k9FlatTail_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k9FlatTailMirror` unfolded (explicit objects). -/
theorem k9FlatTailMirror_eq :
    k9FlatTailMirror eP Q W =
      (α_ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) (𝟙 W ⊗ₘ lunit R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (α_ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) (𝟙 W ⊗ₘ lunit R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) (α_ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) (𝟙 W ⊗ₘ lunit R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) (k9MirrorGen W Q).symm ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) (𝟙 W ⊗ₘ lunit P) (𝟙 W ⊗ₘ Q)).symm ≪≫ whiskerRightIso (k9MirrorGen W (lunit P)).symm (𝟙 W ⊗ₘ Q) ≪≫ α_ (𝟙 W ⊗ₘ lunit (unitObj B ⊗ P)) (𝟙 W ⊗ₘ (lunit P)) (𝟙 W ⊗ₘ Q)) ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) (𝟙 W ⊗ₘ lunit (unitObj B ⊗ P)) ((𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))).symm ≪≫ whiskerRightIso (k9MirrorGen W (eP ⊗ₘ 𝟙 P)).symm ((𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q)) ≪≫ α_ (𝟙 W ⊗ₘ lunit ((P ⊗ P') ⊗ P)) (𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ((𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))) ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (𝟙 W ⊗ₘ lunit ((P ⊗ P') ⊗ P)) ((𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))).symm ≪≫ whiskerRightIso (k9MirrorGen W (assocInv P P' P)).symm ((𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q)) ≪≫ α_ (𝟙 W ⊗ₘ lunit (P ⊗ (P' ⊗ P))) (𝟙 W ⊗ₘ (assocInv P P' P)) ((𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))) :=
  rfl
/-- Mirror of `k10FlatTail_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k10FlatTailMirror` unfolded (explicit objects). -/
theorem k10FlatTailMirror_eq :
    k10FlatTailMirror eS eP Q W =
      (α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) (α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) (k10MirrorGen W eS Q).symm ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))).symm ≪≫ whiskerRightIso (k10MirrorGen W eS (lunit P)).symm (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≪≫ α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (unitObj B ⊗ P))) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (unitObj B ⊗ P))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)))).symm ≪≫ whiskerRightIso (k10MirrorGen W eS (eP ⊗ₘ 𝟙 P)).symm ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≪≫ α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 ((P ⊗ P') ⊗ P))) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)))) ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 ((P ⊗ P') ⊗ P))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)))).symm ≪≫ whiskerRightIso (k10MirrorGen W eS (assocInv P P' P)).symm ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) ≪≫ α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)))) :=
  rfl
/-- Mirror of `k11FlatTail_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k11FlatTailMirror` unfolded (explicit objects). -/
theorem k11FlatTailMirror_eq :
    k11FlatTailMirror eP Q W =
      (α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) (𝟙 W ⊗ₘ assocInv S S' R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) (𝟙 W ⊗ₘ assocInv S S' R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) (α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) (𝟙 W ⊗ₘ assocInv S S' R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) (k11MirrorGen W S S' Q).symm ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) (𝟙 W ⊗ₘ assocInv S S' P) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))).symm ≪≫ whiskerRightIso (k11MirrorGen W S S' (lunit P)).symm (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≪≫ α_ (𝟙 W ⊗ₘ assocInv S S' (unitObj B ⊗ P)) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) (𝟙 W ⊗ₘ assocInv S S' (unitObj B ⊗ P)) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)))).symm ≪≫ whiskerRightIso (k11MirrorGen W S S' (eP ⊗ₘ 𝟙 P)).symm ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) ≪≫ α_ (𝟙 W ⊗ₘ assocInv S S' ((P ⊗ P') ⊗ P)) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)))) ≪≫ (α_ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (𝟙 W ⊗ₘ assocInv S S' ((P ⊗ P') ⊗ P)) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)))).symm ≪≫ whiskerRightIso (k11MirrorGen W S S' (assocInv P P' P)).symm ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) ≪≫ α_ (𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)))) :=
  rfl
/-- Mirror of `k12FlatTail_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k12FlatTailMirror` unfolded (explicit objects). -/
theorem k12FlatTailMirror_eq :
    k12FlatTailMirror eP Q W =
      (α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) (assoc W S (S' ⊗ R)) ≪≫ whiskerLeftIso (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) (assoc W S (S' ⊗ R)) ≪≫ whiskerLeftIso (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q)) (assoc W S (S' ⊗ R)) ≪≫ whiskerLeftIso (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) (k12MirrorGen W S S' Q).symm ≪≫ (α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) (assoc W S (S' ⊗ P)) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))).symm ≪≫ whiskerRightIso (k12MirrorGen W S S' (lunit P)).symm (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≪≫ α_ (assoc W S (S' ⊗ (unitObj B ⊗ P))) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) ≪≫ (α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (assoc W S (S' ⊗ (unitObj B ⊗ P))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))))).symm ≪≫ whiskerRightIso (k12MirrorGen W S S' (eP ⊗ₘ 𝟙 P)).symm ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) ≪≫ α_ (assoc W S (S' ⊗ ((P ⊗ P') ⊗ P))) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))))) ≪≫ (α_ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (assoc W S (S' ⊗ ((P ⊗ P') ⊗ P))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))))).symm ≪≫ whiskerRightIso (k12MirrorGen W S S' (assocInv P P' P)).symm ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) ≪≫ α_ (assoc W S (S' ⊗ (P ⊗ (P' ⊗ P)))) (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))))) :=
  rfl

/-- Mirror of `closingFlatTail_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `closingFlatTailMirror` is the row-major pasting of the four flats (`flatIso_vcomp` three times; explicit objects). -/
theorem closingFlatTailMirror_eq :
    closingFlatTailMirror eS eP Q W =
      ((α_ ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q))) (assoc W S (S' ⊗ R)) ((𝟙 W ⊗ₘ assocInv S S' R) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R)))).symm ≪≫ whiskerRightIso (k12FlatTailMirror eP Q W) ((𝟙 W ⊗ₘ assocInv S S' R) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R))) ≪≫ α_ (assoc W S (S' ⊗ (P ⊗ (P' ⊗ P)))) ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) ((𝟙 W ⊗ₘ assocInv S S' R) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R))) ≪≫ whiskerLeftIso (assoc W S (S' ⊗ (P ⊗ (P' ⊗ P)))) ((α_ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q)))) (𝟙 W ⊗ₘ assocInv S S' R) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R))).symm ≪≫ whiskerRightIso (k11FlatTailMirror eP Q W) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R)) ≪≫ α_ (𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ lunit R)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ((α_ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q))) (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 R)) (𝟙 W ⊗ₘ lunit R)).symm ≪≫ whiskerRightIso (k10FlatTailMirror eS eP Q W) (𝟙 W ⊗ₘ lunit R) ≪≫ α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q))) (𝟙 W ⊗ₘ lunit R) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (k9FlatTailMirror eP Q W) ≪≫ (α_ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (𝟙 W ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ((𝟙 W ⊗ₘ (assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))).symm) ≪≫ (α_ (𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 W ⊗ₘ lunit (P ⊗ (P' ⊗ P)))) ((𝟙 W ⊗ₘ (assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))).symm) ≪≫ (α_ (assoc W S (S' ⊗ (P ⊗ (P' ⊗ P)))) ((𝟙 W ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 W ⊗ₘ lunit (P ⊗ (P' ⊗ P))))) ((𝟙 W ⊗ₘ (assocInv P P' P)) ≫ (𝟙 W ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 W ⊗ₘ (lunit P)) ≫ (𝟙 W ⊗ₘ Q))).symm) := by
  unfold closingFlatTailMirror closingCellsMirror
  rw [CompCells.flatIso_vcomp, CompCells.flatIso_vcomp, CompCells.flatIso_vcomp]
  rfl

/-- Mirror of `tailPassGen` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `QhalfMirror`'s (α) as a standalone isomorphism on the suffix: the carried closing at `X₀` passes the four tail letters, row-major
(`k9MirrorGen` ×4, `k10MirrorGen eS` ×4, `k11MirrorGen S' S` ×4, `k12MirrorGen S' S` ×4, each under the factors before it), the closing ending at `R`. -/
def tailPassGenMirror :
    assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv P P' P)) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q) ≫ tail' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerRightIso (k9MirrorGen R' (assocInv P P' P)) ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q) ≫ tail')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (whiskerRightIso (k9MirrorGen R' (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q) ≫ tail'))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k9MirrorGen R' (lunit P)) ((𝟙 R' ⊗ₘ Q) ≫ tail')))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) (whiskerRightIso (k9MirrorGen R' Q) tail')))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerRightIso (k10MirrorGen R' eS (assocInv P P' P)) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (whiskerRightIso (k10MirrorGen R' eS (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k10MirrorGen R' eS (lunit P)) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) (whiskerRightIso (k10MirrorGen R' eS Q) ((𝟙 R' ⊗ₘ lunit R) ≫ tail')))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerRightIso (k11MirrorGen R' S S' (assocInv P P' P)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (whiskerRightIso (k11MirrorGen R' S S' (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) (whiskerRightIso (k11MirrorGen R' S S' (lunit P)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) (whiskerRightIso (k11MirrorGen R' S S' Q) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))) ≪⊗≫
    whiskerRightIso (k12MirrorGen R' S S' (assocInv P P' P)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail') ≪⊗≫
    whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerRightIso (k12MirrorGen R' S S' (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')) ≪⊗≫
    whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k12MirrorGen R' S S' (lunit P)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))) ≪⊗≫
    whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) (whiskerRightIso (k12MirrorGen R' S S' Q) ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))) ≪⊗≫
    Iso.refl _

/-- Mirror of `tailPassGen_hom` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Row-major is column-major: `tailPassGenMirror` is the inverse flattening of `closingCellsMirror` along the tail word. -/
theorem tailPassGenMirror_hom :
    (tailPassGenMirror eS eP Q tail').hom =
      𝟙 _ ⊗≫
      (closingFlatTailMirror eS eP Q R').inv ▷ tail' ⊗≫
      𝟙 _ := by
  rw [closingFlatTailMirror_eq, k9FlatTailMirror_eq, k10FlatTailMirror_eq, k11FlatTailMirror_eq, k12FlatTailMirror_eq]
  simp only [tailPassGenMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Tail

section QPass

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R' ⊗ R ⟶ V)

/-- Mirror of `qPassJoinGen` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `QhalfMirror`'s (γ) and (δ) as one isomorphism: from the word after (α) (the four tail letters at `(· ⊗ 1_{S'}) ⊗ U_{Bz}`, the closing at `R`) to
`qhalfTargetGenMirror`: `Q` passes the `P`-closing letters and `a` at the `RR` level (the slot sandwiches), the three letters are re-merged into `f'`,
and the `Q`-join into the `M`-joined box. -/
def qPassJoinGenMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail' ≅
      qhalfTargetGenMirror cR cS cP eS eP M N Q tail' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ lunit P) (𝟙 S' ⊗ₘ Q) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k9MirrorGen S' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) (𝟙 S' ⊗ₘ lunit R)).symm) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)) (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k10MirrorGen S' eP Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' P) (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k11MirrorGen S' P P' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) (𝟙 S' ⊗ₘ assocInv P P' R)).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (assoc S' P (P' ⊗ P)) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k12MirrorGen S' P P' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q)) (assoc S' P (P' ⊗ R))).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) (whiskerRightIso (tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)))) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (compTensorLeftId (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R' ⊗ₘ M)) (blockUnitMerge (𝟙 S' ⊗ₘ N) (𝟙 P' ⊗ₘ Q)))) ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))) ≪⊗≫
    Iso.refl _

/-- Mirror of `qhalfGen_hom_eq` (`SortBotLevelsBottomCutLetters`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `qhalfGenMirror` is (α) under the five prefix factors, then (γ)(δ). -/
theorem qhalfGenMirror_hom_eq :
    (qhalfGenMirror cR cS cP eS eP M N Q tail').hom =
      𝟙 _ ⊗≫
      (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ◁ (tailPassGenMirror eS eP Q tail').hom ⊗≫
      (qPassJoinGenMirror cR cS cP eS eP M N Q tail').hom ⊗≫
      𝟙 _ := by
  simp only [qhalfGenMirror, tailPassGenMirror, qPassJoinGenMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end QPass

end Cattrace.MonoidalBicategory
