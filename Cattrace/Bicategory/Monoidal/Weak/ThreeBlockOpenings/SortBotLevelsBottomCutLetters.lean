import Cattrace.Bicategory.StrongTransNaturalityFlatVComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalf

/-!
# `bottom_eq_cut_qhalf`, part A (letters): the carried `S`-closing passing a word, as one family of cells

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (1)). The four box-moving families
`k9Cells`, `k10Cells eS`, `k11Cells S' S`, `k12Cells S' S` (`BoxMoveGenericCellsFlat`) compose vertically (`CompCells.vcomp`) into ONE family
`closingCells eS W`, whose component at `X` is the carried closing `a•_{X⊗S',S,W} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ eS) ⊗ 1) ⊙ (R_X ⊗ 1)` and whose cell at a
letter `f` is the COLUMN `k9Gen f ; k10Gen eS f ; k11Gen S' S f ; k12Gen S' S f` (`closingColumn_inv`): the closing passes `f` completely. Its
flattening along a word is the ROW-major pasting of the four flattenings (`flatIso_vcomp`), the shape of the bottom route's `k9FlatPair⁻¹ … k12FlatPair⁻¹`,
and the column-major pasting of the letter columns (`flatIso_comp`), the shape of the canonical words' cells. Here, generic in the letters:
* `tailWordGen eP Q`, the word of the four tail letters `a_P, U_P ⊗ eP, R_P, Q`; `closingFlatTail` and `k9FlatTail` … `k12FlatTail`, the flattenings
  of the families along it, boundaries written out (the kit's types name the objects through `tensorRight`, which `simp` and `bicategory` do not see
  through; every unfolding is an `_eq` lemma with explicit objects, proven by `rfl`);
* `tailPassGen eS eP Q tail'`: `Qhalf`'s (α), the sixteen row-major cells as a standalone iso on the suffix; `tailPassGen_hom`: it is `closingFlatTail⁻¹`;
* `qPassJoinGen`: `Qhalf`'s (γ) and (δ) as one iso; `qhalfGen_hom_eq`: `qhalfGen = (prefix ◁ tailPassGen) ⊗≫ qPassJoinGen`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Closing

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) (W : B)

/-- The carried `S`-closing as one family of cells on the letters: the vertical composite of `k12Cells`, `k11Cells`, `k10Cells eS`, `k9Cells`
(component at `X`: `a•_{X⊗S',S,W} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ eS) ⊗ 1) ⊙ (R_X ⊗ 1)`), between `(− ⊗ 1_{S'}) ⊗ 1_{S⊗W}` and `− ⊗ 1_W`. -/
def closingCells : CompCells ((tensorRight S').comp (tensorRight (S ⊗ W))) (tensorRight W) :=
  (k12Cells S' S W).vcomp ((k11Cells S' S W).vcomp ((k10Cells eS W).vcomp (k9Cells W)))

theorem closingCells_app (X : B) :
    (closingCells eS W).app X =
      assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) := rfl

/-- The column of `closingCells` at one letter `f`, boundary written out: the closing at `X` and `f ⊗ 1_W` against `(f ⊗ 1_{S'}) ⊗ 1_{S⊗W}`
and the closing at `Y`. -/
abbrev closingColumn {X Y : B} (f : X ⟶ Y) :
    ((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ (assocInv (Y ⊗ S') S W ≫ (assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ≅
      (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W)) ≫ (f ⊗ₘ 𝟙 W) :=
  (closingCells eS W).cell f

/-- `closingColumn` unfolded (the kit's `vcomp` cells at one letter, explicit objects). -/
theorem closingColumn_eq {X Y : B} (f : X ⟶ Y) : closingColumn eS W f = ((α_ ((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) (assocInv (Y ⊗ S') S W) ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)))).symm ≪≫ whiskerRightIso (k12Gen S' S f W).symm ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≪≫ α_ (assocInv (X ⊗ S') S W) (((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ≪≫ whiskerLeftIso (assocInv (X ⊗ S') S W) (((α_ (((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (assoc Y S' S ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k11Gen S' S f W).symm (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ≪≫ α_ (assoc X S' S ⊗ₘ 𝟙 W) ((f ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ≪≫ whiskerLeftIso (assoc X S' S ⊗ₘ 𝟙 W) (((α_ ((f ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W)).symm ≪≫ whiskerRightIso (k10Gen eS f W).symm (runit Y ⊗ₘ 𝟙 W) ≪≫ α_ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ((k9Gen f W).symm) ≪≫ (α_ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) (runit X ⊗ₘ 𝟙 W) (f ⊗ₘ 𝟙 W)).symm)) ≪≫ (α_ (assoc X S' S ⊗ₘ 𝟙 W) (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W)) (f ⊗ₘ 𝟙 W)).symm)) ≪≫ (α_ (assocInv (X ⊗ S') S W) ((assoc X S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W))) (f ⊗ₘ 𝟙 W)).symm) := rfl

/-- The column at one letter, inverse form: the closing passes `f` by `k9Gen`, `k10Gen`, `k11Gen`, `k12Gen`, each under the factors before it. -/
theorem closingColumn_inv {X Y : B} (f : X ⟶ Y) :
    (closingColumn eS W f).inv =
      𝟙 _ ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS f W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S f W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
      (k12Gen S' S f W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫
      𝟙 _ := by
  rw [closingColumn_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalComp, Category.assoc]
  bicategory

end Closing

section Tail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (Q : P ⟶ R) (tail' : R ⊗ R' ⟶ V) (W : B)

/-- The word of the four tail letters `a_P, U_P ⊗ eP, R_P, Q` (right-nested). -/
def tailWordGen : Word ((P ⊗ P') ⊗ P) R :=
  .comp (.of (assoc P P' P)) (.comp (.of (𝟙 P ⊗ₘ eP)) (.comp (.of (runit P)) (.of Q)))

/-- The flattening of `closingCells` along the tail word, boundary written out: the closing at `X₀ = (P ⊗ P') ⊗ P` and the four letters at `W`
against the four letters at `(· ⊗ 1_{S'}) ⊗ 1_{S⊗W}` and the closing at `R`. -/
abbrev closingFlatTail :
    (((assoc P P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((runit P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫
        ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) ≫
      (assocInv (R ⊗ S') S W ≫ (assoc R S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W)) ≅
    (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S W ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫
        (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 W)) ≫
      ((assoc P P' P ⊗ₘ 𝟙 W) ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ (runit P ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W)) :=
  (closingCells eS W).flatIso (tailWordGen eP Q)

/-- `k9FlatB` along the tail word, boundary written out. -/
abbrev k9FlatTail :
    (((assoc P P' P ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((runit P ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫
        ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ≫ (runit R ⊗ₘ 𝟙 W) ≅
      (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 W) ≫ ((assoc P P' P ⊗ₘ 𝟙 W) ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ (runit P ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W)) :=
  (k9Cells W).flatIso (tailWordGen eP Q)

/-- `k10FlatB eS` along the tail word, boundary written out. -/
abbrev k10FlatTail :
    (((assoc P P' P ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((runit P ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫
        ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≅
      ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (((assoc P P' P ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫
        ((runit P ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) :=
  (k10Cells eS W).flatIso (tailWordGen eP Q)

/-- `k11FlatB S' S` along the tail word, boundary written out. -/
abbrev k11FlatTail :
    ((((assoc P P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((runit P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫
        (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ≫ (assoc R S' S ⊗ₘ 𝟙 W) ≅
      (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) ≫ (((assoc P P' P ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫
        ((runit P ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) :=
  (k11Cells S' S W).flatIso (tailWordGen eP Q)

/-- `k12FlatB S' S` along the tail word, boundary written out. -/
abbrev k12FlatTail :
    (((assoc P P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((runit P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫
        ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) ≫ assocInv (R ⊗ S') S W ≅
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S W ≫ ((((assoc P P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫
        (((runit P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) :=
  (k12Cells S' S W).flatIso (tailWordGen eP Q)

/-- `k9FlatTail` unfolded (explicit objects). -/
theorem k9FlatTail_eq : k9FlatTail eP Q W = (α_ (((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) (runit R ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((α_ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) (runit R ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((α_ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) (runit R ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((k9Gen Q W).symm) ≪≫ (α_ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) (runit P ⊗ₘ 𝟙 W) ((Q ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k9Gen (runit P) W).symm ((Q ⊗ₘ 𝟙 W)) ≪≫ α_ (runit (P ⊗ unitObj B) ⊗ₘ 𝟙 W) ((runit P) ⊗ₘ 𝟙 W) ((Q ⊗ₘ 𝟙 W)))) ≪≫ (α_ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) (runit (P ⊗ unitObj B) ⊗ₘ 𝟙 W) (((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k9Gen (𝟙 P ⊗ₘ eP) W).symm (((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W)) ≪≫ α_ (runit (P ⊗ (P' ⊗ P)) ⊗ₘ 𝟙 W) ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) (((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W)))) ≪≫ (α_ (((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) (runit (P ⊗ (P' ⊗ P)) ⊗ₘ 𝟙 W) (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ ((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k9Gen (assoc P P' P) W).symm (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ ((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W)) ≪≫ α_ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 W) ((assoc P P' P) ⊗ₘ 𝟙 W) (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ ((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W))) := rfl
/-- `k10FlatTail` unfolded (explicit objects). -/
theorem k10FlatTail_eq : k10FlatTail eS eP Q W = (α_ (((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((α_ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((α_ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((k10Gen eS Q W).symm) ≪≫ (α_ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 W) (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k10Gen eS (runit P) W).symm (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ≪≫ α_ ((𝟙 (P ⊗ unitObj B) ⊗ₘ eS) ⊗ₘ 𝟙 W) (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)))) ≪≫ (α_ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((𝟙 (P ⊗ unitObj B) ⊗ₘ eS) ⊗ₘ 𝟙 W) ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k10Gen eS (𝟙 P ⊗ₘ eP) W).symm ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ≪≫ α_ ((𝟙 (P ⊗ (P' ⊗ P)) ⊗ₘ eS) ⊗ₘ 𝟙 W) (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)))) ≪≫ (α_ (((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((𝟙 (P ⊗ (P' ⊗ P)) ⊗ₘ eS) ⊗ₘ 𝟙 W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k10Gen eS (assoc P P' P) W).symm ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ≪≫ α_ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) (((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W))) := rfl
/-- `k11FlatTail` unfolded (explicit objects). -/
theorem k11FlatTail_eq : k11FlatTail eP Q W = (α_ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) (assoc R S' S ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ((α_ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) (assoc R S' S ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ((α_ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) (assoc R S' S ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ((k11Gen S' S Q W).symm) ≪≫ (α_ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (assoc P S' S ⊗ₘ 𝟙 W) (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k11Gen S' S (runit P) W).symm (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ≪≫ α_ (assoc (P ⊗ unitObj B) S' S ⊗ₘ 𝟙 W) (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)))) ≪≫ (α_ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (assoc (P ⊗ unitObj B) S' S ⊗ₘ 𝟙 W) ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k11Gen S' S (𝟙 P ⊗ₘ eP) W).symm ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ≪≫ α_ (assoc (P ⊗ (P' ⊗ P)) S' S ⊗ₘ 𝟙 W) (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)))) ≪≫ (α_ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (assoc (P ⊗ (P' ⊗ P)) S' S ⊗ₘ 𝟙 W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k11Gen S' S (assoc P P' P) W).symm ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ≪≫ α_ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) (((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W))) := rfl
/-- `k12FlatTail` unfolded (explicit objects). -/
theorem k12FlatTail_eq : k12FlatTail eP Q W = (α_ (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) (assocInv (R ⊗ S') S W) ≪≫ whiskerLeftIso (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ((α_ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) (assocInv (R ⊗ S') S W) ≪≫ whiskerLeftIso (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ((α_ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) (assocInv (R ⊗ S') S W) ≪≫ whiskerLeftIso (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ((k12Gen S' S Q W).symm) ≪≫ (α_ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) (assocInv (P ⊗ S') S W) ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k12Gen S' S (runit P) W).symm ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ≪≫ α_ (assocInv ((P ⊗ unitObj B) ⊗ S') S W) ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)))) ≪≫ (α_ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) (assocInv ((P ⊗ unitObj B) ⊗ S') S W) (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k12Gen S' S (𝟙 P ⊗ₘ eP) W).symm (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ≪≫ α_ (assocInv ((P ⊗ (P' ⊗ P)) ⊗ S') S W) ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)))) ≪≫ (α_ (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) (assocInv ((P ⊗ (P' ⊗ P)) ⊗ S') S W) (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k12Gen S' S (assoc P P' P) W).symm (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ≪≫ α_ (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S W) ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W))) := rfl

/-- `closingFlatTail` is the row-major pasting of the four flats (`flatIso_vcomp` three times; explicit objects). -/
theorem closingFlatTail_eq : closingFlatTail eS eP Q W = ((α_ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) (assocInv (R ⊗ S') S W) ((assoc R S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W)))).symm ≪≫ whiskerRightIso (k12FlatTail eP Q W) ((assoc R S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W))) ≪≫ α_ (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S W) (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ((assoc R S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W))) ≪≫ whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S W) (((α_ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) (assoc R S' S ⊗ₘ 𝟙 W) (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W))).symm ≪≫ whiskerRightIso (k11FlatTail eP Q W) (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W)) ≪≫ α_ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit R ⊗ₘ 𝟙 W)) ≪≫ whiskerLeftIso (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) (((α_ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 W) (runit R ⊗ₘ 𝟙 W)).symm ≪≫ whiskerRightIso (k10FlatTail eS eP Q W) (runit R ⊗ₘ 𝟙 W) ≪≫ α_ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) (runit R ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) ((k9FlatTail eP Q W)) ≪≫ (α_ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 W) (((assoc P P' P) ⊗ₘ 𝟙 W) ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ ((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W))).symm)) ≪≫ (α_ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 W)) (((assoc P P' P) ⊗ₘ 𝟙 W) ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ ((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W))).symm)) ≪≫ (α_ (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S W) ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 W))) (((assoc P P' P) ⊗ₘ 𝟙 W) ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 W) ≫ ((runit P) ⊗ₘ 𝟙 W) ≫ (Q ⊗ₘ 𝟙 W))).symm) := by
  unfold closingFlatTail closingCells
  rw [CompCells.flatIso_vcomp, CompCells.flatIso_vcomp, CompCells.flatIso_vcomp]
  rfl

/-- `Qhalf`'s (α) as a standalone isomorphism on the suffix: the carried closing at `X₀` passes the four tail letters, row-major
(`k9Gen` ×4, `k10Gen eS` ×4, `k11Gen S' S` ×4, `k12Gen S' S` ×4, each under the factors before it), the closing ending at `R`. -/
def tailPassGen :
    assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail' ≅
    (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (assoc P P' P) R') (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (𝟙 P ⊗ₘ eP) R') (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (runit P) R') ((Q ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (Q) R') (tail'))))))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (assoc P P' P) R') ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (𝟙 P ⊗ₘ eP) R') ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (runit P) R') (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (Q) R') ((runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerRightIso (k11Gen S' S (assoc P P' P) R') ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (𝟙 P ⊗ₘ eP) R') ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (runit P) R') (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (Q) R') (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerRightIso (k12Gen S' S (assoc P P' P) R') (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') ≪⊗≫
    whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (𝟙 P ⊗ₘ eP) R') (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')) ≪⊗≫
    whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (runit P) R') ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (Q) R') ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    Iso.refl _

/-- Row-major is column-major: `tailPassGen` is the inverse flattening of `closingCells` along the tail word. -/
theorem tailPassGen_hom :
    (tailPassGen eS eP Q tail').hom = 𝟙 _ ⊗≫ (closingFlatTail eS eP Q R').inv ▷ tail' ⊗≫ 𝟙 _ := by
  rw [closingFlatTail_eq, k9FlatTail_eq, k10FlatTail_eq, k11FlatTail_eq, k12FlatTail_eq]
  simp only [tailPassGen, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Tail

section QPass

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R ⊗ R' ⟶ V)

/-- `Qhalf`'s (γ) and (δ) as one isomorphism: from the word after (α) (the four tail letters at `(· ⊗ 1_{S'}) ⊗ U_{Bz}`, the closing at `R`) to
`qhalfTargetGen`: `Q` passes the `P`-closing letters and `a•` at the `RR` level (the slot sandwiches), the three letters are re-merged into `f'`,
and the `Q`-join into the `M`-joined box. -/
def qPassJoinGen :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail' ≅
    qhalfTargetGen cR cS cP eS eP M N Q tail' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (runit P ⊗ₘ 𝟙 S') (Q ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9Gen Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10Gen eP Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (assoc P P' P ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (assoc R P' P ⊗ₘ 𝟙 S') (S ⊗ R')).symm) ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorRightComp (assocInv (P ⊗ P') P S') (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) (assocInv (R ⊗ P') P S') (S ⊗ R')).symm) (((assoc R P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S') (Iso.refl (𝟙 (S ⊗ R'))))) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (compTensorRightId (M ⊗ₘ 𝟙 R') (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (unitBlockMerge (Q ⊗ₘ 𝟙 P') (N ⊗ₘ 𝟙 S')) (Iso.refl (M ⊗ₘ 𝟙 R')))) ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    Iso.refl _

/-- `qhalfGen` is (α) under the five prefix factors, then (γ)(δ). -/
theorem qhalfGen_hom_eq :
    (qhalfGen cR cS cP eS eP M N Q tail').hom =
      𝟙 _ ⊗≫ (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ◁ (tailPassGen eS eP Q tail').hom ⊗≫ (qPassJoinGen cR cS cP eS eP M N Q tail').hom ⊗≫ 𝟙 _ := by
  simp only [qhalfGen, tailPassGen, qPassJoinGen, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end QPass

end Cattrace.MonoidalBicategory
