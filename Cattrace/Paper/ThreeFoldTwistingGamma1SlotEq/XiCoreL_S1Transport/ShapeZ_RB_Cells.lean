import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_RB_Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenR

/-! # `XiCoreL_S1Transport.ShapeZ_RB_Cells`: the bookkeeping row of the Z brick as a formal cell

Helpers of `ShapeZ_RB_iface.xcLS1_tz_rowB_rebr` (G1, Z row B, 2026-10-30; prefix `xcLS1_tz_rb_`). Every piece of the row
`ShapeZ_RB_Defs.xcLS1_tz_rowBc` is a structural cell between coherence words, so the row is the 2-cell of one formal bookkeeping
cell `xcLS1_tz_rb_cell : Cell (AIn₀ ⬝ tplσ) (cross ⬝ AIn₁)` (`xcLS1_tz_rb_rowBc_eval`), and its identity with the statement's `rebr`
is `rebr_eq_cell` (the uniqueness half of the bookkeeping node, `Cell.eval_unique`).

* `xcLS1_tz_rb_cN`: `compNat` of two formal cells (`Cell.compAssoc`, `compL`, `compR`); its 2-cell is `compNat` of theirs (`rfl`).
* The seven squares `xcLS1_tz_rb_c₁ … c₇`, each with its 2-cell: `κ⁻¹` at `Ew` is `Cell.assocInvNatR` backwards; the pentagon `r₂` is
  `pentRevCell` backwards and `Cell.compAssoc`, its unit constraint `tensorIdRight` moved into the next square, which is then
  `Cell.assocInvNatL` (`xcLS1_tz_rb_sq₂₃`: `compNat_conj_last`, `compNat_conj_middle`); `whiskerNatRight (braidNat a• U_W) U_T` is the
  tensorators of `− ⊗ U_T` around `Cell.braidNatL` (`whiskerNatRight_id_eq'`); `assocNat U_W a• U_T` is `Cell.assocNatM`;
  `whiskerNatLeft U_W −` is the tensorators of `U_W ⊗ −` around the inner cell (`whiskerNatLeft_id_eq`), the inner cells being
  `xcLS1_tz_A₆a` (`xcLS1_tz_rb_A₆aCell`: `sinkNestCounitF` is the cell of `SinkCrossNat.regroupCancel_eq_cell`, by
  `ZsOpenR.regroupCancel_eq_sinkNestCounitF`; then `pentRevCell`, `Cell.assocCounit`) and `κ⁻¹` at `E'w`.
* The conversions `xcLS1_tz_cS`, `xcLS1_tz_cT` as cells (`xcLS1_tz_rb_cS`, `xcLS1_tz_rb_cT`; `rfl`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-- The formal `compNat`: two cells pasted along their common vertical word, with the associators of `⊙` as `compNat` has them. -/
def xcLS1_tz_rb_cN {P Q R S T U : Obj B} {x : Word P Q} {s₁ : Word Q R} {s₂ : Word R S} {t₁ : Word P T} {y₁ : Word T R}
    {t₂ : Word T U} {y : Word U S} (c₁ : Cell (x.comp s₁) (t₁.comp y₁)) (c₂ : Cell (y₁.comp s₂) (t₂.comp y)) :
    Cell (x.comp (s₁.comp s₂)) ((t₁.comp t₂).comp y) :=
  .trans (.symm (.compAssoc x s₁ s₂)) (.trans (.compR c₁ s₂) (.trans (.compAssoc t₁ y₁ s₂)
    (.trans (.compL t₁ c₂) (.symm (.compAssoc t₁ t₂ y)))))

/-- The 2-cell of the formal `compNat` is `compNat` of the 2-cells. -/
theorem xcLS1_tz_rb_cN_eval {P Q R S T U : Obj B} {x : Word P Q} {s₁ : Word Q R} {s₂ : Word R S} {t₁ : Word P T} {y₁ : Word T R}
    {t₂ : Word T U} {y : Word U S} (c₁ : Cell (x.comp s₁) (t₁.comp y₁)) (c₂ : Cell (y₁.comp s₂) (t₂.comp y)) :
    (xcLS1_tz_rb_cN c₁ c₂).eval = compNat c₁.eval c₂.eval := rfl

section RowB
variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')

local notation "oy₁" => Obj.atom y₁
local notation "oy₂" => Obj.atom y₂
local notation "oW" => Obj.atom W
local notation "oP" => Obj.tensor (Obj.atom y₁) (Obj.atom y₂)

/-! ### The counit `Φ ⬝ Φ• ≅ U` of the sink re-nesting (`sinkNestCounitF`) -/

/-- `Φ = a ⬝ (y₁ ◁ a)` of the sink re-nesting as a word. -/
abbrev xcLS1_tz_rb_nestW : Word (((oy₁).tensor ((oy₂).tensor Z)).tensor T) ((oy₁).tensor ((oy₂).tensor (Z.tensor T))) :=
  (Word.assoc oy₁ ((oy₂).tensor Z) T).comp (Word.whiskerL oy₁ (Word.assoc oy₂ Z T))

/-- `Φ• = (y₁ ◁ a•) ⬝ a•` as a word. -/
abbrev xcLS1_tz_rb_nestInvW : Word ((oy₁).tensor ((oy₂).tensor (Z.tensor T))) (((oy₁).tensor ((oy₂).tensor Z)).tensor T) :=
  (Word.whiskerL oy₁ (Word.assocInv oy₂ Z T)).comp (Word.assocInv oy₁ ((oy₂).tensor Z) T)

/-- The formal cell of `sinkNestCounitF`, `Φ ⬝ Φ• ≅ U`: the cell of `regroupCancel_eq_cell`, on tensor words. -/
def xcLS1_tz_rb_counitCell :
    Cell ((xcLS1_tz_rb_nestW y₁ y₂ Z T).comp (xcLS1_tz_rb_nestInvW y₁ y₂ Z T)) (Word.id (((oy₁).tensor ((oy₂).tensor Z)).tensor T)) :=
  .trans (.compAssoc (Word.assoc oy₁ ((oy₂).tensor Z) T) (Word.whiskerL oy₁ (Word.assoc oy₂ Z T))
      ((Word.whiskerL oy₁ (Word.assocInv oy₂ Z T)).comp (Word.assocInv oy₁ ((oy₂).tensor Z) T)))
    (.trans (.compL (Word.assoc oy₁ ((oy₂).tensor Z) T) (.symm (.compAssoc (Word.whiskerL oy₁ (Word.assoc oy₂ Z T))
        (Word.whiskerL oy₁ (Word.assocInv oy₂ Z T)) (Word.assocInv oy₁ ((oy₂).tensor Z) T))))
      (.trans (.compL (Word.assoc oy₁ ((oy₂).tensor Z) T) (.compR (.whiskerLComp oy₁ (Word.assoc oy₂ Z T) (Word.assocInv oy₂ Z T))
          (Word.assocInv oy₁ ((oy₂).tensor Z) T)))
        (.trans (.compL (Word.assoc oy₁ ((oy₂).tensor Z) T) (.compR (.whiskerL oy₁ (.symm (.assocUnit oy₂ Z T)))
            (Word.assocInv oy₁ ((oy₂).tensor Z) T)))
          (.trans (.compL (Word.assoc oy₁ ((oy₂).tensor Z) T) (.compR (.whiskerLId oy₁ (((oy₂).tensor Z).tensor T))
              (Word.assocInv oy₁ ((oy₂).tensor Z) T)))
            (.trans (.compL (Word.assoc oy₁ ((oy₂).tensor Z) T) (.idComp (Word.assocInv oy₁ ((oy₂).tensor Z) T)))
              (.symm (.assocUnit oy₁ ((oy₂).tensor Z) T)))))))

/-- `sinkNestCounitF` is the 2-cell of its formal cell: it is `regroupCancel` (`regroupCancel_eq_sinkNestCounitF`), the `rebr` of
`Φ ⬝ Φ•` and `U`, which is the cell of `regroupCancel_eq_cell`, the same cell on the atoms `Z.eval`, `T.eval`. -/
theorem xcLS1_tz_rb_counitCell_eval : sinkNestCounitF y₁ y₂ Z.eval T.eval = (xcLS1_tz_rb_counitCell y₁ y₂ Z T).eval := by
  rw [← regroupCancel_eq_sinkNestCounitF, regroupCancel_eq_cell]
  rfl

/-! ### The seven squares of the row -/

/-- Square 1, `κ⁻¹` at `Ew`: `Cell.assocInvNatR` backwards. -/
def xcLS1_tz_rb_c₁ :
    Cell ((xcLS1_tZAIn₀ y₁ y₂ Zn).comp (Word.whiskerL oP Ew))
      ((Word.whiskerL oy₁ (Word.whiskerL oy₂ Ew)).comp (Word.assocInv oy₁ oy₂ (Z.tensor ((oW).tensor T)))) :=
  .symm (.assocInvNatR oy₁ oy₂ Ew)

theorem xcLS1_tz_rb_c₁_eval : (slotKappaInv y₁ y₂ Ew.eval).symm = (xcLS1_tz_rb_c₁ y₁ y₂ W Z T Zn Ew).eval := rfl

/-- Square 2 without its unit constraint: the pentagon `pentRev` backwards and the associator of `⊙`. -/
def xcLS1_tz_rb_c₂ :
    Cell ((Word.assocInv oy₁ oy₂ (Z.tensor ((oW).tensor T))).comp (Word.assocInv oP Z ((oW).tensor T)))
      (((Word.whiskerL oy₁ (Word.assocInv oy₂ Z ((oW).tensor T))).comp (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T))).comp
        (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) ((oW).tensor T))) :=
  .trans (.symm (pentRevCell oy₁ oy₂ Z ((oW).tensor T)))
    (.symm (.compAssoc (Word.whiskerL oy₁ (Word.assocInv oy₂ Z ((oW).tensor T))) (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T))
      (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) ((oW).tensor T))))

theorem xcLS1_tz_rb_c₂_eval :
    (pentRev y₁ y₂ Z.eval (W ⊗ T.eval)).symm ≪≫ (α_ _ _ _).symm = (xcLS1_tz_rb_c₂ y₁ y₂ W Z T).eval := rfl

/-- Square 3 with the unit constraint of square 2: `Cell.assocInvNatL` at `a•_{y₁,y₂,Z}`. -/
def xcLS1_tz_rb_c₃ :
    Cell ((Word.whiskerR (Word.assocInv oy₁ oy₂ Z) ((oW).tensor T)).comp (Word.assocInv ((oP).tensor Z) oW T))
      ((Word.assocInv ((oy₁).tensor ((oy₂).tensor Z)) oW T).comp (Word.whiskerR (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) oW) T)) :=
  .assocInvNatL (Word.assocInv oy₁ oy₂ Z) oW T

theorem xcLS1_tz_rb_c₃_eval :
    whiskerRightIso (tensorIsoR (assocInv y₁ y₂ Z.eval) ((tensorFun B).mapId (W, T.eval)).symm) (assocInv _ _ _) ≪≫
        assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval) =
      (xcLS1_tz_rb_c₃ y₁ y₂ W Z T).eval := rfl

/-- Squares 2 and 3 of the row, `r₂` and `(a•)_{(a•,U_W,U_T)}`: the unit constraint `tensorIdRight` of `r₂` crosses the `compNat`
into the next square (`compNat_conj_last`, `compNat_conj_middle`). -/
theorem xcLS1_tz_rb_sq₂₃ :
    compNat (compNat (slotKappaInv y₁ y₂ Ew.eval).symm (xcLS1_tz_r₂ W (Z := Z) (T := T) y₁ y₂))
        (assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval)) =
      compNat (compNat (slotKappaInv y₁ y₂ Ew.eval).symm ((pentRev y₁ y₂ Z.eval (W ⊗ T.eval)).symm ≪≫ (α_ _ _ _).symm))
        (whiskerRightIso (tensorIsoR (assocInv y₁ y₂ Z.eval) ((tensorFun B).mapId (W, T.eval)).symm) (assocInv _ _ _) ≪≫
          assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval)) := by
  have h : xcLS1_tz_r₂ W (Z := Z) (T := T) y₁ y₂ =
      ((pentRev y₁ y₂ Z.eval (W ⊗ T.eval)).symm ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (tensorIsoR (assocInv y₁ y₂ Z.eval) ((tensorFun B).mapId (W, T.eval)).symm) := by
    rw [Iso.trans_assoc]; rfl
  rw [h]
  exact (congrArg (fun n => compNat n (assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval)))
    (compNat_conj_last (slotKappaInv y₁ y₂ Ew.eval).symm _ _)).trans (compNat_conj_middle _ _ _)

/-- Square 4, `whiskerNatRight (braidNat a• U_W) U_T`: the tensorators of `− ⊗ U_T` around `Cell.braidNatL`. -/
def xcLS1_tz_rb_c₄ :
    Cell ((Word.whiskerR (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) oW) T).comp (Word.whiskerR (Word.braid ((oP).tensor Z) oW) T))
      ((Word.whiskerR (Word.braid ((oy₁).tensor ((oy₂).tensor Z)) oW) T).comp
        (Word.whiskerR (Word.whiskerL oW (Word.assocInv oy₁ oy₂ Z)) T)) :=
  .trans (.whiskerRComp (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) oW) (Word.braid ((oP).tensor Z) oW) T)
    (.trans (.whiskerR (.braidNatL (Word.assocInv oy₁ oy₂ Z) rfl oW) T)
      (.symm (.whiskerRComp (Word.braid ((oy₁).tensor ((oy₂).tensor Z)) oW) (Word.whiskerL oW (Word.assocInv oy₁ oy₂ Z)) T)))

theorem xcLS1_tz_rb_c₄_eval :
    whiskerNatRight (braidNat (assocInv y₁ y₂ Z.eval) (𝟙 W)) (𝟙 T.eval) = (xcLS1_tz_rb_c₄ y₁ y₂ W Z T).eval := by
  rw [whiskerNatRight_id_eq']; rfl

/-- Square 5, `assocNat U_W a• U_T`: `Cell.assocNatM`. -/
def xcLS1_tz_rb_c₅ :
    Cell ((Word.whiskerR (Word.whiskerL oW (Word.assocInv oy₁ oy₂ Z)) T).comp (Word.assoc oW ((oP).tensor Z) T))
      ((Word.assoc oW ((oy₁).tensor ((oy₂).tensor Z)) T).comp (Word.whiskerL oW (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) T))) :=
  .assocNatM oW (Word.assocInv oy₁ oy₂ Z) T

theorem xcLS1_tz_rb_c₅_eval :
    assocNat (𝟙 W) (assocInv y₁ y₂ Z.eval) (𝟙 T.eval) = (xcLS1_tz_rb_c₅ y₁ y₂ W Z T).eval := rfl

/-- `(a• ⊗ U_T) ⬝ a_{(y₁y₂),Z,T}` as a word. -/
abbrev xcLS1_tz_rb_AW : Word (((oy₁).tensor ((oy₂).tensor Z)).tensor T) ((oP).tensor (Z.tensor T)) :=
  (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) T).comp (Word.assoc oP Z T)

/-- The formal cell of `xcLS1_tz_A₆a`: `Φ ⬝ Φ•` inserted by the counit cell, `pentRevCell`, `Cell.assocCounit`. -/
def xcLS1_tz_rb_A₆aCell :
    Cell (xcLS1_tz_rb_AW y₁ y₂ Z T) ((xcLS1_tz_rb_nestW y₁ y₂ Z T).comp (Word.assocInv oy₁ oy₂ (Z.tensor T))) :=
  .trans (.symm (.idComp (xcLS1_tz_rb_AW y₁ y₂ Z T)))
    (.trans (.compR (.symm (xcLS1_tz_rb_counitCell y₁ y₂ Z T)) (xcLS1_tz_rb_AW y₁ y₂ Z T))
      (.trans (.compAssoc (xcLS1_tz_rb_nestW y₁ y₂ Z T) (xcLS1_tz_rb_nestInvW y₁ y₂ Z T) (xcLS1_tz_rb_AW y₁ y₂ Z T))
        (.compL (xcLS1_tz_rb_nestW y₁ y₂ Z T)
          (.trans (.symm (.compAssoc (xcLS1_tz_rb_nestInvW y₁ y₂ Z T) (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) T)
              (Word.assoc oP Z T)))
            (.trans (.compR (.trans (.compAssoc (Word.whiskerL oy₁ (Word.assocInv oy₂ Z T)) (Word.assocInv oy₁ ((oy₂).tensor Z) T)
                  (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) T)) (pentRevCell oy₁ oy₂ Z T)) (Word.assoc oP Z T))
              (.trans (.compAssoc (Word.assocInv oy₁ oy₂ (Z.tensor T)) (Word.assocInv oP Z T) (Word.assoc oP Z T))
                (.trans (.compL (Word.assocInv oy₁ oy₂ (Z.tensor T)) (.assocCounit oP Z T))
                  (.compId (Word.assocInv oy₁ oy₂ (Z.tensor T))))))))))

theorem xcLS1_tz_rb_A₆aCell_eval : xcLS1_tz_A₆a (Z := Z) (T := T) y₁ y₂ = (xcLS1_tz_rb_A₆aCell y₁ y₂ Z T).eval := by
  unfold xcLS1_tz_A₆a
  rw [xcLS1_tz_rb_counitCell_eval]
  rfl

/-- Square 6, `whiskerNatLeft U_W A₆a`: the tensorators of `U_W ⊗ −` around the cell of `A₆a`. -/
def xcLS1_tz_rb_c₆ :
    Cell ((Word.whiskerL oW (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) T)).comp (Word.whiskerL oW (Word.assoc oP Z T)))
      ((Word.whiskerL oW (xcLS1_tz_rb_nestW y₁ y₂ Z T)).comp (Word.whiskerL oW (Word.assocInv oy₁ oy₂ (Z.tensor T)))) :=
  .trans (.whiskerLComp oW (Word.whiskerR (Word.assocInv oy₁ oy₂ Z) T) (Word.assoc oP Z T))
    (.trans (.whiskerL oW (xcLS1_tz_rb_A₆aCell y₁ y₂ Z T))
      (.symm (.whiskerLComp oW (xcLS1_tz_rb_nestW y₁ y₂ Z T) (Word.assocInv oy₁ oy₂ (Z.tensor T)))))

theorem xcLS1_tz_rb_c₆_eval :
    whiskerNatLeft (𝟙 W) (xcLS1_tz_A₆a (Z := Z) (T := T) y₁ y₂) = (xcLS1_tz_rb_c₆ y₁ y₂ W Z T).eval := by
  rw [whiskerNatLeft_id_eq, xcLS1_tz_rb_A₆aCell_eval]; rfl

/-- Square 7, `whiskerNatLeft U_W κ⁻¹` at `E'w`: the tensorators of `U_W ⊗ −` around `Cell.assocInvNatR` backwards. -/
def xcLS1_tz_rb_c₇ :
    Cell ((Word.whiskerL oW (Word.assocInv oy₁ oy₂ (Z.tensor T))).comp (Word.whiskerL oW (Word.whiskerL oP E'w)))
      ((Word.whiskerL oW (Word.whiskerL oy₁ (Word.whiskerL oy₂ E'w))).comp (xcLS1_tZAIn₁ y₁ y₂ W Zn')) :=
  .trans (.whiskerLComp oW (Word.assocInv oy₁ oy₂ (Z.tensor T)) (Word.whiskerL oP E'w))
    (.trans (.whiskerL oW (.symm (.assocInvNatR oy₁ oy₂ E'w)))
      (.symm (.whiskerLComp oW (Word.whiskerL oy₁ (Word.whiskerL oy₂ E'w)) (Word.assocInv oy₁ oy₂ Zn'))))

theorem xcLS1_tz_rb_c₇_eval :
    whiskerNatLeft (𝟙 W) (slotKappaInv y₁ y₂ E'w.eval).symm = (xcLS1_tz_rb_c₇ y₁ y₂ W Z T Zn' E'w).eval := by
  rw [whiskerNatLeft_id_eq]; rfl

/-! ### The conversions of the vertical edges and the row -/

/-- Letters 1–4 of `tplσ` (left-nested, as G4 nests them). -/
abbrev xcLS1_tz_rb_S₁₄ : Word ((oP).tensor Zn) (((oW).tensor ((oP).tensor Z)).tensor T) :=
  (((Word.whiskerL oP Ew).comp (Word.assocInv oP Z ((oW).tensor T))).comp (Word.assocInv ((oP).tensor Z) oW T)).comp
    (Word.whiskerR (Word.braid ((oP).tensor Z) oW) T)

/-- Letters 1–4 of `cross`, letters 1–2 bracketed as the row has them (`y₁ ◁ (y₂ ◁ Ew)`, then `(y₁ ◁ a•) ⬝ a•`). -/
abbrev xcLS1_tz_rb_T₁₄ : Word ((oy₁).tensor ((oy₂).tensor Zn)) (((oW).tensor ((oy₁).tensor ((oy₂).tensor Z))).tensor T) :=
  (((Word.whiskerL oy₁ (Word.whiskerL oy₂ Ew)).comp
    ((Word.whiskerL oy₁ (Word.assocInv oy₂ Z ((oW).tensor T))).comp (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T)))).comp
      (Word.assocInv ((oy₁).tensor ((oy₂).tensor Z)) oW T)).comp (Word.whiskerR (Word.braid ((oy₁).tensor ((oy₂).tensor Z)) oW) T)

/-- The conversion `xcLS1_tz_cS` as a cell: the tensorator of `U_W ⊗ −` at letters 6–7, under letters 1–5. -/
def xcLS1_tz_rb_cS :
    Cell (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w)
      ((xcLS1_tz_rb_S₁₄ y₁ y₂ W Z T Zn Ew).comp ((Word.assoc oW ((oP).tensor Z) T).comp
        ((Word.whiskerL oW (Word.assoc oP Z T)).comp (Word.whiskerL oW (Word.whiskerL oP E'w))))) :=
  .compL (xcLS1_tz_rb_S₁₄ y₁ y₂ W Z T Zn Ew) (.compL (Word.assoc oW ((oP).tensor Z) T)
    (.symm (.whiskerLComp oW (Word.assoc oP Z T) (Word.whiskerL oP E'w))))

theorem xcLS1_tz_rb_cS_eval : xcLS1_tz_cS y₁ y₂ W Z T Zn Zn' Ew E'w = (xcLS1_tz_rb_cS y₁ y₂ W Z T Zn Zn' Ew E'w).eval := rfl

/-- Letters 1–2 of `cross` in G4's bracketing `y₁ ◁ ((y₂ ◁ Ew) ⬝ a•)` from the row's: `xcLS1_tz_top₁` as a cell. -/
def xcLS1_tz_rb_top :
    Cell ((Word.whiskerL oy₁ (Word.whiskerL oy₂ Ew)).comp
        ((Word.whiskerL oy₁ (Word.assocInv oy₂ Z ((oW).tensor T))).comp (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T))))
      ((Word.whiskerL oy₁ ((Word.whiskerL oy₂ Ew).comp (Word.assocInv oy₂ Z ((oW).tensor T)))).comp
        (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T))) :=
  .trans (.symm (.compAssoc (Word.whiskerL oy₁ (Word.whiskerL oy₂ Ew)) (Word.whiskerL oy₁ (Word.assocInv oy₂ Z ((oW).tensor T)))
      (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T))))
    (.compR (.whiskerLComp oy₁ (Word.whiskerL oy₂ Ew) (Word.assocInv oy₂ Z ((oW).tensor T)))
      (Word.assocInv oy₁ ((oy₂).tensor Z) ((oW).tensor T)))

/-- The conversion `xcLS1_tz_cT` as a cell: `top` under letters 3–7, then the tensorators of `U_W ⊗ −` and `U_{y₁} ⊗ −` at letters 6–7. -/
def xcLS1_tz_rb_cT :
    Cell ((xcLS1_tz_rb_T₁₄ y₁ y₂ W Z T Zn Ew).comp ((Word.assoc oW ((oy₁).tensor ((oy₂).tensor Z)) T).comp
        ((Word.whiskerL oW (xcLS1_tz_rb_nestW y₁ y₂ Z T)).comp (Word.whiskerL oW (Word.whiskerL oy₁ (Word.whiskerL oy₂ E'w))))))
      (xcLS1_tZcross y₁ y₂ W Z T Zn Zn' Ew E'w) :=
  .trans (.compR (.compR (.compR (xcLS1_tz_rb_top y₁ y₂ W Z T Zn Ew) (Word.assocInv ((oy₁).tensor ((oy₂).tensor Z)) oW T))
        (Word.whiskerR (Word.braid ((oy₁).tensor ((oy₂).tensor Z)) oW) T))
      ((Word.assoc oW ((oy₁).tensor ((oy₂).tensor Z)) T).comp
        ((Word.whiskerL oW (xcLS1_tz_rb_nestW y₁ y₂ Z T)).comp (Word.whiskerL oW (Word.whiskerL oy₁ (Word.whiskerL oy₂ E'w))))))
    (.compL _ (.compL (Word.assoc oW ((oy₁).tensor ((oy₂).tensor Z)) T)
      (.trans (.whiskerLComp oW (xcLS1_tz_rb_nestW y₁ y₂ Z T) (Word.whiskerL oy₁ (Word.whiskerL oy₂ E'w)))
        (.whiskerL oW (.trans (.compAssoc (Word.assoc oy₁ ((oy₂).tensor Z) T) (Word.whiskerL oy₁ (Word.assoc oy₂ Z T))
            (Word.whiskerL oy₁ (Word.whiskerL oy₂ E'w)))
          (.compL (Word.assoc oy₁ ((oy₂).tensor Z) T) (.whiskerLComp oy₁ (Word.assoc oy₂ Z T) (Word.whiskerL oy₂ E'w))))))))

theorem xcLS1_tz_rb_cT_eval : xcLS1_tz_cT y₁ y₂ W Z T Zn Zn' Ew E'w = (xcLS1_tz_rb_cT y₁ y₂ W Z T Zn Zn' Ew E'w).eval := rfl

/-- The row as a formal cell: the seven squares pasted by `xcLS1_tz_rb_cN` in the brick's bracketing. -/
def xcLS1_tz_rb_row :=
  xcLS1_tz_rb_cN (xcLS1_tz_rb_cN (xcLS1_tz_rb_cN (xcLS1_tz_rb_cN (xcLS1_tz_rb_c₁ y₁ y₂ W Z T Zn Ew) (xcLS1_tz_rb_c₂ y₁ y₂ W Z T))
      (xcLS1_tz_rb_c₃ y₁ y₂ W Z T)) (xcLS1_tz_rb_c₄ y₁ y₂ W Z T))
    (xcLS1_tz_rb_cN (xcLS1_tz_rb_c₅ y₁ y₂ W Z T)
      (xcLS1_tz_rb_cN (xcLS1_tz_rb_c₆ y₁ y₂ W Z T) (xcLS1_tz_rb_c₇ y₁ y₂ W Z T Zn' E'w)))

/-- The row `xcLS1_tz_rowB` is the 2-cell of its formal cell. -/
theorem xcLS1_tz_rb_row_eval :
    xcLS1_tz_rowB y₁ y₂ W Z T Zn Zn' Ew E'w = (xcLS1_tz_rb_row y₁ y₂ W Z T Zn Zn' Ew E'w).eval := by
  unfold xcLS1_tz_rowB
  rw [xcLS1_tz_rb_sq₂₃, xcLS1_tz_rb_c₁_eval]
  erw [xcLS1_tz_rb_c₂_eval, xcLS1_tz_rb_c₃_eval, xcLS1_tz_rb_c₄_eval, xcLS1_tz_rb_c₅_eval, xcLS1_tz_rb_c₆_eval, xcLS1_tz_rb_c₇_eval]
  rfl

/-- **The bookkeeping row as one formal cell** `Cell (AIn₀ ⬝ tplσ) (cross ⬝ AIn₁)`: `cS` under `AIn₀`, the row, `cT` over `AIn₁`. -/
def xcLS1_tz_rb_cell :
    Cell (Word.comp (xcLS1_tZAIn₀ y₁ y₂ Zn) (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w))
      (Word.comp (xcLS1_tZcross y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tZAIn₁ y₁ y₂ W Zn')) :=
  .trans (.compL (xcLS1_tZAIn₀ y₁ y₂ Zn) (xcLS1_tz_rb_cS y₁ y₂ W Z T Zn Zn' Ew E'w))
    (.trans (xcLS1_tz_rb_row y₁ y₂ W Z T Zn Zn' Ew E'w)
      (.compR (xcLS1_tz_rb_cT y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tZAIn₁ y₁ y₂ W Zn')))

/-- The converted row `xcLS1_tz_rowBc` is the 2-cell of the formal cell `xcLS1_tz_rb_cell`. -/
theorem xcLS1_tz_rb_rowBc_eval :
    xcLS1_tz_rowBc y₁ y₂ W Z T Zn Zn' Ew E'w = (xcLS1_tz_rb_cell y₁ y₂ W Z T Zn Zn' Ew E'w).eval := by
  unfold xcLS1_tz_rowBc
  rw [xcLS1_tz_rb_row_eval, xcLS1_tz_rb_cS_eval, xcLS1_tz_rb_cT_eval]
  rfl

end RowB

end

end TwoDualizableData

end Cattrace
