import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ10
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TopSinkPassNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-! # `XiCoreL_S1Transport.ShapeZ11`: the Z shape, piece A — the conversion calculus of the assembly and the `cross' ⇒ tplE` bookkeeping

G3 (2026-10-30). Prefix `xcLS1_tz_`. No `sorry`. The brick in normal form (`ShapeZ10.xcLS1_tz_brick₀`) and the statement's right-hand side,
inverted, are both a `squarePaste` of the bookkeeping row over the `𝕋`/`𝔼` block between conversions of the edges; this module holds the
two generic identities that move the conversions (`xcLS1_tz_asm_generic` for the outer shape, `xcLS1_tz_M_generic` for the block), the
`𝕋`/`𝔼` block of the brick in the statement's bracketing (`xcLS1_tz_K_eq`), and the one piece of bookkeeping the statement carries that
the brick does not: `rebr tplE cross'` is the brick's `ρ_ E`, `λ_ E'` and the tensorator of `W ◁ −` (`xcLS1_tz_tplE_rebr`, a formal `Cell`
through `rebr_eq_cell`: the bookkeeping node). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Generic
variable {X X' X'' Y Y' Y'' : B}

omit [SymmetricMonoidalBicategory B] in
/-- `ShapeZ7.xcLS1_tz_wr_wl_swap` with a continuation. -/
theorem xcLS1_tz_wr_wl_swap_assoc {P S R : B} {t t' : P ⟶ S} {y y' : S ⟶ R} (τ : t ≅ t') (e : y ≅ y') {Ω : P ⟶ R}
    (k : t' ≫ y' ≅ Ω) :
    whiskerRightIso τ y ≪≫ whiskerLeftIso t' e ≪≫ k = whiskerLeftIso t e ≪≫ whiskerRightIso τ y' ≪≫ k := by
  rw [← Iso.trans_assoc, xcLS1_tz_wr_wl_swap, Iso.trans_assoc]

/-- **The outer shape of the assembly.** The brick's normal form (the row `A` over the block `K`, framed by the identity and `e⁻¹`,
between the front conversions `c₁ c₂` of the bottom edge and the back conversions `cT₁ cT₂` of the top edge) is the pasting of the row
converted to the statement's words (`cS` on the middle edge, `cT₁ ≪≫ cT₂` on the top) over the block with the front conversions and `cS⁻¹`
absorbed, followed by `e` (`squarePaste_conj_w`, `squarePaste_conj_mid`, `squarePaste_whiskerLeft_mid`, two whisker exchanges; `squarePaste_conj_w` is stated for a monoidal bicategory, hence the instance). -/
theorem xcLS1_tz_asm_generic {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {w wm w₁ : X ⟶ Y} {w₀' w' : X' ⟶ Y'}
    {w₀'' wm'' w'' : X'' ⟶ Y''} {y : Y ⟶ Y''}
    (A : a ≫ w' ≅ w ≫ a') (K : b ≫ w'' ≅ w' ≫ b') (cS : w₀' ≅ w') (cT₁ : w ≅ wm) (cT₂ : wm ≅ w₁) (c₁ : w₀'' ≅ wm'')
    (c₂ : wm'' ≅ w'') (e : a' ≫ b' ≅ y) :
    whiskerLeftIso (a ≫ b) c₁ ≪≫ whiskerLeftIso (a ≫ b) c₂ ≪≫ xcLS1_tz_fr (Iso.refl (a ≫ b)) (squarePaste A K) e.symm ≪≫
        whiskerRightIso cT₁ y ≪≫ whiskerRightIso cT₂ y =
      squarePaste (whiskerLeftIso a cS ≪≫ A ≪≫ whiskerRightIso (cT₁ ≪≫ cT₂) a')
          (whiskerLeftIso b (c₁ ≪≫ c₂) ≪≫ K ≪≫ whiskerRightIso cS.symm b') ≪≫ whiskerLeftIso w₁ e := by
  rw [← Iso.trans_assoc (whiskerLeftIso a cS) A, squarePaste_conj_w, ← Iso.trans_assoc (whiskerLeftIso b (c₁ ≪≫ c₂)) K,
    squarePaste_conj_mid, squarePaste_whiskerLeft_mid]
  simp only [xcLS1_tz_fr, xcLS1_tz_wr_refl, Iso.refl_trans, Iso.symm_symm_eq, whiskerLeftIso_trans', whiskerRightIso_trans',
    Iso.trans_assoc]
  rw [xcLS1_tz_wr_wl_swap cT₂ e, xcLS1_tz_wr_wl_swap_assoc cT₁ e]

/-- **The block of the assembly.** The statement's block (the `rebr` `r` of the bottom edge, the sink form `s⁻¹`, the pasting of the split
`𝕋` and `𝔼`, the sink form `d` under `W`) is the brick's block (`s⁻¹`, the pasting of the rows, `d`) between `r ≪≫ cE` and `cσ`: the
conversions `cI` of the middle edge cancel (`squarePaste_conj_mid`), `cσ` leaves (`squarePaste_conj_w`), `cE` enters
(`squarePaste_whiskerLeft_mid`), two whisker exchanges. -/
theorem xcLS1_tz_M_generic {a : X ⟶ X'} {b₂ : X' ⟶ X''} {b : X ⟶ X''} {a' : Y ⟶ Y'} {b₂' : Y' ⟶ Y''} {y : Y ⟶ Y''}
    {w w₁ : X ⟶ Y} {w₀' w' : X' ⟶ Y'} {x w₀'' w'' : X'' ⟶ Y''}
    (𝕋 : a ≫ w' ≅ w ≫ a') (𝔼 : b₂ ≫ w'' ≅ w' ≫ b₂') (cI : w₀' ≅ w') (cσ : w ≅ w₁) (cE : w₀'' ≅ w'')
    (s : a ≫ b₂ ≅ b) (d : a' ≫ b₂' ≅ y) (r : x ≅ w₀'') :
    whiskerLeftIso b r ≪≫ whiskerRightIso s.symm w₀'' ≪≫
        squarePaste (whiskerLeftIso a cI ≪≫ 𝕋 ≪≫ whiskerRightIso cσ a')
          (whiskerLeftIso b₂ cE ≪≫ 𝔼 ≪≫ whiskerRightIso cI.symm b₂') ≪≫
        whiskerLeftIso w₁ d =
      whiskerLeftIso b (r ≪≫ cE) ≪≫ (whiskerRightIso s.symm w'' ≪≫ squarePaste 𝕋 𝔼 ≪≫ whiskerLeftIso w d) ≪≫
        whiskerRightIso cσ y := by
  rw [← Iso.trans_assoc (whiskerLeftIso b₂ cE) 𝔼, squarePaste_conj_mid, squarePaste_conj_w, squarePaste_whiskerLeft_mid]
  simp only [whiskerLeftIso_trans', Iso.trans_assoc]
  rw [xcLS1_tz_wr_wl_swap_assoc s.symm cE, xcLS1_tz_wr_wl_swap cσ d]

end Generic

section Block
variable (W : B) {Z T Zn Zn' : Obj B} (E : Zn.eval ⟶ Z.eval ⊗ (W ⊗ T.eval)) (E' : Z.eval ⊗ T.eval ⟶ Zn'.eval)
  {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval} {en' : Zn'.eval ⟶ Zn'.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- The brick's `𝕋`/`𝔼` block `ShapeZ10.xcLS1_tz_K` in the statement's bracketing: the sink form, the pasting of the two rows, the sink form
under `W` (`xcLS1_tSinkD1`, which is `tensorLeftComp ≪≫ tlIso` by definition). -/
theorem xcLS1_tz_K_eq :
    xcLS1_tz_K W E E' F ιZ ιT ιn ιn' =
      whiskerRightIso (xcLS1_tSinkBr F en ιn).symm _ ≪≫
        squarePaste (xcLS1_tz_𝕋₇ W E E' F ιZ ιT ιn ιn') (xcLS1_tz_𝔼₇ W E E' ιZ ιT ιn ιn') ≪≫
        whiskerLeftIso _ (xcLS1_tSinkD1 W F en' ιn') := by
  simp only [xcLS1_tz_K, xcLS1_tz_fr_refl]
  rfl

end Block

section Bookkeeping
variable (W : B) {Z T Zn Zn' : Obj B} (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')

/-- The formal bookkeeping cell `cross' ⇒ tplE` mirroring the brick's conversions of its bottom edge: at letter 7 `λ_ E'` and the
tensorator of `W ◁ −` (`idComp`, `whiskerLComp`), at letter 1 `ρ_ E` (`compId`), then the tensorator back into the template's `W ◁ (𝟙 ⬝ E')`. -/
def xcLS1_tz_tplECell : Cell (xcLS1_tZcross' W Z T Zn Zn' Ew E'w) (xcLS1_tZtplE W Z T Zn Zn' Ew E'w) :=
  Cell.trans
    (Cell.compL (Word.comp (Word.comp Ew (Word.assocInv Z (Obj.atom W) T)) (Word.whiskerR (Word.braid Z (Obj.atom W)) T))
      (Cell.compL (Word.assoc (Obj.atom W) Z T)
        (Cell.trans (Cell.whiskerL (Obj.atom W) (Cell.symm (Cell.idComp E'w)))
          (Cell.symm (Cell.whiskerLComp (Obj.atom W) (Word.id (Z.tensor T)) E'w)))))
    (Cell.trans
      (Cell.compR (Cell.compR (Cell.compR (Cell.symm (Cell.compId Ew)) (Word.assocInv Z (Obj.atom W) T))
          (Word.whiskerR (Word.braid Z (Obj.atom W)) T))
        (Word.comp (Word.assoc (Obj.atom W) Z T)
          (Word.comp (Word.whiskerL (Obj.atom W) (Word.id (Z.tensor T))) (Word.whiskerL (Obj.atom W) E'w))))
      (Cell.compL (Word.comp (Word.comp (Word.comp Ew (Word.id (Z.tensor ((Obj.atom W).tensor T)))) (Word.assocInv Z (Obj.atom W) T))
          (Word.whiskerR (Word.braid Z (Obj.atom W)) T))
        (Cell.compL (Word.assoc (Obj.atom W) Z T) (Cell.whiskerLComp (Obj.atom W) (Word.id (Z.tensor T)) E'w))))

/-- **The statement's `rebr tplE cross'` is the brick's conversion of its bottom edge**: inverted and followed by the `𝔼`-split's
conversion `tplE ≅ tplE''` (the tensorator of `W ◁ −` at letter 7), it is `c₁ ≪≫ c₂` (`rebr_eq_cell` on `xcLS1_tz_tplECell`: the
bookkeeping node, through `Cell.eval_unique`). -/
theorem xcLS1_tz_tplE_rebr :
    (rebr (xcLS1_tZtplE W Z T Zn Zn' Ew E'w) (xcLS1_tZcross' W Z T Zn Zn' Ew E'w) (xcLS1_tZ_brE W Z T Zn Zn' Ew E'w)).symm ≪≫
        whiskerLeftIso (xcLS1_tz_vE (Ew := Ew)) (whiskerLeftIso (assoc W Z.eval T.eval)
          (tensorLeftComp W (𝟙 (Z.eval ⊗ T.eval)) E'w.eval).symm) =
      xcLS1_tz_c₁ W Ew.eval E'w.eval ≪≫ xcLS1_tz_c₂ W Ew.eval E'w.eval := by
  rw [rebr_symm, rebr_eq_cell (xcLS1_tz_tplECell W Ew E'w)]
  show (xcLS1_tz_c₁ W Ew.eval E'w.eval ≪≫ xcLS1_tz_c₂ W Ew.eval E'w.eval ≪≫
      (whiskerLeftIso (xcLS1_tz_vE (Ew := Ew)) (whiskerLeftIso (assoc W Z.eval T.eval)
        (tensorLeftComp W (𝟙 (Z.eval ⊗ T.eval)) E'w.eval).symm)).symm) ≪≫
      whiskerLeftIso (xcLS1_tz_vE (Ew := Ew)) (whiskerLeftIso (assoc W Z.eval T.eval)
        (tensorLeftComp W (𝟙 (Z.eval ⊗ T.eval)) E'w.eval).symm) = _
  erw [Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rfl

end Bookkeeping

section Inversion
variable {P P' P'' Q Q' R : B}

omit [SymmetricMonoidalBicategory B] in
/-- **The statement's right-hand side, inverted**, is a `squarePaste` of the `rebr` row over the block, followed by the tensorator:
generic in the pieces (`tlc` the tensorator, `rb` the row's `rebr`, `sd`, `sb` the sink forms, `sq` the `𝕋`/`𝔼` pasting, `rE` the
bottom edge's `rebr`), so that no rewriting touches the statement's heterogeneous `Obj.eval` terms. -/
theorem xcLS1_tz_rhs_generic {u : P ⟶ Q} {v₁ : Q ⟶ Q'} {v₂ p : Q' ⟶ R} {v : Q ⟶ R} {a : P ⟶ P'} {m : P' ⟶ Q'} {b q : P' ⟶ P''}
    {n n' : P'' ⟶ R} (tlc : v₁ ≫ v₂ ≅ v) (rb : u ≫ v₁ ≅ a ≫ m) (sd : p ≅ v₂) (sq : q ≫ n ≅ m ≫ p) (sb : q ≅ b) (rE : n ≅ n') :
    (whiskerLeftIso u tlc.symm ≪≫ (α_ u v₁ v₂).symm ≪≫ whiskerRightIso rb v₂ ≪≫ α_ a m v₂ ≪≫
        whiskerLeftIso a (whiskerLeftIso m sd.symm ≪≫ sq.symm ≪≫ whiskerRightIso sb n ≪≫ whiskerLeftIso b rE) ≪≫
        (α_ a b n').symm).symm =
      squarePaste rb.symm (whiskerLeftIso b rE.symm ≪≫ whiskerRightIso sb.symm n ≪≫ sq ≪≫ whiskerLeftIso m sd) ≪≫
        whiskerLeftIso u tlc := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]

end Inversion

section M
variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')
variable {y₁ y₂} (F : y₁ ⊗ y₂ ⟶ unitObj B) {Z T Zn Zn'} {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval}
  {en' : Zn'.eval ⟶ Zn'.eval} (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- **The statement's block is the brick's block.** The statement's `rebr tplE cross'` (inverted), the sink form at `Zn`, the pasting of
its `𝕋` and `𝔼` and the sink form under `W` equal the brick's front conversions `c₁ c₂`, its block `K` and the conversion `cS⁻¹` of
`tplσ` (the splits of `𝕋`, `𝔼`, `xcLS1_tz_M_generic`, `xcLS1_tz_tplE_rebr`). -/
theorem xcLS1_tz_M_eq :
    whiskerLeftIso ((F ⊗ₘ 𝟙 Zn.eval) ≫ lunit Zn.eval)
        (rebr (xcLS1_tZtplE W Z T Zn Zn' Ew E'w) (xcLS1_tZcross' W Z T Zn Zn' Ew E'w) (xcLS1_tZ_brE W Z T Zn Zn' Ew E'w)).symm ≪≫
      whiskerRightIso (xcLS1_tSinkBr F en ιn).symm _ ≪≫
      squarePaste
        (xcLS1_tZ𝕋 W Ew E'w F eZ eT en en' (unitSwapIso ιn (xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)) Ew.eval)
          (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'w.eval))
        (xcLS1_tZ𝔼 W Ew E'w eZ eT en en' (unitSwapIso ιn (xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)) Ew.eval)
          (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'w.eval)) ≪≫
      whiskerLeftIso _ (xcLS1_tSinkD1 W F en' ιn') =
    whiskerLeftIso ((F ⊗ₘ 𝟙 Zn.eval) ≫ lunit Zn.eval) (xcLS1_tz_c₁ W Ew.eval E'w.eval ≪≫ xcLS1_tz_c₂ W Ew.eval E'w.eval) ≪≫
      xcLS1_tz_K W Ew.eval E'w.eval F ιZ ιT ιn ιn' ≪≫
      whiskerRightIso (xcLS1_tz_cS y₁ y₂ W Z T Zn Zn' Ew E'w).symm (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 Zn'.eval) ≫ lunit Zn'.eval)) := by
  rw [xcLS1_tz_𝕋_split, xcLS1_tz_𝔼_split, xcLS1_tz_K_eq W Ew.eval E'w.eval F ιZ ιT ιn ιn']
  refine (xcLS1_tz_M_generic _ _ _ _ _ _ _ _).trans ?_
  erw [xcLS1_tz_tplE_rebr]
  rfl

end M
