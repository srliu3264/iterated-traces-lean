import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnACasts
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBOpens2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBOpens1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSlotPassSix
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafNest
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot.StageB1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The last two slot-pass squares of `rcL_conjG1sB`: `rcL_conjG1sBSq_12`, `rcL_conjG1sBSq_13` (G1 hand CL for RESIDUES, SCOPE_CONJ.md §5)

The conjugated slot `Zt = braid d.dual A ≫ pentLZ0 d ≫ braid A d.dual` on the rest `R = d.dual ⊗ (d.dual ⊗ A)`, opened into its six
events `e₁ … e₆` (`rcL_conjG1sBOp6`, a cast), is passed by the source `d.coev` inserted below (`Sq_12`, nest `[A]`) and by the box `M`
(`Sq_13`, nest `[A, d.dual, A]`). Each square is a left-whisker tower (`xlc_wl_sq6R`, three resp. four times) over an inner square,
window-relative in the tail `T`, proved by `Iso.ext` and `CastConj.ext`: both sides are cast-conjugates of one glued word of the six
opened bricks (`rcLsbr_W12`, `rcLsbr_W6`), the seams `eqToHom`s between the bricks' boundaries.

* `Sq_12`: the landed brick `srcBottomPast d.coev (𝟙 A ⊗ₘ slotEv Zt R)` is rewritten EXACTLY into the six opened bricks
  (`srcBottomPast_conj` at the opening, `srcBottomPast_comp` five times); the chains are then read piece by piece (associators and
  tensorators are casts, `▷ T` is pushed through the left whiskers by `rcLsbr_push*`/`rcLsbr_brick*`, the right contexts agree by
  `id_tensorHom_comp`).
* `Sq_13`: the landed brick `tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (slotEv Zt R)))` is a cast-conjugate of the Σ-atom
  `tlWhisk A (tlWhisk d.dual (blockInterchange M (e₁ ≫ … ≫ e₆)))` (`rcLsbr_h13`; the 1-cell equation `rcLsbr_hE` is read off the cast
  `rcL_conjG1sBOp6 d []`), and the generic `rcLsbr_split6` splits that atom into the six atoms (`blockInterchange_comp_right` five times,
  `tlWhisk` distributed through the tensorators). The opened bricks are the same atoms with tensorators around (`tlComp₂₂` unfolded).

The two theorems are stated byte for byte as in RESIDUES' `ConjG1sBSlotPass.lean` (md5 ff1dc3ea); every other name is `rcLsbr_`-prefixed.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
set_option linter.unusedVariables false
noncomputable section

abbrev rcLsbr_R (d : TwoDualizableData A) : B := d.dual ⊗ (d.dual ⊗ A)
/-- the six letters of the opened slot (b4, b, Ex, E8, bp, b5). -/
abbrev rcLsbr_e1 (d : TwoDualizableData A) := crossEv (braid d.dual A) (rcLsbr_R d)
abbrev rcLsbr_e2 (d : TwoDualizableData A) := crossEv (braid A d.dual) (rcLsbr_R d)
abbrev rcLsbr_e3 (d : TwoDualizableData A) := sinkEv d.ev (rcLsbr_R d)
abbrev rcLsbr_e4 (d : TwoDualizableData A) := srcEv d.evDual (rcLsbr_R d)
abbrev rcLsbr_e5 (d : TwoDualizableData A) := crossEv (braid d.dual A) (rcLsbr_R d)
abbrev rcLsbr_e6 (d : TwoDualizableData A) := crossEv (braid A d.dual) (rcLsbr_R d)
/-- the stacking object below `C5`'s insertion. -/
abbrev rcLsbr_X0 (d : TwoDualizableData A) : B := A ⊗ (d.dual ⊗ (A ⊗ rcLsbr_R d))

/-- the opening at nest `[A]`, typed on the explicit tensor. -/
def rcLsbr_pi (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ slotEv (spsZt d) (rcLsbr_R d)) ≅
      (𝟙 A ⊗ₘ rcLsbr_e1 d) ≫ ((𝟙 A ⊗ₘ rcLsbr_e2 d) ≫ ((𝟙 A ⊗ₘ rcLsbr_e3 d) ≫ ((𝟙 A ⊗ₘ rcLsbr_e4 d) ≫ ((𝟙 A ⊗ₘ rcLsbr_e5 d) ≫ (𝟙 A ⊗ₘ rcLsbr_e6 d))))) :=
  rcL_conjG1sBOp6 d [A] (rcLsbr_R d)

set_option maxHeartbeats 1000000 in
theorem rcLsbr_isCast_Op6b (d : TwoDualizableData A) (R : B) : IsCastIso (rcL_conjG1sBOp6 d [A, d.dual, A] R) := by
  unfold rcL_conjG1sBOp6 rcL_nestSplit₆ rcL_nestSplit₄'; kit_closure

/-- `▷ T` pushed through k left whiskers (k = 2..5; k = 1 is the landed `rcL_castConj_whisker_assoc`). -/
theorem rcLsbr_push2 {a m₁ m n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (T : n ⟶ b) :
    CastConj (u₁ ◁ (u₂ ◁ (θ ▷ T))) ((u₁ ◁ (u₂ ◁ θ)) ▷ T) :=
  (rcL_castConj_whisker_assoc u₁ (u₂ ◁ θ) T).trans ((rcL_castConj_whisker_assoc u₂ θ T).whiskerLeft u₁)
theorem rcLsbr_push3 {a m₁ m₂ m n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) (u₃ : m₂ ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (T : n ⟶ b) :
    CastConj (u₁ ◁ (u₂ ◁ (u₃ ◁ (θ ▷ T)))) ((u₁ ◁ (u₂ ◁ (u₃ ◁ θ))) ▷ T) :=
  (rcL_castConj_whisker_assoc u₁ (u₂ ◁ (u₃ ◁ θ)) T).trans ((rcLsbr_push2 u₂ u₃ θ T).whiskerLeft u₁)
theorem rcLsbr_push4 {a m₁ m₂ m₃ m n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) (u₃ : m₂ ⟶ m₃) (u₄ : m₃ ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (T : n ⟶ b) :
    CastConj (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (θ ▷ T))))) ((u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ θ)))) ▷ T) :=
  (rcL_castConj_whisker_assoc u₁ (u₂ ◁ (u₃ ◁ (u₄ ◁ θ))) T).trans ((rcLsbr_push3 u₂ u₃ u₄ θ T).whiskerLeft u₁)
theorem rcLsbr_push5 {a m₁ m₂ m₃ m₄ m n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) (u₃ : m₂ ⟶ m₃) (u₄ : m₃ ⟶ m₄) (u₅ : m₄ ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (T : n ⟶ b) :
    CastConj (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (θ ▷ T)))))) ((u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ θ))))) ▷ T) :=
  (rcL_castConj_whisker_assoc u₁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ θ)))) T).trans ((rcLsbr_push4 u₂ u₃ u₄ u₅ θ T).whiskerLeft u₁)
/-- the inner right whisker regrouped against a nested tail. -/
theorem rcLsbr_rr {X Y Z b : B} {s t : X ⟶ Y} (θ : s ⟶ t) (N : Y ⟶ Z) (T : Z ⟶ b) {N' : Y ⟶ b} (hv : N' = N ≫ T) :
    CastConj (θ ▷ N') ((θ ▷ N) ▷ T) :=
  (rcL_castConj_whiskerRight_whiskerRight θ N T).trans (CastConj.whiskerRight_congr (CastConj.refl θ) hv)

theorem rcLsbr_brick1 {a  m n Z b : B} (u1 : a ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (N : n ⟶ Z) (T : Z ⟶ b) {N' : n ⟶ b} (hv : N' = N ≫ T) :
    CastConj (u1 ◁ (θ ▷ N')) ((u1 ◁ (θ ▷ N)) ▷ T) :=
  (rcL_castConj_whisker_assoc u1 (θ ▷ N) T).trans ((rcLsbr_rr θ N T hv).whiskerLeft u1)

theorem rcLsbr_brick2 {a m1 m n Z b : B} (u1 : a ⟶ m1) (u2 : m1 ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (N : n ⟶ Z) (T : Z ⟶ b) {N' : n ⟶ b} (hv : N' = N ≫ T) :
    CastConj (u1 ◁ u2 ◁ (θ ▷ N')) ((u1 ◁ u2 ◁ (θ ▷ N)) ▷ T) :=
  (rcLsbr_push2 u1 u2 (θ ▷ N) T).trans (((rcLsbr_rr θ N T hv).whiskerLeft u2).whiskerLeft u1)

theorem rcLsbr_brick3 {a m1 m2 m n Z b : B} (u1 : a ⟶ m1) (u2 : m1 ⟶ m2) (u3 : m2 ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (N : n ⟶ Z) (T : Z ⟶ b) {N' : n ⟶ b} (hv : N' = N ≫ T) :
    CastConj (u1 ◁ u2 ◁ u3 ◁ (θ ▷ N')) ((u1 ◁ u2 ◁ u3 ◁ (θ ▷ N)) ▷ T) :=
  (rcLsbr_push3 u1 u2 u3 (θ ▷ N) T).trans ((((rcLsbr_rr θ N T hv).whiskerLeft u3).whiskerLeft u2).whiskerLeft u1)

theorem rcLsbr_brick4 {a m1 m2 m3 m n Z b : B} (u1 : a ⟶ m1) (u2 : m1 ⟶ m2) (u3 : m2 ⟶ m3) (u4 : m3 ⟶ m) {s t : m ⟶ n} (θ : s ⟶ t) (N : n ⟶ Z) (T : Z ⟶ b) {N' : n ⟶ b} (hv : N' = N ≫ T) :
    CastConj (u1 ◁ u2 ◁ u3 ◁ u4 ◁ (θ ▷ N')) ((u1 ◁ u2 ◁ u3 ◁ u4 ◁ (θ ▷ N)) ▷ T) :=
  (rcLsbr_push4 u1 u2 u3 u4 (θ ▷ N) T).trans (((((rcLsbr_rr θ N T hv).whiskerLeft u4).whiskerLeft u3).whiskerLeft u2).whiskerLeft u1)

/-- the Σ-free word of the inner square of `Sq_12`: the six opened bricks in the opened spelling, glued by seams. -/
def rcLsbr_W12 (d : TwoDualizableData A) {W : B} (T : A ⊗ (d.dual ⊗ rcLsbr_X0 d) ⟶ W) :=
    (𝟙 A ⊗ₘ rcLsbr_e1 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e2 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e3 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e4 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e5 d) ◁ ((srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e6 d)).hom ▷ T) ≫
    eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
    (𝟙 A ⊗ₘ rcLsbr_e1 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e2 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e3 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e4 d) ◁ ((srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e5 d)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e6 d))) ≫ T)) ≫
    eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
    (𝟙 A ⊗ₘ rcLsbr_e1 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e2 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e3 d) ◁ ((srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e4 d)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e5 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e6 d))) ≫ T)) ≫
    eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
    (𝟙 A ⊗ₘ rcLsbr_e1 d) ◁ (𝟙 A ⊗ₘ rcLsbr_e2 d) ◁ ((srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e3 d)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e4 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e5 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e6 d))) ≫ T)) ≫
    eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
    (𝟙 A ⊗ₘ rcLsbr_e1 d) ◁ ((srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e2 d)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e3 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e4 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e5 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e6 d))) ≫ T)) ≫
    eqToHom (by simp only [Bicategory.Strict.assoc]) ≫
    ((srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e1 d)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e2 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e3 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e4 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e5 d))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e6 d))) ≫ T))

theorem rcLsbr_isCast_pi (d : TwoDualizableData A) : IsCastIso (rcLsbr_pi d) := isCast_spsOp6 d _

set_option maxHeartbeats 4000000 in
/-- the inner square of `C5` past `Zt` (window-relative, tail `T`). -/
theorem rcLsbr_sq12_inner (d : TwoDualizableData A) {W : B} (T : A ⊗ (d.dual ⊗ rcLsbr_X0 d) ⟶ W) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ slotEv (spsZt d) (rcLsbr_R d))) T ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (srcEv d.coev (rcLsbr_X0 d)) (whiskerRightIso (rcL_conjG1sBOp6 d [A, d.dual, A] (rcLsbr_R d)) T ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) =
      (whiskerRightIso (rcL_conjG1sBOp6 d [A] (rcLsbr_R d)) (srcEv d.coev (rcLsbr_X0 d) ≫ T) ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e1 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e2 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e3 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e4 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e5 d)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e6 d)) T ≪≫ α_ _ _ _))))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e1 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e2 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e3 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e4 d)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e5 d)) _ ≪≫ α_ _ _ _)))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e1 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e2 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e3 d)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e4 d)) _ ≪≫ α_ _ _ _))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e1 d) (whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e2 d)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e3 d)) _ ≪≫ α_ _ _ _)) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ rcLsbr_e1 d)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e2 d)) _ ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ rcLsbr_e1 d)) _ ≪≫ α_ _ _ _) := by
  rw [srcBottomPast_conj d.coev (rcLsbr_pi d), srcBottomPast_comp, srcBottomPast_comp, srcBottomPast_comp, srcBottomPast_comp, srcBottomPast_comp]
  apply Iso.ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  refine CastConj.ext (W := rcLsbr_W12 d T) ?_ ?_
  · unfold rcLsbr_W12
    refine CastConj.comp_left ((IsCastIso.associator _ _ _).inv) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerRight (rcLsbr_isCast_pi d) _) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.associator _ _ _) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))))) _) ?_
    refine rcL_castConj_comp_glue _ (rcLsbr_push5 _ _ _ _ _ _ _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))))) _) ?_
    refine rcL_castConj_comp_glue _ (rcLsbr_brick4 _ _ _ _ _ _ _ rfl) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)))) _) ?_
    refine rcL_castConj_comp_glue _ (rcLsbr_brick3 _ _ _ _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))) _) ?_
    refine rcL_castConj_comp_glue _ (rcLsbr_brick2 _ _ _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)) _) ?_
    refine rcL_castConj_comp_glue _ (rcLsbr_brick1 _ _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight ((IsCastIso.associator _ _ _).inv) _) ?_
    exact CastConj.comp_right (rcLsbr_rr _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) (IsCast.comp (IsCast.whiskerRight (IsCastIso.associator _ _ _) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk A (IsCastIso.tlWhisk d.dual (rcLsbr_isCast_pi d))))) _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerRight (rcLsbr_isCast_Op6b d _) _)) (IsCast.whiskerLeft _ (IsCastIso.inv (by kit_closure))))))))
  · unfold rcLsbr_W12
    refine CastConj.comp_left (IsCast.whiskerRight (isCast_spsOp6 d _) _) ?_
    refine CastConj.comp_left (IsCastIso.inv (by kit_closure)) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)))))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
    refine CastConj.comp_left ((IsCastIso.associator _ _ _).inv) ?_
    exact CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)

/-- **Slot-pass square 12**: the source `d.coev` below the pair past the conjugated slot `Zt`, opened (nest `[A]`). -/
theorem rcL_conjG1sBSq_12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sBStep12 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sBOpen_12 d M N P = rcL_conjG1sBOpen_11 d M N P ≪≫ rcLg1sBOpStep16 d M N P ≪≫ rcLg1sBOpStep17 d M N P ≪≫ rcLg1sBOpStep18 d M N P ≪≫ rcLg1sBOpStep19 d M N P ≪≫ rcLg1sBOpStep20 d M N P ≪≫ rcLg1sBOpStep21 d M N P := by
  unfold g1sBStep12 rcL_conjG1sBOpen_12 rcL_conjG1sBOpen_11 rcLg1sBOpStep16 rcLg1sBOpStep17 rcLg1sBOpStep18 rcLg1sBOpStep19 rcLg1sBOpStep20 rcLg1sBOpStep21
  exact xlc_wl_sq6R _ (xlc_wl_sq6R _ (xlc_wl_sq6R _ (rcLsbr_sq12_inner d _)))

/-! ## `Sq_13`: the box `M` past the conjugated slot, nest `[A, d.dual, A]` -/

/-- the Σ-word of a box `f` passing six events under the nest `[y, z]`: the six atoms in the opened spelling, glued by seams. -/
def rcLsbr_W6 (y z : B) {X X' Y0 Y1 Y2 Y3 Y4 Y5 Y6 : B} (f : X ⟶ X') (g1 : Y0 ⟶ Y1) (g2 : Y1 ⟶ Y2) (g3 : Y2 ⟶ Y3) (g4 : Y3 ⟶ Y4) (g5 : Y4 ⟶ Y5) (g6 : Y5 ⟶ Y6) {W : B} (T : y ⊗ (z ⊗ (X' ⊗ Y6)) ⟶ W) :=
    (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g1))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g2))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g3))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g4))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g5))) ◁ ((tlWhisk y (tlWhisk z (blockInterchange f g6))).hom ▷ T) ≫
    eqToHom (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc]) ≫
    (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g1))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g2))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g3))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g4))) ◁ ((tlWhisk y (tlWhisk z (blockInterchange f g5))).hom ▷ ((𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g6))) ≫ T)) ≫
    eqToHom (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc]) ≫
    (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g1))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g2))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g3))) ◁ ((tlWhisk y (tlWhisk z (blockInterchange f g4))).hom ▷ ((𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g5))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g6))) ≫ T)) ≫
    eqToHom (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc]) ≫
    (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g1))) ◁ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g2))) ◁ ((tlWhisk y (tlWhisk z (blockInterchange f g3))).hom ▷ ((𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g4))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g5))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g6))) ≫ T)) ≫
    eqToHom (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc]) ≫
    (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ g1))) ◁ ((tlWhisk y (tlWhisk z (blockInterchange f g2))).hom ▷ ((𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g3))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g4))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g5))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g6))) ≫ T)) ≫
    eqToHom (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc]) ≫
    ((tlWhisk y (tlWhisk z (blockInterchange f g1))).hom ▷ ((𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g2))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g3))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g4))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g5))) ≫ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X' ⊗ₘ g6))) ≫ T))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- the nested interchanger of a box past six composed events is a cast-conjugate of the six atoms' word. -/
theorem rcLsbr_split6 (y z : B) {X X' Y0 Y1 Y2 Y3 Y4 Y5 Y6 : B} (f : X ⟶ X') (g1 : Y0 ⟶ Y1) (g2 : Y1 ⟶ Y2) (g3 : Y2 ⟶ Y3) (g4 : Y3 ⟶ Y4) (g5 : Y4 ⟶ Y5) (g6 : Y5 ⟶ Y6) {W : B} (T : y ⊗ (z ⊗ (X' ⊗ Y6)) ⟶ W) :
    CastConj (rcLsbr_W6 y z f g1 g2 g3 g4 g5 g6 T) ((tlWhisk y (tlWhisk z (blockInterchange f (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6)))).hom ▷ T) := by
  rw [blockInterchange_comp_right f g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6), blockInterchange_comp_right f g2 (g3 ≫ g4 ≫ g5 ≫ g6), blockInterchange_comp_right f g3 (g4 ≫ g5 ≫ g6), blockInterchange_comp_right f g4 (g5 ≫ g6), blockInterchange_comp_right f g5 (g6)]
  simp only [squarePaste]
  simp only [tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerLeftIso, tlWhisk_whiskerRightIso, tlWhisk_associator]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  unfold rcLsbr_W6
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.associator _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine rcL_castConj_comp_glue _ (rcLsbr_push5 _ _ _ _ _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine rcL_castConj_comp_glue _ (rcLsbr_brick4 _ _ _ _ _ _ _ rfl) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine rcL_castConj_comp_glue _ (rcLsbr_brick3 _ _ _ _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine rcL_castConj_comp_glue _ (rcLsbr_brick2 _ _ _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine rcL_castConj_comp_glue _ (rcLsbr_brick1 _ _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.inv (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight ((IsCastIso.associator _ _ _).inv) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) ?_
  exact CastConj.comp_right (rcLsbr_rr _ _ _ (by simp only [id_tensorHom_comp, Bicategory.Strict.assoc])) (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) _) (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.associator _ _ _) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _))) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) (IsCast.comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.tlWhisk _ (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)))) _) (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (IsCast.whiskerRight (IsCastIso.tlWhisk _ (isCast_tensorLeftComp _ _ _)) _))))))))))))))))))))

/-- the rest below the box. -/
abbrev rcLsbr_Y (d : TwoDualizableData A) : B := d.dual ⊗ (A ⊗ rcLsbr_R d)
/-- the box `M` under the nest `[A, d.dual]`, over the rest. -/
abbrev rcLsbr_box (d : TwoDualizableData A) (M : A ⟶ A) : A ⊗ (d.dual ⊗ (A ⊗ rcLsbr_Y d)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ rcLsbr_Y d)) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (rcLsbr_Y d)))
/-- the six opened events composed (as `rcL_conjG1sBOp6 d []` reads them). -/
abbrev rcLsbr_E6 (d : TwoDualizableData A) : d.dual ⊗ (A ⊗ rcLsbr_R d) ⟶ d.dual ⊗ (A ⊗ rcLsbr_R d) :=
  rcLsbr_e1 d ≫ (rcLsbr_e2 d ≫ (rcLsbr_e3 d ≫ (rcLsbr_e4 d ≫ (rcLsbr_e5 d ≫ rcLsbr_e6 d))))

set_option maxHeartbeats 1000000 in
/-- the slot is its six events as a 1-cell (the opening at the empty nest is a cast). -/
theorem rcLsbr_hE (d : TwoDualizableData A) : rcLsbr_E6 d = slotEv (spsZt d) (rcLsbr_R d) := by
  obtain ⟨p, _⟩ := (by kit_closure : IsCastIso (rcL_conjG1sBOp6 d [] (rcLsbr_R d)))
  exact p.symm

/-- the landed brick is a cast-conjugate of the Σ-atom at the six-event composite. -/
theorem rcLsbr_h13 (d : TwoDualizableData A) (M : A ⟶ A) :
    CastConj (tlWhisk A (tlWhisk d.dual (blockInterchange M (rcLsbr_E6 d)))).hom
      (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (slotEv (spsZt d) (rcLsbr_R d))))).hom :=
  (rcL_castConj_tlWhisk_tlComp₂₂ A (CastConj.refl _)).trans
    (CastConj.tlWhisk_congr A (rcL_castConj_tlWhisk_tlComp₂₂ d.dual (CastConj.blockInterchange_congr rfl (rcLsbr_hE d))))

set_option maxHeartbeats 4000000 in
/-- the inner square of `M` past `Zt` (window-relative, tail `T`). -/
theorem rcLsbr_sq13_inner (d : TwoDualizableData A) (M : A ⟶ A) {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ rcLsbr_Y d)) ⟶ W) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (slotEv (spsZt d) (rcLsbr_R d))))) T ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (rcLsbr_box d M) (whiskerRightIso (rcL_conjG1sBOp6 d [A, d.dual, A] (rcLsbr_R d)) T ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) =
      (whiskerRightIso (rcL_conjG1sBOp6 d [A, d.dual, A] (rcLsbr_R d)) (rcLsbr_box d M ≫ T) ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e1 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e2 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e3 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e4 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e5 d))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (rcLsbr_e6 d)))) T ≪≫ α_ _ _ _)))))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e1 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e2 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e3 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e4 d))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (rcLsbr_e5 d)))) _ ≪≫ α_ _ _ _))))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e1 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e2 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e3 d))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (rcLsbr_e4 d)))) _ ≪≫ α_ _ _ _)))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e1 d))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e2 d))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (rcLsbr_e3 d)))) _ ≪≫ α_ _ _ _))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ rcLsbr_e1 d))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (rcLsbr_e2 d)))) _ ≪≫ α_ _ _ _)) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange M (rcLsbr_e1 d)))) _ ≪≫ α_ _ _ _) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  refine CastConj.ext (W := rcLsbr_W6 A d.dual M (rcLsbr_e1 d) (rcLsbr_e2 d) (rcLsbr_e3 d) (rcLsbr_e4 d) (rcLsbr_e5 d) (rcLsbr_e6 d) T) ?_ ?_
  · refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
    refine CastConj.comp_right ?_ (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp
      (IsCast.whiskerLeft _ (IsCast.whiskerRight (rcLsbr_isCast_Op6b d _) _)) (IsCast.whiskerLeft _ (IsCastIso.inv (by kit_closure)))))
    exact (rcLsbr_h13 d M).whiskerRight T |>.trans (rcLsbr_split6 A d.dual M _ _ _ _ _ _ T)
  · refine CastConj.comp_left (IsCast.whiskerRight (rcLsbr_isCast_Op6b d _) _) ?_
    refine CastConj.comp_left (IsCastIso.inv (by kit_closure)) ?_
    simp only [tlComp₂₂, tlWhisk_trans, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    unfold rcLsbr_W6
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _)))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _)) _)))))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _))) _)))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _)) _))))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _))) _))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _)))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _)) _)))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _))) _)))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _)) _))) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _))) _))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ ((IsCastIso.associator _ _ _).inv)) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _)) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _)) _)) ?_
    refine rcL_castConj_comp_glue _ (CastConj.refl _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _))) _)) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _)) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
    refine CastConj.comp_left ((IsCastIso.associator _ _ _).inv) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) ?_
    refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _)) _) ?_
    exact CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (IsCastIso.tlWhisk A (isCast_tensorLeftComp _ _ _))) _) (IsCast.comp (IsCast.whiskerRight (IsCastIso.inv (isCast_tensorLeftComp _ _ _)) _) (IsCastIso.associator _ _ _)))

/-- **Slot-pass square 13**: the box `M` past the conjugated slot `Zt`, opened (nest `[A, d.dual, A]`). -/
theorem rcL_conjG1sBSq_13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sBStep13 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sBOpen_13 d M N P = rcL_conjG1sBOpen_12 d M N P ≪≫ rcL_g1sBOpRStepMG1 d M N P ≪≫ rcL_g1sBOpRStepMG2 d M N P ≪≫ rcL_g1sBOpRStepMG3 d M N P ≪≫ rcL_g1sBOpRStepMG4 d M N P ≪≫ rcL_g1sBOpRStepMG5 d M N P ≪≫ rcL_g1sBOpRStepMG6 d M N P := by
  unfold g1sBStep13 rcL_conjG1sBOpen_13 rcL_conjG1sBOpen_12 rcL_g1sBOpRStepMG1 rcL_g1sBOpRStepMG2 rcL_g1sBOpRStepMG3 rcL_g1sBOpRStepMG4 rcL_g1sBOpRStepMG5 rcL_g1sBOpRStepMG6
  exact xlc_wl_sq6R _ (xlc_wl_sq6R _ (xlc_wl_sq6R _ (xlc_wl_sq6R _ (rcLsbr_sq13_inner d M _))))

end
end TwoDualizableData
end Cattrace
