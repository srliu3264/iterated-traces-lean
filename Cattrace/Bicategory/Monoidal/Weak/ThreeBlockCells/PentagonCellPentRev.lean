import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCells

/-!
# The bridge between the two pentagon-variant constructions `pentagonCell` and `pentRev`

Toolkit module for DC's (B2) of G2/lv (`lunitPentCell (Y⊗A₁) A₂ W ↔ pentShiftLeft I (Y⊗A₁) A₂ W`): `lunitPentCell` (SortBotLevelsCoevUnitTensorPent)
is `pentagonCell` inverted with the unit of `a_{I⊗u,t,T}` cancelled, `pentShiftLeft` (ShadowThreeBlockRebracketUpper) is `pentRev` with the counit
of `a_{X,Y,Z} ⊗ U_W` cancelled (`pentRev_hom_eq_pentShiftLeft`, EvalLinkPreCells); the generic bridge between the two constructions themselves
was missing. Both are built in Weak/Basic from the pentagonator `π_{X,Y,Z,W}` by the variant constructors:
* `pentagonCell X Y Z W : a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ≅ (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W}` = `varSrcLast` along `a_{X,Y,Z⊗W}`
  (unit `assocUnit X Y (Z⊗W)`) of `π⁻¹` followed by the counits of `a_{X,Y,Z} ⊗ U_W` and `a_{X,Y⊗Z,W}`;
* `pentRev X Y Z W : (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ≅ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` = `fullMate` of `π` with the composite
  counit `compCounit₂` of the three source edges and the composite unit `compUnit₂` of the two target edges.
`pentRev_hom_eq_pentagonCell`: `pentRev` is `pentagonCell` whiskered into `(U_X ⊗ a•_{Y,Z,W}) ◁ (− ▷ a•_{X⊗Y,Z,W})`, opened by the unit
`assocUnit (X⊗Y) Z W` behind the source and closed by the counit `whiskerLeftEquivCounit X (assocCounit Y Z W)` in front of the target.
Coherence alone: unfolded, both sides carry the six cells `η^a_{X⊗Y,Z,W}`, `η^a_{X,Y,Z⊗W}`, `π⁻¹`, the counit of `a_{X,Y,Z} ⊗ U_W`, `ε^a_{X,Y⊗Z,W}`,
the counit of `U_X ⊗ a_{Y,Z,W}` in the same order (no triangle law is needed). The other orientation (`pentagonCell` through `pentRev`) adds the
unit of `U_X ⊗ a_{Y,Z,W}` in front and the counit `ε^a_{X⊗Y,Z,W}` behind, and follows by the two mate cancellations.
BRICKS: `pentRev_hom_eq_pentagonCell` — `pentRev X Y Z W` as `pentagonCell X Y Z W` under `(U_X ⊗ a•) ◁ (− ▷ a•_{X⊗Y,Z,W})` with
`assocUnit (X⊗Y) Z W` and `whiskerLeftEquivCounit X (assocCounit Y Z W)` — PentagonCellPentRev (MF) — for DC's (B2) (G2/lv).
Binder `MonoidalBicategoryWeak` (`pentagonCell`'s). No cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory`.
G3 hand MF under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentRev` through `pentagonCell`.** `(pentRev X Y Z W).hom` is: the unit `η^a_{X⊗Y,Z,W}` opened behind the source
`(U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W)`, then `(U_X ⊗ a•_{Y,Z,W}) ◁ ((pentagonCell X Y Z W).hom ▷ a•_{X⊗Y,Z,W})`, then the counit
of `U_X ⊗ a_{Y,Z,W}` (`whiskerLeftEquivCounit X (assocCounit Y Z W)`) in front of `a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}`; `⊗≫` is hom-category glue.
Coherence alone (`pentRev`'s `fullMate`/`compCounit₂`/`compUnit₂` and `pentagonCell`'s `varSrcLast` unfolded carry the same six cells in the
same order). -/
theorem pentRev_hom_eq_pentagonCell (X Y Z W : B) :
    (pentRev X Y Z W).hom =
      𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ (assocUnit (X ⊗ Y) Z W).hom ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((pentagonCell X Y Z W).hom ▷ assocInv (X ⊗ Y) Z W) ⊗≫
        (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
  simp only [pentRev, pentagonCell, fullMate, compUnit₂, compCounit₂, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

/-- **The bridge DC's (B2) wants** (statement verbatim from `lean/.sandbox/G3/b2_pextF2_DC/BRIDGE.md`, a5d4ab63): the pentagon for `a•` in
`pentagonCell`'s form, with `(U_X ⊗ a•_{Y,Z,W}) ⊙ (U_X ⊗ a_{Y,Z,W})` inserted in front (the whiskered counit of `a_{Y,Z,W}` inverted) and
`a_{X⊗Y,Z,W} ⊙ a•_{X⊗Y,Z,W}` removed behind (the unit of `a` inverted), equals `pentShiftLeft` inverted with `(a_{X,Y,Z} ⊗ U_W) ⊙ (a•_{X,Y,Z} ⊗ U_W)`
inserted behind (the whiskered unit of `a_{X,Y,Z}`, `prefixRegroupNoF`'s middle cell inverted). Both sides:
`a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⟶ (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W)`. At `X := I` the left side's last two cells are
`lunitPentCell Y Z W` (SortBotLevelsCoevUnitTensorPent). Proof: both sides are `(pentRev X Y Z W).inv` — the left by `pentRev_hom_eq_pentagonCell`
(this module), the right by `pentRev_hom_eq_pentShiftLeft` (EvalLinkPreCells); composed with `(pentRev X Y Z W).hom` each side cancels to the
identity pair by pair (`cancel_mono`), the glue by `bicategory`. -/
theorem pentagonCell_shift_eq_pentShiftLeft_inv (X Y Z W : B) :
    (𝟙 _ ⊗≫ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((pentagonCell X Y Z W).inv ▷ assocInv (X ⊗ Y) Z W) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (assocInv X (Y ⊗ Z) W ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (assocUnit (X ⊗ Y) Z W).inv)) ⊗≫ 𝟙 _ :
      assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ⟶
        (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫
        (pentShiftLeft X Y Z W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
  -- the whiskered counit of `a_{X,Y,Z}` read backwards, in the letters of `pentRev_hom_eq_pentShiftLeft`
  have hw : (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom =
      (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).hom ≫ (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).hom := by
    simp only [whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  -- both sides are `(pentRev X Y Z W).inv`: compose with `(pentRev X Y Z W).hom` and cancel
  rw [← cancel_mono (pentRev X Y Z W).hom]
  refine Eq.trans (b := 𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)) ?_ (Eq.symm ?_)
  · -- the left side against `pentRev_hom_eq_pentagonCell`: the three pairs cancel from the inside out
    calc _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
          (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((pentagonCell X Y Z W).inv ▷ assocInv (X ⊗ Y) Z W) ⊗≫
          (((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ (assocUnit (X ⊗ Y) Z W).inv ≫
            ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ (assocUnit (X ⊗ Y) Z W).hom) ⊗≫
          (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((pentagonCell X Y Z W).hom ▷ assocInv (X ⊗ Y) Z W) ⊗≫
          (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
          𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
          rw [pentRev_hom_eq_pentagonCell]
          bicategory
      _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
          (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (((pentagonCell X Y Z W).inv ≫ (pentagonCell X Y Z W).hom) ▷ assocInv (X ⊗ Y) Z W) ⊗≫
          (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
          𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
          bicategory
      _ = 𝟙 _ ⊗≫ ((whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ≫
            (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)) ⊗≫
          𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
          rw [Iso.inv_hom_id, id_whiskerRight]
          bicategory
      _ = 𝟙 _ := by
          rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          bicategory
  · -- the right side against `pentRev_hom_eq_pentShiftLeft`: the two pairs cancel
    calc _ = 𝟙 _ ⊗≫ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫
          ((pentShiftLeft X Y Z W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (pentShiftLeft X Y Z W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫
          (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫
          𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
          rw [pentRev_hom_eq_pentShiftLeft, ← hw]
          bicategory
      _ = 𝟙 _ ⊗≫ ((assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ≫
            (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom) ⊗≫
          𝟙 (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
          rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          bicategory
      _ = 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
          bicategory

end Cattrace.MonoidalBicategory
