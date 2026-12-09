import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_E7_Defs

/-! # `XiCoreL_S1Transport.ShapeZ_RB_Defs`: the bookkeeping row of the Z brick

The Z shape, piece A (`Shapes_stmt.xcLS1_t_Z_sq`): the brick `sinkAcrossZF` is assembled as a three-row pasting — the bookkeeping row (the
`a•_{y₁,y₂}`-squares of the seven letters), the `𝕋` row and the `𝔼` row. This module defines the bookkeeping row `xcLS1_tz_rowB` in the
brick's bracketing, and the two conversions of its vertical edges to the statement's words (`xcLS1_tz_cS` to `tplσ`, `xcLS1_tz_cT` to G4's
`cross`): the letters 1–2 of `cross` are bracketed `y₁ ◁ ((y₂ ◁ Ew) ⬝ a•)` (`ShapeZ7.xcLS1_tz_top₁`), its letters 6–7 `W ◁ (a ⬝ (y₁ ◁ (a ⬝ (y₂ ◁ E'w))))`.
The identity `ShapeZ_RB_iface.xcLS1_tz_rowB_rebr` (the row, so converted, is the statement's `rebr`) is the interface for a second hand. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section RowB
variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')

/-- **The bookkeeping row**: the `a•_{y₁,y₂}`-squares of the seven letters of the Z brick, pasted along the letters in the brick's
bracketing — `slotKappaInv⁻¹` at `Ew`, the pentagon `r₂`, the transports of the three middle letters along `a•_{y₁,y₂,Z}`, `A₆a` and
`slotKappaInv⁻¹` at `E'w` under `W`. -/
abbrev xcLS1_tz_rowB :=
  compNat (compNat (compNat (compNat
    (slotKappaInv y₁ y₂ Ew.eval).symm
    (xcLS1_tz_r₂ W (Z := Z) (T := T) y₁ y₂))
    (assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval)))
    (whiskerNatRight (braidNat (assocInv y₁ y₂ Z.eval) (𝟙 W)) (𝟙 T.eval)))
    (compNat (assocNat (𝟙 W) (assocInv y₁ y₂ Z.eval) (𝟙 T.eval))
      (compNat (whiskerNatLeft (𝟙 W) (xcLS1_tz_A₆a (Z := Z) (T := T) y₁ y₂))
        (whiskerNatLeft (𝟙 W) (slotKappaInv y₁ y₂ E'w.eval).symm)))

/-- The template `tplσ` against the row's right edge: letters 6–7 are `W ◁ (a ⬝ (σ ◁ E'w))` in the template, `(W ◁ a) ⬝ (W ◁ (σ ◁ E'w))` in the row. -/
abbrev xcLS1_tz_cS :=
  whiskerLeftIso
    ((((𝟙 (y₁ ⊗ y₂) ⊗ₘ Ew.eval) ≫ assocInv (y₁ ⊗ y₂) Z.eval (W ⊗ T.eval)) ≫ assocInv ((y₁ ⊗ y₂) ⊗ Z.eval) W T.eval) ≫
      (braid ((y₁ ⊗ y₂) ⊗ Z.eval) W ⊗ₘ 𝟙 T.eval))
    (whiskerLeftIso (assoc W ((y₁ ⊗ y₂) ⊗ Z.eval) T.eval)
      (tensorLeftComp W (assoc (y₁ ⊗ y₂) Z.eval T.eval) (𝟙 (y₁ ⊗ y₂) ⊗ₘ E'w.eval)).symm)

/-- The row's left edge against G4's `cross`: letters 1–2 regrouped by `ShapeZ7.xcLS1_tz_top₁`, letters 6–7 by the tensorators of `W ◁ −`
and `y₁ ◁ −` (the last end's `α ≪≫ _ ◁ tensorLeftComp`). -/
abbrev xcLS1_tz_cT :=
  whiskerRightIso (whiskerRightIso (whiskerRightIso (xcLS1_tz_top₁ W Ew.eval) (assocInv (y₁ ⊗ (y₂ ⊗ Z.eval)) W T.eval))
      (braid (y₁ ⊗ (y₂ ⊗ Z.eval)) W ⊗ₘ 𝟙 T.eval))
    (assoc W (y₁ ⊗ (y₂ ⊗ Z.eval)) T.eval ≫
      ((𝟙 W ⊗ₘ sinkNestF y₁ y₂ Z.eval T.eval) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'w.eval))))) ≪≫
  whiskerLeftIso _
    (whiskerLeftIso (assoc W (y₁ ⊗ (y₂ ⊗ Z.eval)) T.eval)
      (tensorLeftComp W (sinkNestF y₁ y₂ Z.eval T.eval) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'w.eval)) ≪≫
        tlWhisk W (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z.eval) T.eval)
          (tensorLeftComp y₁ (assoc y₂ Z.eval T.eval) (𝟙 y₂ ⊗ₘ E'w.eval)))))

/-- The row with its vertical edges converted: the statement's words `AIn₀ ⬝ tplσ` on the right, `cross ⬝ AIn₁` on the left. -/
abbrev xcLS1_tz_rowBc :
    (Word.comp (xcLS1_tZAIn₀ y₁ y₂ Zn) (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w)).eval ≅
      (Word.comp (xcLS1_tZcross y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tZAIn₁ y₁ y₂ W Zn')).eval :=
  whiskerLeftIso (assocInv y₁ y₂ Zn.eval) (xcLS1_tz_cS y₁ y₂ W Z T Zn Zn' Ew E'w) ≪≫
    xcLS1_tz_rowB y₁ y₂ W Z T Zn Zn' Ew E'w ≪≫
    whiskerRightIso (xcLS1_tz_cT y₁ y₂ W Z T Zn Zn' Ew E'w) (𝟙 W ⊗ₘ assocInv y₁ y₂ Zn'.eval)

end RowB

end

end TwoDualizableData

end Cattrace
