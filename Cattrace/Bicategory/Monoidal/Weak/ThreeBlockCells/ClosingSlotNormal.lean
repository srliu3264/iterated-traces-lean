import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairAssociahedron
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft

/-!
# The closing tail's slot cells in the normal form of `κ_slot` (the slot-level identity of (K2b)'s C1)

For `lem_three_block_openings_eval_link_post_assoc_k2b` (EvalLinkAssocK2Cut; the forms module `EvalLinkAssocK2bForms`, (C1)
`k2b_mid_normal`, hand MS/DS). `κ_top`'s slot-side cells — the 3-merge of the window's associators, `U_X ⊗ (U_{Y'} ⊗ closeRebracket⁻¹)`,
the 2-split, then `fiveStrand⁻¹` — read at the level of the slot `U_{X'} ⊗ (−)` (so with `X'` dropped: the letters `a_{X,Y',(Y⊗Z')⊗Z}`,
`U_X ⊗ p_i`, `U_X ⊗ a_{Y',Y,Z'⊗Z}`), equal the slot content of `postLinkKappaSlot` followed by the K₅ face `π_{X,Y',Y,Z'⊗Z}⁻¹`:
the 4-merge (the window's associator `a_{Y',Y,Z'⊗Z}` taken in), `U_X ⊗ (U_{Y'} ⊗ pentagonInvPair⁻¹)`, `k16Gen X Y' a_{Y,Z',Z}`,
`pentagonInvPair (X⊗Y') Y Z' Z`, `π_{X,Y',Y,Z'⊗Z}⁻¹` (which re-emits the window's associator). Both sides are 2-cells
`a_{X,Y',(Y⊗Z')⊗Z} ⊙ (U_X ⊗ p₁) ⊙ (U_X ⊗ p₂) ⊙ (U_X ⊗ p₃) ⊙ (U_X ⊗ a_{Y',Y,Z'⊗Z}) ⟶ openRebracket ⊙ openTailBot ⊙ (U_X ⊗ a_{Y',Y,Z'⊗Z})`
(`p₁ p₂ p₃ = a•_{Y',Y⊗Z',Z}, a•_{Y',Y,Z'} ⊗ U_Z, a_{Y'⊗Y,Z',Z}`); `⊗≫` is the hom-category glue. The content: `closeRebracket⁻¹`'s unit
`assocUnit Y' Y (Z'⊗Z)` against `pentShiftRight`'s `whiskerLeftEquivUnit X (assocUnit Y' Y (Z'⊗Z))⁻¹` and the outside letter (the triangle
laws `AssocEquivTriangles`), the two `(X⊗Y', Y, Z'⊗Z)` zigzags of `fiveStrand⁻¹` (its counit and `pentVar₁`'s, `pentShiftRight`'s units),
`pentVar₁_counit_eq_pentagonInvPair_inv` for `pentagonInvPair (X⊗Y') Y Z' Z`. At `(X, Y, Y', Z, Z') = (R, P, P', S, S')` and transported
through `U_{R'} ⊗ (−)` it is (C1); `BraidedMonoidalBicategoryStructWeak` is the binder of `closeRebracket`/`fiveStrand`.
G3 hand DS under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]


/-- `fiveStrand⁻¹` cell by cell (the definition read backwards): `k16Gen X Y' a_{Y,Z',Z}` (its `assocNat⁻¹` and `tensorIdLeft`),
the counit `ε^a_{X⊗Y',Y,Z'⊗Z}` inverted, `pentShiftRight⁻¹`, the counit `ε^a_{X⊗Y',Y⊗Z',Z}` inverted, `pentVar₁⁻¹`. -/
private theorem fiveStrand_inv_eq (X Y Y' Z Z' : B) :
    (fiveStrand X Y Y' Z Z').inv =
      (𝟙 _ ⊗≫
        (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ◁
          ((assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (pentShiftRight X Y' Y (Z' ⊗ Z)).inv ⊗≫
        (assocCounit (X ⊗ Y') (Y ⊗ Z') Z).inv ▷
          ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫
            (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫
        assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
          ((pentVar₁ (X ⊗ Y') Y Z' Z).inv ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ 𝟙 _ :
        openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by
  simp only [fiveStrand, k16Gen, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- `pentShiftRight⁻¹` cell by cell: under `a_{X⊗Y,Z,W} ◁`, the counit `ε^a_{X⊗Y,Z,W}` inverted, `π⁻¹` under `a•_{X⊗Y,Z,W} ◁`,
`whiskerLeftEquivUnit X (assocUnit Y Z W)` inverted; then the unit `η^a_{X⊗Y,Z,W}` inverted in front (`pentShiftRight_hom` inverted). -/
private theorem pentShiftRight_inv_eq (X Y Z W : B) :
    (pentShiftRight X Y Z W).inv =
      (𝟙 _ ⊗≫
        assoc (X ⊗ Y) Z W ◁
          (((assocCounit (X ⊗ Y) Z W).inv ▷ assoc X Y (Z ⊗ W)) ▷ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocInv (X ⊗ Y) Z W ◁ (pentagonator X Y Z W).inv) ▷ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        assoc (X ⊗ Y) Z W ◁
          ((assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
            (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv) ⊗≫
        (assocUnit (X ⊗ Y) Z W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗≫ 𝟙 _ :
        assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⟶ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) := by
  simp only [pentShiftRight, pentVar₂, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv]
  bicategory

/-- The inverse of MF's `pentVar₁_counit_eq_pentagonInvPair_inv`: the counit `ε^a_{X,Y⊗Z,W}` inverted, then `pentVar₁⁻¹` under
`a•_{X,Y⊗Z,W} ◁`, is `pentagonInvPair X Y Z W ▷ a•_{X,Y,Z⊗W}` followed by the unit `η^a_{X,Y,Z⊗W}` inverted. -/
private theorem counit_inv_pentVar₁_inv_eq (X Y Z W : B) :
    (𝟙 _ ⊗≫ (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
        assocInv X (Y ⊗ Z) W ◁ (pentVar₁ X Y Z W).inv ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ⟶
          assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) =
      (𝟙 _ ⊗≫ (pentagonInvPair X Y Z W).hom ▷ assocInv X Y (Z ⊗ W) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (assocUnit X Y (Z ⊗ W)).inv ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ⟶
          assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) := by
  have h := pentVar₁_counit_eq_pentagonInvPair_inv X Y Z W
  -- both sides of `h` are isomorphisms with the same ends; invert them
  have hI : (whiskerLeftIso (assocInv X (Y ⊗ Z) W) (pentVar₁ X Y Z W) ≪⊗≫
        whiskerRightIso (assocCounit X (Y ⊗ Z) W) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ≪⊗≫
        Iso.refl ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) =
      (Iso.refl (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ≪⊗≫
        whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)) ≪⊗≫
        whiskerRightIso (pentagonInvPair X Y Z W).symm (assocInv X Y (Z ⊗ W)) ≪⊗≫
        Iso.refl ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) := by
    ext
    simpa only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom,
      bicategoricalComp] using h
  have hinv := congrArg Iso.inv hI
  simp only [bicategoricalIsoComp, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv, Iso.symm_inv] at hinv
  calc _ = _ := by bicategory
    _ = _ := hinv
    _ = _ := by bicategory

/-- `pentShiftRight⁻¹` in normal form: `π⁻¹` under `− ▷ (U_X ⊗ a•_{Y,Z,W})`, then the unit of `U_X ⊗ a_{Y,Z,W} ⊣ U_X ⊗ a•_{Y,Z,W}` inverted
(`whiskerLeftEquivUnit X (assocUnit Y Z W)`) — the inner counit `ε^a_{X⊗Y,Z,W}` and the outer unit `η^a_{X⊗Y,Z,W}` of
`pentShiftRight_inv_eq` cancel by the zigzag `assocCounit_inv_assocUnit_inv_right` after one whisker exchange. -/
theorem pentShiftRight_inv_normal (X Y Z W : B) :
    (pentShiftRight X Y Z W).inv =
      (𝟙 _ ⊗≫ (pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ⊗≫ 𝟙 _ :
        assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⟶ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) := by
  rw [pentShiftRight_inv_eq]
  have ex : (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
        (𝟙 _ ⊗≫ (pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
          ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ⊗≫ 𝟙 _ :
          assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⟶ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫
        (assocUnit (X ⊗ Y) Z W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) =
      (assocUnit (X ⊗ Y) Z W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫
        𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁
          (𝟙 _ ⊗≫ (pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
            ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⟶ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) :=
    whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).inv ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))) ⊗≫
        ((assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
          (𝟙 _ ⊗≫ (pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
            ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⟶ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫
          (assocUnit (X ⊗ Y) Z W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
        (assoc (X ⊗ Y) Z W ◁ (assocCounit (X ⊗ Y) Z W).inv ≫
          (α_ (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W)).inv ≫
          (assocUnit (X ⊗ Y) Z W).inv ▷ assoc (X ⊗ Y) Z W) ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁
          (𝟙 _ ⊗≫ (pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
            ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⟶ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗≫
        𝟙 _ := by rw [ex]; bicategory
    _ = _ := by rw [assocCounit_inv_assocUnit_inv_right]; bicategory

/-- `closeRebracket⁻¹` cell by cell: the unit `η^a_{Y',Y,Z'⊗Z}` opened behind the three associators, then `pentagonInvPair⁻¹` on them and
the first inserted letter, under `− ▷ a•_{Y',Y,Z'⊗Z}`. -/
theorem closeRebracket_inv_eq (Y Y' Z Z' : B) :
    (closeRebracket Y Y' Z Z').inv =
      (𝟙 _ ⊗≫
        (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ◁ (assocUnit Y' Y (Z' ⊗ Z)).hom ⊗≫
        (pentagonInvPair Y' Y Z' Z).inv ▷ assocInv Y' Y (Z' ⊗ Z) ⊗≫ 𝟙 _ :
        assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ⟶
          (𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) := by
  simp only [closeRebracket, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **`fiveStrand⁻¹` in normal form**: `k16Gen X Y' a_{Y,Z',Z}`, `pentagonInvPair (X⊗Y') Y Z' Z` (its four letters are `openRebracket ⊙
a_{(X⊗Y')⊗Y,Z',Z} ⊙ a_{X⊗Y',Y,Z'⊗Z}`), the K₅ face `π_{X,Y',Y,Z'⊗Z}⁻¹` under `openRebracket ⊙ a_{(X⊗Y')⊗Y,Z',Z} ◁`, and the unit of
`U_X ⊗ a_{Y',Y,Z'⊗Z} ⊣ U_X ⊗ a•_{Y',Y,Z'⊗Z}` inverted on the last two letters. The two `(X⊗Y', Y, Z'⊗Z)` zigzags of `fiveStrand⁻¹`'s cells
(its own counit with `pentVar₁`'s unit; `pentShiftRight`'s inner counit with its outer unit) cancel (`assocCounit_inv_assocUnit_inv_right`),
`pentVar₁⁻¹` with the counit `ε^a_{X⊗Y',Y⊗Z',Z}` is `pentagonInvPair` with the unit (`pentVar₁_counit_eq_pentagonInvPair_inv` inverted). -/
theorem fiveStrand_inv_normal (X Y Y' Z Z' : B) :
    (fiveStrand X Y Y' Z Z').inv =
      (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
        openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by
  rw [fiveStrand_inv_eq, pentShiftRight_inv_normal]
  have ex1 : (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ◁ (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ :
            assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) =
      (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ :
            assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) :=
    whisker_exchange _ _
  have ex2 : (assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ (assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) =
      (assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ 𝟙 (((X ⊗ Y') ⊗ Y) ⊗ (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) :=
    whisker_exchange _ _
  calc _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ◁ ((assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫
        (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y') (Y ⊗ Z') Z).inv ▷ ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z)) ⊗≫ assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁ (pentVar₁ (X ⊗ Y') Y Z' Z).inv ⊗≫ 𝟙 _ :
            (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ⟶ assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by bicategory
    _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ◁ ((assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫
        (𝟙 _ ⊗≫ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ⊗≫ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ (assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ⊗≫ 𝟙 _ :
            (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ⟶ assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by rw [counit_inv_pentVar₁_inv_eq]
    _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ◁ (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ :
            assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by bicategory
    _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ :
            assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by rw [ex1]
    _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ (𝟙 _ ⊗≫ assoc (X ⊗ Y') Y (Z' ⊗ Z) ◁ ((assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ⊗≫
          ((assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ (assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ 𝟙 _ : assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by bicategory
    _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ (𝟙 _ ⊗≫ assoc (X ⊗ Y') Y (Z' ⊗ Z) ◁ ((assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ⊗≫
          ((assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ (assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ 𝟙 (((X ⊗ Y') ⊗ Y) ⊗ (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ 𝟙 _ : assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by
          rw [ex2]
    _ = (𝟙 _ ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫
        (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫
        (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ (𝟙 _ ⊗≫ (assoc (X ⊗ Y') Y (Z' ⊗ Z) ◁ (assocCounit (X ⊗ Y') Y (Z' ⊗ Z)).inv ≫ (α_ (assoc (X ⊗ Y') Y (Z' ⊗ Z)) (assocInv (X ⊗ Y') Y (Z' ⊗ Z)) (assoc (X ⊗ Y') Y (Z' ⊗ Z))).inv ≫ (assocUnit (X ⊗ Y') Y (Z' ⊗ Z)).inv ▷ assoc (X ⊗ Y') Y (Z' ⊗ Z)) ▷ (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫
          𝟙 (((X ⊗ Y') ⊗ Y) ⊗ (Z' ⊗ Z)) ◁ (𝟙 _ ⊗≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⊗≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ◁ (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ⊗≫ 𝟙 _ :
            assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ : assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ⟶ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ : openTailTop X Y Y' Z Z' ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') := by bicategory
    _ = _ := by rw [assocCounit_inv_assocUnit_inv_right]; bicategory

/-- The unit of `U_X ⊗ s ⊣ U_X ⊗ s'` inverted and whiskered by `U_X ⊗ s` is the counit on the other side (the whiskered left triangle
`whiskerLeftEquiv_assocUnit_assocCounit_left` read backwards): `η⁻¹ ▷ (U_X ⊗ a) = α ≫ (U_X ⊗ a) ◁ ε ≫ ρ ≫ λ⁻¹`. -/
private theorem whiskerLeftEquivUnit_inv_whiskerRight (X Y Z W : B) :
    (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) =
      (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ≫
        (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv := by
  rw [← cancel_epi ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W)), hom_inv_whiskerRight,
    whiskerLeftEquiv_assocUnit_assocCounit_left_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]


/-- **The `(Y', Y, Z'⊗Z)` snake**: `closeRebracket⁻¹` whiskered by the window's associator `a_{Y',Y,Z'⊗Z}`, then the counit
`ε^a_{Y',Y,Z'⊗Z}` on the inserted `a•` and that associator, is `pentagonInvPair⁻¹` on the three associators and the window's one
(the unit `closeRebracket⁻¹` carries cancels against the counit by the left triangle `assocUnit_assocCounit_left`; `pentagonInvPair⁻¹`
passes the counit by one whisker exchange). -/
theorem closeRebracket_inv_whiskerRight_counit (Y Y' Z Z' : B) :
    assocInv Y' (Y ⊗ Z') Z ◁ (α_ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv ≫
      (α_ (assocInv Y' (Y ⊗ Z') Z) ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv ≫
      (closeRebracket Y Y' Z Z').inv ▷ assoc Y' Y (Z' ⊗ Z) ≫
      (α_ (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (assoc Y' Y (Z' ⊗ Z))).hom ≫
      (𝟙 Y' ⊗ₘ assoc Y Z' Z) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom ≫ (ρ_ (𝟙 Y' ⊗ₘ assoc Y Z' Z)).hom =
    (pentagonInvPair Y' Y Z' Z).inv := by
  rw [closeRebracket_inv_eq]
  have ex : (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z)) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom ≫ (pentagonInvPair Y' Y Z' Z).inv ▷ 𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z))) =
      (pentagonInvPair Y' Y Z' Z).inv ▷ (assocInv Y' Y (Z' ⊗ Z) ≫ assoc Y' Y (Z' ⊗ Z)) ≫ (𝟙 Y' ⊗ₘ assoc Y Z' Z) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom :=
    whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ◁ ((assocUnit Y' Y (Z' ⊗ Z)).hom ▷ assoc Y' Y (Z' ⊗ Z)) ⊗≫
        ((pentagonInvPair Y' Y Z' Z).inv ▷ (assocInv Y' Y (Z' ⊗ Z) ≫ assoc Y' Y (Z' ⊗ Z)) ≫ (𝟙 Y' ⊗ₘ assoc Y Z' Z) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ◁ ((assocUnit Y' Y (Z' ⊗ Z)).hom ▷ assoc Y' Y (Z' ⊗ Z)) ⊗≫
        ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z)) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom ≫ (pentagonInvPair Y' Y Z' Z).inv ▷ 𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) ⊗≫ 𝟙 _ := by rw [ex]
    _ = 𝟙 _ ⊗≫ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ◁ ((assocUnit Y' Y (Z' ⊗ Z)).hom ▷ assoc Y' Y (Z' ⊗ Z) ≫ (α_ (assoc Y' Y (Z' ⊗ Z)) (assocInv Y' Y (Z' ⊗ Z)) (assoc Y' Y (Z' ⊗ Z))).hom ≫ assoc Y' Y (Z' ⊗ Z) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom) ⊗≫
        (pentagonInvPair Y' Y Z' Z).inv ▷ 𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z))) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [assocUnit_assocCounit_left]; bicategory

/-- **The slot head**: `κ_top`'s slot piece (3-merge, `U_X ⊗ closeRebracket⁻¹`, 2-split) whiskered by the window's associator, then the
counit of `U_X ⊗ a ⊣ U_X ⊗ a•` on the inserted `U_X ⊗ a•` and that associator, is `κ_slot`'s 4-merge followed by `U_X ⊗ pentagonInvPair⁻¹`
(the pseudofunctor laws of `tensorLeft X` for the tensorators, and `closeRebracket_inv_whiskerRight_counit` inside). -/
private theorem head_slot_eq (X Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫
      ((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ⊗≫ 𝟙 _ :
      (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) =
    (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ◁ ((𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ◁ (tensorLeftComp X (assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).hom) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ◁ (tensorLeftComp X (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z))).hom ⊗≫ (tensorLeftComp X (assocInv Y' (Y ⊗ Z') Z) ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z))).hom ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (pentagonInvPair Y' Y Z' Z).inv) ⊗≫ 𝟙 _ :
      (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) := by
  have hsplit : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (pentagonInvPair Y' Y Z' Z).inv : 𝟙 X ×ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z)) ⟶ 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z))) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocInv Y' (Y ⊗ Z') Z ◁ (α_ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv) : 𝟙 X ×ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z)) ⟶ 𝟙 X ×ₘ (assocInv Y' (Y ⊗ Z') Z ≫ ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ≫ assoc Y' Y (Z' ⊗ Z))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ (assocInv Y' (Y ⊗ Z') Z) ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv : 𝟙 X ×ₘ (assocInv Y' (Y ⊗ Z') Z ≫ ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ≫ assoc Y' Y (Z' ⊗ Z)) ⟶ 𝟙 X ×ₘ ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ≫ assoc Y' Y (Z' ⊗ Z))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((closeRebracket Y Y' Z Z').inv ▷ assoc Y' Y (Z' ⊗ Z)) : 𝟙 X ×ₘ ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ≫ assoc Y' Y (Z' ⊗ Z)) ⟶ 𝟙 X ×ₘ (((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) ≫ assoc Y' Y (Z' ⊗ Z))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (assoc Y' Y (Z' ⊗ Z))).hom : 𝟙 X ×ₘ (((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) ≫ assoc Y' Y (Z' ⊗ Z)) ⟶ 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z) ≫ assoc Y' Y (Z' ⊗ Z))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom) : 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z) ≫ assoc Y' Y (Z' ⊗ Z)) ⟶ 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ 𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (ρ_ (𝟙 Y' ⊗ₘ assoc Y Z' Z)).hom : 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ 𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) ⟶ 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z))) := by
    have h : (tensorLeft X).map₂ (pentagonInvPair Y' Y Z' Z).inv =
        (tensorLeft X).map₂ (assocInv Y' (Y ⊗ Z') Z ◁ (α_ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv) ≫ (tensorLeft X).map₂ (α_ (assocInv Y' (Y ⊗ Z') Z) ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv ≫ (tensorLeft X).map₂ ((closeRebracket Y Y' Z Z').inv ▷ assoc Y' Y (Z' ⊗ Z)) ≫
          (tensorLeft X).map₂ (α_ (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (assoc Y' Y (Z' ⊗ Z))).hom ≫ (tensorLeft X).map₂ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ◁ (assocCounit Y' Y (Z' ⊗ Z)).hom) ≫ (tensorLeft X).map₂ (ρ_ (𝟙 Y' ⊗ₘ assoc Y Z' Z)).hom := by
      rw [← closeRebracket_inv_whiskerRight_counit]
      simp only [PrelaxFunctor.map₂_comp]
    exact h
  have hρ : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (ρ_ (𝟙 Y' ⊗ₘ assoc Y Z' Z)).hom : 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ 𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) ⟶ 𝟙 X ×ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z))) =
      (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (𝟙 (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))).inv ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ◁ ((tensorFun B).mapId (X, Y' ⊗ (Y ⊗ (Z' ⊗ Z)))).hom ≫
        (ρ_ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))).hom := by
    have h := (tensorLeft X).map₂_right_unitor (𝟙 Y' ⊗ₘ assoc Y Z' Z)
    rw [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom] at h
    exact h
  rw [hsplit, hρ, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv,
    tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator]
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    tensorLeftComp₃, whiskerLeftIso_hom, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso, whiskerRightIso_hom, Iso.symm_hom,
    id_whiskerRight, Category.comp_id, Category.assoc]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id,
    Category.assoc]
  bicategory

/-- **The closing tail's slot cells are `κ_slot`'s slot content followed by the K₅ face `π_{X,Y',Y,Z'⊗Z}⁻¹`** (module docstring). -/
theorem closing_slot_normal (X Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫
      (assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁
          ((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫
            (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv)) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⊗≫
      (fiveStrand X Y Y' Z Z').inv ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⊗≫ 𝟙 _ :
      assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫
          (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶
        openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) =
    (𝟙 _ ⊗≫
      assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ ((𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ◁ ((𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ◁
        (tensorLeftComp X (assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).hom)) ⊗≫
      assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ ((𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ◁
        (tensorLeftComp X (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z))).hom) ⊗≫
      assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁
        (tensorLeftComp X (assocInv Y' (Y ⊗ Z') Z) ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z ≫ assoc Y' Y (Z' ⊗ Z))).hom ⊗≫
      assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (pentagonInvPair Y' Y Z' Z).inv) ⊗≫
      (k16Gen X Y' (assoc Y Z' Z)).hom ⊗≫
      (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ⊗≫
      (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ (pentagonator X Y' Y (Z' ⊗ Z)).inv ⊗≫ 𝟙 _ :
      assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫
          (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶
        openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by
  rw [fiveStrand_inv_normal]
  have ex1 : (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom =
      (assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) := (whisker_exchange _ _).symm
  have ex2 : ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ≫ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z)) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom =
      ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) := (whisker_exchange _ _).symm
  have ex3 : (k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ≫ ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom =
      (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) := (whisker_exchange _ _).symm
  calc _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') ◁ ((whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by bicategory
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ≫ ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by rw [whiskerLeftEquivUnit_inv_whiskerRight]; bicategory
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ≫ (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by rw [ex1]
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ≫ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z)) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by bicategory
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ (((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by rw [ex2]
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ ((k16Gen X Y' (assoc Y Z' Z)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ≫ ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom) ⊗≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by bicategory
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) ⊗≫ ((assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ≫ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ ((pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z))) ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z)))) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ ((pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ 𝟙 (X ⊗ (Y' ⊗ (Y ⊗ (Z' ⊗ Z))))) ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by rw [ex3]
    _ = (𝟙 _ ⊗≫ assoc X Y' ((Y ⊗ Z') ⊗ Z) ◁ (𝟙 _ ⊗≫
      ((tensorLeftComp₃ X (assocInv Y' (Y ⊗ Z') Z) (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (closeRebracket Y Y' Z Z').inv) ≫ (tensorLeftComp X (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).inv) ▷ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ◁ (whiskerLeftEquivCounit X (assocCounit Y' Y (Z' ⊗ Z))).hom ⊗≫ 𝟙 _ :
      (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ⊗≫ (k16Gen X Y' (assoc Y Z' Z)).hom ⊗≫ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ assoc X Y' (Y ⊗ (Z' ⊗ Z)) ⊗≫ (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁ (pentagonator X Y' Y (Z' ⊗ Z)).inv ⊗≫ 𝟙 _ : assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' (Y ⊗ Z') Z) ≫ (𝟙 X ⊗ₘ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc (Y' ⊗ Y) Z' Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ⟶ openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))) := by bicategory
    _ = _ := by rw [head_slot_eq]; bicategory

end Cattrace.BraidedMonoidalBicategory
