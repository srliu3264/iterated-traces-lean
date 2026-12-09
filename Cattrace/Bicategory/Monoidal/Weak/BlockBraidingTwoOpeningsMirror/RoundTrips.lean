import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevOtherHandMirror

/-!
# The mirrored (2,2) brick, part `RoundTrips`: the two round trips of the pentagon variations

Part module of `Cattrace.Bicategory.Monoidal.Weak.BlockBraidingTwoOpeningsMirror` (DAG node `lem_block_braiding_two_openings_mirror_weak`, G2 hand sm;
this part: G1 hand GA on loan, 2026-12-02). The mirror brick is the lower brick `blockBraiding_openLeft_eq_openRight` at the reversed letters with the
two openings exchanged; the lower openings carry Stay's `π₃ = pentVar₃` and `π₄ = pentVar₄` (`Weak/Basic`, mates of `π = pentagonator`), the mirror
openings their mirrors `pentVar₃Mirror` (`CyclicShiftMirrorSyllepsisMate/Region6f1a`) and `pentVar₄Mirror` (defined in the head module), mates of
`π• = pentRev`. Since `π•` is the full mate of `π`, each mirror variation is the inverse of the other lower variation:

* `pentVar₃Mirror_eq_pentVar₄_symm` — `pentVar₃Mirror X Y Z W = (pentVar₄ X Y Z W)⁻¹`. The landed `pentVar₄_eq_var_pentRev_inv`
  (`BraidingUnitAgreeWeak/FullMateVarCommute`) writes `pentVar₄` as the (V2)(V4)-variant of `π•⁻¹` along the two whiskered inverse associators;
  `pentVar₃Mirror` is by definition the (V1)(V3)-variant of `π•` along the same two edges with the same unit and counit: the same three cells,
  inverted (coherence).
* `pentVar₃_eq_fullMate_pentRev_symm` — `pentVar₃ X Y Z W` is the inverse of the full reversal of the (V2)(V4)-variant of `π•⁻¹`; the right side is the
  BODY of `pentVar₄Mirror X Y Z W` (the head module defines `pentVar₄Mirror`, so a part module states the fact on the body: there it reads
  `(pentVar₄Mirror X Y Z W).symm = pentVar₃ X Y Z W`). Proof: the landed two-edge law `fullMate_varTgtLast_varTgtFirst` (the full reversal commutes
  with the edge reversals, `BraidingUnitAgreeWeak/FullMateVarCommute`) at the inverse equivalences `X ⊗ a• ⊣ X ⊗ a`, `a• ⊗ W ⊣ a ⊗ W`, `a• ⊣ a`,
  `a• ⊙ a• ⊣ a ⊙ a` and `Γ = π•⁻¹` — the mirror of the proof of `pentVar₄_eq_var_pentRev_inv` — turns the body into the (V2)(V4)-variant, along
  `X ⊗ a` and `a ⊗ W`, of the full reversal of `π•⁻¹`; that full reversal is `π⁻¹` by the landed round trip `pentRev_symm_eq_fullMate_mirror`
  (`ThreeBlockCells/PentRevOtherHandMirror`), after the re-nesting `fullMate_compUnit₂_assoc`; and the (V2)(V4)-variant of `π⁻¹` inverted is the
  (V1)(V3)-variant of `π`, which is `pentVar₃` by definition (coherence).

Sources: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex` l. 666-688 (reversing an edge), l. 1338-1507 (`π•`), l. 1752-1764 (`π_3`, `π_4`);
the statements are the agent's. Binder `[MonoidalBicategoryWeak B]`; namespace `Cattrace.BraidedMonoidalBicategory` (that of `pentVar₃Mirror`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Round trip of `π₄`**: the mirror of `π₃` is the inverse of `π₄`. Both are the reversal of `π•` (resp. `π•⁻¹`) along the edges `X ⊗ a•_{Y,Z,W}` and
`a•_{X,Y,Z} ⊗ W` with the counit `(whiskerLeftEquivUnit X η^a)⁻¹` and the unit `(whiskerRightEquivCounit ε^a W)⁻¹`: `pentVar₄_eq_var_pentRev_inv`
(`BraidingUnitAgreeWeak/FullMateVarCommute`), the definition of `pentVar₃Mirror`, coherence. -/
theorem pentVar₃Mirror_eq_pentVar₄_symm (X Y Z W : B) :
    pentVar₃Mirror X Y Z W = (pentVar₄ X Y Z W).symm := by
  rw [pentVar₄_eq_var_pentRev_inv]
  ext
  simp only [pentVar₃Mirror, varSrcLast, varSrcFirst, varTgtLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc]
  bicategory

/-- **Round trip of `π₃`**: `π₃` is the inverse of the full reversal of the (V2)(V4)-variant of `π•⁻¹` — of the body of `pentVar₄Mirror X Y Z W`
(`Weak/BlockBraidingTwoOpeningsMirror`), the mirror of `π₄`. The two-edge law `fullMate_varTgtLast_varTgtFirst` at the inverse equivalences, the
re-nesting `fullMate_compUnit₂_assoc`, the round trip `pentRev_symm_eq_fullMate_mirror` of the full mate, and the definition of `pentVar₃`. -/
theorem pentVar₃_eq_fullMate_pentRev_symm (X Y Z W : B) :
    pentVar₃ X Y Z W =
      (Iso.refl _ ≪⊗≫
        fullMate
          (compCounit₂
            (compCounit₂ (whiskerLeftEquivCounit X (assocCounit Y Z W))
              (compCounit₂ (assocUnit X Y (Z ⊗ W)).symm (assocUnit (X ⊗ Y) Z W).symm))
            (whiskerRightEquivCounit (assocCounit X Y Z) W))
          (assocCounit X (Y ⊗ Z) W).symm
          (varTgtLast (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
            (varTgtFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W).symm)) :
        (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≅ assoc X (Y ⊗ Z) W).symm := by
  -- the left triangles of the four inverse equivalences
  have hT₁ := whiskerLeftEquiv_assocInv_left_triangle X Y Z W
  have hT₂ := whiskerRightEquiv_assocInv_left_triangle X Y Z W
  have hTF := assocUnit_assocCounit_left_mirror W (Y ⊗ Z) X
  have hTG := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (assocCounit X Y (Z ⊗ W)).symm (assocUnit X Y (Z ⊗ W)).symm
    (assocCounit (X ⊗ Y) Z W).symm (assocUnit (X ⊗ Y) Z W).symm (assocUnit_assocCounit_left_mirror (Z ⊗ W) Y X)
    (assocUnit_assocCounit_left_mirror W Z (X ⊗ Y)))
  -- the whiskered units of the inverse equivalences, in the spelling of the variations
  have hL : whiskerLeftEquivUnit X (assocCounit Y Z W).symm = (whiskerLeftEquivCounit X (assocCounit Y Z W)).symm := by
    ext
    simp [whiskerLeftEquivCounit, whiskerLeftEquivUnit]
  have hR : whiskerRightEquivUnit (assocCounit X Y Z).symm W = (whiskerRightEquivCounit (assocCounit X Y Z) W).symm :=
    whiskerRightEquivUnit_symm_eq (assocCounit X Y Z) W
  -- the full reversal commutes with the two edge reversals
  have fmv := fullMate_varTgtLast_varTgtFirst (whiskerLeftEquivCounit X (assocCounit Y Z W)).symm
    (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm hT₁ (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
    (whiskerRightEquivUnit (assocUnit X Y Z) W).symm hT₂ (assocCounit X (Y ⊗ Z) W).symm (assocUnit X (Y ⊗ Z) W).symm hTF
    (compUnit₂ (assocCounit X Y (Z ⊗ W)).symm (assocCounit (X ⊗ Y) Z W).symm)
    (compCounit₂ (assocUnit X Y (Z ⊗ W)).symm (assocUnit (X ⊗ Y) Z W).symm) hTG (pentRev X Y Z W).symm
  -- the full reversal of `π•⁻¹` is `π⁻¹`
  have pm := pentRev_symm_eq_fullMate_mirror W Z Y X
  rw [hL, hR] at pm
  rw [fullMate_compUnit₂_assoc, ← pm] at fmv
  simp only [Iso.symm_symm_eq] at fmv
  rw [fmv]
  ext
  simp only [pentVar₃, varSrcLast, varSrcFirst, varTgtLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
