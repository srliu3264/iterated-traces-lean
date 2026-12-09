import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevOtherHandMirror
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# The pentagonator `π` is the full reversal of `pentRev` — the mirror twin of the DEFINITION of `pentRev`

Generic brick for the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02). `pentRev X Y Z W` is DEFINED
(`Weak/Basic.lean` l. 215) as `α⁻¹ ≪≫ fullMate ε_P η_Q (pentagonator X Y Z W)`, the full reversal of `π` along the equivalences `a ⊣ a•`; a lower
proof may therefore unfold it — RB's `strandSlideAssoc_open₁` (lower `BrickStrandSlideAM1`: the cell `(pentRev X P Q T)⁻¹` written as three inverse
counits, a variation of `π⁻¹` and one unit removal) does, by `simp only [pentRev, fullMate, …]`. The letterwise mirror of such a proof needs the
letterwise mirror of the definition (`pentRev X Y Z W ↔ pentagonator W Z Y X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`), and in the mirror that is a THEOREM: `pentagonator`
is primitive. It is the statement below: `π = pentagonator W Z Y X` is `α⁻¹` followed by the full reversal of `π• = pentRev W Z Y X` along the
equivalences `a• ⊣ a` (counits `(assocUnit …)⁻¹`, units `(assocCounit …)⁻¹`), with the counit of the three-letter composite and the unit of the
two-letter composite — the same hand as the definition, where `pentRev_symm_eq_fullMate_mirror` (`ThreeBlockCells/PentRevOtherHandMirror`) is the
other hand.

**Proof.** A corollary of the other hand: `pentRev_symm_eq_fullMate_mirror X Y Z W` says `π⁻¹ = fullMate ε_{Q•} η_{P•} (π•)⁻¹ ≪≫ α`; inverting both
sides, `π = α⁻¹ ≪≫ (fullMate ε_{Q•} η_{P•} (π•)⁻¹)⁻¹`, and the inverse law of the full reversal (`fullMate_symm`,
`BraidingUnitAgreeWeak/FullMateVarCommute`) turns the inverse of the full reversal of `(π•)⁻¹` into the full reversal of `π•` with the counit of
`P•` and the unit of `Q•`. Its two hypotheses are the left triangles of the composites `Q• = a•_{W,Z,Y⊗X} ⊙ a•_{W⊗Z,Y,X}` and
`P• = (W ⊗ a•_{Z,Y,X}) ⊙ a•_{W,Z⊗Y,X} ⊙ (a•_{W,Z,Y} ⊗ X)`: `compUnit₂_leftZigzag` (once, resp. twice) on the landed mirror triangles
`assocUnit_assocCounit_left_mirror`, `whiskerRightEquiv_assocUnit_assocCounit_left_mirror`, `whiskerLeftEquiv_assocUnit_assocCounit_left_mirror`
(`ThreeBlockCells/AssocEquivTrianglesMirror`), as in CA's proof of the other hand.

Searched before stating (2026-12-02): `grep -rn "theorem .*pentagonator\|theorem pentRev_.*eq"` over `lean/Cattrace` — the landed forms are the other
hand (KT's lemma and its mirror), UE's demate forms (`pentRev_demate`, `pentRev_demate_mirror`), single variations (`pentagonator_inv_eq_varSrcLast_counit`,
`pentagonator_inv_eq_shiftMirror`, …) and the pentagon-cell forms; none states `π` as the full reversal of `pentRev`. Name: 0 hits in `lean/Cattrace`.
Binder `[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory` (those of the other-hand lemma).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`π` is the full reversal of `pentRev`** (the letterwise mirror of the definition of `pentRev X Y Z W`, at the same argument list):
`pentagonator W Z Y X` is the associator that left-nests `(a ⊗ X) ⊙ a ⊙ (W ⊗ a)` followed by the full reversal of `pentRev W Z Y X` along the counit of
`(W ⊗ a•_{Z,Y,X}) ⊙ a•_{W,Z⊗Y,X} ⊙ (a•_{W,Z,Y} ⊗ X)` and the unit of `a•_{W,Z,Y⊗X} ⊙ a•_{W⊗Z,Y,X}` (the equivalences `a• ⊣ a`: counits `(assocUnit …)⁻¹`,
units `(assocCounit …)⁻¹`). From the other hand `pentRev_symm_eq_fullMate_mirror` and the inverse law `fullMate_symm`. -/
theorem pentagonator_eq_fullMate_pentRev (X Y Z W : B) :
    pentagonator W Z Y X =
      (α_ (assoc W Z Y ⊗ₘ 𝟙 X) (assoc W (Z ⊗ Y) X) (𝟙 W ⊗ₘ assoc Z Y X)).symm ≪≫
        fullMate
          (compCounit₂ (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))
            (compCounit₂ ((assocUnit W (Z ⊗ Y) X).symm) (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X)))
          (compUnit₂ ((assocCounit W Z (Y ⊗ X)).symm) ((assocCounit (W ⊗ Z) Y X).symm))
          (pentRev W Z Y X) := by
  -- the left triangle of `Q• = a•_{W,Z,Y⊗X} ⊙ a•_{W⊗Z,Y,X}`
  have triQ := (leftZigzag_eq_explicit _ _).symm.trans
    (compUnit₂_leftZigzag ((assocCounit W Z (Y ⊗ X)).symm)
      ((assocUnit W Z (Y ⊗ X)).symm) ((assocCounit (W ⊗ Z) Y X).symm) ((assocUnit (W ⊗ Z) Y X).symm)
      (assocUnit_assocCounit_left_mirror (Y ⊗ X) Z W) (assocUnit_assocCounit_left_mirror X Y (W ⊗ Z)))
  -- the left triangle of `a•_{W,Z⊗Y,X} ⊙ (a•_{W,Z,Y} ⊗ X)`, then of `P• = (W ⊗ a•_{Z,Y,X}) ⊙ a•_{W,Z⊗Y,X} ⊙ (a•_{W,Z,Y} ⊗ X)`
  have tri₂ := (leftZigzag_eq_explicit _ _).symm.trans
    (compUnit₂_leftZigzag ((assocCounit W (Z ⊗ Y) X).symm) ((assocUnit W (Z ⊗ Y) X).symm)
      (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X) (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X)
      (assocUnit_assocCounit_left_mirror X (Z ⊗ Y) W) (whiskerLeftEquiv_assocUnit_assocCounit_left_mirror X Y Z W))
  have triP := (leftZigzag_eq_explicit _ _).symm.trans
    (compUnit₂_leftZigzag (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm))
      (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))
      (compUnit₂ ((assocCounit W (Z ⊗ Y) X).symm) (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X))
      (compCounit₂ ((assocUnit W (Z ⊗ Y) X).symm) (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X))
      (whiskerRightEquiv_assocUnit_assocCounit_left_mirror X Y Z W) tri₂)
  -- the inverse law: the inverse of the full reversal of `(π•)⁻¹` (counit of `Q•`, unit of `P•`) is the full reversal of `π•` (counit of `P•`, unit of `Q•`)
  have h := BraidedMonoidalBicategory.fullMate_symm
    (compUnit₂ ((assocCounit W Z (Y ⊗ X)).symm) ((assocCounit (W ⊗ Z) Y X).symm))
    (compCounit₂ ((assocUnit W Z (Y ⊗ X)).symm) ((assocUnit (W ⊗ Z) Y X).symm)) triQ
    (compUnit₂ (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm))
      (compUnit₂ ((assocCounit W (Z ⊗ Y) X).symm) (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X)))
    (compCounit₂ (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))
      (compCounit₂ ((assocUnit W (Z ⊗ Y) X).symm) (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X))) triP
    (pentRev W Z Y X).symm
  rw [Iso.symm_symm_eq] at h
  -- the other hand, inverted
  have key := congrArg Iso.symm (pentRev_symm_eq_fullMate_mirror X Y Z W)
  rw [Iso.symm_symm_eq, Iso.trans_symm, h] at key
  exact key

end Cattrace.MonoidalBicategory
