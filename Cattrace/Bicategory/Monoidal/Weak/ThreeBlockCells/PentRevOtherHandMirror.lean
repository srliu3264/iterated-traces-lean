import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevOtherHand
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevDemateMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevAssocDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# The other hand of the pentagonator `π` — the mirror twin of `pentRev_symm_eq_fullMate`

Generic brick for the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; STATEMENT FROZEN, proof on loan).
KT's `pentRev_symm_eq_fullMate X Y Z W` (`ThreeBlockCells/PentRevOtherHand`) says that `(pentRev X Y Z W)⁻¹` is the full reversal of
`(pentagonator X Y Z W)⁻¹` with the counit of the two-letter composite and the unit of the three-letter composite; it is used once, in the last
square (B7) of `strandSlideAssocInv_eq_vmate` (lower `BrickStrandSlideAiMate`: the slide cell of type A′ is the vertical mate of the slide cell of
type A). The mirror node needs the letterwise mirror of that square — the slide cell of a RIGHT strand across `a` is the vertical mate of its slide
cell across `a•` —, whose last square needs the statement below: the letterwise mirror of KT's statement at the same argument list
(`pentRev X Y Z W ↔ pentagonator W Z Y X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`,
`whiskerLeftEquivUnit X η ↔ whiskerRightEquivUnit ηᵐ X`, `a ↔ a•` with the tensor factors reversed).

It is NOT a transcription of KT's proof: `pentRev` is DEFINED as the full reversal of `pentagonator` (`Weak/Basic.lean` l. 215, along `a ⊣ a•`), so
KT's lemma is the inverse law `fullMate_symm` applied to that definition; here the roles are exchanged — the primitive cell `pentagonator` is to be
recovered from `pentRev` by a full reversal along `a• ⊣ a` (units `(assocCounit …)⁻¹`, counits `(assocUnit …)⁻¹`): the round trip of `fullMate`.

**Proof (in words).** Write `P = (a_{W,Z,Y} ⊗ X) ⊙ a_{W,Z⊗Y,X} ⊙ (W ⊗ a_{Z,Y,X})` and `Q = a_{W⊗Z,Y,X} ⊙ a_{W,Z,Y⊗X}` for the two sides of
`π = pentagonator W Z Y X : P ≅ Q`, and `P•`, `Q•` for the composites of the inverse letters, so that `π• = pentRev W Z Y X : P• ≅ Q•`. The claim is
`π⁻¹ = fullMate ε_{Q•} η_{P•} (π•)⁻¹ ≪≫ α`, where `ε_{Q•} : Q ⊙ Q• ≅ 𝟙` and `η_{P•} : 𝟙 ≅ P• ⊙ P` are the composite counit and unit of the
equivalences `a• ⊣ a` (`compCounit₂` of `(assocUnit …)⁻¹`, right-nested `compUnit₂` of `(assocCounit …)⁻¹` and their whiskered forms).
(1) Both sides are isomorphisms `Q ≅ P`; by `demate_injective` (`ThreeBlockCells/PentRevAssocDemate` l. 86, with the unit and counit of
`Q• ⊣ Q` and its left triangle; this is how `fullMate_symm`, `BraidingUnitAgreeWeak/FullMateVarCommute` l. 202, is proved) it suffices that they
agree after whiskering by `Q•` and removing `Q• ⊙ Q` — the demate.
(2) The demate of the right side is `(π•)⁻¹ ▷ P` followed by `η_{P•}⁻¹`: `fullMate_whiskerLeft_demate'`
(`BraidingUnitAgreeWeak/TriangleKitLean` l. 81) at `Γ = (π•)⁻¹`, with the left triangle of `Q• ⊣ Q`.
(3) The demate of the left side, `Q• ◁ π` followed by the inverse unit of `Q• ⊣ Q`, is the same cell: this is UE's landed
`pentRev_demate_mirror X Y Z W` (`ThreeBlockCells/PentRevDemateMirror`), read from right to left — its two unit words are exactly
`compUnit₂ (assocCounit W Z (Y ⊗ X)).symm (assocCounit (W ⊗ Z) Y X).symm` and the right-nested `compUnit₂` of this statement.
(4) The left triangles of the composites: `compUnit₂_leftZigzag` (twice for `P•`) from the landed mirror triangles
`assocUnit_assocCounit_left_mirror`, `whiskerLeftEquiv_assocUnit_assocCounit_left_mirror`, `whiskerRightEquiv_assocUnit_assocCounit_left_mirror`
(`ThreeBlockCells/AssocEquivTrianglesMirror`), brought to the `η.hom ▷ e ≫ α ≫ e ◁ ε.hom` form by `leftZigzag_eq_explicit` as in KT's proof; the
associator `α` at the end re-nests `(P₁ ⊙ P₂) ⊙ P₃` and is coherence.
Alternative: prove the round trip once for variable 1-cells (`fullMate (ηF)⁻¹ (εG)⁻¹ (fullMate εF ηG Γ)⁻¹ = Γ⁻¹` under the left triangles of `F`
and `G`, a twin of `fullMate_symm`) and instantiate; with KT's lemma itself the statement then follows by `Iso.ext` and coherence.

Searched before stating (2026-12-02): `grep -rn "fullMate"` over `lean/Cattrace` and `grep -rln "OtherHand\|pentagonator_symm_eq\|symm_eq_fullMate"` over
`lean/.sandbox/G2`, `G3`, `G4` — no statement of this fact; the hits are KT's lemma, its uses (lower `BrickStrandSlideAiMate`, G2 hand tx), UE's
demate form (step (3)) and PX's bridges for `pentVar₁` (`Weak/PentVarOneMirrorBridge`, whose generic lemma is private). Imports: the stub imports
only what the STATEMENT needs (it is typechecked in G1's mirror, which does not hold `ThreeBlockCells/PentRevDemateMirror` before the next green
build); the proof adds `ThreeBlockCells.PentRevDemateMirror`, `ThreeBlockCells.PentRevAssocDemate`, `ThreeBlockCells.AssocEquivTrianglesMirror`. Binder
`[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory` (those of KT's lemma).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The demate swapped (generic): if the demate of `π` along `Q•` is `π•⁻¹ ▷ P` followed by the inverse unit of `P•` (UE's
`pentRev_demate_mirror`, with the re-nesting `a : P' ≅ P` written out), then the demate of `π⁻¹ ≫ a⁻¹` along `P•` is `π• ▷ Q` followed by
the inverse unit of `Q•`: insert `π• ▷ P ≫ π•⁻¹ ▷ P`, use the hypothesis, exchange `P• ◁ π⁻¹` with `π• ▷ P`, cancel `Q• ◁ (π⁻¹ ≫ π)`. -/
private theorem pentRev_symm_eq_fullMate_mirror_demate_swap {C : Type u} [Bicategory.{w, v} C] {X₀ Y₀ : C} {P P' Q : X₀ ⟶ Y₀}
    {Pd Qd : Y₀ ⟶ X₀} (π : P ≅ Q) (πd : Pd ≅ Qd) (a : P' ≅ P) (ηQ : 𝟙 Y₀ ≅ Qd ≫ Q) (ηP : 𝟙 Y₀ ≅ Pd ≫ P')
    (hU : Qd ◁ π.hom ≫ ηQ.inv = πd.inv ▷ P ≫ Pd ◁ a.inv ≫ ηP.inv) :
    Pd ◁ (π.inv ≫ a.inv) ≫ ηP.inv = πd.hom ▷ Q ≫ ηQ.inv := by
  calc Pd ◁ (π.inv ≫ a.inv) ≫ ηP.inv
      = Pd ◁ π.inv ≫ (πd.hom ▷ P ≫ πd.inv ▷ P) ≫ Pd ◁ a.inv ≫ ηP.inv := by
        simp only [hom_inv_whiskerRight, Category.id_comp, whiskerLeft_comp, Category.assoc]
    _ = Pd ◁ π.inv ≫ πd.hom ▷ P ≫ Qd ◁ π.hom ≫ ηQ.inv := by
        simp only [Category.assoc]
        rw [← hU]
    _ = (Pd ◁ π.inv ≫ πd.hom ▷ P) ≫ Qd ◁ π.hom ≫ ηQ.inv := by simp only [Category.assoc]
    _ = (πd.hom ▷ Q ≫ Qd ◁ π.inv) ≫ Qd ◁ π.hom ≫ ηQ.inv := by rw [whisker_exchange]
    _ = πd.hom ▷ Q ≫ ηQ.inv := by simp only [Category.assoc, whiskerLeft_inv_hom_assoc]

/-- **The other hand of `π`** (the letterwise mirror of KT's `pentRev_symm_eq_fullMate X Y Z W` at the same arguments): `(pentagonator W Z Y X)⁻¹` is
the full reversal of `(pentRev W Z Y X)⁻¹` along the counit of `a•_{W,Z,Y⊗X} ⊙ a•_{W⊗Z,Y,X}` and the unit of
`(W ⊗ a•_{Z,Y,X}) ⊙ a•_{W,Z⊗Y,X} ⊙ (a•_{W,Z,Y} ⊗ X)` (the equivalences `a• ⊣ a`: counits `(assocUnit …)⁻¹`, units `(assocCounit …)⁻¹`), followed by the
associator that right-nests `((a ⊗ X) ⊙ a) ⊙ (W ⊗ a)`. Proof in words: module docstring. -/
theorem pentRev_symm_eq_fullMate_mirror (X Y Z W : B) :
    (pentagonator W Z Y X).symm =
      fullMate (compCounit₂ ((assocUnit W Z (Y ⊗ X)).symm) ((assocUnit (W ⊗ Z) Y X).symm))
          (compUnit₂ (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm))
            (compUnit₂ ((assocCounit W (Z ⊗ Y) X).symm) (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X)))
          (pentRev W Z Y X).symm ≪≫
        α_ (assoc W Z Y ⊗ₘ 𝟙 X) (assoc W (Z ⊗ Y) X) (𝟙 W ⊗ₘ assoc Z Y X) := by
  -- the left triangle of `Q• = a•_{W,Z,Y⊗X} ⊙ a•_{W⊗Z,Y,X}` (equivalences `a• ⊣ a`), from the landed mirror triangles
  have triQ := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag ((assocCounit W Z (Y ⊗ X)).symm)
    ((assocUnit W Z (Y ⊗ X)).symm) ((assocCounit (W ⊗ Z) Y X).symm) ((assocUnit (W ⊗ Z) Y X).symm)
    (assocUnit_assocCounit_left_mirror (Y ⊗ X) Z W) (assocUnit_assocCounit_left_mirror X Y (W ⊗ Z)))
  -- (2) the demate of the full mate along `P•`: `π• ▷ Q` followed by the inverse unit of `Q•`
  have key := fullMate_whiskerLeft_demate' (compCounit₂ ((assocUnit W Z (Y ⊗ X)).symm) ((assocUnit (W ⊗ Z) Y X).symm))
    (compUnit₂ (assocCounit W Z (Y ⊗ X)).symm (assocCounit (W ⊗ Z) Y X).symm)
    (compUnit₂ (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm))
      (compUnit₂ ((assocCounit W (Z ⊗ Y) X).symm) (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X)))
    triQ (pentRev W Z Y X).symm
  -- (1) + (3): `π⁻¹ ≫ α⁻¹` has the same demate (UE's `pentRev_demate_mirror`, swapped), so it is the full mate
  have h : (pentagonator W Z Y X).inv ≫ (α_ (assoc W Z Y ⊗ₘ 𝟙 X) (assoc W (Z ⊗ Y) X) (𝟙 W ⊗ₘ assoc Z Y X)).inv =
      (fullMate (compCounit₂ ((assocUnit W Z (Y ⊗ X)).symm) ((assocUnit (W ⊗ Z) Y X).symm))
        (compUnit₂ (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm))
          (compUnit₂ ((assocCounit W (Z ⊗ Y) X).symm) (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X)))
        (pentRev W Z Y X).symm).hom := by
    apply demate_injective (compUnit₂ (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm))
          (compUnit₂ ((assocCounit W (Z ⊗ Y) X).symm) (whiskerRightEquivUnit ((assocCounit W Z Y).symm) X)))
      (compCounit₂ (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))
        (compCounit₂ ((assocUnit W (Z ⊗ Y) X).symm) (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X)))
    rw [← key]
    refine pentRev_symm_eq_fullMate_mirror_demate_swap (pentagonator W Z Y X) (pentRev W Z Y X) (α_ (assoc W Z Y ⊗ₘ 𝟙 X) (assoc W (Z ⊗ Y) X) (𝟙 W ⊗ₘ assoc Z Y X)) _ _ ?_
    calc _ = (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ◁ (pentagonator W Z Y X).hom ⊗≫
            (compUnit₂ (assocCounit W Z (Y ⊗ X)).symm (assocCounit (W ⊗ Z) Y X).symm).inv := by bicategory
      _ = (pentRev W Z Y X).inv ▷ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⊗≫
            (compUnit₂ (whiskerLeftEquivUnit W (assocCounit Z Y X).symm)
              (compUnit₂ (assocCounit W (Z ⊗ Y) X).symm (whiskerRightEquivUnit (assocCounit W Z Y).symm X))).inv :=
          pentRev_demate_mirror X Y Z W
      _ = _ := by bicategory
  ext
  simp only [Iso.symm_hom, Iso.trans_hom]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Cattrace.MonoidalBicategory
