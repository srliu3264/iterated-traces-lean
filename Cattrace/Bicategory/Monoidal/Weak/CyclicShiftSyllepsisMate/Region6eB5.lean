import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit2
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6e, brick (B5) of the lower mate identity: M's opening of `P` by `S_{Z,S,R'}` is node G′'s first stage

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's DESIGN57.md §7.4.1 (B5), §7.4.3 step 6e₄).
Letters `Z = R ⊗ S'`, `Q = S ⊗ R'`, `W = R' ⊗ R`, `V = S' ⊗ S`; `P = cyclicShift R R' S S' = a•_{Z,S,R'} ⊙ b_{Z⊗S,R'} ⊙ a•_{R',Z,S} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}`,
`T = (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}` its tail. The brick compares the two openings of `P`'s block braiding `b_{Z⊗S,R'}` into the hexagon
`S_{Z,S,R'}`:

* M's (the node's L2, `Region6b`/`Region6e2`: the cell whose inverse closes `P` in `cyclicShiftLambdaLCore`), named here
  `cyclicShiftOpenP R R' S S' : P ≅ a•_{Z,S,R'} ⊙ a_{Z,S,R'} ⊙ hexSTgt Z S R' ⊙ T` — `varSrcFirst η⁻¹_{Z,S,R'} (hexS Z S R')` in `P`'s frame:
  `η_{Z,S,R'}` inserted after `P`'s first letter, then `S_{Z,S,R'}` on `a•_{Z,S,R'} ⊙ b_{Z⊗S,R'} ⊙ a•_{R',Z,S}`;
* node G′'s (`Weak/BlockStrandTwoOpenings`): `cyclicShiftFramedLast R R' S S'` (Region5a: R0⁻¹, R1⁻¹, `η_{R,V,R'}`, R3, `ε⁻¹_{W,S',S}`) then
  the first stage `blockStrandFramedToHex R S' S R'` of `blockStrandFramedToHalf` — its cells L1–L4: `π•⁻¹_{R',R,S',S}`, `b_{(a•_{R,S',S},U_{R'})}⁻¹`,
  `π•_{R,S',S,R'}`, `S_{Z,S,R'}` — in the frame `a_{R,S',Q} ◁ − ▷ a_{W,S',S}`, landing in `a_{R,S',Q} ⊙ a•_{R,S',Q} ⊙ hexSTgt Z S R' ⊙ T`.

CLAIM `cyclicShiftOpenP_eq_blockStrandFramedToHex`: the two differ by the two UNIT cells `η⁻¹_{R,S',Q}` and `ε⁻¹_{Z,S,R'}` in front of
`hexSTgt Z S R' ⊙ T` and by nothing else: `FramedLast ; L1 ; L2 ; L3 = η_{R,S',Q} ▷ P`. The content is the variation calculus of the two
pentagonators and of the braiding's naturality at `a_{R,S',S}`, in three sub-bricks:

* (T, tail) `cyclicShiftPentR0_symm_pentRev_symm`: R0⁻¹, `ε⁻¹_{W,S',S}`, L1 = `π•⁻¹_{R',R,S',S}` on `P`'s tail is the insertion of the unit of
  `R' ⊗ a_{R,S',S}` (`whiskerLeftEquivUnit R' η_{R,S',S}`) in front of the tail — `cyclicShiftPentR0` is `π_{R',R,S',S}` by (V1), (V1), (V4),
  `pentRev R' R S' S` its full mate; proof: `fullMate_whiskerLeft_unit_demate` (StageUnit2) at `pentRev`'s `fullMate` (with `π⁻¹ ▷ G''`
  cancelled: `F₀ ◁ π• ; π ▷ G'' = ηF⁻¹ ; ηG''`), the inverse right triangles of `a_{R',Z,S}` and `a_{R',R,S'} ⊗ S`
  (`left_triangle_inv_of_left`), the left triangle of `a_{W,S',S}`, five pinned interchanges;
* (B, braiding) `braidNat_symm_braidNat_inv_symm` (generic): `b_{(e,U_W)}⁻¹ ▷ (W ⊗ e') ; (e ⊗ W) ◁ b_{(e',U_W)}⁻¹ = b ◁ η⁻¹_{W⊗e} ; η_{e⊗W} ▷ b`
  for an adjoint equivalence `e ⊣ e'` — from `braidNat_inv_eq_vmate_snd_weak` (the mirror Region5t), `vmate_inv`, the left triangle of
  `e ⊗ W`, two interchanges, one cancellation;
* (H, head) `cyclicShiftPentR3_pentRev`: the units of `a_{R,S',S} ⊗ R'`, `a_{R,V,R'}`, then R3 = `cyclicShiftPentR3 S S' R R'` (`π_{R,S',S,R'}`
  by (V2), (V3)), then L3 = `pentRev R S' S R'` on `a•_{Z,S,R'}` is `η_{R,S',Q} ▷ a•_{Z,S,R'}` — proof: `pentRev_demate R S' S R'`
  (the three insertions are its `ηF`), two interchanges (`ε_{Z,S,R'}` past `pentRev`, then past `η_{R,S',Q}`), the right triangle of `a_{Z,S,R'}`.

Then the brick: two interchanges put the T-block and L2 next to their partners, (T), (B) and (H) rewrite, the unit pairs cancel
(`η_{R,S',Q}` after one more interchange past `S_{Z,S,R'}`), and the remaining `ε⁻¹_{Z,S,R'}`, interchanged before `S_{Z,S,R'}`, is
`a•_{Z,S,R'} ◁ η_{Z,S,R'}` by the inverse right triangle of `a_{Z,S,R'}` (`left_triangle_inv_of_left`): four interchanges in all.

`blockStrandFramedToHex X Y Z W` (L1–L4) and `blockStrandHexToHalf X Y Z W` (L5–L6, the frame moves after the hexagon) split G′'s
`blockStrandFramedToHalf X Y Z W` (`blockStrandFramedToHalf_eq_hex`), so that CS's 6e₄ reaches `blockStrandOpenAssoc` by
`blockStrandOpenAssoc = blockStrandFramedToHalf ≪≫ second stage` (its definition).

(B6) is this brick at the letters `(S, S', R, R')`: `cyclicShiftOpenP S S' R R'` is Θ's L2' (`Region6d`'s `cyclicShiftThetaLStrand`,
`varSrcFirst η⁻¹_{Q,R,S'} (hexS Q R S')`) in `P'`'s frame, against `cyclicShiftFramedLast S S' R R' ≪≫ a ◁ blockStrandFramedToHex S R' R S' ▷ a`.

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eB5.lean`): atom map as in 6a–6e₂; `hexS ↦ hexR`, `assocUnit ↔ assocCounit`,
left ↔ right whiskering, `varSrcFirst ↦ varSrcLast`; `pentRev` stays (BB's caveat of 6e₂: the mirror's R0/R3 are built from `pentRev` where the
upper chain's are mates of `π`; (T) and (H) then compare `pentRev` with variations of `pentRev`, through `fullMate_symm`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

section FirstStage

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- Node G′'s first stage up to the hexagon: the cells L1–L4 of `blockStrandFramedToHalf X Y Z W` — `π•⁻¹_{W,X,Y,Z}`, the naturality of `b` at
`(a•_{X,Y,Z}, U_W)` inverted, `π•_{X,Y,Z,W}`, `S_{X⊗Y,Z,W}` — from the framed braiding to `a•_{X,Y,Z⊗W} ⊙ hexSTgt (X⊗Y) Z W ⊙ (a•_{W,X,Y} ⊗ Z)`. -/
def blockStrandFramedToHex (X Y Z W : B) :
    blockStrandFramed X Y Z W ≅ assocInv X Y (Z ⊗ W) ≫ hexSTgt (X ⊗ Y) Z W ≫ (assocInv W X Y ⊗ₘ 𝟙 Z) :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W)
      (pentRev W X Y Z).symm ≪⊗≫
    -- L2
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W)
      (whiskerRightIso (braidNat (assocInv X Y Z) (𝟙 W)).symm
        (assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    -- L3
    whiskerRightIso (pentRev X Y Z W)
      (braid ((X ⊗ Y) ⊗ Z) W ≫ assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv X Y (Z ⊗ W))
      (whiskerRightIso (hexS (X ⊗ Y) Z W) (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫
    Iso.refl _

/-- The frame moves after the hexagon: the cells L5–L6 of `blockStrandFramedToHalf X Y Z W` — the unit constraint and the inverse naturality of
`a•` at `(U_X, U_Y, b_{Z,W})`, `π•⁻¹_{X,Y,W,Z}` — from `a•_{X,Y,Z⊗W} ⊙ hexSTgt (X⊗Y) Z W ⊙ (a•_{W,X,Y} ⊗ Z)` to `blockStrandHalf X Y Z W`. -/
def blockStrandHexToHalf (X Y Z W : B) :
    assocInv X Y (Z ⊗ W) ≫ hexSTgt (X ⊗ Y) Z W ≫ (assocInv W X Y ⊗ₘ 𝟙 Z) ≅ blockStrandHalf X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- L5
    whiskerRightIso
      (whiskerLeftIso (assocInv X Y (Z ⊗ W)) (tensorIdLeft X Y (braid Z W)).symm ≪≫
        (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).symm)
      (assocInv (X ⊗ Y) W Z ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- L6
    whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))
      (whiskerRightIso (pentRev X Y W Z).symm
        ((braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    Iso.refl _

/-- `blockStrandFramedToHalf` is its first stage followed by the frame moves (the same six cells; coherence). -/
theorem blockStrandFramedToHalf_eq_hex (X Y Z W : B) :
    blockStrandFramedToHalf X Y Z W = blockStrandFramedToHex X Y Z W ≪≫ blockStrandHexToHalf X Y Z W := by
  ext
  simp only [blockStrandFramedToHalf, blockStrandFramedToHex, blockStrandHexToHalf, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end FirstStage

section BraidNatInverse

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- (B) The braiding's square at `e` inverted, then its square at the adjoint inverse `e'` inverted (second slot `U_W`), is the exchange of the
unit pairs: `b_{(e,U_W)}⁻¹ ▷ (W ⊗ e') ; (e ⊗ W) ◁ b_{(e',U_W)}⁻¹ = b_{Y,W} ◁ η⁻¹_{W⊗e} ; η_{e⊗W} ▷ b_{Y,W}` — `braidNat_inv_eq_vmate_snd_weak`
unfolded (`vmate_inv`), the left triangle of `e ⊗ U_W` (`whiskerRightEquiv_left_triangle`), one interchange, `b_{(e,U_W)}` against its inverse. -/
theorem braidNat_symm_braidNat_inv_symm (W : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (ηe : 𝟙 Y ≅ e ≫ e')
    (εe : e' ≫ e ≅ 𝟙 Y') (tri : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (braidNat e (𝟙 W)).symm (𝟙 W ⊗ₘ e') ≪⊗≫
        whiskerLeftIso (e ⊗ₘ 𝟙 W) (braidNat e' (𝟙 W)).symm ≪⊗≫ Iso.refl _ :
      braid Y W ≫ (𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e') ≅ (e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) =
      whiskerLeftIso (braid Y W) (whiskerLeftEquivUnit W ηe).symm ≪⊗≫
        whiskerRightIso (whiskerRightEquivUnit ηe W) (braid Y W) ≪⊗≫ Iso.refl _ := by
  -- `b_{(e',U_W)}` as the vertical mate of `b_{(e,U_W)}` (BB's mirror Region5t), and the left triangle of `e ⊗ U_W`
  have hv := braidNat_inv_eq_vmate_snd_weak W ηe εe tri
  have htri := whiskerRightEquiv_left_triangle ηe εe tri W
  have hε : (e ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit εe W).inv =
      (ρ_ (e ⊗ₘ 𝟙 W)).hom ≫ (λ_ (e ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivUnit ηe W).hom ▷ (e ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono ((e ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit εe W).hom), whiskerLeft_inv_hom]
    calc 𝟙 ((e ⊗ₘ 𝟙 W) ≫ 𝟙 (Y' ⊗ W)) = (ρ_ _).hom ≫ (λ_ _).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) := by simp
      _ = (ρ_ _).hom ≫ (λ_ _).inv ≫ ((whiskerRightEquivUnit ηe W).hom ▷ (e ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
            (e ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit εe W).hom) := by rw [htri]
      _ = _ := by simp
  ext
  rw [hv]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, vmate_inv]
  calc _ = 𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e')) ⊗≫ (braidNat e (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ e') ⊗≫
        ((e ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit εe W).inv) ▷ (braid Y' W ≫ (𝟙 W ⊗ₘ e')) ⊗≫
        ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W)) ◁ ((braidNat e (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ e')) ⊗≫
        ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) ◁ (whiskerLeftEquivUnit W ηe).inv ⊗≫ 𝟙 ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) := by
        bicategory
    -- the left triangle of `e ⊗ U_W`: `(e ⊗ W) ◁ ε⁻¹ = η ▷ (e ⊗ W)`
    _ = 𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e')) ⊗≫
        (𝟙 (Y ⊗ W) ◁ ((braidNat e (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ e')) ≫ (whiskerRightEquivUnit ηe W).hom ▷ (((e ⊗ₘ 𝟙 W) ≫ braid Y' W) ≫ (𝟙 W ⊗ₘ e'))) ⊗≫
        ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W)) ◁ ((braidNat e (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ e')) ⊗≫
        ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) ◁ (whiskerLeftEquivUnit W ηe).inv ⊗≫ 𝟙 ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) := by
        rw [hε]; bicategory
    -- the unit passes `b_{(e,U_W)}⁻¹`
    _ = 𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e')) ⊗≫ (whiskerRightEquivUnit ηe W).hom ▷ (braid Y W ≫ (𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e')) ⊗≫
        ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W)) ◁ ((braidNat e (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ e') ≫ (braidNat e (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ e')) ⊗≫
        ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) ◁ (whiskerLeftEquivUnit W ηe).inv ⊗≫ 𝟙 ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) := by
        rw [whisker_exchange (whiskerRightEquivUnit ηe W).hom ((braidNat e (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ e'))]; bicategory
    _ = 𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e')) ⊗≫
        ((whiskerRightEquivUnit ηe W).hom ▷ (braid Y W ≫ ((𝟙 W ⊗ₘ e) ≫ (𝟙 W ⊗ₘ e'))) ≫ ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W)) ◁ (braid Y W ◁ (whiskerLeftEquivUnit W ηe).inv)) ⊗≫
        𝟙 ((e ⊗ₘ 𝟙 W) ≫ (e' ⊗ₘ 𝟙 W) ≫ braid Y W) := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]; bicategory
    -- the two unit cells act on disjoint factors
    _ = _ := by
        rw [← whisker_exchange (whiskerRightEquivUnit ηe W).hom (braid Y W ◁ (whiskerLeftEquivUnit W ηe).inv)]; bicategory

end BraidNatInverse

section Brick

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- M's opening of `P = cyclicShift R R' S S'` by the node's L2, `S_{Z,S,R'}` (`Z = R ⊗ S'`), in `P`'s frame: `η_{Z,S,R'}` inserted after `P`'s
first letter `a•_{Z,S,R'}`, then the hexagon on `a•_{Z,S,R'} ⊙ b_{Z⊗S,R'} ⊙ a•_{R',Z,S}` — `varSrcFirst η⁻¹_{Z,S,R'} (hexS Z S R')` whiskered by
`a•_{Z,S,R'}` and by `P`'s tail. Its inverse is the cell L2⁻¹ of `cyclicShiftLambdaLSlide` (Region6b) and of `cyclicShiftLambdaLCore` (Region6e2);
at the letters `(S, S', R, R')` it is Θ's L2' (Region6d, `cyclicShiftThetaLStrand`) in `P'`'s frame. -/
def cyclicShiftOpenP (R R' S S' : B) :
    cyclicShift R R' S S' ≅
      assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
        assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R')
      (whiskerRightIso (varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R'))
        ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- (T) On `P`'s tail `a•_{R',Z,S} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}`: R0⁻¹ (`cyclicShiftPentR0 S S' R R'` inverted), the insertion of
`ε⁻¹_{W,S',S}`, then L1 = `π•⁻¹_{R',R,S',S}` is the insertion of the unit of `R' ⊗ a_{R,S',S}` in front of the tail. Both `cyclicShiftPentR0`
((V1), (V1), (V4) of `π_{R',R,S',S}`) and `pentRev R' R S' S` (its full mate) are mates of the same pentagonator. -/
theorem cyclicShiftPentR0_symm_pentRev_symm (R R' S S' : B) :
    ((cyclicShiftPentR0 S S' R R').symm ≪⊗≫
        whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) (assocCounit (R' ⊗ R) S' S).symm ≪⊗≫
        whiskerLeftIso (𝟙 R' ⊗ₘ assoc R S' S)
          (whiskerRightIso (pentRev R' R S' S).symm (assoc (R' ⊗ R) S' S)) ≪⊗≫ Iso.refl _ :
      assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅
        (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
          assoc (R' ⊗ R) S' S) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S' S))
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫ Iso.refl _ := by
  -- the left triangle of `F₀ = (a_{R',R,S'} ⊗ S) ⊙ a_{R',Z,S} ⊙ (R' ⊗ a_{R,S',S})`, letter by letter (as in `pentRev_demate`)
  have tri₁ := whiskerRightEquiv_left_triangle (assocUnit R' R S') (assocCounit R' R S') (assocUnit_assocCounit_left R' R S') S
  have tri₃ := whiskerLeftEquiv_left_triangle R' (assocUnit R S' S) (assocCounit R S' S) (assocUnit_assocCounit_left R S' S)
  have tri₂ := compUnit₂_left_triangle (assocUnit R' (R ⊗ S') S) (assocCounit R' (R ⊗ S') S)
    (whiskerLeftEquivUnit R' (assocUnit R S' S)) (whiskerLeftEquivCounit R' (assocCounit R S' S))
    (assocUnit_assocCounit_left R' (R ⊗ S') S) tri₃
  have triF := compUnit₂_left_triangle (whiskerRightEquivUnit (assocUnit R' R S') S)
    (whiskerRightEquivCounit (assocCounit R' R S') S)
    (compUnit₂ (assocUnit R' (R ⊗ S') S) (whiskerLeftEquivUnit R' (assocUnit R S' S)))
    (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S))) tri₁ tri₂
  -- `F₀ ◁ π• ; π ▷ G'' = ηF⁻¹ ; ηG''` (StageUnit2's `fullMate_whiskerLeft_unit_demate`, with `π⁻¹ ▷ G''` cancelled)
  have hkey : ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ◁ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S') S) (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S)))) (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (pentagonator R' R S' S)).hom ≫ (pentagonator R' R S' S).hom ▷ (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S) = (compUnit₂ (whiskerRightEquivUnit (assocUnit R' R S') S) (compUnit₂ (assocUnit R' (R ⊗ S') S) (whiskerLeftEquivUnit R' (assocUnit R S' S)))).inv ≫ (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).hom := by
    rw [← cancel_epi (compUnit₂ (whiskerRightEquivUnit (assocUnit R' R S') S) (compUnit₂ (assocUnit R' (R ⊗ S') S) (whiskerLeftEquivUnit R' (assocUnit R S' S)))).hom, ← Category.assoc, fullMate_whiskerLeft_unit_demate (compUnit₂ (whiskerRightEquivUnit (assocUnit R' R S') S) (compUnit₂ (assocUnit R' (R ⊗ S') S) (whiskerLeftEquivUnit R' (assocUnit R S' S)))) (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S') S) (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S)))) triF (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (pentagonator R' R S' S),
      Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id, Iso.hom_inv_id_assoc]
  -- the inverse right triangles of `a_{R',Z,S}` and `a_{R',R,S'} ⊗ S`, the left triangle of `a_{W,S',S}`
  have hR₁ := left_triangle_inv_of_left (assocUnit R' (R ⊗ S') S) (assocCounit R' (R ⊗ S') S) (assocUnit_assocCounit_left R' (R ⊗ S') S)
  have hR₂ := left_triangle_inv_of_left (whiskerRightEquivUnit (assocUnit R' R S') S) (whiskerRightEquivCounit (assocCounit R' R S') S) tri₁
  have hL := assocUnit_assocCounit_left (R' ⊗ R) S' S
  rw [← Iso.symm_eq_iff]
  ext
  simp only [cyclicShiftPentR0, pentRev, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        ((𝟙 (R' ⊗ ((R ⊗ S') ⊗ S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ◁ (𝟙 (((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ⊗≫ ((α_ (𝟙 R' ⊗ₘ assocInv R S' S) (assocInv R' (R ⊗ S') S) (assocInv R' R S' ⊗ₘ 𝟙 S)).inv ≫ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S') S) (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S)))) (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (pentagonator R' R S' S)).hom) ▷ assoc (R' ⊗ R) S' S ⊗≫ assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).hom ⊗≫ 𝟙 (assocInv R' R (S' ⊗ S))) ≫ ((𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ▷ (𝟙 R' ⊗ₘ assoc R S' S)) ▷ assocInv R' R (S' ⊗ S)) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((pentagonator R' R S' S).hom ▷ assocInv R' R (S' ⊗ S)) ⊗≫ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ (assocUnit R' R (S' ⊗ S)).inv ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        bicategory
    -- the two counit insertions of R0 pass `π•` and `ε_{W,S',S}` (disjoint factors)
    _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ◁ (((α_ (𝟙 R' ⊗ₘ assocInv R S' S) (assocInv R' (R ⊗ S') S) (assocInv R' R S' ⊗ₘ 𝟙 S)).inv ≫ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S') S) (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S)))) (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (pentagonator R' R S' S)).hom) ▷ assoc (R' ⊗ R) S' S)) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ◁ (assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).hom) ≫ (pentagonator R' R S' S).hom ▷ (assocInv R' R (S' ⊗ S) ≫ 𝟙 ((R' ⊗ R) ⊗ (S' ⊗ S)))) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ (assocUnit R' R (S' ⊗ S)).inv ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [whisker_exchange ((𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ▷ (𝟙 R' ⊗ₘ assoc R S' S)) (𝟙 (((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ⊗≫ ((α_ (𝟙 R' ⊗ₘ assocInv R S' S) (assocInv R' (R ⊗ S') S) (assocInv R' R S' ⊗ₘ 𝟙 S)).inv ≫ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S') S) (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S)))) (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (pentagonator R' R S' S)).hom) ▷ assoc (R' ⊗ R) S' S ⊗≫ assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).hom ⊗≫ 𝟙 (assocInv R' R (S' ⊗ S)))]
        bicategory
    -- `ε_{W,S',S}` passes `π` (disjoint factors)
    _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ◁ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S') S) (compCounit₂ (assocCounit R' (R ⊗ S') S) (whiskerLeftEquivCounit R' (assocCounit R S' S)))) (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (pentagonator R' R S' S)).hom ≫ (pentagonator R' R S' S).hom ▷ (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S)) ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S)) ◁ (assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).hom) ⊗≫ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ (assocUnit R' R (S' ⊗ S)).inv ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [whisker_exchange (pentagonator R' R S' S).hom (assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).hom)]
        bicategory
    -- the demate relation
    _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((compUnit₂ (whiskerRightEquivUnit (assocUnit R' R S') S) (compUnit₂ (assocUnit R' (R ⊗ S') S) (whiskerLeftEquivUnit R' (assocUnit R S' S)))).inv ≫ (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).hom) ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S)) ◁ (assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).hom) ⊗≫ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ (assocUnit R' R (S' ⊗ S)).inv ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [hkey]
    -- the units unfolded; the insertions are placed after the kill of `(R' ⊗ a)(R' ⊗ a•)`
    _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        ((𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ▷ (((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ≫ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S) ◁ ((whiskerLeftEquivUnit R' (assocUnit R S' S)).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R' (R ⊗ S') S).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((whiskerRightEquivUnit (assocUnit R' R S') S).inv ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((assocUnit (R' ⊗ R) S' S).hom ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ ((assocUnit R' R (S' ⊗ S)).hom ▷ (assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) ◁ (assocCounit (R' ⊗ R) S' S).hom ⊗≫ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ (assocUnit R' R (S' ⊗ S)).inv ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        simp only [compUnit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (whiskerLeftEquivUnit R' (assocUnit R S' S)).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ ((assoc R' (R ⊗ S') S ≫ assocInv R' (R ⊗ S') S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R' (R ⊗ S') S).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((whiskerRightEquivUnit (assocUnit R' R S') S).inv ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((assocUnit (R' ⊗ R) S' S).hom ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ ((assocUnit R' R (S' ⊗ S)).hom ▷ (assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S) ≫ (assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) ◁ (assocCounit (R' ⊗ R) S' S).hom) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ (assocUnit R' R (S' ⊗ S)).inv ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [← whisker_exchange (𝟙 (𝟙 (R' ⊗ ((R ⊗ S') ⊗ S))) ⊗≫ (assocCounit R' (R ⊗ S') S).inv ⊗≫ assocInv R' (R ⊗ S') S ◁ ((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ assoc R' (R ⊗ S') S) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)) ((whiskerLeftEquivUnit R' (assocUnit R S' S)).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))]
        bicategory
    -- the two remaining interchanges: `ε⁻¹_{a⊗S}` past `η⁻¹_{R',Z,S}`, `η_{R',R,V}` past `ε_{W,S',S}`
    _ = 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (whiskerLeftEquivUnit R' (assocUnit R S' S)).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        ((assocCounit R' (R ⊗ S') S).inv ▷ assocInv R' (R ⊗ S') S ≫ (α_ (assocInv R' (R ⊗ S') S) (assoc R' (R ⊗ S') S) (assocInv R' (R ⊗ S') S)).hom ≫ assocInv R' (R ⊗ S') S ◁ (assocUnit R' (R ⊗ S') S).inv) ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        assocInv R' (R ⊗ S') S ◁ (((whiskerRightEquivCounit (assocCounit R' R S') S).inv ▷ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (assoc R' R S' ⊗ₘ 𝟙 S) (assocInv R' R S' ⊗ₘ 𝟙 S)).hom ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R' R S') S).inv) ▷ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((assocUnit (R' ⊗ R) S' S).hom ▷ assoc (R' ⊗ R) S' S ≫ (α_ (assoc (R' ⊗ R) S' S) (assocInv (R' ⊗ R) S' S) (assoc (R' ⊗ R) S' S)).hom ≫ assoc (R' ⊗ R) S' S ◁ (assocCounit (R' ⊗ R) S' S).hom) ⊗≫
        (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ◁ ((assocUnit R' R (S' ⊗ S)).hom ≫ (assocUnit R' R (S' ⊗ S)).inv) ⊗≫ 𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [← whisker_exchange (whiskerRightEquivCounit (assocCounit R' R S') S).inv ((assocUnit R' (R ⊗ S') S).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)), ← whisker_exchange (assocUnit R' R (S' ⊗ S)).hom (assocCounit (R' ⊗ R) S' S).hom]
        bicategory
    _ = _ := by
        rw [hR₁, hR₂, hL, Iso.hom_inv_id]
        bicategory

/-- (H) On `P`'s head `a•_{Z,S,R'}`: the units of `a_{R,S',S} ⊗ R'` and of `a_{R,V,R'}` inserted, then R3 = `cyclicShiftPentR3 S S' R R'`
((V2), (V3) of `π_{R,S',S,R'}`), then L3 = `pentRev R S' S R'` (its full mate) is `η_{R,S',Q} ▷ a•_{Z,S,R'}` — `pentRev_demate R S' S R'`, whose
`ηF` is exactly the three insertions, and the right triangle of `a_{Z,S,R'}`. -/
theorem cyclicShiftPentR3_pentRev (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightEquivUnit (assocUnit R S' S) R') ≪⊗≫
        whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R'))
          (whiskerRightIso (assocUnit R (S' ⊗ S) R') (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
        whiskerRightIso (cyclicShiftPentR3 S S' R R') (assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R')) (pentRev R S' S R') ≪⊗≫ Iso.refl _ :
      assocInv (R ⊗ S') S R' ≅ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') =
      Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit R S' (S ⊗ R')) (assocInv (R ⊗ S') S R') ≪⊗≫ Iso.refl _ := by
  -- the demate relation of `pentRev R S' S R'` (PentRevDemate), solved for `G ◁ pentRev`
  have hpr : (assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R')) ◁ (pentRev R S' S R').hom =
      ((pentagonator R S' S R').inv ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).inv) ⊗≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom := by
    calc _ = 𝟙 _ ⊗≫ (assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R')) ◁ (pentRev R S' S R').hom ⊗≫ ((compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).inv ≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
      _ = ((assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R')) ◁ (pentRev R S' S R').hom ⊗≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).inv) ⊗≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom := by
          bicategory
      _ = _ := by rw [pentRev_demate]
  ext
  simp only [cyclicShiftPentR3, varSrcLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).hom ⊗≫ (pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R'))) ⊗≫
        (((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 ((R ⊗ S') ⊗ (S ⊗ R')) ≫ assoc R S' (S ⊗ R')) ◁ (pentRev R S' S R').hom) ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    -- `ε_Z` passes `pentRev` (disjoint factors)
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).hom ⊗≫ (pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R')) ◁ (pentRev R S' S R').hom) ⊗≫
        ((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) ▷ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        rw [← whisker_exchange ((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) (pentRev R S' S R').hom]
        bicategory
    -- the demate relation
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).hom ⊗≫ (pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (((pentagonator R S' S R').inv ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).inv) ⊗≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom)) ⊗≫
        ((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) ▷ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        rw [hpr]
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).hom ⊗≫ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ≫ (pentagonator R S' S R').inv ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R'))) ⊗≫ (compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).inv ⊗≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom) ⊗≫
        ((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) ▷ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        bicategory
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫
        assocInv (R ⊗ S') S R' ◁ (((compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).hom ≫ (compUnit₂ (whiskerRightEquivUnit (assocUnit R S' S) R') (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))).inv) ⊗≫ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom) ⊗≫
        ((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) ▷ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]; bicategory
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫ assocInv (R ⊗ S') S R' ◁ (compUnit₂ (assocUnit (R ⊗ S') S R') (assocUnit R S' (S ⊗ R'))).hom ⊗≫ ((assocCounit (R ⊗ S') S R').hom ▷ assoc R S' (S ⊗ R')) ▷ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        rw [Iso.hom_inv_id]; bicategory
    -- `ηG = η_Z ; a_Z ◁ η_R ▷ a•_Z`; `ε_Z` passes `η_R`
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫ assocInv (R ⊗ S') S R' ◁ (assocUnit (R ⊗ S') S R').hom ⊗≫
        ((assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R') ◁ ((assocUnit R S' (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R') ≫
          (assocCounit (R ⊗ S') S R').hom ▷ ((assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ≫ assocInv (R ⊗ S') S R')) ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫
        (assocInv (R ⊗ S') S R' ◁ (assocUnit (R ⊗ S') S R').hom ≫ (α_ (assocInv (R ⊗ S') S R') (assoc (R ⊗ S') S R') (assocInv (R ⊗ S') S R')).inv ≫ (assocCounit (R ⊗ S') S R').hom ▷ assocInv (R ⊗ S') S R') ⊗≫
        (assocUnit R S' (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        rw [whisker_exchange (assocCounit (R ⊗ S') S R').hom ((assocUnit R S' (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R')]
        bicategory
    _ = 𝟙 (assocInv (R ⊗ S') S R') ⊗≫ ((ρ_ (assocInv (R ⊗ S') S R')).hom ≫ (λ_ (assocInv (R ⊗ S') S R')).inv) ⊗≫ (assocUnit R S' (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
        rw [assocUnit_assocCounit_right]
    _ = _ := by
        bicategory

/-- (B5) M's opening of `P` is node G′'s first stage in G′'s frame, up to the two unit cells `η⁻¹_{R,S',Q}`, `ε⁻¹_{Z,S,R'}` in front of
`hexSTgt Z S R' ⊙ T`: `cyclicShiftFramedLast ; L1 ; L2 ; L3 = η_{R,S',Q} ▷ P`, then the common hexagon. -/
theorem cyclicShiftOpenP_eq_blockStrandFramedToHex (R R' S S' : B) :
    cyclicShiftOpenP R R' S S' =
      (cyclicShiftFramedLast R R' S S' ≪≫
          whiskerLeftIso (assoc R S' (S ⊗ R'))
            (whiskerRightIso (blockStrandFramedToHex R S' S R') (assoc (R' ⊗ R) S' S))) ≪⊗≫
        whiskerRightIso (assocUnit R S' (S ⊗ R')).symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        whiskerRightIso (assocCounit (R ⊗ S') S R').symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        Iso.refl _ := by
  -- the three sub-bricks in hom form, as blocks of `⊗≫` with identity ends
  have hT' : (𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (cyclicShiftPentR0 S S' R R').inv ⊗≫ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) ◁ (assocCounit (R' ⊗ R) S' S).inv ⊗≫ (𝟙 R' ⊗ₘ assoc R S' S) ◁ ((pentRev R' R S' S).inv ▷ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) = (𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (whiskerLeftEquivUnit R' (assocUnit R S' S)).hom ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) := by
    have h := congrArg Iso.hom (cyclicShiftPentR0_symm_pentRev_symm R R' S S')
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact (Eq.trans (by bicategory) h).trans (by bicategory)
  have hB' : (𝟙 (braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ⊗≫ (braidNat (assoc R S' S) (𝟙 R')).inv ▷ (𝟙 R' ⊗ₘ assocInv R S' S) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ (braidNat (assocInv R S' S) (𝟙 R')).inv ⊗≫ 𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ braid ((R ⊗ S') ⊗ S) R')) = (𝟙 (braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ⊗≫ braid ((R ⊗ S') ⊗ S) R' ◁ (whiskerLeftEquivUnit R' (assocUnit R S' S)).inv ⊗≫ (whiskerRightEquivUnit (assocUnit R S' S) R').hom ▷ braid ((R ⊗ S') ⊗ S) R' ⊗≫ 𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ braid ((R ⊗ S') ⊗ S) R')) := by
    have h := congrArg Iso.hom
      (braidNat_symm_braidNat_inv_symm R' (assocUnit R S' S) (assocCounit R S' S) (assocUnit_assocCounit_left R S' S))
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact (Eq.trans (by bicategory) h).trans (by bicategory)
  have hH' : (𝟙 (assocInv (R ⊗ S') S R') ⊗≫ assocInv (R ⊗ S') S R' ◁ (whiskerRightEquivUnit (assocUnit R S' S) R').hom ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocUnit R (S' ⊗ S) R').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ (assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ assoc R S' (S ⊗ R') ◁ (pentRev R S' S R').hom ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) = (𝟙 (assocInv (R ⊗ S') S R') ⊗≫ (assocUnit R S' (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) := by
    have h := congrArg Iso.hom (cyclicShiftPentR3_pentRev R R' S S')
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact (Eq.trans (by bicategory) h).trans (by bicategory)
  -- `ε⁻¹_Z ▷ a•_Z = a•_Z ◁ η_Z` (the right triangle of `a_Z`)
  have hηε : (assocCounit (R ⊗ S') S R').inv ▷ assocInv (R ⊗ S') S R' ≫ (α_ (assocInv (R ⊗ S') S R') (assoc (R ⊗ S') S R') (assocInv (R ⊗ S') S R')).hom =
      (λ_ (assocInv (R ⊗ S') S R')).hom ≫ (ρ_ (assocInv (R ⊗ S') S R')).inv ≫ assocInv (R ⊗ S') S R' ◁ (assocUnit (R ⊗ S') S R').hom := by
    have h := left_triangle_inv_of_left (assocUnit (R ⊗ S') S R') (assocCounit (R ⊗ S') S R') (assocUnit_assocCounit_left (R ⊗ S') S R')
    rw [← cancel_mono (assocInv (R ⊗ S') S R' ◁ (assocUnit (R ⊗ S') S R').inv)]
    simp only [Category.assoc]
    rw [h, whiskerLeft_hom_inv, Category.comp_id]
  ext
  simp only [cyclicShiftOpenP, varSrcFirst, cyclicShiftFramedLast, blockStrandFramedToHex, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom]
  symm
  calc _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') ◁ (cyclicShiftPentR0 S S' R R').inv ⊗≫
        ((𝟙 (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ (braidNat (assoc R S' S) (𝟙 R')).inv ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocUnit R (S' ⊗ S) R').hom ▷ braid (R ⊗ (S' ⊗ S)) R') ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ (assocInv R (S' ⊗ S) R' ≫ braid (R ⊗ (S' ⊗ S)) R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ braid (R ⊗ (S' ⊗ S)) R')) ▷ assocInv R' R (S' ⊗ S) ≫ (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ braid (R ⊗ (S' ⊗ S)) R') ◁ (𝟙 (assocInv R' R (S' ⊗ S)) ⊗≫ assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).inv ⊗≫ (pentRev R' R S' S).inv ▷ assoc (R' ⊗ R) S' S ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') ◁ ((braidNat (assocInv R S' S) (𝟙 R')).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assoc R S' (S ⊗ R') ◁ ((pentRev R S' S R').hom ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        bicategory
    -- the tail block (`ε⁻¹_W`, L1) passes the prefix block (R1⁻¹, `η_{R,V,R'}`, R3): disjoint factors
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') ◁ (𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (cyclicShiftPentR0 S S' R R').inv ⊗≫ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) ◁ (assocCounit (R' ⊗ R) S' S).inv ⊗≫ (𝟙 R' ⊗ₘ assoc R S' S) ◁ ((pentRev R' R S' S).inv ▷ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((braidNat (assoc R S' S) (𝟙 R')).inv ▷ ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        ((𝟙 (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ (assocUnit R (S' ⊗ S) R').hom ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ assocInv R (S' ⊗ S) R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R')) ▷ ((braid (R ⊗ (S' ⊗ S)) R' ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') ◁ ((braidNat (assocInv R S' S) (𝟙 R')).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((pentRev R S' S R').hom ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [← whisker_exchange (𝟙 (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ (braidNat (assoc R S' S) (𝟙 R')).inv ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocUnit R (S' ⊗ S) R').hom ▷ braid (R ⊗ (S' ⊗ S)) R') ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ (assocInv R (S' ⊗ S) R' ≫ braid (R ⊗ (S' ⊗ S)) R') ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ braid (R ⊗ (S' ⊗ S)) R')) (𝟙 (assocInv R' R (S' ⊗ S)) ⊗≫ assocInv R' R (S' ⊗ S) ◁ (assocCounit (R' ⊗ R) S' S).inv ⊗≫ (pentRev R' R S' S).inv ▷ assoc (R' ⊗ R) S' S ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S))]
        bicategory
    -- L2 passes `η_{R,V,R'}`, R3 (disjoint factors)
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') ◁ (𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (cyclicShiftPentR0 S S' R R').inv ⊗≫ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) ◁ (assocCounit (R' ⊗ R) S' S).inv ⊗≫ (𝟙 R' ⊗ₘ assoc R S' S) ◁ ((pentRev R' R S' S).inv ▷ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((𝟙 (braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ⊗≫ (braidNat (assoc R S' S) (𝟙 R')).inv ▷ (𝟙 R' ⊗ₘ assocInv R S' S) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ (braidNat (assocInv R S' S) (𝟙 R')).inv ⊗≫ 𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ braid ((R ⊗ S') ⊗ S) R')) ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (𝟙 (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ (assocUnit R (S' ⊗ S) R').hom ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ assocInv R (S' ⊗ S) R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R')) ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((pentRev R S' S R').hom ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [← whisker_exchange (𝟙 (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ (assocUnit R (S' ⊗ S) R').hom ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ assocInv R (S' ⊗ S) R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R')) ((braidNat (assocInv R S' S) (𝟙 R')).inv ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))]
        bicategory
    -- (T) and (B)
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') ◁ (𝟙 (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (whiskerLeftEquivUnit R' (assocUnit R S' S)).hom ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((𝟙 (braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ⊗≫ braid ((R ⊗ S') ⊗ S) R' ◁ (whiskerLeftEquivUnit R' (assocUnit R S' S)).inv ⊗≫ (whiskerRightEquivUnit (assocUnit R S' S) R').hom ▷ braid ((R ⊗ S') ⊗ S) R' ⊗≫ 𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ braid ((R ⊗ S') ⊗ S) R')) ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (𝟙 (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ (assocUnit R (S' ⊗ S) R').hom ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ assocInv R (S' ⊗ S) R' ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R')) ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((pentRev R S' S R').hom ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [hT', hB']
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') ◁ (((whiskerLeftEquivUnit R' (assocUnit R S' S)).hom ≫ (whiskerLeftEquivUnit R' (assocUnit R S' S)).inv) ▷ (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (𝟙 (assocInv (R ⊗ S') S R') ⊗≫ assocInv (R ⊗ S') S R' ◁ (whiskerRightEquivUnit (assocUnit R S' S) R').hom ⊗≫ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocUnit R (S' ⊗ S) R').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (cyclicShiftPentR3 S S' R R').hom ▷ (assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ assoc R S' (S ⊗ R') ◁ (pentRev R S' S R').hom ⊗≫ 𝟙 (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        bicategory
    -- the unit of `R' ⊗ a_{R,S',S}` cancels; (H)
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ ((assocUnit R S' (S ⊗ R')).hom ▷ (hexSSrc (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫
        (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, hH']
        bicategory
    -- `η_{R,S',Q}` passes the hexagon and cancels against `η⁻¹_{R,S',Q}`
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ ((assocUnit R S' (S ⊗ R')).hom ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ (assocUnit R S' (S ⊗ R')).inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [← whisker_exchange (assocUnit R S' (S ⊗ R')).hom ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))]
        bicategory
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ (𝟙 ((R ⊗ S') ⊗ (S ⊗ R')) ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ (assocCounit (R ⊗ S') S R').inv ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
        bicategory
    -- `ε⁻¹_Z` before the hexagon, then `ε⁻¹_Z ▷ a•_Z = a•_Z ◁ η_Z`
    _ = 𝟙 (cyclicShift R R' S S') ⊗≫ ((assocCounit (R ⊗ S') S R').inv ▷ assocInv (R ⊗ S') S R' ≫ (α_ (assocInv (R ⊗ S') S R') (assoc (R ⊗ S') S R') (assocInv (R ⊗ S') S R')).hom) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R') ◁ ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
        rw [whisker_exchange (assocCounit (R ⊗ S') S R').inv ((hexS (R ⊗ S') S R').hom ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))]
        bicategory
    _ = _ := by
        rw [hηε]
        bicategory

end Brick

end BraidedMonoidalBicategory
end Cattrace
