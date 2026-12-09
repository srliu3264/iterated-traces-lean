import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0

/-!
# (u6): the middle junction ρ and the five steps of π as one cell (definitions)

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6); statement module
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`). Definitions typed by G4 hand TR2 (2026-12-02, from G1's fit notes
`lean/.sandbox/G1/direct_plans/U6/FIT_NOTES.md` §5.2), text unchanged; module cut by G1 hand UA. No theorem.

* `cyclicShiftMirrorRho R R' S S'` — the middle junction
  `ρ : (b_{S',R} ⊗ b_{R',S}) ⊙ cyclicShiftMinWord R R' S S' ⊙ (b_{S',S} ⊗ b_{R',R}) ≅ cyclicShiftMirrorMinWord S S' R R'`: in strands
  `S'R R'S | RS' RS RR' | S'S R'R ⟶ R'S RS S'S` — two kills (`ν_{S',R}` on `S'×R · R×S'`, `ν_{R,R'}` on `R×R' · R'×R`), two tensorators, and
  the frames (two pentagon mates, three naturalities of `a`/`a•` at a crossing, one unit of `a`). Three named steps
  `cyclicShiftMirrorRhoStep₁,₂,₃` between the words `cyclicShiftMirrorRhoWord₁,₂`.
* `cyclicShiftMirrorPiSteps R R' S S'` — the five steps of π (`cyclicShiftMirrorPiStep₁ … ₅` of the statement module) as one isomorphism
  of opened words `cyclicShiftMirrorPiWord₀ ≅ cyclicShiftMirrorPiWord₅`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ### The middle junction ρ -/

/-- The frame part of the lower minimal word between its first and last crossings:
`a_{S',R,S⊗R'} ⊙ (S' ⊗ a•_{R,S,R'}) ⊙ (S' ⊗ (b_{R,S} ⊗ R')) ⊙ (S' ⊗ a_{S,R,R'})`. -/
abbrev cyclicShiftMirrorRhoCore (R R' S S' : B) : (S' ⊗ R) ⊗ (S ⊗ R') ⟶ S' ⊗ (S ⊗ (R ⊗ R')) :=
  assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')

/-- After the first kill: `((S' ⊗ R) ⊗ b_{R',S}) ⊙ core ⊙ (S' ⊗ (S ⊗ b_{R,R'})) ⊙ a•_{S',S,R'⊗R} ⊙ (b_{S',S} ⊗ b_{R',R})`. -/
abbrev cyclicShiftMirrorRhoWord₁ (R R' S S' : B) : (S' ⊗ R) ⊗ (R' ⊗ S) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫
    (braid S' S ⊗ₘ braid R' R)

/-- After the second kill: `((S' ⊗ R) ⊗ b_{R',S}) ⊙ core ⊙ a•_{S',S,R⊗R'} ⊙ (b_{S',S} ⊗ U)`. -/
abbrev cyclicShiftMirrorRhoWord₂ (R R' S S' : B) : (S' ⊗ R) ⊗ (R' ⊗ S) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))

/-- The head of the mirror minimal word through its middle crossing `R×S`. -/
abbrev cyclicShiftMirrorRhoHead₃ (R R' S S' : B) : (S' ⊗ R) ⊗ (R' ⊗ S) ⟶ (S' ⊗ (S ⊗ R)) ⊗ R' :=
  (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')

/-- Step 1 of ρ (split, kill): the tensorator `b_{S',R} ⊗ b_{R',S} ≅ (U ⊗ b_{R',S}) ⊙ (b_{S',R} ⊗ U)` (`unitBlockMerge`), then the kill
`ν_{S',R} : (b_{S',R} ⊗ (S ⊗ R')) ⊙ (b_{R,S'} ⊗ (S ⊗ R')) ≅ 𝟙` in its slot. -/
def cyclicShiftMirrorRhoStep₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ cyclicShiftMinWord R R' S S' ≫ (braid S' S ⊗ₘ braid R' R) ≅
      cyclicShiftMirrorRhoWord₁ R R' S S' :=
  Iso.refl ((braid S' R ⊗ₘ braid R' S) ≫
      ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫
        (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≫
      (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerRightIso (unitBlockMerge (braid S' R) (braid R' S)).symm
      ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫
        assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R'))
        (cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫
          (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

/-- Step 2 of ρ (frame, split, kill): the naturality of `a•` at `(U_{S'}, U_S, b_{R,R'})` with the unit constraint, the tensorator
`b_{S',S} ⊗ b_{R',R} ≅ (U ⊗ b_{R',R}) ⊙ (b_{S',S} ⊗ U)`, the kill `ν_{R,R'} : ((S' ⊗ S) ⊗ b_{R,R'}) ⊙ ((S' ⊗ S) ⊗ b_{R',R}) ≅ 𝟙` in its slot. -/
def cyclicShiftMirrorRhoStep₂ (R R' S S' : B) :
    cyclicShiftMirrorRhoWord₁ R R' S S' ≅ cyclicShiftMirrorRhoWord₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorRhoCore R R' S S')
      (whiskerRightIso
        (assocInvNat (𝟙 S') (𝟙 S) (braid R R') ≪≫
          whiskerLeftIso (assocInv S' S (R ⊗ R')) (tensorIdLeft S' S (braid R R')))
        (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ assocInv S' S (R ⊗ R') ≫
        (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))
      (unitBlockMerge (braid S' S) (braid R' R)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ assocInv S' S (R ⊗ R'))
      (whiskerRightIso (whiskerLeftEquivCounit (S' ⊗ S) (syllepsis R R')) (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Step 3 of ρ (frame): the pentagon mate `(cyclicShiftPentR3 S R S' R')⁻¹`, the naturality of `a` at `(U_{S'}, b_{R,S}, U_{R'})`, the
pentagon mate `cyclicShiftPentR0 R' R S S'`, the unit of `a_{S',S⊗R,R'}` inverted, the naturality of `a` at `(b_{S',S}, U_R, U_{R'})` with the
unit constraint. -/
def cyclicShiftMirrorRhoStep₃ (R R' S S' : B) :
    cyclicShiftMirrorRhoWord₂ R R' S S' ≅ cyclicShiftMirrorMinWord S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftPentR3 S R S' R').symm
        ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫
          (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R'))
      (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')).symm
        ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S' ≫ assoc S' (S ⊗ R) R')
      (whiskerRightIso (cyclicShiftPentR0 R' R S S') (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S')
      (whiskerRightIso (assocUnit S' (S ⊗ R) R').symm
        ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S' ≫ (assocInv S' S R ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assoc (S' ⊗ S) R R') (tensorIdRight (braid S' S) R R').symm ≪≫
        (assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ≪⊗≫
    Iso.refl ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')

/-- **ρ, the middle junction of (u6)**: the lower kit's minimal word between the braidings of the pairs is the mirror kit's minimal word,
`(b_{S',R} ⊗ b_{R',S}) ⊙ cyclicShiftMinWord R R' S S' ⊙ (b_{S',S} ⊗ b_{R',R}) ≅ cyclicShiftMirrorMinWord S S' R R'` — two kills
(`ν_{S',R}`, `ν_{R,R'}`), two tensorators, the frames. -/
def cyclicShiftMirrorRho (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ cyclicShiftMinWord R R' S S' ≫ (braid S' S ⊗ₘ braid R' R) ≅
      cyclicShiftMirrorMinWord S S' R R' :=
  cyclicShiftMirrorRhoStep₁ R R' S S' ≪≫ cyclicShiftMirrorRhoStep₂ R R' S S' ≪≫ cyclicShiftMirrorRhoStep₃ R R' S S'

/-! ### The five steps of π -/

/-- The five steps of π as one isomorphism of opened words. -/
def cyclicShiftMirrorPiSteps (R R' S S' : B) : cyclicShiftMirrorPiWord₀ R R' S S' ≅ cyclicShiftMirrorPiWord₅ R R' S S' :=
  cyclicShiftMirrorPiStep₁ R R' S S' ≪≫ cyclicShiftMirrorPiStep₂ R R' S S' ≪≫ cyclicShiftMirrorPiStep₃ R R' S S' ≪≫
    cyclicShiftMirrorPiStep₄ R R' S S' ≪≫ cyclicShiftMirrorPiStep₅ R R' S S'

end BraidedMonoidalBicategory

end Cattrace
