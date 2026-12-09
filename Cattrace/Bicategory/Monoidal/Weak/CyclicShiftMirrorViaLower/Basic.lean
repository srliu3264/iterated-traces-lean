import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (u6), the definitions: π and the right-hand side `thetaMirrorViaLower`

Definitions of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6) of the direct route for the weak big square), moved
here unchanged on 2026-12-02 from `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower` (typed by G4 hand TR2 from G1's fit
notes) so that the part modules of the proof (`Weak/CyclicShiftMirrorViaLower/Defs`, `N1`, `N2`, `Head`, `Tail`, the two junctions, the
assembly) do not import the module of the theorem they prove. The theorem `cyclicShiftMirrorBraid_eq_viaLower` stays in
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`, which imports this module. No theorem here.

Letters (`CyclicShiftBraiding`, `CyclicShiftBraidingMirror`): `P_{R,S} = cyclicShift R R' S S' : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (R' ⊗ R) ⊗ (S' ⊗ S)`,
`P^{mir}_{R,S} = cyclicShiftMirror R R' S S' : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R')`,
`Θ_{R,S} = cyclicShiftBraid R R' S S' : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}`,
`Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S' : b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ≅ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}`.

## π, the comparison of the two cyclic shifts (`cyclicShiftMirrorAsBraided`)

`π_{R,S} : P^{mir}_{R,S} ≅ (b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R} ⊙ (b_{S',S} ⊗ b_{R',R})`. In strands (the word `(R', S, S', R)`): the source crosses
`R'×S · R'×S' · R'×R`; the target is the same word with two inverse pairs inserted in place, `R'×S · [S'×R  R×S'] · R'×S' · [S×S'  S'×S] · R'×R`.
No Yang–Baxter move, no triangle, no hexagon outside the two landed openings. The path:

* open `P^{mir}_{R,S}`: `cyclicShiftMirrorFramedLast R R' S S'`, then `strandBlockOpenNested R' S S' R` (the opening
  `cyclicShiftMirrorOpen₀ S S' R R'` uses) — the word `cyclicShiftMirrorPiWord₀ = a•_{R'⊗S,S',R} ⊙ strandBlockWord R' S S' R ⊙ a•_{S,S',R⊗R'}`;
* `cyclicShiftMirrorPiStep₁` (frame): the naturality of `a•` at `(b_{R',S}, U_{S'}, U_R)` with the unit constraint, and the pentagon mate
  `cyclicShiftPentR3 S' R' S R` — `b_{R',S}` stands first, on the pair `R' ⊗ S`;
* `cyclicShiftMirrorPiStep₂` (un-kill, gather, frame): `ν_{S',R}⁻¹` in its slot `(S ⊗ R') ⊗ −`, the tensorator merging `b_{R',S}` and
  `b_{S',R}` into `b_{R',S} ⊗ b_{S',R}`, the naturality of `a` at `(U_S, U_{R'}, b_{R,S'})` with the unit constraint;
* `cyclicShiftMirrorPiStep₃` (frame): the counit of `a_{S,S'⊗R',R}` inverted and the naturality of `a•` at `(U_S, b_{R',S'}, U_R)` — the middle
  crossing `R'×S'` carried from the bracketing `S ⊗ ((R' ⊗ S') ⊗ R)` to `(S ⊗ (R' ⊗ S')) ⊗ R`;
* `cyclicShiftMirrorPiStep₄` (frame): the naturality of `a•` at `(U_S, U_{S'}, b_{R',R})` with the unit constraint, the pentagon mate
  `cyclicShiftPentR0 R R' S' S`, the unit of `a_{S,S'⊗R',R}` inverted;
* `cyclicShiftMirrorPiStep₅` (un-kill, gather, frame): `ν_{S,S'}⁻¹` in its slot `− ⊗ (R' ⊗ R)`, the tensorator merging `b_{S',S}` and `b_{R',R}`,
  the naturality of `a` at `(b_{S,S'}, U_{R'}, U_R)` with the unit constraint — the word
  `cyclicShiftMirrorPiWord₅ = (b_{R',S} ⊗ b_{S',R}) ⊙ a_{S,R',R⊗S'} ⊙ blockStrandWord S R' R S' ⊙ a_{S'⊗S,R',R} ⊙ (b_{S',S} ⊗ b_{R',R})`;
* close `P_{S,R}`: `(blockStrandOpenNested S R' R S')⁻¹` (the opening `cyclicShiftOpen₀ R R' S S'` uses), then
  `(cyclicShiftFramedLast S S' R R')⁻¹` (`cyclicShiftMirrorPiClose`).

The steps 1, 3, 4 and the frame parts of 2, 5 are the ONE frame junction `J_π` of the fit notes (the associators of the mirror kit's
framed word against those of the lower kit's framed word under the two tensors of crossings): two pentagon mates, four naturalities of
`a`/`a•` at a crossing, one unit and one counit of `a`.
## The right-hand side of (u6)

`thetaMirrorViaLower R R' S S'` is the composite `(b ◁ π_{R,S}) ; N1⁻¹ ; Θ_{S,R} ; N2⁻¹ ; (π_{S,R}⁻¹ ▷ b)`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ### The words of π -/

/-- The tail of the mirror kit's opened word after the crossing `R'×S`: `(S ⊗ (b_{R',S'} ⊗ R)) ⊙ (S ⊗ a_{S',R',R}) ⊙ (S ⊗ (S' ⊗ b_{R',R})) ⊙ a•_{S,S',R⊗R'}`. -/
abbrev cyclicShiftMirrorPiRest (R R' S S' : B) : S ⊗ ((R' ⊗ S') ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')

/-- The head of the lower kit's opened word between the pair crossings: `(b_{R',S} ⊗ b_{S',R}) ⊙ a_{S,R',R⊗S'} ⊙ (S ⊗ (R' ⊗ b_{R,S'})) ⊙ (S ⊗ a•_{R',S',R})`. -/
abbrev cyclicShiftMirrorPiLowHead (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ S ⊗ ((R' ⊗ S') ⊗ R) :=
  (braid R' S ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)

/-- The lower kit's opened word up to and including its middle crossing `R'×S'`. -/
abbrev cyclicShiftMirrorPiMid (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ (S' ⊗ R')) ⊗ R :=
  cyclicShiftMirrorPiLowHead R R' S S' ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)

/-- `a•_{R'⊗S,S',R} ⊙ strandBlockWord R' S S' R ⊙ a•_{S,S',R⊗R'}`: `P^{mir}_{R,S}` opened by the mirror kit (crossings `R'×S · R'×S' · R'×R`). -/
abbrev cyclicShiftMirrorPiWord₀ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')

/-- After step 1: `(b_{R',S} ⊗ U) ⊙ a_{S,R',S'⊗R} ⊙ (S ⊗ a•_{R',S',R}) ⊙ rest`. -/
abbrev cyclicShiftMirrorPiWord₁ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ cyclicShiftMirrorPiRest R R' S S'

/-- After step 2: the lower head, then the mirror rest. -/
abbrev cyclicShiftMirrorPiWord₂ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  cyclicShiftMirrorPiLowHead R R' S S' ≫ cyclicShiftMirrorPiRest R R' S S'

/-- After step 3: the lower word through its middle crossing, then `a_{S,S'⊗R',R} ⊙ (S ⊗ a_{S',R',R}) ⊙ (S ⊗ (S' ⊗ b_{R',R})) ⊙ a•_{S,S',R⊗R'}`. -/
abbrev cyclicShiftMirrorPiWord₃ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  cyclicShiftMirrorPiMid R R' S S' ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫
    assocInv S S' (R ⊗ R')

/-- After step 4: `… ⊙ (a•_{S,S',R'} ⊗ R) ⊙ a_{S⊗S',R',R} ⊙ (U ⊗ b_{R',R})`. -/
abbrev cyclicShiftMirrorPiWord₄ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  cyclicShiftMirrorPiMid R R' S S' ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)

/-- `(b_{R',S} ⊗ b_{S',R}) ⊙ a_{S,R',R⊗S'} ⊙ blockStrandWord S R' R S' ⊙ a_{S'⊗S,R',R} ⊙ (b_{S',S} ⊗ b_{R',R})`, bracketed from the right:
`P_{S,R}` opened by the lower kit (crossings `R×S' · R'×S' · S×S'`) between the four braidings of the pairs. -/
abbrev cyclicShiftMirrorPiWord₅ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  cyclicShiftMirrorPiMid R R' S S' ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫
    (braid S' S ⊗ₘ braid R' R)

/-! ### The steps of π -/

/-- Step 1 of π (frame): the naturality of `a•` at `(b_{R',S}, U_{S'}, U_R)` with the unit constraint; the pentagon mate
`cyclicShiftPentR3 S' R' S R : a•_{S⊗R',S',R} ⊙ (a_{S,R',S'} ⊗ R) ⊙ a_{S,R'⊗S',R} ≅ a_{S,R',S'⊗R} ⊙ (S ⊗ a•_{R',S',R})`. -/
def cyclicShiftMirrorPiStep₁ (R R' S S' : B) : cyclicShiftMirrorPiWord₀ R R' S S' ≅ cyclicShiftMirrorPiWord₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      ((assocInvNat (braid R' S) (𝟙 S') (𝟙 R)).symm ≪≫
        whiskerRightIso (tensorIdRight (braid R' S) S' R) (assocInv (S ⊗ R') S' R))
      ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ cyclicShiftMirrorPiRest R R' S S') ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ 𝟙 (S' ⊗ R))
      (whiskerRightIso (cyclicShiftPentR3 S' R' S R) (cyclicShiftMirrorPiRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- Step 2 of π (un-kill, gather, frame): `ν_{S',R}⁻¹ : 𝟙 ≅ ((S ⊗ R') ⊗ b_{S',R}) ⊙ ((S ⊗ R') ⊗ b_{R,S'})` in its slot; the tensorator
`(b_{R',S} ⊗ U) ⊙ (U ⊗ b_{S',R}) ≅ b_{R',S} ⊗ b_{S',R}` (`blockUnitMerge`); the naturality of `a` at `(U_S, U_{R'}, b_{R,S'})` with the unit
constraint. -/
def cyclicShiftMirrorPiStep₂ (R R' S S' : B) : cyclicShiftMirrorPiWord₁ R R' S S' ≅ cyclicShiftMirrorPiWord₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ 𝟙 (S' ⊗ R))
      (whiskerRightIso (whiskerLeftEquivCounit (S ⊗ R') (syllepsis S' R)).symm
        (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ cyclicShiftMirrorPiRest R R' S S')) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid R' S) (braid S' R))
      ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫
        cyclicShiftMirrorPiRest R R' S S') ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ braid S' R)
      (whiskerRightIso
        (whiskerRightIso (tensorIdLeft S R' (braid R S')).symm (assoc S R' (S' ⊗ R)) ≪≫
          assocNat (𝟙 S) (𝟙 R') (braid R S'))
        ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ cyclicShiftMirrorPiRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- Step 3 of π (frame): the counit of `a_{S,S'⊗R',R}` inverted (`𝟙 ≅ a• ⊙ a`), then the naturality of `a•` at `(U_S, b_{R',S'}, U_R)`. -/
def cyclicShiftMirrorPiStep₃ (R R' S S' : B) : cyclicShiftMirrorPiWord₂ R R' S S' ≅ cyclicShiftMirrorPiWord₃ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiLowHead R R' S S' ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))
      (whiskerRightIso (assocCounit S (S' ⊗ R') R).symm
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiLowHead R R' S S')
      (whiskerRightIso (assocInvNat (𝟙 S) (braid R' S') (𝟙 R))
        (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Step 4 of π (frame): the naturality of `a•` at `(U_S, U_{S'}, b_{R',R})` with the unit constraint; the pentagon mate
`cyclicShiftPentR0 R R' S' S : (S ⊗ a_{S',R',R}) ⊙ a•_{S,S',R'⊗R} ≅ a•_{S,S'⊗R',R} ⊙ (a•_{S,S',R'} ⊗ R) ⊙ a_{S⊗S',R',R}`; the unit of
`a_{S,S'⊗R',R}` inverted (`a ⊙ a• ≅ 𝟙`). -/
def cyclicShiftMirrorPiStep₄ (R R' S S' : B) : cyclicShiftMirrorPiWord₃ R R' S S' ≅ cyclicShiftMirrorPiWord₄ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiMid R R' S S' ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R))
      (assocInvNat (𝟙 S) (𝟙 S') (braid R' R) ≪≫
        whiskerLeftIso (assocInv S S' (R' ⊗ R)) (tensorIdLeft S S' (braid R' R))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiMid R R' S S' ≫ assoc S (S' ⊗ R') R)
      (whiskerRightIso (cyclicShiftPentR0 R R' S' S) (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiMid R R' S S')
      (whiskerRightIso (assocUnit S (S' ⊗ R') R).symm
        ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

/-- Step 5 of π (un-kill, gather, frame): `ν_{S,S'}⁻¹ : 𝟙 ≅ (b_{S,S'} ⊗ (R' ⊗ R)) ⊙ (b_{S',S} ⊗ (R' ⊗ R))` in its slot; the tensorator
`(b_{S',S} ⊗ U) ⊙ (U ⊗ b_{R',R}) ≅ b_{S',S} ⊗ b_{R',R}`; the naturality of `a` at `(b_{S,S'}, U_{R'}, U_R)` with the unit constraint. -/
def cyclicShiftMirrorPiStep₅ (R R' S S' : B) : cyclicShiftMirrorPiWord₄ R R' S S' ≅ cyclicShiftMirrorPiWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiMid R R' S S' ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis S S') (R' ⊗ R)).symm (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiMid R R' S S' ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫
        (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
      (blockUnitMerge (braid S' S) (braid R' R)) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorPiMid R R' S S' ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))
      (whiskerRightIso
        (whiskerLeftIso (assoc (S ⊗ S') R' R) (tensorIdRight (braid S S') R' R).symm ≪≫
          (assocNat (braid S S') (𝟙 R') (𝟙 R)).symm)
        (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

/-- The closing of π: `(blockStrandOpenNested S R' R S')⁻¹` and `(cyclicShiftFramedLast S S' R R')⁻¹` between the braidings of the pairs. -/
def cyclicShiftMirrorPiClose (R R' S S' : B) :
    cyclicShiftMirrorPiWord₅ R R' S S' ≅
      (braid R' S ⊗ₘ braid S' R) ≫ cyclicShift S S' R R' ≫ (braid S' S ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ braid S' R)
      (whiskerRightIso
        ((whiskerLeftIso (assoc S R' (R ⊗ S'))
            (whiskerRightIso (blockStrandOpenNested S R' R S') (assoc (S' ⊗ S) R' R))).symm ≪≫
          (cyclicShiftFramedLast S S' R R').symm)
        (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

/-- **π**, the comparison of the mirror cyclic shift with the lower one between the braidings of the pairs:
`P^{mir}_{R,S} ≅ (b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R} ⊙ (b_{S',S} ⊗ b_{R',R})` — the mirror kit's opening of `P^{mir}_{R,S}`, the five named steps
(two un-kills `ν_{S',R}⁻¹`, `ν_{S,S'}⁻¹` in place, two tensorators, the frame junction), the lower kit's closing of `P_{S,R}` (module
docstring). Every cell is landed; no Yang–Baxter move, no triangle 2-cell. -/
def cyclicShiftMirrorAsBraided (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≅
      (braid R' S ⊗ₘ braid S' R) ≫ cyclicShift S S' R R' ≫ (braid S' S ⊗ₘ braid R' R) :=
  cyclicShiftMirrorFramedLast R R' S S' ≪≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (strandBlockOpenNested R' S S' R) (assocInv S S' (R ⊗ R'))) ≪≫
    cyclicShiftMirrorPiStep₁ R R' S S' ≪≫ cyclicShiftMirrorPiStep₂ R R' S S' ≪≫ cyclicShiftMirrorPiStep₃ R R' S S' ≪≫
    cyclicShiftMirrorPiStep₄ R R' S S' ≪≫ cyclicShiftMirrorPiStep₅ R R' S S' ≪≫ cyclicShiftMirrorPiClose R R' S S'

/-! ### The right-hand side of (u6) -/

/-- The right-hand side of (u6): `Θ_{S,R} = cyclicShiftBraid S S' R R'` between the braidings of the pairs —
`(b ◁ π_{R,S}) ; N1⁻¹ ; Θ_{S,R} ; N2⁻¹ ; (π_{S,R}⁻¹ ▷ b)`, with
`N1 = braidNat (b_{S',R}) (b_{R',S}) : (b_{S',R} ⊗ b_{R',S}) ⊙ b_{R⊗S',S⊗R'} ≅ b_{S'⊗R,R'⊗S} ⊙ (b_{R',S} ⊗ b_{S',R})` and
`N2 = braidNat (b_{R',R}) (b_{S',S}) : (b_{R',R} ⊗ b_{S',S}) ⊙ b_{R⊗R',S⊗S'} ≅ b_{R'⊗R,S'⊗S} ⊙ (b_{S',S} ⊗ b_{R',R})`, the pseudonaturality cells
of the braiding at two braidings of pairs. Each is ONE cell here; opened, each is four Yang–Baxter cells and the comparison of the two
openings of a 2×2 block crossing (`blockBraidOpenL`/`blockBraidOpenR`), and the ORDER of its splitting is prescribed for the proof
(G1's P0): `N1` is split so that the crossing `b_{S',R}` passes the block crossing first, `N2` so that `b_{S',S}` passes first — in both,
the crossing that holds `S'`; with the other order the two halves differ from the mirror kit's reductions by a tetrahedron. In Lean both
orders come from the one cell by `braidNat_comp`, which is why the cells are kept whole. -/
def thetaMirrorViaLower (R R' S S' : B) :
    braid (S' ⊗ R) (R' ⊗ S) ≫ cyclicShiftMirror R R' S S' ≅ cyclicShiftMirror S S' R R' ≫ braid (R ⊗ R') (S ⊗ S') :=
  whiskerLeftIso (braid (S' ⊗ R) (R' ⊗ S)) (cyclicShiftMirrorAsBraided R R' S S') ≪⊗≫
    whiskerRightIso (braidNat (braid S' R) (braid R' S)).symm
      (cyclicShift S S' R R' ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftBraid S S' R R') (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S')
      (braidNat (braid R' R) (braid S' S)).symm ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorAsBraided S S' R R').symm (braid (R ⊗ R') (S ⊗ S'))

end BraidedMonoidalBicategory

end Cattrace
