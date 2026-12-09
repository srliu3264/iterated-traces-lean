import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingTwoOpenings
import Cattrace.Bicategory.Monoidal.Weak.BlockStrandTwoOpenings

/-!
# Region 5a of the lower mate identity: the fully opened words and their openings (definitions)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; G1 hand CS, 2026-11-17, `lean/.sandbox/G1/direct_plans/CS/DESIGN57.md`).
Letters `Z = R ⊗ S'`, `Q = S ⊗ R'`, `W = R' ⊗ R`, `V = S' ⊗ S`; `f' = b_{Z,Q}`, `g' = b_{W,V}`, `P = cyclicShift R R' S S'`, `P' = cyclicShift S S' R R'`.
Both sides of the identity, `M := vmate ν_{Z,Q} ν_{V,W}⁻¹ (cyclicShiftBraid R R' S S')` and `Θ' := cyclicShiftBraid S S' R R'`, are 2-cells
`f' ⊙ P' ⇒ P ⊙ g'` in which the four block braidings `f'`, `b_{(S⊗R')⊗R,S'}` (of `P'`), `b_{(R⊗S')⊗S,R'}` (of `P`), `g'` are opened only partially and
cancelled at block level against different partners, so the comparison passes through FULLY OPENED words. This module defines them and
their openings; no theorem.

* `blockBraidFront X Y Z W`, `blockBraidBack X Y Z W`: the associator frames carrying `b_{X⊗Y,Z⊗W}` to `blockBraidFramed X Y Z W` (node F,
  `Cattrace.Bicategory.Monoidal.Weak.BlockBraidingTwoOpenings`); `blockBraidFramedIso X Y Z W : b_{X⊗Y,Z⊗W} ≅ Front ⊙ blockBraidFramed ⊙ Back`
  (three unit/counit insertions on each side).
* `cyclicShiftFramedLast R R' S S' : P ≅ a_{R,S',Q} ⊙ blockStrandFramed R S' S R' ⊙ a_{W,S',S}`: the node's steps R0, R1, R3 at `(S, S', R, R')`
  (`cyclicShiftPentR0 S S' R R'`, `braidNat (assoc R S' S) (𝟙 R')`, `cyclicShiftPentR3 S S' R R'`) with the unit `η_{R,V,R'}` and the
  counit `ε_{W,S',S}` inserted — `P`'s block braiding `b_{(R⊗S')⊗S,R'}` carried into the frame of node G′
  (`Cattrace.Bicategory.Monoidal.Weak.BlockStrandTwoOpenings`); the same at `(S, S', R, R')` frames `P'`.
* The fully opened words (all seven crossings single strands): `cyclicShiftOpenWord₀ = Front ⊙ blockBraidWordR R S' S R' ⊙ Back ⊙ a_{S,R',Z} ⊙
  blockStrandWord S R' R S' ⊙ a_{V,R',R}` (`f'` R-FIRST, i.e. `R_{Z,S,R'}` then `S_{R,S',S} ⊗ R'`, `S ⊗ S_{R,S',R'}`: strand order
  `[S'×S][R×S][S'×R'][R×R']`; `P'`'s crossing `[R×S'][R'×S'][S×S']`), `cyclicShiftOpenWord₀Θ` the same with `blockBraidWordL` (`f'` S-FIRST,
  `[S'×S][S'×R'][R×S][R×R']`); `cyclicShiftOpenWord₅ = a_{R,S',Q} ⊙ blockStrandWord R S' S R' ⊙ a_{W,S',S} ⊙ Front ⊙ blockBraidWordR R' R S' S ⊙ Back`
  (`P`'s crossing `[S×R'][S'×R'][R×R']`, `g'` R-first `[R×S'][R'×S'][R×S][R'×S]`), `cyclicShiftOpenWord₅Θ` with `blockBraidWordL R' R S' S`.
* The openings, M's way: `cyclicShiftOpen₀ : f' ⊙ P' ≅ cyclicShiftOpenWord₀` (`blockBraidOpenR R S' S R'` for `f'`, `blockStrandOpenNested S R' R S'`
  for `P'`: the hexagon `S_{S,W,S'}` of the node's R2, then `S' ⊗ S_{R',R,S'}`), `cyclicShiftOpen₅ : P ⊙ g' ≅ cyclicShiftOpenWord₅`
  (`blockStrandOpenAssoc R S' S R'` for `P`: `S_{Z,S,R'}` of the node's L2, then `S_{R,S',R'} ⊗ S`; `blockBraidOpenR R' R S' S` for `g'`: `R_{W,S',S}`
  of `cyclicShiftKitR`, then the two S-hexagons). Θ''s way: `cyclicShiftOpen₀Θ` (`blockBraidOpenL R S' S R'` = L1' `S_{R,S',Q}`;
  `blockStrandOpenAssoc S R' R S'` = L2' `S_{Q,R,S'}`), `cyclicShiftOpen₅Θ` (`blockStrandOpenNested R S' S R'` = R2' `S_{R,V,R'}`;
  `blockBraidOpenL R' R S' S` = R4' `S_{R',R,V}`).
* The dressings `cyclicShiftDressing₀ : cyclicShiftOpenWord₀ ≅ cyclicShiftOpenWord₀Θ`, `cyclicShiftDressing₅` (`blockBraidDressing` framed: the
  interchange of the two middle crossings).

**The plan (DESIGN57.md).** With explicit strand-level cores `X_M, X_Θ : cyclicShiftOpenWord₀ ⟹ cyclicShiftOpenWord₅` (next module):
(β₁) `cyclicShiftOpen₀ ≪≫ cyclicShiftDressing₀ = cyclicShiftOpen₀Θ` and (β₂) `cyclicShiftOpen₅ ≪≫ cyclicShiftDressing₅ = cyclicShiftOpen₅Θ`
(F `blockBraiding_openLeft_eq_openRight R S' S R'`, G″ `blockStrand_openNested_eq_openAssoc S R' R S'`; F′ at `R' R S' S`, G′ at `R S' S R'`;
module Region5c, hand CR); (α) `M = cyclicShiftOpen₀ ≪≫ X_M ≪≫ cyclicShiftOpen₅.symm` (Region5b); (β′) `Θ' = cyclicShiftOpen₀Θ ≪≫ X_Θ ≪≫
cyclicShiftOpen₅Θ.symm` (Region5d); (γ) `X_M = cyclicShiftDressing₀ ≪≫ X_Θ ≪≫ cyclicShiftDressing₅.symm` (Region6); assembly (Region7):
`M = O₀ X_M O₅⁻¹ = O₀ D₀ X_Θ D₅⁻¹ O₅⁻¹ = O₀Θ X_Θ O₅Θ⁻¹ = Θ'`.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region5a.lean`).** The mirror reverses the tensor order (`a ↔ a•`, `hexR ↔ hexS`,
`assocUnit ↔ assocCounit`, `b_{A,B} ↦ b_{B^m,A^m}`), so the four block braidings of the mirror identity are AGAIN instances of nodes F and G/G′,
with permuted letters and the roles of the two openings exchanged: `f'^m = braid (R' ⊗ S) (S' ⊗ R)` — F at `(X,Y,Z,W) = (R', S, S', R)`; the
mirror of `g'` likewise F at `(S, S', R, R')`-type letters (read them off `cyclicShiftMirror`); M^m opens `f'^m` S-FIRST (`blockBraidOpenL`, the mirror of
`R_{Z,S,R'}` is `S_{R',S,Z^m}`) and Θ'^m R-first — so `WordR ↔ WordL`, `OpenR ↔ OpenL` exchange between the `…` and `…Θ` definitions; the block-strand
braidings of `P^m, P'^m` (first factor carried to the END) are `strandBlock`-type: node G (`Cattrace.Bicategory.Monoidal.Weak.StrandBlockTwoOpenings`,
`strandBlockFramed/Word/OpenNested/OpenAssoc`) replaces node G′, with `OpenNested ↔ OpenAssoc` exchanged as `hexR ↔ hexS`; `cyclicShiftPentR0/R3 ↦
cyclicShiftMirrorPentR0/R3`, `braidNat (assoc R S' S) (𝟙 R') ↦ braidNat (𝟙 R') (assocInv S S' R)`-type (the mirror's R1), the inserted
`assocUnit R V R' ↦ assocCounit`, `assocCounit W S' S ↦ assocUnit`. No triangle identity is used in this module. BB derives the exact letters
from the mirror words (`cyclicShiftMirror`, `cyclicShiftMirrorBraidL/R`) — an atom map on brick NAMES, not a letter-for-letter transcription.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The front frame of node F's `blockBraidFramed X Y Z W`: `a_{X,Y,Z⊗W} ⊙ (X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} : (X ⊗ Y) ⊗ (Z ⊗ W) → (X ⊗ (Y ⊗ Z)) ⊗ W`. -/
abbrev blockBraidFront (X Y Z W : B) : (X ⊗ Y) ⊗ (Z ⊗ W) ⟶ (X ⊗ (Y ⊗ Z)) ⊗ W :=
  assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W

/-- The back frame of node F's `blockBraidFramed X Y Z W`: `a•_{Z,W⊗X,Y} ⊙ (a•_{Z,W,X} ⊗ Y) ⊙ a_{Z⊗W,X,Y} : Z ⊗ ((W ⊗ X) ⊗ Y) → (Z ⊗ W) ⊗ (X ⊗ Y)`. -/
abbrev blockBraidBack (X Y Z W : B) : Z ⊗ ((W ⊗ X) ⊗ Y) ⟶ (Z ⊗ W) ⊗ (X ⊗ Y) :=
  assocInv Z (W ⊗ X) Y ≫ (assocInv Z W X ⊗ₘ 𝟙 Y) ≫ assoc (Z ⊗ W) X Y

/-- `b_{X⊗Y,Z⊗W} ≅ blockBraidFront ⊙ blockBraidFramed X Y Z W ⊙ blockBraidBack`: the six associators of the frame inserted as three
unit/counit pairs on each side (`η_{X,Y,Z⊗W}`, `X ⊗ ε_{Y,Z,W}`, `ε_{X,Y⊗Z,W}`; `ε_{Z⊗W,X,Y}`, `η_{Z,W,X} ⊗ Y`, `η_{Z,W⊗X,Y}`). -/
def blockBraidFramedIso (X Y Z W : B) :
    braid (X ⊗ Y) (Z ⊗ W) ≅ blockBraidFront X Y Z W ≫ blockBraidFramed X Y Z W ≫ blockBraidBack X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit X Y (Z ⊗ W)) (braid (X ⊗ Y) (Z ⊗ W)) ≪⊗≫
    whiskerLeftIso (assoc X Y (Z ⊗ W))
      (whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y Z W)).symm
        (assocInv X Y (Z ⊗ W) ≫ braid (X ⊗ Y) (Z ⊗ W))) ≪⊗≫
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))
      (whiskerRightIso (assocCounit X (Y ⊗ Z) W).symm
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ braid (X ⊗ Y) (Z ⊗ W))) ≪⊗≫
    whiskerLeftIso (blockBraidFront X Y Z W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫
        braid (X ⊗ Y) (Z ⊗ W))
      (assocCounit (Z ⊗ W) X Y).symm ≪⊗≫
    whiskerLeftIso (blockBraidFront X Y Z W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫
        braid (X ⊗ Y) (Z ⊗ W) ≫ assocInv (Z ⊗ W) X Y)
      (whiskerRightIso (whiskerRightEquivCounit (assocUnit Z W X).symm Y).symm (assoc (Z ⊗ W) X Y)) ≪⊗≫
    whiskerLeftIso (blockBraidFront X Y Z W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫
        braid (X ⊗ Y) (Z ⊗ W) ≫ assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y))
      (whiskerRightIso (assocUnit Z (W ⊗ X) Y) ((assocInv Z W X ⊗ₘ 𝟙 Y) ≫ assoc (Z ⊗ W) X Y)) ≪⊗≫
    Iso.refl _

/-- `P = cyclicShift R R' S S' ≅ a_{R,S',Q} ⊙ blockStrandFramed R S' S R' ⊙ a_{W,S',S}`: the node's R0 (`cyclicShiftPentR0 S S' R R'`, inverted), R1
(the inverse naturality of `b` at `(a_{R,S',S}, U_{R'})`), the unit `η_{R,V,R'}`, R3 (`cyclicShiftPentR3 S S' R R'`), the counit `ε_{W,S',S}` — `P`'s
block braiding `b_{(R⊗S')⊗S,R'}` carried to `b_{R⊗(S'⊗S),R'}` in node G′'s frame. At `(S, S', R, R')` it frames `P'`. -/
def cyclicShiftFramedLast (R R' S S' : B) :
    cyclicShift R R' S S' ≅ assoc R S' (S ⊗ R') ≫ blockStrandFramed R S' S R' ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') (cyclicShiftPentR0 S S' R R').symm ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R')
      (whiskerRightIso (braidNat (assoc R S' S) (𝟙 R')).symm (assocInv R' R (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R'))
      (whiskerRightIso (assocUnit R (S' ⊗ S) R') (braid (R ⊗ (S' ⊗ S)) R' ≫ assocInv R' R (S' ⊗ S))) ≪⊗≫
    whiskerRightIso (cyclicShiftPentR3 S S' R R')
      (assocInv R (S' ⊗ S) R' ≫ braid (R ⊗ (S' ⊗ S)) R' ≫ assocInv R' R (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫
        braid (R ⊗ (S' ⊗ S)) R' ≫ assocInv R' R (S' ⊗ S))
      (assocCounit (R' ⊗ R) S' S).symm ≪⊗≫
    Iso.refl _

/-- The fully opened word of `f' ⊙ P'`, M's openings: `f'` R-first (`blockBraidWordR R S' S R'`, strands `[S'×S][R×S][S'×R'][R×R']`),
`P'`'s block braiding as `blockStrandWord S R' R S'` (`[R×S'][R'×S'][S×S']`). -/
abbrev cyclicShiftOpenWord₀ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R' ≫
    assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R

/-- The fully opened word of `f' ⊙ P'`, Θ''s openings: `f'` S-first (`blockBraidWordL R S' S R'`, `[S'×S][S'×R'][R×S][R×R']`). -/
abbrev cyclicShiftOpenWord₀Θ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R' ≫
    assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R

/-- The fully opened word of `P ⊙ g'`, M's openings: `P`'s block braiding as `blockStrandWord R S' S R'` (`[S×R'][S'×R'][R×R']`), `g'` R-first
(`blockBraidWordR R' R S' S`, `[R×S'][R'×S'][R×S][R'×S]`). -/
abbrev cyclicShiftOpenWord₅ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S ≫
    blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S

/-- The fully opened word of `P ⊙ g'`, Θ''s openings: `g'` S-first (`blockBraidWordL R' R S' S`, `[R×S'][R×S][R'×S'][R'×S]`). -/
abbrev cyclicShiftOpenWord₅Θ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S ≫
    blockBraidFront R' R S' S ≫ blockBraidWordL R' R S' S ≫ blockBraidBack R' R S' S

/-- M's opening of `f' ⊙ P'`: `f'` by `blockBraidOpenR R S' S R'` (the R-hexagon `R_{Z,S,R'}` of `cyclicShiftKitL`, then the two S-hexagons),
`P'` by `cyclicShiftFramedLast S S' R R'` and `blockStrandOpenNested S R' R S'` (the S-hexagon `S_{S,W,S'}` of the node's R2, then `S' ⊗ S_{R',R,S'}`). -/
def cyclicShiftOpen₀ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShiftOpenWord₀ R R' S S' :=
  whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
      whiskerLeftIso (blockBraidFront R S' S R')
        (whiskerRightIso (blockBraidOpenR R S' S R') (blockBraidBack R S' S R')))
    (cyclicShift S S' R R') ≪⊗≫
  whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
    (cyclicShiftFramedLast S S' R R' ≪≫
      whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandOpenNested S R' R S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
  Iso.refl _

/-- Θ''s opening of `f' ⊙ P'`: `f'` by `blockBraidOpenL R S' S R'` (L1' = `S_{R,S',Q}`, then the two R-hexagons), `P'` by
`blockStrandOpenAssoc S R' R S'` (L2' = `S_{Q,R,S'}`, then `S_{S,R',S'} ⊗ R`). -/
def cyclicShiftOpen₀Θ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShiftOpenWord₀Θ R R' S S' :=
  whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
      whiskerLeftIso (blockBraidFront R S' S R')
        (whiskerRightIso (blockBraidOpenL R S' S R') (blockBraidBack R S' S R')))
    (cyclicShift S S' R R') ≪⊗≫
  whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
    (cyclicShiftFramedLast S S' R R' ≪≫
      whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandOpenAssoc S R' R S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
  Iso.refl _

/-- M's opening of `P ⊙ g'`: `P` by `cyclicShiftFramedLast R R' S S'` and `blockStrandOpenAssoc R S' S R'` (`S_{Z,S,R'}` of the node's L2, then
`S_{R,S',R'} ⊗ S`), `g'` by `blockBraidOpenR R' R S' S` (`R_{W,S',S}` of `cyclicShiftKitR`, then `S_{R',R,S'} ⊗ S`, `S' ⊗ S_{R',R,S}`). -/
def cyclicShiftOpen₅ (R R' S S' : B) :
    cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ cyclicShiftOpenWord₅ R R' S S' :=
  whiskerRightIso (cyclicShiftFramedLast R R' S S' ≪≫
      whiskerLeftIso (assoc R S' (S ⊗ R'))
        (whiskerRightIso (blockStrandOpenAssoc R S' S R') (assoc (R' ⊗ R) S' S)))
    (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
  whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
    (blockBraidFramedIso R' R S' S ≪≫
      whiskerLeftIso (blockBraidFront R' R S' S)
        (whiskerRightIso (blockBraidOpenR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
  Iso.refl _

/-- Θ''s opening of `P ⊙ g'`: `P` by `blockStrandOpenNested R S' S R'` (R2' = `S_{R,V,R'}`, then `R ⊗ S_{S',S,R'}`), `g'` by
`blockBraidOpenL R' R S' S` (R4' = `S_{R',R,V}`, then the two R-hexagons). -/
def cyclicShiftOpen₅Θ (R R' S S' : B) :
    cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  whiskerRightIso (cyclicShiftFramedLast R R' S S' ≪≫
      whiskerLeftIso (assoc R S' (S ⊗ R'))
        (whiskerRightIso (blockStrandOpenNested R S' S R') (assoc (R' ⊗ R) S' S)))
    (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
  whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
    (blockBraidFramedIso R' R S' S ≪≫
      whiskerLeftIso (blockBraidFront R' R S' S)
        (whiskerRightIso (blockBraidOpenL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
  Iso.refl _

/-- The dressing of the two full openings of `f'`: `blockBraidDressing R S' S R'` (the interchange of `[R×S]` and `[S'×R']`) in the frame. -/
def cyclicShiftDressing₀ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₀Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R')
      (whiskerRightIso (blockBraidDressing R S' S R')
        (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- The dressing of the two full openings of `g'`: `blockBraidDressing R' R S' S` (the interchange of `[R'×S']` and `[R×S]`) in the frame. -/
def cyclicShiftDressing₅ (R R' S S' : B) : cyclicShiftOpenWord₅ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S)
      (whiskerRightIso (blockBraidDressing R' R S' S) (blockBraidBack R' R S' S)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory

end Cattrace
