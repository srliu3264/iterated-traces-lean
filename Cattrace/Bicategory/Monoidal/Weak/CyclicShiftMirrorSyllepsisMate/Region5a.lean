import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.StrandBlockTwoOpenings

/-!
# Region 5a of the MIRROR mate identity: the fully opened words and their openings (definitions)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate`; G1 hand BB, 2026-11-17): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a` (landing 20261117T223548-G1-1572689, md5 c21bf77b) through the dictionary of
`def_shadow_functor_either_side` — an atom map on brick NAMES and letters (`lean/.sandbox/G1/direct_plans/BB/cs/gen_region5a_mirror.py`,
`DICTIONARY.md`). No theorem: the content is that the eleven definitions typecheck.
Letters `Zᵐ = S' ⊗ R`, `Qᵐ = R' ⊗ S`, `Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`; `f'ᵐ = b_{Qᵐ,Zᵐ}`, `g'ᵐ = b_{Vᵐ,Wᵐ}`; `Pᵐ = cyclicShiftMirror R R' S S' : Qᵐ ⊗ Zᵐ → Vᵐ ⊗ Wᵐ`,
`P'ᵐ = cyclicShiftMirror S S' R R' : Zᵐ ⊗ Qᵐ → Wᵐ ⊗ Vᵐ`. Both sides of the mirror identity, `Mᵐ := vmate ν_{Qᵐ,Zᵐ} ν_{Wᵐ,Vᵐ}⁻¹ (cyclicShiftMirrorBraid R R' S S')`
and `Θ'ᵐ := cyclicShiftMirrorBraid S S' R R'`, are 2-cells `f'ᵐ ⊙ P'ᵐ ⇒ Pᵐ ⊙ g'ᵐ`; the comparison passes through the FULLY OPENED words below.

The generic frames `blockBraidFront`, `blockBraidBack`, `blockBraidFramedIso` are Region5a's (imported, not redefined); node G's framed word
`strandBlockFramed R' S S' R : ((R' ⊗ S) ⊗ S') ⊗ R → S ⊗ (S' ⊗ (R ⊗ R'))` is reached from `Qᵐ ⊗ Zᵐ` by the single associator `a•_{Qᵐ,S',R}` and
left by `a•_{S,S',Wᵐ}`, as the lower reaches node G′'s by `a_{R,S',Q}` and `a_{W,S',S}`: no `strandBlockFront/Back` is needed.

## DICTIONARY (lower → mirror; what CR's and CS's mirrors of Regions 5b-7 follow)

The general rule (`CyclicShiftBraidingMirror.lean` l. 12-21): every 0-cell word reversed; `assoc X Y Z ↔ assocInv Z Y X`; `𝟙 X ⊗ₘ f ↔ f ⊗ₘ 𝟙 X`;
`braid X Y ↔ braid Y X`; `hexR A B C ↔ hexS C B A`; `assocUnit X Y Z ↔ (assocCounit Z Y X).symm`; `braidNat f g ↔ braidNat gᵐ fᵐ`; whiskering sides
and composition order unchanged. Applied to the bricks:

* Node F (`blockBraid*`): `b_{X⊗Y,Z⊗W} ↦ b_{W⊗Z,Y⊗X}`, so F at `(X,Y,Z,W)` ↦ F at `(W,Z,Y,X)`: `f' = F(R,S',S,R') ↦ f'ᵐ = F(R',S,S',R)`,
  `g' = F(R',R,S',S) ↦ g'ᵐ = F(S,S',R,R')`. The two openings EXCHANGE: `R_{X⊗Y,Z,W} ↦ S_{W,Z,Y⊗X}` = the S-hexagon `S_{X',Y',Z'⊗W'}` of the mirror
  letters, so `blockBraidOpenR ↔ blockBraidOpenL`, `blockBraidWordR ↔ blockBraidWordL`; hence `(blockBraidDressing X Y Z W : WordR ≅ WordL) ↦
  (blockBraidDressing W Z Y X).symm`. Mᵐ opens `f'ᵐ`, `g'ᵐ` S-first (the mirror of `Λ_L`'s `R_{Z,S,R'}` is `Λᵐ_L`'s `S_{R',S,Zᵐ}`; of `Λ_R`'s `R_{W,S',S}`
  is `Λᵐ_R`'s `S_{S,S',Wᵐ}`), Θ'ᵐ opens them R-first (`Θᵐ_L`'s L1 at `(S,S',R,R')` is `R_{Qᵐ,S',R}`; `Θᵐ_R`'s R4 at `(S,S',R,R')` is `R_{Vᵐ,R,R'}`).
* Node G′ (`blockStrand*`, block `X⊗(Y⊗Z)` past strand `W`) ↦ node G (`strandBlock*`, strand past block): `b_{X⊗(Y⊗Z),W} ↦ b_{W,(Z⊗Y)⊗X}`, so
  G′ at `(X,Y,Z,W)` ↦ G at `(W,Z,Y,X)`: `P`'s `G′(R,S',S,R') ↦ Pᵐ`'s `G(R',S,S',R)`, `P'`'s `G′(S,R',R,S') ↦ P'ᵐ`'s `G(S',R,R',S)`. The two openings do
  NOT exchange: `S_{X,Y⊗Z,W} ↦ R_{W,Z⊗Y,X}` is G's `R_{X',Y'⊗Z',W'}`, so `blockStrandOpenNested ↦ strandBlockOpenNested` and
  `blockStrandOpenAssoc ↦ strandBlockOpenAssoc` (the `hexS ↔ hexR` exchange is absorbed in `G′ ↔ G`). Mᵐ opens `P'ᵐ` nested (`Θᵐ_R`'s R2 =
  `R_{S',Wᵐ,S}`) and `Pᵐ` along the associator (`Θᵐ_L`'s L2 = `R_{R',S,Zᵐ}`); Θ'ᵐ opens `P'ᵐ` along the associator (L2ᵐ at `(S,S',R,R')` =
  `R_{S',R,Qᵐ}`) and `Pᵐ` nested (R2ᵐ at `(S,S',R,R')` = `R_{R',Vᵐ,R}`) — the same pattern as the lower.
* Frames: `a_{S,R',Z} = assoc S R' (R ⊗ S') ↦ assocInv (S' ⊗ R) R' S`; `a_{V,R',R} ↦ assocInv R R' (S ⊗ S')`; `a_{R,S',Q} ↦ assocInv (R' ⊗ S) S' R`;
  `a_{W,S',S} ↦ assocInv S S' (R ⊗ R')`.
* `cyclicShiftFramedLast`: `cyclicShiftPentR0/R3 S S' R R' ↦ cyclicShiftMirrorPentR0/R3 S S' R R'`; `braidNat (assoc R S' S) (𝟙 R') ↦
  braidNat (𝟙 R') (assocInv S S' R)`; `assocUnit R (S' ⊗ S) R' ↦ (assocCounit R' (S ⊗ S') R).symm`; `(assocCounit (R' ⊗ R) S' S).symm ↦
  assocUnit S S' (R ⊗ R')`; `blockStrandFramed R S' S R' ↦ strandBlockFramed R' S S' R`.
* Names: `cyclicShiftX ↦ cyclicShiftMirrorX` mechanically (`cyclicShiftMirrorFramedLast` frames the FIRST factor's crossing).
* The brick theorems Regions 5c/6 will cite: F `blockBraiding_openLeft_eq_openRight R' S S' R` and `… S S' R R'` (now read as
  `OpenL ≪≫ Dressing.symm = OpenR`), G `strandBlock_openNested_eq_openAssoc S' R R' S` and `… R' S S' R` (for `P'ᵐ`, `Pᵐ`); for `Midᵐ`
  the G′ twin at `S' R R' S`-type letters (`DICTIONARY.md`). No triangle identity in this module.

The plan is the mirror of DESIGN57.md: (β₁ᵐ) `cyclicShiftMirrorOpen₀ ≪≫ cyclicShiftMirrorDressing₀ = cyclicShiftMirrorOpen₀Θ`, (β₂ᵐ) likewise at `₅`;
(αᵐ) `Mᵐ = O₀ᵐ ≪≫ X_Mᵐ ≪≫ (O₅ᵐ).symm`; (β′ᵐ) `Θ'ᵐ = O₀Θᵐ ≪≫ X_Θᵐ ≪≫ (O₅Θᵐ).symm`; (γᵐ) `X_Mᵐ = D₀ᵐ ≪≫ X_Θᵐ ≪≫ (D₅ᵐ).symm`; assembly as the lower.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- `Pᵐ = cyclicShiftMirror R R' S S' ≅ a•_{Qᵐ,S',R} ⊙ strandBlockFramed R' S S' R ⊙ a•_{S,S',Wᵐ}`: the mirror node's R0 (`cyclicShiftMirrorPentR0 S S' R R'`,
inverted), R1 (the inverse naturality of `b` at `(U_{R'}, a•_{S,S',R})`), the counit `ε_{R',Vᵐ,R}` inverted, R3 (`cyclicShiftMirrorPentR3 S S' R R'`),
the unit `η_{S,S',Wᵐ}` — `Pᵐ`'s block braiding `b_{R',S⊗(S'⊗R)}` (the FIRST factor `R'` carried to the end; the name keeps the lower's
`FramedLast` mechanically) carried to `b_{R',(S⊗S')⊗R}` in node G's frame (`strandBlockFramed`, `Cattrace.Bicategory.Monoidal.Weak.StrandBlockTwoOpenings`).
At `(S, S', R, R')` it frames `P'ᵐ`. The mirror of `cyclicShiftFramedLast`, cell for cell. -/
def cyclicShiftMirrorFramedLast (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≅ assocInv (R' ⊗ S) S' R ≫ strandBlockFramed R' S S' R ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) (cyclicShiftMirrorPentR0 S S' R R').symm ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (braidNat (𝟙 R') (assocInv S S' R)).symm (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R))
      (whiskerRightIso (assocCounit R' (S ⊗ S') R).symm (braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPentR3 S S' R R')
      (assoc R' (S ⊗ S') R ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫
        braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R')
      (assocUnit S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- The fully opened word of `f'ᵐ ⊙ P'ᵐ`, Mᵐ's openings: `f'ᵐ` S-FIRST (`blockBraidWordL R' S S' R`, crossings `S/S', S/R, R'/S', R'/R`),
`P'ᵐ`'s block braiding as `strandBlockWord S' R R' S` (`S'/R, S'/R', S'/S`). The mirror of `cyclicShiftOpenWord₀` (whose `f'` is R-first). -/
abbrev cyclicShiftMirrorOpenWord₀ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R ≫
    assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S')

/-- The fully opened word of `f'ᵐ ⊙ P'ᵐ`, Θ'ᵐ's openings: `f'ᵐ` R-FIRST (`blockBraidWordR R' S S' R`, `S/S', R'/S', S/R, R'/R`). -/
abbrev cyclicShiftMirrorOpenWord₀Θ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R ≫
    assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S')

/-- The fully opened word of `Pᵐ ⊙ g'ᵐ`, Mᵐ's openings: `Pᵐ`'s block braiding as `strandBlockWord R' S S' R` (`R'/S, R'/S', R'/R`), `g'ᵐ` S-first
(`blockBraidWordL S S' R R'`, `S'/R, S'/R', S/R, S/R'`). -/
abbrev cyclicShiftMirrorOpenWord₅ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫
    blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R'

/-- The fully opened word of `Pᵐ ⊙ g'ᵐ`, Θ'ᵐ's openings: `g'ᵐ` R-first (`blockBraidWordR S S' R R'`, `S'/R, S/R, S'/R', S/R'`). -/
abbrev cyclicShiftMirrorOpenWord₅Θ (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫
    blockBraidFront S S' R R' ≫ blockBraidWordR S S' R R' ≫ blockBraidBack S S' R R'

/-- Mᵐ's opening of `f'ᵐ ⊙ P'ᵐ`: `f'ᵐ` by `blockBraidOpenL R' S S' R` (the S-hexagon `S_{R',S,Zᵐ}` of `cyclicShiftMirrorKitL`, then the two
R-hexagons), `P'ᵐ` by `cyclicShiftMirrorFramedLast S S' R R'` and `strandBlockOpenNested S' R R' S` (the R-hexagon `R_{S',Wᵐ,S}` of the mirror
node's R2, then `R_{S',R,R'} ⊗ S`). -/
def cyclicShiftMirrorOpen₀ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorOpenWord₀ R R' S S' :=
  whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
      whiskerLeftIso (blockBraidFront R' S S' R)
        (whiskerRightIso (blockBraidOpenL R' S S' R) (blockBraidBack R' S S' R)))
    (cyclicShiftMirror S S' R R') ≪⊗≫
  whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
    (cyclicShiftMirrorFramedLast S S' R R' ≪≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockOpenNested S' R R' S) (assocInv R R' (S ⊗ S')))) ≪⊗≫
  Iso.refl _

/-- Θ'ᵐ's opening of `f'ᵐ ⊙ P'ᵐ`: `f'ᵐ` by `blockBraidOpenR R' S S' R` (L1'ᵐ = `R_{Qᵐ,S',R}`, then the two S-hexagons), `P'ᵐ` by
`strandBlockOpenAssoc S' R R' S` (L2'ᵐ = `R_{S',R,Qᵐ}`, then `R ⊗ R_{S',R',S}`). -/
def cyclicShiftMirrorOpen₀Θ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorOpenWord₀Θ R R' S S' :=
  whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
      whiskerLeftIso (blockBraidFront R' S S' R)
        (whiskerRightIso (blockBraidOpenR R' S S' R) (blockBraidBack R' S S' R)))
    (cyclicShiftMirror S S' R R') ≪⊗≫
  whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
    (cyclicShiftMirrorFramedLast S S' R R' ≪≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockOpenAssoc S' R R' S) (assocInv R R' (S ⊗ S')))) ≪⊗≫
  Iso.refl _

/-- Mᵐ's opening of `Pᵐ ⊙ g'ᵐ`: `Pᵐ` by `cyclicShiftMirrorFramedLast R R' S S'` and `strandBlockOpenAssoc R' S S' R` (`R_{R',S,Zᵐ}` of the mirror
node's L2, then `S ⊗ R_{R',S',R}`), `g'ᵐ` by `blockBraidOpenL S S' R R'` (`S_{S,S',Wᵐ}` of `cyclicShiftMirrorKitR`, then `S ⊗ R_{S',R,R'}`,
`R_{S,R,R'} ⊗ S'`). -/
def cyclicShiftMirrorOpen₅ (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  whiskerRightIso (cyclicShiftMirrorFramedLast R R' S S' ≪≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R)
        (whiskerRightIso (strandBlockOpenAssoc R' S S' R) (assocInv S S' (R ⊗ R'))))
    (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
    (blockBraidFramedIso S S' R R' ≪≫
      whiskerLeftIso (blockBraidFront S S' R R')
        (whiskerRightIso (blockBraidOpenL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
  Iso.refl _

/-- Θ'ᵐ's opening of `Pᵐ ⊙ g'ᵐ`: `Pᵐ` by `strandBlockOpenNested R' S S' R` (R2'ᵐ = `R_{R',Vᵐ,R}`, then `R_{R',S,S'} ⊗ R`), `g'ᵐ` by
`blockBraidOpenR S S' R R'` (R4'ᵐ = `R_{Vᵐ,R,R'}`, then the two S-hexagons). -/
def cyclicShiftMirrorOpen₅Θ (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  whiskerRightIso (cyclicShiftMirrorFramedLast R R' S S' ≪≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R)
        (whiskerRightIso (strandBlockOpenNested R' S S' R) (assocInv S S' (R ⊗ R'))))
    (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
    (blockBraidFramedIso S S' R R' ≪≫
      whiskerLeftIso (blockBraidFront S S' R R')
        (whiskerRightIso (blockBraidOpenR S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
  Iso.refl _

/-- The dressing of the two full openings of `f'ᵐ`: `(blockBraidDressing R' S S' R).symm` (the interchange of `S/R` and `R'/S'`) in the frame —
INVERTED against the lower, since Mᵐ's word is the brick's `WordL` and Θ'ᵐ's its `WordR`. -/
def cyclicShiftMirrorDressing₀ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₀Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R)
      (whiskerRightIso (blockBraidDressing R' S S' R).symm
        (blockBraidBack R' S S' R ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The dressing of the two full openings of `g'ᵐ`: `(blockBraidDressing S S' R R').symm` (the interchange of `S/R` and `S'/R'`) in the frame,
inverted against the lower as `cyclicShiftMirrorDressing₀`. -/
def cyclicShiftMirrorDressing₅ (R R' S S' : B) : cyclicShiftMirrorOpenWord₅ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R')
      (whiskerRightIso (blockBraidDressing S S' R R').symm (blockBraidBack S S' R R')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory

end Cattrace
