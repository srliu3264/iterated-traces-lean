import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding

/-!
# The mirrored cyclic shift against the braiding of two blocks

DAG node `lem_cyclic_shift_braiding_compat_mirror`: the mirror image of `lem_cyclic_shift_braiding_compat`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`), with the order of all tensor factors reversed, the form the
UPPER side of `def_shadow_rearrangement_either_side` needs (its stage (s3) for the second shadow of Theorem 6.18,
`iterated_traces.tex` lines 1244-1257, where the braiding stands before `M`). Stated with its 2-cell constructed in
full (no `sorry`), as the mirror module is.

The mirror dictionary (`def_shadow_functor_either_side`): every 0-cell word has its tensor factors reversed;
`a_{X,Y,Z} ↔ a•_{Z,Y,X}` (`assoc X Y Z ↔ assocInv Z Y X`), `X ⊗ f ↔ f ⊗ X`, `b_{X,Y} ↔ b_{Y,X}`, the hexagon modifications
`R_{A,B,C} ↔ S_{C,B,A}` (`hexR A B C ↔ hexS C B A`), the pentagonator `π_{A,B,C,D} ↔ π•_{D,C,B,A}` (`pentagonator A B C D ↔
pentRev D C B A`, the full reversal), the unit `η_a ↔ ε_a⁻¹` (`assocUnit ↔ assocCounit.symm`), the syllepsis `ν_{X,Y} ↔ ν_{Y,X}`
(`syllepsis X Y ↔ syllepsis Y X`), the pseudonaturality 2-cell `b_{(f,g)} ↔ b_{(g^m,f^m)}` (`braidNat f g ↔ braidNat g^m f^m`),
`whiskerLeftEquiv* X ↔ whiskerRightEquiv* _ X`, and each variation (V1)-(V4) along an edge ↔ the same variation along the
mirrored edge (the composition order of 1-cells is unchanged). The variation helpers `varSrcFirst`, `varTgtFirst`,
`varSrcLast`, `varTgtLast`, the full reversal `fullMate` and `pentRev` live in `Cattrace.Bicategory.Monoidal.Basic`
(section Variations), the hexagons `hexR`, `hexS` and the whiskered units/counits in `Cattrace.Bicategory.Monoidal.Braided`,
`syllepsis` in `Cattrace.Bicategory.Monoidal.Sylleptic`.

Letters: for 0-cells `R, R', S, S'` the mirrored blocks are `Q^m := R' ⊗ S`, `Z^m := S' ⊗ R`, `W^m := R ⊗ R'`,
`V^m := S ⊗ S'` (the mirrors of G2's `Q = S ⊗ R'`, `Z = R ⊗ S'`, `W = R' ⊗ R`, `V = S' ⊗ S`).

* `Cattrace.BraidedMonoidalBicategory.cyclicShiftMirror R R' S S'`: the coherence 1-cell
  `P^{mir}_{R,S} : (R' ⊗ S) ⊗ (S' ⊗ R) → (S ⊗ S') ⊗ (R ⊗ R')`,
  `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'}`, which carries the first tensor factor
  `R'` to the last place (the mirror of `cyclicShift`, which carries the last factor to the front); `P^{mir}_{S,R}` is
  `cyclicShiftMirror S S' R R'`.
* `cyclicShiftMirrorMid R R' S S'`: the middle 1-cell `Mid^m = a•_{Z^m,R',S} ⊙ b_{Z^m⊗R',S} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',W^m}`,
  `(S'R)(R'S) → ((S'R)R')S → S((S'R)R') → S(S'(RR')) → (SS')(RR')`: the single factor `S` crosses the block `(S'R)R'` once,
  from the right.
* `cyclicShiftMirrorBraidL`, `cyclicShiftMirrorBraidR`: the explicit 2-isomorphisms `Θ^m_L : b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ≅ Mid^m`
  (the node's steps L1-L5) and `Θ^m_R : P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'} ≅ Mid^m` (steps R0-R8), composites of the library's cells
  (`hexR`, `hexS`, `pentRev`, `braidNat`, `syllepsis`, `assocUnit`, `assocCounit`, the variations, `whiskerRightEquivCounit`,
  `whiskerLeftEquivUnit`) glued with `≪⊗≫`, which inserts only the associators and unitors of `B`; each step is the
  mirror of the corresponding step of `cyclicShiftBraidL`, `cyclicShiftBraidR`.
* `cyclicShiftMirrorBraid := cyclicShiftMirrorBraidL ≪≫ cyclicShiftMirrorBraidR.symm`, the node's
  `Θ^{mir}_{R,S} = Θ^m_L · (Θ^m_R)⁻¹`, a definite 2-isomorphism `b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ≅ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}` in
  `B((S' ⊗ R) ⊗ (R' ⊗ S), (S ⊗ S') ⊗ (R ⊗ R'))`; and the node's literal claim `exists_isIso_braid_cyclicShiftMirror : ∃ Θ, IsIso Θ`.
  Everything is stated under `SyllepticMonoidalBicategoryStruct` (only the braided structure and the two syllepsis
  components `ν_{S'⊗R,R'}`, `ν_{S',R⊗R'}` are used); `SymmetricMonoidalBicategory`, the node's hypothesis, is an instance.

`Θ^{mir}` is not an instance of `cyclicShiftBraid` at other 0-cells (every associator points the other way); it is its
mirror image, cell for cell.

## Conventions

As in `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`: composition is diagrammatic, `X ⊗ Y`, `f ⊗ₘ g`, `𝟙 X ⊗ₘ f` for the
node's `X ⊗ f`; `a•` is `assocInv`; the node's `a^•_{X,Y,Z}` is `assocInv X Y Z : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The coherence 1-cell `P^{mir}_{R,S} : (R' ⊗ S) ⊗ (S' ⊗ R) → (S ⊗ S') ⊗ (R ⊗ R')` of the upper side of
`def_shadow_rearrangement_either_side` (the mirror of `cyclicShift`): `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ a_{S,S'⊗R,R'} ⊙
(U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'}`, through `R'(S(S'R)) → (S(S'R))R' → S((S'R)R') → S(S'(RR'))`; it carries the first
tensor factor `R'` to the last place. `P^{mir}_{S,R}` is `cyclicShiftMirror S S' R R'`. -/
abbrev cyclicShiftMirror (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫
    (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')

end BraidedMonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section CyclicShiftMirrorBraid

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The middle 1-cell `Mid^m := a•_{Z^m,R',S} ⊙ b_{Z^m R',S} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',W^m}` of the node's proof
(`Z^m := S' ⊗ R`, `W^m := R ⊗ R'`), `(S'R)(R'S) → ((S'R)R')S → S((S'R)R') → S(S'(RR')) → (SS')(RR')`: the single factor `S`
crosses the block `(S'R)R'` once (the mirror of `cyclicShiftMid`). -/
abbrev cyclicShiftMirrorMid (R R' S S' : B) : (S' ⊗ R) ⊗ (R' ⊗ S) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  assocInv (S' ⊗ R) R' S ≫ braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')

/-- `Θ^m_L : b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ≅ Mid^m`, the node's steps L1-L5 (`Z^m := S' ⊗ R`), the mirror of
`cyclicShiftBraidL`: L1 the hexagon `R_{Z^m,R',S}` by (V1) along `a_{Z^m,R',S}` (`varSrcFirst` with `assocCounit`,
`hexR Z^m R' S`); L2 the hexagon `R_{R',S,Z^m}` by (V1) along `a_{R',S,Z^m}`; L3 `S⁻¹_{R',Z^m,S}` (`hexS R' Z^m S`) on
`(R' ⊗ b_{Z^m,S}) ⊙ a•_{R',S,Z^m} ⊙ (b_{R',S} ⊗ Z^m)`, then `a_{R',Z^m,S} ⊙ a•_{R',Z^m,S}` cancelled by the inverse unit of `a` and
`a•_{S,R',Z^m} ⊙ a_{S,R',Z^m}` by the counit; L4 the inverse pseudonaturality 2-cell of `b` at `(b_{R',Z^m}, U_S)`; L5 the full
twist `(b_{Z^m,R'} ⊗ S) ⊙ (b_{R',Z^m} ⊗ S) ≅ U_{(Z^m R')S}` cancelled by the syllepsis `ν_{Z^m,R'} = ν_{S'⊗R,R'}`
(`whiskerRightEquivCounit (syllepsis Z^m R') S`: tensorator, `ν ⊗ U_S`, unit constraint). `≪⊗≫` inserts the associators
and unitors of `B` between the steps. -/
def cyclicShiftMirrorBraidL (R R' S S' : B) :
    braid (S' ⊗ R) (R' ⊗ S) ≫ cyclicShiftMirror R R' S S' ≅ cyclicShiftMirrorMid R R' S S' :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerRightIso (varSrcFirst (assocCounit (S' ⊗ R) R' S) (hexR (S' ⊗ R) R' S))
      (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫
        assocInv S S' (R ⊗ R')) ≪⊗≫
    -- L2
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S) ≫ assoc R' (S' ⊗ R) S ≫
        (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))
      (whiskerRightIso (varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)))
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L3: `S⁻¹`
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S) ≫ assoc R' (S' ⊗ R) S)
      (whiskerRightIso (hexS R' (S' ⊗ R) S).symm
        (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫
          assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit R' (S' ⊗ R) S).symm
        (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫
          (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S) ≫ braid (R' ⊗ (S' ⊗ R)) S)
      (whiskerRightIso (assocCounit S R' (S' ⊗ R))
        ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (braidNat (braid R' (S' ⊗ R)) (𝟙 S)).symm
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (S' ⊗ R) R' S)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis (S' ⊗ R) R') S)
        (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- The reversed pentagonator `π•_{R,R',S,S'}` (`pentRev R R' S S'`, the mirror of `π_{S',S,R',R}`) varied by (V1) along
`U_R ⊗ a•_{R',S,S'}`, (V1) along `a•_{R,Q^m,S'}` and (V4) along `a•_{W^m,S,S'}` (the node's step R0; `Q^m := R' ⊗ S`,
`W^m := R ⊗ R'`; the mirror of `cyclicShiftPentR0`):
`(a•_{R,R',S} ⊗ S') ⊙ a_{W^m,S,S'} ≅ a_{R,Q^m,S'} ⊙ (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',S⊗S'}`. -/
def cyclicShiftMirrorPentR0 (R R' S S' : B) :
    (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≅
      assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  varTgtLast (assocCounit (R ⊗ R') S S').symm
    (varSrcFirst (assocUnit R (R' ⊗ S) S').symm
      (varSrcFirst (whiskerLeftEquivUnit R (assocUnit R' S S')).symm (pentRev R R' S S')) ≪⊗≫
      Iso.refl ((assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≫
        assocInv (R ⊗ R') S S'))

/-- The reversed pentagonator `π•_{S',R,R',S}` (`pentRev S' R R' S`, the mirror of `π_{S,R',R,S'}`) varied by (V2) along
`a•_{S',R,Q^m}` and (V3) along `a•_{S',R,R'} ⊗ S` (the node's step R3; the mirror of `cyclicShiftPentR3`):
`a_{S',R,Q^m} ⊙ (S' ⊗ a•_{R,R',S}) ⊙ a•_{S',W^m,S} ≅ a•_{Z^m,R',S} ⊙ (a_{S',R,R'} ⊗ S)`. -/
def cyclicShiftMirrorPentR3 (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) :=
  varSrcLast (whiskerRightEquivCounit (assocCounit S' R R') S).symm
    (Iso.refl ((assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) ≫
        (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
      varTgtFirst (assocUnit S' R (R' ⊗ S)).symm (pentRev S' R R' S))

/-- The hexagon `R_{W^m,S,S'}` (`hexR (R ⊗ R') S S'`, the mirror of `S_{S',S,W}`) varied by (V1) along `a_{W^m,S,S'}` and (V3)
along `a_{S,S',W^m}` (the node's step R4; the mirror of `cyclicShiftHexR4`):
`b_{W^m,S⊗S'} ≅ a•_{W^m,S,S'} ⊙ (b_{W^m,S} ⊗ S') ⊙ a_{S,W^m,S'} ⊙ (S ⊗ b_{W^m,S'}) ⊙ a•_{S,S',W^m}`. -/
def cyclicShiftMirrorHexR4 (R R' S S' : B) :
    braid (R ⊗ R') (S ⊗ S') ≅
      (assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫
        (𝟙 S ⊗ₘ braid (R ⊗ R') S')) ≫ assocInv S S' (R ⊗ R') :=
  varSrcLast (assocUnit S S' (R ⊗ R'))
    (varSrcFirst (assocCounit (R ⊗ R') S S') (hexR (R ⊗ R') S S'))

/-- `Θ^m_R : P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'} ≅ Mid^m`, the node's steps R0-R8 (`Q^m := R' ⊗ S`, `Z^m := S' ⊗ R`, `W^m := R ⊗ R'`), the
mirror of `cyclicShiftBraidR`: R0 `cyclicShiftMirrorPentR0⁻¹` on `a_{R,Q^m,S'} ⊙ (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',V^m}`; R1 the
inverse pseudonaturality 2-cell of `b` at `(U_{S'}, a•_{R,R',S})`; R2 the hexagon `R_{S',W^m,S}` by (V1) along `a_{S',W^m,S}`;
R3 `cyclicShiftMirrorPentR3` on the first three factors; R4 `cyclicShiftMirrorHexR4` on `b_{W^m,V^m}`; R5 `S⁻¹_{W^m,S',S}` on
`(W^m ⊗ b_{S',S}) ⊙ a•_{W^m,S,S'} ⊙ (b_{W^m,S} ⊗ S')`, then `a_{W^m,S',S} ⊙ a•_{W^m,S',S}` and `a•_{S,W^m,S'} ⊙ a_{S,W^m,S'}` cancelled;
R6 the inverse pseudonaturality 2-cell of `b` at `(b_{W^m,S'}, U_S)`; R7 the full twist `(b_{S',W^m} ⊗ S) ⊙ (b_{W^m,S'} ⊗ S) ≅
U_{(S'W^m)S}` cancelled by the syllepsis `ν_{S',W^m} = ν_{S',R⊗R'}`; R8 the pseudonaturality 2-cell of `b` at `(a_{S',R,R'}, U_S)`. -/
def cyclicShiftMirrorBraidR (R R' S S' : B) :
    cyclicShiftMirror S S' R R' ≫ braid (R ⊗ R') (S ⊗ S') ≅ cyclicShiftMirrorMid R R' S S' :=
  Iso.refl _ ≪⊗≫
    -- R0
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)))
      (whiskerRightIso (cyclicShiftMirrorPentR0 R R' S S').symm (braid (R ⊗ R') (S ⊗ S'))) ≪⊗≫
    -- R1
    whiskerLeftIso (assoc S' R (R' ⊗ S))
      (whiskerRightIso (braidNat (𝟙 S') (assocInv R R' S)).symm
        (assoc (R ⊗ R') S S' ≫ braid (R ⊗ R') (S ⊗ S'))) ≪⊗≫
    -- R2
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))
      (whiskerRightIso (varSrcFirst (assocCounit S' (R ⊗ R') S) (hexR S' (R ⊗ R') S))
        (braid (R ⊗ R') (S ⊗ S'))) ≪⊗≫
    -- R3
    whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
      ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫
        braid (R ⊗ R') (S ⊗ S')) ≪⊗≫
    -- R4
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
        assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
      (cyclicShiftMirrorHexR4 R R' S S') ≪⊗≫
    -- R5: `S⁻¹`
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
        assoc (R ⊗ R') S' S)
      (whiskerRightIso (hexS (R ⊗ R') S' S).symm
        (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ braid (R ⊗ R') S') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm
        (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫
          (𝟙 S ⊗ₘ braid (R ⊗ R') S') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
        braid ((R ⊗ R') ⊗ S') S)
      (whiskerRightIso (assocCounit S (R ⊗ R') S')
        ((𝟙 S ⊗ₘ braid (R ⊗ R') S') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R6
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (braidNat (braid (R ⊗ R') S') (𝟙 S)).symm (assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R7
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' (R ⊗ R')) S)
        (braid (S' ⊗ (R ⊗ R')) S ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- R8
    whiskerLeftIso (assocInv (S' ⊗ R) R' S)
      (whiskerRightIso (braidNat (assoc S' R R') (𝟙 S)) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- DAG node `lem_cyclic_shift_braiding_compat_mirror`: the invertible 2-cell
`Θ^{mir}_{R,S} : b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ⇒ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}` of `B((S' ⊗ R) ⊗ (R' ⊗ S), (S ⊗ S') ⊗ (R ⊗ R'))`
(the left side runs `(S'R)(R'S) → (R'S)(S'R) → (SS')(RR')`, the right side `(S'R)(R'S) → (RR')(SS') → (SS')(RR')`), the
node's definite composite `Θ^m_L · (Θ^m_R)⁻¹` through `Mid^m` (`cyclicShiftMirrorBraidL`, `cyclicShiftMirrorBraidR`), the
mirror image cell for cell of `cyclicShiftBraid`. Both sides are coherence 1-cells for the same permutation of the four
factors, but their underlying braids differ from that of `Mid^m` by one full twist each, so the syllepsis enters exactly
twice (`ν_{S'⊗R,R'}` in L5, `ν_{S',R⊗R'}` in R7). Only the braided structure and these two components are used. Edge check: for
`R = S`, `R' = S'` the two sides are still different coherence 1-cells and `Θ^{mir}` is still this composite. -/
def cyclicShiftMirrorBraid (R R' S S' : B) :
    braid (S' ⊗ R) (R' ⊗ S) ≫ cyclicShiftMirror R R' S S' ≅
      cyclicShiftMirror S S' R R' ≫ braid (R ⊗ R') (S ⊗ S') :=
  cyclicShiftMirrorBraidL R R' S S' ≪≫ (cyclicShiftMirrorBraidR R R' S S').symm

/-- The node's literal claim: there is an invertible 2-cell
`b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ⇒ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}`; it is `cyclicShiftMirrorBraid`. -/
theorem exists_isIso_braid_cyclicShiftMirror (R R' S S' : B) :
    ∃ Θ : braid (S' ⊗ R) (R' ⊗ S) ≫ cyclicShiftMirror R R' S S' ⟶
      cyclicShiftMirror S S' R R' ≫ braid (R ⊗ R') (S ⊗ S'), IsIso Θ :=
  ⟨(cyclicShiftMirrorBraid R R' S S').hom, inferInstance⟩

end CyclicShiftMirrorBraid

end BraidedMonoidalBicategory

end Cattrace
