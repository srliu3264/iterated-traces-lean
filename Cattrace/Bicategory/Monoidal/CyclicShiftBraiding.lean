import Cattrace.Bicategory.Monoidal.Symmetric

/-!
# The cyclic shift against the braiding of two blocks

DAG node `lem_cyclic_shift_braiding_compat`, stated with its 2-cell constructed in full (no `sorry`). The node is the
one coherence step of the swap `σ` in `def_shadow_rearrangement_either_side` (s3), the explicit form
of the arrow `γ` of Campbell–Ponto, Figure 6.13 (`literature/iterated_traces-src/iterated_traces.tex`
line 1111, "all regions commute by the naturality of the monoidal symmetry map"); its hexagon
modifications are Stay's `R`, `S` (`literature/stay-compact-closed-bicategories/src/ccb.tex` lines
1123-1180) and the syllepsis `ν` (lines 1942-1954).

* `Cattrace.BraidedMonoidalBicategory.cyclicShift R R' S S'`: the coherence 1-cell
  `P_{R,S} : (R ⊗ S') ⊗ (S ⊗ R') → (R' ⊗ R) ⊗ (S' ⊗ S)`,
  `a•_{R⊗S',S,R'} ⊙ b_{(R⊗S')⊗S,R'} ⊙ a•_{R',R⊗S',S} ⊙ (a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S}`, which carries
  the last tensor factor `R'` to the front; `P_{S,R}` is `cyclicShift S S' R R'`.
* `Cattrace.BraidedMonoidalBicategory.cyclicShiftMid R R' S S'`: the middle 1-cell `Mid` of the node's
  proof, `a_{S,R',R⊗S'} ⊙ b_{S,R'⊗(R⊗S')} ⊙ (a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S}`, in which the single
  factor `S` crosses the block `R' ⊗ (R ⊗ S')` once.
* `cyclicShiftBraidL`, `cyclicShiftBraidR`: the explicit 2-isomorphisms `Θ_L : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ Mid`
  (the node's steps L1-L5) and `Θ_R : P_{S,R} ⊙ b_{S'⊗S,R'⊗R} ≅ Mid` (steps R0-R8), composites of the
  library's cells (`hexS`, `hexR`, `pentagonator`, `braidNat`, `syllepsis`, `assocUnit`, `assocCounit`,
  the variations `varSrcFirst`, `varTgtFirst`, `varSrcLast`, `varTgtLast`, `whiskerLeftEquivCounit`,
  `whiskerLeftEquivUnit`, `whiskerRightEquivCounit`) glued with `≪⊗≫`, which inserts only the
  associators and unitors of `B`.
* `cyclicShiftBraid := cyclicShiftBraidL ≪≫ cyclicShiftBraidR.symm`, the node's `Θ_{R,S} = Θ_L · Θ_R⁻¹`,
  a definite 2-isomorphism `b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}`; and the node's literal
  claim `exists_isIso_braid_cyclicShift : ∃ Θ, IsIso Θ` as a one-line corollary. Everything is stated
  under `SyllepticMonoidalBicategoryStruct` (only the braided structure and the two syllepsis
  components `ν_{R',R⊗S'}`, `ν_{R'⊗R,S'}` are used); `SymmetricMonoidalBicategory`, the node's
  hypothesis, is an instance.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Braided`: composition is diagrammatic, `X ⊗ Y`, `f ⊗ₘ g`, `𝟙 X ⊗ₘ f`
for the node's `X ⊗ f`; `a•` is `assocInv`, `b^•` is `braidInv`; the node's `a^•_{X,Y,Z}` is
`assocInv X Y Z : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The coherence 1-cell `P_{R,S} : (R ⊗ S') ⊗ (S ⊗ R') → (R' ⊗ R) ⊗ (S' ⊗ S)` of
`def_shadow_rearrangement_either_side` (N): `a•_{R⊗S',S,R'} ⊙ b_{(R⊗S')⊗S,R'} ⊙ a•_{R',R⊗S',S} ⊙
(a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S}`, through `((R S')S)R' → R'((R S')S) → (R'(R S'))S → ((R'R)S')S`; it
carries the last tensor factor `R'` to the front, so that `E'_R` meets `(R', R)` and `E'_S` meets
`(S', S)` in the necklace. `P_{S,R}` is `cyclicShift S S' R R'`. -/
abbrev cyclicShift (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (R' ⊗ R) ⊗ (S' ⊗ S) :=
  assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S

end BraidedMonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section CyclicShiftBraid

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The middle 1-cell `Mid := a_{S,R',Z} ⊙ b_{S,R'Z} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}` of the node's proof
(`Z := R ⊗ S'`, `W := R' ⊗ R`), `(S R')(R S') → S(R'(R S')) → (R'(R S'))S → ((R'R)S')S → (R'R)(S'S)`: the
single factor `S` crosses the block `R'(R S')` once. -/
abbrev cyclicShiftMid (R R' S S' : B) : (S ⊗ R') ⊗ (R ⊗ S') ⟶ (R' ⊗ R) ⊗ (S' ⊗ S) :=
  assoc S R' (R ⊗ S') ≫ braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S

/-- `Θ_L : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ Mid`, the node's steps L1-L5 (`Z := R ⊗ S'`): L1 the hexagon
`S_{S,R',Z}` by (V1) along `a•_{S,R',Z}` (`varSrcFirst` with `(assocUnit)⁻¹`, `hexS S R' Z`); L2 the
hexagon `S_{Z,S,R'}` by (V1) along `a•_{Z,S,R'}`; L3 `R⁻¹_{S,Z,R'}` (`hexR S Z R'`) on
`(b_{S,Z} ⊗ R') ⊙ a_{Z,S,R'} ⊙ (Z ⊗ b_{S,R'})`, then `a•_{S,Z,R'} ⊙ a_{S,Z,R'}` cancelled by the counit of `a`
and `a_{Z,R',S} ⊙ a•_{Z,R',S}` by the inverse unit; L4 the inverse pseudonaturality 2-cell of `b` at
`(U_S, b_{Z,R'})`; L5 the full twist `(S ⊗ b_{R',Z}) ⊙ (S ⊗ b_{Z,R'}) ≅ U_{S(R'Z)}` cancelled by the
syllepsis `ν_{R',Z}` (`whiskerLeftEquivCounit S (syllepsis R' Z)`: tensorator, `U_S ⊗ ν`, unit
constraint). `≪⊗≫` inserts the associators and unitors of `B` between the steps. -/
def cyclicShiftBraidL (R R' S S' : B) :
    braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S' ≅ cyclicShiftMid R R' S S' :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerRightIso (varSrcFirst (assocUnit S R' (R ⊗ S')).symm (hexS S R' (R ⊗ S')))
      (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
        assoc (R' ⊗ R) S' S) ≪⊗≫
    -- L2
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')) ≫ assocInv S (R ⊗ S') R' ≫
        (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso (varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R'))
        ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')) ≫ assocInv S (R ⊗ S') R')
      (whiskerRightIso (hexR S (R ⊗ S') R').symm
        (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
          assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')))
      (whiskerRightIso (assocCounit S (R ⊗ S') R')
        (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫
          (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')) ≫ braid S ((R ⊗ S') ⊗ R'))
      (whiskerRightIso (assocUnit (R ⊗ S') R' S).symm
        ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')))
      (whiskerRightIso (braidNat (𝟙 S) (braid (R ⊗ S') R')).symm
        ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L5
    whiskerLeftIso (assoc S R' (R ⊗ S'))
      (whiskerRightIso (whiskerLeftEquivCounit S (syllepsis R' (R ⊗ S')))
        (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- The pentagonator `π_{S',S,R',R}` varied by (V1) along `a_{S',S,R'} ⊗ R`, (V1) along `a_{S',Q,R}` and
(V4) along `a_{S',S,W}` (the node's step R0; `Q := S ⊗ R'`, `W := R' ⊗ R`):
`(S' ⊗ a_{S,R',R}) ⊙ a•_{S',S,W} ≅ a•_{S',Q,R} ⊙ (a•_{S',S,R'} ⊗ R) ⊙ a_{S'⊗S,R',R}`. -/
def cyclicShiftPentR0 (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  varTgtLast (assocUnit S' S (R' ⊗ R))
    (varSrcFirst (assocCounit S' (S ⊗ R') R)
      (varSrcFirst (whiskerRightEquivCounit (assocCounit S' S R') R) (pentagonator S' S R' R)) ≪⊗≫
      Iso.refl ((assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≫
        assoc S' S (R' ⊗ R)))

/-- The pentagonator `π_{S,R',R,S'}` varied by (V2) along `a_{Q,R,S'}` and (V3) along `S ⊗ a_{R',R,S'}`
(the node's step R3): `a•_{Q,R,S'} ⊙ (a_{S,R',R} ⊗ S') ⊙ a_{S,W,S'} ≅ a_{S,R',Z} ⊙ (S ⊗ a•_{R',R,S'})`. -/
def cyclicShiftPentR3 (R R' S S' : B) :
    assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≅
      assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') :=
  varSrcLast (whiskerLeftEquivUnit S (assocUnit R' R S'))
    (Iso.refl ((assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ≫
        (𝟙 S ⊗ₘ assoc R' R S')) ≪⊗≫
      varTgtFirst (assocCounit (S ⊗ R') R S') (pentagonator S R' R S'))

/-- The hexagon `S_{S',S,W}` varied by (V1) along `a•_{S',S,W}` and (V3) along `a•_{W,S',S}` (the node's
step R4): `b_{S'⊗S,W} ≅ a_{S',S,W} ⊙ (S' ⊗ b_{S,W}) ⊙ a•_{S',W,S} ⊙ (b_{S',W} ⊗ S) ⊙ a_{W,S',S}`. -/
def cyclicShiftHexR4 (R R' S S' : B) :
    braid (S' ⊗ S) (R' ⊗ R) ≅
      (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ assocInv S' (R' ⊗ R) S ≫
        (braid S' (R' ⊗ R) ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S :=
  varSrcLast (assocCounit (R' ⊗ R) S' S).symm
    (varSrcFirst (assocUnit S' S (R' ⊗ R)).symm (hexS S' S (R' ⊗ R)))

/-- `Θ_R : P_{S,R} ⊙ b_{S'⊗S,R'⊗R} ≅ Mid`, the node's steps R0-R8 (`Q := S ⊗ R'`, `Z := R ⊗ S'`,
`W := R' ⊗ R`): R0 `cyclicShiftPentR0⁻¹` on `a•_{S',Q,R} ⊙ (a•_{S',S,R'} ⊗ R) ⊙ a_{V,R',R}`; R1 the inverse
pseudonaturality 2-cell of `b` at `(a_{S,R',R}, U_{S'})`; R2 the hexagon `S_{S,W,S'}` by (V1) along
`a•_{S,W,S'}`; R3 `cyclicShiftPentR3` on the first three factors; R4 `cyclicShiftHexR4` on `b_{V,W}`;
R5 `R⁻¹_{S,S',W}` on `(b_{S,S'} ⊗ W) ⊙ a_{S',S,W} ⊙ (S' ⊗ b_{S,W})`, then `a•_{S,S',W} ⊙ a_{S,S',W}` and
`a_{S',W,S} ⊙ a•_{S',W,S}` cancelled; R6 the inverse pseudonaturality 2-cell of `b` at `(U_S, b_{S',W})`;
R7 the full twist `(S ⊗ b_{W,S'}) ⊙ (S ⊗ b_{S',W}) ≅ U_{S(WS')}` cancelled by the syllepsis `ν_{W,S'}`;
R8 the pseudonaturality 2-cell of `b` at `(U_S, a•_{R',R,S'})`. -/
def cyclicShiftBraidR (R R' S S' : B) :
    cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R) ≅ cyclicShiftMid R R' S S' :=
  Iso.refl _ ≪⊗≫
    -- R0
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S')
      (whiskerRightIso (cyclicShiftPentR0 R R' S S').symm (braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
    -- R1
    whiskerLeftIso (assocInv (S ⊗ R') R S')
      (whiskerRightIso (braidNat (assoc S R' R) (𝟙 S')).symm
        (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
    -- R2
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
      (whiskerRightIso (varSrcFirst (assocUnit S (R' ⊗ R) S').symm (hexS S (R' ⊗ R) S'))
        (braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
    -- R3
    whiskerRightIso (cyclicShiftPentR3 R R' S S')
      ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫
        braid (S' ⊗ S) (R' ⊗ R)) ≪⊗≫
    -- R4
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
        assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
      (cyclicShiftHexR4 R R' S S') ≪⊗≫
    -- R5: `R⁻¹`
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
        assocInv S S' (R' ⊗ R))
      (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ (braid S' (R' ⊗ R) ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫
          (braid S' (R' ⊗ R) ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
        braid S (S' ⊗ (R' ⊗ R)))
      (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm
        ((braid S' (R' ⊗ R) ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R6
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (braidNat (𝟙 S) (braid S' (R' ⊗ R))).symm (assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S'))
      (whiskerRightIso (whiskerLeftEquivCounit S (syllepsis (R' ⊗ R) S'))
        (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc S R' (R ⊗ S'))
      (whiskerRightIso (braidNat (𝟙 S) (assocInv R' R S')) (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- DAG node `lem_cyclic_shift_braiding_compat`: the invertible 2-cell
`Θ_{R,S} : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⇒ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}` of `B((S ⊗ R') ⊗ (R ⊗ S'), (R' ⊗ R) ⊗ (S' ⊗ S))`
(the left side runs `(S R')(R S') → (R S')(S R') → (R'R)(S'S)`, the right side
`(S R')(R S') → (S'S)(R'R) → (R'R)(S'S)`), the node's definite composite `Θ_L · Θ_R⁻¹` through `Mid`
(`cyclicShiftBraidL`, `cyclicShiftBraidR`). Both sides are coherence 1-cells for the same permutation
of the four factors, but their underlying braids differ from that of `Mid` by one full twist each, so
the syllepsis enters exactly twice (`ν_{R',R⊗S'}` in L5, `ν_{R'⊗R,S'}` in R7); by Gurski's coherence
for braided monoidal bicategories no such 2-cell exists in general without it. Only the braided
structure and these two components are used. Edge check: for `R = S`, `R' = S'` the two sides are still
different coherence 1-cells and `Θ` is still this composite. -/
def cyclicShiftBraid (R R' S S' : B) :
    braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S' ≅
      cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R) :=
  cyclicShiftBraidL R R' S S' ≪≫ (cyclicShiftBraidR R R' S S').symm

/-- The node's literal claim: there is an invertible 2-cell
`b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⇒ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}`; it is `cyclicShiftBraid`. -/
theorem exists_isIso_braid_cyclicShift (R R' S S' : B) :
    ∃ Θ : braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S' ⟶
      cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R), IsIso Θ :=
  ⟨(cyclicShiftBraid R R' S S').hom, inferInstance⟩

end CyclicShiftBraid

end BraidedMonoidalBicategory

end Cattrace
