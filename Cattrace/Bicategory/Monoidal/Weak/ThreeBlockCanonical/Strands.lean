import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The strand-level words and cells of the three-block necklace (both sides), over the weak braided class

DAG node `def_three_block_strand_skeletons` (G2; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §2.2, change record
`coord/changes/three_block_canonical_defs.md`, the maintainer's ruling (a) of 2026-11-13: one notion, one definition, one owner). The declarations
below are the strand-level definitions of `Cattrace.Paper.ThreeBlockCyclicShiftCompat` (section FirstBlock) and
`Cattrace.Paper.ThreeBlockCyclicShiftCompatOpenings` (sections Skeletons and Assemblies, without its theorem) and of their Mirror modules, MOVED
here VERBATIM — same fully qualified names in the namespace `Cattrace.BraidedMonoidalBicategory`, same docstrings — with the binder weakened from the
quasistrict `[SymmetricMonoidalBicategory B]` to `[BraidedMonoidalBicategoryStructWeak B]`, which is all they need (`braidNat`, `pentagonInvPair`,
`pentVar₁`, `pentShiftRight`, `assocUnit/Counit`, `assocNat`, `tensorIdLeft`, `tensorLeftComp`, `rebracketPre/PostA/PostB`, `mapId`; probe of
2026-11-13 18:13Z, 0 errors). Every cell is genuine over the weak class: the casts of the quasistrict route occur only in the theorems left behind
(`threeBlockOpeningsResidue`, `IsCast.ext`), which now import this module. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` line 1111); the strand-level residue (S7) of `lem_shadow_three_block_openings_agree_{lower,upper}`
and the (w5) cells of `def_shadow_three_block_necklace_{lower,upper}`. Conventions as in the source modules: six 0-cells `X X' Y Y' Z Z'`
(`X = A_j, Y = A_{j+2}, Z = A_{j+1}`, primes the duals; at `j = 1` `(R, R', P, P', S, S')`), blocks `Bx, By, Bz`, `Ex, Ey, Ez`, compounds `W`, `V`;
composition diagrammatic; `≪⊗≫` inserts the associators and unitors of `⊙`.

The lower side first (FirstBlock of `ThreeBlockCyclicShiftCompat`, then Skeletons and Assemblies of `…Openings`), then the mirror
(`…CompatMirror`, `…OpeningsMirror`), declaration by declaration with the suffix `Mirror`/`MirrorFirst`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-! ## Lower side -/

section FirstBlock

variable (X X' Y Y' Z Z' : B)

/-- The three-block cyclic shift as the bottom route of `ω^{bot}` reaches it (`omegaBotTail`, `omegaBotRebracketFront`
of `ShadowThreeBlockOpening` with the generating 1-cells removed): the two-block shift `cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z'`
with the opened pair `(X ⊗ Y') ⊗ Y` in its *first* slot, between the associator words
`a•_{X⊗Y',Y⊗Z',Z⊗X'} ⊙ (a•_{X⊗Y',Y,Z'} ⊗ U)` and `(φ ⊗ U_{Z'⊗Z}) ⊙ a_{X'⊗X,Y'⊗Y,Z'⊗Z}`,
`φ = a•_{X',X⊗Y',Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{X'⊗X,Y',Y}` (the associators of `closeOpen`). Same source and target
as `cyclicShiftThree X X' Y Y' Z Z'`, whose two-block shift has the opened pair `(Y ⊗ Z') ⊗ Z` in its second slot. -/
abbrev cyclicShiftThreeFirst :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
    cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
    ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
    assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- The identification of the first-block form with `cyclicShiftThree X X' Y Y' Z Z'`: the strand-level content of
(w5) of `ω^{bot}` (`omegaBotRebracketFront`, `omegaBotRebracketBack`): `rebracketPre` for the associators before
the braiding of `X'`, the pseudonaturality of `b` at the rebracketing `ρ = a•_{X⊗Y',Y⊗Z',Z} ⊙ (a•_{X⊗Y',Y,Z'} ⊗ U_Z)`
of the five strands (a cast: identity in the other slot, QS.2), `rebracketPostA` and `rebracketPostB` for the
associators after it. -/
def cyclicShiftThreeFirstIso : cyclicShiftThreeFirst X X' Y Y' Z Z' ≅ cyclicShiftThree X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (rebracketPre (X ⊗ Y') Y Z' Z X')
      (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫ assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫
        (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X')
      (whiskerRightIso
        (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)) (𝟙 X'))
        (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
          assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X')
      (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z) ≪⊗≫
    Iso.refl _

end FirstBlock

section Skeletons

variable (X X' Y Y' Z Z' : B)

/-- The rebracketing `ρ = a•_{Bx,Y⊗Z',Z} ⊙ (a•_{Bx,Y,Z'} ⊗ U_Z) : Bx ⊗ W → (V ⊗ Z') ⊗ Z` of the five strands under the
braiding of `X'` (the `ρ` of `omegaBotRebracketFront`). -/
abbrev openRebracket : (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z) ⟶ (((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z :=
  assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)

/-- The closing a-parts of the top route after the braiding: `a_{X,Y',W}`, then `a_{Y,Z',Z}` inside, then the regrouping
`a•_{Y',Y,Z'⊗Z}` placing the pair `Y` beside the pair `Z`: `Bx ⊗ W → X ⊗ (Ey ⊗ Ez)`. -/
abbrev openTailTop : (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z) ⟶ X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))

/-- The closing a-parts of the bottom route after the braiding: `a_{V,Z',Z}`, then `a_{X,Y',Y}` inside, then the regrouping
`a_{X,Ey,Ez}`: `(V ⊗ Z') ⊗ Z → X ⊗ (Ey ⊗ Ez)`. -/
abbrev openTailBot : (((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z ⟶ X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)

/-- The closing skeleton of the top route (an intermediate of `skeletonLink`): the braiding `b_{Bx⊗W,X'}` of the closed
form with the closing a-parts of both inner pairs unassembled after it (`openTailTop`) and the associator to the word
before the evaluations; `closedSkeletonTop` with the pentagonator `k15` undone at the compound. -/
abbrev closingSkeletonTop :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
    braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫
    (𝟙 X' ⊗ₘ assoc X Y' ((Y ⊗ Z') ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫
    (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))

/-- The closing skeleton of the bottom route (an intermediate of `skeletonLink`): the braiding `b_{(V⊗Z')⊗Z,X'}` with the
closing a-parts of both inner pairs unassembled after it (`openTailBot`) and the associator to the word before the
evaluations; `closedSkeletonBot` with the pentagonator `k15` undone at the compound. -/
abbrev closingSkeletonBot :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
    assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
    (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
    (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))

/-- The closed-form skeleton of the top route `κ^{(a)}_j ; ω^{top}_j` (the pair `Y` opened first, the pair `Z` inside it),
the landed strand word: `kappaTop`'s (k5) group assembles the two-block shift `cyclicShift X X' Y Y'` at the bare strand
`Y` (`k14` = `braidNat (blockClose) (𝟙 X')`, `k15` = `pentagonInvPair X' X Y' Y`), `strandShiftSecond` carries the closing
word of the pair `Z` through it, replacing `Y` by `W = (Y ⊗ Z') ⊗ Z`, and `closeOpen` leaves the closing a-part
`U_{Y'} ⊗ a_{Y,Z',Z}` after the shift, followed by the regrouping `a•_{Y',Y,Z'⊗Z}` to the word before the evaluations. -/
abbrev closedSkeletonTop :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y' ≫
    (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z))

/-- The closed-form skeleton of the bottom route `Sh(a°_j) ; κ^{(b)}_j ; ω^{bot}_j` (the pair `Z` opened first, the pair `Y`
inside it), the landed strand word: `kappaBot`'s (k5) group assembles `cyclicShift X X' Z Z'` at the bare strand `X`
(`k15` = `pentagonInvPair X' X Z' Z`), `strandShiftFirst` carries the closing word of the pair `Y` through it, replacing `X`
by `V = (X ⊗ Y') ⊗ Y` (the shift of `omegaBotTail`), and `closeOpen` leaves the closing a-part `(U_{X'} ⊗ a_{X,Y',Y}) ⊗ U_{Ez}`
after it, followed by the regrouping to the word before the evaluations. -/
abbrev closedSkeletonBot :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
    cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
    (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

end Skeletons

section Assemblies

variable (X X' Y Y' Z Z' : B)

/-- The pentagonator of `closeOpen` at the pair `Z` followed by the regrouping: the closing a-part `U_{Y'} ⊗ a_{Y,Z',Z}`
then `a•_{Y',Y,Z'⊗Z}` is the rebracketing `rebr` of `cyclicShiftThree` (`pentagonInvPair Y' Y Z' Z` and the unit of `a`
at `(Y', Y, Z' ⊗ Z)`). -/
def closeRebracket :
    (𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z) ≅
      assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPair Y' Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)
      (assocUnit Y' Y (Z' ⊗ Z)).symm ≪⊗≫
    Iso.refl _

/-- The pentagonator of `closeOpen` at the pair `Y`, bracketed as `φ ⊙ a_{X',X,Y'⊗Y}` with
`φ = a•_{X',Bx,Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{Ex,Y',Y}` the associators of `cyclicShiftThreeFirst`. -/
def closePhi :
    𝟙 X' ⊗ₘ assoc X Y' Y ≅
      (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫
        assoc X' X (Y' ⊗ Y) :=
  Iso.refl _ ≪⊗≫ pentagonInvPair X' X Y' Y ≪⊗≫ Iso.refl _

/-- The top route's pentagonator `k15` and the a-naturality, read at the compound `W` (the transport of the (k5)
assembly past `strandShiftSecond`): `pentagonInvPair X' X Y' W` turns the unassembled closing a-part `U_{X'} ⊗ a_{X,Y',W}`
into the tail of `cyclicShift X X' W Y'` and `a_{X',X,Y'⊗W}`, which the naturality of `a` (with the unit constraints
`tensorIdLeft`) carries past the inner closing a-part and the regrouping and the unit of `a` cancels against the final
associator: `closingSkeletonTop ≅ closedSkeletonTop`. -/
def topTailShift :
    closingSkeletonTop X X' Y Y' Z Z' ≅ closedSkeletonTop X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- k15: the pentagonator at the closing a-part of the pair `Y`
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X')
      (whiskerRightIso (pentagonInvPair X' X Y' ((Y ⊗ Z') ⊗ Z))
        ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `a_{X',X,Y'⊗W}` past the inner closing a-part
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (assocNat (𝟙 X') (𝟙 X) (𝟙 Y' ⊗ₘ assoc Y Z' Z)).symm
        ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (tensorIdLeft X' X (𝟙 Y' ⊗ₘ assoc Y Z' Z))
        (assoc X' X (Y' ⊗ (Y ⊗ (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `a_{X',X,Y'⊗(Y⊗(Z'⊗Z))}` past the regrouping
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
      (whiskerRightIso (assocNat (𝟙 X') (𝟙 X) (assocInv Y' Y (Z' ⊗ Z))).symm
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
      (whiskerRightIso (tensorIdLeft X' X (assocInv Y' Y (Z' ⊗ Z)))
        (assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- the unit of `a` at `(X', X, Ey ⊗ Ez)`
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    Iso.refl _

/-- The strand-level content of the top route's assembly of `cyclicShiftThree` from its landed strand word (`closeOpen dP dS`
with the generating 1-cells removed): the two cells on `Ex` merged (`tensorLeftComp`) and the pentagonator of `closeOpen` at
the pair `Z` with the unit of `a` (`closeRebracket`), turning the closing a-part and the regrouping into the rebracketing
`rebr` of `cyclicShiftThree`. -/
def topAssembly :
    closedSkeletonTop X X' Y Y' Z Z' ≅ cyclicShiftThree X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the two cells on `Ex` merged
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (tensorLeftComp (X' ⊗ X) (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))) ≪⊗≫
    -- the pentagonator at the closing a-part of the pair `Z` (`closeOpen`), under `U_{Ex} ⊗ −`
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ≫ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (X' ⊗ X))) (closeRebracket Y Y' Z Z'))) ≪⊗≫
    Iso.refl _

/-- The bottom route's pentagonator `k15` and the a-naturality, read at the compound `V` (the transport of the (k5)
assembly past `strandShiftFirst`): `pentagonInvPair X' V Z' Z` turns the unassembled closing a-part `U_{X'} ⊗ a_{V,Z',Z}`
into the tail of `cyclicShift V X' Z Z'` and `a_{X',V,Ez}`, the naturality of `a` carries the latter past the inner closing
a-part, and `pentShiftRight` with the units of `a` resolves the remaining associators into the regrouping
`(a•_{X',X,Ey} ⊗ U_{Ez}) ⊙ a_{Ex,Ey,Ez}`: `closingSkeletonBot ≅ closedSkeletonBot`. -/
def botTailShift :
    closingSkeletonBot X X' Y Y' Z Z' ≅ closedSkeletonBot X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- k15: the pentagonator at the closing a-part of the pair `Z`
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X')
      (whiskerRightIso (pentagonInvPair X' ((X ⊗ Y') ⊗ Y) Z' Z)
        ((𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `a_{X',V,Ez}` past the inner closing a-part
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
        assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)
      (whiskerRightIso (assocNat (𝟙 X') (assoc X Y' Y) (𝟙 (Z' ⊗ Z))).symm
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `(a•_{X',X,Ey} ⊗ U) ⊙ (a_{X',X,Ey} ⊗ U)` inserted
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
        assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso
        (((tensorFun B).mapId (X' ⊗ (X ⊗ (Y' ⊗ Y)), Z' ⊗ Z)).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocCounit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' X (Y' ⊗ Y)) (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        (assoc X' (X ⊗ (Y' ⊗ Y)) (Z' ⊗ Z) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `pentShiftRight` at `(X', X, Ey, Ez)`
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
        assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso (pentShiftRight X' X (Y' ⊗ Y) (Z' ⊗ Z))
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `(U ⊗ a•) ⊙ (U ⊗ a)` cancelled
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
        assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≫ assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorLeftComp X' (assocInv X (Y' ⊗ Y) (Z' ⊗ Z)) (assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (assocCounit X (Y' ⊗ Y) (Z' ⊗ Z))) ≪≫
          (tensorFun B).mapId (X', X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))))
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- the unit of `a` at `(X', X, Ey ⊗ Ez)`
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
        assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    Iso.refl _

/-- The strand-level content of the bottom route's assembly up to the (w5) rebracketing, from its landed strand word
(`closeOpen dR dP` with the generating 1-cells removed): the pentagonator of `closeOpen` at the pair `Y` (`closePhi`) turns
the closing a-part into `φ` and `a_{X',X,Ey}`, the tensorator splits them, and the unit of `a` cancels `a_{X',X,Ey}` against
the regrouping. The result is `cyclicShiftThreeFirst`. -/
def botAssembly :
    closedSkeletonBot X X' Y Y' Z Z' ≅ cyclicShiftThreeFirst X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the pentagonator at the closing a-part of the pair `Y` (`closeOpen`), under `− ⊗ U_{Ez}`
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z')
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (closePhi X X' Y Y') (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)
            (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        ((assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- `(a_{X',X,Ey} ⊗ U) ⊙ (a•_{X',X,Ey} ⊗ U)` cancelled
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorRightComp (assoc X' X (Y' ⊗ Y)) (assocInv X' X (Y' ⊗ Y)) (Z' ⊗ Z) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocUnit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorFun B).mapId ((X' ⊗ X) ⊗ (Y' ⊗ Y), Z' ⊗ Z))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The five-strand pentagon identity between the two closing routes on `X, Y', Y, Z', Z`: the rebracketing `ρ` followed by
the bottom route's closing a-parts equals the top route's closing a-parts, by `pentVar₁` at `(Bx, Y, Z', Z)`,
`pentShiftRight` at `(X, Y', Y, Z'⊗Z)`, the counits of `a` and the naturality of `a` at `(U_X, U_{Y'}, a_{Y,Z',Z})` (with
the unit constraint `tensorIdLeft`). -/
def fiveStrand :
    openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z' ≅ openTailTop X Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (whiskerRightIso (pentVar₁ (X ⊗ Y') Y Z' Z)
        ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (assocCounit (X ⊗ Y') (Y ⊗ Z') Z)
      ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z) ≫
        (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ≫ assocInv (X ⊗ Y') Y (Z' ⊗ Z))
      (pentShiftRight X Y' Y (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z)
      (whiskerRightIso (assocCounit (X ⊗ Y') Y (Z' ⊗ Z))
        (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ≪⊗≫
    whiskerRightIso (tensorIdLeft X Y' (assoc Y Z' Z)).symm
      (assoc X Y' (Y ⊗ (Z' ⊗ Z)) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 X) (𝟙 Y') (assoc Y Z' Z)) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≪⊗≫
    Iso.refl _

/-- The identification of the two closing skeletons: `rebracketPre` before the braiding, the pseudonaturality of `b` at
the five-strand rebracketing `ρ` with the identity of `X'` in the second slot (QS.2), and `fiveStrand` after it (whiskered
by `U_{X'}` through `tensorLeftComp`). The same cells as the (w5) rebracketing `cyclicShiftThreeFirstIso` uses for the
braiding, with the closing a-parts in place of the assembled tails. -/
def closingLink :
    closingSkeletonTop X X' Y Y' Z Z' ≅ closingSkeletonBot X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the top closing a-parts merged on `X'`
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X')
      (whiskerRightIso
        (whiskerRightIso
          (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z)) (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
          (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≪≫
          tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
            (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- the five-strand identity, then the bottom closing a-parts split
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X')
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (fiveStrand X Y Y' Z Z').symm) ≪≫
          (tensorLeftComp X' (openRebracket X Y Y' Z Z') (openTailBot X Y Y' Z Z')).symm ≪≫
          whiskerLeftIso (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z')
            ((tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)))
                (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).symm ≪≫
              whiskerRightIso
                (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))).symm
                (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z))))
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- the braiding crosses `ρ` (QS.2)
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X')
      (whiskerRightIso (braidNat (openRebracket X Y Y' Z Z') (𝟙 X')).symm
        ((𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
          (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- `rebracketPre` before the braiding
    whiskerRightIso (rebracketPre (X ⊗ Y') Y Z' Z X').symm
      (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
        (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
        (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The identification of the two closed-form skeletons (the landed strand words of the two routes): the pentagonator `k15`
of the top route undone at the compound `W` (`topTailShift⁻¹`), the link of the closing skeletons (`closingLink`:
`rebracketPre`, `braidNat ρ (𝟙 X')`, `fiveStrand`), and the pentagonator `k15` of the bottom route at the compound `V`
(`botTailShift`). -/
def skeletonLink :
    closedSkeletonTop X X' Y Y' Z Z' ≅ closedSkeletonBot X X' Y Y' Z Z' :=
  (topTailShift X X' Y Y' Z Z').symm ≪≫ closingLink X X' Y Y' Z Z' ≪≫ botTailShift X X' Y Y' Z Z'


end Assemblies

/-! ## Upper side (mirror) -/

section FirstBlock

variable (X X' Y Y' Z Z' : B)

/-- The mirrored three-block shift as the route of `ω°^{bot}` reaches it (`omegaBotTailMirror`,
`omegaBotRebracketFrontMirror` with the generating 1-cells removed): `cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z'` with
the opened pair `Y ⊗ (Y' ⊗ X)` in its *first* slot, between `a_{Bz°,By°,Bx°} ⊙ (U ⊗ a_{Z',Y,Y'⊗X})` and
`(U_{Ez°} ⊗ φ°) ⊙ a•_{Ez°,Ey°,Ex°}`, `φ° = a_{Y,Y'⊗X,X'} ⊙ (U_Y ⊗ a_{Y',X,X'}) ⊙ a•_{Y,Y',X⊗X'}` (the associators of
`closeOpenMirror`). Mirror of `cyclicShiftThreeFirst`. -/
abbrev cyclicShiftThreeMirrorFirst :
    ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
    cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z' ≫
    (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫
    assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')

/-- The identification of the first-block form with `cyclicShiftThreeMirror X X' Y Y' Z Z'`: the strand-level content
of (w5°) of `ω°^{bot}` (`omegaBotRebracketFrontMirror`, `omegaBotRebracketBackMirror`): `rebracketPreMirror`, the
pseudonaturality of `b` at the rebracketing `ρ° = a_{Z,Z'⊗Y,Y'⊗X} ⊙ (U_Z ⊗ a_{Z',Y,Y'⊗X})` of the five strands (QS.2),
`rebracketPostAMirror`, `rebracketPostBMirror`. Mirror of `cyclicShiftThreeFirstIso`. -/
def cyclicShiftThreeMirrorFirstIso :
    cyclicShiftThreeMirrorFirst X X' Y Y' Z Z' ≅ cyclicShiftThreeMirror X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (rebracketPreMirror (Y' ⊗ X) Y Z' Z X')
      (braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫ assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫
        (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫
        assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) ≪⊗≫
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X))
      (whiskerRightIso
        (braidNat (𝟙 X') (assoc Z (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 Z ⊗ₘ assoc Z' Y (Y' ⊗ X))))
        (assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫
          assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫
          (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫
          assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)))
      (rebracketPostAMirror X' X Y' Y Z' Z ≪≫ rebracketPostBMirror X' X Y' Y Z' Z) ≪⊗≫
    Iso.refl _

end FirstBlock

section Skeletons

variable (X X' Y Y' Z Z' : B)

/-- The rebracketing `ρ° = a_{Z,Z'⊗Y,Y'⊗X} ⊙ (U_Z ⊗ a_{Z',Y,Y'⊗X}) : W° ⊗ Bx° → Z ⊗ (Z' ⊗ V°)` of the five strands under
the braiding of `X'` (the `ρ°` of `omegaBotRebracketFrontMirror`). -/
abbrev openRebracketMirror : (Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X))) :=
  assoc Z (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 Z ⊗ₘ assoc Z' Y (Y' ⊗ X))

/-- The closing a-parts of the top route after the braiding: `a•_{W°,Y',X}`, then `a•_{Z,Z',Y}` inside, then the
regrouping `a_{Z⊗Z',Y,Y'}` placing the pair `Y` beside the pair `Z`: `W° ⊗ Bx° → (Ez° ⊗ Ey°) ⊗ X`. -/
abbrev openTailTopMirror : (Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ X :=
  (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X)) ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X)

/-- The closing a-parts of the bottom route after the braiding: `a•_{Z,Z',V°}`, then `a•_{Y,Y',X}` inside, then the
regrouping `a•_{Ez°,Ey°,X}`: `Z ⊗ (Z' ⊗ V°) → (Ez° ⊗ Ey°) ⊗ X`. -/
abbrev openTailBotMirror : Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ X :=
  (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X)) ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') X

/-- The closing skeleton of the top route (an intermediate of `skeletonLinkMirror`): the braiding `b_{X',W°⊗Bx°}` of the
closed form with the closing a-parts of both inner pairs unassembled after it (`openTailTopMirror`) and the associator to
the word before the evaluations; `closedSkeletonTopMirror` with the pentagonator `k15°` undone at the compound. -/
abbrev closingSkeletonTopMirror :
    ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  (assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
    braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫
    (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X ⊗ₘ 𝟙 X') ≫ (((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫
    ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X'

/-- The closing skeleton of the bottom route (an intermediate of `skeletonLinkMirror`): the braiding `b_{X',Z⊗(Z'⊗V°)}`
with the closing a-parts of both inner pairs unassembled after it (`openTailBotMirror`) and the associator to the word
before the evaluations; `closedSkeletonBotMirror` with the pentagonator `k15°` undone at the compound. -/
abbrev closingSkeletonBotMirror :
    ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
    assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
    (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ⊗ₘ 𝟙 X') ≫ ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫
    (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X'

/-- The closed-form skeleton of the top route `κ°^{(a)}_j ; ω°^{top}_j` (the pair `Y` opened first, the pair `Z` inside
it), the landed strand word: `kappaTopMirror`'s (k5°) group assembles the two-block shift `cyclicShiftMirror X X' Y Y'`
at the bare strand `Y` (`k14°` = `braidNat (𝟙 X') (blockCloseMirror)`, `k15°` = `pentagonInvPairMirror Y Y' X X'`),
`strandShiftSecondMirror` carries the closing word of the pair `Z` through it, replacing `Y` by `W° = Z ⊗ (Z' ⊗ Y)`, and
`closeOpenMirror` leaves the closing a-part `a•_{Z,Z',Y} ⊗ U_{Y'}` after the shift, followed by the regrouping
`a_{Z⊗Z',Y,Y'}` to the word before the evaluations. -/
abbrev closedSkeletonTopMirror :
    ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  (assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ cyclicShiftMirror X X' (Z ⊗ (Z' ⊗ Y)) Y' ≫
    ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')) ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 (X ⊗ X'))

/-- The closed-form skeleton of the bottom route `Sh°(a°_j) ; κ°^{(b)}_j ; ω°^{bot}_j` (the pair `Z` opened first, the
pair `Y` inside it), the landed strand word: `kappaBotMirror`'s (k5°) group assembles `cyclicShiftMirror X X' Z Z'` at
the bare strand `X` (`k15°` = `pentagonInvPairMirror Z Z' X X'`), `strandShiftFirstMirror` carries the closing word of
the pair `Y` through it, replacing `X` by `V° = Y ⊗ (Y' ⊗ X)` (the shift of `omegaBotTailMirror`), and `closeOpenMirror`
leaves the closing a-part `U_{Z⊗Z'} ⊗ (a•_{Y,Y',X} ⊗ U_{X'})` after it, followed by the regrouping to the word before
the evaluations. -/
abbrev closedSkeletonBotMirror :
    ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
    cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z' ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫
    (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')

end Skeletons

section Assemblies

variable (X X' Y Y' Z Z' : B)

/-- The pentagonator of `closeOpenMirror` at the pair `Z` followed by the regrouping: the closing a-part
`a•_{Z,Z',Y} ⊗ U_{Y'}` then `a_{Z⊗Z',Y,Y'}` is the rebracketing `rebr°` of `cyclicShiftThreeMirror`
(`pentagonInvPairMirror Z Z' Y Y'` and the counit of `a` at `(Z ⊗ Z', Y, Y')`). -/
def closeRebracketMirror :
    (assocInv Z Z' Y ⊗ₘ 𝟙 Y') ≫ assoc (Z ⊗ Z') Y Y' ≅
      assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPairMirror Z Z' Y Y') (assoc (Z ⊗ Z') Y Y') ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y'))
      (assocCounit (Z ⊗ Z') Y Y') ≪⊗≫
    Iso.refl _

/-- The pentagonator of `closeOpenMirror` at the pair `Y`, bracketed as `φ° ⊙ a•_{Y⊗Y',X,X'}` with
`φ° = a_{Y,Y'⊗X,X'} ⊙ (U_Y ⊗ a_{Y',X,X'}) ⊙ a•_{Y,Y',X⊗X'}` the associators of `cyclicShiftThreeMirrorFirst`. -/
def closePhiMirror :
    assocInv Y Y' X ⊗ₘ 𝟙 X' ≅
      (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')) ≫
        assocInv (Y ⊗ Y') X X' :=
  Iso.refl _ ≪⊗≫ pentagonInvPairMirror Y Y' X X' ≪⊗≫ Iso.refl _

/-- The top route's pentagonator `k15°` and the a-naturality, read at the compound `W°` (the transport of the (k5°)
assembly past `strandShiftSecondMirror`): `pentagonInvPairMirror W° Y' X X'` turns the unassembled closing a-part
`a•_{W°,Y',X} ⊗ U_{X'}` into the tail of `cyclicShiftMirror X X' W° Y'` and `a•_{W°⊗Y',X,X'}`, which the naturality of
`a•` (with the unit constraints `tensorIdRight`) carries past the inner closing a-part and the regrouping and the counit
of `a` cancels against the final associator: `closingSkeletonTopMirror ≅ closedSkeletonTopMirror`. -/
def topTailShiftMirror :
    closingSkeletonTopMirror X X' Y Y' Z Z' ≅ closedSkeletonTopMirror X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- k15°: the pentagonator at the closing a-part of the pair `Y`
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)))
      (whiskerRightIso (pentagonInvPairMirror (Z ⊗ (Z' ⊗ Y)) Y' X X')
        ((((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫
          assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `a•_{W°⊗Y',X,X'}` past the inner closing a-part
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X'))
      (whiskerRightIso (assocInvNat (assocInv Z Z' Y ⊗ₘ 𝟙 Y') (𝟙 X) (𝟙 X')).symm
        (((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X'))
      (whiskerRightIso (tensorIdRight (assocInv Z Z' Y ⊗ₘ 𝟙 Y') X X')
        (assocInv (((Z ⊗ Z') ⊗ Y) ⊗ Y') X X' ≫ ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫
          assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `a•_{((Z⊗Z')⊗Y)⊗Y',X,X'}` past the regrouping
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X') ≫
        ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')))
      (whiskerRightIso (assocInvNat (assoc (Z ⊗ Z') Y Y') (𝟙 X) (𝟙 X')).symm
        (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X') ≫
        ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')))
      (whiskerRightIso (tensorIdRight (assoc (Z ⊗ Z') Y Y') X X')
        (assocInv ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X' ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- the counit of `a` at `(Ez° ⊗ Ey°, X, X')`
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X') ≫
        ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')) ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 (X ⊗ X')))
      (assocCounit ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    Iso.refl _

/-- The strand-level content of the top route's assembly of `cyclicShiftThreeMirror` from its landed strand word
(`closeOpenMirror dP dS` with the generating 1-cells removed): the two cells on `Ex°` merged (`tensorRightComp`) and
the pentagonator of `closeOpenMirror` at the pair `Z` with the counit of `a` (`closeRebracketMirror`), turning the
closing a-part and the regrouping into the rebracketing `rebr°` of `cyclicShiftThreeMirror`. -/
def topAssemblyMirror :
    closedSkeletonTopMirror X X' Y Y' Z Z' ≅ cyclicShiftThreeMirror X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the two cells on `Ex°` merged
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X'))
      (tensorRightComp (assocInv Z Z' Y ⊗ₘ 𝟙 Y') (assoc (Z ⊗ Z') Y Y') (X ⊗ X')) ≪⊗≫
    -- the pentagonator at the closing a-part of the pair `Z` (`closeOpenMirror`), under `(− ≫ a) ⊗ U_{Ex°}`
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ≫ assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫
        (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X'))
      ((tensorFun B).map₂Iso (Iso.prod (closeRebracketMirror Y Y' Z Z') (Iso.refl (𝟙 (X ⊗ X'))))) ≪⊗≫
    Iso.refl _

/-- The bottom route's pentagonator `k15°` and the a-naturality, read at the compound `V°` (the transport of the (k5°)
assembly past `strandShiftFirstMirror`): `pentagonInvPairMirror Z Z' V° X'` turns the unassembled closing a-part
`a•_{Z,Z',V°} ⊗ U_{X'}` into the tail of `cyclicShiftMirror V° X' Z Z'` and `a•_{Ez°,V°,X'}`, the naturality of `a•`
carries the latter past the inner closing a-part, and `pentShiftLeft` with the units of `a` resolves the remaining
associators into the regrouping `(U_{Ez°} ⊗ a_{Ey°,X,X'}) ⊙ a•_{Ez°,Ey°,Ex°}`: `closingSkeletonBotMirror ≅
closedSkeletonBotMirror`. -/
def botTailShiftMirror :
    closingSkeletonBotMirror X X' Y Y' Z Z' ≅ closedSkeletonBotMirror X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- k15°: the pentagonator at the closing a-part of the pair `Z`
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))))
      (whiskerRightIso (pentagonInvPairMirror Z Z' (Y ⊗ (Y' ⊗ X)) X')
        (((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫ (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫
          assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `a•_{Ez°,V°,X'}` past the inner closing a-part
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
        assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫
        assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X'))
      (whiskerRightIso (assocInvNat (𝟙 (Z ⊗ Z')) (assocInv Y Y' X) (𝟙 X')).symm
        ((assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `(U ⊗ a_{Ey°,X,X'}) ⊙ (U ⊗ a•_{Ey°,X,X'})` inserted
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
        assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫
        assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')))
      (whiskerRightIso
        (((tensorFun B).mapId (Z ⊗ Z', ((Y ⊗ Y') ⊗ X) ⊗ X')).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (assocUnit (Y ⊗ Y') X X')) ≪≫
          (tensorLeftComp (Z ⊗ Z') (assoc (Y ⊗ Y') X X') (assocInv (Y ⊗ Y') X X')).symm)
        (assocInv (Z ⊗ Z') ((Y ⊗ Y') ⊗ X) X' ≫ (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫
          assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `pentShiftLeft` at `(Ez°, Ey°, X, X')`
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
        assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫
        assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X'))
      (whiskerRightIso (pentShiftLeft (Z ⊗ Z') (Y ⊗ Y') X X')
        ((assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `(a ⊗ U) ⊙ (a• ⊗ U)` cancelled
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
        assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫
        assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫
        assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') ≫ assocInv ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')
      (whiskerRightIso
        (tensorRightComp (assoc (Z ⊗ Z') (Y ⊗ Y') X) (assocInv (Z ⊗ Z') (Y ⊗ Y') X) X' ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocUnit (Z ⊗ Z') (Y ⊗ Y') X).symm (Iso.refl (𝟙 X'))) ≪≫
          (tensorFun B).mapId (((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ X, X'))
        (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- the counit of `a` at `(Ez° ⊗ Ey°, X, X')`
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
        assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫
        assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))
      (assocCounit ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    Iso.refl _

/-- The strand-level content of the bottom route's assembly up to the (w5°) rebracketing, from its landed strand word
(`closeOpenMirror dR dP` with the generating 1-cells removed): the pentagonator of `closeOpenMirror` at the pair `Y`
(`closePhiMirror`) turns the closing a-part into `φ°` and `a•_{Ey°,X,X'}`, the tensorator splits them, and the counit of
`a` cancels `a•_{Ey°,X,X'}` against the regrouping. The result is `cyclicShiftThreeMirrorFirst`. -/
def botAssemblyMirror :
    closedSkeletonBotMirror X X' Y Y' Z Z' ≅ cyclicShiftThreeMirrorFirst X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the pentagonator at the closing a-part of the pair `Y` (`closeOpenMirror`), under `U_{Ez°} ⊗ −`
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z')
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (closePhiMirror X X' Y Y')) ≪≫
          (tensorLeftComp (Z ⊗ Z') (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))
            (assocInv (Y ⊗ Y') X X')).symm)
        ((𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    -- `(U ⊗ a•_{Ey°,X,X'}) ⊙ (U ⊗ a_{Ey°,X,X'})` cancelled
    whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫
        cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z' ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))))
      (whiskerRightIso
        (tensorLeftComp (Z ⊗ Z') (assocInv (Y ⊗ Y') X X') (assoc (Y ⊗ Y') X X') ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (assocCounit (Y ⊗ Y') X X')) ≪≫
          (tensorFun B).mapId (Z ⊗ Z', (Y ⊗ Y') ⊗ (X ⊗ X')))
        (assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    Iso.refl _

/-- The five-strand pentagon identity between the two closing routes on `Z, Z', Y, Y', X`: the rebracketing `ρ°`
followed by the bottom route's closing a-parts equals the top route's closing a-parts, by `pentVar₁Mirror` at
`(Z, Z', Y, Y'⊗X)`, `pentShiftLeft` at `(Z⊗Z', Y, Y', X)`, the units of `a` and the naturality of `a•` at
`(a•_{Z,Z',Y}, U_{Y'}, U_X)` (with the unit constraint `tensorIdRight`). -/
def fiveStrandMirror :
    openRebracketMirror X Y Y' Z Z' ≫ openTailBotMirror X Y Y' Z Z' ≅ openTailTopMirror X Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ Y) (Y' ⊗ X))
      (whiskerRightIso (pentVar₁Mirror Z Z' Y (Y' ⊗ X))
        ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') X)) ≪⊗≫
    whiskerRightIso (assocUnit Z (Z' ⊗ Y) (Y' ⊗ X)).symm
      ((assocInv Z Z' Y ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc (Z ⊗ Z') Y (Y' ⊗ X) ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') X) ≪⊗≫
    whiskerLeftIso ((assocInv Z Z' Y ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc (Z ⊗ Z') Y (Y' ⊗ X))
      (pentShiftLeft (Z ⊗ Z') Y Y' X) ≪⊗≫
    whiskerLeftIso (assocInv Z Z' Y ⊗ₘ 𝟙 (Y' ⊗ X))
      (whiskerRightIso (assocUnit (Z ⊗ Z') Y (Y' ⊗ X)).symm
        (assocInv ((Z ⊗ Z') ⊗ Y) Y' X ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso (tensorIdRight (assocInv Z Z' Y) Y' X).symm
      (assocInv ((Z ⊗ Z') ⊗ Y) Y' X ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerRightIso (assocInvNat (assocInv Z Z' Y) (𝟙 Y') (𝟙 X)) (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ≪⊗≫
    Iso.refl _

/-- The identification of the two closing skeletons: `rebracketPreMirror` before the braiding, the pseudonaturality of
`b` at the five-strand rebracketing `ρ°` with the identity of `X'` in the first slot (QS.2), and `fiveStrandMirror`
after it (whiskered by `U_{X'}` through `tensorRightComp`). The same cells as the (w5°) rebracketing
`cyclicShiftThreeMirrorFirstIso` uses for the braiding, with the closing a-parts in place of the assembled tails. -/
def closingLinkMirror :
    closingSkeletonTopMirror X X' Y Y' Z Z' ≅ closingSkeletonBotMirror X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the top closing a-parts merged on `X'`
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)))
      (whiskerRightIso
        (whiskerRightIso
          (tensorRightComp (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X) ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) X')
          ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≪≫
          tensorRightComp (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X))
            (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) X')
        (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- the five-strand identity, then the bottom closing a-parts split
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
        braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)))
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (fiveStrandMirror X Y Y' Z Z').symm (Iso.refl (𝟙 X'))) ≪≫
          (tensorRightComp (openRebracketMirror X Y Y' Z Z') (openTailBotMirror X Y Y' Z Z') X').symm ≪≫
          whiskerLeftIso (openRebracketMirror X Y Y' Z Z' ⊗ₘ 𝟙 X')
            ((tensorRightComp (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X))
                (assocInv (Z ⊗ Z') (Y ⊗ Y') X) X').symm ≪≫
              whiskerRightIso
                (tensorRightComp (assocInv Z Z' (Y ⊗ (Y' ⊗ X))) (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) X').symm
                (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X')))
        (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- the braiding crosses `ρ°` (QS.2)
    whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X))
      (whiskerRightIso (braidNat (𝟙 X') (openRebracketMirror X Y Y' Z Z')).symm
        ((assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ⊗ₘ 𝟙 X') ≫ ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫
          (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    -- `rebracketPreMirror` before the braiding
    whiskerRightIso (rebracketPreMirror (Y' ⊗ X) Y Z' Z X').symm
      (braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
        (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ⊗ₘ 𝟙 X') ≫ ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫
        (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    Iso.refl _

/-- The identification of the two closed-form skeletons (the landed strand words of the two routes): the pentagonator
`k15°` of the top route undone at the compound `W°` (`topTailShiftMirror⁻¹`), the link of the closing skeletons
(`closingLinkMirror`: `rebracketPreMirror`, `braidNat (𝟙 X') ρ°`, `fiveStrandMirror`), and the pentagonator `k15°` of the
bottom route at the compound `V°` (`botTailShiftMirror`). -/
def skeletonLinkMirror :
    closedSkeletonTopMirror X X' Y Y' Z Z' ≅ closedSkeletonBotMirror X X' Y Y' Z Z' :=
  (topTailShiftMirror X X' Y Y' Z Z').symm ≪≫ closingLinkMirror X X' Y Y' Z Z' ≪≫
    botTailShiftMirror X X' Y Y' Z Z'


end Assemblies

end Cattrace.BraidedMonoidalBicategory
