import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DefsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurnMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FrameMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotSquareMirror

/-!
# The mirror three-block braiding cell `Ξ'` is associative (the rotation cocycle of the upper side)

Mirror of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc` (brick TΞ, DAG node `lem_three_block_xi_associativity`) under the
dictionary of `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §5 (tensor factors reversed, `a ↔ a•` with the letters reversed,
`b_{X,Y} ↔ b_{Y,X}`, `R ↔ S`, `ν_{X,Y} ↔ ν_{Y,X}`, `Ξ ↔ Ξ'`, `pentagonator ↔ pentRev`, the `⊙` order kept): brick TΞ° of the upper swaps
residue (Σ°) `threeBlockSwapsResidueMirror_weak` of `lem_three_block_cyclic_shift_compat_weak`. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111), read for the upper side; Stay's braided
axioms (1,3), (3,1), (2,2), the Breen polytope and the two sylleptic axioms (`literature/stay-compact-closed-bicategories/src/ccb.tex`
l. 1182–2087). The statement is the token mirror of the lower one: the two routes `xiAssocTopMirror`, `xiAssocBotMirror`
(`Weak.ThreeBlockXiAssoc.DefsMirror`) keep the parameter order `A B₁ C D` of `xiAssocTop`, `xiAssocBot`, the letters reversed inside.
G2 hand sm, 2026-12-02 (statement module; consumer: `SwapsResidueMirror.TetraLeft.XiSyllepsisAssoc`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Proved (2026-12-02): the statement is the token mirror of `threeBlockXi_assoc`, the proof the token mirror of the lower proof — the
two normal forms in the `D`-first frame, `xiAssocTop_eq_normalForm_mirror` (`…ThreeBlockXiAssoc.FrameMirror`) and
`xiAssocBot_eq_normalForm_mirror` (`…ThreeBlockXiAssoc.BotSquareMirror`), and the full turn `threeBlockXi_fullTurn_assoc_mirror`
(`…ThreeBlockXiAssoc.FullTurnMirror`).**
**Brick TΞ°**, the mirror of `threeBlockXi_assoc` (`Weak.ThreeBlockXiAssoc`, DAG node `lem_three_block_xi_associativity`): the mirror
three-block braiding cell `Ξ'` is associative — the two routes `xiAssocTopMirror`, `xiAssocBotMirror` between the two decompositions of
a rotation of the cyclic word of four blocks agree. A finite identity on four free 0-cells between composites of constraint cells of a
symmetric monoidal bicategory (four `Ξ'`, four pseudonaturality cells of `b` at associators, four pentagon cells, units and counits of `a`).

**Proof.** The statement is the image of `threeBlockXi_assoc A B₁ C D` under the mirror dictionary, and so is every step of its proof: the
lower proof is `rw [xiAssocTop_eq_normalForm, xiAssocBot_eq_normalForm, threeBlockXi_fullTurn_assoc]`, and the mirror proof is the same
line with the three mirrored region theorems.
1. (Region E3°, the three-letter full turn.) `threeBlockXi_fullTurn_assoc_mirror`: the two routes of the mirrored full turn agree. The
   lower proof (`ThreeBlockXiAssoc.FullTurn`) rests on the seven parts `FullTurn/{Modif, SFrames, NuRVar, XiPair, NuSForm, BreenRoute, Core}`,
   whose mirrors are landed (`…/FullTurn/*Mirror`: the modification axioms of the frames, the two sylleptic axioms in counit form with
   `syllepsis_hexR_counit_form ↔ syllepsis_hexS_counit_form`, the cancellation of the pair `ν_{A,C}`, `ν_{A,C}⁻¹`, and the Breen axiom in
   its mirrored form `breen_mirror`); the head and the frame `xiNF` of `ThreeBlockXiAssoc.Frame` mirror token by token.
2. (Region SqT°.) `xiAssocTop_eq_normalForm_mirror`: in the mirror of the `D`-first frame the upper route is the image of the upper
   route of the full turn — the mirrors of the D-pass lemmas (`ThreeBlockXiAssoc.DPassLettersMirror`, `DPassMirror`, landed) and of the
   two half steps (`ThreeBlockXiAssoc.HalfSteps`).
3. (Region SqB°, the braided part on four letters.) `xiAssocBot_eq_normalForm_mirror`: the lower route is the image of the lower route
   of the full turn. The hexagons with a compound entry are opened to hexagons at single objects by Stay's axioms in their opened
   forms, which change places under the mirror: `blockStrand_openNested_eq_openAssoc ↔ strandBlock_openNested_eq_openAssoc` (the axioms
   (1,3) and (3,1) are each other's token mirror at reversed letters) and `blockBraiding_openLeft_eq_openRight ↦
   blockBraiding_openLeft_eq_openRight_mirror` (`Weak.BlockBraidingTwoOpeningsMirror`, proved: the axiom (2,2) has no mirror field); the
   peel junctions, the end windows and the frame chains of `ThreeBlockXiAssoc/{PeelFront, PeelBack, Ends, EngSrcFrame, EngTgtFrame, …}` are
   equations between chains of the same cells, each the token mirror of its lower original (the pentagon cells by
   `pentVarᵢ ↦ pentVarᵢMirror`, `pentagonator ↔ pentRev` with the landed round trips of `Weak.BlockBraidingTwoOpeningsMirror.RoundTrips`).
3'. Assemble: `rw [xiAssocTop_eq_normalForm_mirror, xiAssocBot_eq_normalForm_mirror, threeBlockXi_fullTurn_assoc_mirror]`.
No step uses the symmetry axiom (the twist count of the lower docstring is invariant under the mirror); the binder is that of the
consumers. -/
theorem threeBlockXi_assoc_mirror (A B₁ C D : B) :
    xiAssocTopMirror A B₁ C D =
      xiAssocBotMirror A B₁ C D := by
  rw [xiAssocTop_eq_normalForm_mirror, xiAssocBot_eq_normalForm_mirror, threeBlockXi_fullTurn_assoc_mirror]

end BraidedMonoidalBicategory

end Cattrace
