import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part67
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part27
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part28
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part29
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part30
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part31
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part32
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part33
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part34
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part35
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part10
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part11
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part12
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part13
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part14
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part15
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part16
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part17
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part18
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part19
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part20
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part21
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part22
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part23
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part24
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part25
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part26

/-!
# The frame equation of the bottom frame square of the junction's head core, on flat chains: `jHeadBottomFrame_chain_eq`

One theorem, proved, no `sorry` (proved by SHEAF G2 hand FR for G4, 2026-12-02, with the chain engine; the thirteen chains and the
reduction at the level of diagrams are SHEAF G4 hand UK's). Generic at four 0-cells `R R' S S'`: no datum, no event, no box, no unit
0-cell.

`⊗` is the tensor product, `U_W` the identity 1-cell, `b_{X,Y}` the braiding, `a`, `a•` the associator and its adjoint inverse. The module
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells` defines thirteen FLAT CHAINS — each a composite of
2-isomorphisms between two 1-cells written out as words, one cell of the definitions it reads per step, whiskered on both sides:

* nine on the left, `jHeadBottomFrameL1 … jHeadBottomFrameL9` (77 cells): the change of frame of the bottom square inverted (`L1`, `L2`: the
  cells of `jHeadBottomFrameSuf`, `jHeadBottomFramePre`), the three segments of the source frame of the back peel of the associativity of `Ξ`, inverted
  (`L3`, `L4`, `L5`: `xiBackSrcC`, `xiBackSrcB`, `xiBackSrcA`), the glue of the lower route with `Ξ` at `(S' ⊗ R, R', S)` (`L6`:
  `threeBlockXiIso (S' ⊗ R) R' S` between `xiBotGlue₁`, `xiBotGlue₂`), the target frame (`L7`: `xiTgtFrame`), and the steps of the mirror
  cyclic shift read through the braiding, behind `b_{R'⊗S,S'⊗R}` (`L8`, `L9`: `cyclicShiftMirrorFramedLast`, `strandBlockOpenNested`,
  `cyclicShiftMirrorPiStep₁ … ₅`, `cyclicShiftMirrorPiClose`);
* four on the right, `jHeadBottomFrameR1 … jHeadBottomFrameR4` (18 cells): `zbRightPost` and the steps `slideCoreStep₄`, `slideCoreStep₅`,
  `slideCoreStep₆` of the slide core.

(Which chain reads which definition is proved in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.ChainBridge`,
`jHeadBottomFrameL1_eq … jHeadBottomFrameR4_eq`.) Both composites are 2-isomorphisms from the word

  `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ ((b_{S,S'⊗R} ⊙ a_{S',R,S} ⊙ b_{S',R⊗S}) ⊗ U_{R'}) ⊙ (a_{R,S,S'} ⊗ U_{R'}) ⊙ b_{R⊗(S⊗S'),R'} ⊙ a•_{R',R,S⊗S'} ⊙ (b_{R',R} ⊗ U_{S⊗S'})`

to the word

  `b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ a•_{R⊗S',S,R'} ⊙ b_{(R⊗S')⊗S,R'} ⊙ a•_{R',R⊗S',S} ⊙ (a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S} ⊙ (b_{R',R} ⊗ b_{S',S})`,

1-cells `(R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S')`.

* `jHeadBottomFrame_chain_eq R R' S S'` — the composite of the nine left chains equals the composite of the four right chains.

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak` (the class of the chain definitions).

**Proof.** By the chain engine, in the 67 part modules
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part01` … `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part67` beside this one. Every chain
is written in Cayley normal form over `Cattrace.Bicategory.HeadAction` (a step is one cell acting on the head of a right-nested word
of 1-cells under left whiskerings by single letters); the named cells are opened down to 175 + 55 primitive cells; and
`left ≪≫ right⁻¹` is reduced to the identity by 1107 moves: 978 exchanges of steps on disjoint letters, 92 inverse pairs, 25 zigzags of
the adjoint equivalence `a ⊣ a•`, 5 triangle swaps, 5 pairs of an `assocNat` and an `assocInvNat` square at one letter, and 2 un-kills
of a syllepsis that pass a letter by two block interchanges. Here each chain is identified with its tail definition of the parts by
unfolding, and the two joins `jHeadBottomFrame_path_join`, `jHeadBottomFrame_route_join` and the equation of the top chains
`jHeadBottomFrame_top_chain_eq` are applied. Generated by the chain engine `lean/.sandbox/G2/frame_FR/eng/fr_full.py` (with
`fr_cut.py`): do not edit, change the generator.

**The landed facts it rests on** (modules under `Cattrace.Bicategory.Monoidal.`; all cited, none restated).
Readings of a stated cell as a chain of primitive cells, used as rewriting rules in the coherence calls:
`braidNat_snd_eq_viaBreen` with the definition `braidNatSndViaBreen` (`Weak.SyllepsisYangBaxterMirror`: the square of the braiding at
`(U_X, b_{Y,Z})` through the two hexagon variations, from the Breen axiom), `braidNat_tensor_fst_left`
(`BraidingNaturalityTensorFactor`), `whiskerNatLeft_id_eq_tensorLeftIso₁₁` (`Weak.ThreeBlockXiAssoc.EngTripleRotationa`),
`whiskerNatRight_braidNat_id_id_weak` (`Weak.CyclicShiftSyllepsisMate.Region6fT20c`), `braidNat_tensorRightComp_hom`
(`Weak.ThreeBlockCells.BraidNatSlotComp`) with `squarePaste_hom` (`SlotRemovalSteps`), `pentagonInvPair_hom_eq_pentagonator`
(`Weak.ThreeBlockCells.PentagonInvPairAssociahedron`), `unitBlockMerge_hom_eq_interchange_hom`
(`Weak.ThreeBlockCells.UnitBlockMergeCompRight`), `braidInterchange_eq_blockInterchange_symm`
(`Weak.CyclicShiftSyllepsisMate.BrickKillInterchangeR1`), `tensorRightIso₁₁_hexRVar₁` (`Weak.ThreeBlockXiAssoc.TensorChainHexR`),
`tensorLeftIso₁₁_symm`, `tensorRightIso₁₁_symm` (`Weak.ThreeBlockXiAssoc.TensorChainLetters`), `tensorLeftIso₃₃_symm_eq`
(`Weak.ThreeBlockXiAssoc.PeelBack.HexCore`).
Head forms of named cells: `xiMirrorCellHd_hexSVarFirst`, `xiMirrorCellHd_hexSVar₁` (`Weak.ThreeBlockXiAssoc.MirrorCellHeads`),
`thetaTailHd_hexRVar₁TensorRight`, `thetaTailHd_hexRVar₁TensorRight_symm` (`Weak.CyclicShiftSyllepsisMate.Region6fT21b`),
`xiSrcFrameEngHd_pentagonCell` (`Weak.ThreeBlockXiAssoc.EngSrcFramea`), `xiTgtFrameEngHd_pentagonCell_symm`
(`Weak.ThreeBlockXiAssoc.EngTgtFramea`), `xiBackOpenEngHd_hexRVar₁` (`Weak.ThreeBlockXiAssoc.EngBackOpena`),
`blockBraidSlideFstHd_pentRev`, `blockBraidSlideFstHd_pentRev_symm` (`Weak.CyclicShiftSyllepsisMate.BrickBlockSlideFsta`),
`blockBraidSlideFstHd_pentVar₂_symm` (`Weak.CyclicShiftSyllepsisMate.BrickBlockSlideFste`),
`swapsResidue_tetraMid_botRight_backTHd_cyclicShiftPentR3` (`Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Back.P04`),
`swapsResidue_tetraMid_botRight_back_mirrorTHd_cyclicShiftMirrorPentR3`
(`Weak.ThreeBlockCanonical.SwapsResidueMirror.TetraMid.BotRight.Back.P04`).
The two un-kill rules of part `a` are the landed head forms `thetaTailHd_killInterchangeRight`
(`Weak.CyclicShiftSyllepsisMate.Region6fT21a`) and `thetaTailMirrorHd_killInterchangeLeft`
(`Weak.CyclicShiftMirrorSyllepsisMate.Region6fT21a`) of the two kill-through-interchange bricks, inverted. The moves use the lemmas
of `Cattrace.Bicategory.HeadAction`, the triangle identities of `a ⊣ a•` (`Weak.ThreeBlockCells.AssocEquivTriangles`) and the pairs of
associator squares of `Weak.CyclicShiftSyllepsisMate.Region6fT21a`.

**Source.** No document states it: it is the frame equation that the cut of the junction's head-core square leaves for its bottom
square, on the cells of the definitions.

**The consumer.** `jHeadBottomBottomFrame_of_chain` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.ChainBridge`) has
this equation as its one hypothesis and gives the proposition `JHeadBottomBottomFrame R R' S S'` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The frame equation of the bottom frame square of the junction's head core on its flat chains** (the one hypothesis of `jHeadBottomBottomFrame_of_chain`): the change of frame inverted, the back-peel source frame inverted, the glue of the lower route with `Ξ_{S'⊗R,R',S}`, `xiTgtFrame` and the steps of `π_{S,R}` behind `b_{R'⊗S,S'⊗R}` (left) against `zbRightPost` and the steps 4–6 of the slide core (right). By the chain engine: see the module docstring. -/
theorem jHeadBottomFrame_chain_eq (R R' S S' : B) :
    jHeadBottomFrameL1 R R' S S' ≪≫ jHeadBottomFrameL2 R R' S S' ≪≫ jHeadBottomFrameL3 R R' S S' ≪≫ jHeadBottomFrameL4 R R' S S' ≪≫
          jHeadBottomFrameL5 R R' S S' ≪≫ jHeadBottomFrameL6 R R' S S' ≪≫ jHeadBottomFrameL7 R R' S S' ≪≫ jHeadBottomFrameL8 R R' S S' ≪≫
          jHeadBottomFrameL9 R R' S S' =
      jHeadBottomFrameR1 R R' S S' ≪≫ jHeadBottomFrameR2 R R' S S' ≪≫ jHeadBottomFrameR3 R R' S S' ≪≫ jHeadBottomFrameR4 R R' S S' := by
  have h1 : jHeadBottomFrameL1 R R' S S' = jHeadBottomFramePathAT0 R R' S S' := by
    unfold jHeadBottomFrameL1 jHeadBottomFramePathAT0
    rfl
  have h2 : jHeadBottomFrameL2 R R' S S' = jHeadBottomFramePathBT0 R R' S S' := by
    unfold jHeadBottomFrameL2 jHeadBottomFramePathBT0
    rfl
  have h3 : jHeadBottomFrameL3 R R' S S' = jHeadBottomFramePathCT0 R R' S S' := by
    unfold jHeadBottomFrameL3 jHeadBottomFramePathCT0 jHeadBottomFramePathCT1 jHeadBottomFramePathCT2
    rfl
  have h4 : jHeadBottomFrameL4 R R' S S' = jHeadBottomFramePathDT0 R R' S S' := by
    unfold jHeadBottomFrameL4 jHeadBottomFramePathDT0 jHeadBottomFramePathDT1 jHeadBottomFramePathDT2
    rfl
  have h5 : jHeadBottomFrameL5 R R' S S' = jHeadBottomFramePathET0 R R' S S' := by
    unfold jHeadBottomFrameL5 jHeadBottomFramePathET0 jHeadBottomFramePathET1
    rfl
  have h6 : jHeadBottomFrameL6 R R' S S' = jHeadBottomFramePathFT0 R R' S S' := by
    unfold jHeadBottomFrameL6 jHeadBottomFramePathFT0 jHeadBottomFramePathFT1
    rfl
  have h7 : jHeadBottomFrameL7 R R' S S' = jHeadBottomFramePathGT0 R R' S S' := by
    unfold jHeadBottomFrameL7 jHeadBottomFramePathGT0
    rfl
  have h8 : jHeadBottomFrameL8 R R' S S' = jHeadBottomFramePathHT0 R R' S S' := by
    unfold jHeadBottomFrameL8 jHeadBottomFramePathHT0 jHeadBottomFramePathHT1
    rfl
  have h9 : jHeadBottomFrameL9 R R' S S' = jHeadBottomFramePathIT0 R R' S S' := by
    unfold jHeadBottomFrameL9 jHeadBottomFramePathIT0 jHeadBottomFramePathIT1
    rfl
  have h10 : jHeadBottomFrameR1 R R' S S' = jHeadBottomFrameRouteAT0 R R' S S' := by
    unfold jHeadBottomFrameR1 jHeadBottomFrameRouteAT0
    rfl
  have h11 : jHeadBottomFrameR2 R R' S S' = jHeadBottomFrameRouteBT0 R R' S S' := by
    unfold jHeadBottomFrameR2 jHeadBottomFrameRouteBT0 jHeadBottomFrameRouteBT1
    rfl
  have h12 : jHeadBottomFrameR3 R R' S S' = jHeadBottomFrameRouteCT0 R R' S S' := by
    unfold jHeadBottomFrameR3 jHeadBottomFrameRouteCT0 jHeadBottomFrameRouteCT1
    rfl
  have h13 : jHeadBottomFrameR4 R R' S S' = jHeadBottomFrameRouteDT0 R R' S S' := by
    unfold jHeadBottomFrameR4 jHeadBottomFrameRouteDT0 jHeadBottomFrameRouteDT1
    rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, jHeadBottomFrame_path_join R R' S S', jHeadBottomFrame_route_join R R' S S', jHeadBottomFrame_top_chain_eq R R' S S']

end BraidedMonoidalBicategory
end Cattrace
