import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseTopGroupedMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseBotExchangeMirror

/-!
# The evaluation link, upper side, part L0°: the two routes cut at their crossing, θ°, and the skeleton link after the braiding

For `lem_three_block_openings_eval_link_upper` (G2's item; G1 hand EB under the text protocol): the MIRROR of `EvalLinkCore.lean`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCore`, md5 5beade83, 23 declarations) under the design's dictionary
(CANONICAL_FORMS.md v3.4 §5; UPPER_NOTES.md §1), generated token for token from the landed lower text by `lean/.sandbox/G1/evallink_upper/EB/gen/gen_core.py`
(su's `mirror.py` with this module's names): tensor factors reversed, `a ↔ a•` (`assoc a b c ↦ assocInv c b a`, `assocNat ↔ assocInvNat` with the
arguments reversed), `L ↔ R` (`lunit ↔ runit`, `lunitNat ↔ runitNat`), `b_{X,Y} ↦ b_{Y,X}` (`braidNat f g ↦ braidNat g f`), the slot kits
`tensorLeftComp(₃) ↔ tensorRightComp(₃)`, `tensorIdCompLeft ↔ tensorIdCompRight`, `compTensorLeftId ↔ compTensorRightId`, `tensorIdLeft ↔ tensorIdRight`,
`unitBlockMerge f g ↦ blockUnitMerge g f`, `blockInterchange f g ↦ (blockInterchange g f).symm`, `pentagonInvPair a b c d ↦ pentagonInvPairMirror d c b a`,
`pentShiftRight a b c d ↦ pentShiftLeft d c b a`, `assocUnit a b c ↦ (assocCounit c b a).symm`, `rightTwoUnitor a b ↦ (leftTwoUnitorAssocInv b a).symm`,
`k16Gen X Y E ↦ k6Gen E Y X`, `unitorsAgreeIso ↦ unitorsAgreeIso.symm`, `(tensorFun B).mapId (X, Y) ↦ … (Y, X)`, `Iso.prod a b ↦ Iso.prod b a`,
`f ×ₘ g ↦ g ×ₘ f`; every landed cell ↦ its `…Mirror` twin (`k16 ↦ k16Mirror`, `k18 ↦ k18Mirror`, `closeOpen ↦ closeOpenMirror`, `evalTail ↦ evalTailMirror`,
`blockClose ↦ blockCloseMirror`, `closingWord ↦ closingWordMirror`, `evalCloseTop/Bot ↦ evalCloseTop/BotMirror`, the strand cells of `Strands` ↦ their
`…Mirror`s, bc's `slotCloseSplit`/`slotToCarried`/`boxPastClose`/`prefixRegroup` ↦ `…Mirror`), the upstream `closingCompTop/Bot ↦ closingCompTop/BotMirror`,
`evalCloseTop/Bot_hom_grouped ↦ evalCloseTop/BotMirror_hom_grouped`, `braidNat_id_unit_hom ↦ braidNat_id_unit_hom_mirror` (hand EA's `EvalLink*Mirror` modules);
the ⊙-level (`≫`, `◁`, `▷`, `⊗≫`, `≪⊗≫`, `α_`, `λ_` of `B`'s 1-cells, `whisker_exchange`, `squarePaste`, `Iso.*`) untouched. Declarations are the lower
names with the suffix `Mirror` (defs/isos) or with the object renamed (`…Mirror_hom_after`), `cross_link ↦ cross_link_mirror`.

The lower module's docstring, read through the dictionary: each grouped route (`evalCloseTopMirror_hom_grouped`, `evalCloseBotMirror_hom_grouped`) is cut
into PRE ≫ CROSS ≫ POST at its composite crossing `braidNat U_{R'} (closingComp…Mirror)`: `preTopMirror`/`preBotMirror` act before the braiding
(`… ▷ b ▷ E'_R`), `postTopMirror`/`postBotMirror` after it, stated on the strand `(c° ⊗ U_{R'}) ⊙ E'_R` alone (the common prefix `Π° ◁ a ◁ b ◁` stripped).
`closeInterchangeMirror` is the 2-cell θ° : cT° ⟶ ρ° ⊙ cB° carrying the S-closing out of P's slot. The link is then (I) the mirror of `pre_link`:
preBotMirror = preTopMirror ≫ (θ° ⊗ U_{R'}) ≫ … ≫ rebracketPreMirror⁻¹; (II) the mirror of `post_link`; (III) the glue by `braidNat_natural` and
`braidNat_comp` (`cross_link_mirror` here; the rest in the mirrors of `EvalLinkPre`, `EvalLinkPost*` and `EvalLinkGlue`, not in this module). Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
The prose of the declaration docstrings is the lower prose read through the NAME dictionary (tensor orders inside the prose are not reversed); the Lean
text is the mirror and is authoritative.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] (X X' Y Y' Z Z' : B)

/-- Mirror of `shiftTailBot` (`EvalLinkCore.lean` l. 31): The three associators of `cyclicShiftMirror V° X' Z Z'` after its braiding (`V° = Y ⊗ (Y' ⊗ X)`): the strand `… ⊗ V° ⊗ U_{X'}` regrouped. -/
abbrev shiftTailBotMirror :
    (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ⊗ X' ⟶
      (Z ⊗ Z') ⊗ ((Y ⊗ (Y' ⊗ X)) ⊗ X') :=
  assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X')

/-- Mirror of `botAssemblyAfter` (`EvalLinkCore.lean` l. 36): `botAssemblyMirror` after the braiding: the same two cells (the pentagonator `closePhiMirror` of the pair `Y` under `U_{Ez°} ⊗ −`, the cancelled
`(U ⊗ a•) ⊙ (U ⊗ a)`) whiskered by `shiftTailBotMirror` alone; `botAssemblyMirror = whiskerLeftIso (prefix ⊙ a ⊙ b) botAssemblyAfterMirror` (`botAssemblyMirror_hom_after`). -/
def botAssemblyAfterMirror :
    shiftTailBotMirror X X' Y Y' Z Z' ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') ≅
      shiftTailBotMirror X X' Y Y' Z Z' ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (shiftTailBotMirror X X' Y Y' Z Z') (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (closePhiMirror X X' Y Y')) ≪≫ (tensorLeftComp (Z ⊗ Z') (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')) (assocInv (Y ⊗ Y') X X')).symm) ((𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    whiskerLeftIso (shiftTailBotMirror X X' Y Y' Z Z' ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')))) (whiskerRightIso (tensorLeftComp (Z ⊗ Z') (assocInv (Y ⊗ Y') X X') (assoc (Y ⊗ Y') X X') ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (assocCounit (Y ⊗ Y') X X')) ≪≫ (tensorFun B).mapId (Z ⊗ Z', (Y ⊗ Y') ⊗ (X ⊗ X'))) (assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    Iso.refl _

/-- Mirror of `shiftTailTop` (`EvalLinkCore.lean` l. 59): The three associators of `cyclicShiftMirror X X' W° Y'` after its braiding (`W° = Z ⊗ (Z' ⊗ Y)`). -/
abbrev shiftTailTopMirror :
    ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ⊗ X' ⟶
      ((Z ⊗ (Z' ⊗ Y)) ⊗ Y') ⊗ (X ⊗ X') :=
  assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫ (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X')

/-- Mirror of `closingTailTop` (`EvalLinkCore.lean` l. 63): `closingSkeletonTopMirror` after its braiding: the unassembled closing a-parts of the top route. -/
abbrev closingTailTopMirror :
    ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)) ⊗ X' ⟶
      ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X ⊗ₘ 𝟙 X') ≫ (((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X'

/-- Mirror of `closingTailBot` (`EvalLinkCore.lean` l. 68): `closingSkeletonBotMirror` after its braiding: the unassembled closing a-parts of the bottom route. -/
abbrev closingTailBotMirror :
    (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ⊗ X' ⟶
      ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ⊗ₘ 𝟙 X') ≫ ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫ (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X'

/-- Mirror of `topTailShiftAfter` (`EvalLinkCore.lean` l. 73): `topTailShiftMirror` after the braiding (its six cells whiskered by the shift's associators alone). -/
def topTailShiftAfterMirror :
    closingTailTopMirror X X' Y Y' Z Z' ≅
      shiftTailTopMirror X X' Y Y' Z Z' ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')) ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 (X ⊗ X')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPairMirror (Z ⊗ (Z' ⊗ Y)) Y' X X') ((((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    whiskerLeftIso (assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫ (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X')) (whiskerRightIso (assocInvNat (assocInv Z Z' Y ⊗ₘ 𝟙 Y') (𝟙 X) (𝟙 X')).symm (((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫ (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X')) (whiskerRightIso (tensorIdRight (assocInv Z Z' Y ⊗ₘ 𝟙 Y') X X') (assocInv (((Z ⊗ Z') ⊗ Y) ⊗ Y') X X' ≫ ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫ (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X') ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X'))) (whiskerRightIso (assocInvNat (assoc (Z ⊗ Z') Y Y') (𝟙 X) (𝟙 X')).symm (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫ (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X') ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X'))) (whiskerRightIso (tensorIdRight (assoc (Z ⊗ Z') Y Y') X X') (assocInv ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X' ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) X' ≫ (𝟙 (Z ⊗ (Z' ⊗ Y)) ⊗ₘ assoc Y' X X') ≫ assocInv (Z ⊗ (Z' ⊗ Y)) Y' (X ⊗ X') ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')) ≫ (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 (X ⊗ X'))) (assocCounit ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    Iso.refl _

/-- Mirror of `closingLinkAfter` (`EvalLinkCore.lean` l. 102): `closingLinkMirror`'s first two cells after the braiding (the top closing a-parts merged on `X'`, `fiveStrandMirror⁻¹`, the bottom a-parts split):
`closingTailTopMirror ≅ (ρ° ⊗ U_{X'}) ⊙ closingTailBotMirror`. -/
def closingLinkAfterMirror :
    closingTailTopMirror X X' Y Y' Z Z' ≅
      (openRebracketMirror X Y Y' Z Z' ⊗ₘ 𝟙 X') ≫ closingTailBotMirror X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorRightComp (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X) ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) X') ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≪≫ tensorRightComp (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X)) (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) X') (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (fiveStrandMirror X Y Y' Z Z').symm (Iso.refl (𝟙 X'))) ≪≫ (tensorRightComp (openRebracketMirror X Y Y' Z Z') (openTailBotMirror X Y Y' Z Z') X').symm ≪≫ whiskerLeftIso (openRebracketMirror X Y Y' Z Z' ⊗ₘ 𝟙 X') ((tensorRightComp (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X)) (assocInv (Z ⊗ Z') (Y ⊗ Y') X) X').symm ≪≫ whiskerRightIso (tensorRightComp (assocInv Z Z' (Y ⊗ (Y' ⊗ X))) (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) X').symm (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X'))) (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    Iso.refl _

/-- Mirror of `botTailShiftAfter` (`EvalLinkCore.lean` l. 125): `botTailShiftMirror` after the braiding (its six cells whiskered by the shift's associators alone). -/
def botTailShiftAfterMirror :
    closingTailBotMirror X X' Y Y' Z Z' ≅
      shiftTailBotMirror X X' Y Y' Z Z' ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPairMirror Z Z' (Y ⊗ (Y' ⊗ X)) X') (((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫ (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X')) (whiskerRightIso (assocInvNat (𝟙 (Z ⊗ Z')) (assocInv Y Y' X) (𝟙 X')).symm ((assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X'))) (whiskerRightIso (((tensorFun B).mapId (Z ⊗ Z', ((Y ⊗ Y') ⊗ X) ⊗ X')).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (assocUnit (Y ⊗ Y') X X')) ≪≫ (tensorLeftComp (Z ⊗ Z') (assoc (Y ⊗ Y') X X') (assocInv (Y ⊗ Y') X X')).symm) (assocInv (Z ⊗ Z') ((Y ⊗ Y') ⊗ X) X' ≫ (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X')) (whiskerRightIso (pentShiftLeft (Z ⊗ Z') (Y ⊗ Y') X X') ((assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') ≫ assocInv ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') (whiskerRightIso (tensorRightComp (assoc (Z ⊗ Z') (Y ⊗ Y') X) (assocInv (Z ⊗ Z') (Y ⊗ Y') X) X' ≪≫ (tensorFun B).map₂Iso (Iso.prod (assocUnit (Z ⊗ Z') (Y ⊗ Y') X).symm (Iso.refl (𝟙 X'))) ≪≫ (tensorFun B).mapId (((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ X, X')) (assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ≪⊗≫
    whiskerLeftIso (assoc Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) X' ≫ (𝟙 Z ⊗ₘ assoc Z' (Y ⊗ (Y' ⊗ X)) X') ≫ assocInv Z Z' ((Y ⊗ (Y' ⊗ X)) ⊗ X') ≫ (𝟙 (Z ⊗ Z') ⊗ₘ (assocInv Y Y' X ⊗ₘ 𝟙 X')) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assoc (Y ⊗ Y') X X') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) (assocCounit ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ≪⊗≫
    Iso.refl _

/-- Mirror of `topTailShift_hom_after` (`EvalLinkCore.lean` l. 166): `topTailShiftMirror` is `topTailShiftAfterMirror` under the prefix and the braiding. -/
theorem topTailShiftMirror_hom_after :
    (topTailShiftMirror X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
      ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫ braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X))) ◁ (topTailShiftAfterMirror X X' Y Y' Z Z').hom ⊗≫
      𝟙 _ := by
  simp only [topTailShiftMirror, topTailShiftAfterMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- Mirror of `botTailShift_hom_after` (`EvalLinkCore.lean` l. 175): `botTailShiftMirror` is `botTailShiftAfterMirror` under the prefix and the braiding. -/
theorem botTailShiftMirror_hom_after :
    (botTailShiftMirror X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
      (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫ assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X))))) ◁ (botTailShiftAfterMirror X X' Y Y' Z Z').hom ⊗≫
      𝟙 _ := by
  simp only [botTailShiftMirror, botTailShiftAfterMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- Mirror of `closingLink_hom_after` (`EvalLinkCore.lean` l. 184): `closingLinkMirror` is `closingLinkAfterMirror` under the prefix and the braiding, then the braiding crossing `ρ°` and `rebracketPreMirror⁻¹`. -/
theorem closingLinkMirror_hom_after :
    (closingLinkMirror X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
      ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫ braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X))) ◁ (closingLinkAfterMirror X X' Y Y' Z Z').hom ⊗≫
      ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X)) ◁ ((braidNat (𝟙 X') (openRebracketMirror X Y Y' Z Z')).inv ▷ closingTailBotMirror X X' Y Y' Z Z') ⊗≫
      (rebracketPreMirror (Y' ⊗ X) Y Z' Z X').inv ▷ (braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫ closingTailBotMirror X X' Y Y' Z Z') ⊗≫
      𝟙 _ := by
  simp only [closingLinkMirror, closingLinkAfterMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- Mirror of `botAssembly_hom_after` (`EvalLinkCore.lean` l. 196): `botAssemblyMirror` is `botAssemblyAfterMirror` under the prefix and the braiding (hom form). -/
theorem botAssemblyMirror_hom_after :
    (botAssemblyMirror X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
      (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫ assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X))))) ◁ (botAssemblyAfterMirror X X' Y Y' Z Z').hom ⊗≫
      𝟙 _ := by
  simp only [botAssemblyMirror, botAssemblyAfterMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- Mirror of `botAssembly_eq_after` (`EvalLinkCore.lean` l. 205): `botAssemblyMirror` as an isomorphism: `botAssemblyAfterMirror` under the prefix and the braiding. -/
theorem botAssemblyMirror_eq_after :
    botAssemblyMirror X X' Y Y' Z Z' =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫ assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X))))) (botAssemblyAfterMirror X X' Y Y' Z Z') ≪⊗≫
      Iso.refl _ := by
  ext
  rw [botAssemblyMirror_hom_after]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

/-- Mirror of `botAssembly_inv_after` (`EvalLinkCore.lean` l. 215): The inverse form (TEST of `bicategory` on the inverse of a glued iso). -/
theorem botAssemblyMirror_inv_after :
    (botAssemblyMirror X X' Y Y' Z Z').inv =
      𝟙 _ ⊗≫
      (assoc (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫ assoc X' Z (Z' ⊗ (Y ⊗ (Y' ⊗ X))) ≫ braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X))))) ◁ (botAssemblyAfterMirror X X' Y Y' Z Z').inv ⊗≫
      𝟙 _ := by
  rw [botAssemblyMirror_eq_after]
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv]
  bicategory

/-- Mirror of `topTailShift_inv_after` (`EvalLinkCore.lean` l. 224): The inverse form of `topTailShiftMirror_hom_after`. -/
theorem topTailShiftMirror_inv_after :
    (topTailShiftMirror X X' Y Y' Z Z').inv =
      𝟙 _ ⊗≫
      ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫ braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X))) ◁ (topTailShiftAfterMirror X X' Y Y' Z Z').inv ⊗≫
      𝟙 _ := by
  have e :
      topTailShiftMirror X X' Y Y' Z Z' =
        Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫ braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X))) (topTailShiftAfterMirror X X' Y Y' Z Z') ≪⊗≫
        Iso.refl _ := by
    ext
    rw [topTailShiftMirror_hom_after]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
    bicategory
  rw [e]
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv]
  bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- Mirror of `closeInterchange` (`EvalLinkCore.lean` l. 249): **θ°, the closing interchange**: the S-closing carried out of P's slot past the P-closing, `cT° ≅ ρ° ⊙ cB°` on the five strands
(no `U_{R'}`, no braiding): the S-word split (`tensorRightComp₃`), the pentagonator at the slot's `a•_{S,S',P}` (`pentagonInvPairMirror S S' P (P'⊗R)`,
whose first two letters are `ρ°`), `a•_{S⊗S',P,P'⊗R} ⊙ ((E'_S ⊗ U_P) ⊗ U)` read as `(E'_S ⊗ U_{V°}) ⊙ a•_{I,P,P'⊗R}` (`k6Gen`), the triangle
`leftTwoUnitorAssocInv P (P'⊗R)`, the naturality of `L` at `bcP°` (`lunitNat`), the interchange of `bcP°` with `E'_S` (`blockInterchange⁻¹`), the
naturality of `a•` at `(U_S, U_{S'}, bcP°)` with `tensorIdLeft` — the bare cells under bc's `slotToCarriedMirror` and `boxPastCloseMirror`. -/
def closeInterchangeMirror :
    closingCompTopMirror dS dP ≅
      openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P) (dP.dual ⊗ R)).symm (blockCloseMirror dP R) ≪⊗≫
    whiskerRightIso (pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)) (((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R) ≪⊗≫
    whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (whiskerRightIso (k6Gen dS.ev P (dP.dual ⊗ R)) ((lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R)) ≪⊗≫
    whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (whiskerRightIso (leftTwoUnitorAssocInv P (dP.dual ⊗ R)) (blockCloseMirror dP R)) ≪⊗≫
    whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (lunitNat (blockCloseMirror dP R)).symm ≪⊗≫
    whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (whiskerRightIso (blockInterchange dS.ev (blockCloseMirror dP R)).symm (lunit R)) ≪⊗≫
    whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual) (whiskerRightIso (whiskerLeftIso (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (tensorIdLeft S dS.dual (blockCloseMirror dP R)).symm ≪≫ (assocInvNat (𝟙 S) (𝟙 dS.dual) (blockCloseMirror dP R)).symm) ((dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)) ≪⊗≫
    Iso.refl _

/-- Mirror of `preTop` (`EvalLinkCore.lean` l. 273): The top route before its composite crossing: the P-word split, `assocNat` at the S-word, the P-word merged, `χ⁻¹` and `λ`. -/
def preTopMirror :
    closingWordMirror dR dS dP ⟶
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ closingCompTopMirror dS dP) ≫ braid dR.dual R ≫ dR.ev :=
  𝟙 _ ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual P (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual P (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ◁ ((tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).inv ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((assocNat (𝟙 dR.dual) (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R))).hom ▷ ((((𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev) ≫ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ◁ (((tensorLeftComp₃ dR.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R)).hom ▷ braid dR.dual R) ▷ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (𝟙 dR.dual ×ₘ blockCloseMirror dP R)).inv ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompTopMirror dS dP)) ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
      𝟙 _

/-- Mirror of `postTop` (`EvalLinkCore.lean` l. 286): The top route after its composite crossing, on the strand `(cT° ⊗ U_{R'}) ⊙ E'_R` (the prefix `Π_T° ◁ a ◁ b ◁` stripped): `λ⁻¹`, `χ'`,
k15°–k20° at the pair P under the carried S-word, the S-word carried through the shift's associators, `closeOpenMirror dP dS` and the readback. -/
def postTopMirror :
    (closingCompTopMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ≫ ((assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assoc (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) :=
  𝟙 _ ⊗≫
      (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
      ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
      ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp₃ (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫ ((pentagonInvPairMirror P dP.dual R dR.dual).hom ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ assoc P (dP.dual ⊗ R) dR.dual ◁ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ◁ assocInv P dP.dual (R ⊗ dR.dual) ◁ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ assoc P (dP.dual ⊗ R) dR.dual ◁ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ◁ assocInv P dP.dual (R ⊗ dR.dual) ◁ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫ assoc P (dP.dual ⊗ R) dR.dual ◁ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ◁ assocInv P dP.dual (R ⊗ dR.dual) ◁ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫ assoc P (dP.dual ⊗ R) dR.dual ◁ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ◁ assocInv P dP.dual (R ⊗ dR.dual) ◁ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫ assoc P (dP.dual ⊗ R) dR.dual ◁ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ◁ assocInv P dP.dual (R ⊗ dR.dual) ◁ (dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom) ⊗≫
      (((assocNat (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R)) (𝟙 dR.dual)).hom ≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (tensorIdRight (blockCloseMirror dS P) (dP.dual ⊗ R) dR.dual).hom) ▷ ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))) ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ ((blockInterchange (blockCloseMirror dS P) (assoc dP.dual R dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual)) ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ◁ ((tensorIdRight (blockCloseMirror dS P) dP.dual (R ⊗ dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual) ≫ (assocInvNat (blockCloseMirror dS P) (𝟙 dP.dual) (𝟙 (R ⊗ dR.dual))).hom) ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      𝟙 _

/-- Mirror of `preBot` (`EvalLinkCore.lean` l. 309): The bottom route before its composite crossing: bc's `slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`, `prefixRegroupMirror`, et's S1/S2, `χ⁻¹`, `λ`. -/
def preBotMirror :
    closingWordMirror dR dS dP ⟶
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ closingCompBotMirror dS dP) ≫ braid dR.dual R ≫ dR.ev :=
  𝟙 _ ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((slotCloseSplitMirror dR dS dP).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((slotToCarriedMirror dR dS dP).hom ▷ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ ((boxPastCloseMirror dR dS dP).hom ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
      (prefixRegroupMirror dR dS dP).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (((tensorIdLeft dR.dual S (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).inv ▷ assoc dR.dual S (dS.dual ⊗ R) ≫ (assocNat (𝟙 dR.dual) (𝟙 S) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).hom) ▷ ((((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R) ≫ dR.ev)) ⊗≫
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (((tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ▷ braid dR.dual R) ▷ dR.ev)) ⊗≫
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ ((((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (𝟙 dR.dual ×ₘ blockCloseMirror dS R)).inv ▷ braid dR.dual R) ▷ dR.ev) ⊗≫
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ (((tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompBotMirror dS dP)) ▷ braid dR.dual R) ▷ dR.ev) ⊗≫
      𝟙 _

/-- Mirror of `postBot` (`EvalLinkCore.lean` l. 326): The bottom route after its composite crossing, on the strand `(cB° ⊗ U_{R'}) ⊙ E'_R`: `λ⁻¹`, `χ'`, k15°–k20° at the pair S under the carried
P-word, the P-word carried through the shift's associators, `closeOpenMirror dR dP`, `evalTailMirror`, and `botAssemblyMirror⁻¹` after the braid. -/
def postBotMirror :
    (closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶
      shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) :=
  𝟙 _ ⊗≫
      (tensorFun B).map₂ (𝟙 (closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
      ((tensorFun B).mapComp ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dS R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ ((pentagonInvPairMirror S dS.dual R dR.dual).hom ▷ (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S (dS.dual ⊗ R) dR.dual ◁ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ ((k16Mirror dR dS).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))) ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S (dS.dual ⊗ R) dR.dual ◁ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev)) ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S (dS.dual ⊗ R) dR.dual ◁ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom) ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S (dS.dual ⊗ R) dR.dual ◁ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ ((blockUnitMerge dS.ev dR.ev).hom ▷ lunit (unitObj B))) ⊗≫
      ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) ◁ (assoc S (dS.dual ⊗ R) dR.dual ◁ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ (dS.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom) ⊗≫
      ((assocNat (𝟙 S) (𝟙 dS.dual ⊗ₘ (blockCloseMirror dP R)) (𝟙 dR.dual)).hom ▷ ((𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual))) ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ◁ (((tensorLeftComp S ((𝟙 dS.dual ⊗ₘ (blockCloseMirror dP R)) ⊗ₘ 𝟙 dR.dual) (assoc dS.dual R dR.dual)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocNat (𝟙 dS.dual) (blockCloseMirror dP R) (𝟙 dR.dual)).hom) ≫ (tensorLeftComp S (assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) (𝟙 dS.dual ⊗ₘ ((blockCloseMirror dP R) ⊗ₘ 𝟙 dR.dual))).inv) ▷ assocInv S dS.dual (R ⊗ dR.dual)) ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ◁ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ◁ ((assocInvNat (𝟙 S) (𝟙 dS.dual) ((blockCloseMirror dP R) ⊗ₘ 𝟙 dR.dual)).hom ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ◁ (tensorIdLeft S dS.dual ((blockCloseMirror dP R) ⊗ₘ 𝟙 dR.dual)).hom) ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual)) ◁ ((tensorIdCompLeft dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev).hom ▷ runit (unitObj B)) ⊗≫
      (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual)) ◁ ((tensorFun B).map₂ (𝟙 dS.ev ×ₘ (closeOpenMirror dR dP).hom) ▷ runit (unitObj B)) ⊗≫
      (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual)) ◁ (((tensorIdCompLeft dS.ev (assoc P (dP.dual ⊗ R) dR.dual) ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual) ◁ ((tensorIdCompLeft dS.ev (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)) ◁ ((tensorIdCompLeft dS.ev (assocInv P dP.dual (R ⊗ dR.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assocInv P dP.dual (R ⊗ dR.dual)) ◁ (compTensorLeftId dS.ev (dP.ev ⊗ₘ dR.ev) (runit (unitObj B))).inv))) ▷ runit (unitObj B)) ⊗≫
      (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual)) ◁ ((tensorLeftComp₃ (S ⊗ dS.dual) (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual))).hom ▷ ((dS.ev ⊗ₘ (dP.ev ⊗ₘ dR.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual)) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))) ◁ (evalTailMirror dR dS dP).hom ⊗≫
      (botAssemblyAfterMirror R dR.dual P dP.dual S dS.dual).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫
      𝟙 _

/-- Mirror of `evalCloseTop_hom_split` (`EvalLinkCore.lean` l. 352): The top route cut at its crossing. -/
theorem evalCloseTopMirror_hom_split :
    (evalCloseTopMirror dR dS dP).hom =
      preTopMirror dR dS dP ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ postTopMirror dR dS dP)) ⊗≫
      𝟙 _ := by
  rw [evalCloseTopMirror_hom_grouped]
  simp only [preTopMirror, postTopMirror]
  bicategory

/-- Mirror of `evalCloseBot_hom_split` (`EvalLinkCore.lean` l. 360): The bottom route cut at its crossing. -/
theorem evalCloseBotMirror_hom_split :
    (evalCloseBotMirror dR dS dP).hom =
      preBotMirror dR dS dP ⊗≫
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ ((braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom ▷ dR.ev) ⊗≫
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ◁ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ postBotMirror dR dS dP) ⊗≫
      𝟙 _ := by
  rw [evalCloseBotMirror_hom_grouped, botAssemblyMirror_inv_after]
  simp only [preBotMirror, postBotMirror]
  bicategory

/-- Mirror of `cross_link` (`EvalLinkCore.lean` l. 370): **The crossings linked.** `braidNat U_{R'} cT°` followed by `θ° ⊗ U_{R'}`, the split and `braidNat U_{R'} ρ°⁻¹` is `U_{R'} ⊗ θ°`, the split and
`braidNat U_{R'} cB°` under `U_{R'} ⊗ ρ°`: `braidNat_natural` at θ° and `braidNat_comp` at `(ρ°, cB°)` with the unit cells `λ_{U_{R'}}` cancelled against the
tensorators (`braidNat_id_unit_hom_mirror`). -/
theorem cross_link_mirror :
    (braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorFun B).map₂ ((closeInterchangeMirror dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ▷ braid dR.dual R ≫ (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv ▷ braid dR.dual R ≫ (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ◁ (braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom := by
  have n := braidNat_natural (𝟙 (𝟙 dR.dual)) (closeInterchangeMirror (R := R) dS dP).hom
  have tl :
      (tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv =
        (tensorFun B).map₂ (𝟙 (openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ≫ ((tensorFun B).mapComp (openRebracketMirror R P dP.dual S dS.dual ×ₘ 𝟙 dR.dual) (closingCompBotMirror dS dP ×ₘ 𝟙 dR.dual)).hom := by
    simp [tensorRightComp]
  have tr :
      (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv =
        (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP)) ≫ ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ openRebracketMirror R P dP.dual S dS.dual) (𝟙 dR.dual ×ₘ closingCompBotMirror dS dP)).hom := by
    simp [tensorLeftComp]
  have e1 :
      ((tensorFun B).map₂ (𝟙 (openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ≫ (tensorFun B).map₂ (𝟙 (openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) : (tensorFun B).map ((openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP) ×ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ⟶ (tensorFun B).map ((openRebracketMirror R P dP.dual S dS.dual ≫ closingCompBotMirror dS dP) ×ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual))) =
        𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id]
  rw [← Category.assoc, ← n, Category.assoc, braidNat_id_unit_hom_mirror, braidNat_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc, tl, tr, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 9 12 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, reassoc_of% e1, Iso.inv_hom_id, whiskerLeft_id]
  simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
  slice_lhs 7 8 => rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  simp only [Category.id_comp]
  erw [Iso.inv_hom_id, Category.comp_id]

end Cattrace.ShadowDatum
