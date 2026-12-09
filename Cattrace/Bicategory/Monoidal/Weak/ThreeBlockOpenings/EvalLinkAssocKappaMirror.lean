import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCoreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostBotMirror

/-!
# The evaluation link, the associahedron identity (I'): the letter-free isos `κ_top`, `κ_mid` (the cut of `post_link_assoc_identity`)

For `lem_three_block_openings_eval_link_post_assoc_identity` (EVAL_LINK_PLAN.md §5e-(I'), "Design decisions 01:2xZ", rightB): the identity
(I') `post_link_assoc_identity` (EvalLinkAssocIdentity, md5 8eb34a08) is cut into three identities K1, K2, K3 chained through two
intermediate normal forms N1, N2 (EvalLinkAssocK1/K2/K3). Both cuts are made at the point where the S-window `WS` of the pair `(P', P)` has
been formed in the slot `U_{R'} ⊗ (U_R ⊗ (−))`: the top reaches it on the 1-cell `X_T = (U_{R'} ⊗ a_{R,P',W}) ⊙ U⊗(U⊗a•_{P',P⊗S',S}) ⊙
U⊗(U⊗(a•_{P',P,S'} ⊗ U_S)) ⊙ U⊗(U⊗a_{P'⊗P,S',S})` (after its seven inner cells), the bottom on `X_B = (U_{R'} ⊗ ρ) ⊙ shiftTailBotMirror ⊙
(L3P ⊗ U_{S'⊗S}) ⊙ a_{R'⊗R,P'⊗P,S'⊗S} ⊙ a_{R',R,(P'⊗P)⊗(S'⊗S)}` (after the transport of the window past `L3P` and into the slot), both
followed by `WS ⊙ (U_{R'} ⊗ r_R) ⊙ E'_R`. This module defines the letter-free 2-cell between the two, at the Iso level:
* `postLinkKappaTopMirror : X_T ≅ BP ⊙ a_{R',R,(P'P)(S'S)}` — the top's tail read letter-free: the 3-merge, `U⊗(U⊗closeRebracketMirror⁻¹)` and the 2-split
  (the cell R₁₁' of `EvalLinkInnerWord` without its whiskering), the counit insertion `a•_{R',R,−} ⊙ a_{R',R,−}` (`assocUnit⁻¹`),
  `closingLinkAfterMirror`, and `(U_{R'} ⊗ ρ) ◁ botTailShiftAfterMirror`, all whiskered by `a_{R',R,(P'P)(S'S)}` (EvalLinkAssocIdentity l. 50 ff.:
  `counit_piece`, `KOUT`); `BP` is the prefix of `post_link`'s common target.
* `postLinkKappaMidMirror : X_T ≅ X_B` — `κ_top` followed by `(U_{R'} ⊗ ρ) ◁ botAssemblyAfterMirror` (`closePhiMirror (R', R, P', P)`, `assocCounit`,
  the tensorators) under `a_{R',R,(P'P)(S'S)}`.
With this definition K3 (N2 = LEFT) is an Iso cancellation (`botAssemblyAfter.hom` against the bottom's `botAssemblyAfterMirror⁻¹`, piece 17')
and an unfolding; the content of (I') is K1 (the S-window transport) and K2 (one associahedron relation). The glue `≪⊗≫` between the pieces
is the associators of the hom-categories only. Letters: none of `E'_R E'_P E'_S` occurs. Over `[SymmetricMonoidalBicategoryWeak B]`.
G1 hand EG under the text protocol for G2, 2026-11-15.

MIRROR (G2 hand et, 2026-11-15): the token transcription of `EvalLinkAssocKappa.lean` (md5 13f0f395) under the dictionary of CANONICAL_FORMS.md §5 /
UPPER_NOTES.md §1 (tensor factors reversed, `a ↔ a•`, `L ↔ R`, `tensorLeftComp(₃) ↔ tensorRightComp(₃)`, `k16Gen X Y g ↔ k6Gen g Y X`,
`pentagonInvPair X Y Z W ↔ pentagonInvPairMirror W Z Y X`, `pentSrc₄ ↔ pentSrc₄Mirror`, `shiftCell ↔ shiftCellMirror`, `evalWindow ↔ evalWindowMirror`,
every eval_link cell by its `Mirror` name; upper data `dR dS dP`); the prose above is the lower's read through the NAME dictionary (tensor factors
inside the prose are not reversed), the Lean text is authoritative. Definitions only (no sorry).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- **`κ_top`: the top route's letter-free tail** (`X_T ≅ BP ⊙ a_{R',R,(P'P)(S'S)}`). Under `U_{R'} ⊗ a_{R,P',W}`: the 3-merge of
`U⊗(U⊗L3_PS)`'s letters, `U⊗(U⊗closeRebracketMirror⁻¹)` (`L3_PS ⟶ l1 ⊙ l2`, the pentagonator `pIP(P',P,S',S)` with the unit of `a` at
`(P', P, S'⊗S)`), the 2-split; then the counit insertion `a•_{R',R,(P'P)(S'S)} ⊙ a_{R',R,(P'P)(S'S)}` (`assocUnit⁻¹`); then the link's
tails `closingLinkAfterMirror` (`fiveStrand⁻¹` in the slot `U_{R'} ⊗ (−)` with the tensorator merges and splits) and `(U_{R'} ⊗ ρ) ◁ botTailShiftAfterMirror`
(`pIP(R',V,S',S)`, `assocInvNat (U_{R'}) (a_{R,P',P}) (U_{S'⊗S})`, the counit and unit of `a`, `pentShiftRight`), both whiskered by
`a_{R',R,(P'P)(S'S)}`. The pieces are those of `post_link_assoc_identity`'s left side after its seventh inner cell, without the letters
`WS ⊙ (U_{R'} ⊗ r_R) ⊙ E'_R` they are whiskered by there (EVAL_LINK_PLAN.md §5e-(I'), Design decisions 01:2xZ). -/
def postLinkKappaTopMirror :
    (((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) : _ ⟶ _) ≅ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual :=
  whiskerLeftIso ((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual))
    (tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) dR.dual ≪≫
      (tensorFun B).map₂Iso (Iso.prod (tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) R) (Iso.refl (𝟙 dR.dual))) ≪≫
      (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (closeRebracketMirror P dP.dual S dS.dual).symm (Iso.refl (𝟙 R)))) (Iso.refl (𝟙 dR.dual))) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) R).symm (Iso.refl (𝟙 dR.dual))) ≪≫
      (tensorRightComp ((assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) (assoc (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) dR.dual).symm) ≪⊗≫
    whiskerLeftIso (((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (((assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) (assocUnit ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual) ≪⊗≫
    whiskerRightIso (closingLinkAfterMirror R dR.dual P dP.dual S dS.dual) (assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) (botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual)) (assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual) ≪⊗≫
    Iso.refl _

/-- **`κ_mid`: the letter-free 2-cell between the two routes' structural 1-cells where the S-window has been formed** (`X_T ≅ X_B`):
`κ_top` followed by `(U_{R'} ⊗ ρ) ◁ botAssemblyAfterMirror` (the pentagonator `closePhiMirror (R', R, P', P)` of the pair `P` under `− ⊗ U_{S'⊗S}`,
the cancelled `(a ⊗ U) ⊙ (a• ⊗ U)` by `assocCounit`, the tensorators `tensorLeftComp`) under `a_{R',R,(P'P)(S'S)}`. Definitional by rightB's
design decision of 2026-11-15 01:2xZ: the bottom's letter-free path does not start at `X_T` (its pentagonators act on `U_{R'} ⊗ a_{V,S',S}`
and `U_{R'} ⊗ a_{R,P',P}`, letters `X_T` lacks), so the half-way cell is taken from the top; K3 then cancels `botAssemblyAfterMirror` against
the bottom's piece 17'. -/
def postLinkKappaMidMirror :
    (((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) : _ ⟶ _) ≅ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual :=
  postLinkKappaTopMirror dR dS dP ≪⊗≫
    whiskerRightIso (whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) (botAssemblyAfterMirror R dR.dual P dP.dual S dS.dual)) (assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowDatum
