import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostTopNormal
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostBot

/-!
# The evaluation link, the associahedron identity (I'): the letter-free isos `κ_top`, `κ_mid` (the cut of `post_link_assoc_identity`)

For `lem_three_block_openings_eval_link_post_assoc_identity` (EVAL_LINK_PLAN.md §5e-(I'), "Design decisions 01:2xZ", rightB): the identity
(I') `post_link_assoc_identity` (EvalLinkAssocIdentity, md5 8eb34a08) is cut into three identities K1, K2, K3 chained through two
intermediate normal forms N1, N2 (EvalLinkAssocK1/K2/K3). Both cuts are made at the point where the S-window `WS` of the pair `(P', P)` has
been formed in the slot `U_{R'} ⊗ (U_R ⊗ (−))`: the top reaches it on the 1-cell `X_T = (U_{R'} ⊗ a_{R,P',W}) ⊙ U⊗(U⊗a•_{P',P⊗S',S}) ⊙
U⊗(U⊗(a•_{P',P,S'} ⊗ U_S)) ⊙ U⊗(U⊗a_{P'⊗P,S',S})` (after its seven inner cells), the bottom on `X_B = (U_{R'} ⊗ ρ) ⊙ shiftTailBot ⊙
(L3P ⊗ U_{S'⊗S}) ⊙ a_{R'⊗R,P'⊗P,S'⊗S} ⊙ a_{R',R,(P'⊗P)⊗(S'⊗S)}` (after the transport of the window past `L3P` and into the slot), both
followed by `WS ⊙ (U_{R'} ⊗ r_R) ⊙ E'_R`. This module defines the letter-free 2-cell between the two, at the Iso level:
* `postLinkKappaTop : X_T ≅ BP ⊙ a_{R',R,(P'P)(S'S)}` — the top's tail read letter-free: the 3-merge, `U⊗(U⊗closeRebracket⁻¹)` and the 2-split
  (the cell R₁₁' of `EvalLinkInnerWord` without its whiskering), the counit insertion `a•_{R',R,−} ⊙ a_{R',R,−}` (`assocCounit⁻¹`),
  `closingLinkAfter`, and `(U_{R'} ⊗ ρ) ◁ botTailShiftAfter`, all whiskered by `a_{R',R,(P'P)(S'S)}` (EvalLinkAssocIdentity l. 50 ff.:
  `counit_piece`, `KOUT`); `BP` is the prefix of `post_link`'s common target.
* `postLinkKappaMid : X_T ≅ X_B` — `κ_top` followed by `(U_{R'} ⊗ ρ) ◁ botAssemblyAfter` (`closePhi (R', R, P', P)`, `assocUnit`,
  the tensorators) under `a_{R',R,(P'P)(S'S)}`.
With this definition K3 (N2 = LEFT) is an Iso cancellation (`botAssemblyAfter.hom` against the bottom's `botAssemblyAfter⁻¹`, piece 17')
and an unfolding; the content of (I') is K1 (the S-window transport) and K2 (one associahedron relation). The glue `≪⊗≫` between the pieces
is the associators of the hom-categories only. Letters: none of `E'_R E'_P E'_S` occurs. Over `[SymmetricMonoidalBicategoryWeak B]`.
G1 hand EG under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **`κ_top`: the top route's letter-free tail** (`X_T ≅ BP ⊙ a_{R',R,(P'P)(S'S)}`). Under `U_{R'} ⊗ a_{R,P',W}`: the 3-merge of
`U⊗(U⊗L3_PS)`'s letters, `U⊗(U⊗closeRebracket⁻¹)` (`L3_PS ⟶ l1 ⊙ l2`, the pentagonator `pIP(P',P,S',S)` with the unit of `a` at
`(P', P, S'⊗S)`), the 2-split; then the counit insertion `a•_{R',R,(P'P)(S'S)} ⊙ a_{R',R,(P'P)(S'S)}` (`assocCounit⁻¹`); then the link's
tails `closingLinkAfter` (`fiveStrand⁻¹` in the slot `U_{R'} ⊗ (−)` with the tensorator merges and splits) and `(U_{R'} ⊗ ρ) ◁ botTailShiftAfter`
(`pIP(R',V,S',S)`, `assocNat (U_{R'}) (a_{R,P',P}) (U_{S'⊗S})`, the counit and unit of `a`, `pentShiftRight`), both whiskered by
`a_{R',R,(P'P)(S'S)}`. The pieces are those of `post_link_assoc_identity`'s left side after its seventh inner cell, without the letters
`WS ⊙ (U_{R'} ⊗ r_R) ⊙ E'_R` they are whiskered by there (EVAL_LINK_PLAN.md §5e-(I'), Design decisions 01:2xZ). -/
def postLinkKappaTop :
    (((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) : _ ⟶ _) ≅ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) :=
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)))
    (tensorLeftComp₃ dR.dual (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp₃ R (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S))) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) (closeRebracket P dP.dual S dS.dual).symm))) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp R (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).symm) ≪≫
      (tensorLeftComp dR.dual (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)) (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)))) (assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).symm ≪⊗≫
    whiskerRightIso (closingLinkAfter R dR.dual P dP.dual S dS.dual) (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) (botTailShiftAfter R dR.dual P dP.dual S dS.dual)) (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) ≪⊗≫
    Iso.refl _

/-- **`κ_mid`: the letter-free 2-cell between the two routes' structural 1-cells where the S-window has been formed** (`X_T ≅ X_B`):
`κ_top` followed by `(U_{R'} ⊗ ρ) ◁ botAssemblyAfter` (the pentagonator `closePhi (R', R, P', P)` of the pair `P` under `− ⊗ U_{S'⊗S}`,
the cancelled `(a ⊗ U) ⊙ (a• ⊗ U)` by `assocUnit`, the tensorators `tensorRightComp`) under `a_{R',R,(P'P)(S'S)}`. Definitional by rightB's
design decision of 2026-11-15 01:2xZ: the bottom's letter-free path does not start at `X_T` (its pentagonators act on `U_{R'} ⊗ a_{V,S',S}`
and `U_{R'} ⊗ a_{R,P',P}`, letters `X_T` lacks), so the half-way cell is taken from the top; K3 then cancels `botAssemblyAfter` against
the bottom's piece 17'. -/
def postLinkKappaMid :
    (((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) : _ ⟶ _) ≅ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) :=
  postLinkKappaTop dR dS dP ≪⊗≫
    whiskerRightIso (whiskerLeftIso (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) (botAssemblyAfter R dR.dual P dP.dual S dS.dual)) (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowDatum
