import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocKappaMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlat

/-!
# The evaluation link, (I') cut 2 of 3: the definitions of the (K2') cut — `κ_slot`, `κ_transport`, `κ_bot`, `κ_mid ▷ a`

The four definitions of EvalLinkAssocK2CutMirror (the upper mirror of EvalLinkAssocK2Cut, landed 022ec739), byte-identical, in a module of their own so that the lemmas about them (EvalLinkAssocK2aTopA–DMirror,
EvalLinkAssocK2aFrameTopMirror) can precede the statement module that proves `post_link_assoc_k2a_mirror` from them (the statement module imports them; they
cannot import it). Nothing else changes: same names, same namespace `Cattrace.ShadowDatum`, same text. Upper mirror: G2 hand et (owner of the cut°), 2026-11-15, after G3 hand UE's lower module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- **`κ_slot`: the slot instance's faces** (`X_T⁺ ≅ Y⁺`, letter-free). Under `U_{R'} ⊗ a_{R,P',W}`: the 4-merge of the double-slot letters
`U⊗(U⊗L3_PS) ⊙ U⊗(U⊗a_{P',P,S'⊗S})` and `U⊗(U⊗pIP(P',P,S',S)⁻¹)` (back to `U⊗(U⊗(U_{P'} ⊗ a_{P,S',S}))`); the `pentSrc₄Mirror` face
`whiskerNatRight (𝟙 R') (k6Gen R P' (a_{P,S',S}))` (the a-letter back past `a_{R,P',−}`: `U_{R'} ⊗ (U_{R⊗P'} ⊗ a_{P,S',S}) ⊙ U_{R'} ⊗ a_{R,P',P⊗(S'⊗S)}`);
θ₂ = `U_{R'} ⊗ pIP(R⊗P',P,S',S)` with its 4-split (the bottom's piece 2). The five pentagonators of the associahedron at `(R, P', P, S', S)`
read in the slot: here `U_R ⊗ π(P',P,S',S)` and `π(R⊗P',P,S',S)` with the a-naturality face; the other three sit in `κ_mid`'s slot part
(`closeRebracketMirror`, `fiveStrand`), see `post_link_assoc_k2b_mirror`. -/
def postLinkKappaSlotMirror :
    (((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) : _ ⟶ _) ≅ ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)
    (whiskerLeftIso ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)
        (tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) (assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) dR.dual ≪≫
          (tensorFun B).map₂Iso (Iso.prod (tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual)) (assocInv (S ⊗ dS.dual) P dP.dual) R) (Iso.refl (𝟙 dR.dual)))) ≪≫
      tensorRightComp ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ((assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual ≪≫
      (tensorFun B).map₂Iso (Iso.prod (tensorRightComp (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R) (Iso.refl (𝟙 dR.dual)))) ≪≫
    tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R) (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ((pentagonInvPairMirror S dS.dual P dP.dual).symm) (Iso.refl (𝟙 R)))) (Iso.refl (𝟙 dR.dual)))) ≪⊗≫
  whiskerNatRight (k6Gen (assocInv S dS.dual P) dP.dual R) (𝟙 dR.dual) ≪⊗≫
  whiskerRightIso
    ((tensorFun B).map₂Iso (Iso.prod (pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)) (Iso.refl (𝟙 dR.dual))) ≪≫
      (tensorRightComp (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) dR.dual).symm ≪≫
      whiskerLeftIso ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ((tensorRightComp (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) dR.dual).symm ≪≫
        whiskerLeftIso (((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) (tensorRightComp (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) dR.dual).symm))
    (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual) ≪⊗≫
  Iso.refl _

/-- **`κ_transport`: the bottom's structural remainder** (`Y⁺ ≅ X_B⁺`, letter-free): N1's pieces 6 (the ρ-merge), 7 (`pIP(R',V,S',S)`),
9 (`pIP(R',R,P',−)`, at `P ⊗ (S'⊗S)` since the letters `U_P ⊗ E'_S`, `r_P` are out), 11 (the counit insertion `whiskerLeftEquivCounit
(assocUnit R' (R⊗P') P) (S'⊗S)⁻¹`), 12 (`π(R',R⊗P',P,S'⊗S)`), 15 (`assocCounit R' (R⊗P') (P⊗(S'⊗S))⁻¹`), 18 (`assocNatFirst (a•_{R',R,P'}) P (S'⊗S)⁻¹`),
21 (`π(R'⊗R,P',P,S'⊗S)⁻¹`), 22 (`tensorLeftComp₃`), 25 (`k6Gen R' R (a_{P',P,S'⊗S})⁻¹`), in this order; the junctions are `≪⊗≫` glue.
The faces of the associahedron at `(R', R, P', P, S'⊗S)` on the bottom's side, see `post_link_assoc_k2b_mirror`. -/
def postLinkKappaTransportMirror :
    (((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual) : _ ⟶ _) ≅ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (tensorRightComp (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) dR.dual) (((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
  whiskerLeftIso (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (pentagonInvPairMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) (((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (assocInv (S ⊗ dS.dual) (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual)) (pentagonInvPairMirror ((S ⊗ dS.dual) ⊗ P) dP.dual R dR.dual) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual)
    (whiskerRightIso (whiskerLeftEquivCounit (S ⊗ dS.dual) (assocUnit P (dP.dual ⊗ R) dR.dual).symm).symm
      ((assocInv (S ⊗ dS.dual) (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ assoc ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R) dR.dual ≫ (𝟙 ((S ⊗ dS.dual) ⊗ P) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual))
    (whiskerRightIso (pentRev (S ⊗ dS.dual) P (dP.dual ⊗ R) dR.dual) (assoc ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R) dR.dual ≫ (𝟙 ((S ⊗ dS.dual) ⊗ P) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual) ≫ (assocInv (S ⊗ dS.dual) P ((dP.dual ⊗ R) ⊗ dR.dual)))
    (whiskerRightIso (assocCounit ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R) dR.dual)
      ((𝟙 ((S ⊗ dS.dual) ⊗ P) ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual)) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual))
    (whiskerRightIso (assocInvNatLast (S ⊗ dS.dual) P (assoc dP.dual R dR.dual)).symm ((assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual)) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)))
    (whiskerRightIso (pentRev (S ⊗ dS.dual) P dP.dual (R ⊗ dR.dual)).symm ((assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual)
    (whiskerRightIso
      (tensorLeftComp₃ (S ⊗ dS.dual) (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual)))
      ((assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual)) ≫ (assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual))) ≪⊗≫
  whiskerLeftIso ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual)) (k6Gen (assocInv (S ⊗ dS.dual) P dP.dual) R dR.dual).symm ≪⊗≫
  Iso.refl _

/-- **`κ_bot`: the bottom's letter-free remainder** `X_T⁺ ≅ X_B⁺`: `κ_slot` then `κ_transport`. -/
def postLinkKappaBotMirror :
    (((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) : _ ⟶ _) ≅ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) :=
  postLinkKappaSlotMirror dR dS dP ≪⊗≫ postLinkKappaTransportMirror dR dS dP ≪⊗≫ Iso.refl _

/-- **`κ_mid ▷ a_{P',P,S'⊗S}`** with the associators of the hom-category at both ends (`X_T⁺ ≅ X_B⁺`): the top-built letter-free
2-cell `postLinkKappaMidMirror` (EvalLinkAssocKappa) whiskered by the window's a-letter. -/
def postLinkKappaMidLetterMirror :
    (((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) : _ ⟶ _) ≅ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (postLinkKappaMidMirror dR dS dP) ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≪⊗≫ Iso.refl _

end Cattrace.ShadowDatum
