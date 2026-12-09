import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlatMirror

/-!
# The evaluation link, (I') cut 2 of 3: the definitions of the (K2') cut — `κ_slot`, `κ_transport`, `κ_bot`, `κ_mid ▷ a`

The four definitions of EvalLinkAssocK2Cut, byte-identical, in a module of their own so that the lemmas about them (EvalLinkAssocK2aTopA–D,
EvalLinkAssocK2aFrameTop) can precede the statement module that proves `post_link_assoc_k2a` from them (the statement module imports them; they
cannot import it). Nothing else changes: same names, same namespace `Cattrace.ShadowDatum`, same text. G3 hand UE for G2 (owner of the cut), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **`κ_slot`: the slot instance's faces** (`X_T⁺ ≅ Y⁺`, letter-free). Under `U_{R'} ⊗ a_{R,P',W}`: the 4-merge of the double-slot letters
`U⊗(U⊗L3_PS) ⊙ U⊗(U⊗a_{P',P,S'⊗S})` and `U⊗(U⊗pIP(P',P,S',S)⁻¹)` (back to `U⊗(U⊗(U_{P'} ⊗ a_{P,S',S}))`); the `pentSrc₄` face
`whiskerNatLeft (𝟙 R') (k16Gen R P' (a_{P,S',S}))` (the a-letter back past `a_{R,P',−}`: `U_{R'} ⊗ (U_{R⊗P'} ⊗ a_{P,S',S}) ⊙ U_{R'} ⊗ a_{R,P',P⊗(S'⊗S)}`);
θ₂ = `U_{R'} ⊗ pIP(R⊗P',P,S',S)` with its 4-split (the bottom's piece 2). The five pentagonators of the associahedron at `(R, P', P, S', S)`
read in the slot: here `U_R ⊗ π(P',P,S',S)` and `π(R⊗P',P,S',S)` with the a-naturality face; the other three sit in `κ_mid`'s slot part
(`closeRebracket`, `fiveStrand`), see `post_link_assoc_k2b`. -/
def postLinkKappaSlot :
    (((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) : _ ⟶ _) ≅ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))
    (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)))
        (tensorLeftComp dR.dual (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))))) ≪≫
      tensorLeftComp dR.dual (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))))) ≪≫
    tensorLeftComp dR.dual (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) (𝟙 R ⊗ₘ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) ((pentagonInvPair dP.dual P dS.dual S).symm))))) ≪⊗≫
  whiskerNatLeft (𝟙 dR.dual) (k16Gen R dP.dual (assoc P dS.dual S)) ≪⊗≫
  whiskerRightIso
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (pentagonInvPair (R ⊗ dP.dual) P dS.dual S)) ≪≫
      (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).symm ≪≫
      whiskerLeftIso (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).symm ≪≫
        whiskerLeftIso (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).symm))
    (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ≪⊗≫
  Iso.refl _

/-- **`κ_transport`: the bottom's structural remainder** (`Y⁺ ≅ X_B⁺`, letter-free): N1's pieces 6 (the ρ-merge), 7 (`pIP(R',V,S',S)`),
9 (`pIP(R',R,P',−)`, at `P ⊗ (S'⊗S)` since the letters `U_P ⊗ E'_S`, `r_P` are out), 11 (the counit insertion `whiskerRightEquivCounit
(assocCounit R' (R⊗P') P) (S'⊗S)⁻¹`), 12 (`π(R',R⊗P',P,S'⊗S)`), 15 (`assocUnit R' (R⊗P') (P⊗(S'⊗S))⁻¹`), 18 (`assocNatFirst (a•_{R',R,P'}) P (S'⊗S)⁻¹`),
21 (`π(R'⊗R,P',P,S'⊗S)⁻¹`), 22 (`tensorRightComp₃`), 25 (`k16Gen R' R (a_{P',P,S'⊗S})⁻¹`), in this order; the junctions are `≪⊗≫` glue.
The faces of the associahedron at `(R', R, P', P, S'⊗S)` on the bottom's side, see `post_link_assoc_k2b`. -/
def postLinkKappaTransport :
    ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) : _ ⟶ _) ≅ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ≪⊗≫
  whiskerLeftIso (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) (whiskerRightIso (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S) ((𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) (pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual)
    (whiskerRightIso (whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).symm
      ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)))
    (whiskerRightIso (pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S)))
    (whiskerRightIso (assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).symm
      ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)))
    (whiskerRightIso (assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).symm ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)))
    (whiskerRightIso (pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).symm ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual)
    (whiskerRightIso
      (tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S))
      ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ≪⊗≫
  whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S))).symm ≪⊗≫
  Iso.refl _

/-- **`κ_bot`: the bottom's letter-free remainder** `X_T⁺ ≅ X_B⁺`: `κ_slot` then `κ_transport`. -/
def postLinkKappaBot :
    (((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) : _ ⟶ _) ≅ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  postLinkKappaSlot dR dS dP ≪⊗≫ postLinkKappaTransport dR dS dP ≪⊗≫ Iso.refl _

/-- **`κ_mid ▷ a_{P',P,S'⊗S}`** with the associators of the hom-category at both ends (`X_T⁺ ≅ X_B⁺`): the top-built letter-free
2-cell `postLinkKappaMid` (EvalLinkAssocKappa) whiskered by the window's a-letter. -/
def postLinkKappaMidLetter :
    (((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) : _ ⟶ _) ≅ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (postLinkKappaMid dR dS dP) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ≪⊗≫ Iso.refl _

end Cattrace.ShadowDatum
