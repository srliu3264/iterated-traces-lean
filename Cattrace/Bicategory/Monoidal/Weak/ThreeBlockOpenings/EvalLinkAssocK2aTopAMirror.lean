import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2CutDefsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocUnitMateMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftL3POpen

/-!
# Upper mirror of `EvalLinkAssocK2aTopA` (the lower module, G3 hand UE) under the mirror dictionary (CANONICAL_FORMS.md §5 / UPPER_NOTES.md §1), for
`lem_three_block_openings_eval_link_upper_post_assoc_k2a`; transcribed (mtools/mirror.py) and compiled by G2 hand et, 2026-11-15. The lower
header follows, transcribed; "N1/N2", pieces and letters are the lower's names read in the mirror.

# (K2a) the N1' side, part A: `postLinkKappaBotMirror ▷ C` unfolded into its thirteen cells, and the two cancellations of the slot

For `lem_three_block_openings_eval_link_post_assoc_k2a`. `k2a_kbot_unfold_mirror`: `(postLinkKappaBotMirror dR dS dP).hom ▷ C` followed by any `ρ` is κ_slot's three
cells and κ_transport's ten, each whiskered `▷ C`, in the `⊗≫` chain shape of the moves (`bicategoricalIsoComp` unfolded, `bicategory`).
`k2a_pentSrc_a_cancel_mirror`: `pentSrc₄Mirror R' R P' a_{P,S',S}` against κ_slot's face `whiskerNatRight (𝟙 R') (k6Gen R P' a_{P,S',S})` (`pentSrc₄Mirror_eq_whiskerNatLeft`,
`whiskerNatLeft_id_symm_hom_mirror`). `k2a_slot_pip_cancel_mirror`: N2[4]'s `U⊗(U⊗pIP(P',P,S',S))` with its 4-split against κ_slot's first cell (the 4-merge and
`U⊗(U⊗pIP⁻¹)`): the tensorators cancel pairwise, `pIP ≫ pIP⁻¹ = 𝟙` under `map₂`. G3 hand UE, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

set_option maxHeartbeats 6400000 in
/-- `postLinkKappaBotMirror ▷ C`, followed by `ρ`, as the thirteen whiskered cells (κ_slot: 4-merge + `U⊗(U⊗pIP⁻¹)`, the `pentSrc₄Mirror` face, θ₂; κ_transport: the
ρ-merge, `pIP(R',V,S',S)`, `pIP(R',R,P',P⊗(S'⊗S))`, the counit insertion, π, the unit, `assocNatFirst⁻¹`, `π⁻¹`, `tensorLeftComp₃`, `k6Gen R' R a⁻¹`). -/
theorem k2a_kbot_unfold_mirror :
    ∀ {x : _ ⟶ _} (ρ : (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) R dR.dual ≫ ((assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ x),
      ((postLinkKappaBotMirror dR dS dP).hom ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ ρ) =
      ((assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual R ⊗ₘ 𝟙 dR.dual) ◁ (((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) (assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual)) (assocInv (S ⊗ dS.dual) P dP.dual) R).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫ (tensorRightComp ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ((assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫ (tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((pentagonInvPairMirror S dS.dual P dP.dual).inv ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (whiskerNatRight (k6Gen (assocInv S dS.dual P) dP.dual R) (𝟙 dR.dual)).hom ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((tensorFun B).map₂ ((pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) dR.dual).inv ≫ ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) dR.dual).inv ≫ (((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) dR.dual).inv)) ▷ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual)) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      ((tensorRightComp (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) dR.dual).hom ▷ (((assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      ((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ ((pentagonInvPairMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual).hom ▷ (((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual R ⊗ₘ 𝟙 dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (assocInv (S ⊗ dS.dual) (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual)) ◁ (pentagonInvPairMirror ((S ⊗ dS.dual) ⊗ P) dP.dual R dR.dual).hom) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual) ◁ ((whiskerLeftEquivCounit (S ⊗ dS.dual) (assocUnit P (dP.dual ⊗ R) dR.dual).symm).inv ▷ ((assocInv (S ⊗ dS.dual) (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ ((assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ assoc ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R) dR.dual ≫ (𝟙 ((S ⊗ dS.dual) ⊗ P) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual)) ◁ ((pentRev (S ⊗ dS.dual) P (dP.dual ⊗ R) dR.dual).hom ▷ (assoc ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R) dR.dual ≫ (𝟙 ((S ⊗ dS.dual) ⊗ P) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual) ≫ (assocInv (S ⊗ dS.dual) P ((dP.dual ⊗ R) ⊗ dR.dual))) ◁ ((assocCounit ((S ⊗ dS.dual) ⊗ P) (dP.dual ⊗ R) dR.dual).hom ▷ ((𝟙 ((S ⊗ dS.dual) ⊗ P) ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual)) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual)) ◁ ((assocInvNatLast (S ⊗ dS.dual) P (assoc dP.dual R dR.dual)).inv ▷ ((assocInv ((S ⊗ dS.dual) ⊗ P) dP.dual (R ⊗ dR.dual)) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual))) ◁ ((pentRev (S ⊗ dS.dual) P dP.dual (R ⊗ dR.dual)).inv ▷ ((assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual) ◁ ((tensorLeftComp₃ (S ⊗ dS.dual) (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) (assocInv P dP.dual (R ⊗ dR.dual))).hom ▷ ((assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual)) ≫ (assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (((S ⊗ dS.dual) ⊗ P) ⊗ dP.dual) R dR.dual)))) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (((openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ ((assoc P (dP.dual ⊗ R) dR.dual) ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ (assocInv P dP.dual (R ⊗ dR.dual)))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual)) ◁ (k6Gen (assocInv (S ⊗ dS.dual) P dP.dual) R dR.dual).inv) ▷ ((((((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((lunit P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ ρ := by
  intro x ρ
  simp only [postLinkKappaBotMirror, postLinkKappaSlotMirror, postLinkKappaTransportMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `pentSrc₄Mirror R' R P' a_{P,S',S}` is the inverse of κ_slot's face `whiskerNatRight (𝟙 R') (k6Gen R P' a_{P,S',S})`. -/
theorem k2a_pentSrc_a_cancel_mirror :
    pentSrc₄Mirror dR.dual R dP.dual (assocInv S dS.dual P) ≫
        (whiskerNatRight (k6Gen (assocInv S dS.dual P) dP.dual R) (𝟙 dR.dual)).hom = 𝟙 _ := by
  rw [pentSrc₄Mirror_eq_whiskerNatLeft, whiskerNatLeft_id_symm_hom_mirror, Iso.inv_hom_id]

set_option maxHeartbeats 6400000 in
/-- N2[4]'s `U⊗(U⊗pIP(P',P,S',S))` with its 4-split, then κ_slot's 4-merge and `U⊗(U⊗pIP(P',P,S',S)⁻¹)`: the identity of
`U_{R'} ⊗ (U_R ⊗ (U_{P'} ⊗ a_{P,S',S}))`. -/
theorem k2a_slot_pip_cancel_mirror :
    ((tensorFun B).map₂ ((tensorFun B).map₂ ((pentagonInvPairMirror S dS.dual P dP.dual).hom ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (((tensorFun B).map₂ ((tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp ((assoc S (dS.dual ⊗ P) dP.dual) ⊗ₘ 𝟙 R) (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).inv) ≫ ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorFun B).map₂ ((tensorRightComp ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual)) (assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual)) ⊗ₘ 𝟙 R) ((assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).inv) ≫ (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ ((tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual)) (assocInv (S ⊗ dS.dual) P dP.dual) R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp ((assocInv S dS.dual (P ⊗ dP.dual)) ⊗ₘ 𝟙 R) ((assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).inv)))) ≫
      ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 R) (assocInv (S ⊗ dS.dual) P dP.dual ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp (assocInv S dS.dual (P ⊗ dP.dual)) (assocInv (S ⊗ dS.dual) P dP.dual) R).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫ (tensorRightComp ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 R) ((assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R).hom ×ₘ 𝟙 (𝟙 dR.dual))) ≫ (tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 R) (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ assocInv (S ⊗ dS.dual) P dP.dual) R).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((pentagonInvPairMirror S dS.dual P dP.dual).inv ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) = 𝟙 _ := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [map₂_fst_id_inv_hom_mirror]
  simp only [whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [map₂_fst_id_inv_hom_mirror]
  simp only [whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [map₂_fst_id_inv_hom_mirror_assoc, ← map₂_snd_id_comp, map₂_fst_id_hom_inv_mirror]
  exact PrelaxFunctor.map₂_id _ _

end Cattrace.ShadowDatum
