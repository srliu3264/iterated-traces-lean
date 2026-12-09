import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2CutDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocUnitMate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftL3POpen

/-!
# (K2a) the N1' side, part A: `postLinkKappaBot ▷ C` unfolded into its thirteen cells, and the two cancellations of the slot

For `lem_three_block_openings_eval_link_post_assoc_k2a`. `k2a_kbot_unfold`: `(postLinkKappaBot dR dS dP).hom ▷ C` followed by any `ρ` is κ_slot's three
cells and κ_transport's ten, each whiskered `▷ C`, in the `⊗≫` chain shape of the moves (`bicategoricalIsoComp` unfolded, `bicategory`).
`k2a_pentSrc_a_cancel`: `pentSrc₄ R' R P' a_{P,S',S}` against κ_slot's face `whiskerNatLeft (𝟙 R') (k16Gen R P' a_{P,S',S})` (`pentSrc₄_eq_whiskerNatLeft`,
`whiskerNatLeft_id_symm_hom`). `k2a_slot_pip_cancel`: N2[4]'s `U⊗(U⊗pIP(P',P,S',S))` with its 4-split against κ_slot's first cell (the 4-merge and
`U⊗(U⊗pIP⁻¹)`): the tensorators cancel pairwise, `pIP ≫ pIP⁻¹ = 𝟙` under `map₂`. G3 hand UE, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

set_option maxHeartbeats 6400000 in
/-- `postLinkKappaBot ▷ C`, followed by `ρ`, as the thirteen whiskered cells (κ_slot: 4-merge + `U⊗(U⊗pIP⁻¹)`, the `pentSrc₄` face, θ₂; κ_transport: the
ρ-merge, `pIP(R',V,S',S)`, `pIP(R',R,P',P⊗(S'⊗S))`, the counit insertion, π, the unit, `assocNatFirst⁻¹`, `π⁻¹`, `tensorRightComp₃`, `k16Gen R' R a⁻¹`). -/
theorem k2a_kbot_unfold :
    ∀ {x : _ ⟶ _} (ρ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶ x),
      ((postLinkKappaBot dR dS dP).hom ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ ρ) =
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ ((tensorLeftComp dR.dual (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom)) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) (𝟙 R ⊗ₘ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv)))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (whiskerNatLeft (𝟙 dR.dual) (k16Gen R dP.dual (assoc P dS.dual S))).hom ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom) ≫ (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv ≫ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv)) ▷ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom ▷ ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) ◁ (pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))).hom) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).inv ▷ ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S))))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)).hom ▷ (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S))))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S))) ◁ ((assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).inv ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S))))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).inv ▷ ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S))))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).inv ▷ ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S))))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷ ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S))))))) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ◁ (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S))).inv) ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ ρ := by
  intro x ρ
  simp only [postLinkKappaBot, postLinkKappaSlot, postLinkKappaTransport, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `pentSrc₄ R' R P' a_{P,S',S}` is the inverse of κ_slot's face `whiskerNatLeft (𝟙 R') (k16Gen R P' a_{P,S',S})`. -/
theorem k2a_pentSrc_a_cancel :
    pentSrc₄ dR.dual R dP.dual (assoc P dS.dual S) ≫
        (whiskerNatLeft (𝟙 dR.dual) (k16Gen R dP.dual (assoc P dS.dual S))).hom = 𝟙 _ := by
  rw [pentSrc₄_eq_whiskerNatLeft, whiskerNatLeft_id_symm_hom, Iso.inv_hom_id]

set_option maxHeartbeats 6400000 in
/-- N2[4]'s `U⊗(U⊗pIP(P',P,S',S))` with its 4-split, then κ_slot's 4-merge and `U⊗(U⊗pIP(P',P,S',S)⁻¹)`: the identity of
`U_{R'} ⊗ (U_R ⊗ (U_{P'} ⊗ a_{P,S',S}))`. -/
theorem k2a_slot_pip_cancel :
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).hom)) ≫ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).inv) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ (assocInv dP.dual (P ⊗ dS.dual) S)) (𝟙 R ⊗ₘ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))).inv) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).inv) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (𝟙 R ⊗ₘ (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))).inv) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).inv) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ (assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 R ⊗ₘ (assoc dP.dual P (dS.dual ⊗ S)))).inv)))) ≫
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ ((tensorLeftComp dR.dual (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom)) ≫ (tensorLeftComp dR.dual (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) (𝟙 R ⊗ₘ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv)) = 𝟙 _ := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [map₂_fst_id_inv_hom]
  simp only [whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [map₂_fst_id_inv_hom]
  simp only [whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [map₂_fst_id_inv_hom_assoc, ← map₂_fst_id_comp, map₂_fst_id_hom_inv]
  exact PrelaxFunctor.map₂_id _ _

end Cattrace.ShadowDatum
