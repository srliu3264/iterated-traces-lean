import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Paper.PairSwapWordEquationCastsB

/-!
# XiRF1SigmaBricks — the five engine bricks as conjugates of their Σ-cores

F1 direct route, phase 1 (G3 UGROUP4, 2026-10-31; `SCOPE_F1_DIRECT.md` §7 append). For each brick kind of the 34 Σ-steps of
`xrs_frame_transport` (`r0/SIGMA_STEPS.md`): `CastConj (<core>) (<brick> args).hom`, where the core is the brick's one `blockInterchange`
with the brick's own unit/assoc 1-cell whiskers — read off the landed normal forms `<brick>_hom_eq_sigma` (`NecklaceSigma.Swaps`), every other
factor a cast of the kit. `xrs_castConj_srcBottomPast`, `xrs_castConj_sinkBottomPast`, `xrs_castConj_sinkTopEmptyPast`, `xrs_castConj_srcEmptyPast`,
`xrs_castConj_srcTopPastCore`. The per-step conjugacies (`XiRF1SigmaL/R1/R2`) are these under the steps' wrappers.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
open MonoidalBicategory BraidedMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The brick `srcBottomPast S E` is its Σ-core `L•_R ◁ Σ_{S,E} ▷ a` up to casts. -/
theorem xrs_castConj_srcBottomPast {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    CastConj (lunitInv R ◁ (blockInterchange S E).hom ▷ assoc z₁ z₂ R') (srcBottomPast S E).hom := by
  rw [srcBottomPast_hom_eq_sigma]
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (xqs_isCast_lunitInvNaturality E) _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorIdLeft _ _ _).inv _))) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_assocNat _ _ _))) ?_
  exact IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (IsCastIso.associator _ _ _).inv

/-- The brick `sinkBottomPast F E` is its Σ-core `a• ◁ Σ_{F,E} ▷ L` up to casts. -/
theorem xrs_castConj_sinkBottomPast {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    CastConj (assocInv y₁ y₂ R ◁ (blockInterchange F E).hom ▷ lunit R') (sinkBottomPast F E).hom := by
  rw [sinkBottomPast_hom_eq_sigma]
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_assocInvNat _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorIdLeft _ _ _)) _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitNat _))) ?_
  exact IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (IsCastIso.associator _ _ _).inv

/-- The brick `sinkTopEmptyPast F E` is its Σ-core `a• ◁ Σ_{F,E} ▷ L_I` up to casts (its normal form `sinkTopEmptyPast_hom_eq_sigma`). -/
theorem xrs_castConj_sinkTopEmptyPast {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    CastConj (assocInv y₁ y₂ R ◁ (blockInterchange F E).hom ▷ lunit (unitObj B)) (sinkTopEmptyPast F E).hom := by
  rw [sinkTopEmptyPast_hom_eq_sigma]
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_rightTwoUnitorAssocInv _ _).inv _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_runitNat _).inv)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ isCast_lunitIsoRunitUnit.inv))) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_assocInvNat _ _ _) _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorIdLeft _ _ _)) _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitNat _))) ?_
  exact IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (IsCastIso.associator _ _ _).inv


/-- The brick `srcEmptyPast S S'` is its Σ-core `L•_I ◁ Σ_{S',S} ▷ a` up to casts. -/
theorem xrs_castConj_srcEmptyPast {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv (unitObj B) ◁ (blockInterchange S' S).hom ▷ assoc z₁ z₂ Z) (srcEmptyPast S S').hom := by
  rw [srcEmptyPast_hom_eq_sigma]
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (xqs_isCast_lunitInvNaturality S) _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv ?_
  refine IsCast.comp (IsCast.whiskerRight (IsCast.whiskerRight isCast_swallowtail_lunitInvIsoRunitInv_hom _) _) ?_
  refine IsCast.comp (IsCast.whiskerRight (xqs_isCast_runitInvNaturality S').inv _) ?_
  exact IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_topInsertUnnest _ _ _).inv)

/-- The brick `srcTopPastCore F S` is its Σ-core `R•_{y₁⊗y₂} ◁ Σ_{F,S} ▷ L` up to casts. -/
theorem xrs_castConj_srcTopPastCore {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ (blockInterchange F S).hom ▷ lunit (z₁ ⊗ z₂)) (srcTopPastCore F S).hom := by
  rw [srcTopPastCore_hom_eq_sigma]
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_topInsertUnnest _ _ _) _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_assocUnit _ _ _).inv _)) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.leftUnitor _))) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv ?_
  refine IsCast.comp (IsCast.whiskerRight (xqs_isCast_runitInvNaturality F).inv _) ?_
  refine IsCast.comp (IsCastIso.associator _ _ _) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerRight (pswB_isCast_lunitInvIsoRunitInv).inv _)) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerRight (xqs_isCast_lunitInvNaturality S).inv _)) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitEquiv_counit _))) ?_
  exact IsCast.whiskerLeft _ (IsCastIso.rightUnitor _)

end Cattrace
