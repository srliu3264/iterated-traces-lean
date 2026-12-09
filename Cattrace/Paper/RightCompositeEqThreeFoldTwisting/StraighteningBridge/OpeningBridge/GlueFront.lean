import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.GlueSteps

/-!
# `lem_right_composite_opening_core`, part `OpeningBridge.GlueFront`: the front and `coreL = coreR` (G1, stage 3)

Step 4 of the glue. `coreLW = (LF ▷ C_1) ⊗≫ (_ ◁ sinkR) ⊗≫ 𝟙` (`LF_assemble`) and `coreR = (RF ▷ C_1) ⊗≫ (_ ◁ sinkR) ⊗≫ 𝟙`
(`coreR_eq`); the front `LF` is the split, `β_N⁻¹`, a chain `Θ` under `E* ⊙ (U ⊗ N)` and `β_N` (`LF_eq`), and `Θ` is carried in
stages to `b ◁ ΘR` where `ΘR` is `openTp` and `sinkBottomPast⁻¹`:

* stage A (`segA`, `claimA'`): the P-crossing;
* stage B (`stageB`): k15°-k17° before the block's braid cell, s8-s9 after s11 and s14's braid cell, then `glue4_eq`;
* stage C (`stageC`): `braidCreationPass_eq` on the segment `creationOpen`, k15°, `glue4R`, s8-s9, s12-s13, s14's tail (`bcpL_chain`);
* stage D (`stageD`): the cancellations of `β_{T'}⁻¹`'s pieces (`c1c3_eq`) against k14°, `braidCreationPassR`'s first two cells;
* stage E (`ΘR'_eq`): `annihilationOpen_natural` and `openTp_hom`.

Then `front : LF = RF` (`cross_sandwich` for `β_N`), `openingCoreR_eq' : coreLW = coreR` and `openingCoreR_eq_glue : coreL = coreR`.
The four long regroupings run under `set_option maxHeartbeats 1600000 in`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-! ### Step 4 preparations: the blocks of `Pc`, `Kb0a`, `Sbp` in the forms the regions use -/

theorem kR9_eq : kR9 d P = tensorLeftComp d.dual (lunit A) P ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (lunitNat P).symm) ≪≫
    (tensorLeftComp d.dual (𝟙 (unitObj B) ⊗ₘ P) (lunit A)).symm := rfl
theorem kR10_eq : kR10 d P = tensorLeftComp d.dual (d.coevDual ⊗ₘ 𝟙 A) (𝟙 (unitObj B) ⊗ₘ P) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (blockInterchange d.coevDual P).symm) ≪≫
    (tensorLeftComp d.dual (𝟙 (A ⊗ d.dual) ⊗ₘ P) (d.coevDual ⊗ₘ 𝟙 A)).symm := rfl
theorem kR11_eq : kR11 d P = tensorLeftComp d.dual (assocInv A d.dual A) (𝟙 (A ⊗ d.dual) ⊗ₘ P) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual))
      (whiskerLeftIso (assocInv A d.dual A) (tensorIdLeft A d.dual P).symm ≪≫ (assocInvNat (𝟙 A) (𝟙 d.dual) P).symm)) ≪≫
    (tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (assocInv A d.dual A)).symm := rfl

/-- s14 of `conn'` is the generic `s14Big`. -/
theorem s14_eq : (whiskerLeftIso (𝟙 A ⊗ₘ runitInv d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ (tensorLeftComp A (runitInv d.dual) ((𝟙 d.dual ⊗ₘ d.evDual) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerRightIso (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A d.dual)) ≪⊗≫ whiskerLeftIso (runitInv d.dual) (whiskerRightIso (braidNat (𝟙 d.dual) d.evDual) ((((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ (((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ≪⊗≫ whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assocNat (𝟙 d.dual) P (𝟙 d.dual)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm)) = s14Big A d.dual d.evDual P := rfl

/-- `Pc` is k9°-k11° in `glue3a`'s form, then k12°. -/
theorem Pc_eq : Pc d P = 𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual) ⊗≫ (assoc d.dual A (d.dual ⊗ A) ◁ (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫
    ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ 𝟙 ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)) := by
  simp only [Pc, glue3aL, kR9_eq, kR10_eq, kR11_eq, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- k15°-k17° on the suffix `(a• ⊗ U) ⊙ ((C* ⊗ U) ⊗ U) ⊙ (L ⊗ U) ⊙ C*`. -/
noncomputable def K1517 : (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ⟶ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual :=
  𝟙 _ ⊗≫ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((kR16 d).hom ▷ ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
    (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((leftTwoUnitorAssocInv A d.dual).hom ▷ d.coevDual))))) ⊗≫ 𝟙 _

/-- `Kb0a` is k14° then k15°-k17°. -/
theorem Kb0a_eq : Kb0a d = 𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ⊗≫ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ d.coevDual)) ⊗≫ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ K1517 d)) ⊗≫ 𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual) := by
  simp only [Kb0a, K1517, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- s7-s9 of `conn'` on the word after `E* ⊙ (U ⊗ N)`. -/
noncomputable def S789 : runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ⟶ braid d.dual A ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) :=
  𝟙 _ ⊗≫ (runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    (runitInv (d.dual ⊗ A) ◁ ((blockInterchange (braid d.dual A) d.evDual).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    ((runitInvNaturality (braid d.dual A)).inv ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫ 𝟙 _

/-- s11-s14 of `conn'` on the word after `E* ⊙ b ⊙ (N ⊗ U)`. -/
noncomputable def S1114 : runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ⟶ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) :=
  𝟙 _ ⊗≫ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    (runitInv (A ⊗ d.dual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    ((runitInvTensor A d.dual).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫
    (s14Big A d.dual d.evDual P).hom ⊗≫ 𝟙 _

/-- `Sb'` is s7-s9 under `E* ⊙ (U ⊗ N)`, then s10 = `β_N`, then s11-s14 under `E* ⊙ b ⊙ (N ⊗ U)`. -/
theorem Sbp_eq : Sbp d N P = (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ S789 d P)) ⊗≫
    (d.evDual ◁ ((braidNat (𝟙 d.dual) N).hom ▷ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ S1114 d P))) ⊗≫ 𝟙 _ := by
  simp only [Sbp]
  rw [s14_eq]
  simp only [S789, S1114, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory



/-! ### Step 4: the front `LF` and its chain `Θ` under `E* ⊙ (U ⊗ N)` -/

/-- The front of `coreLW`: everything before the sinks' `sinkR`, on the word without `C_1`. -/
noncomputable def LF : d.evDual ≫ braid d.dual A ≫ ((N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ⟶ (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual) :=
  KaN d N P ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ Kb0a d) ⊗≫ (Xi d N P ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual)) ⊗≫ 𝟙 _

/-- Steps 1-3 together. -/
theorem step123 : coreLW d N P = (KaN d N P ▷ d.coev) ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (Kb0a d ▷ d.coev)) ⊗≫ (Xi d N P ▷ sinkSrc d.coevDual d.coevDual d.coev) ⊗≫
    ((d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ◁ sinkR d.coevDual d.coevDual d.coev) ⊗≫ 𝟙 (coreTgt d N P) := by
  rw [step1, step3]
  trans ((Ka d N P ⊗≫ (Eta d N P ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ▷ d.coev ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (Kb0a d ▷ d.coev)) ⊗≫ (Xi d N P ▷ sinkSrc d.coevDual d.coevDual d.coev) ⊗≫
    ((d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ◁ sinkR d.coevDual d.coevDual d.coev) ⊗≫ 𝟙 (coreTgt d N P))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [step2]

/-- `coreLW` is the front whiskered by `C_1`, then `sinkR`. -/
theorem LF_assemble : coreLW d N P = (LF d N P ▷ d.coev) ⊗≫ ((d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ◁ sinkR d.coevDual d.coevDual d.coev) ⊗≫ 𝟙 (coreTgt d N P) := by
  rw [step123]
  simp only [LF, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The P-crossing's left side as a block (`claimA`'s left side). -/
noncomputable def PcrossL : ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual)) ⟶ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) := 𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ (braidNat (𝟙 d.dual) P).inv) ⊗≫ (glue3aL A d.dual d.coevDual P ▷ braid d.dual A) ⊗≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (kR14 d).hom) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))
/-- The P-crossing's right side as a block (`claimA`'s right side). -/
noncomputable def PcrossR : ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual)) ⟶ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) := 𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ PST d P) ⊗≫ ((braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))
theorem claimA' : PcrossL d P = PcrossR d P := claimA d P

/-- The segment of the chain that the P-crossing rearranges: `β_P⁻¹`, the opening of `U ⊗ T'`, the creation opened,
k9°-k11°, k12°, k14°. -/
noncomputable def SegA : ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ ((𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ d.coevDual))) ⊗≫ 𝟙 _

/-- The same segment rearranged: the opening of `U ⊗ T'`, the creation opened, the P-crossing's left side, k12°. -/
noncomputable def SegA' : ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (PcrossL d P ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ ((kR12 d P).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 _

/-- The chain of the front under `E* ⊙ (U ⊗ N)`, after the split and `β_N⁻¹`, before `β_N`. -/
noncomputable def Θ : (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ SegA d P ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ K1517 d))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (S789 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)) ⊗≫ (braid d.dual A ◁ (S1114 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 _

/-- The front is the split, `β_N⁻¹`, the chain `Θ` under `E* ⊙ (U ⊗ N)`, and `β_N`. -/
theorem LF_eq : LF d N P = (d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ Θ d P)) ⊗≫
    (d.evDual ◁ ((braidNat (𝟙 d.dual) N).hom ▷ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 _ := by
  simp only [LF, KaN]
  rw [kR1_eq]
  trans (((transportD d (N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P))).inv ⊗≫ (d.evDual ◁ ((kR1W d N P).hom ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ Pc d P) ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ Kb0a d) ⊗≫ (Xi d N P ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual)) ⊗≫ 𝟙 _)
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [castK1, Pc_eq, Kb0a_eq]
  simp only [Xi]
  rw [Sbp_eq]
  trans ((d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ SegA d P ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ K1517 d))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (S789 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)) ⊗≫ 𝟙 (braid d.dual A ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).hom ▷ ((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ≫
      ((braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual)) ◁ (S1114 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))))) ⊗≫ 𝟙 _)
  · simp only [SegA, G1, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first]
  simp only [Θ, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


/-! ### Stage A: the P-crossing in the chain -/

/-- The segment `SegA` rearranged into `SegA'`: `β_P⁻¹` past the opening of `U ⊗ T'` and the creation, k12° past k14°. -/
theorem segA : SegA d P = SegA' d P := by
  simp only [SegA, SegA', PcrossL, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans (𝟙 ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)) ≫ ((openT1 d).hom ▷ (((𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A) ≫ d.coevDual))) ⊗≫
    ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ d.coevDual))) ⊗≫ 𝟙 (runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))
  · bicategory
  rw [← exch_left_first (openT1 d).hom ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)]
  trans (𝟙 ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual))) ≫
    ((creationOpen A d.dual d.evDual).hom ▷ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ≫ (((𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A) ≫ d.coevDual)))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ d.coevDual))) ⊗≫ 𝟙 (runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))
  · bicategory
  rw [← exch_left_first (creationOpen A d.dual d.evDual).hom (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual))]
  trans (𝟙 ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫
    ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (((kR12 d P).hom ▷ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A) ≫ d.coevDual)) ≫ (((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((kR14 d).hom ▷ d.coevDual)))) ⊗≫ 𝟙 (runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))
  · bicategory
  rw [exch_left_first (kR12 d P).hom ((kR14 d).hom ▷ d.coevDual)]
  bicategory

/-! ### Blocks for stages B and C: `S789 = s7 ; S89m`, `S1114 = s11 ; s14β ; S1213m ; Tail7` -/

/-- s8, s9 of `conn'` on their own three letters. -/
noncomputable def S89m : runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ braid d.dual A ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) :=
  𝟙 _ ⊗≫ (runitInv (d.dual ⊗ A) ◁ (blockInterchange (braid d.dual A) d.evDual).hom) ⊗≫ ((runitInvNaturality (braid d.dual A)).inv ▷ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ⊗≫ 𝟙 _

theorem S789_eq : S789 d P = 𝟙 _ ⊗≫ (runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    (S89m d ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫ 𝟙 _ := by
  simp only [S789, S89m, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- s12, s13 of `conn'` on their own three letters. -/
noncomputable def S1213m : runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ assoc A d.dual (d.dual ⊗ A) ⟶ (𝟙 A ⊗ₘ runitInv d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) :=
  𝟙 _ ⊗≫ (runitInv (A ⊗ d.dual) ◁ (whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom) ⊗≫ ((runitInvTensor A d.dual).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual))) ⊗≫ 𝟙 _

/-- The tail of s14 in two-factor form (the last seven cells of `braidCreationPassL`, without `b ◁` and the trailing `a• ⊙ a•`). -/
noncomputable def Tail7 : (𝟙 A ⊗ₘ runitInv d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ⟶ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) :=
  𝟙 _ ⊗≫
    ((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) (braid d.dual (d.dual ⊗ A))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    ((𝟙 A ⊗ₘ runitInv d.dual) ◁ (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (braidNat (𝟙 d.dual) d.evDual))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    ((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((tensorLeftComp A (braid d.dual (unitObj B)) (d.evDual ⊗ₘ 𝟙 d.dual)).inv ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    ((tensorLeftComp A (runitInv d.dual) (braid d.dual (unitObj B))).hom ▷ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫
    (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (braidUnitInvZeta d.dual))).hom ▷ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ (tensorLeftComp A ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (assocNat (𝟙 d.dual) P (𝟙 d.dual))) ≪≫ (tensorLeftComp A (assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm).hom)) ⊗≫
    ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ⊗≫ 𝟙 _

/-- `s14Split` is the braid cell of the block, then `Tail7`. -/
theorem s14Split_eq : s14Split A d.dual d.evDual P = 𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ◁ (((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫ Tail7 d P ⊗≫ 𝟙 _ := by
  simp only [s14Split, Tail7, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `S1114` is s11, the braid cell of the block (s14's first inner cell), s12-s13, then the tail of s14. -/
theorem S1114_eq : S1114 d P = 𝟙 _ ⊗≫ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ (assoc A d.dual (d.dual ⊗ A) ◁ (((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫ (S1213m d ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫ Tail7 d P ⊗≫ 𝟙 _ := by
  simp only [S1114]
  rw [s14_split, s14Split_eq]
  simp only [S1213m, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans (𝟙 _ ⊗≫ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫ (runitInv (A ⊗ d.dual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    (((runitInvTensor A d.dual).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ◁ (((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫ Tail7 d P ⊗≫ 𝟙 _)
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first]
  trans (𝟙 _ ⊗≫ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    (runitInv (A ⊗ d.dual) ◁ (((whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≫ ((assoc A d.dual (unitObj B) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    ((runitInvTensor A d.dual).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫ Tail7 d P ⊗≫ 𝟙 _)
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### Stage B: k15°-k17° before the block's braid, s8-s9 after s11 and the block's braid cell; `glue4` -/

/-- The chain after stage B: the glue4 segment (`glue4L`) isolated. -/
noncomputable def ΘB : (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ PST d P) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ K1517 d))) ⊗≫
    ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (glue4L A d.dual P ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ⊗≫
    (S89m d ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((S1213m d ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ (Tail7 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 _

set_option maxHeartbeats 1600000 in
theorem stageB : Θ d P = ΘB d P := by
  unfold Θ
  rw [segA]
  simp only [SegA']
  rw [claimA']
  simp only [PcrossR]
  rw [S789_eq, S1114_eq]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ PST d P) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (((braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (((kR12 d P).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ K1517 d)))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ ((runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)) ⊗≫ ((S89m d ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A)) ≫ (((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ≫ ((braid d.dual A ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ (((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))))) ⊗≫
    (braid d.dual A ◁ ((runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ (assoc A d.dual (d.dual ⊗ A) ◁ (((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((S1213m d ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ (Tail7 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first (kR12 d P).hom (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ K1517 d), exch_left_first (S89m d) ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ (((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ PST d P) ▷ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((((braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ K1517 d))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ ((kR12 d P).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ ((runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)) ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ (((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ⊗≫ ((S89m d ▷ (assoc A d.dual (d.dual ⊗ A) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ≫ ((braid d.dual A ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ◁ (assoc A d.dual (d.dual ⊗ A) ◁ ((((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))))) ⊗≫
    (braid d.dual A ◁ ((S1213m d ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ (Tail7 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first (braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv (K1517 d), exch_left_first (S89m d) (assoc A d.dual (d.dual ⊗ A) ◁ ((((tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom) ≫ (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)).inv) ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))]
  simp only [ΘB, glue4L, kR12_eq, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


/-! ### Stage C: `braidCreationPass_eq` -/

/-- k14° and the P-crossing's right-of-braid part, as one block on the word after the opened creation. -/
noncomputable def PK : ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ (((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual) ⊗≫ ((braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ PST d P) ▷ d.coevDual) ⊗≫ 𝟙 _

/-- k16°, k17° on their own letters. -/
noncomputable def K1617 : (assocInv (A ⊗ d.dual) A d.dual ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ ((kR16 d).hom ▷ ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((leftTwoUnitorAssocInv A d.dual).hom ▷ d.coevDual)) ⊗≫ 𝟙 _

theorem K1517_eq : K1517 d = 𝟙 _ ⊗≫ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ K1617 d))) ⊗≫ 𝟙 _ := by
  simp only [K1517, K1617, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The glue4 right side, s8-s9, s12-s13 and the tail of s14, as one block on the prefix word. -/
noncomputable def Post4 : (runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ⟶ (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) :=
  𝟙 _ ⊗≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ (glue4R A d.dual P ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫ (S89m d ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫
    (braid d.dual A ◁ (S1213m d ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫ (braid d.dual A ◁ Tail7 d P) ⊗≫ 𝟙 _

/-- The chain after stage C: `braidCreationPassR` in the middle. -/
noncomputable def ΘC : (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ PK d P) ⊗≫ (braidCreationPassR A d.dual d.evDual P ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 _

/-- The left route of `braidCreationPass_eq`, as it sits in the chain. -/
theorem bcpL_chain : 𝟙 (braidCreationSrc A d.dual d.evDual P ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (creationOpen A d.dual d.evDual).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
    (Post4 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 (braidCreationTgt A d.dual d.evDual P ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) = braidCreationPassL A d.dual d.evDual P ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) := by
  simp only [braidCreationPassL, creationOpen, glue4R, Post4, S89m, S1213m, Tail7, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
theorem stageC : ΘB d P = ΘC d P := by
  unfold ΘB ΘC
  rw [glue4_eq, K1517_eq]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    (((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ PK d P)) ⊗≫
    ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
    (((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ K1617 d)) ≫ (Post4 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [PK, Post4, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first (creationOpen A d.dual d.evDual).hom (PK d P), ← exch_left_first (Post4 d P) (assocInv A d.dual (A ⊗ d.dual) ◁ K1617 d)]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((openT1 d).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ PK d P) ⊗≫
    (𝟙 (braidCreationSrc A d.dual d.evDual P ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (creationOpen A d.dual d.evDual).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
      ((runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
      (Post4 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ 𝟙 (braidCreationTgt A d.dual d.evDual P ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [bcpL_chain, braidCreationPass_eq]


/-! ### Stage D: the cancellations of the braid pieces -/

theorem kR14_eq' : kR14 d = Iso.refl _ ≪⊗≫ whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) (braid d.dual A) ≪⊗≫ braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
    whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).symm ≪⊗≫ Iso.refl _ := rfl

/-- The P-crossing's right-of-braid part without the first merge: `P ⊗ U` passes `f ⊗ U`, the block, the split. -/
noncomputable def PST2 : ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ⟶ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) :=
  𝟙 _ ⊗≫ (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual).hom ⊗≫ (tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual)) ⊗≫
    (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual).inv ⊗≫ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ⊗≫ 𝟙 _

theorem PST_eq : PST d P = 𝟙 _ ⊗≫ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ PST2 d P ⊗≫ 𝟙 _ := by
  simp only [PST, PST2, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The generator's route of `braidCreationPass_eq` after the braid of `Y` past the merged creation, without the leading `b ◁`. -/
noncomputable def bcpR7 : ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ⟶ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual :=
  𝟙 _ ⊗≫ ((tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ⊗≫
    ((middleTwoUnitorRev A d.dual).hom ▷ (((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual)).inv ▷ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ◁ (pentRevShift A d.dual A d.dual).hom))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((tensorLeftComp A ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (assocNat (𝟙 d.dual) P (𝟙 d.dual))) ≪≫ (tensorLeftComp A (assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm).hom ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual)))) ⊗≫
    ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual)) ⊗≫ 𝟙 _

theorem bcpR_eq : braidCreationPassR A d.dual d.evDual P =
    𝟙 _ ⊗≫ ((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ⊗≫
      ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ⊗≫ (braid d.dual A ◁ bcpR7 d P) ⊗≫ 𝟙 _ := by
  simp only [braidCreationPassR, bcpR7, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The chain after stage D: everything under `b`. -/
noncomputable def ΘD : (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual) :=
  𝟙 _ ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
    (braid d.dual A ◁ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ◁ (PST2 d P ▷ d.coevDual))) ⊗≫ (braid d.dual A ◁ (bcpR7 d P ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 _


set_option maxHeartbeats 1600000 in
theorem stageD : ΘC d P = ΘD d P := by
  unfold ΘC ΘD
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ ((𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫ (braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ⊗≫ ((openT1 d).hom ▷ braid d.dual A) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ PK d P) ⊗≫ (braidCreationPassR A d.dual d.evDual P ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [PK, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [c1c3_eq]
  simp only [PK]
  rw [kR14_eq', PST_eq, bcpR_eq]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).inv ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ (braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ ((braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (((braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ ((braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (PST2 d P ▷ d.coevDual))) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ◁ bcpR7 d P) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  simp only [inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ ((braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (PST2 d P ▷ d.coevDual))) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ◁ bcpR7 d P) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  simp only [inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ ((braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (PST2 d P ▷ d.coevDual))) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ◁ bcpR7 d P) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ((braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (((braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ ((braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual)) ≫ d.coevDual))) ≫ (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (PST2 d P ▷ d.coevDual)))) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ◁ bcpR7 d P) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (PST2 d P ▷ d.coevDual))]
  simp only [inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual)) ≫ d.coevDual)) ≫ (((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (PST2 d P ▷ d.coevDual))) ⊗≫ (((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ≫ d.coevDual))) ≫ ((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ≫ d.coevDual)))) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ◁ bcpR7 d P) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first (braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv (PST2 d P ▷ d.coevDual)]
  simp only [inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  trans (𝟙 (braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗≫ (braid d.dual A ◁ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ (braid d.dual A ◁ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫ ((braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual)) ◁ (PST2 d P ▷ d.coevDual)) ⊗≫ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ≫ d.coevDual)) ≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).hom ▷ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ≫ d.coevDual))) ⊗≫ ((braid d.dual A ◁ bcpR7 d P) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 (braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  simp only [inv_hom_whiskerRight, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### Stage E: the chain under `b`, `annihilationOpen_natural`, `openTp` -/

/-- The chain after stage D without the leading `b ◁`. -/
noncomputable def ΘR' : ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ⟶ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual :=
  𝟙 _ ⊗≫ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ◁ (PST2 d P ▷ d.coevDual)) ⊗≫ (bcpR7 d P ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ K1617 d) ⊗≫ 𝟙 _

theorem ΘD_bp : ΘD d P = braid d.dual A ◁ ΘR' d P := by
  simp only [ΘD, ΘR', bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The right side's chain under `E* ⊙ b ⊙ (N ⊗ U)`: `openTp` (typed on the word) and `sinkBottomPast⁻¹`. -/
noncomputable def ΘR : ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ⟶ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual :=
  𝟙 _ ⊗≫ ((tensorRightIso₁₁ (pentRTStarW d) d.dual ≪≫ upperTriangleOpen d d.dual).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ d.coevDual)) ⊗≫ 𝟙 _

/-- The front of `coreR`: the split, then `ΘR` under `E* ⊙ b ⊙ (N ⊗ U)`. -/
noncomputable def RF : d.evDual ≫ braid d.dual A ≫ ((N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ⟶ (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual) :=
  (d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫ (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ΘR d P))) ⊗≫ 𝟙 _

/-- `coreR`'s split is `splitW`. -/
theorem coreRsplit_eq : ((tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).symm ≪≫
    whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp d.upperShadowDatum.T P d.dual).symm) = splitW d N P := rfl

/-- `coreR` is its front whiskered by `C_1`, then `sinkR`. -/
theorem coreR_eq : coreR d N P = (RF d N P ▷ d.coev) ⊗≫ ((d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ◁ sinkR d.coevDual d.coevDual d.coev) ⊗≫ 𝟙 (coreTgt d N P) := by
  unfold coreR
  rw [castR_eq, coreRsplit_eq, openTp_eq]
  simp only [RF, ΘR, sinkR, Bicategory.id_whiskerRight, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


/-- The braid of `Y` past the creation on the right of `b`, the two unitor/associator cells: `bcpR7`'s first three cells on `cr ⊗ U`. -/
noncomputable def Bcr3 : ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ⟶ (𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assocInv A (d.dual ⊗ A) d.dual :=
  𝟙 _ ⊗≫ (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ⊗≫ ((middleTwoUnitorRev A d.dual).hom ▷ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ⊗≫ ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ (assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv) ⊗≫ 𝟙 _

theorem bcpR7_eq : bcpR7 d P = 𝟙 _ ⊗≫ (Bcr3 d ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual))) ⊗≫ ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual)).inv ▷ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)))) ⊗≫ ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ◁ (pentRevShift A d.dual A d.dual).hom))) ⊗≫ ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((tensorLeftComp A ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (assocNat (𝟙 d.dual) P (𝟙 d.dual))) ≪≫ (tensorLeftComp A (assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm).hom ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual)))) ⊗≫ ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual)) ⊗≫ 𝟙 _ := by
  simp only [bcpR7, Bcr3, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `P ⊗ U` passes `f ⊗ U` and the block: `PST2` without the final split. -/
noncomputable def PST3 : ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ⟶ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) :=
  𝟙 _ ⊗≫ (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual).hom ⊗≫ (tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual)) ⊗≫
    (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual).inv ⊗≫ 𝟙 _

theorem PST2_eq : PST2 d P = 𝟙 _ ⊗≫ PST3 d P ⊗≫ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ⊗≫ 𝟙 _ := by
  simp only [PST2, PST3, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The block past `U ⊗ a` and the merge of the three factors: `bcpR7`'s last two cells. -/
noncomputable def B67 : (𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ⟶ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) :=
  𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ (tensorLeftComp A ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (assocNat (𝟙 d.dual) P (𝟙 d.dual))) ≪≫ (tensorLeftComp A (assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm).hom)) ⊗≫ ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ⊗≫ 𝟙 _

theorem openTpW_hom : (tensorRightIso₁₁ (pentRTStarW d) d.dual ≪≫ upperTriangleOpen d d.dual).hom =
    (trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ⊗≫ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ⊗≫
      ((tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫
      ((middleTwoUnitorRev A d.dual).hom ▷ (((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual))) ⊗≫
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual))) ⊗≫
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ (annihilationOpen A d.dual d.coevDual).hom)) ⊗≫
      ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗≫ 𝟙 _ := by
  rw [← openTp_eq]; exact openTp_hom d

set_option maxHeartbeats 1600000 in
theorem ΘR'_eq : ΘR' d P = ΘR d P := by
  unfold ΘR' ΘR
  rw [bcpR7_eq, PST2_eq, openTpW_hom]
  trans (𝟙 _ ⊗≫ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ◁ (PST3 d P ▷ d.coevDual)) ⊗≫
    ((((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ◁ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ▷ d.coevDual)) ≫ (Bcr3 d ▷ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ≫ d.coevDual))) ⊗≫ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual)).inv ▷ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ◁ (pentRevShift A d.dual A d.dual).hom))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    ((B67 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ K1617 d))) ⊗≫ 𝟙 _)
  · simp only [B67, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [← exch_left_first (Bcr3 d) ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ▷ d.coevDual), exch_left_first (B67 d P) (assocInv A d.dual (A ⊗ d.dual) ◁ K1617 d)]
  trans (𝟙 _ ⊗≫ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual) ◁ (PST3 d P ▷ d.coevDual)) ≫ (Bcr3 d ▷ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ≫ d.coevDual))) ⊗≫
    (((𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual))) ◁ ((((assocInv A (d.dual ⊗ A) d.dual ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual)) ◁ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv ▷ d.coevDual)) ≫ ((assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual)).inv ▷ (((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) ≫ d.coevDual))))) ⊗≫ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ◁ (pentRevShift A d.dual A d.dual).hom))) ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    (((𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ K1617 d)) ⊗≫ (B67 d P ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)) ⊗≫ 𝟙 _)
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [← exch_left_first (Bcr3 d) (PST3 d P ▷ d.coevDual), ← exch_left_first (assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual)).inv ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv ▷ d.coevDual)]
  trans (𝟙 _ ⊗≫ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (Bcr3 d ▷ ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual)) ≫ d.coevDual)) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ (annihilationPassL A d.dual d.coevDual P ▷ d.coevDual))) ⊗≫
    ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)) ⊗≫ 𝟙 _)
  · simp only [annihilationPassL, annihilationOpen, PST3, K1617, B67, kR16_eq, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [annihilationOpen_natural]
  simp only [annihilationPassR]
  trans (𝟙 _ ⊗≫ ((trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ (Bcr3 d ▷ ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual)) ≫ d.coevDual)) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ (((annihilationOpen A d.dual d.coevDual).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual))) ⊗≫
    (((((𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ d.coevDual)) ≫ ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ d.coevDual)))) ⊗≫ 𝟙 _)
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [← exch_left_first (tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ d.coevDual)]
  simp only [Bcr3, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The front equality**: `LF = RF`. -/
theorem front : LF d N P = RF d N P := by
  rw [LF_eq, stageB, stageC, stageD, ΘD_bp, ΘR'_eq]
  trans ((d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (α_ _ _ _).hom ≫ ((𝟙 d.dual ⊗ₘ N) ◁ (braid d.dual A ◁ ΘR d P)) ≫ (α_ _ _ _).inv ≫
      ((braidNat (𝟙 d.dual) N).hom ▷ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)))) ⊗≫ 𝟙 _)
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [cross_sandwich]
  simp only [RF, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

theorem openingCoreR_eq' : coreLW d N P = coreR d N P := by
  rw [LF_assemble, coreR_eq, front]


/-- **The core of the right opening bridge** (`openingCoreR_eq`): the two routes through the core agree. -/
theorem openingCoreR_eq_glue : coreL d N P = coreR d N P := by
  rw [coreL_eq_W]; exact openingCoreR_eq' d N P


end TwoDualizableData

end Cattrace
