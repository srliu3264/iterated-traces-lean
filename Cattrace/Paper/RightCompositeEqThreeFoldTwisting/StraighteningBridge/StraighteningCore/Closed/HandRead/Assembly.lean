import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.E

/-!
# Part H' (assembly, `lem_right_composite_closed_core`): the hand program as the composite of its rows

The hand side of the right closed core, `rcrHand ≫ (pentREshT).hom ≫ (gamma2SlotROpen d.TStar).hom` (RIGHT_HAND.md §1-§3: `rcrStr0 = rcrTail (𝟙 X) Pi'`
with its nine `⊗≫`-glued blocks, `lcrLambdaTail`, `pentREshT`, the two cells of `gamma2SlotROpen`), is the composite of the 57 hand rows of
`HandRead.A`-`HandRead.E` (the same library cells whiskered into the right-nested hand words by exact splices), up to the re-bracketing of the
start word (`hsRAssemblyStart`, a coherence isomorphism) — the end word `hsREHand8` is `gamma2SlotRS2Word0 d M N P d.TStar` literally. The right
emitter run (the designer's `gen_core_mn.py` mirrored) proves `hsR_assembly`, as the left emitter proves its analogue.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The start of the hand program: G1's frame `openFrameR (𝟙 X)` (`openW0R ⊙ ((U_X ⊗ C*_2) ⊙ R_X) ⊙ 𝟙 X ⊙ Pi'`, with `cyclicShiftMirror` a
composite) re-bracketed into the right-nested hand word `hsRAHand0` (the same fourteen factors): a coherence isomorphism. -/
noncomputable def hsRAssemblyStart (d : TwoDualizableData A) (M N P : A ⟶ A) : openFrameR d M N P (𝟙 (A ⊗ d.dual)) ≅ hsRAHand0 d M N P :=
  Iso.refl _ ≪⊗≫ Iso.refl _

set_option linter.unusedSimpArgs false

/-! ### The hand rows blockwise: each block of hand rows is the corresponding cell of `rcrTail`, `lcrLambdaTail`, `pentREshT`, `gamma2SlotROpen`
between the hand words, up to coherence (`⊗≫`). The library cells with the datum as an argument are wrapped with their types in the atoms of `d`
(`rasm_s1`, `rasm_sigma`, `rasm_kappa`, `rasm_beta`), and each hand row is re-elaborated in the atoms of `d` by `rfl`, so that the `Iso.hom`
simp lemmas fire; `bicategory` then proves each block (the atoms of both sides agree up to `rfl`). -/

/-- `s1Mirror` at the upper datum of `d`, typed in the atoms of `d` (the hand words' atoms), so that the coherence glue `⊗≫` against
the hand words can be synthesized; definitionally the library cell. -/
noncomputable def rasm_s1 (d : TwoDualizableData A) :
    runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≅ runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ braid (d.dual ⊗ A) (d.dual ⊗ A) :=
  ShadowDatum.s1Mirror d.upperShadowDatum d.upperShadowDatum

/-- `rcrSigmaPre` at the upper datum of `d`, typed in the atoms of `d`; definitionally the library cell. -/
noncomputable def rasm_sigma (d : TwoDualizableData A) (N P : A ⟶ A) :
    runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≅
      (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ≫
        braid (A ⊗ d.dual) (A ⊗ d.dual) :=
  ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P

/-- `rcrKappaPre` at the upper datum of `d`, typed in the atoms of `d`; definitionally the library cell. -/
noncomputable def rasm_kappa (d : TwoDualizableData A) (P N : A ⟶ A) :
    d.evDual ≫ (𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))) ≫ braid d.dual A ≅
      (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ≫
        (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) :=
  ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N

/-- `rcrBetaPre` at the upper datum of `d`, typed in the atoms of `d`; definitionally the library cell. -/
noncomputable def rasm_beta (d : TwoDualizableData A) (f : A ⟶ A) :
    d.evDual ≫ ((𝟙 d.dual ⊗ₘ f) ≫ braid d.dual A) ≅ d.evDual ≫ (braid d.dual A ≫ (f ⊗ₘ 𝟙 d.dual)) :=
  ShadowDatum.rcrBetaPre d.upperShadowDatum f


/-- Row 0a (`(runitNat (𝟙 X))⁻¹`) is block 0a of `rcrTail` (the frame conversion `R_{(Z)}⁻¹` at `Z = 𝟙 X`), between the hand words up to coherence. -/
theorem rasm_0a (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep1 d M N P).hom =
      𝟙 (hsRAHand0 d M N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ◁ ((runitNat (𝟙 (A ⊗ d.dual))).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫ 𝟙 (hsRAHand1 d M N P) := by
  have eA1 : hsRAHandStep1 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitNat (𝟙 (A ⊗ d.dual))).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))) := rfl
  simp only [eA1,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row 0b (`unitBlockMerge (𝟙 X) C*_2`) is block 0b of `rcrTail` (the slot into the tensor with `C*_2`), up to coherence. -/
theorem rasm_0b (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep2 d M N P).hom =
      𝟙 (hsRAHand1 d M N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((unitBlockMerge (𝟙 (A ⊗ d.dual)) d.coevDual).hom ▷ (runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫ 𝟙 (hsRAHand2 d M N P) := by
  have eA2 : hsRAHandStep2 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (unitBlockMerge (𝟙 (A ⊗ d.dual)) d.coevDual) _))))))))) := rfl
  simp only [eA2,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows s1a, s1b are `s1Mirror` (`rasm_s1`) whiskered as in `rcrSigmaPre`, up to coherence. -/
theorem rasm_A1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep3 d M N P).hom ≫ (hsRAHandStep4 d M N P).hom =
      𝟙 (hsRAHand2 d M N P) ⊗≫ ((whiskerRightIso (rasm_s1 d) (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual)).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRAHand4 d M N P) := by
  have es1 : rasm_s1 d = whiskerRightIso braidUnitRunitInvIso.symm (d.evDual ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (unitObj B)) (braidNat d.evDual d.evDual).symm := rfl
  have eA3 : hsRAHandStep3 d M N P = (whiskerRightIso ((braidUnitRunitInvIso (B := B)).symm) _ ≪≫ ((α_ _ _ _).symm).symm) := rfl
  have eA4 : hsRAHandStep4 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat d.evDual d.evDual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  simp only [eA3, eA4, es1,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row s2 is `s2Mirror = (braidNat (U ⊗ P) (U ⊗ N))⁻¹` whiskered as in `rcrSigmaPre`, up to coherence. -/
theorem rasm_A2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep5 d M N P).hom =
      𝟙 (hsRAHand4 d M N P) ⊗≫ ((whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (whiskerRightIso (braidNat (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm (cyclicShiftMirror A d.dual A d.dual)))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRAHand5 d M N P) := by
  have eA5 : hsRAHandStep5 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  simp only [eA5,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows L1-L5 (seven rows) are `cyclicShiftMirrorBraidL` whiskered as in `rcrSigmaPre`, up to coherence. -/
theorem rasm_A3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep6 d M N P).hom ≫ (hsRAHandStep7 d M N P).hom ≫ (hsRAHandStep8 d M N P).hom ≫ (hsRAHandStep9 d M N P).hom ≫ (hsRAHandStep10 d M N P).hom ≫ (hsRAHandStep11 d M N P).hom ≫ (hsRAHandStep12 d M N P).hom =
      𝟙 (hsRAHand5 d M N P) ⊗≫ ((whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (whiskerLeftIso ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) (cyclicShiftMirrorBraidL A d.dual A d.dual)))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRAHand12 d M N P) := by
  have eA6 : hsRAHandStep6 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (varSrcFirst (assocCounit (d.dual ⊗ A) d.dual A) (hexR (d.dual ⊗ A) d.dual A)) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))) := rfl
  have eA7 : hsRAHandStep7 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (varSrcFirst (assocCounit d.dual A (d.dual ⊗ A)) (hexR d.dual A (d.dual ⊗ A))) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))) := rfl
  have eA8 : hsRAHandStep8 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((hexS d.dual (d.dual ⊗ A) A).symm) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))) := rfl
  have eA9 : hsRAHandStep9 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((assocUnit d.dual (d.dual ⊗ A) A).symm) _ ≪≫ λ_ _)))))) := rfl
  have eA10 : hsRAHandStep10 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (assocCounit A d.dual (d.dual ⊗ A)) _ ≪≫ λ_ _))))))) := rfl
  have eA11 : hsRAHandStep11 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat (braid d.dual (d.dual ⊗ A)) (𝟙 A)).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))) := rfl
  have eA12 : hsRAHandStep12 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightEquivCounit (syllepsis (d.dual ⊗ A) d.dual) A) _ ≪≫ λ_ _))))) := rfl
  simp only [eA6, eA7, eA8, eA9, eA10, eA11, eA12, cyclicShiftMirrorBraidL,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 400000 in
/-- Rows R8⁻¹…R0⁻¹ (eleven rows) are `cyclicShiftMirrorBraidR⁻¹` whiskered as in `rcrSigmaPre`, up to coherence. -/
theorem rasm_A4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep13 d M N P).hom ≫ (hsRAHandStep14 d M N P).hom ≫ (hsRAHandStep15 d M N P).hom ≫ (hsRAHandStep16 d M N P).hom ≫ (hsRAHandStep17 d M N P).hom ≫ (hsRAHandStep18 d M N P).hom ≫ (hsRAHandStep19 d M N P).hom ≫ (hsRAHandStep20 d M N P).hom ≫ (hsRAHandStep21 d M N P).hom ≫ (hsRAHandStep22 d M N P).hom ≫ (hsRAHandStep23 d M N P).hom =
      𝟙 (hsRAHand12 d M N P) ⊗≫ ((whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (whiskerLeftIso ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) (cyclicShiftMirrorBraidR A d.dual A d.dual).symm))).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRAHand23 d M N P) := by
  have eA13 : hsRAHandStep13 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat (assoc d.dual A d.dual) (𝟙 A)).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))) := rfl
  have eA14 : hsRAHandStep14 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((whiskerRightEquivCounit (syllepsis d.dual (A ⊗ d.dual)) A).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))) := rfl
  have eA15 : hsRAHandStep15 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (braid (A ⊗ d.dual) d.dual) (𝟙 A)) _ ≪≫ ((α_ _ _ _).symm).symm))))))) := rfl
  have eA16 : hsRAHandStep16 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((assocCounit A (A ⊗ d.dual) d.dual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))) := rfl
  have eA17 : hsRAHandStep17 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso (assocUnit (A ⊗ d.dual) d.dual A) _ ≪≫ ((α_ _ _ _).symm).symm))))))) := rfl
  have eA18 : hsRAHandStep18 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (hexS (A ⊗ d.dual) d.dual A) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))) := rfl
  have eA19 : hsRAHandStep19 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((cyclicShiftMirrorHexR4 A d.dual A d.dual).symm) _))))))))) := rfl
  have eA20 : hsRAHandStep20 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((cyclicShiftMirrorPentR3 A d.dual A d.dual).symm) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))) := rfl
  have eA21 : hsRAHandStep21 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((varSrcFirst (assocCounit d.dual (A ⊗ d.dual) A) (hexR d.dual (A ⊗ d.dual) A)).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))) := rfl
  have eA22 : hsRAHandStep22 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 d.dual) (assocInv A d.dual A)) _ ≪≫ ((α_ _ _ _).symm).symm))))) := rfl
  have eA23 : hsRAHandStep23 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (cyclicShiftMirrorPentR0 A d.dual A d.dual) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))) := rfl
  simp only [eA13, eA14, eA15, eA16, eA17, eA18, eA19, eA20, eA21, eA22, eA23, cyclicShiftMirrorBraidR,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Block A' (rows s1a-R0⁻¹, 21 rows) is `rcrSigmaPre dU dU N P` (`rasm_sigma`) whiskered as in `rcrTail`, up to coherence: from `rasm_A1`-`rasm_A4` and the definition of `rcrSigmaPre` (`σ° = s1° ; s2° ; Θ^m_L ; (Θ^m_R)⁻¹`). -/
theorem rasm_A (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep3 d M N P).hom ≫ (hsRAHandStep4 d M N P).hom ≫ (hsRAHandStep5 d M N P).hom ≫ (hsRAHandStep6 d M N P).hom ≫ (hsRAHandStep7 d M N P).hom ≫ (hsRAHandStep8 d M N P).hom ≫ (hsRAHandStep9 d M N P).hom ≫ (hsRAHandStep10 d M N P).hom ≫ (hsRAHandStep11 d M N P).hom ≫ (hsRAHandStep12 d M N P).hom ≫ (hsRAHandStep13 d M N P).hom ≫ (hsRAHandStep14 d M N P).hom ≫ (hsRAHandStep15 d M N P).hom ≫ (hsRAHandStep16 d M N P).hom ≫ (hsRAHandStep17 d M N P).hom ≫ (hsRAHandStep18 d M N P).hom ≫ (hsRAHandStep19 d M N P).hom ≫ (hsRAHandStep20 d M N P).hom ≫ (hsRAHandStep21 d M N P).hom ≫ (hsRAHandStep22 d M N P).hom ≫ (hsRAHandStep23 d M N P).hom =
      𝟙 (hsRAHand2 d M N P) ⊗≫ ((rasm_sigma d N P).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRAHand23 d M N P) := by
  have esig : rasm_sigma d N P = Iso.refl _ ≪⊗≫ whiskerRightIso (rasm_s1 d) (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (whiskerRightIso (braidNat (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm (cyclicShiftMirror A d.dual A d.dual))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (whiskerLeftIso ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) (cyclicShiftMirrorBraid A d.dual A d.dual))) ≪⊗≫ Iso.refl _ := rfl
  rw [reassoc_of% rasm_A1, reassoc_of% rasm_A2, reassoc_of% rasm_A3, rasm_A4]
  simp only [esig, cyclicShiftMirrorBraid,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row B1' (`(braidNat C*_2 (𝟙 X))⁻¹`) is block B1' of `rcrTail`, up to coherence. -/
theorem rasm_B1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep1 d M N P).hom =
      𝟙 (hsRBHand0 d M N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((braidNat d.coevDual (𝟙 (A ⊗ d.dual))).inv ▷ (runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫ 𝟙 (hsRBHand1 d M N P) := by
  have eB1 : hsRBHandStep1 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat d.coevDual (𝟙 (A ⊗ d.dual))).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))))))) := rfl
  simp only [eB1,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row B2' (`braidUnitUIso X`) is block B2' of `rcrTail`, up to coherence. -/
theorem rasm_B2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep2 d M N P).hom =
      𝟙 (hsRBHand1 d M N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((braidUnitUIso (A ⊗ d.dual)).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫ 𝟙 (hsRBHand2 d M N P) := by
  have eB2 : hsRBHandStep2 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidUnitUIso (A ⊗ d.dual)) _)))))))))) := rfl
  simp only [eB2,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row B3' (`(blockUnitMerge C*_2 (𝟙 X))⁻¹`, `(k19°)⁻¹`) is block B3' of `rcrTail`, up to coherence. -/
theorem rasm_B3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep3 d M N P).hom =
      𝟙 (hsRBHand2 d M N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((blockUnitMerge d.coevDual (𝟙 (A ⊗ d.dual))).inv ▷ (lunit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫ 𝟙 (hsRBHand3 d M N P) := by
  have eB3 : hsRBHandStep3 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge d.coevDual (𝟙 (A ⊗ d.dual))).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))))))) := rfl
  simp only [eB3,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row B4' (`lunitNat (𝟙 X)`, `(k18°)⁻¹`) is block B4' of `rcrTail`, up to coherence. -/
theorem rasm_B4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep4 d M N P).hom =
      𝟙 (hsRBHand3 d M N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((lunitNat (𝟙 (A ⊗ d.dual))).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫ 𝟙 (hsRBHand4 d M N P) := by
  have eB4 : hsRBHandStep4 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (lunitNat (𝟙 (A ⊗ d.dual))) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))) := rfl
  simp only [eB4,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows k17⁻¹…k1⁻¹ (block C') are `(rcrKappaPre dU dU P N)⁻¹` (`rasm_kappa`) whiskered as in `rcrTail`, up to coherence: the seventeen cells of `κ°` in order. -/
theorem rasm_C (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep1 d M N P).hom ≫ (hsRCHandStep2 d M N P).hom ≫ (hsRCHandStep3 d M N P).hom ≫ (hsRCHandStep4 d M N P).hom ≫ (hsRCHandStep5 d M N P).hom ≫ (hsRCHandStep6 d M N P).hom ≫ (hsRCHandStep7 d M N P).hom ≫ (hsRCHandStep8 d M N P).hom ≫ (hsRCHandStep9 d M N P).hom ≫ (hsRCHandStep10 d M N P).hom ≫ (hsRCHandStep11 d M N P).hom ≫ (hsRCHandStep12 d M N P).hom ≫ (hsRCHandStep13 d M N P).hom ≫ (hsRCHandStep14 d M N P).hom ≫ (hsRCHandStep15 d M N P).hom ≫ (hsRCHandStep16 d M N P).hom ≫ (hsRCHandStep17 d M N P).hom =
      𝟙 (hsRCHand0 d M N P) ⊗≫ ((rasm_kappa d P N).inv ▷ (𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRCHand17 d M N P) := by
  have eC1 : hsRCHandStep1 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((leftTwoUnitorAssocInv A d.dual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))) := rfl
  have eC2 : hsRCHandStep2 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK16 d) _ ≪≫ ((α_ _ _ _).symm).symm))))))))) := rfl
  have eC3 : hsRCHandStep3 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((pentagonInvPairMirror A d.dual A d.dual).symm) _)))))) := rfl
  have eC4 : hsRCHandStep4 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK14 d) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))) := rfl
  have eC5 : hsRCHandStep5 d M N P = whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  have eC6 : hsRCHandStep6 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK12 d N) _ ≪≫ ((α_ _ _ _).symm).symm)))) := rfl
  have eC7 : hsRCHandStep7 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK11 d N) _ ≪≫ ((α_ _ _ _).symm).symm))))) := rfl
  have eC8 : hsRCHandStep8 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK10 d N) _ ≪≫ ((α_ _ _ _).symm).symm)))))) := rfl
  have eC9 : hsRCHandStep9 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK9 d N) _ ≪≫ ((α_ _ _ _).symm).symm))))))) := rfl
  have eC10 : hsRCHandStep10 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK8 d P) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  have eC11 : hsRCHandStep11 d M N P = whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge d.evDual d.evDual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have eC12 : hsRCHandStep12 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK6 d) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  have eC13 : hsRCHandStep13 d M N P = ((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK5 d) _ ≪≫ ((α_ _ _ _).symm).symm) := rfl
  have eC14 : hsRCHandStep14 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitInvTensor d.dual A).symm) _)) := rfl
  have eC15 : hsRCHandStep15 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK3 d P) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  have eC16 : hsRCHandStep16 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK2 d P) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have eC17 : hsRCHandStep17 d M N P = whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK1 d P N) _)) := rfl
  simp only [eC1, eC2, eC3, eC4, eC5, eC6, eC7, eC8, eC9, eC10, eC11, eC12, eC13, eC14, eC15, eC16, eC17, rasm_kappa, ShadowDatum.rcrKappaPre,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row D (`β`, `braidNat (𝟙 A*) (P ⊙ T' ⊙ N)`) is block D' of `rcrTail` (`rcrBetaPre`, `rasm_beta`), up to coherence. -/
theorem rasm_D1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDHandStep1 d M N P).hom =
      𝟙 (hsRDHand0 d M N P) ⊗≫ ((rasm_beta d (P ≫ (d.upperShadowDatum.T ≫ N))).hom ▷ (𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (hsRDHand1 d M N P) := by
  have eb : rasm_beta d (P ≫ (d.upperShadowDatum.T ≫ N)) = whiskerLeftIso d.evDual (braidNat (𝟙 d.dual) (P ≫ (d.upperShadowDatum.T ≫ N))) := rfl
  have eD1 : hsRDHandStep1 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 d.dual) (P ≫ (d.upperShadowDatum.T ≫ N))) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  simp only [eD1, eb,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows G2-G5 are `lcrLambdaTail` ([G2]-[G6] of `λ_esh` at `(P ⊙ T' ⊙ N, M)`), read to the esh word (`eqToIso esh_obj`, which is `𝟙` by `rfl`), up to coherence. -/
theorem rasm_G (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDHandStep2 d M N P).hom ≫ (hsRDHandStep3 d M N P).hom ≫ (hsRDHandStep4 d M N P).hom ≫ (hsRDHandStep5 d M N P).hom =
      𝟙 (hsRDHand1 d M N P) ⊗≫ (lcrLambdaTail d (P ≫ (d.upperShadowDatum.T ≫ N)) M ≫ (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).hom) ⊗≫ 𝟙 (hsRDHand5 d M N P) := by
  have e1 : (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).hom = 𝟙 _ := rfl
  have eD2 : hsRDHandStep2 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _))) := rfl
  have eD3 : hsRDHandStep3 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorRightComp (P ≫ (d.upperShadowDatum.T ≫ N)) M d.dual) _))) := rfl
  have eD4 : hsRDHandStep4 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat (𝟙 d.dual) ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have eD5 : hsRDHandStep5 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (syllepsis d.dual A) _ ≪≫ λ_ _))) := rfl
  simp only [eD2, eD3, eD4, eD5, lcrLambdaTail, tensorRightMerge_eq_tensorRightComp_hom, e1,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows E2-E7 are `pentREshT` (from the esh word, `eqToIso esh_obj` being `𝟙` by `rfl`): the three `tensorLeftComp⁻¹`, `pentRTStar`, `twistTStarRemove⁻¹`, `twistTRemove⁻¹`, up to coherence. -/
theorem rasm_E (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep1 d M N P).hom ≫ (hsREHandStep2 d M N P).hom ≫ (hsREHandStep3 d M N P).hom ≫ (hsREHandStep4 d M N P).hom ≫ (hsREHandStep5 d M N P).hom ≫ (hsREHandStep6 d M N P).hom =
      𝟙 (hsREHand0 d M N P) ⊗≫ ((eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).inv ≫ (pentREshT d M N P).hom) ⊗≫ 𝟙 (hsREHand6 d M N P) := by
  have e1 : (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).hom = 𝟙 _ := rfl
  have e1i : (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).inv = 𝟙 _ := rfl
  have eE1 : hsREHandStep1 d M N P = whiskerLeftIso _ ((whiskerRightIso ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have eE2 : hsREHandStep2 d M N P = whiskerLeftIso _ ((whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have eE3 : hsREHandStep3 d M N P = whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  have eE4 : hsREHandStep4 d M N P = whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) _))) := rfl
  have eE5 : hsREHandStep5 d M N P = whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((ρ_ (𝟙 d.dual ⊗ₘ d.TStar)).symm ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (twistTStarRemove d).symm) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
  have eE6 : hsREHandStep6 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((twistTRemove d).symm) _)))))) := rfl
  simp only [eE1, eE2, eE3, eE4, eE5, eE6, pentREshT, e1, e1i,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows O1, O2 are the two cells of `gamma2SlotROpen d.TStar`, up to coherence. -/
theorem rasm_O (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep7 d M N P).hom ≫ (hsREHandStep8 d M N P).hom =
      𝟙 (hsREHand6 d M N P) ⊗≫ ((gamma2SlotROpen d M N P d.TStar).hom) ⊗≫ 𝟙 (hsREHand8 d M N P) := by
  have eE7 : hsREHandStep7 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))) _ ≪≫ ((α_ _ _ _).symm).symm)))) := rfl
  have eE8 : hsREHandStep8 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))) _ ≪≫ ((α_ _ _ _).symm).symm))))))) := rfl
  simp only [eE7, eE8, gamma2SlotROpen,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


set_option maxHeartbeats 1000000 in
/-- **The hand side assembled.** Source: RIGHT_HAND.md §1 (`rcrHand = rcrStr0 ≫ lcrLambdaTail`, `rcrStr0 = rcrTail d N P (𝟙 X) Pi'`: the blocks 0a, 0b,
A' = `rcrSigmaPre` (`s1Mirror`, `s2Mirror`, `cyclicShiftMirrorBraid = cyclicShiftMirrorBraidL ≪≫ cyclicShiftMirrorBraidR.symm`), B1'-B4', C' = `(rcrKappaPre dU dU P N).inv`
(`(k17°)⁻¹ … (k1°)⁻¹`), D' = `rcrBetaPre`, then `lcrLambdaTail`'s [G2]-[G6]), §1.3 (`pentREshT`: `eqToIso esh_obj`, three `tensorLeftComp⁻¹`, `pentRTStar`, the two
insertions) and §3 (the two cells of `gamma2SlotROpen d.TStar`), all landed; the hand rows `hsRXHandStep_k` of `HandRead.A`-`HandRead.E` are these cells, in
this order, whiskered into the right-nested hand words by exact splices (`whiskerLeftIso`, `whiskerRightIso`, `α_`, `λ_`).

Proof. Unfold `rcrHand`, `rcrStr0`, `rcrTail`, `rcrSigmaPre`, `rcrKappaPre`, `rcrBetaPre`, `s1Mirror`, `cyclicShiftMirrorBraid`, `cyclicShiftMirrorBraidL/R`,
`lcrLambdaTail`, `pentREshT`, `gamma2SlotROpen` and the `⊗≫` / `≪⊗≫` glue (`bicategoricalComp`, `bicategoricalIsoComp`, the `BicategoricalCoherence.*_iso`
instances, `Iso.trans_hom`, `whiskerLeftIso_hom`, `whiskerRightIso_hom`, `eqToIso` of the `rfl` equality `esh_obj`): the right-hand side becomes a composite of the
library's 2-cells (the same cells as the hand rows, each whiskered into its position: `k_i°`, `s1°`, `s2°`, the L/R rule cells, `braidNat`, `syllepsis`,
`tensorRightComp` (`tensorRightMerge = (tensorRightComp _ _ _).hom`), `tensorLeftComp`, `pentRTStar` through `map₂Iso`, `twistTStarRemove`, `twistTRemove`,
`tlComp₁₂`) separated by coherence 2-cells of `B` (associators and unitors inserted by the glue); the left-hand side is the same composite separated by the exact
splices' associators and unitors, after `hsRAssemblyStart`. Generalize the content cells (one `generalize` per library cell, as in the proof of
`rightComposite_core_reduction`: the atoms of `dU` normalized to those of `d` by `dsimp only [upperShadowDatum_coev, upperShadowDatum_ev, upperShadowDatum_dual]`
and `change` on the generalized atoms); both sides are then composites of the same free 2-cells in the same order with coherence cells between them, and the
coherence theorem (`bicategory`) closes the goal. The right emitter run (`gen_core_mn.py` mirrored) emits this proof by the same pattern as the left's. -/
theorem hsR_assembly (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAssemblyStart d M N P).hom ≫
      (hsRAHandStep1 d M N P ≪≫
      hsRAHandStep2 d M N P ≪≫
      hsRAHandStep3 d M N P ≪≫
      hsRAHandStep4 d M N P ≪≫
      hsRAHandStep5 d M N P ≪≫
      hsRAHandStep6 d M N P ≪≫
      hsRAHandStep7 d M N P ≪≫
      hsRAHandStep8 d M N P ≪≫
      hsRAHandStep9 d M N P ≪≫
      hsRAHandStep10 d M N P ≪≫
      hsRAHandStep11 d M N P ≪≫
      hsRAHandStep12 d M N P ≪≫
      hsRAHandStep13 d M N P ≪≫
      hsRAHandStep14 d M N P ≪≫
      hsRAHandStep15 d M N P ≪≫
      hsRAHandStep16 d M N P ≪≫
      hsRAHandStep17 d M N P ≪≫
      hsRAHandStep18 d M N P ≪≫
      hsRAHandStep19 d M N P ≪≫
      hsRAHandStep20 d M N P ≪≫
      hsRAHandStep21 d M N P ≪≫
      hsRAHandStep22 d M N P ≪≫
      hsRAHandStep23 d M N P ≪≫
      hsRBHandStep1 d M N P ≪≫
      hsRBHandStep2 d M N P ≪≫
      hsRBHandStep3 d M N P ≪≫
      hsRBHandStep4 d M N P ≪≫
      hsRCHandStep1 d M N P ≪≫
      hsRCHandStep2 d M N P ≪≫
      hsRCHandStep3 d M N P ≪≫
      hsRCHandStep4 d M N P ≪≫
      hsRCHandStep5 d M N P ≪≫
      hsRCHandStep6 d M N P ≪≫
      hsRCHandStep7 d M N P ≪≫
      hsRCHandStep8 d M N P ≪≫
      hsRCHandStep9 d M N P ≪≫
      hsRCHandStep10 d M N P ≪≫
      hsRCHandStep11 d M N P ≪≫
      hsRCHandStep12 d M N P ≪≫
      hsRCHandStep13 d M N P ≪≫
      hsRCHandStep14 d M N P ≪≫
      hsRCHandStep15 d M N P ≪≫
      hsRCHandStep16 d M N P ≪≫
      hsRCHandStep17 d M N P ≪≫
      hsRDHandStep1 d M N P ≪≫
      hsRDHandStep2 d M N P ≪≫
      hsRDHandStep3 d M N P ≪≫
      hsRDHandStep4 d M N P ≪≫
      hsRDHandStep5 d M N P ≪≫
      hsREHandStep1 d M N P ≪≫
      hsREHandStep2 d M N P ≪≫
      hsREHandStep3 d M N P ≪≫
      hsREHandStep4 d M N P ≪≫
      hsREHandStep5 d M N P ≪≫
      hsREHandStep6 d M N P ≪≫
      hsREHandStep7 d M N P ≪≫
      hsREHandStep8 d M N P).hom =
      rcrHand d M N P ≫ (pentREshT d M N P).hom ≫ (gamma2SlotROpen d M N P d.TStar).hom := by
  have e1 : (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).hom = 𝟙 _ := rfl
  have e1i : (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).inv = 𝟙 _ := rfl
  have estr : rcrStr0 d M N P = 𝟙 ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ◁ ((runitNat (𝟙 (A ⊗ d.dual))).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((unitBlockMerge (𝟙 (A ⊗ d.dual)) d.coevDual).hom ▷ (runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    ((rasm_sigma d N P).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((braidNat d.coevDual (𝟙 (A ⊗ d.dual))).inv ▷ (runit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((braidUnitUIso (A ⊗ d.dual)).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((blockUnitMerge d.coevDual (𝟙 (A ⊗ d.dual))).inv ▷ (lunit (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ cyclicShiftMirror A d.dual A d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((lunitNat (𝟙 (A ⊗ d.dual))).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
    ((rasm_kappa d P N).inv ▷ (𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
    ((rasm_beta d (P ≫ (d.upperShadowDatum.T ≫ N))).hom ▷ (𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
    𝟙 (d.evDual ≫ braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) := rfl
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% rasm_0a, reassoc_of% rasm_0b, reassoc_of% rasm_A, reassoc_of% rasm_B1, reassoc_of% rasm_B2,
    reassoc_of% rasm_B3, reassoc_of% rasm_B4, reassoc_of% rasm_C, reassoc_of% rasm_D1, reassoc_of% rasm_G,
    reassoc_of% rasm_E, rasm_O]
  simp only [hsRAssemblyStart, rcrHand, estr, bicategoricalComp,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, e1, e1i]
  bicategory

end

end TwoDualizableData

end Cattrace
