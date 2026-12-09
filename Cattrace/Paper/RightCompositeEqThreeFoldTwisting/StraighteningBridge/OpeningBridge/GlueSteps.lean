import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.GlueGeneric
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.CoreDefs
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.KappaD
import Cattrace.Bicategory.Monoidal.SinkRegionOpening

/-!
# `lem_right_composite_opening_core`, part `OpeningBridge.GlueSteps`: `coreL` in blocks, steps 1-3 (G1, stage 3)

`coreL` written on the word (`coreLW`, `coreL_eq_W : coreL = coreLW` by `rfl`), its cells as explicit chains
(`kappaHeadRW_hom`, `kTailB_hom`, `connRCore_hom`, `sTail7_hom`) and as opaque blocks (`Ka`, `Kb`, `Kb0`, `Sa`, `Sb`, `Eta`, `Theta`, …),
and the first three steps of the glue:

* `step1`: the block k14°-k20° ; `u'` ; s1 exchanged past s2-s6;
* `step2`: the N-region (`glue2_eq`, `creationOpen`, the cancellations `glueN_cancel`): `Ka ⊗≫ (Eta ▷ _) = KaN`;
* `step3`: the sinks k18°-k20° and `u'` exchanged to the end and replaced by the generator's `sinkR` (`sink_eq`);

then the word-typed copies and rfl bridges for step 4 (`openT1`, `kR1W`, `kR1_eq`, `splitW`, `pentRTStarW`, `castR_eq`), the braid
decomposition `cast_eq`/`castK1` (`braidNat_id_comp`), the P-crossing `claimA` (`braidNat_natural` at `sinkBottomPast C* P⁻¹` with
`braidNat_id_comp`, `glue3a_eq`, k14°), the decomposition `c1c3_eq` of `β_{T'}⁻¹` with the opening of `U ⊗ T'` (`braidNat_id_conj`,
`tensorLeftComp_assoc`), and `openTp_hom` (`openTp` as the braid decomposition's tensorators, `middleTwoUnitorRev`, the naturality
of `a•` at `E*`, `annihilationOpen`; `tensorRightComp_five_left`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The tail k14°-k20° of `κ'` (the subterm of `kappaHeadRD`'s body from k14° on), typed on the word. -/
def kTailB : runitInv (unitObj B) ≫ ((d.evDual ⊗ₘ d.evDual) ≫ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A) ≫ d.coevDual)))) ≅ runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B) :=
      -- k14°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerRightIso (kR14 d) d.coevDual)))) ≪⊗≫
    -- k15°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerRightIso (pentagonInvPairMirror A d.dual A d.dual)
              (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))))) ≪⊗≫
    -- k16°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerRightIso (kR16 d)
                    ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerLeftIso (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv A d.dual) d.coevDual))))))))) ≪⊗≫
    -- k18°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerLeftIso (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) (kR18 d))))))))) ≪⊗≫
    -- k19°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerRightIso (blockUnitMerge d.coevDual d.coevDual) (lunit (unitObj B)))))))))) ≪⊗≫
    -- k20°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerLeftIso (d.coevDual ⊗ₘ d.coevDual) unitorsAgreeIso)))))))) ≪⊗≫
    Iso.refl _

/-- `κ'` typed on the word (the same cells as `kappaHeadRD`, the source written as the word `⟨⟨N ⊙ T' ⊙ P⟩⟩` unfolds to, the tail
k14°-k20° as `kTailB`), so that the unfolding below is type-correct syntactically. -/
def kappaHeadRW : d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≅ runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B) :=
  (transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).symm ≪≫
    (Iso.refl (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (N ≫ (d.upperShadowDatum.T ≫ P))) ≫ (braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k1°
    whiskerLeftIso d.evDual (whiskerRightIso (kR1 d N P) (braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k2°
    whiskerLeftIso d.evDual (whiskerRightIso (kR2 d N)
      ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
        (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫
        braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k3°
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ runitInv A) (whiskerRightIso (kR3 d N)
      ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k4°
    whiskerLeftIso d.evDual (whiskerRightIso (runitInvTensor d.dual A)
      ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k5°
    whiskerRightIso (kR5 d)
      (assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫
        (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
        (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫
        braid d.dual A ≫ d.coevDual) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (kR6 d)
        ((𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
          (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫
          braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k7°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge d.evDual d.evDual)
      (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k8°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerRightIso (kR8 d N)
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
          (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k9°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual A)
            (whiskerLeftIso (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A))
              (whiskerRightIso (kR9 d P) (braid d.dual A ≫ d.coevDual))))))) ≪⊗≫
    -- k10°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual A)
            (whiskerRightIso (kR10 d P)
              ((𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))))) ≪⊗≫
    -- k11°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerRightIso (kR11 d P)
            ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫
              braid d.dual A ≫ d.coevDual))))) ≪⊗≫
    -- k12°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerRightIso (kR12 d P)
          ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
            (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))) ≪⊗≫
    -- k13°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerRightIso (blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P))
        (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
          (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ≪⊗≫
    kTailB d N P)

/-- The tail s7-s14 of `conn'` (the subterm of `connRCore`'s body from s7 on). -/
def sTail7 : (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≅ connCoreTgt d N P :=
  whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) (whiskerRightIso (blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)) (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A)) (whiskerRightIso (blockInterchange (braid d.dual A) d.evDual) ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ N)) (whiskerRightIso ((runitInvNaturality (braid d.dual A)).symm) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual) (whiskerRightIso (braidNat (𝟙 d.dual) N) (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) (whiskerRightIso (whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ runitInv (A ⊗ d.dual)) (whiskerRightIso (whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual)) (whiskerRightIso ((runitInvTensor A d.dual).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (whiskerLeftIso (𝟙 A ⊗ₘ runitInv d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ (tensorLeftComp A (runitInv d.dual) ((𝟙 d.dual ⊗ₘ d.evDual) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerRightIso (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A d.dual)) ≪⊗≫ whiskerLeftIso (runitInv d.dual) (whiskerRightIso (braidNat (𝟙 d.dual) d.evDual) ((((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ (((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ≪⊗≫ whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assocNat (𝟙 d.dual) P (𝟙 d.dual)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm)) (assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  Iso.refl _

/-- `connRCore` is its head s1-s6 followed by `sTail7`, definitionally. -/
theorem connRCore_eq : connRCore d N P = Iso.refl _ ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (whiskerRightIso (hexR d.dual A (d.dual ⊗ A)) ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual)) (whiskerRightIso ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).symm) ((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso ((blockUnitMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual) ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerRightIso ((runitInvNaturality d.evDual).symm) (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ≪⊗≫
  whiskerLeftIso (d.evDual) (whiskerRightIso ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).symm) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫ sTail7 d N P := rfl

/-- `coreL` typed on the word: the same cells, the source written as the word. -/
noncomputable def coreLW : (d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ d.coev ⟶ coreTgt d N P :=
  ((kappaHeadRW d N P).hom ▷ d.coev) ⊗≫
    (openW0R d N P ◁ (slotAssemblyR d.coevDual d.coevDual d.coev).hom) ⊗≫
    ((connRCore d N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev))) ⊗≫
    𝟙 (coreTgt d N P)

/-- `coreL` is `coreLW`, definitionally (`d.dsh_obj` is `rfl`; `kappaHeadR` is `kappaHeadRD` is `kappaHeadRW`). -/
theorem coreL_eq_W : coreL d N P = coreLW d N P := rfl

/-- `κ'` up to k13° as the explicit chain, then the tail. -/
theorem kappaHeadRW_hom : (kappaHeadRW d N P).hom =
    ((transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv) ⊗≫
    (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫
    (d.evDual ◁ ((kR2 d N).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ runitInv A) ◁ ((kR3 d N).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((runitInvTensor d.dual A).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    ((kR5 d).hom ▷ (assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((kR6 d).hom ▷ ((𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((kR8 d N).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ◁ ((kR9 d P).hom ▷ (braid d.dual A ≫ d.coevDual)))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((kR10 d P).hom ▷ ((𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR11 d P).hom ▷ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ (kTailB d N P).hom := by
  simp only [kappaHeadRW, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]

/-- The tail k14°-k20° as the explicit chain. -/
theorem kTailB_hom : (kTailB d N P).hom =
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ (d.coevDual)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((kR16 d).hom ▷ ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((leftTwoUnitorAssocInv A d.dual).hom ▷ (d.coevDual))))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((kR18 d).hom)))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge d.coevDual d.coevDual).hom ▷ (lunit (unitObj B))))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ d.coevDual) ◁ (unitorsAgreeIso.hom)))))))))) ⊗≫
    𝟙 (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)) := by
  simp only [kTailB, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]

/-- `conn'` s1-s6 as the explicit chain, then the tail. -/
theorem connRCore_hom : (connRCore d N P).hom =
    𝟙 (openW0R d N P) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).inv ▷ ((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))) ⊗≫
    ((runitInvNaturality d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ⊗≫
    (d.evDual ◁ ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).inv ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫ (sTail7 d N P).hom := by
  rw [connRCore_eq]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The tail s7-s14 as the explicit chain. -/
theorem sTail7_hom : (sTail7 d N P).hom =
    𝟙 ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (runitInv (d.dual ⊗ A) ◁ ((blockInterchange (braid d.dual A) d.evDual).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((runitInvNaturality (braid d.dual A)).inv ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))) ⊗≫
    (d.evDual ◁ ((braidNat (𝟙 d.dual) N).hom ▷ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (runitInv (A ⊗ d.dual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((runitInvTensor A d.dual).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((whiskerLeftIso (𝟙 A ⊗ₘ runitInv d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ (tensorLeftComp A (runitInv d.dual) ((𝟙 d.dual ⊗ₘ d.evDual) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerRightIso (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A d.dual)) ≪⊗≫ whiskerLeftIso (runitInv d.dual) (whiskerRightIso (braidNat (𝟙 d.dual) d.evDual) ((((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ (((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ≪⊗≫ whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assocNat (𝟙 d.dual) P (𝟙 d.dual)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm)).hom ▷ (assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    𝟙 (connCoreTgt d N P) := by
  simp only [sTail7, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### The blocks of the glue (opaque for `bicategory`, so that each regrouping sees few atoms) -/

/-- Block `Ka`: β⁻¹ and k1°-k13°, on the word `⟨⟨N ⊙ T' ⊙ P⟩⟩` (unfolded). -/
noncomputable def Ka : (d.evDual ≫ braid d.dual A ≫ ((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual :=
  ((transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv) ⊗≫
    (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫
    (d.evDual ◁ ((kR2 d N).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ runitInv A) ◁ ((kR3 d N).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((runitInvTensor d.dual A).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    ((kR5 d).hom ▷ (assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((kR6 d).hom ▷ ((𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((kR8 d N).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ◁ ((kR9 d P).hom ▷ (braid d.dual A ≫ d.coevDual)))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((kR10 d P).hom ▷ ((𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR11 d P).hom ▷ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))))

/-- Block `Kb`: k14°-k20° as whiskered in `κ'`. -/
noncomputable def Kb : runitInv (unitObj B) ≫ ((d.evDual ⊗ₘ d.evDual) ≫ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A) ≫ d.coevDual)))) ⟶ runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B) :=
  (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ (d.coevDual)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((kR16 d).hom ▷ ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((leftTwoUnitorAssocInv A d.dual).hom ▷ (d.coevDual))))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((kR18 d).hom)))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge d.coevDual d.coevDual).hom ▷ (lunit (unitObj B))))))))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ d.coevDual) ◁ (unitorsAgreeIso.hom)))))))))) ⊗≫
    𝟙 (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B))

/-- Block `Kb°`: k14°-k20° on the suffix after `R•_I ⊙ (E ⊗ E) ⊙ ((1 ⊗ N) ⊗ (1 ⊗ P))`. -/
noncomputable def Kb0 : (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ⟶ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B) :=
  𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ (d.coevDual))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((kR16 d).hom ▷ ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((leftTwoUnitorAssocInv A d.dual).hom ▷ (d.coevDual)))))))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((kR18 d).hom))))))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge d.coevDual d.coevDual).hom ▷ (lunit (unitObj B)))))))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ d.coevDual) ◁ (unitorsAgreeIso.hom))))))) ⊗≫
    𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B))

/-- Block `Sa`: s1-s6 as whiskered in `conn'`. -/
noncomputable def Sa : openW0R d N P ⟶ d.evDual ≫ (((𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) :=
  𝟙 (openW0R d N P) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).inv ▷ ((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))) ⊗≫
    ((runitInvNaturality d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ⊗≫
    (d.evDual ◁ ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).inv ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))

/-- Block `Sb`: s7-s14 as whiskered in `conn'`. -/
noncomputable def Sb : (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ⟶ connCoreTgt d N P :=
  𝟙 ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (runitInv (d.dual ⊗ A) ◁ ((blockInterchange (braid d.dual A) d.evDual).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((runitInvNaturality (braid d.dual A)).inv ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))) ⊗≫
    (d.evDual ◁ ((braidNat (𝟙 d.dual) N).hom ▷ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (runitInv (A ⊗ d.dual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((runitInvTensor A d.dual).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((whiskerLeftIso (𝟙 A ⊗ₘ runitInv d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ (tensorLeftComp A (runitInv d.dual) ((𝟙 d.dual ⊗ₘ d.evDual) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerRightIso (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A d.dual)) ≪⊗≫ whiskerLeftIso (runitInv d.dual) (whiskerRightIso (braidNat (𝟙 d.dual) d.evDual) ((((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ (((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ≪⊗≫ whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assocNat (𝟙 d.dual) P (𝟙 d.dual)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm)).hom ▷ (assocInv A d.dual (A ⊗ d.dual)))))) ⊗≫
    𝟙 (connCoreTgt d N P)

/-- Block `η`: s2-s6 on the prefix `R•_I ⊙ (E ⊗ E) ⊙ ((1 ⊗ N) ⊗ (1 ⊗ P))` alone. -/
noncomputable def Eta : (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ⟶ d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) :=
  𝟙 (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).inv))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)))))) ⊗≫
    ((runitInvNaturality d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)))) ⊗≫
    (d.evDual ◁ ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).inv ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))))) ⊗≫
    𝟙 (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)))

theorem kappaHeadRW_hom' : (kappaHeadRW d N P).hom = Ka d N P ⊗≫ (kTailB d N P).hom := by
  rw [kappaHeadRW_hom]; simp only [Ka, bicategoricalComp, Category.assoc]
theorem kTailB_hom' : (kTailB d N P).hom = Kb d N P := kTailB_hom d N P
theorem connRCore_hom' : (connRCore d N P).hom = Sa d N P ⊗≫ (sTail7 d N P).hom := by
  rw [connRCore_hom]; simp only [Sa, bicategoricalComp, Category.assoc]
theorem sTail7_hom' : (sTail7 d N P).hom = Sb d N P := sTail7_hom d N P

/-- `Kb` is `Kb°` under the prefix. -/
theorem Kb_eq : Kb d N P = 𝟙 _ ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ Kb0 d) ⊗≫ 𝟙 _ := by
  simp only [Kb, Kb0, bicategoricalComp, Bicategory.whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Block `Θ`: k14°-k20°, `u'` and s1 on the suffix after `R•_I ⊙ (E ⊗ E) ⊙ ((1 ⊗ N) ⊗ (1 ⊗ P))` (with `C_1`). -/
noncomputable def Theta : (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ≫ d.coev ⟶ ((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A))) ≫ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ d.coevDual ≫ d.coev) :=
  (Kb0 d ▷ d.coev) ⊗≫ ((assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ (slotAssemblyR d.coevDual d.coevDual d.coev).hom) ⊗≫ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ d.coevDual ≫ d.coev))

/-- `Sa` is s1 on the suffix followed by `η` on the prefix. -/
theorem Sa_eq : Sa d N P =
    𝟙 (openW0R d N P) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)))) ⊗≫
      (Eta d N P ▷ ((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ⊗≫ 𝟙 _ := by
  simp only [Sa, Eta, bicategoricalComp, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- Step 1: the blocks k14°-k20°, `u'`, s1 (on the suffix) and s2-s6 (on the prefix) exchanged. -/
theorem step1 : coreLW d N P =
    (Ka d N P ▷ d.coev) ⊗≫ (Eta d N P ▷ ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ≫ d.coev)) ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ Theta d) ⊗≫
      (Sb d N P ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev))) ⊗≫ 𝟙 (coreTgt d N P) := by
  have h1 : coreLW d N P =
      (Ka d N P ▷ d.coev) ⊗≫ (((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ Theta d) ≫ (Eta d N P ▷ (((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A))) ≫ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ d.coevDual ≫ d.coev)))) ⊗≫
        (Sb d N P ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev))) ⊗≫ 𝟙 (coreTgt d N P) := by
    rw [coreLW, kappaHeadRW_hom', kTailB_hom', connRCore_hom', sTail7_hom', Kb_eq, Sa_eq]
    simp only [Theta, bicategoricalComp, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp,
      Category.comp_id]
    bicategory
  rw [h1, ← exch_left_first]
  simp only [bicategoricalComp, Category.assoc]
  bicategory

/-! ### Step 2: the N-region -/

/-- Block `Ka1`: β⁻¹, k1°-k8°. -/
noncomputable def Ka1 : (d.evDual ≫ braid d.dual A ≫ ((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ runitInv (unitObj B) ≫ ((d.evDual ⊗ₘ d.evDual) ≫ ((((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) :=
  ((transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv) ⊗≫
    (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫
    (d.evDual ◁ ((kR2 d N).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ runitInv A) ◁ ((kR3 d N).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((runitInvTensor d.dual A).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    ((kR5 d).hom ▷ (assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((kR6 d).hom ▷ ((𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((kR8 d N).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))))

/-- Block `Pc`: k9°-k12° on the suffix after `R•_I ⊙ (E ⊗ E) ⊙ ((1 ⊗ N) ⊗ 1)`. -/
noncomputable def Pc : (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual) ⟶ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual :=
  𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ◁ ((kR9 d P).hom ▷ (braid d.dual A ≫ d.coevDual))))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((kR10 d P).hom ▷ ((𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ ((kR11 d P).hom ▷ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫
    ((kR12 d P).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫
    𝟙 ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)

/-- Block `η₄`: s3-s6 on the prefix `R•_I ⊙ (E ⊗ E) ⊙ ((1 ⊗ N) ⊗ 1)` alone. -/
noncomputable def Eta4 : (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ⟶ d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) :=
  𝟙 (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))))) ⊗≫
    (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom))) ⊗≫
    ((runitInvNaturality d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual))) ⊗≫
    (d.evDual ◁ ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).inv ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)))) ⊗≫
    𝟙 (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual))

theorem Ka_eq : Ka d N P = Ka1 d N P ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁ Pc d P) ⊗≫ (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ 𝟙 _ := by
  simp only [Ka, Ka1, Pc, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

theorem Eta_eq : Eta d N P = (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ (blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).inv)) ⊗≫ (Eta4 d N ▷ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ⊗≫ 𝟙 _ := by
  simp only [Eta, Eta4, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The k-cells of `KappaD` are the generic cells of `CreationOpeningNatural`/`Glue 2` at the datum (definitionally). -/
theorem kR2_eq : kR2 d N = blockPassRunitInv A d.dual N := rfl
theorem kR3_eq : kR3 d N = blockPassSource A d.dual d.evDual N := rfl
theorem kR5_eq : kR5 d = runitInvNaturality d.evDual := rfl
theorem kR6_eq : kR6 d = (assocNat (𝟙 d.dual) (𝟙 A) d.evDual).symm ≪≫
    whiskerRightIso (tensorIdLeft d.dual A d.evDual) (assoc d.dual A (d.dual ⊗ A)) := rfl
theorem kR8_eq : kR8 d N = (assocNat (𝟙 d.dual) N (𝟙 (d.dual ⊗ A))).symm := rfl

/-- `Ka1` is the cast, k1° and `glue2L` (the N-region's left route) on the suffix. -/
theorem Ka1_eq : Ka1 d N P = (transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv ⊗≫ (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫ (glue2L A d.dual d.evDual N ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ 𝟙 _ := by
  simp only [Ka1, glue2L, kR2_eq, kR3_eq, kR5_eq, kR6_eq, kR8_eq, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Block `KaN`: the cast, k1°, the creation opened under `(1 ⊗ N)`, and k9°-k12°: `Ka` with the N-region resolved. -/
noncomputable def KaN : (d.evDual ≫ braid d.dual A ≫ ((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) :=
  (transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv ⊗≫ (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫ (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ Pc d P) ⊗≫ 𝟙 _

/-- `Ka1` followed by s3-s6 (on the prefix) is the cast, k1° and the creation opened under the block. -/
theorem Ka1_Eta4 : Ka1 d N P ⊗≫ (Eta4 d N ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) = (transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv ⊗≫ (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫ (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ 𝟙 ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) := by
  rw [Ka1_eq, glue2_eq]
  trans ((transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).inv ⊗≫ (d.evDual ◁ ((kR1 d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) ⊗≫ (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((creationOpen A d.dual d.evDual).hom ▷ ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ ((d.evDual ◁ ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ ((d.evDual ≫ runitInv (d.dual ⊗ A)) ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).inv ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ ((runitInvNaturality d.evDual).hom ▷ (((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).hom ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ (runitInv (unitObj B) ◁ ((blockUnitMerge d.evDual d.evDual).inv ▷ (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))) ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B))) ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ ((runitInvNaturality d.evDual).inv ▷ ((((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ (d.evDual ◁ ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).inv ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))))) ⊗≫ 𝟙 ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)))
  · simp only [glue2R, Eta4, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [glueN_cancel]
  simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Step 2 (the N-region): `Ka` followed by `η` on the prefix is `KaN`. -/
theorem step2 : Ka d N P ⊗≫ (Eta d N P ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)) = KaN d N P := by
  rw [Ka_eq, Eta_eq]
  trans (Ka1 d N P ⊗≫ ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁ Pc d P) ⊗≫
      ((runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))) ≫
        (runitInv (unitObj B) ◁ ((d.evDual ⊗ₘ d.evDual) ◁ ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).inv ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))))) ⊗≫
      (Eta4 d N ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ 𝟙 _)
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [wl2_wr_pair_same]
  trans (Ka1 d N P ⊗≫ (((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁ Pc d P) ≫ (Eta4 d N ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ 𝟙 _)
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [← exch_left_first]
  trans ((Ka1 d N P ⊗≫ (Eta4 d N ▷ (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) ◁ Pc d P) ⊗≫ 𝟙 _)
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [Ka1_Eta4]
  simp only [KaN, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### Step 3: the sinks to the end, `sink_eq` -/

/-- Block `Kb0a`: k14°-k17° on the suffix (the sinks k18°-k20° left out). -/
noncomputable def Kb0a : (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ⟶ assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual :=
  𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ ((kR14 d).hom ▷ (d.coevDual))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ ((pentagonInvPairMirror A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((kR16 d).hom ▷ ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))) ⊗≫
    (assoc d.dual A (d.dual ⊗ A) ◁ (braid d.dual (A ⊗ (d.dual ⊗ A)) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ ((leftTwoUnitorAssocInv A d.dual).hom ▷ (d.coevDual)))))))) ⊗≫
    𝟙 (assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual) ≫ d.coevDual)

/-- Block `Sb'`: s7-s14 on the word without the final `a•` (which they never touch). -/
noncomputable def Sbp : (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ⟶ d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) :=
  𝟙 (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (runitInv (d.dual ⊗ A) ◁ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ◁ ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)).hom ▷ (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (runitInv (d.dual ⊗ A) ◁ ((blockInterchange (braid d.dual A) d.evDual).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((runitInvNaturality (braid d.dual A)).inv ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) ⊗≫
    (d.evDual ◁ ((braidNat (𝟙 d.dual) N).hom ▷ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).hom ▷ ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (runitInv (A ⊗ d.dual) ◁ ((whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((runitInvTensor A d.dual).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((whiskerLeftIso (𝟙 A ⊗ₘ runitInv d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ (tensorLeftComp A (runitInv d.dual) ((𝟙 d.dual ⊗ₘ d.evDual) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerRightIso (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A d.dual)) ≪⊗≫ whiskerLeftIso (runitInv d.dual) (whiskerRightIso (braidNat (𝟙 d.dual) d.evDual) ((((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ (((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ≪⊗≫ whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assocNat (𝟙 d.dual) P (𝟙 d.dual)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm)).hom)))) ⊗≫
    𝟙 (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))))

theorem kR18_eq : kR18 d = (lunitNat d.coevDual).symm := rfl

/-- `Θ` is k14°-k17° then `sinkL` (k18°-k20° and `u'`) under the prefix `a ⊙ b ⊙ a ⊙ (1 ⊗ a)`, then s1. -/
theorem Theta_eq : Theta d =
    (Kb0a d ▷ d.coev) ⊗≫ ((assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ◁ sinkL d.coevDual d.coevDual d.coev) ⊗≫
      (((hexR d.dual A (d.dual ⊗ A)).hom ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual) ≫ d.coevDual ≫ d.coev)) ⊗≫ 𝟙 _ := by
  simp only [Theta, Kb0, Kb0a, sinkL, kR18_eq, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `Sb` is `Sb'` whiskered by the final `a•`. -/
theorem Sb_eq : Sb d N P = 𝟙 _ ⊗≫ (Sbp d N P ▷ assocInv A d.dual (A ⊗ d.dual)) ⊗≫ 𝟙 _ := by
  simp only [Sb, Sbp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Block `Ξ`: s1 (under the prefix `⟨…⟩ ⊙ …`) then `Sb'`, on the word before the final `a•`. -/
noncomputable def Xi : (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ⟶ d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) :=
  𝟙 ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫ ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((hexR d.dual A (d.dual ⊗ A)).hom ▷ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ⊗≫ Sbp d N P

/-- Step 3: the sinks exchanged to the end and replaced by the generator's (`sink_eq`). -/
theorem step3 : ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ Theta d) ⊗≫ (Sb d N P ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev))) ⊗≫ 𝟙 (coreTgt d N P) =
    ((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (Kb0a d ▷ d.coev)) ⊗≫ (Xi d N P ▷ sinkSrc d.coevDual d.coevDual d.coev) ⊗≫ ((d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) ◁ sinkR d.coevDual d.coevDual d.coev) ⊗≫
      𝟙 (coreTgt d N P) := by
  rw [Theta_eq, Sb_eq, ← sink_eq]
  trans (((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (Kb0a d ▷ d.coev)) ⊗≫
      ((((d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (assoc d.dual A (d.dual ⊗ A) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ◁ sinkL d.coevDual d.coevDual d.coev) ≫ (Xi d N P ▷ sinkTgt d.coevDual d.coevDual d.coev)) ⊗≫ 𝟙 (coreTgt d N P))
  · simp only [Xi, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [whisker_exchange]
  simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


/-- (ii) the cast of `coreR` is the identity -/
theorem castR_eq : eqToHom (d.dsh_obj (N ≫ (d.upperShadowDatum.T ≫ P))) =
    𝟙 (d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := rfl

/-- (i) `pentRTStar` is the two associators -/
theorem pentRTStar_coh : (pentRTStar d).hom ≫
    (α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
    (α_ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom =
    (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv := by
  simp only [pentRTStar, Iso.symm_hom]
  bicategory

/-- (v) TB2 shape test: the head of `upperTriangleOpen` is `tensorRightComp_five_left`'s left side -/
theorem uTO_head_test :
    (tensorRightComp (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫ (d.coevDual ⊗ₘ 𝟙 A)) (lunit A) d.dual).inv ≫
      ((tensorRightComp ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) d.dual).inv ≫
        ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) d.dual).inv ≫
          (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)) ▷
          ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ▷ (lunit A ⊗ₘ 𝟙 d.dual) =
    (tensorFun B).map₂ (((α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
        (α_ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom) ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ≫
      (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ ((assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗ₘ 𝟙 d.dual) ≫
      ((runitInv A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv ⊗≫
      𝟙 _ := by
  rw [tensorRightComp_five_left]
  simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv]


/-- The opening of `U ⊗ T'` into its five factors, as in `k1Mirror` (the source written as the word). -/
def openT1 : 𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≅ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) :=
  (tensorLeftComp d.dual (runitInv A) ((𝟙 A ⊗ₘ d.evDual) ≫ (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))).symm ≪≫
    whiskerLeftIso (𝟙 d.dual ⊗ₘ runitInv A)
      ((tensorLeftComp d.dual (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).symm ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))
          ((tensorLeftComp d.dual (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).symm ≪≫
            whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual A) (tensorLeftComp d.dual (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).symm))

/-- k1° typed on the word (`k1Mirror` with the datum's projections written out). -/
def kR1W : 𝟙 d.dual ⊗ₘ (N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)) ≅ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) :=
  ((tensorLeftComp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)).symm ≪≫
    whiskerLeftIso (𝟙 d.dual ⊗ₘ N) ((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).symm ≪≫ whiskerRightIso (openT1 d) (𝟙 d.dual ⊗ₘ P))) ≪⊗≫ Iso.refl _

theorem kR1_eq : kR1 d N P = kR1W d N P := rfl

theorem kR1W_hom : (kR1W d N P).hom =
    (tensorLeftComp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)).inv ⊗≫ ((𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).inv) ⊗≫
      ((𝟙 d.dual ⊗ₘ N) ◁ ((openT1 d).hom ▷ (𝟙 d.dual ⊗ₘ P))) ⊗≫ 𝟙 _ := by
  simp only [kR1W, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.comp_id]
  bicategory

/-- The splitting of `X_{N ⊙ T' ⊙ P}` (`coreR`'s first cell), typed on the word. -/
def splitW : (N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)) ⊗ₘ 𝟙 d.dual ≅ (N ⊗ₘ 𝟙 d.dual) ≫ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual)) :=
  (tensorRightComp N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P) d.dual).symm ≪≫ whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P d.dual).symm

/-- `β_{T'}⁻¹`, `β_P⁻¹` and the opening of `U ⊗ T'`: the braid pieces of `β⁻¹ ; k1°` after `β_N⁻¹`. -/
noncomputable def G1 : braid d.dual A ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ⟶ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual :=
  𝟙 _ ⊗≫ ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)) ⊗≫
    ((openT1 d).hom ▷ ((𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ⊗≫ 𝟙 _

/-- `β⁻¹` decomposed: the split, `β_N⁻¹`, `β_{T'}⁻¹`, `β_P⁻¹` and the two tensorators that k1° undoes. -/
theorem cast_eq : (transportD d (N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P))).inv =
    (d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).hom ▷ braid d.dual A) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((tensorLeftComp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)).hom ▷ braid d.dual A) ▷ d.coevDual)) ⊗≫ 𝟙 _ := by
  simp only [transportD, splitW, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [braidNat_id_comp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P), braidNat_id_comp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P]
  simp only [squarePaste, bicategoricalComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans (d.evDual ◁ (braid d.dual A ◁ ((tensorRightComp N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P) d.dual).inv ▷ d.coevDual)) ⊗≫
    d.evDual ◁ ((((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P) ⊗ₘ 𝟙 d.dual)) ≫ (((𝟙 d.dual ⊗ₘ N) ≫ braid d.dual A) ◁ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P d.dual).inv)) ▷ d.coevDual) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).hom ▷ braid d.dual A) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((tensorLeftComp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)).hom ▷ braid d.dual A) ▷ d.coevDual)) ⊗≫ 𝟙 _)
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first]
  simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `β⁻¹ ; k1°`: the split, `β_N⁻¹`, then `G1` under `E* ⊙ (U ⊗ N)`. -/
theorem castK1 : (transportD d (N ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P))).inv ⊗≫ (d.evDual ◁ ((kR1W d N P).hom ▷ (braid d.dual A ≫ d.coevDual))) =
    (d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ G1 d P)) ⊗≫ 𝟙 _ := by
  rw [cast_eq, kR1W_hom]
  trans ((d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).hom ▷ braid d.dual A) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((tensorLeftComp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)).hom ▷ (braid d.dual A ≫ d.coevDual)) ≫ ((tensorLeftComp d.dual N ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)).inv ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).inv ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((openT1 d).hom ▷ (𝟙 d.dual ⊗ₘ P)) ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫ 𝟙 _)
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [hom_inv_whiskerRight]
  trans ((d.evDual ◁ (braid d.dual A ◁ ((splitW d N P).hom ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ (((braidNat (𝟙 d.dual) N).inv ▷ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual)) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ▷ (P ⊗ₘ 𝟙 d.dual)) ▷ d.coevDual))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((braidNat (𝟙 d.dual) P).inv ▷ d.coevDual)))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).hom ▷ (braid d.dual A ≫ d.coevDual)) ≫ ((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) P).inv ▷ (braid d.dual A ≫ d.coevDual))))) ⊗≫
    (d.evDual ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((openT1 d).hom ▷ (𝟙 d.dual ⊗ₘ P)) ▷ (braid d.dual A ≫ d.coevDual)))) ⊗≫ 𝟙 _)
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [hom_inv_whiskerRight]
  simp only [G1, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


/-! ### k9°-k12°, k14°, k16° as the generic cells -/

theorem kR12_eq : kR12 d P = (assocNat (𝟙 d.dual) (𝟙 A) (𝟙 d.dual ⊗ₘ P)).symm ≪≫
    whiskerRightIso (tensorIdLeft d.dual A (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A (d.dual ⊗ A)) := rfl
theorem kR14_eq : kR14 d = Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) (braid d.dual A) ≪⊗≫
    braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual) ≪⊗≫
    whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).symm ≪⊗≫ Iso.refl _ := rfl
theorem kR16_eq : kR16 d = (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).symm ≪≫
    whiskerRightIso (tensorIdRight d.coevDual A d.dual) (assocInv (unitObj B) A d.dual) := rfl

/-! ### The P-crossing -/

/-- `P ⊗ U` passes the annihilation `f ⊗ U` on the right of the braid: the tensorators, `sinkBottomPast C* P ⊗ U`. -/
noncomputable def PST : (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ⟶ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) :=
  𝟙 _ ⊗≫ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual).hom ⊗≫
    (tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual)) ⊗≫
    (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual).inv ⊗≫ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ⊗≫ 𝟙 _


/-- The core of the P-crossing: `braidNat_natural` at `sinkBottomPast C* P⁻¹`, read as an equation of the two routes. -/
theorem claimA_core : ((𝟙 d.dual ⊗ₘ annihilation A d.dual d.coevDual) ◁ (braidNat (𝟙 d.dual) P).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftComp d.dual (annihilation A d.dual d.coevDual) P).hom ▷ (braid d.dual A) ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (sinkBottomPast d.coevDual P).inv) ▷ (braid d.dual A) ≫ (tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual)).inv ▷ (braid d.dual A) ≫ (α_ _ _ _).hom ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)).hom) = ((α_ _ _ _).inv ≫ (braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)).hom ▷ (P ⊗ₘ 𝟙 d.dual) ≫ (α_ _ _ _).hom ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual).hom ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual).inv ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ (annihilation A d.dual d.coevDual ⊗ₘ 𝟙 d.dual) ≫ (α_ _ _ _).hom) := by
  have hn := braidNat_natural (𝟙 (𝟙 d.dual)) (sinkBottomPast d.coevDual P).inv
  rw [braidNat_id_comp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual), braidNat_id_comp d.dual (annihilation A d.dual d.coevDual) P] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc] at hn
  exact coreA_generic (braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)) (braidNat (𝟙 d.dual) P) (braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)))
    (tensorLeftComp d.dual (annihilation A d.dual d.coevDual) P) (tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual)) (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual)
    (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual) ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (sinkBottomPast d.coevDual P).inv)) ((tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual))) hn

theorem claimA_L :
    𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ (braidNat (𝟙 d.dual) P).inv) ⊗≫
      (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A)) ⊗≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (kR14 d).hom) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) =
    𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ ((braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual))) ⊗≫ ((𝟙 d.dual ⊗ₘ annihilation A d.dual d.coevDual) ◁ (braidNat (𝟙 d.dual) P).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftComp d.dual (annihilation A d.dual d.coevDual) P).hom ▷ (braid d.dual A) ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (sinkBottomPast d.coevDual P).inv) ▷ (braid d.dual A) ≫ (tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual)).inv ▷ (braid d.dual A) ≫ (α_ _ _ _).hom ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)).hom) ⊗≫ (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A)))) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) := by
  rw [glue3a_eq, kR14_eq]
  simp only [glue3aR, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans (𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ (braidNat (𝟙 d.dual) P).inv) ≫ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ ((𝟙 d.dual ⊗ₘ P) ≫ (braid d.dual A)))) ⊗≫
    ((tensorLeftComp d.dual (annihilation A d.dual d.coevDual) P).hom ▷ (braid d.dual A)) ⊗≫ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (sinkBottomPast d.coevDual P).inv) ▷ (braid d.dual A)) ⊗≫ ((tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual)).inv ▷ (braid d.dual A)) ⊗≫
    (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).inv ▷ (braid d.dual A))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ (braid d.dual A)))) ⊗≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)).hom) ⊗≫
    (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A)))) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [← exch_left_first, ← Bicategory.whiskerLeft_comp, inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

theorem claimA_R :
    𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ PST d P) ⊗≫
      ((braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) =
    𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ ((braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual))) ⊗≫ ((α_ _ _ _).inv ≫ (braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)).hom ▷ (P ⊗ₘ 𝟙 d.dual) ≫ (α_ _ _ _).hom ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual).hom ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual).inv ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ (annihilation A d.dual d.coevDual ⊗ₘ 𝟙 d.dual) ≫ (α_ _ _ _).hom) ⊗≫ (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A)))) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) := by
  rw [kR14_eq]
  simp only [PST, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans (𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ ((braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual))) ⊗≫ ((braidNat (𝟙 d.dual) (annihilation A d.dual d.coevDual)).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ⊗≫
    (((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv ▷ (P ⊗ₘ 𝟙 d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ ((tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual)))) ⊗≫
    ((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorRightComp (annihilation A d.dual d.coevDual) P d.dual).hom) ⊗≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorFun B).map₂ ((sinkBottomPast d.coevDual P).inv ×ₘ 𝟙 (𝟙 d.dual))) ⊗≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ (tensorRightComp (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (annihilation A d.dual d.coevDual) d.dual).inv) ⊗≫
    ((((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual)) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ≫ ((braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)))) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [← Bicategory.whiskerLeft_comp, inv_hom_whiskerRight, Bicategory.whiskerLeft_id, ← exch_left_first]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The P-crossing** (Claim A). -/
theorem claimA :
    𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ (((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ◁ (braidNat (𝟙 d.dual) P).inv) ⊗≫
      (glue3aL A d.dual d.coevDual P ▷ (braid d.dual A)) ⊗≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ◁ (kR14 d).hom) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) =
    𝟙 ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((kR14 d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) ⊗≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ◁ PST d P) ⊗≫
      ((braidNat (𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) := by
  rw [claimA_L, claimA_R, claimA_core]

/-! ### The tensorators of `U ⊗ T'`: `tensorLeftComp_assoc` (TB1) -/

/-- The two outer tensorators of `β_{T'}`'s decomposition followed by the opening of `U ⊗ T'`. -/
theorem openT1_tensor :
    (tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom) ≫ (openT1 d).hom =
      (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (α_ _ _ _).hom ≫ (𝟙 d.dual ⊗ₘ runitInv A) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ◁ (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).inv) := by
  have h := tensorLeftComp_assoc d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)
  simp only [openT1, tensorLeftComp₃, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  rw [← cancel_epi ((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))]
  rw [← reassoc_of% h]
  simp only [Category.assoc, Bicategory.whiskerLeft_comp, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]

/-- `β_{T'}⁻¹` then the opening of `U ⊗ T'`: `β_{cr}⁻¹`, `β_f⁻¹`, and the tensorators that remain. -/
theorem c1c3_eq :
    𝟙 ((braid d.dual A) ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫ (braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ⊗≫ ((openT1 d).hom ▷ (braid d.dual A)) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A)) =
    𝟙 ((braid d.dual A) ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫ ((braid d.dual A) ◁ (trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv) ⊗≫ ((braid d.dual A) ◁ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv) ⊗≫
      ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv) ⊗≫
      ((tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).inv ▷ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (braid d.dual A))) ⊗≫
      (((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))) ◁ ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).inv ▷ (braid d.dual A))) ⊗≫ 𝟙 ((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A)) := by
  rw [braidNat_id_conj d.dual (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)), braidNat_id_comp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)]
  simp only [squarePaste, tlWhisk, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans (𝟙 ((braid d.dual A) ≫ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫ ((braid d.dual A) ◁ (trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv) ⊗≫ ((braid d.dual A) ◁ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv) ⊗≫
      ((braidNat (𝟙 d.dual) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (braidNat (𝟙 d.dual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv) ⊗≫
      (((tensorLeftComp d.dual (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom) ≫ (openT1 d).hom) ▷ (braid d.dual A)) ⊗≫
      𝟙 ((𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A)))
  · simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [openT1_tensor]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### `openTp` as the braid-decomposition's tensorators, `middleTwoUnitorRev`, the naturality of `a•` at `E*`, `annihilationOpen` (TB2) -/


/-- `pentRTStar` typed on the word `T'`. -/
def pentRTStarW : (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual) ≫ assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ≅ d.TStar := pentRTStar d

theorem openTp_eq : openTp d = tensorRightIso₁₁ (pentRTStarW d) d.dual ≪≫ upperTriangleOpen d d.dual := rfl

theorem pentRTStarW_coh : (pentRTStarW d).hom ≫
    (α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
    (α_ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom =
    (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv := pentRTStar_coh d

/-- The head of `upperTriangleOpen` (the left-nested splits of `T* ⊗ U`) as the splits into `(cr ⊗ U) ⊙ (f ⊗ U)` and further. -/
theorem uTO_head :
    (tensorRightComp (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫ (d.coevDual ⊗ₘ 𝟙 A)) (lunit A) d.dual).inv ≫
      ((tensorRightComp ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) d.dual).inv ≫
        ((tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) d.dual).inv ≫
          (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)) ▷
          ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ▷ (lunit A ⊗ₘ 𝟙 d.dual) =
    (tensorFun B).map₂ (((α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
        (α_ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom) ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ≫
      (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫
      ((runitInv A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ◁ ((tensorRightComp (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ≫
        (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ≫
      (α_ ((runitInv A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))).inv ≫ (α_ (((runitInv A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)) ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) (lunit A ⊗ₘ 𝟙 d.dual)).inv := by
  rw [tensorRightComp_five_left]
  simp only [bicategoricalComp, Category.comp_id, Category.assoc]
  bicategory

theorem openTp_hom : (openTp d).hom =
    (trWhisk (α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) d.dual).inv ⊗≫ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ⊗≫
      ((tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫
      ((middleTwoUnitorRev A d.dual).hom ▷ (((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual) ≫ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual))) ⊗≫
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual))) ⊗≫
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ (annihilationOpen A d.dual d.coevDual).hom)) ⊗≫
      ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ ((assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ⊗≫ 𝟙 _ := by
  rw [openTp_eq]
  have hc : ((pentRTStarW d).hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (((α_ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
        (α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).hom) ×ₘ 𝟙 (𝟙 d.dual)) =
      ((α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ×ₘ 𝟙 (𝟙 d.dual)) := Prod.hom_ext (pentRTStarW_coh d) (Category.comp_id _)
  simp only [upperTriangleOpen, tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, bicategoricalIsoComp, bicategoricalComp]
  rw [uTO_head]
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, hc]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  trans ((tensorFun B).map₂ ((α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ×ₘ 𝟙 (𝟙 d.dual)) ⊗≫ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ⊗≫ ((tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫
    ((((runitInv A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ≫ (((middleTwoUnitorRev A d.dual).hom ▷ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((pentRevShift A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ (((assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).inv ≫ (tensorIdRight d.coevDual A d.dual).hom ▷ assocInv (unitObj B) A d.dual) ▷ (lunit A ⊗ₘ 𝟙 d.dual)))))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (leftTwoUnitorAssocInv A d.dual).hom))))) ⊗≫
    ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗≫ 𝟙 _)
  · simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv, Bicategory.whiskerLeft_comp, Category.assoc]
    bicategory
  rw [← exch_left_first]
  trans ((tensorFun B).map₂ ((α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).inv ×ₘ 𝟙 (𝟙 d.dual)) ⊗≫ (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ⊗≫ ((tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫
    (((middleTwoUnitorRev A d.dual).hom ▷ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ▷ ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual)) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ (((assocInv A (unitObj B) d.dual ≫ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)) ◁ (tensorRightComp₃ (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv) ≫ ((assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv ▷ ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((pentRevShift A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual))))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ (((assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).inv ≫ (tensorIdRight d.coevDual A d.dual).hom ▷ assocInv (unitObj B) A d.dual) ▷ (lunit A ⊗ₘ 𝟙 d.dual)))))) ⊗≫
    ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (leftTwoUnitorAssocInv A d.dual).hom))))) ⊗≫
    ((tensorLeftComp₃ A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ▷ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗≫ 𝟙 _)
  · simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv, Bicategory.whiskerLeft_comp, Category.assoc]
    bicategory
  rw [← exch_left_first]
  simp only [annihilationOpen, tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory



end TwoDualizableData

end Cattrace
