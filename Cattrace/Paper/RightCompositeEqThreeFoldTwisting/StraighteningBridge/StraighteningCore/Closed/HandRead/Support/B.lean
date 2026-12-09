import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.B
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.A
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.BAbsorb
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# The frame of blocks B1'-B4' of the right hand-stage reading (`lem_right_composite_closed_core`, part HandRead.Support.B)

The hand's prefix and suffix around the window of rows B1', B2' (the block crossing with the sink `C*_2`), the engine's prefix, the
prefix conversions (the dictionaries' source and box pieces: `hsRBPreIso` as `hsRBDict2` has them, `hsRBPreIsoU1 ≪≫ hsRBPreIsoU2` as
`hsRBDict0` has them, with the unit of `a_{A*,A,W}` inserted and cancelled by the `rebr`'s counit), the two dictionaries factored
through them and the window cells of `Support.BAbsorb` (`hsRBDict0_eq`, `hsRBDict2_eq`), the unit–counit zigzag (`hsRBPreIso_eq`),
and the hand and engine halves of the rung (`hsRBHandHalf`, `hsRBEngHalf`). G4 worker, gen_right_rb.py.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace


variable {B : Type u} [Bicategory.{w, v} B]

/-- A unit `η : 𝟙 ≅ a ≫ a'` inserted after `g`, a 2-cell `κ : g ≫ a ⟶ a₀ ≫ g'` applied to the inserted `a`, then the counit
`ε : a' ≫ a ≅ 𝟙` on the inserted `a'` and the original `a`: equal to `κ` applied to the original `a` (the left triangle identity of
the adjoint equivalence `(a, a', η, ε)` and the interchange law). -/
theorem hsRGen_unitNatCounit {P Q R S T : B} {a : Q ⟶ R} {a' : R ⟶ Q} (η : 𝟙 Q ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 R)
    (tri : η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom = (λ_ a).hom ≫ (ρ_ a).inv)
    {g : P ⟶ Q} {a₀ : P ⟶ S} {g' : S ⟶ R} (κ : g ≫ a ⟶ a₀ ≫ g') (r : R ⟶ T) :
    g ◁ ((λ_ (a ≫ r)).inv ≫ η.hom ▷ (a ≫ r)) ≫ (α_ g (a ≫ a') (a ≫ r)).inv ≫
        ((α_ g a a').inv ≫ κ ▷ a' ≫ (α_ a₀ g' a').hom) ▷ (a ≫ r) ≫ (α_ a₀ (g' ≫ a') (a ≫ r)).hom ≫
        a₀ ◁ ((α_ g' a' (a ≫ r)).hom ≫ g' ◁ ((α_ a' a r).inv ≫ ε.hom ▷ r ≫ (λ_ r).hom)) =
      (α_ g a r).inv ≫ κ ▷ r ≫ (α_ a₀ g' r).hom := by
  have hθ := whisker_exchange κ ((α_ a' a r).inv ≫ ε.hom ▷ r ≫ (λ_ r).hom)
  have htri : (λ_ (a ≫ r)).inv ≫ η.hom ▷ (a ≫ r) ≫ (α_ a a' (a ≫ r)).hom ≫
      a ◁ ((α_ a' a r).inv ≫ ε.hom ▷ r ≫ (λ_ r).hom) = 𝟙 (a ≫ r) := by
    calc _ = (λ_ (a ≫ r)).inv ≫ (α_ (𝟙 Q) a r).inv ≫ (η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom) ▷ r ≫
            (α_ a (𝟙 R) r).hom ≫ a ◁ (λ_ r).hom := by
          bicategory
      _ = _ := by
          rw [tri]
          bicategory
  calc _ = g ◁ ((λ_ (a ≫ r)).inv ≫ η.hom ▷ (a ≫ r)) ≫ (α_ g (a ≫ a') (a ≫ r)).inv ≫ (α_ g a a').inv ▷ (a ≫ r) ≫
          (α_ (g ≫ a) a' (a ≫ r)).hom ≫ (κ ▷ (a' ≫ a ≫ r) ≫ (a₀ ≫ g') ◁ ((α_ a' a r).inv ≫ ε.hom ▷ r ≫ (λ_ r).hom)) ≫
          (α_ a₀ g' r).hom := by
        bicategory
    _ = g ◁ ((λ_ (a ≫ r)).inv ≫ η.hom ▷ (a ≫ r)) ≫ (α_ g (a ≫ a') (a ≫ r)).inv ≫ (α_ g a a').inv ▷ (a ≫ r) ≫
          (α_ (g ≫ a) a' (a ≫ r)).hom ≫ ((g ≫ a) ◁ ((α_ a' a r).inv ≫ ε.hom ▷ r ≫ (λ_ r).hom) ≫ κ ▷ r) ≫
          (α_ a₀ g' r).hom := by
        rw [hθ]
    _ = g ◁ ((λ_ (a ≫ r)).inv ≫ η.hom ▷ (a ≫ r) ≫ (α_ a a' (a ≫ r)).hom ≫ a ◁ ((α_ a' a r).inv ≫ ε.hom ▷ r ≫ (λ_ r).hom)) ≫
          (α_ g a r).inv ≫ κ ▷ r ≫ (α_ a₀ g' r).hom := by
        bicategory
    _ = _ := by
        rw [htri]
        simp

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The hand's prefix of the window of rows B1', B2': the sources, the boxes, the braid `cyc`. -/
abbrev hsRBPre (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)
/-- The hand's suffix: `X_M ⊙ b ⊙ E_6`. -/
abbrev hsRBSuf (d : TwoDualizableData A) (M N P : A ⟶ A) : (A ⊗ d.dual) ⟶ unitObj B :=
  (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev
/-- The engine's prefix: the events `Ey`, `E8`, `N`, `P`, `cyc2`. -/
abbrev hsRBPreE (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  d.evDual ≫ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))
/-- The engine's prefix with the unit pair `a_{A*,A,W} ⊙ a•_{A*,A,W}` of `hsRBDict0` still present (before the `rebr`'s counit). -/
abbrev hsRBPreMid (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  d.evDual ≫ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)

/-- The engine word 0 regrouped as prefix, window, suffix. -/
def hsRBGlueE0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBPreE d M N P ≫ (hsRGenAbsorbWE A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P) ≅ hsRBWord0 d M N P :=
  (α_ d.evDual (((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ (((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))))) ((((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso d.evDual (α_ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ (((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) ((((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) (α_ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) (((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))) ((((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) (α_ ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) ((((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerLeftIso (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) (α_ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual))) (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev)) ≪≫ (Iso.refl _)))))))))))
/-- The engine word 3 regrouped as prefix, window, suffix. -/
def hsRBGlueE3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBPreE d M N P ≫ (hsRGenAbsorbW1 A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P) ≅ hsRBWord3 d M N P :=
  (α_ d.evDual (((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ (((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))))) (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso d.evDual (α_ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) (((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ (((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) (α_ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) (((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))) (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (whiskerLeftIso ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) (α_ ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (((M ⊗ₘ 𝟙 d.dual)) ≫ (((braid A d.dual)) ≫ d.ev))) ≪≫ (Iso.refl _))))))))

/-- The prefix conversion of `hsRBDict2`: `unitBlockMerge⁻¹` on the sources, `L•_I ≅ R•_I`, `L•` natural, `unitBlockMerge⁻¹` on the
boxes, `k8°`, `k12°` (the boxes past `a_{A*,A,W}`). -/
def hsRBPreIso (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBPre d M N P ≅ hsRBPreE d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual)
      ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso ((unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) ((assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)))
      (whiskerRightIso (hsRK8 d P) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫ Iso.refl _

/-- The prefix conversion of `hsRBDict0`, first part: as `hsRBPreIso` but with the unit of `a_{A*,A,W}` inserted after the boxes and
`k8°`, `k12°` acting on the inserted `a`. -/
def hsRBPreIsoU1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBPre d M N P ≅ hsRBPreMid d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual)
      ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)))
      ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit d.dual A (d.dual ⊗ A)) ((assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso ((unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm)
        ((assoc d.dual A (d.dual ⊗ A)) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)))
      (whiskerRightIso (hsRK8 d P) ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫ Iso.refl _

/-- The two source pieces of the prefix conversions (`unitBlockMerge⁻¹` on `E*_y ⊗ E*_8`, `L•_I ≅ R•_I`, `L•` natural). -/
def hsRBSrcIso (d : TwoDualizableData A) (M N P : A ⟶ A) : (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≅ d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((runitInv (unitObj B))) ((unitBlockMerge d.evDual d.evDual).symm) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual)
      (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪⊗≫ Iso.refl _

/-- The boxes past `a_{A*,A,W}`: `unitBlockMerge⁻¹`, `k8°`, `k12°` as one 2-cell `boxes ≫ a ⟶ a ≫ boxes'`. -/
def hsRBBoxKappa (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ assoc d.dual A (d.dual ⊗ A) ⟶
      assoc d.dual A (d.dual ⊗ A) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) :=
  (unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).inv ▷ assoc d.dual A (d.dual ⊗ A) ≫ (α_ _ _ _).hom ≫
    (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ◁ (hsRK8 d P).hom ≫ (α_ _ _ _).inv ≫ (hsRK12 d N).hom ▷ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (α_ _ _ _).hom

/-- The prefix conversion of `hsRBDict0`, second part: the counit of `a_{A*,A,W}` (the `rebr`'s), the braid regrouped. -/
def hsRBPreIsoU2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBPreMid d M N P ≅ hsRBPreE d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual ≫ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))) (whiskerRightIso (assocCounit d.dual A (d.dual ⊗ A)) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) ≪⊗≫ Iso.refl _

/-- `hsRBAux1` written out (an associator). -/
theorem hsRBAux1_hom (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRBAux1 d M N P).hom = ((α_ (assocInv A d.dual (A ⊗ d.dual)) (braid (A ⊗ d.dual) (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual)))).hom :=
  congrArg Iso.hom (rebr_eq_cell (Cell.compAssoc (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) _)

/-- `hsRBAux2` written out: the regrouping, the counit of `a_{A,A*,X}` on the hexagon's last factor and the inserted `a`, the unit of
`a_{A,A*,A*}` before the pair's crossing with `A*` under `A`, the tensorator, the regrouping into the engine's two factors. -/
theorem hsRBAux2_hom (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRBAux2 d M N P).hom = (((whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) ((α_ (assocInv (A ⊗ d.dual) A d.dual) (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual))))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assocInv (A ⊗ d.dual) A d.dual) ((α_ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ((α_ (assoc A (A ⊗ d.dual) d.dual) ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assoc A (A ⊗ d.dual) d.dual) ((α_ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (Iso.refl (assoc A d.dual (A ⊗ d.dual))))))))))))) ≪≫ ((whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerLeftIso (assocInv (A ⊗ d.dual) A d.dual) (whiskerLeftIso ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (assoc A (A ⊗ d.dual) d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) (assocCounit A d.dual (A ⊗ d.dual))))))) ≪≫ ((whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerLeftIso (assocInv (A ⊗ d.dual) A d.dual) (whiskerLeftIso ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (assoc A (A ⊗ d.dual) d.dual) (ρ_ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual))))))) ≪≫ ((whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerLeftIso (assocInv (A ⊗ d.dual) A d.dual) (whiskerLeftIso ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (assoc A (A ⊗ d.dual) d.dual) ((tlIso A (((λ_ (braid (A ⊗ d.dual) d.dual))).symm ≪≫ ((whiskerRightIso (assocUnit A d.dual d.dual) (braid (A ⊗ d.dual) d.dual)) ≪≫ (α_ (assoc A d.dual d.dual) (assocInv A d.dual d.dual) (braid (A ⊗ d.dual) d.dual))))) ≪≫ ((tensorLeftComp A (assoc A d.dual d.dual) ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))).symm))))) ≪≫ (((α_ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))) (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) ≪≫ ((α_ ((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) (((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≪≫ ((α_ (assocInv A d.dual (A ⊗ d.dual)) (assocInv (A ⊗ d.dual) A d.dual) (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ (((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) ≪≫ (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerLeftIso (assocInv (A ⊗ d.dual) A d.dual) (whiskerLeftIso ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ((α_ (assoc A (A ⊗ d.dual) d.dual) (𝟙 A ⊗ₘ (assoc A d.dual d.dual)) (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) ≪≫ (whiskerLeftIso (assoc A (A ⊗ d.dual) d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (assoc A d.dual d.dual)) (Iso.refl (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))))))))))).symm))))).hom :=
  congrArg Iso.hom (rebr_eq_cell (Cell.trans (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Cell.trans (Cell.compAssoc (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.refl (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))))) (Cell.trans (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Cell.compL (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Cell.assocCounit (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Cell.trans (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Cell.compId (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))))) (Cell.trans (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Cell.trans (Cell.whiskerL (Obj.atom A) (Cell.trans (Cell.symm (Cell.idComp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Cell.trans (Cell.compR (Cell.assocUnit (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Cell.compAssoc (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))) (Cell.symm (Cell.whiskerLComp (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))))))) (Cell.symm (Cell.trans (Cell.compAssoc (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))) (Cell.trans (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))) (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))))) (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Cell.compL (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Cell.refl (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))))))))))))))))) _)

/-- The unit–counit zigzag: `hsRBDict0`'s prefix conversion (the unit of `a_{A*,A,W}` inserted, `k8°`, `k12°` on the inserted `a`,
the counit) is `hsRBDict2`'s (`k8°`, `k12°` on the hand's `a`): the triangle identity of the associator's adjoint equivalence. -/
theorem hsRBPreIso_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBPreIsoU1 d M N P ≪≫ hsRBPreIsoU2 d M N P = hsRBPreIso d M N P := by
  have hz := hsRGen_unitNatCounit (assocUnit d.dual A (d.dual ⊗ A)) (assocCounit d.dual A (d.dual ⊗ A)) (assoc_left_triangle d.dual A (d.dual ⊗ A))
    (hsRBBoxKappa d M N P) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))
  ext
  calc (hsRBPreIsoU1 d M N P ≪≫ hsRBPreIsoU2 d M N P).hom = 𝟙 (hsRBPre d M N P) ⊗≫ (hsRBSrcIso d M N P).hom ▷ (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ⊗≫
        (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁
          ((α_ _ _ _).inv ≫ hsRBBoxKappa d M N P ▷ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 (hsRBPreE d M N P) := by
        rw [← hz]
        simp only [hsRBPreIsoU1, hsRBPreIsoU2, hsRBSrcIso, hsRBBoxKappa, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory
    _ = _ := by
        simp only [hsRBPreIso, hsRBSrcIso, hsRBBoxKappa, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

end

end TwoDualizableData

end Cattrace
