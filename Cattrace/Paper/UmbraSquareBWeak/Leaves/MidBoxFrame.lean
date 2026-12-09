import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements

/-!
# The middle frames agree: the box identity behind `MidBoxFrame`

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). `d : TwoDualizableData A` and `M N P : A ⟶ A`.

* `midBoxFrame d M N P μK : MidBoxFrame d M N P μK`, for EVERY conversion
  `μK : b_{A*,A} ⊙ d.coevDual ≅ (U_{A*} ⊗ (bigSqEvK d).T) ⊙ d.ev` — the proposition of
  `Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`, unchanged: `bigSqMidB1 d M N P μK`, the first shadow `d.sh.map` of the 2-cell
  of boxes `bigSqMidBox d M N P`, and the inverse of the shadow of `bigSqBeta3 d M P μK` whiskered by `N` and `(upperEvents d).braided.T`
  compose to the shadow of a re-bracketing (two associators).
* `midBoxFrame_box_abs`, `midBoxFrame_box_of_inversePair_abs` — the box identity over an arbitrary bicategory (Mathlib only), for arbitrary isomorphisms
  `ups : Ts ≅ Th`, `pls : Q ⊙ T ≅ Z'`, `zb : Q ≅ Z'`, `curl : Q ⊙ M ≅ PZ`: one interchange (`ups` acts on `Ts`, `zb ; pls⁻¹` on `Q`), the
  cancellation `zb ; pls⁻¹ ; pls ; zb⁻¹ = 1`, re-bracketing.

**The class.** `midBoxFrame` binds `SymmetricMonoidalBicategoryWeak`; no law of the monoidal structure is used.

**Proof.** `midBoxFrame_box_abs` at `ups = bigSqUps d`, `pls = Cattrace.ZigzagBraided.passLoSnk (genSinkEvents d P).T d.coev d.ev`,
`zb = Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK)`, `curl = bigSqCurl d P M` and `mb = bigSqMidBox d M N P` (`hmb` by definition) is an
equation of 2-cells of boxes; the first shadow `d.sh.map` is applied to it (`Functor.map_comp`), and the result is the statement
with `MidBoxFrame`, `bigSqMidB1` unfolded.

**Source.** No document states it; it is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.MuK`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas (any bicategory) -/

/-- The box identity of `MidBoxFrame` with the inverse pair `z ; w = 1` as a hypothesis: one interchange and one cancellation. -/
theorem midBoxFrame_box_of_inversePair_abs {B' : Type u} [Bicategory.{w, v} B'] {a b c e : B'}
    {N : a ⟶ b} {Ts Th : b ⟶ b} {Q : b ⟶ c} {T : c ⟶ c} {M : c ⟶ e} {PZ : b ⟶ e}
    (u : Ts ⟶ Th) (z : Q ⟶ Q ≫ T) (w : Q ≫ T ⟶ Q) (k : Q ≫ M ⟶ PZ) (h : z ≫ w = 𝟙 Q) :
    (N ≫ Ts) ◁ (z ▷ M) ≫ (N ≫ Ts) ◁ (α_ Q T M).hom ≫ (α_ (N ≫ Ts) Q (T ≫ M)).inv ≫
        ((α_ N Ts Q).hom ≫ N ◁ (u ▷ Q)) ▷ (T ≫ M) ≫ (α_ N (Th ≫ Q) (T ≫ M)).hom ≫
        N ◁ (α_ Th Q (T ≫ M)).hom ≫ N ◁ (Th ◁ ((α_ Q T M).inv ≫ w ▷ M ≫ k)) =
      (α_ N Ts (Q ≫ M)).hom ≫ N ◁ (u ▷ (Q ≫ M) ≫ Th ◁ k) := by
  have e1 : (N ≫ Ts) ◁ (z ▷ M) ≫ (N ≫ Ts) ◁ (α_ Q T M).hom ≫ (α_ (N ≫ Ts) Q (T ≫ M)).inv ≫
        ((α_ N Ts Q).hom ≫ N ◁ (u ▷ Q)) ▷ (T ≫ M) ≫ (α_ N (Th ≫ Q) (T ≫ M)).hom ≫
        N ◁ (α_ Th Q (T ≫ M)).hom ≫ N ◁ (Th ◁ ((α_ Q T M).inv ≫ w ▷ M ≫ k)) =
      (α_ N Ts (Q ≫ M)).hom ≫ N ◁ (Ts ◁ (z ▷ M) ≫ u ▷ ((Q ≫ T) ≫ M) ≫ Th ◁ (w ▷ M) ≫ Th ◁ k) := by
    bicategory
  rw [e1, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc Ts, ← comp_whiskerRight, h, id_whiskerRight,
    whiskerLeft_id, Category.id_comp]

/-- The box identity of `MidBoxFrame` on isomorphisms, in the text of the cells `bigSqMidB1`, `bigSqMidBox`, `bigSqBeta3`. -/
theorem midBoxFrame_box_abs {B' : Type u} [Bicategory.{w, v} B'] {a b c e : B'}
    {N : a ⟶ b} {Ts Th : b ⟶ b} {Q Z' : b ⟶ c} {T : c ⟶ c} {M : c ⟶ e} {PZ : b ⟶ e}
    (ups : Ts ≅ Th) (pls : Q ≫ T ≅ Z') (zb : Q ≅ Z') (curl : Q ≫ M ≅ PZ)
    (mb : (N ≫ Ts) ≫ (Q ≫ M) ⟶ N ≫ (Th ≫ PZ))
    (hmb : mb = (α_ N Ts (Q ≫ M)).hom ≫ N ◁ (ups.hom ▷ (Q ≫ M) ≫ Th ◁ curl.hom)) :
    (whiskerRightIso (α_ N Ts Q ≪≫ whiskerLeftIso N (whiskerRightIso ups Q)) (T ≫ M)).inv ≫
      (whiskerLeftIso (N ≫ Ts) (whiskerRightIso pls.symm M ≪≫ α_ Q T M) ≪≫ (α_ (N ≫ Ts) Q (T ≫ M)).symm).inv ≫
      (whiskerLeftIso (N ≫ Ts) (whiskerRightIso zb M)).inv ≫ mb ≫
      (whiskerLeftIso N (whiskerLeftIso Th ((α_ Q T M).symm ≪≫ whiskerRightIso (pls ≪≫ zb.symm) M ≪≫ curl))).inv =
    (α_ N (Th ≫ Q) (T ≫ M) ≪≫ whiskerLeftIso N (α_ Th Q (T ≫ M))).hom := by
  subst hmb
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, Iso.inv_comp_eq, Iso.comp_inv_eq]
  refine (midBoxFrame_box_of_inversePair_abs (N := N) (M := M) ups.hom (zb.hom ≫ pls.inv) (pls.hom ≫ zb.inv) curl.hom (by simp)).symm.trans ?_
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)
  (μK : braid d.dual A ≫ d.coevDual ≅ (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)

/-- **The middle frames agree** — `MidBoxFrame d M N P μK` holds for every conversion `μK`. Steps: the box identity
`midBoxFrame_box_abs` at `bigSqUps d`, `Cattrace.ZigzagBraided.passLoSnk Q C E`, `Cattrace.ZigzagBraided.zbLoMapSnkIso C (bigSqMuF d P μK)`, `bigSqCurl d P M`; then the
functoriality of the first shadow `d.sh`. -/
theorem midBoxFrame : MidBoxFrame d M N P μK := by
  have hbox := midBoxFrame_box_abs (N := N) (M := M) (bigSqUps d)
    (Cattrace.ZigzagBraided.passLoSnk ((genSinkEvents d P).T) d.coev d.ev) (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK)) (bigSqCurl d P M)
    (bigSqMidBox d M N P) rfl
  have h := congrArg d.sh.map hbox
  simp only [Functor.map_comp] at h
  unfold MidBoxFrame bigSqMidB1
  simp only [Category.assoc]
  exact h

end TwoDualizableData

end Cattrace
