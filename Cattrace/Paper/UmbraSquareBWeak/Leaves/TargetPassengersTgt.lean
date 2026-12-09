import Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseClose
import Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseNatural
import Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseProof
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink

/-!
# The two target readings of the base word agree — the proof of `TargetPassengersTgt d M N P`

One theorem and two formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02):

`TwoDualizableData.targetPassengersTgt d M N P : TargetPassengersTgt d M N P`

for a 2-dualizable datum `d : TwoDualizableData A` and 1-cells `M N P : A ⟶ A`. The proposition is that of its statement module,
unchanged (`Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers`): `bigSqTgtPassLeft d M N P = bigSqTgtPassRight d M N P`, two 2-cells
out of the lower word of the base events `bigSqEvBase d` whose box is `P ⊙ (T ⊙ (N ⊙ M))`, `T` the zigzag 1-cell of the datum: the
passenger `M` leaves the box through the sink on the left side, the passenger `P` through the source on the right side.

## The proof

Both sides are brought to ONE normal form: a 2-cell in the box of the word, then the closing of the base word at `P ⊙ (N ⊙ M)`.

LEFT.
1. `ShadowEvents.shMap_sinkCell` (at the sink 2-cell `bigSqSnkNu d M`, `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) and
   `ShadowEvents.shPassSnk_natural_box` (at the passenger `M`; both lemmas in
   `Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural`): the removal `d.triangle.inv` of the zigzag, a 2-cell of the
   box, is carried to the front past the sink 2-cell and the passenger.
2. `tgtCloseSinkPass d (P ⊙ N) M` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseProof`; the proposition
   `TgtCloseSinkPass` of `Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseClose`): the passenger `M` out of the box and the
   sink 2-cell are the closing of the base word at `(P ⊙ N) ⊙ M`.
3. `bigSqBaseClose_natural d` at the associator `a_{P,N,M}` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseNatural`):
   the closing of the base word is natural in the box.

RIGHT.
4. `ShadowEvents.shMap_sourceCell` (at the re-bracketing of the source) and `ShadowEvents.shPassSrc_natural_box` (at the passenger
   `P`; both in `Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseNatural`): the removal of the zigzag is carried to the
   front.
5. `tgtCloseSourcePass d P (N ⊙ M)` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseProof`; the proposition
   `TgtCloseSourcePass`): the passenger `P` out of the box into the source and the re-bracketing are the closing of the base word
   at `P ⊙ (N ⊙ M)`.

BOX.
6. The two box 2-cells agree by coherence — the formal lemma `targetPassengersTgt_box_abs` (any bicategory): the two ways to remove a 2-cell
   `t : T ⟶ 𝟙` from `P ⊙ (T ⊙ (N ⊙ M))` — under the box map of the word, which respects composition
   (`ShadowEvents.shMap_comp`, `Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural`).

The chase of the seven facts is the formal lemma `targetPassengersTgt_chase` (any category: the associativity of composition and the
cancellation of isomorphisms). The 2-cell `d.triangle.inv` occurs once on each side, at the same place.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the statement module types the proposition; `targetPassengersTgt_box_abs`
holds in any bicategory, `targetPassengersTgt_chase` in any category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas -/

/-- The chase of `TargetPassengersTgt` (any category): both sides equal `m0 ≫ mθM ≫ mα ≫ cl` (resp. `r1 ≫ r2 ≫ mPθ ≫ cl`). Only the
associativity of `≫` and the cancellation of isomorphisms are used. -/
theorem targetPassengersTgt_chase {C : Type*} [Category C] {W0 W1 W2 W3 W4 W5 W6 W7 V1 V2 V3 V4 V5 V6 V7 Z Z1 U1 : C}
    {m0 : W0 ⟶ W1} {ps0 : W2 ≅ W1} {sk0 : W2 ⟶ W3} {mD : W3 ⟶ W4} {nuo : W4 ⟶ W5} {seamL : W5 ⟶ Z1}
    {eα : Z1 ⟶ Z}
    {mS : W2 ⟶ W6} {sk1 : W6 ⟶ W4} {ps1 : W6 ≅ W7} {mθM : W1 ⟶ W7} {cl1 : W7 ⟶ Z1} {mα : W7 ⟶ U1} {cl : U1 ⟶ Z}
    {r1 : W0 ⟶ V1} {r2 : V1 ⟶ V2} {pr0 : V3 ≅ V2} {aw0 : V3 ⟶ V4} {mlo : V4 ⟶ V5} {sa : V5 ⟶ V6}
    {seamR : V6 ⟶ Z}
    {mW : V3 ⟶ V7} {aw1 : V7 ⟶ V5} {pr1 : V7 ≅ U1} {mPθ : V2 ⟶ U1}
    (hSK : mS ≫ sk1 = sk0 ≫ mD) (hPS : mS ≫ ps1.hom = ps0.hom ≫ mθM)
    (hT1 : ps1.inv ≫ sk1 ≫ nuo ≫ seamL = cl1) (hCN : mα ≫ cl = cl1 ≫ eα)
    (hSC : mW ≫ aw1 = aw0 ≫ mlo) (hPR : mW ≫ pr1.hom = pr0.hom ≫ mPθ)
    (hT2 : pr1.inv ≫ aw1 ≫ sa ≫ seamR = cl)
    (hbox : m0 ≫ mθM ≫ mα = r1 ≫ r2 ≫ mPθ) :
    m0 ≫ ps0.inv ≫ sk0 ≫ (mD ≫ nuo ≫ seamL) ≫ eα = r1 ≫ r2 ≫ pr0.inv ≫ aw0 ≫ mlo ≫ sa ≫ seamR := by
  have hPS' : ps0.inv ≫ mS = mθM ≫ ps1.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hPS]
  have hPR' : pr0.inv ≫ mW = mPθ ≫ pr1.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hPR]
  have eL : m0 ≫ ps0.inv ≫ sk0 ≫ (mD ≫ nuo ≫ seamL) ≫ eα = m0 ≫ mθM ≫ mα ≫ cl := by
    simp only [Category.assoc]
    rw [← reassoc_of% hSK, reassoc_of% hPS', reassoc_of% hT1, ← hCN]
  have eR : r1 ≫ r2 ≫ pr0.inv ≫ aw0 ≫ mlo ≫ sa ≫ seamR = r1 ≫ r2 ≫ mPθ ≫ cl := by
    rw [← reassoc_of% hSC, reassoc_of% hPR', hT2]
  rw [eL, eR, reassoc_of% hbox]

/-- The box identity of `TargetPassengersTgt` (any bicategory): the two ways to remove `t : T ⟹ 1` from `P ⊙ (T ⊙ (N ⊙ M))` agree —
coherence. -/
theorem targetPassengersTgt_box_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} {P T N M : a ⟶ a} (t : T ⟶ 𝟙 a) :
    (P ◁ (α_ T N M).inv ≫ (α_ P (T ≫ N) M).inv) ≫ (P ◁ (t ▷ N ≫ (λ_ N).hom)) ▷ M ≫ (α_ P N M).hom =
      (ρ_ P).inv ▷ (T ≫ (N ≫ M)) ≫ (α_ P (𝟙 a) (T ≫ (N ≫ M))).hom ≫
        P ◁ ((λ_ (T ≫ (N ≫ M))).hom ≫ t ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom) := by
  bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The two target readings of the base word agree** — `TargetPassengersTgt d M N P` holds. Steps (module docstring):
`shMap_sinkCell`, `shPassSnk_natural_box`, `tgtCloseSinkPass` (the modification axiom of the syllepsis at `(M, U_{A*})` and Stay's
symmetry axiom at `(A, A*)`), `bigSqBaseClose_natural` on the left; `shMap_sourceCell`, `shPassSrc_natural_box`, `tgtCloseSourcePass`
on the right; `targetPassengersTgt_box_abs` in the box. The 2-cell `d.triangle.inv` occurs once on each side. -/
theorem targetPassengersTgt : TargetPassengersTgt d M N P := by
  have hSK := ShadowEvents.shMap_sinkCell ((bigSqEvBase d).withSink ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) (bigSqSnkNu d M).hom
    (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom))
  have hPS := ShadowEvents.shPassSnk_natural_box (bigSqEvBase d) M (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom))
  have hT1 := tgtCloseSinkPass d (P ≫ N) M
  unfold TgtCloseSinkPass at hT1
  have hCN := bigSqBaseClose_natural d (α_ P N M).hom
  have hSC := ShadowEvents.shMap_sourceCell
    ((bigSqEvBase d).withSource ((bigSqEvBase d).coev ≫ (P ⊗ₘ 𝟙 d.dual)))
    (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).hom
    ((λ_ ((lowerEvents d).T ≫ (N ≫ M))).hom ≫ d.triangle.inv ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom)
  have hPR := ShadowEvents.shPassSrc_natural_box (bigSqEvBase d) P
    ((λ_ ((lowerEvents d).T ≫ (N ≫ M))).hom ≫ d.triangle.inv ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom)
  have hT2 := tgtCloseSourcePass d P (N ≫ M)
  unfold TgtCloseSourcePass at hT2
  unfold TargetPassengersTgt bigSqTgtPassLeft bigSqTgtPassRight bigSqRemTail
  refine targetPassengersTgt_chase hSK hPS hT1 hCN hSC hPR hT2 ?hbox
  case hbox =>
    simp only [← ShadowEvents.shMap_comp]
    exact congrArg (ShadowEvents.shMap (bigSqEvBase d)) (targetPassengersTgt_box_abs d.triangle.inv)

end TwoDualizableData

end Cattrace
