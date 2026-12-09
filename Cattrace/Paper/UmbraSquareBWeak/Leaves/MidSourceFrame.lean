import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Paper.UmbraSquareBWeak.RightBridgeParts
import Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpen
import Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenNatural
import Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenProof
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.RightHalf

/-!
# The source frames agree: `MidSourceFrame`, for every conversion `μK`

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02). `d : TwoDualizableData A`, `M N P : A ⟶ A`, and
`μK : b_{A*,A} ⊙ d.coevDual ≅ (U_{A*} ⊗ (bigSqEvK d).T) ⊙ d.ev` an ARBITRARY isomorphism.

* `midSourceFrame d M N P μK : MidSourceFrame d M N P μK` — the proposition of `Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`,
  unchanged. With `T = (lowerEvents d).T`, on `d.csh.obj ((M ≫ (T ≫ (N ≫ d.TStar))) ≫ P)`: the head `kappaCshHead` followed by the frame
  `bigSqMidA1 d M N P μK` equals `d.csh.map (bigSqSrcCompare d M N P)`, the head in its source form `kappaCshHeadUp`, the zigzag
  isomorphism `(upperEvents d).zigzagIso` in the box, `nuOpen`, the frame `bigSqMidA2 d M N P μK` and the shadow of a re-bracketing.
* `midSourceFrame_chase` — the chase, over an arbitrary category: from twelve equations between composites both sides equal one
  normal form; only the associativity of composition is used.
* `midSourceFrame_box_abs` — the box identity, over an arbitrary bicategory (Mathlib only): a re-bracketing with `u`, then `ζ`, on `Ts`,
  followed by `β` on `P ⊙ K`, is `β` followed by `u ; ζ`; one interchange.

**The class.** `midSourceFrame` binds `SymmetricMonoidalBicategoryWeak`.

**Proof.** With `X = M ≫ (T ≫ (N ≫ d.TStar))` and `K = (bigSqEvK d).T`, both sides are brought to the normal form "the opening
`bigSqCshOpen d (X ≫ P)` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpen`), `μK` at the sink, the passenger `K` into the box
(`shPassSnk`), the shadow of a 2-cell of boxes". The hypotheses of the chase are:

* on the left — the definition of `bigSqMuF`; `shPassSnk_natural_passenger` at `bigSqBeta2 d P`, `shPassSnk_comp` at `P`, `K`,
  `shPassSnk_natural_sink` at `μK` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural`); `cshOpenSinkPass d X P`
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenProof`);
* on the right — `kappaCshHeadUp_natural_right` (`Cattrace.Paper.UmbraSquareBWeak.RightBridgeParts`) at the zigzag isomorphism
  in the box; `cshOpenSourcePass` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenProof`); `bigSqCshOpen_natural`, twice
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenNatural`); `shMap_comp`, `shMap_sinkCell` at `μK` and
  `shPassSnk_natural_box` at `K` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural`);
* in the box — `midSourceFrame_box_abs` at `bigSqTStarIso d`, `(upperEvents d).zigzagIso`, `bigSqBeta2 d P`, under the shadow of the events
  `lowerEvents d` (`shMap_comp`).

**Source.** No document states it; it is used in the assembly of the route (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas -/

/-- The chase of `MidSourceFrame` (any category): both sides equal `opn ≫ s2' ≫ psK ≫ mα ≫ mβ ≫ m1 ≫ m2`. Only the associativity of
`≫` is used. -/
theorem midSourceFrame_chase {C : Type*} [Category C]
    {Z0 L1 L2 L3 L4 L5 L6 L7 E0 E0' E1 E3 F6 F : C}
    {head : Z0 ⟶ L1} {s : L1 ⟶ L5} {s1 : L1 ⟶ L2} {s2 : L2 ⟶ L3} {s3 : L3 ⟶ L4} {s4 : L4 ⟶ L5} {psQ : L5 ⟶ L6}
    {m1 : L6 ⟶ F6} {m2 : F6 ⟶ F}
    {psPK : L4 ⟶ L7} {mβ : L7 ⟶ L6} {psP' : L3 ⟶ E1} {psK : E1 ⟶ E3} {mα : E3 ⟶ L7}
    {psP : L2 ⟶ E0} {s2' : E0 ⟶ E1} {opn : Z0 ⟶ E0}
    {R0 R0' R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 : C}
    {cσ : Z0 ⟶ R0} {headUp : R0 ⟶ R1} {mφ : R1 ⟶ R2} {nu : R2 ⟶ R3} {mfin : R10 ⟶ F}
    {src : R3 ⟶ R4} {psrc : R4 ⟶ R5} {ma : R5 ⟶ R6} {t2 : R6 ⟶ R7} {psK' : R7 ⟶ R8} {mb1 : R8 ⟶ R9}
    {mb2 : R9 ⟶ R10}
    {cφ : R0 ⟶ R0'} {headUp' : R0' ⟶ R2} {opn' : R0' ⟶ R5} {opn1 : R0 ⟶ E0'}
    {mσ : E0 ⟶ E0'} {mφ' : E0' ⟶ R5} {mθ : E0 ⟶ R6} {mθs : E1 ⟶ R7} {mθK : E3 ⟶ R8}
    (hs : s = s1 ≫ s2 ≫ s3 ≫ s4)
    (hC1 : head ≫ s1 ≫ psP = opn) (hP4 : s2 ≫ psP' = psP ≫ s2') (hP3 : s3 ≫ psPK = psP' ≫ psK ≫ mα)
    (hP2 : s4 ≫ psQ = psPK ≫ mβ)
    (hN6 : headUp ≫ mφ = cφ ≫ headUp') (hR1 : headUp' ≫ nu ≫ src ≫ psrc = opn')
    (hN7a : cσ ≫ opn1 = opn ≫ mσ) (hN7b : cφ ≫ opn' = opn1 ≫ mφ') (hθ : mσ ≫ mφ' ≫ ma = mθ)
    (hP5 : mθ ≫ t2 = s2' ≫ mθs) (hP1 : mθs ≫ psK' = psK ≫ mθK)
    (hbox : mθK ≫ mb1 ≫ mb2 ≫ mfin = mα ≫ mβ ≫ m1 ≫ m2) :
    head ≫ s ≫ psQ ≫ m1 ≫ m2 =
      cσ ≫ headUp ≫ mφ ≫ nu ≫ (src ≫ psrc ≫ ma ≫ t2 ≫ psK' ≫ mb1 ≫ mb2) ≫ mfin := by
  subst hs
  have eL : head ≫ (s1 ≫ s2 ≫ s3 ≫ s4) ≫ psQ ≫ m1 ≫ m2 = opn ≫ s2' ≫ psK ≫ mα ≫ mβ ≫ m1 ≫ m2 := by
    simp only [Category.assoc]
    rw [reassoc_of% hP2, reassoc_of% hP3, reassoc_of% hP4, reassoc_of% hC1]
  have eR : cσ ≫ headUp ≫ mφ ≫ nu ≫ (src ≫ psrc ≫ ma ≫ t2 ≫ psK' ≫ mb1 ≫ mb2) ≫ mfin =
      opn ≫ s2' ≫ psK ≫ mα ≫ mβ ≫ m1 ≫ m2 := by
    simp only [Category.assoc]
    rw [reassoc_of% hN6, reassoc_of% hR1, reassoc_of% hN7b, reassoc_of% hN7a, reassoc_of% hθ, reassoc_of% hP5,
      reassoc_of% hP1, hbox]
  rw [eL, eR]

/-- The box identity of `MidSourceFrame` (any bicategory): the re-bracketing with `u` then `ζ` on `Ts`, followed by `β` on `P ⊙ K`, is
`β` followed by `u ; ζ` — one interchange and coherence. -/
theorem midSourceFrame_box_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} {M T N Ts Tu Th P K Q : a ⟶ a}
    (u : Ts ⟶ Tu) (ζ : Tu ⟶ Th) (β : P ≫ K ⟶ Q) :
    ((α_ M (T ≫ (N ≫ Ts)) P).hom ≫ M ◁ ((α_ T N Ts).inv ▷ P ≫ (α_ (T ≫ N) Ts P).hom ≫ (T ≫ N) ◁ (u ▷ P)) ≫
        M ◁ ((T ≫ N) ◁ (ζ ▷ P)) ≫ (α_ M (T ≫ N) (Th ≫ P)).inv) ▷ K ≫
      ((α_ (M ≫ (T ≫ N)) (Th ≫ P) K).hom ≫ (M ≫ (T ≫ N)) ◁ (α_ Th P K).hom) ≫
      (M ≫ (T ≫ N)) ◁ (Th ◁ β) ≫
      ((α_ M (T ≫ N) (Th ≫ Q)).hom ≫ M ◁ (α_ T N (Th ≫ Q)).hom) =
    (α_ (M ≫ (T ≫ (N ≫ Ts))) P K).hom ≫ (M ≫ (T ≫ (N ≫ Ts))) ◁ β ≫
      ((α_ M (T ≫ (N ≫ Ts)) Q).hom ≫ M ◁ (α_ T (N ≫ Ts) Q).hom) ≫
      M ◁ (T ◁ ((α_ N Ts Q).hom ≫ N ◁ ((u ≫ ζ) ▷ Q))) := by
  calc _ = 𝟙 _ ⊗≫ M ◁ (T ◁ (N ◁ ((u ≫ ζ) ▷ (P ≫ K) ≫ Th ◁ β))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ M ◁ (T ◁ (N ◁ (Ts ◁ β ≫ (u ≫ ζ) ▷ Q))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)
  (μK : braid d.dual A ≫ d.coevDual ≅ (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)

/-- **The source frames agree** — `MidSourceFrame d M N P μK` holds for every isomorphism `μK`. Steps (module docstring):
`cshOpenSinkPass` (the modification axiom of the syllepsis at `(P, U_{A*})`), `shPassSnk_natural_sink`, `shPassSnk_comp`,
`shPassSnk_natural_passenger` on the left; `kappaCshHeadUp_natural_right`, `cshOpenSourcePass`, `bigSqCshOpen_natural`,
`shMap_sinkCell`, `shPassSnk_natural_box` on the right; `midSourceFrame_box_abs` in the box. -/
theorem midSourceFrame : MidSourceFrame d M N P μK := by
  have hC1 := cshOpenSinkPass d (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) P
  unfold CshOpenSinkPass at hC1
  have hP4 := ShadowEvents.shPassSnk_natural_sink (bigSqEvK d) μK.hom P (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar)))
  have hP3 := ShadowEvents.shPassSnk_comp (lowerEvents d) P (bigSqEvK d).T (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar)))
  have hP2 := ShadowEvents.shPassSnk_natural_passenger (lowerEvents d) (bigSqBeta2 d P).hom
    (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar)))
  have hN6 := (kappaCshHeadUp_natural_right d M
    (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P)).hom).symm
  have hR1 := cshOpenSourcePass d M ((d.T ≫ N) ≫ ((upperEvents d).braided.T ≫ P))
  unfold CshOpenSourcePass at hR1
  have hN7a := bigSqCshOpen_natural d (bigSqSrcCompare d M N P)
  have hN7b := bigSqCshOpen_natural d
    (M ◁ (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P)).hom)
  have hθ := ShadowEvents.shMap_comp (bigSqEvK d) (bigSqSrcCompare d M N P)
    (M ◁ (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P)).hom ≫
      (α_ M (d.T ≫ N) ((upperEvents d).braided.T ≫ P)).inv)
  rw [ShadowEvents.shMap_comp (bigSqEvK d)
    (M ◁ (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P)).hom)] at hθ
  have hP5 := ShadowEvents.shMap_sinkCell (bigSqEvK d) μK.hom
    (bigSqSrcCompare d M N P ≫ M ◁ (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P)).hom ≫
      (α_ M (d.T ≫ N) ((upperEvents d).braided.T ≫ P)).inv)
  have hP1 := ShadowEvents.shPassSnk_natural_box (lowerEvents d) (bigSqEvK d).T
    (bigSqSrcCompare d M N P ≫ M ◁ (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P)).hom ≫
      (α_ M (d.T ≫ N) ((upperEvents d).braided.T ≫ P)).inv)
  unfold MidSourceFrame bigSqMidA1 bigSqMidA2
  refine midSourceFrame_chase ?hs hC1 hP4 hP3 hP2 hN6 hR1 hN7a hN7b hθ.symm hP5 hP1 ?hbox
  case hs =>
    simp only [bigSqShSinkIso, bigSqMuF, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  case hbox =>
    have key := midSourceFrame_box_abs (M := M) (T := (lowerEvents d).T) (N := N) (P := P) (K := (bigSqEvK d).T)
      (bigSqTStarIso d).hom (upperEvents d).zigzagIso.hom (bigSqBeta2 d P).hom
    simp only [ShadowEvents.shMapIso_hom, ← ShadowEvents.shMap_comp]
    refine congrArg (ShadowEvents.shMap (lowerEvents d)) ?_
    simpa only [bigSqSrcCompare, bigSqBeta1, bigSqUps, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc] using key

end TwoDualizableData

end Cattrace
