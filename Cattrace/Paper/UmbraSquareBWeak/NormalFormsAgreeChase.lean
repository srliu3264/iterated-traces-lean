import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.LeftBridgeParts
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The chase: the two normal forms agree, from five named propositions

Five theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN2, 2026-12-02). The module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its last three theorems bind; `bigSq_chase_box` holds in any bicategory and
`bigSq_normalFormsAgree_chase` for any functor between categories. Data: `d : TwoDualizableData A`, `M N P : A ⟶ A`.

`NormalFormsAgree d M N P` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`) says that the two normal forms of the two sides of
`big_square_weak` agree: `⟨⟨bigSqSrcCompare d M N P⟩ ≫ rightNormalForm d M N P ≫ ⟨a_{P,N,M}⟩⟩ = leftNormalForm d M N P`. The main theorem
derives it from the five propositions of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`:

`normalFormsAgree_of_chase : LeftSecondMerger d M N P → SaddleExchange d M P → FramesAgreeSrc d M N P → RightPullback d M N P →
TargetPassengers d M N P → NormalFormsAgree d M N P`.

The chase, from the left normal form to the right one (the cells are those of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`):
`LeftSecondMerger` replaces the last three cells of the left normal form by the scalar box carried past `M`, `bigSqOpenLo d P` and
`bigSqOmegaL d M N P`; `TargetPassengers` replaces `bigSqOmegaL` by `bigSqCurlBr`, the transfer at the sink `lambdaEshRest d M`, `bigSqRemTail` and
`⟨a_{P,N,M}⟩⟩`; the box identity below turns the 2-cells of boxes so obtained into `bigSqMidBox d M N P` followed by `N ◁ bigSqRho d M P`;
`RightPullback` replaces `bigSqRho`, that transfer and `bigSqRemTail` by the transfer at the sink `C*`, `bigSqNuTgt` inverted and the last
four cells of the right normal form; `FramesAgreeSrc` replaces the head and rotation of the left normal form, `bigSqMidBox` and the
transfer by the re-bracketing, the head and rotation of the right normal form and `bigSqNuTgt`, which cancels its inverse.

* `bigSq_chase_box` — the box identity in any bicategory, with one letter for each box and each 2-cell: from
  `mg = l⁻¹ ≫ ts ▷ Z_F ≫ mf` (the merger inside the box is the insertion followed by the merger in the frame), `tsi ≫ ts = 1`, the
  equation of the saddle exchange and `tzh ≫ drop = tsi`, two 2-cells of boxes behind `N` agree. Proof: the tactic `bicategory`, the
  naturality of the left unitor and one use of the interchange law (`whisker_exchange`).
* `bigSq_normalFormsAgree_chase` — the assembly for any functor `F`, from six equations.
* `bigSqDropBr_comp : ((bigSqTStarIso d).hom ≫ (upperEvents d).zigzagIso.hom) ≫ bigSqDropBr d = d.triangleStarInv`.
* `bigSqBox_of_saddleExchange : SaddleExchange d M P →` (`bigSqMergeFrame d (genSink d P)` in the frame, the scalar box past `M`,
  `bigSqOpenLo d P`, `bigSqCurlBr d P M`, all behind `N`) `= bigSqMidBox d M N P ≫ N ◁ bigSqRho d M P`. Proof: `bigSq_chase_box` at
  `bigSqMerge_eq_insert_mergeFrame` (`Cattrace.Paper.UmbraSquareBWeak.LeftBridgeParts`),
  `d.triangleStarInv_comp_triangleStar` (`Cattrace.Bicategory.Monoidal.TriangleStar`), the hypothesis and `bigSqDropBr_comp`.
* `normalFormsAgree_of_chase` — `bigSq_normalFormsAgree_chase` at the functor `d.sh`, with the five hypotheses, `(bigSqNuTgt d M N P).hom_inv_id` and
  `bigSqBox_of_saddleExchange`.

**Source.** No document states it. It is the chase of the direct route for the weak big square: beside the five hypotheses it uses
one proved identity of the merger, the functoriality of `d.sh` and the axioms of a bicategory.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **The box identity of the chase**, in any bicategory. Data: boxes `N, T*, Z_F, M, P, Z°, Z^b, Z^b₂, Z°₂, J, S₁ : a ⟶ a`; the merger
in the frame `mf : T* ⊙ Z_F ⟹ S₁` and the merger `mg : Z_F ⟹ S₁` with step 1 (`mg = l⁻¹ ; (△* ▷ Z_F) ; mf`), `(△*)⁻¹ ; △* = 1`;
`cross`, `openLo`, `curl′_br`, `ζ₂`, `curl`, `xiBA` with the equation of the saddle exchange (`hSX`);
a 2-cell `T* ⟹ Z^b` and a removal `drop : Z^b ⟹ 1` composing to
`(△*)⁻¹`. Then the two 2-cells of boxes behind `N` agree. -/
theorem bigSq_chase_box {B' : Type u} [Bicategory.{w, v} B'] {a : B'}
    {N Ts Zf M P Zu Zb Zb2 Zu2 J S1 : a ⟶ a}
    (mf : Ts ≫ Zf ⟶ S1) (mg : Zf ⟶ S1) (ts : 𝟙 a ⟶ Ts) (tsi : Ts ⟶ 𝟙 a)
    (hts : tsi ≫ ts = 𝟙 Ts)
    (hstep1 : mg = (λ_ Zf).inv ≫ ts ▷ Zf ≫ mf)
    (cr : S1 ≫ M ⟶ M ≫ S1) (ol : S1 ⟶ J) (cb : M ≫ J ≅ Zb2 ≫ P) (z2 : Zu2 ≅ Zb2)
    (curl : Zf ≫ M ⟶ P ≫ Zu) (xb : P ≫ Zu ⟶ Zu2 ≫ P)
    (hSX : (mg ▷ M ≫ cr ≫ M ◁ ol) ≫ cb.hom ≫ z2.inv ▷ P = curl ≫ xb)
    (tzh : Ts ⟶ Zb) (drop : Zb ⟶ 𝟙 a) (hdrop : tzh ≫ drop = tsi) :
    ((α_ N Ts (Zf ≫ M)).hom ≫ N ◁ ((α_ Ts Zf M).inv ≫ mf ▷ M)) ≫ N ◁ cr ≫ N ◁ (M ◁ ol) ≫ N ◁ cb.hom =
      ((α_ N Ts (Zf ≫ M)).hom ≫ N ◁ (tzh ▷ (Zf ≫ M) ≫ Zb ◁ curl)) ≫
        N ◁ (drop ▷ (P ≫ Zu) ≫ (λ_ (P ≫ Zu)).hom ≫ xb ≫ z2.hom ▷ P) := by
  have hmf : mf = tsi ▷ Zf ≫ (λ_ Zf).hom ≫ mg := by
    rw [hstep1]
    simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hts, id_whiskerRight, Category.id_comp]
  have key : mg ▷ M ≫ cr ≫ M ◁ ol ≫ cb.hom = curl ≫ xb ≫ z2.hom ▷ P := by
    have h := congrArg (fun t => t ≫ z2.hom ▷ P) hSX
    simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id] at h
    exact h
  have inner : (α_ Ts Zf M).inv ≫ mf ▷ M ≫ cr ≫ M ◁ ol ≫ cb.hom =
      tzh ▷ (Zf ≫ M) ≫ Zb ◁ curl ≫ drop ▷ (P ≫ Zu) ≫ (λ_ (P ≫ Zu)).hom ≫ xb ≫ z2.hom ▷ P := by
    rw [hmf]
    calc (α_ Ts Zf M).inv ≫ (tsi ▷ Zf ≫ (λ_ Zf).hom ≫ mg) ▷ M ≫ cr ≫ M ◁ ol ≫ cb.hom
        = ((α_ Ts Zf M).inv ≫ (tsi ▷ Zf) ▷ M ≫ (λ_ Zf).hom ▷ M) ≫ (mg ▷ M ≫ cr ≫ M ◁ ol ≫ cb.hom) := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = (tsi ▷ (Zf ≫ M) ≫ (λ_ (Zf ≫ M)).hom) ≫ (curl ≫ xb ≫ z2.hom ▷ P) := by
          rw [key]
          congr 1
          bicategory
      _ = ((tzh ≫ drop) ▷ (Zf ≫ M) ≫ (λ_ (Zf ≫ M)).hom) ≫ (curl ≫ xb ≫ z2.hom ▷ P) := by rw [hdrop]
      _ = tzh ▷ (Zf ≫ M) ≫ (drop ▷ (Zf ≫ M) ≫ 𝟙 a ◁ curl) ≫ (λ_ (P ≫ Zu)).hom ≫ xb ≫ z2.hom ▷ P := by
          simp only [comp_whiskerRight, Category.assoc, leftUnitor_naturality_assoc]
      _ = _ := by
          rw [← whisker_exchange]
          simp only [Category.assoc]
  calc ((α_ N Ts (Zf ≫ M)).hom ≫ N ◁ ((α_ Ts Zf M).inv ≫ mf ▷ M)) ≫ N ◁ cr ≫ N ◁ (M ◁ ol) ≫ N ◁ cb.hom
      = (α_ N Ts (Zf ≫ M)).hom ≫ N ◁ ((α_ Ts Zf M).inv ≫ mf ▷ M ≫ cr ≫ M ◁ ol ≫ cb.hom) := by
        simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [inner]
        simp only [whiskerLeft_comp, Category.assoc]

/-- **The assembly of the chase**, for any functor `F : D ⥤ C` (here `⟨−⟩ = d.sh`, `D = B(A, A)`, `C = B(I, I)`):
from the equations of `LeftSecondMerger`, `TargetPassengers`, `FramesAgreeSrc`, `RightPullback`,
`nuOpen ; nuOpen⁻¹ = 1` and the box identity, the two normal forms agree. -/
theorem bigSq_normalFormsAgree_chase {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {x0 x1 y4 y5 z z' w v v' r1 r2 r3' : C} {b2 b3 b4 b5 b6 b7 : D} {x0' x1' : C}
    {pre : x0 ⟶ x1} {gL : x1 ⟶ F.obj b2} {u3 : b2 ⟶ b3} {l4 : F.obj b3 ⟶ y4} {l5 : y4 ⟶ y5} {l6 : y5 ⟶ z}
    {c1 : b3 ⟶ b4} {c2 : b4 ⟶ b5} {Ω : F.obj b5 ⟶ z}
    {k : b5 ⟶ b6} {X' : F.obj b6 ⟶ w} {tl : w ⟶ z'} {a : z' ⟶ z}
    {mm : b2 ⟶ b7} {X0 : F.obj b7 ⟶ v} {S : x0 ⟶ x0'} {pre' : x0' ⟶ x1'} {gR : x1' ⟶ v'} {hT : v' ⟶ v} {hTi : v ⟶ v'}
    {q3 : v' ⟶ r1} {q4 : r1 ⟶ r2} {q5 : r2 ⟶ r3'} {q6 : r3' ⟶ z'} {r : b7 ⟶ b6}
    (hT2 : l4 ≫ l5 ≫ l6 = F.map c1 ≫ F.map c2 ≫ Ω)
    (hTGT : F.map k ≫ X' ≫ tl ≫ a = Ω)
    (hMID : pre ≫ gL ≫ F.map mm ≫ X0 = S ≫ pre' ≫ gR ≫ hT)
    (hX : X0 ≫ hTi ≫ q3 ≫ q4 ≫ q5 ≫ q6 = F.map r ≫ X' ≫ tl)
    (hinv : hT ≫ hTi = 𝟙 v')
    (hbox : u3 ≫ c1 ≫ c2 ≫ k = mm ≫ r) :
    S ≫ (pre' ≫ gR ≫ q3 ≫ q4 ≫ q5 ≫ q6) ≫ a = pre ≫ gL ≫ F.map u3 ≫ l4 ≫ l5 ≫ l6 := by
  have hb : F.map u3 ≫ F.map c1 ≫ F.map c2 ≫ F.map k = F.map mm ≫ F.map r := by
    simp only [← Functor.map_comp, hbox]
  calc S ≫ (pre' ≫ gR ≫ q3 ≫ q4 ≫ q5 ≫ q6) ≫ a
      = (S ≫ pre' ≫ gR ≫ hT) ≫ hTi ≫ q3 ≫ q4 ≫ q5 ≫ q6 ≫ a := by
        simp only [Category.assoc, reassoc_of% hinv]
    _ = pre ≫ gL ≫ F.map mm ≫ (X0 ≫ hTi ≫ q3 ≫ q4 ≫ q5 ≫ q6) ≫ a := by
        rw [← hMID]; simp only [Category.assoc]
    _ = pre ≫ gL ≫ (F.map mm ≫ F.map r) ≫ X' ≫ tl ≫ a := by
        rw [hX]; simp only [Category.assoc]
    _ = pre ≫ gL ≫ F.map u3 ≫ F.map c1 ≫ F.map c2 ≫ (F.map k ≫ X' ≫ tl ≫ a) := by
        rw [← hb]; simp only [Category.assoc]
    _ = pre ≫ gL ≫ F.map u3 ≫ l4 ≫ l5 ≫ l6 := by
        rw [hTGT, ← hT2]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The removal of the braided zigzag undoes its insertion: `(T* ≅ Z°(E*, C*) ; ζ(E*, C*)) ; bigSqDropBr = (△*_A)⁻¹`. -/
theorem bigSqDropBr_comp :
    ((bigSqTStarIso d).hom ≫ (upperEvents d).zigzagIso.hom) ≫ bigSqDropBr d = d.triangleStarInv := by
  simp only [bigSqDropBr, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The box identity of the chase at the cells of the two normal forms**: behind `N`,
`(merger A in the frame ; cross ; openLo ; curl′_br) = midBox ; ρ` — from step 1 (`bigSqMerge_eq_insert_mergeFrame`) and `SaddleExchange`. -/
theorem bigSqBox_of_saddleExchange (hSX : SaddleExchange d M P) :
    ((α_ N d.TStar ((genSinkEvents d P).T ≫ M)).hom ≫
          N ◁ ((α_ d.TStar ((genSinkEvents d P).T) M).inv ≫ bigSqMergeFrame d (genSink d P) ▷ M)) ≫
        N ◁ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom ≫ N ◁ (M ◁ bigSqOpenLo d P) ≫
        N ◁ (bigSqCurlBr d P M).hom =
      bigSqMidBox d M N P ≫ N ◁ bigSqRho d M P :=
  bigSq_chase_box (N := N) (bigSqMergeFrame d (genSink d P)) (bigSqMerge d (genSink d P)) d.triangleStar d.triangleStarInv
    d.triangleStarInv_comp_triangleStar (bigSqMerge_eq_insert_mergeFrame d (genSink d P))
    (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom (bigSqOpenLo d P) (bigSqCurlBr d P M)
    (upperEventsSnk d (lambdaEshRest d M)).zigzagIso (bigSqCurl d P M).hom (bigSqXiBA d P M) hSX
    ((bigSqTStarIso d).hom ≫ (upperEvents d).zigzagIso.hom) (bigSqDropBr d) (bigSqDropBr_comp d)

/-- **THE CHASE**: `NormalFormsAgree` (the two normal forms agree) follows from the five
statements `LeftSecondMerger`, `SaddleExchange`, `FramesAgreeSrc`, `RightPullback` and
`TargetPassengers` — by `bigSqMerge_eq_insert_mergeFrame`, the functoriality of `⟨−⟩` and the axioms of a bicategory. -/
theorem normalFormsAgree_of_chase (hT2 : LeftSecondMerger d M N P) (hSX : SaddleExchange d M P)
    (hMID : FramesAgreeSrc d M N P) (hX : RightPullback d M N P) (hTGT : TargetPassengers d M N P) :
    NormalFormsAgree d M N P :=
  bigSq_normalFormsAgree_chase d.sh hT2 hTGT hMID hX (bigSqNuTgt d M N P).hom_inv_id (bigSqBox_of_saddleExchange d M N P hSX)

end TwoDualizableData

end Cattrace
