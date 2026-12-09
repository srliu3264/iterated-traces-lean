import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.ScalarBoxNaturalUp
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural
import Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuKit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNu
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraMapsB

/-!
# The right tail frame `RightTailNuFrame`, from the square `ScBoxUpSwapNu` of the scalar box

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02). `d : TwoDualizableData A` and `M N P : A ⟶ A`.

* `rightTailNuFrame_of_scBoxUpSwapNu d M N P (h : ShadowEventsUpper.ScBoxUpSwapNu (upperEvents d) (shWord d M) P N) :
  RightTailNuFrame d M N P`. The conclusion is the proposition of `Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares`, unchanged. Its left
  side: `bigSqNuTgt d M N P` inverted, the upper shadow `d.dsh.map` of a 2-cell of boxes built from `bigSqMergeFrameUp d M`, the cell
  `Cattrace.ScalarBox.scBoxUp` that carries the scalar box `shWord d M` out of the upper word, the symmetry `β_` of the scalars `d.sh.obj M` and
  `d.dsh.obj (P ≫ N)`, and `d.lambdaEsh (P ≫ N) M`. Its right side: the lower shadow, at the braided events of `upperEvents d`, of a
  2-cell of boxes built from `bigSqMergeUp d M`, a re-bracketing, the cell `Cattrace.ScalarBox.scBox` that carries the scalar box out of the lower
  word, `shTailIso` inverted, the sink cell `bigSqSinkPC d M` (`ShadowEvents.shSinkMapSrc`) and `bigSqRemTail d M N P`. The hypothesis
  is the proposition of `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNu` at the upper events `upperEvents d`, the scalar
  `shWord d M` and the boxes `P`, `N`.
* `nuOpen_inv_tail d X M` — the tail: `((upperEvents d).nuOpen X)` inverted, whiskered by the scalar `shWord d M`, followed by
  `d.lambdaEsh X M` equals `shTailIso` inverted (the scalar read as the tail of the sink), the sink cell `bigSqSinkPC d M`, the
  inverse opening at the new sink, and the seam `bigSqSeam d X M`.
* `nuOpen_inv_tail_abs` — a formal lemma over an arbitrary bicategory (Mathlib only): an invertible `ν` before a 1-cell `cs` and a
  2-cell `ε : cs ⊙ co ⟶ 𝟙` act on disjoint letters. One interchange.
* `rightTailNuFrame_chase` — the chase, over an arbitrary category: six equations between composites give the equation of the statement.

**The class.** The statements about `d` bind `SymmetricMonoidalBicategoryWeak`.

**Proof.** Five steps, assembled by the chase. (1) The opening is natural in the box: `nuOpen_inv_shMap`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuKit`). (2) The hypothesis `h`. (3) The tail `nuOpen_inv_tail`: from
`lambdaEsh_eq_G1_seam` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) and `nuOpen_inv_tail_abs` at the syllepsis `ν_{A,A*}` and
the counit `d.coevCounit`. (4) The removal of the triangle `d.triangle` is carried to the front: `shMap_sinkCell`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural`) at `bigSqSinkPC d M`, and `shTailIso_natural_box`, `scBox_natural_right`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuKit`). (5) The box identity: `box_insert_remove_abs` of the same module at
`bigSqMergeUp_eq_insert_mergeFrameUp d M` (`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`), under the upper shadow
(`shMap_comp`).

**Source.** No document states it; it is used in the assembly of the route (a later module). The hypothesis follows from the
propositions `ScalarBoxNatSymmetry` and `ScBoxSeamCore` by `scBoxUpSwapNu_of_core`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

/-! ### Formal lemmas -/

/-- An invertible `ν` before a 1-cell `cs` and a 2-cell `ε : cs ≫ co ⟹ 𝟙` act on disjoint letters: `hNU`, `hNU'` the two removals
of `ν`, `hTL` three associators, `hK` the cell `ε` under them, `hG` the cell `ε` after the removal. -/
theorem nuOpen_inv_tail_abs {C : Type u} [Bicategory.{w, v} C] {i p q : C} {c0 : i ⟶ p} {b' : p ⟶ q} {fx : q ⟶ q} {b : q ⟶ p}
    {cs : q ⟶ i} {co : i ⟶ q} {n : q ⟶ i} {ν : b ≫ b' ≅ 𝟙 q} {ε : cs ≫ co ⟶ 𝟙 q}
    {NU : (c0 ≫ b') ≫ (fx ≫ (b ≫ (b' ≫ cs))) ⟶ c0 ≫ (b' ≫ (fx ≫ cs))}
    {NU' : (c0 ≫ b') ≫ (fx ≫ (b ≫ (b' ≫ n))) ⟶ c0 ≫ (b' ≫ (fx ≫ n))}
    {TL : ((c0 ≫ b') ≫ (fx ≫ (b ≫ (b' ≫ cs)))) ≫ (co ≫ n) ⟶ (c0 ≫ b') ≫ (fx ≫ (b ≫ ((b' ≫ cs) ≫ (co ≫ n))))}
    {Kc : (c0 ≫ b') ≫ (fx ≫ (b ≫ ((b' ≫ cs) ≫ (co ≫ n)))) ⟶ (c0 ≫ b') ≫ (fx ≫ (b ≫ (b' ≫ n)))}
    {G : (c0 ≫ (b' ≫ (fx ≫ cs))) ≫ (co ≫ n) ⟶ c0 ≫ (b' ≫ (fx ≫ n))}
    (hNU : NU = (α_ c0 b' (fx ≫ (b ≫ (b' ≫ cs)))).hom ≫
      c0 ◁ (b' ◁ (fx ◁ (((α_ b b' cs).inv ≫ ν.hom ▷ cs) ≫ (λ_ cs).hom))))
    (hNU' : NU' = (α_ c0 b' (fx ≫ (b ≫ (b' ≫ n)))).hom ≫
      c0 ◁ (b' ◁ (fx ◁ (((α_ b b' n).inv ≫ ν.hom ▷ n) ≫ (λ_ n).hom))))
    (hTL : TL = (α_ (c0 ≫ b') (fx ≫ (b ≫ (b' ≫ cs))) (co ≫ n)).hom ≫
      (c0 ≫ b') ◁ ((α_ fx (b ≫ (b' ≫ cs)) (co ≫ n)).hom ≫ fx ◁ (α_ b (b' ≫ cs) (co ≫ n)).hom))
    (hK : Kc = (c0 ≫ b') ◁ (fx ◁ (b ◁ ((α_ b' cs (co ≫ n)).hom ≫
      b' ◁ ((α_ cs co n).inv ≫ ε ▷ n ≫ (λ_ n).hom)))))
    (hG : G = 𝟙 _ ⊗≫ c0 ◁ (b' ◁ (fx ◁ (ε ▷ n))) ⊗≫ 𝟙 _) :
    NU ▷ (co ≫ n) ≫ G = TL ≫ Kc ≫ NU' := by
  subst hNU hNU' hTL hK hG
  calc _ = 𝟙 _ ⊗≫ c0 ◁ (b' ◁ (fx ◁ ((ν.hom ▷ (cs ≫ co) ≫ 𝟙 q ◁ ε) ▷ n))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (b' ◁ (fx ◁ (((b ≫ b') ◁ ε ≫ ν.hom ▷ 𝟙 q) ▷ n))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- The chase of `RightTailNuFrame`, in any category: `h15` steps 1 and 5, `h2` the hypothesis `ScBoxUpSwapNu`, `h3` the tail, `h4a`,
`h4b`, `h4c` step 4 (the steps of the module docstring). -/
theorem rightTailNuFrame_chase {C : Type u} [Category.{v} C] {W0 W1 W2 W3 W4 W5 Z V1 V2 V3 V4 V5 V6 V7 U3 U4 U5 : C}
    {a1 : W0 ⟶ W1} {a2 : W1 ⟶ W2} {a3 : W2 ⟶ W3} {SU : W3 ⟶ W4} {β : W4 ⟶ W5} {le : W5 ⟶ Z}
    {b1 : W0 ⟶ V1} {b2 : V1 ⟶ V2} {SB' : V2 ⟶ V3} {t' : V3 ⟶ V4} {k' : V4 ⟶ V5} {r1 : V5 ⟶ V6} {r2 : V6 ⟶ V7}
    {seam : V7 ⟶ Z} {b3 : V2 ⟶ U3} {nu3 : U3 ⟶ W3} {SB : U3 ⟶ U4} {nu4 : U4 ⟶ W5} {tN : U4 ⟶ U5} {K : U5 ⟶ V6}
    {b4 : V3 ⟶ U4} {b5 : V4 ⟶ U5}
    (h15 : a1 ≫ a2 ≫ a3 = (b1 ≫ b2 ≫ b3) ≫ nu3) (h2 : nu3 ≫ SU ≫ β = SB ≫ nu4)
    (h3 : nu4 ≫ le = tN ≫ K ≫ r2 ≫ seam) (h4a : k' ≫ r1 = b5 ≫ K) (h4b : t' ≫ b5 = b4 ≫ tN)
    (h4c : b3 ≫ SB = SB' ≫ b4) :
    a1 ≫ a2 ≫ a3 ≫ SU ≫ β ≫ le = b1 ≫ b2 ≫ SB' ≫ t' ≫ k' ≫ r1 ≫ r2 ≫ seam := by
  calc _ = (a1 ≫ a2 ≫ a3) ≫ SU ≫ β ≫ le := by simp only [Category.assoc]
    _ = (b1 ≫ b2 ≫ b3) ≫ (nu3 ≫ SU ≫ β) ≫ le := by rw [h15]; simp only [Category.assoc]
    _ = (b1 ≫ b2 ≫ b3) ≫ SB ≫ (nu4 ≫ le) := by rw [h2]; simp only [Category.assoc]
    _ = b1 ≫ b2 ≫ (b3 ≫ SB) ≫ tN ≫ K ≫ r2 ≫ seam := by rw [h3]; simp only [Category.assoc]
    _ = b1 ≫ b2 ≫ SB' ≫ (b4 ≫ tN) ≫ K ≫ r2 ≫ seam := by rw [h4c]; simp only [Category.assoc]
    _ = b1 ≫ b2 ≫ SB' ≫ t' ≫ (b5 ≫ K) ≫ r2 ≫ seam := by rw [← h4b]; simp only [Category.assoc]
    _ = _ := by rw [← h4a]; simp only [Category.assoc]

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **The tail** (step 3): closing the two braidings before `C*` and then the counit `C* ⊙ C ⟹ 𝟙` of `λ_esh` is: read the scalar as
the tail of the sink, the counit at that sink (`bigSqSinkPC`), then close the two braidings before the new sink; then the seam. -/
theorem nuOpen_inv_tail (X M : A ⟶ A) :
    ((upperEvents d).nuOpen X).inv ▷ shWord d M ≫ d.lambdaEsh X M =
      ((upperEvents d).braided.shTailIso (shWord d M) X).inv ≫
        (upperEvents d).braided.coev ◁ ((X ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ bigSqSinkPC d M)) ≫
        ((upperEventsSnk d (lambdaEshRest d M)).nuOpen X).inv ≫ bigSqSeam d X M := by
  have h := nuOpen_inv_tail_abs (ν := syllepsis A d.dual) (ε := d.coevCounit) (c0 := d.evDual) (b' := braid d.dual A)
    (fx := X ⊗ₘ 𝟙 d.dual) (b := braid A d.dual) (cs := d.coevDual) (co := d.coev) (n := lambdaEshRest d M)
    (NU := ((upperEvents d).nuOpen X).inv) (NU' := ((upperEventsSnk d (lambdaEshRest d M)).nuOpen X).inv)
    (TL := ((upperEvents d).braided.shTailIso (shWord d M) X).inv)
    (Kc := (upperEvents d).braided.coev ◁ ((X ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ bigSqSinkPC d M)))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have h' := congrArg (fun t => t ≫ bigSqSeam d X M) h
  rw [lambdaEsh_eq_G1_seam]
  refine Eq.trans ?_ (h'.trans (by simp only [Category.assoc]))
  bicategory

variable (M N P : A ⟶ A)

/-- **The right tail frame from the square of the scalar box**: `RightTailNuFrame d M N P` from `ScBoxUpSwapNu (upperEvents d) (shWord d M) P N`. -/
theorem rightTailNuFrame_of_scBoxUpSwapNu
    (h : ShadowEventsUpper.ScBoxUpSwapNu (upperEvents d) (shWord d M) P N) : RightTailNuFrame d M N P := by
  unfold ShadowEventsUpper.ScBoxUpSwapNu at h
  have hbox := box_insert_remove_abs (P := P) (N := N) (bigSqMergeUp_eq_insert_mergeFrameUp d M)
  have h15 := ShadowEventsUpper.nuOpen_inv_shMap (upperEvents d)
    ((α_ P (genSourceEvents d M).T (d.T ≫ N)).hom ≫ P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N))
  rw [show (upperEvents d).shMap ((α_ P (genSourceEvents d M).T (d.T ≫ N)).hom ≫
        P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N)) =
      (upperEvents d).shMap (α_ P (genSourceEvents d M).T (d.T ≫ N)).hom ≫
        (upperEvents d).shMap (P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N)) from
      Cattrace.ScalarBox.shUpMap_comp _ _ _ _] at h15
  rw [hbox, ShadowEvents.shMap_comp, ShadowEvents.shMap_comp] at h15
  have h4c := Cattrace.ScalarBox.scBox_natural_right (upperEvents d).braided.coev (upperEvents d).braided.ev (shWord d M) P
    (d.triangle.inv ▷ N ≫ (λ_ N).hom)
  have h4b : ((upperEvents d).braided.shTailIso (shWord d M) (P ≫ (d.T ≫ N))).inv ≫
        ((upperEvents d).braided.withSink ((upperEvents d).braided.ev ≫ shWord d M)).shMap
          (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom)) =
      (upperEvents d).braided.shMap (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom)) ▷ shWord d M ≫
        ((upperEvents d).braided.shTailIso (shWord d M) (P ≫ N)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact ShadowEvents.shTailIso_natural_box (upperEvents d).braided (shWord d M) (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom))
  have h4a := (ShadowEvents.shMap_sinkCell (dR := bigSqEvTail d M) (bigSqSinkPC d M)
    (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom))).symm
  have h3 := nuOpen_inv_tail d (P ≫ N) M
  have hnu : (bigSqNuTgt d M N P).inv =
      ((upperEvents d).nuOpen ((P ≫ (genSourceEvents d M).T) ≫ (d.T ≫ N))).inv ≫
        (upperEvents d).shMap (α_ P (genSourceEvents d M).T (d.T ≫ N)).hom := rfl
  have key := rightTailNuFrame_chase h15 h h3 h4a h4b h4c
  unfold RightTailNuFrame
  refine Eq.trans ?_ (key.trans ?_)
  · rw [hnu]
    exact Category.assoc _ _ _
  · rfl

end TwoDualizableData

end Cattrace
