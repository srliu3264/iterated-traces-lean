import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells

/-!
# The target of the left second merger: `λ_esh` read through the closure source

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). `d : TwoDualizableData A` and `M N P : A ⟶ A`.

* `leftSecondMergerTgt d M N P : LeftSecondMergerTgt d M N P` — the proposition of `Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares`,
  unchanged: `d.lambdaEsh P (N ≫ M) = bigSqT2Tgt d M N P`. The cell `bigSqT2Tgt d M N P` inserts the triangle `d.triangle` into the box
  (`Cattrace.ScalarBox.shLoMapIso`, inverted), applies the source cell `bigSqSrcPC d P` at the closure source (`ShadowEvents.shSourceMapSrc`),
  removes the triangle from the box, and ends with `bigSqSeamAssoc d P (N ≫ M)` and the seam `bigSqSeam d P (N ≫ M)`.
* `lambdaEsh_eq_srcPC_seam d P g` — `d.lambdaEsh P g` is one associator inverted, `bigSqSrcPC d P` whiskered by `lambdaEshRest d g`,
  `bigSqSeamAssoc d P g` and the seam `bigSqSeam d P g`.
* `headCell_comm_tailInversePair_abs` — a formal lemma over an arbitrary bicategory (Mathlib only): a 2-cell `χ` of the head `s ⊙ C` of a word commutes
  with an inverse pair `m ; m' = 1` of 2-cells of its tail, `s ◁ C ◁ m ; a⁻¹ ; χ ▷ X' ; G ◁ m' = a⁻¹ ; χ ▷ X`. One interchange.

**The class.** The two statements about `d` bind `SymmetricMonoidalBicategoryWeak`.

**Proof.** `lambdaEsh_eq_srcPC_seam` is `lambdaEsh_eq_G1_seam` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) with `bigSqSrcPC`,
`bigSqScalarLoIso`, `bigSqSeamAssoc`, `bigSqSeam` unfolded, up to re-bracketing (the tactic `bicategory`). `leftSecondMergerTgt` is
`headCell_comm_tailInversePair_abs` at `χ = bigSqSrcPC d P` and the inverse pair "insert the triangle, remove the triangle" of the box (`Iso.inv_hom_id`),
followed by `lambdaEsh_eq_srcPC_seam`.

**Source.** No document states it; it is used in the assembly of the route (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- A 2-cell `χ` of the head `s ⊙ C` of a word commutes with an inverse pair `m ; m' = 1` of 2-cells of its tail (any bicategory):
`s ◁ C ◁ m ; a⁻¹ ; χ ▷ X' ; G ◁ m' = a⁻¹ ; χ ▷ X`. -/
theorem headCell_comm_tailInversePair_abs {B' : Type u} [Bicategory.{w, v} B'] {a b c : B'} {s : a ⟶ a} {C G : a ⟶ b} (χ : s ≫ C ⟶ G)
    {X X' : b ⟶ c} (m : X ⟶ X') (m' : X' ⟶ X) (h : m ≫ m' = 𝟙 X) :
    s ◁ (C ◁ m) ≫ (α_ s C X').inv ≫ χ ▷ X' ≫ G ◁ m' = (α_ s C X).inv ≫ χ ▷ X := by
  rw [associator_inv_naturality_right_assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc, h, whiskerLeft_id,
    Category.id_comp]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `λ_esh(P, g)` is `P_C` at the closure source (`bigSqSrcPC`), the re-bracketing `bigSqSeamAssoc` and the seam: the proved
`lambdaEsh_eq_G1_seam` with the associators and the unitor of `bigSqSrcPC` made explicit. -/
theorem lambdaEsh_eq_srcPC_seam (g : A ⟶ A) :
    d.lambdaEsh P g =
      (α_ (d.evDual ≫ genSink d P) d.coev (lambdaEshRest d g)).inv ≫ bigSqSrcPC d P ▷ lambdaEshRest d g ≫
        (bigSqSeamAssoc d P g).hom ≫ bigSqSeam d P g := by
  rw [lambdaEsh_eq_G1_seam]
  simp only [bigSqSrcPC, bigSqScalarLoIso, bigSqSeamAssoc, bigSqSeam, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- **The target of the left second merger** — `LeftSecondMergerTgt d M N P` holds. Steps: `lambdaEsh_eq_srcPC_seam` (from the proved
`lambdaEsh_eq_G1_seam`), `headCell_comm_tailInversePair_abs` at `χ = bigSqSrcPC d P` and the inverse pair "insert `△_A` / remove `△_A`" of the box. -/
theorem leftSecondMergerTgt : LeftSecondMergerTgt d M N P := by
  have hA := headCell_comm_tailInversePair_abs (bigSqSrcPC d P)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
      (λ_ (d.T ≫ (N ≫ M)) ≪≫ whiskerRightIso d.triangle.symm (N ≫ M) ≪≫ λ_ (N ≫ M)) (Iso.refl (𝟙 d.dual))))
      (braid A d.dual ≫ d.ev)).inv
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
      (λ_ (d.T ≫ (N ≫ M)) ≪≫ whiskerRightIso d.triangle.symm (N ≫ M) ≪≫ λ_ (N ≫ M)) (Iso.refl (𝟙 d.dual))))
      (braid A d.dual ≫ d.ev)).hom
    (Iso.inv_hom_id _)
  have hA' := congrArg (fun t => t ≫ (bigSqSeamAssoc d P (N ≫ M)).hom ≫ bigSqSeam d P (N ≫ M)) hA
  simp only [Category.assoc] at hA'
  unfold LeftSecondMergerTgt bigSqT2Tgt
  rw [lambdaEsh_eq_srcPC_seam]
  exact hA'.symm

end TwoDualizableData

end Cattrace
