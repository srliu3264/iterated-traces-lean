import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames

/-!
# The merger inside the zigzag box is the insertion of `△*` followed by the merger in the frame

One theorem, proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). A 0-cell `A` of a weak symmetric monoidal bicategory
with data `d : TwoDualizableData A`; the module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorem binds.

For every generalized sink `F : A* ⊗ A ⟶ I`, with `Z(C, F) = MonoidalBicategory.triangleOneCell d.coev F` the zigzag 1-cell at the
sink `F` and `△* = d.triangleStar : U_A ⟶ T*` (`Cattrace.Bicategory.Monoidal.TriangleStar`):

`bigSqMerge_eq_insert_mergeFrame : bigSqMerge d F = (λ_ Z(C, F)).inv ≫ △* ▷ Z(C, F) ≫ bigSqMergeFrame d F`,

2-cells `Z(C, F) ⟶ Cattrace.ScalarBox.scalarBox (E* ⊙ F)`. The two mergers are those of `Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`:
`bigSqMerge d F` inserts `△*` in front of `P_A = d.splitP` inside the box and applies the counit `d.adjP.counit`; `bigSqMergeFrame d F`
starts from `T* ⊙ Z(C, F)` and applies the same counit. The theorem says that the first is the insertion of `△*` in front of the whole
box followed by the second.

Proof: the definitions `bigSqMerge`, `bigSqMergeFrame`, `sinkFrameSquarePC`, `bigSqZigSplit` unfolded, the whiskerings distributed, then the
tactic `bicategory`. No axiom of the monoidal structure is used.

**Source.** No document states it. It is the first step of the proof of the proposition `LeftBridge` of
`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm` (the left side of `big_square_weak` is the insertion of the two triangles
followed by the left normal form), a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **The merger inside the box is the insertion of `△*` followed by the merger in the frame**: for every generalized sink `F`,
`bigSqMerge d F = l⁻¹ ; (△*_A ▷ Z(C₁, F)) ; bigSqMergeFrame d F` as 2-cells `Z(C₁, F) ⟹ scalarBox(E* ⊙ F)`. -/
theorem bigSqMerge_eq_insert_mergeFrame (F : d.dual ⊗ A ⟶ unitObj B) :
    bigSqMerge d F =
      (λ_ (MonoidalBicategory.triangleOneCell d.coev F)).inv ≫
        d.triangleStar ▷ MonoidalBicategory.triangleOneCell d.coev F ≫ bigSqMergeFrame d F := by
  unfold bigSqMerge bigSqMergeFrame sinkFrameSquarePC bigSqZigSplit
  dsimp only [splitRightIso, zigSinkFrame, sinkFrame, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  bicategory

end TwoDualizableData

end Cattrace
