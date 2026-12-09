import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.F2BlockKit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# The borrow lemma at a mirror letter `a•_{X,Y,Z}` (brick of region R4° of the residue (O°); G3 hand UE3 for G2, 2026-12-02)

Part of DAG node `lem_three_block_openings_residue_mirror_transcription` (R4°: the mirror of `lem_three_block_openings_residue_tail_pentagon`).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111), read for the upper side; the lemma is a formal
consequence of the triangle identity of the adjoint equivalence `a ⊣ a•` and has no counterpart in the paper's text.

In the mirror of the F2 brick the letters of the chains are the `a•`s: the letter `a•_{X,Y,Z} = assocInv X Y Z` has the dual `a_{X,Y,Z} = assoc X Y Z`,
the unit `(assocCounit X Y Z).symm : 𝟙 ≅ a• ≫ a` and the counit `(assocUnit X Y Z).symm : a ≫ a• ≅ 𝟙`, with the left triangle
`assocUnit_assocCounit_left_mirror Z Y X` (AssocEquivTrianglesMirror). The one-letter borrow lemma M1 of the lower kit, `borrow_counit_inv_unit_inv`
(F2BlockKit, generic), instantiated at this pair speaks of `(assocUnit X Y Z).symm.inv` and `(assocCounit X Y Z).symm.inv`, while the mirrored chain
texts carry `(assocUnit X Y Z).hom` and `(assocCounit X Y Z).hom`; the two are definitionally equal, but `rw` does not match through `Iso.symm`.
This module states the instance once in the chains' spelling, so that the token mirror of a lower step
`rw [borrow_counit_inv_unit_inv (assocUnit X Y Z) (assocCounit X Y Z) (assocUnit_assocCounit_left X Y Z)]` is
`rw [borrow_assocUnit_assocCounit_mirror Z° Y° X°]` (letters of the mirror pair). Cited by F2BlockLeftMirror, F2BlockPIPMirror and by the mirror peel
chain (F2BlockRight5Mirror, F2BlockRight7Mirror). The whiskered mirror letters need no such lemma: there the kit lemma matches as it stands.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The borrow lemma M1 at the mirror letter `a•_{X,Y,Z}`**: the letter `a•` on the left; the unit of `a` creates `a ≫ a•` right after it; a 2-cell
`ζ : a• ≫ U ⟶ U'` acts on the borrowed `a•` under `a ◁ −`; the counit of `a` closes `a• ≫ a`. The result is `ζ` on the real letter.
It is `borrow_counit_inv_unit_inv` (F2BlockKit) at the pair `a• ⊣ a` with unit `(assocCounit X Y Z).symm`, counit `(assocUnit X Y Z).symm` and the left
triangle `assocUnit_assocCounit_left_mirror Z Y X`, written with `(assocUnit X Y Z).hom`, `(assocCounit X Y Z).hom` for `.symm.inv` (the mirror of M1
as the lower chains use it at a plain letter `a_{X,Y,Z}`). -/
theorem borrow_assocUnit_assocCounit_mirror (X Y Z : B) {W : B} {U : (X ⊗ Y) ⊗ Z ⟶ W} {U' : X ⊗ (Y ⊗ Z) ⟶ W}
    (ζ : assocInv X Y Z ≫ U ⟶ U') :
    assocInv X Y Z ◁ ((λ_ U).inv ≫ (assocUnit X Y Z).hom ▷ U ≫ (α_ (assoc X Y Z) (assocInv X Y Z) U).hom ≫ assoc X Y Z ◁ ζ) ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) U').inv ≫ (assocCounit X Y Z).hom ▷ U' ≫ (λ_ U').hom = ζ :=
  borrow_counit_inv_unit_inv (assocCounit X Y Z).symm (assocUnit X Y Z).symm (assocUnit_assocCounit_left_mirror Z Y X) ζ

end Cattrace.MonoidalBicategory
