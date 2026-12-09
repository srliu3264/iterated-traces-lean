import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairY1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairY6
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# The chain's generic borrow lemmas at a mirror letter `a•_{X,Y,Z}` (bricks of region R4° of the residue (O°); G3 hand UE3 for G2, 2026-12-02)

Part of DAG node `lem_three_block_openings_residue_mirror_transcription` (R4°: the mirror of `lem_three_block_openings_residue_tail_pentagon`).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111), read for the upper side; the lemmas are formal
consequences of the triangle identities of the adjoint equivalence `a ⊣ a•` and have no counterpart in the paper's text.

The kin of `borrow_assocUnit_assocCounit_mirror` (BorrowMirrorLetter) for the generic borrow lemmas of the lower `TailPentagonPairY*` chain
(`Cattrace.Bicategory.borrow_unit_front`, TailPentagonPairY6; `borrow_src`, `borrow_both`, TailPentagonPairY1). In the mirror chain they are applied at a
plain mirror letter `a•_{X,Y,Z} = assocInv X Y Z` with dual `assoc X Y Z`, unit `(assocCounit X Y Z).symm` and counit `(assocUnit X Y Z).symm`; the
generic statements then speak of `(assocCounit X Y Z).symm.hom`, `(assocUnit X Y Z).symm.inv`, …, while the mirrored chain texts carry
`(assocCounit X Y Z).inv`, `(assocUnit X Y Z).hom`, …. The two spellings are definitionally equal, but `rw` does not match through `Iso.symm`.
Each lemma below is the generic one at this pair, stated in the chains' spelling, so that the token mirror of a lower step
`rw [borrow_unit_front (assoc X Y Z) (assocInv X Y Z) (assocUnit X Y Z) (assocCounit X Y Z) (assocUnit_assocCounit_left X Y Z) Θ]` is
`rw [borrow_unit_front_assocInv_mirror Z° Y° X° Θ°]` (the letters of the mirror letter), and likewise for `borrow_src`, `borrow_both`.
At a WHISKERED mirror letter no such lemma is needed: there the generic lemma matches as it stands.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`borrow_unit_front` at the mirror letter `a•_{X,Y,Z}`**: the unit of the pair `a• ⊣ a` — `(assocCounit X Y Z).inv : 𝟙 ⟶ a• ≫ a` — creates the
pair in front of `Q`; a 2-cell `Θ : Q ⟶ a• ≫ Q'` acts under `a• ◁ (a ◁ −)`; the counit `(assocUnit X Y Z).inv : a ≫ a• ⟶ 𝟙` closes the borrowed
`a` against the `a•` that `Θ` emits. The result is `Θ`. It is `Cattrace.Bicategory.borrow_unit_front` (TailPentagonPairY6) at the unit
`(assocCounit X Y Z).symm`, the counit `(assocUnit X Y Z).symm` and the left triangle `assocUnit_assocCounit_left_mirror Z Y X`. -/
theorem borrow_unit_front_assocInv_mirror (X Y Z : B) {W : B} {Q : X ⊗ (Y ⊗ Z) ⟶ W} {Q' : (X ⊗ Y) ⊗ Z ⟶ W}
    (Θ : Q ⟶ assocInv X Y Z ≫ Q') :
    (λ_ Q).inv ≫ (assocCounit X Y Z).inv ▷ Q ≫ (α_ (assocInv X Y Z) (assoc X Y Z) Q).hom ≫ assocInv X Y Z ◁ (assoc X Y Z ◁ Θ) ≫
        assocInv X Y Z ◁ (α_ (assoc X Y Z) (assocInv X Y Z) Q').inv ≫ assocInv X Y Z ◁ ((assocUnit X Y Z).inv ▷ Q') ≫
        assocInv X Y Z ◁ (λ_ Q').hom = Θ :=
  Cattrace.Bicategory.borrow_unit_front (assocInv X Y Z) (assoc X Y Z) (assocCounit X Y Z).symm (assocUnit X Y Z).symm
    (assocUnit_assocCounit_left_mirror Z Y X) Θ

/-- **`borrow_src` at the mirror letter `a•_{X,Y,Z}`**: a 2-cell `Θ : a• ≫ Q ⟶ Q'` applied to a copy of `a•` borrowed by the inverted counit
`(assocUnit X Y Z).hom : 𝟙 ⟶ a ≫ a•` after a first `a•`, with the `a` returned to that first letter by the inverted unit
`(assocCounit X Y Z).hom : a• ≫ a ⟶ 𝟙`, is `Θ`. It is `Cattrace.Bicategory.borrow_src` (TailPentagonPairY1) at the same pair, with the right triangle
`assocCounit_inv_assocUnit_inv_right_mirror Z Y X`. -/
theorem borrow_src_assocInv_mirror (X Y Z : B) {W : B} {Q : (X ⊗ Y) ⊗ Z ⟶ W} {Q' : X ⊗ (Y ⊗ Z) ⟶ W}
    (Θ : assocInv X Y Z ≫ Q ⟶ Q') :
    assocInv X Y Z ◁ (λ_ Q).inv ≫ assocInv X Y Z ◁ ((assocUnit X Y Z).hom ▷ Q) ≫ assocInv X Y Z ◁ (α_ (assoc X Y Z) (assocInv X Y Z) Q).hom ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z ≫ Q)).inv ≫ (assocInv X Y Z ≫ assoc X Y Z) ◁ Θ ≫ (assocCounit X Y Z).hom ▷ Q' ≫
        (λ_ Q').hom = Θ :=
  Cattrace.Bicategory.borrow_src (assocInv X Y Z) (assoc X Y Z) (assocCounit X Y Z).symm (assocUnit X Y Z).symm
    (assocCounit_inv_assocUnit_inv_right_mirror Z Y X) Θ

/-- **`borrow_both` at the mirror letter `a•_{X,Y,Z}`**: for `Θ : a• ≫ Q ⟶ a• ≫ Q'` (a 2-cell that emits the letter again), the copy of `a•` borrowed by
`(assocUnit X Y Z).hom` after a first `a•` and cancelled by `(assocUnit X Y Z).inv` against the emitted one is inert. It is
`Cattrace.Bicategory.borrow_both` (TailPentagonPairY1) at the same pair and triangle as `borrow_src_assocInv_mirror`. -/
theorem borrow_both_assocInv_mirror (X Y Z : B) {W : B} {Q Q' : (X ⊗ Y) ⊗ Z ⟶ W} (Θ : assocInv X Y Z ≫ Q ⟶ assocInv X Y Z ≫ Q') :
    assocInv X Y Z ◁ (λ_ Q).inv ≫ assocInv X Y Z ◁ ((assocUnit X Y Z).hom ▷ Q) ≫ assocInv X Y Z ◁ (α_ (assoc X Y Z) (assocInv X Y Z) Q).hom ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z ≫ Q)).inv ≫ (assocInv X Y Z ≫ assoc X Y Z) ◁ Θ ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z ≫ Q')).hom ≫ assocInv X Y Z ◁ (α_ (assoc X Y Z) (assocInv X Y Z) Q').inv ≫
        assocInv X Y Z ◁ ((assocUnit X Y Z).inv ▷ Q') ≫ assocInv X Y Z ◁ (λ_ Q').hom = Θ :=
  Cattrace.Bicategory.borrow_both (assocInv X Y Z) (assoc X Y Z) (assocCounit X Y Z).symm (assocUnit X Y Z).symm
    (assocCounit_inv_assocUnit_inv_right_mirror Z Y X) Θ

end Cattrace.MonoidalBicategory
