import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTail
import Cattrace.Paper.UmbraSquareBWeak.Leaves.RhoSinkSlot
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares

/-!
# The upper zigzag as a lower zigzag at a sink with a scalar tail — the proof of `ZigzagBraidedScalarTail c e s`, and `RhoSinkSlot d M P`

Two theorems and five formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02):

* `TwoDualizableData.zigzagBraided_scalarTail c e s : ZigzagBraidedScalarTail c e s`, for arbitrary 1-cells `c : I ⟶ A' ⊗ A`,
  `e : A ⊗ A' ⟶ I` and every scalar `s : I ⟶ I`. The proposition is that of its statement module, unchanged
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTail`): the cell `ζ = Cattrace.ZigzagBraided.zigzagBraided` from the upper
  zigzag to the lower zigzag of the braided pair, at the sink `e ⊙ s`, is `ζ` at `e` with the scalar carried along as a box — out
  of the tail of the upper zigzag as a left box (`bigSqZigTailScalarUp`), to the other side of the strand (`bigSqBoxSwapZeta`,
  inverted), into the tail of the sink of the lower zigzag (`Cattrace.ScalarBox.zigScalar`, inverted).
* `TwoDualizableData.rhoSinkSlot d M P : RhoSinkSlot d M P`, for a 2-dualizable datum `d` and 1-cells `M P : A ⟶ A`: the reduction
  `rhoSinkSlot_of_scalarTail` of `Cattrace.Paper.UmbraSquareBWeak.Leaves.RhoSinkSlot` (which states the proposition)
  applied to `zigzagBraided_scalarTail d.evDual d.coevDual (shWord d M)`.

## The proof of the first theorem

Five formal lemmas over an arbitrary bicategory, one letter per cell, with the named facts as hypotheses: `zigzagBraidedScalarTail_unitLoop_abs` (a loop of
unit cells is trivial), `zigzagBraidedScalarTail_scalarLoop_abs` (the same loop with the scalar), `zigzagBraidedScalarTail_tail_abs` (the identity of the two tails), `zigzagBraidedScalarTail_assembly_abs`
(the assembly: three interchanges of the head and of a tensorator of `ζ` against the tail), `zigzagBraidedScalarTail_abs` (the four in a row). The named
facts:

1. the composition axiom of the pseudonaturality of the braiding, the landed `braidNat_id_comp_weak`
   (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`, with `squarePaste` of
   `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`): `braidNat (𝟙 A) (e ⊙ s)` is the pasting of `braidNat (𝟙 A) e` and
   `braidNat (𝟙 A) s` between the tensorators `tensorLeftComp A e s` and `tensorRightComp e s A`;
2. the associativity of the tensorator of `U_A ⊗ −`, the landed `tensorLeft_map₂_associator`
   (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft`), for the four tensorators at `b_{A',A}`, `e`, `s`;
3. the left triangle identity of the adjoint equivalence `R ⊣ R•` (`(runitAdj A).left_triangle`,
   `Cattrace.Bicategory.Monoidal.TriangleAdjunction`, read on `Cattrace.ScalarBox.rUnit A`, `Cattrace.ScalarBox.rCounit A`): the pair `R• ⊙ R` inserted inside
   the inverted swap meets the unit `𝟙 ≅ R ⊙ R•` removed by `Cattrace.ScalarBox.zigScalar⁻¹`; then `ζ_A⁻¹ ; ζ_A` (`braidUnitZetaIso A`) and the unit
   `𝟙 ≅ L ⊙ L•` with its inverse cancel.

The cells of the statement are matched with the letters by unfolding (`Cattrace.ZigzagBraided.zigzagBraided`, `Cattrace.ZigzagBraided.zbMid`, `Cattrace.ZigzagBraided.zbSnk`,
`bigSqZigTailScalarUp`, `Cattrace.ScalarBox.zigScalar` and the swap) and coherence. The cells of `ζ` that do not see the sink pass the cells of
the tail by interchanges. No axiom of the syllepsis and no hexagon is used.

## The class

Both theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the two propositions are typed; the five formal lemmas
hold in any bicategory.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas (any bicategory) -/

/-- The loop of unit cells is trivial: `b ⟹ b ⊙ L ⊙ L• ⟹ b ⊙ L ⊙ R• ⊙ R ⊙ L• ⟹ b ⊙ L ⊙ R• ⊙ b ⊙ L ⊙ L• ⟹ b ⊙ L ⊙ R• ⊙ b ⟹ R ⊙ R• ⊙ b ⟹ b` is
the unitor, by the triangle identity `hR` of `(uR, cR)`, `ζA⁻¹ ; ζA = 1`, `uL ; uL⁻¹ = 1` and two interchanges. -/
theorem zigzagBraidedScalarTail_unitLoop_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {Li : x ⟶ ia} {L : ia ⟶ x} {bI : xi ⟶ ia}
    (uL : 𝟙 ia ≅ L ≫ Li) (cR : Ri ≫ R ≅ 𝟙 x) (uR : 𝟙 xi ≅ R ≫ Ri) (ζA : bI ≫ L ≅ R)
    (hR : uR.hom ▷ R ≫ (α_ R Ri R).hom ≫ R ◁ cR.hom = (λ_ R).hom ≫ (ρ_ R).inv) :
    bI ◁ uL.hom ⊗≫ (bI ≫ L) ◁ (𝟙 Li ⊗≫ cR.inv ▷ Li ⊗≫ Ri ◁ (ζA.inv ▷ Li) ⊗≫ (Ri ≫ bI) ◁ uL.inv ⊗≫ 𝟙 (Ri ≫ bI)) ⊗≫
        ζA.hom ▷ (Ri ≫ bI) ⊗≫ uR.inv ▷ bI ⊗≫ 𝟙 bI = (ρ_ bI).hom := by
  have hR' : R ◁ cR.inv ≫ (α_ R Ri R).inv ≫ uR.inv ▷ R = (ρ_ R).hom ≫ (λ_ R).inv := by
    have h1 : (uR.hom ▷ R ≫ (α_ R Ri R).hom ≫ R ◁ cR.hom) ≫ (R ◁ cR.inv ≫ (α_ R Ri R).inv ≫ uR.inv ▷ R) = 𝟙 _ := by
      simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight]
    rw [hR] at h1
    rw [← cancel_epi ((λ_ R).hom ≫ (ρ_ R).inv), h1]
    simp
  calc _ = bI ◁ uL.hom ⊗≫ ((bI ≫ L) ◁ (𝟙 Li ⊗≫ cR.inv ▷ Li ⊗≫ Ri ◁ (ζA.inv ▷ Li) ⊗≫ (Ri ≫ bI) ◁ uL.inv ⊗≫ 𝟙 (Ri ≫ bI)) ≫
            ζA.hom ▷ (Ri ≫ bI)) ⊗≫ uR.inv ▷ bI ⊗≫ 𝟙 bI := by
        bicategory
    _ = bI ◁ uL.hom ⊗≫ (ζA.hom ▷ Li ≫
            R ◁ (𝟙 Li ⊗≫ cR.inv ▷ Li ⊗≫ Ri ◁ (ζA.inv ▷ Li) ⊗≫ (Ri ≫ bI) ◁ uL.inv ⊗≫ 𝟙 (Ri ≫ bI))) ⊗≫
          uR.inv ▷ bI ⊗≫ 𝟙 bI := by
        rw [whisker_exchange]
    _ = bI ◁ uL.hom ⊗≫ ζA.hom ▷ Li ⊗≫ (R ◁ cR.inv) ▷ Li ⊗≫
          ((R ≫ Ri) ◁ (ζA.inv ▷ Li ⊗≫ bI ◁ uL.inv ⊗≫ 𝟙 bI) ≫ uR.inv ▷ bI) ⊗≫ 𝟙 bI := by
        bicategory
    _ = bI ◁ uL.hom ⊗≫ ζA.hom ▷ Li ⊗≫ (R ◁ cR.inv) ▷ Li ⊗≫
          (uR.inv ▷ (R ≫ Li) ≫ 𝟙 xi ◁ (ζA.inv ▷ Li ⊗≫ bI ◁ uL.inv ⊗≫ 𝟙 bI)) ⊗≫ 𝟙 bI := by
        rw [whisker_exchange]
    _ = bI ◁ uL.hom ⊗≫ ζA.hom ▷ Li ⊗≫ (R ◁ cR.inv ≫ (α_ R Ri R).inv ≫ uR.inv ▷ R) ▷ Li ⊗≫
          ζA.inv ▷ Li ⊗≫ bI ◁ uL.inv ⊗≫ 𝟙 bI := by
        bicategory
    _ = bI ◁ uL.hom ⊗≫ (ζA.hom ≫ ζA.inv) ▷ Li ⊗≫ bI ◁ uL.inv ⊗≫ 𝟙 bI := by
        rw [hR']
        bicategory
    _ = bI ◁ (uL.hom ≫ uL.inv) ⊗≫ 𝟙 bI := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- The loop with the scalar: behind `b`, "insert `L ⊙ L•`, the swap inverted (`X`, `n_s`, `ζA`), `ζA`, remove `R ⊙ R•`" is "`n_s`, `ζA`".
One interchange, then `hK1`. -/
theorem zigzagBraidedScalarTail_scalarLoop_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {Li : x ⟶ ia} {L : ia ⟶ x} {bI : xi ⟶ ia} {s1 : ia ⟶ ia} {ls : xi ⟶ xi}
    (uL : 𝟙 ia ≅ L ≫ Li) (uR : 𝟙 xi ≅ R ≫ Ri) (ζA : bI ≫ L ≅ R)
    (n_s : bI ≫ s1 ⟶ ls ≫ bI) (X : Li ⟶ Ri ≫ bI)
    (hK1 : bI ◁ uL.hom ⊗≫ (bI ≫ L) ◁ X ⊗≫ ζA.hom ▷ (Ri ≫ bI) ⊗≫ uR.inv ▷ bI ⊗≫ 𝟙 bI = (ρ_ bI).hom) :
    bI ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫
        (bI ≫ L) ◁ (X ▷ (s1 ≫ L) ⊗≫ Ri ◁ (n_s ▷ L) ⊗≫ Ri ◁ (ls ◁ ζA.hom) ⊗≫ 𝟙 (Ri ≫ (ls ≫ R))) ⊗≫
        ζA.hom ▷ (Ri ≫ (ls ≫ R)) ⊗≫ uR.inv ▷ (ls ≫ R) ⊗≫ 𝟙 (ls ≫ R) =
      𝟙 (bI ≫ (𝟙 ia ≫ (s1 ≫ L))) ⊗≫ n_s ▷ L ⊗≫ ls ◁ ζA.hom := by
  calc _ = 𝟙 _ ⊗≫ (bI ◁ uL.hom ⊗≫ (bI ≫ L) ◁ X ⊗≫ 𝟙 (((bI ≫ L) ≫ Ri) ≫ bI)) ▷ (s1 ≫ L) ⊗≫
          (((bI ≫ L) ≫ Ri) ◁ (𝟙 (bI ≫ (s1 ≫ L)) ⊗≫ n_s ▷ L ⊗≫ ls ◁ ζA.hom ⊗≫ 𝟙 (ls ≫ R)) ≫
            (ζA.hom ▷ Ri ≫ uR.inv) ▷ (ls ≫ R)) ⊗≫ 𝟙 (ls ≫ R) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (bI ◁ uL.hom ⊗≫ (bI ≫ L) ◁ X ⊗≫ 𝟙 (((bI ≫ L) ≫ Ri) ≫ bI)) ▷ (s1 ≫ L) ⊗≫
          ((ζA.hom ▷ Ri ≫ uR.inv) ▷ (bI ≫ (s1 ≫ L)) ≫
            𝟙 xi ◁ (𝟙 (bI ≫ (s1 ≫ L)) ⊗≫ n_s ▷ L ⊗≫ ls ◁ ζA.hom ⊗≫ 𝟙 (ls ≫ R))) ⊗≫ 𝟙 (ls ≫ R) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (bI ◁ uL.hom ⊗≫ (bI ≫ L) ◁ X ⊗≫ ζA.hom ▷ (Ri ≫ bI) ⊗≫ uR.inv ▷ bI ⊗≫ 𝟙 bI) ▷ (s1 ≫ L) ⊗≫
          n_s ▷ L ⊗≫ ls ◁ ζA.hom := by
        bicategory
    _ = _ := by
        rw [hK1]
        bicategory

/-- The tail identity: behind `U ⊗ b′` and the braiding `bb`, the tail of the right side of `ZigzagBraidedScalarTail` (split, insert
`L ⊙ L•`, the swap inverted, the sink half of ζ at `e`, the tensorator, remove `R ⊙ R•`, the tensorator, the associator) is the tail of
ζ at `e ⊙ s` with `n_es` expanded. Two interchanges, `hK2`, `htl`. -/
theorem zigzagBraidedScalarTail_tail_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia o1 o2 o3 : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {Li : x ⟶ ia} {L : ia ⟶ x} {bI : xi ⟶ ia} {s1 : ia ⟶ ia} {ls : xi ⟶ xi}
    {lbb : o1 ⟶ o3} {bb : o3 ⟶ o2} {e1 es1 : o2 ⟶ ia} {le les : o3 ⟶ xi} {lbe lbe_s lbes : o1 ⟶ xi}
    (uL : 𝟙 ia ≅ L ≫ Li) (uR : 𝟙 xi ≅ R ≫ Ri) (ζA : bI ≫ L ≅ R)
    (τr : e1 ≫ s1 ≅ es1) (τl : le ≫ ls ≅ les) (n_e : bb ≫ e1 ⟶ le ≫ bI) (n_s : bI ≫ s1 ⟶ ls ≫ bI)
    (tl_e : lbb ≫ le ⟶ lbe) (tl_es : lbb ≫ les ⟶ lbes) (tl2 : lbe ≫ ls ⟶ lbe_s) (al : lbe_s ⟶ lbes)
    (SWZi : Li ≫ (s1 ≫ L) ⟶ Ri ≫ (ls ≫ R))
    (htl : tl_e ▷ ls ≫ tl2 ≫ al = (α_ lbb le ls).hom ≫ lbb ◁ τl.hom ≫ tl_es)
    (hK2 : bI ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (bI ≫ L) ◁ SWZi ⊗≫ ζA.hom ▷ (Ri ≫ (ls ≫ R)) ⊗≫ uR.inv ▷ (ls ≫ R) ⊗≫
        𝟙 (ls ≫ R) = 𝟙 (bI ≫ (𝟙 ia ≫ (s1 ≫ L))) ⊗≫ n_s ▷ L ⊗≫ ls ◁ ζA.hom) :
    lbb ◁ (bb ◁ (τr.inv ▷ L ⊗≫ e1 ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (e1 ≫ L) ◁ SWZi)) ⊗≫
        lbb ◁ ((n_e ▷ L ⊗≫ le ◁ ζA.hom ⊗≫ 𝟙 (le ≫ R)) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
        (tl_e ▷ R) ▷ (Ri ≫ (ls ≫ R)) ⊗≫ lbe ◁ (uR.inv ▷ (ls ≫ R)) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R =
      lbb ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫ lbb ◁ (n_e ▷ (s1 ≫ L)) ⊗≫ lbb ◁ (le ◁ (n_s ▷ L)) ⊗≫
        lbb ◁ (le ◁ (ls ◁ ζA.hom)) ⊗≫ (lbb ◁ τl.hom ≫ tl_es) ▷ R := by
  calc _ = lbb ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫
          lbb ◁ ((bb ≫ e1) ◁ (uL.hom ▷ (s1 ≫ L) ⊗≫ L ◁ SWZi) ≫ n_e ▷ (L ≫ (Ri ≫ (ls ≫ R)))) ⊗≫
          lbb ◁ (le ◁ (ζA.hom ▷ (Ri ≫ (ls ≫ R)))) ⊗≫
          (tl_e ▷ ((R ≫ Ri) ≫ (ls ≫ R)) ≫ lbe ◁ (uR.inv ▷ (ls ≫ R))) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R := by
        bicategory
    _ = lbb ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫
          lbb ◁ (n_e ▷ (𝟙 ia ≫ (s1 ≫ L)) ≫ (le ≫ bI) ◁ (uL.hom ▷ (s1 ≫ L) ⊗≫ L ◁ SWZi)) ⊗≫
          lbb ◁ (le ◁ (ζA.hom ▷ (Ri ≫ (ls ≫ R)))) ⊗≫
          ((lbb ≫ le) ◁ (uR.inv ▷ (ls ≫ R)) ≫ tl_e ▷ (𝟙 xi ≫ (ls ≫ R))) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R := by
        rw [← whisker_exchange, ← whisker_exchange]
    _ = lbb ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫ lbb ◁ (n_e ▷ (s1 ≫ L)) ⊗≫
          lbb ◁ (le ◁ (bI ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (bI ≫ L) ◁ SWZi ⊗≫ ζA.hom ▷ (Ri ≫ (ls ≫ R)) ⊗≫
            uR.inv ▷ (ls ≫ R) ⊗≫ 𝟙 (ls ≫ R))) ⊗≫ (tl_e ▷ ls ≫ tl2 ≫ al) ▷ R := by
        bicategory
    _ = _ := by
        rw [hK2, htl]
        bicategory

/-- The assembly: ζ at `e ⊙ s` against ζ at `e` with the scalar carried as a box, from the texts of the cells (`hZ0`, `hZt`, `hn`, `hZTS`,
`hZS`) and the tail identity `hM`. Three interchanges (the head `pre0` and the tensorator `post0` of ζ against the tail). -/
theorem zigzagBraidedScalarTail_assembly_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia o1 o2 o3 p1 q : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {Li : x ⟶ ia} {L : ia ⟶ x} {bI : xi ⟶ ia} {s1 : ia ⟶ ia} {ls : xi ⟶ xi}
    {lbb : o1 ⟶ o3} {bb : o3 ⟶ o2} {e1 es1 : o2 ⟶ ia} {le les : o3 ⟶ xi} {lbe lbe_s lbes : o1 ⟶ xi}
    {c1' : xi ⟶ p1} {ai : p1 ⟶ o2} {W' : x ⟶ o1} {ch : ia ⟶ q} {a : q ⟶ o1}
    (uR : 𝟙 xi ≅ R ≫ Ri) (ζA : bI ≫ L ≅ R) (uL : 𝟙 ia ≅ L ≫ Li)
    (τr : e1 ≫ s1 ≅ es1) (τl : le ≫ ls ≅ les) (n_e : bb ≫ e1 ⟶ le ≫ bI) (n_s : bI ≫ s1 ⟶ ls ≫ bI)
    (n_es : bb ≫ es1 ⟶ les ≫ bI)
    (tl_e : lbb ≫ le ⟶ lbe) (tl_es : lbb ≫ les ⟶ lbes) (tl2 : lbe ≫ ls ⟶ lbe_s) (al : lbe_s ⟶ lbes)
    (pre0 : Ri ≫ (c1' ≫ ai) ⟶ (W' ≫ lbb) ≫ bb) (post0 : W' ⟶ Li ≫ (ch ≫ a))
    (Z0 : Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L))) ≅ Li ≫ (ch ≫ (a ≫ (lbe ≫ R))))
    (Zt : Ri ≫ (c1' ≫ (ai ≫ (es1 ≫ L))) ≅ Li ≫ (ch ≫ (a ≫ (lbes ≫ R))))
    (ZTS : Ri ≫ (c1' ≫ (ai ≫ (es1 ≫ L))) ≅ (Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ≫ (Li ≫ (s1 ≫ L)))
    (SWZ : Ri ≫ (ls ≫ R) ≅ Li ≫ (s1 ≫ L))
    (ZS : Li ≫ (ch ≫ (a ≫ (lbe_s ≫ R))) ≅ (Li ≫ (ch ≫ (a ≫ (lbe ≫ R)))) ≫ (Ri ≫ (ls ≫ R)))
    (hZ0 : Z0.hom = 𝟙 (Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ⊗≫ pre0 ▷ (e1 ≫ L) ⊗≫ (W' ≫ lbb) ◁ (n_e ▷ L) ⊗≫
        (W' ≫ lbb) ◁ (le ◁ ζA.hom) ⊗≫ W' ◁ (tl_e ▷ R) ⊗≫ post0 ▷ (lbe ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbe ≫ R)))))
    (hZt : Zt.hom = 𝟙 (Ri ≫ (c1' ≫ (ai ≫ (es1 ≫ L)))) ⊗≫ pre0 ▷ (es1 ≫ L) ⊗≫ (W' ≫ lbb) ◁ (n_es ▷ L) ⊗≫
        (W' ≫ lbb) ◁ (les ◁ ζA.hom) ⊗≫ W' ◁ (tl_es ▷ R) ⊗≫ post0 ▷ (lbes ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))))
    (hn : n_es = bb ◁ τr.inv ⊗≫ n_e ▷ s1 ⊗≫ le ◁ n_s ⊗≫ τl.hom ▷ bI)
    (hZTS : ZTS.hom = Ri ◁ (c1' ◁ (ai ◁ (τr.inv ▷ L))) ⊗≫ Ri ◁ (c1' ◁ (ai ◁ (e1 ◁ (uL.hom ▷ (s1 ≫ L))))) ⊗≫
        𝟙 ((Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ≫ (Li ≫ (s1 ≫ L))))
    (hZS : ZS.inv = 𝟙 ((Li ≫ (ch ≫ (a ≫ (lbe ≫ R)))) ≫ (Ri ≫ (ls ≫ R))) ⊗≫
        Li ◁ (ch ◁ (a ◁ (lbe ◁ (uR.inv ▷ (ls ≫ R))))) ⊗≫ Li ◁ (ch ◁ (a ◁ (tl2 ▷ R))))
    (hM : lbb ◁ (bb ◁ (τr.inv ▷ L ⊗≫ e1 ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (e1 ≫ L) ◁ SWZ.inv)) ⊗≫
        lbb ◁ ((n_e ▷ L ⊗≫ le ◁ ζA.hom ⊗≫ 𝟙 (le ≫ R)) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
        (tl_e ▷ R) ▷ (Ri ≫ (ls ≫ R)) ⊗≫ lbe ◁ (uR.inv ▷ (ls ≫ R)) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R =
      lbb ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫ lbb ◁ (n_e ▷ (s1 ≫ L)) ⊗≫ lbb ◁ (le ◁ (n_s ▷ L)) ⊗≫
        lbb ◁ (le ◁ (ls ◁ ζA.hom)) ⊗≫ (lbb ◁ τl.hom ≫ tl_es) ▷ R) :
    Zt.hom = ZTS.hom ≫ (Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ◁ SWZ.inv ≫ Z0.hom ▷ (Ri ≫ (ls ≫ R)) ≫ ZS.inv ≫
      Li ◁ (ch ◁ (a ◁ (al ▷ R))) := by
  rw [hZt, hn, hZTS, hZ0, hZS]
  calc _ = 𝟙 _ ⊗≫ pre0 ▷ (es1 ≫ L) ⊗≫ (W' ≫ lbb) ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫ (W' ≫ lbb) ◁ (n_e ▷ (s1 ≫ L)) ⊗≫
          (W' ≫ lbb) ◁ (le ◁ (n_s ▷ L)) ⊗≫ (W' ≫ lbb) ◁ (τl.hom ▷ (bI ≫ L) ≫ les ◁ ζA.hom) ⊗≫
          W' ◁ (tl_es ▷ R) ⊗≫ post0 ▷ (lbes ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ pre0 ▷ (es1 ≫ L) ⊗≫ (W' ≫ lbb) ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫ (W' ≫ lbb) ◁ (n_e ▷ (s1 ≫ L)) ⊗≫
          (W' ≫ lbb) ◁ (le ◁ (n_s ▷ L)) ⊗≫ (W' ≫ lbb) ◁ ((le ≫ ls) ◁ ζA.hom ≫ τl.hom ▷ R) ⊗≫
          W' ◁ (tl_es ▷ R) ⊗≫ post0 ▷ (lbes ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ pre0 ▷ (es1 ≫ L) ⊗≫ W' ◁ (lbb ◁ (bb ◁ (τr.inv ▷ L)) ⊗≫ lbb ◁ (n_e ▷ (s1 ≫ L)) ⊗≫
          lbb ◁ (le ◁ (n_s ▷ L)) ⊗≫ lbb ◁ (le ◁ (ls ◁ ζA.hom)) ⊗≫ (lbb ◁ τl.hom ≫ tl_es) ▷ R) ⊗≫
          post0 ▷ (lbes ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ pre0 ▷ (es1 ≫ L) ⊗≫
          W' ◁ (lbb ◁ (bb ◁ (τr.inv ▷ L ⊗≫ e1 ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (e1 ≫ L) ◁ SWZ.inv)) ⊗≫
            lbb ◁ ((n_e ▷ L ⊗≫ le ◁ ζA.hom ⊗≫ 𝟙 (le ≫ R)) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
            (tl_e ▷ R) ▷ (Ri ≫ (ls ≫ R)) ⊗≫ lbe ◁ (uR.inv ▷ (ls ≫ R)) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R) ⊗≫
          post0 ▷ (lbes ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))) := by
        rw [hM]
    _ = 𝟙 _ ⊗≫ (pre0 ▷ (es1 ≫ L) ≫
            ((W' ≫ lbb) ≫ bb) ◁ (τr.inv ▷ L ⊗≫ e1 ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (e1 ≫ L) ◁ SWZ.inv)) ⊗≫
          W' ◁ (lbb ◁ ((n_e ▷ L ⊗≫ le ◁ ζA.hom ⊗≫ 𝟙 (le ≫ R)) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
            (tl_e ▷ R) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
          (W' ◁ (𝟙 ((lbe ≫ R) ≫ (Ri ≫ (ls ≫ R))) ⊗≫ lbe ◁ (uR.inv ▷ (ls ≫ R)) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R) ≫
            post0 ▷ (lbes ≫ R)) ⊗≫
          𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((Ri ≫ (c1' ≫ ai)) ◁ (τr.inv ▷ L ⊗≫ e1 ◁ (uL.hom ▷ (s1 ≫ L)) ⊗≫ (e1 ≫ L) ◁ SWZ.inv) ≫
            pre0 ▷ ((e1 ≫ L) ≫ (Ri ≫ (ls ≫ R)))) ⊗≫
          W' ◁ (lbb ◁ ((n_e ▷ L ⊗≫ le ◁ ζA.hom ⊗≫ 𝟙 (le ≫ R)) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
            (tl_e ▷ R) ▷ (Ri ≫ (ls ≫ R))) ⊗≫
          (post0 ▷ ((lbe ≫ R) ≫ (Ri ≫ (ls ≫ R))) ≫
            (Li ≫ (ch ≫ a)) ◁ (𝟙 ((lbe ≫ R) ≫ (Ri ≫ (ls ≫ R))) ⊗≫ lbe ◁ (uR.inv ▷ (ls ≫ R)) ⊗≫ tl2 ▷ R ⊗≫ al ▷ R)) ⊗≫
          𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))) := by
        rw [whisker_exchange, ← whisker_exchange]
    _ = _ := by
        bicategory

/-- **The formal content of `ZigzagBraidedScalarTail`** (any bicategory): `zigzagBraidedScalarTail_unitLoop_abs`, `zigzagBraidedScalarTail_scalarLoop_abs`, `zigzagBraidedScalarTail_tail_abs`, `zigzagBraidedScalarTail_assembly_abs` in a row,
from the named facts `hR` (the triangle identity of `R ⊣ R•`), `htl` (associativity of the tensorator), `hn` (`braidNat` at a composite)
and the texts of the cells. -/
theorem zigzagBraidedScalarTail_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia o1 o2 o3 p1 q : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {Li : x ⟶ ia} {L : ia ⟶ x} {bI : xi ⟶ ia} {s1 : ia ⟶ ia} {ls : xi ⟶ xi}
    {lbb : o1 ⟶ o3} {bb : o3 ⟶ o2} {e1 es1 : o2 ⟶ ia} {le les : o3 ⟶ xi} {lbe lbe_s lbes : o1 ⟶ xi}
    {c1' : xi ⟶ p1} {ai : p1 ⟶ o2} {W' : x ⟶ o1} {ch : ia ⟶ q} {a : q ⟶ o1}
    (uR : 𝟙 xi ≅ R ≫ Ri) (cR : Ri ≫ R ≅ 𝟙 x) (ζA : bI ≫ L ≅ R) (uL : 𝟙 ia ≅ L ≫ Li)
    (τr : e1 ≫ s1 ≅ es1) (τl : le ≫ ls ≅ les) (n_e : bb ≫ e1 ⟶ le ≫ bI) (n_s : bI ≫ s1 ⟶ ls ≫ bI)
    (n_es : bb ≫ es1 ⟶ les ≫ bI)
    (tl_e : lbb ≫ le ⟶ lbe) (tl_es : lbb ≫ les ⟶ lbes) (tl2 : lbe ≫ ls ⟶ lbe_s) (al : lbe_s ⟶ lbes)
    (pre0 : Ri ≫ (c1' ≫ ai) ⟶ (W' ≫ lbb) ≫ bb) (post0 : W' ⟶ Li ≫ (ch ≫ a))
    (Z0 : Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L))) ≅ Li ≫ (ch ≫ (a ≫ (lbe ≫ R))))
    (Zt : Ri ≫ (c1' ≫ (ai ≫ (es1 ≫ L))) ≅ Li ≫ (ch ≫ (a ≫ (lbes ≫ R))))
    (ZTS : Ri ≫ (c1' ≫ (ai ≫ (es1 ≫ L))) ≅ (Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ≫ (Li ≫ (s1 ≫ L)))
    (SWZ : Ri ≫ (ls ≫ R) ≅ Li ≫ (s1 ≫ L))
    (ZS : Li ≫ (ch ≫ (a ≫ (lbe_s ≫ R))) ≅ (Li ≫ (ch ≫ (a ≫ (lbe ≫ R)))) ≫ (Ri ≫ (ls ≫ R)))
    (hR : uR.hom ▷ R ≫ (α_ R Ri R).hom ≫ R ◁ cR.hom = (λ_ R).hom ≫ (ρ_ R).inv)
    (htl : tl_e ▷ ls ≫ tl2 ≫ al = (α_ lbb le ls).hom ≫ lbb ◁ τl.hom ≫ tl_es)
    (hSWZ : SWZ.inv = (𝟙 Li ⊗≫ cR.inv ▷ Li ⊗≫ Ri ◁ (ζA.inv ▷ Li) ⊗≫ (Ri ≫ bI) ◁ uL.inv ⊗≫ 𝟙 (Ri ≫ bI)) ▷ (s1 ≫ L) ⊗≫
        Ri ◁ (n_s ▷ L) ⊗≫ Ri ◁ (ls ◁ ζA.hom) ⊗≫ 𝟙 (Ri ≫ (ls ≫ R)))
    (hZ0 : Z0.hom = 𝟙 (Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ⊗≫ pre0 ▷ (e1 ≫ L) ⊗≫ (W' ≫ lbb) ◁ (n_e ▷ L) ⊗≫
        (W' ≫ lbb) ◁ (le ◁ ζA.hom) ⊗≫ W' ◁ (tl_e ▷ R) ⊗≫ post0 ▷ (lbe ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbe ≫ R)))))
    (hZt : Zt.hom = 𝟙 (Ri ≫ (c1' ≫ (ai ≫ (es1 ≫ L)))) ⊗≫ pre0 ▷ (es1 ≫ L) ⊗≫ (W' ≫ lbb) ◁ (n_es ▷ L) ⊗≫
        (W' ≫ lbb) ◁ (les ◁ ζA.hom) ⊗≫ W' ◁ (tl_es ▷ R) ⊗≫ post0 ▷ (lbes ≫ R) ⊗≫ 𝟙 (Li ≫ (ch ≫ (a ≫ (lbes ≫ R)))))
    (hn : n_es = bb ◁ τr.inv ⊗≫ n_e ▷ s1 ⊗≫ le ◁ n_s ⊗≫ τl.hom ▷ bI)
    (hZTS : ZTS.hom = Ri ◁ (c1' ◁ (ai ◁ (τr.inv ▷ L))) ⊗≫ Ri ◁ (c1' ◁ (ai ◁ (e1 ◁ (uL.hom ▷ (s1 ≫ L))))) ⊗≫
        𝟙 ((Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ≫ (Li ≫ (s1 ≫ L))))
    (hZS : ZS.inv = 𝟙 ((Li ≫ (ch ≫ (a ≫ (lbe ≫ R)))) ≫ (Ri ≫ (ls ≫ R))) ⊗≫
        Li ◁ (ch ◁ (a ◁ (lbe ◁ (uR.inv ▷ (ls ≫ R))))) ⊗≫ Li ◁ (ch ◁ (a ◁ (tl2 ▷ R)))) :
    Zt.hom = ZTS.hom ≫ (Ri ≫ (c1' ≫ (ai ≫ (e1 ≫ L)))) ◁ SWZ.inv ≫ Z0.hom ▷ (Ri ≫ (ls ≫ R)) ≫ ZS.inv ≫
      Li ◁ (ch ◁ (a ◁ (al ▷ R))) := by
  have hK1 := zigzagBraidedScalarTail_unitLoop_abs uL cR uR ζA hR
  have hK2 := zigzagBraidedScalarTail_scalarLoop_abs (s1 := s1) (ls := ls) uL uR ζA n_s
    (𝟙 Li ⊗≫ cR.inv ▷ Li ⊗≫ Ri ◁ (ζA.inv ▷ Li) ⊗≫ (Ri ≫ bI) ◁ uL.inv ⊗≫ 𝟙 (Ri ≫ bI)) hK1
  rw [← hSWZ] at hK2
  have hM := zigzagBraidedScalarTail_tail_abs (lbb := lbb) (bb := bb) uL uR ζA τr τl n_e n_s tl_e tl_es tl2 al SWZ.inv htl hK2
  exact zigzagBraidedScalarTail_assembly_abs uR ζA uL τr τl n_e n_s n_es tl_e tl_es tl2 al pre0 post0 Z0 Zt ZTS SWZ ZS hZ0 hZt hn hZTS hZS hM

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A A' : B}

/-- **ζ at a scalar-tailed sink**: `ZigzagBraidedScalarTail c e s` holds for all raw upper events `c`, `e` and every
scalar `s`. Steps: `zigzagBraidedScalarTail_abs` at the cells of ζ, with `(runitAdj A).left_triangle`, `tensorLeft_map₂_associator`,
`braidNat_id_comp_weak`. The syllepsis occurs once on each side (inside `zbTheta`), untouched. -/
theorem zigzagBraided_scalarTail (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ZigzagBraidedScalarTail c e s := by
  have hR : (Cattrace.ScalarBox.rUnit A).hom ▷ runit A ≫ (α_ (runit A) (runitInv A) (runit A)).hom ≫
      runit A ◁ (Cattrace.ScalarBox.rCounit A).hom = (λ_ (runit A)).hom ≫ (ρ_ (runit A)).inv := by
    rw [← (runitAdj A).left_triangle]
    show _ = Bicategory.leftZigzag (Cattrace.ScalarBox.rUnit A).hom (Cattrace.ScalarBox.rCounit A).hom
    unfold Bicategory.leftZigzag
    bicategory
  have htl : (tensorLeftComp A (braid A' A) e).hom ▷ (𝟙 A ⊗ₘ s) ≫ (tensorLeftComp A (braid A' A ≫ e) s).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (α_ (braid A' A) e s).hom) =
      (α_ (𝟙 A ⊗ₘ braid A' A) (𝟙 A ⊗ₘ e) (𝟙 A ⊗ₘ s)).hom ≫ (𝟙 A ⊗ₘ braid A' A) ◁ (tensorLeftComp A e s).hom ≫
        (tensorLeftComp A (braid A' A) (e ≫ s)).hom := by
    rw [tensorLeft_map₂_associator]
    simp only [Iso.hom_inv_id_assoc, Bicategory.hom_inv_whiskerRight_assoc]
  refine Iso.ext ?_
  refine zigzagBraidedScalarTail_abs
    (Ri := runitInv A) (R := runit A) (Li := lunitInv A) (L := lunit A) (bI := braid A (unitObj B))
    (s1 := s ⊗ₘ 𝟙 A) (ls := 𝟙 A ⊗ₘ s) (lbb := 𝟙 A ⊗ₘ braid A' A) (bb := braid A (A ⊗ A'))
    (e1 := e ⊗ₘ 𝟙 A) (es1 := (e ≫ s) ⊗ₘ 𝟙 A) (le := 𝟙 A ⊗ₘ e) (les := 𝟙 A ⊗ₘ (e ≫ s))
    (lbe := 𝟙 A ⊗ₘ (braid A' A ≫ e)) (lbe_s := 𝟙 A ⊗ₘ ((braid A' A ≫ e) ≫ s))
    (lbes := 𝟙 A ⊗ₘ (braid A' A ≫ (e ≫ s)))
    (c1' := 𝟙 A ⊗ₘ c) (ai := assocInv A A' A)
    (W' := (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ≫ ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A))
    (ch := (c ≫ braid A' A) ⊗ₘ 𝟙 A) (a := assoc A A' A)
    (Cattrace.ScalarBox.rUnit A) (Cattrace.ScalarBox.rCounit A) (braidUnitZetaIso A) (bigSqLUnit A)
    (tensorRightComp e s A) (tensorLeftComp A e s) (braidNat (𝟙 A) e).inv (braidNat (𝟙 A) s).inv
    (braidNat (𝟙 A) (e ≫ s)).inv
    (tensorLeftComp A (braid A' A) e).hom (tensorLeftComp A (braid A' A) (e ≫ s)).hom
    (tensorLeftComp A (braid A' A ≫ e) s).hom ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (α_ (braid A' A) e s).hom))
    (𝟙 (runitInv A ≫ ((𝟙 A ⊗ₘ c) ≫ assocInv A A' A)) ⊗≫ (Cattrace.ZigzagBraided.zbSrc c).hom ▷ assocInv A A' A ⊗≫
      (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (Cattrace.ZigzagBraided.zbTheta A' A A).hom ⊗≫
      𝟙 ((((lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ≫ ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A)) ≫ (𝟙 A ⊗ₘ braid A' A)) ≫
        braid A (A ⊗ A')))
    (𝟙 ((lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ≫ ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A)) ⊗≫
      lunitInv A ◁ ((tensorRightComp c (braid A' A) A).hom ▷ assoc A A' A) ⊗≫
      𝟙 (lunitInv A ≫ (((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A)))
    (Cattrace.ZigzagBraided.zigzagBraided c e) (Cattrace.ZigzagBraided.zigzagBraided c (e ≫ s)) (bigSqZigTailScalarUp c e s) (bigSqBoxSwapZeta A s)
    (Cattrace.ScalarBox.zigScalar (c ≫ braid A' A) (braid A' A ≫ e) s)
    hR htl ?hSWZ ?hZ0 ?hZt ?hn ?hZTS ?hZS
  case hSWZ =>
    simp only [bigSqBoxSwapZeta, bigSqRunitInvBraid, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_inv]
    bicategory
  case hZ0 =>
    simp only [Cattrace.ZigzagBraided.zigzagBraided, Cattrace.ZigzagBraided.zbMid, Cattrace.ZigzagBraided.zbSnk, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  case hZt =>
    simp only [Cattrace.ZigzagBraided.zigzagBraided, Cattrace.ZigzagBraided.zbMid, Cattrace.ZigzagBraided.zbSnk, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  case hn =>
    rw [braidNat_id_comp_weak]
    simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  case hZTS =>
    simp only [bigSqZigTailScalarUp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  case hZS =>
    simp only [Cattrace.ScalarBox.zigScalar, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_inv]
    bicategory

variable (d : TwoDualizableData A) (M P : A ⟶ A)

/-- **`ρ` is its sink-slot form** — `RhoSinkSlot d M P` holds:
`rhoSinkSlot_of_scalarTail` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.RhoSinkSlot`) at `zigzagBraided_scalarTail E* C* ⟨M⟩`. -/
theorem rhoSinkSlot : RhoSinkSlot d M P :=
  rhoSinkSlot_of_scalarTail d M P (zigzagBraided_scalarTail d.evDual d.coevDual (shWord d M))

end TwoDualizableData

end Cattrace
