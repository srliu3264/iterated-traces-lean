import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.DualTriangleBrick

/-!
# `lem_right_composite_dual_triangle_bridge`

The identity `rightComposite_dual_triangle` of the right composite's chase (the regions (F2'), (F5')-(F8') of the mirror figure, in the
opened `B'`-world): the openings of the slots `Z₁' = T ⊗ U` and `Z₀'` against the two `P_C` of `twistStage3`, the mirror dual-triangle
square on the pair `(c1A*, mA)`. Proved from the generated parts `DualTriangle1-4` (`gen_dual_triangle_right.py`: (L1), (L2) and the
reduction `dtrBrickOfGen` to the brick with a generic rest) and the hand-written brick `DualTriangleBrick` (`dtrbBrickGen`), the mirror
of `LeftCompositeEqThreeFoldTwisting.DualTriangleBridge`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_right_composite_dual_triangle_bridge`** ((F2'), (F5'), (F6'), (F7'), (F8') in the opened `B'`-world): on `B2 = B'^{U}`,
inserting `Z₀'` on the pair and reading `B'^{Z₀'}` as `B3'`, then `P_C` on `C*_7 ⊙ C_1` and `△*⁻¹` on the triangle `(E*_y, C*_2)`
(`pentRPCB3`, `pentRB4ToC4`), equals inserting `△ ⊗ U`, reading `B'^{Z₁'}` as `B2` and the two `P_C` of `twistStage3`. Proof. (1) The
slot family `Z ↦ B'^Z` is a functor of the slot (`twistBSlotRF`); the opening `slotB' = gamma1SlotRBOpen` of the closed slot
`Z₁' = T ⊗ U` and the reading `ρ'_B = pentRRhoB` of `B'^{Z₀'}` as `B3'` are the two openings of the dual-triangle square on the pair
`(c1A*, mA)` (both conjugate the slot by the crossings, carry it through the braiding with the syllepsis cancelling `b' ⊙ b`, and read
it as a box on `mA`, opened into `C_5, E_6` by `lowerTriangleOpen`, resp. as the events `E_6 ⊙ E*_y` of `B3'`), so
`slotB'⁻¹ ; B'^{(△ ⊗ U)⁻¹} ; B'^{π₀'} ; ρ'_B` is `B2` with the triangle `(C_5, E_6)` on the pair replaced by the four events of
`Z₀' = b ⊙ E_6 ⊙ E*_y ⊙ b'` (`△⁻¹` then `π₀' = ν⁻¹ ; C_E`, carried through the generated steps by the naturality of `twistBSlotRF`).
(2) `dualTriangleCompareMirror` (`lem_dual_triangle_compare_mirror`) identifies, on that pair, `△*⁻¹ ; π₀'` with `P_C` on `C*_7 ⊙ C_1`
up to the interchanges of disjoint blocks (the zig-zag identities of `(E, C)` and `(E*, C*)`, the syllepsis and the unit constraints),
so the cells `P_C^{B3'}` and `B4' → C4` after (1) compose to the two `P_C` of `twistStage3`. (3) The box moves of the two `B'`-world
programs commute with the cells on the pair: a brick on blocks disjoint from the pair by the interchange law, a brick carrying the slot
through a crossing (`Word.transport`) by the pseudonaturality of the braiding in 2-cells of the slot. A chase of the pentagon's size
(the two generated programs, about 25 steps each, plus the square), generator-assisted: (L1) `dtrL1`, (L2) `dtrL2` and the
reduction `dtrBrickOfGen` in `DualTriangle1-4`, the brick `dtrbBrickGen` in `DualTriangleBrick`
(`rightComposite_dual_triangle_of_gen`). -/
theorem rightComposite_dual_triangle :
    (gamma1SlotRBOpen d M N P).inv ≫ twistBSlotRMap d M N P (pentRTriangleTensor d).inv ≫
        twistBSlotRMap d M N P (pentRPiZ0 d) ≫ (pentRRhoB d M N P).hom ≫ pentRPCB3 d M N P ≫
        pentRB4ToC4 d M N P =
      twistStage3 d M N P := by
  exact rightComposite_dual_triangle_of_gen d M N P (dtrbBrickGen d M N P (dtrRest d M N P))

end TwoDualizableData

end Cattrace
