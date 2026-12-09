import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Assembly

/-!
# `lem_right_composite_closed_core`

The closed core (CC') of the right straightening bridge: the hand-built straightening at the unit slot, `str0' ; [G2]-[G6] ; (Y5' ≅ A6')
(`rcrHand ≫ (pentREshT).hom`), against the generated side from `𝔚⁰'(1)`: `(conn' ▷ rest) ; (frame conversion) ; Ψ'_1 ; e'_B ;
(B4' ≅ C4^{T*}) ; σ'_{T*}`. Stated, with the node's proof in the docstring, and proved through `Closed.Assembly` (R-A); the mirror of `lem_left_composite_closed_core` (PLAN.md §4,
§7.17: the designer's emitter parametrized by side; the hand Stage of the right is the mirrored event list with the frame conversion's two
unit-slot rows added). The `eqToIso` of the `rfl` frame equality is kept so that the composite is syntactically typed.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_right_composite_closed_core`** (CC'): `str0' ; [G2]-[G6] ; (Y5' ≅ A6') = (conn' ▷ (((U_X ⊗ C*_2) ⊙ R_X) ⊙ U_X ⊙ Pi')) ;
(eqToIso (pentRFrameA_obj 1))⁻¹ ; Ψ'_1 ; e'_B ; (B4' ≅ C4^{T*}) ; σ'_{T*}` as 2-cells `𝔚⁰'(1) ⟶ C5^{T*}`. Proof (the node's steps; the
mirror of `lem_left_composite_closed_core`). Both sides are necklace programs on the events of `𝔚⁰'(1)` (`E*_8`, `E*_8`, `X_N`, `X_P`, the
mirror cyclic shift, `C*_2`, `R_X`, `X_M`, `b`, `E_6`) and the pairs `(E*_b, C*_a)`, `(C_c, E_d)` that `conn'` inserts; the slot is the
unit. START: the generated side begins with `conn'` (the hexagon splitting the mirror cyclic shift, the sources and blocks carried to
their places, the two pair insertions) and the identity-box removal from `Ψ'_1 ; e'_B` (`lem_3_fold_twisting_gamma2_eq_slot_right`'s
pattern); the hand side starts with the frame conversion at the unit slot (`R_{(1)}`, `unitBlockMerge 1 C*_2`: unit-slot laws) and
creates the pairs last (`pentREshT`). END: composing with `gamma2SlotROpen d.TStar`, both sides end at `gamma2SlotRS2Word0`; the hand
side's "insert the box then open it" is "insert the open pair" (`insert_left_eq_insert_right`). MIDDLE: the hand side normalizes by `σ°`
(`s1°`, `s2°`, `cyclicShiftMirrorBraid` of `lem_cyclic_shift_braiding_compat_mirror`, `s4°`), de-normalizes by `κ°⁻¹` and `β`, then
`[G3]-[G6]`; the generated side normalizes to `SRC ⊙ BOXES ⊙ Π' ⊙ SINKS` (`pentRnA`), compares the braid words by the Coxeter normal
form (`lem_pentagon_braid_compat_right`), de-normalizes (`pentRnB⁻¹`, `pentRB4ToC4Slot`) and runs `γ₂`'s right slot program at `T*_A`;
every move is a constraint cell, and all such diagrams commute (the coherence of the symmetric monoidal bicategory, the naturality of
the tensorator and of `b` in 2-cells, the slide laws of the triangle pairs). In Lean: generator-assisted (PLAN.md §2.4, §4, §7.17 — the
lookup normalizer `N` on the right trajectories, `β = braidnorm`, the (MN') squares for the hand moves and the insertions, the two
junction comparisons, the confluence certificates for the braid moves), by the designer's emitter parametrized by side. The proof below is
`rightComposite_closed_core_of` of `…StraighteningCore.Closed.Assembly` with `GEN := rcGenLanded`: it goes through Assembly's two named
`sorry` theorems `rcRES` (R-ES ∘ GEN_eq, node `lem_right_erase_sort`) and `rcr_start_junction` (R-S, node `lem_right_start_junction`). -/
theorem rightComposite_closed_core :
    rcrHand d M N P ≫ (pentREshT d M N P).hom =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      (eqToIso (pentRFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫ (pentRPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫
      (pentREB d M N P).hom ≫ (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom :=
  rightComposite_closed_core_of d M N P (rcGenLanded d M N P) (rcRES d M N P) rfl (rcr_start_junction d M N P)

end TwoDualizableData

end Cattrace
