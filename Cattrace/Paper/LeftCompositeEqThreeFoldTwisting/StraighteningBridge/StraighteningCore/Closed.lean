import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.CompareThreeShadowsPentagonBraid
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.Assembly

/-!
# `lem_left_composite_closed_core`

The closed core at the unit slot: the hand straightening `str0 ; [G2]-[G6] ; (Y5 ≅ A6)` (`lcrHand`, `pentLEshT`) against the frame
conversion `conn` followed by the generated `Ψ_1 ; e_B ; (B4 ≅ C4^{T}) ; σ_T`, as 2-cells `𝔚⁰(1) = openFrameG1 (𝟙 X) ⟶ C5^{T}`. Stated,
with the node's proof in the docstring; the route is PLAN.md §7 (normalization coherence (M-b) with the truncated normalizer (MN'),
the emitter `gen_core_mn.py`, the hand stage `lem_left_composite_core_hand_stage`). `pentLFrameA_obj` is `rfl`; the `eqToIso` between `conn`'s target and
`pentLPsi`'s source is kept so that the composite is typed syntactically (the `rw`/`reassoc` proofs need it).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_left_composite_closed_core`** (the node's step 3 of `lem_left_composite_straightening_core`; the regions (F13), (F16) after
the reduction to the unit slot): `str0 ; [G2]-[G6] ; (Y5 ≅ A6) = (W₊ ◁ (R• ◁ ((1_X ⊗ C_1) ◁ conn))) ; Ψ_1 ; e_B ; (B4 ≅ C4^{T}) ; σ_T` as
2-cells `𝔚⁰(1) ⟶ C5^{T}`. Proof. Both sides are programs of necklace moves between the same words (the pair `C*_2 ⊙ C_5` cancelled on
both sides). START: the right side begins with `conn` (`connHead`, a rebracketing of the three-strand block, and the two pair
insertions `triangleStarTensor ; upperTriangleOpen`, `triangleTensor ; lowerTriangleOpen`), `pentLFrameAOpen 1` (`slotAssemble` at the
unit slot) and the identity-box removal from `pentLPsi 1 ; pentLEB` (the pattern of `lem_3_fold_twisting_gamma2_eq_slot`); the left side
starts on `𝔚⁰(1)` without the pairs and creates them last (`twistTStarRemove⁻¹`, `twistTRemove⁻¹` in `pentLEshT`). END: composed with
`gamma2SlotOpen d.T` both sides end at `gamma2SlotS2Word0 = E*_8 ⊙ X_P ⊙ E*_b ⊙ C*_a ⊙ X_N ⊙ C_c ⊙ E_d ⊙ Y_T ⊙ X_M ⊙ E_6`; "insert the box, then
open it" is the insertion of the open pair (`insert_left_eq_insert_right`, `braid_insert_across` of `SlotUnitForms.Inserts` relate the
two insertion frames `T ⊗ U` of `conn` and `U ⊗ T` of `pentLEshT` through `[G4]`). MIDDLE: the hand side normalizes `𝔚⁰(1)` to the two-strand
necklace, changes its braid there (`s1`, `s2`, `cyclicShiftBraid`, `s4`) and de-normalizes (`κ⁻¹`, `(C_1, E_x)` closed into `T_A`), then
`[G3]-[G6]`; the generated side normalizes to the eight-strand forms `SRC ⊙ BOXES ⊙ Π ⊙ SINKS` (`pentLnA`), compares the braid words by the
Coxeter normal form (`pentLBraidCompat`), de-normalizes (`pentLnB⁻¹`, `pentLB4ToC4Slot`) and runs `γ₂`'s slot program at `T_A`
(`gamma2Slot d.T`). They agree because every move is a constraint cell (a pseudonaturality cell of `b`, `L`, `R`, `a` at an event, a
tensorator or unit constraint, a hexagon or syllepsis cell, the interchange law, the triangle 2-cells) and all such diagrams commute:
the coherence of the symmetric monoidal bicategory, the naturality of the tensorator and of `b` in the 2-cells of their arguments, the
slide laws of the triangle pairs. In Lean (PLAN.md §7, REVIEW.md): the engine's deterministic normalizer `N = normalize_A` and the
Coxeter comparison `β = braidnorm` make the generated normalization segments `N` and `β` by regeneration; for every remaining move
`m : W → W'` (the ≈ 67 hand moves of `lem_left_composite_core_hand_stage`, the 11 of `B4 → C4^{T}`, `J`, `S2`) the square against the
truncated normalizer `(N'_W).hom ≫ β = m.hom ≫ (N'_{W'}).hom` (exchange squares for swaps; the generic interaction lemmas for events
across crossings, hexagon moves, syllepsis cancellations, pair insertions, the unit slot — `NecklaceCoherence`, `SlotUnitForms`); chaining
the squares along each program gives `program = N_start ; β ; N_end⁻¹` for both sides, hence the claim. That was the plan of
2026-10-26. PROVED otherwise (route (A), 2026-11-17 and 2026-12-02): by `closed_core_of_residue` (`ClosedGallery.Natural`: the two triangle
insertions of both sides are moved to the front by naturality and cancel) from the Σ-residue `leftComposite_closed_core_residue`
(`ClosedGallery.Assembly`), an instance of the Σ-gallery coherence theorem `sigma_gallery_coherence`. -/
theorem leftComposite_closed_core :
    lcrHand d M N P ≫ (pentLEshT d M N P).hom =
      (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
        (eqToIso (pentLFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫
        (pentLPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentLEB d M N P).hom ≫ (pentLB4ToC4Slot d M N P).hom ≫
        (gamma2Slot d M N P d.T).hom := by
  exact closed_core_of_residue d M N P (leftComposite_closed_core_residue d M N P)

end TwoDualizableData

end Cattrace
