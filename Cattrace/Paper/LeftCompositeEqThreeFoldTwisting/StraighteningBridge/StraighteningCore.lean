import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.CompareThreeShadowsPentagonBraid
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed

/-!
# `lem_left_composite_straightening_core`

The core of the left straightening bridge: the bridge minus the opening bridge — the hand-built `(Q ◁ θ2) ; λ_esh ; (Y5 ≅ A6)`
against `pre⁰ ; (W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) ; frame-open⁻¹ ; P_C ; Ψ_1 ; e_B ; (B4 ≅ C4^{T}) ; σ_T`, as 2-cells
`Q ⊙ ⟨M ⊙ T ⊙ N⟩ ⟶ C5^{T}`. Proved from its two parts: `lem_left_composite_core_reduction` (`StraighteningCore.Reduction`: the hand side reduced to the unit slot,
`(Q ◁ θ2) ; λ_esh = pre⁰ ; 𝔚⁰(P_C) ; str0 ; [G2]-[G6]`) and `lem_left_composite_closed_core` (`StraighteningCore.Closed`: the closed core at
the unit slot against the generated side), with `lcr_conn_pass` (`conn` passes `P_C`, the frame equality being `rfl`); the mirror of
`RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore`, on G1's cells (`pre0`, `conn`, `openFrameG1`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_left_composite_straightening_core`** (the regions (F13), (F16) and the identification with the generated cells): the
hand-built `(Q ◁ θ2) ; λ_esh ; (Y5 ≅ A6)` equals `pre⁰ ; (W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) ; frame-open⁻¹ ; P_C ; Ψ_1 ; e_B ; (B4 ≅ C4^{T}) ; σ_T`,
`Z₀ = C*_2 ⊙ C_5`. Proof: by `leftComposite_core_reduction` the left side is `pre⁰ ; 𝔚⁰(P_C) ; str0 ; [G2]-[G6] ; (Y5 ≅ A6)`; by
`leftComposite_closed_core` its tail `str0 ; [G2]-[G6] ; (Y5 ≅ A6)` is `(W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ conn))) ; Ψ_1 ; e_B ; (B4 ≅ C4^{T}) ; σ_T`;
and by `lcr_conn_pass` the right side's `(W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) ; frame-open⁻¹ ; P_C` is `𝔚⁰(P_C) ; (W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ conn))) ; frame-open⁻¹`
(the interchange law; the frame equality is `rfl`). -/
theorem leftComposite_straightening_core :
    (pentLQplus d M N P ◁ (pentLTheta2 d M N).hom) ≫ d.lambdaEsh P (N ≫ (d.T ≫ M)) ≫ (pentLEshT d M N P).hom =
      pre0 d M N P ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ (((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
        (eqToIso (pentLFrameA_obj d M N P (d.coevDual ≫ d.coev))).inv ≫ (pentLFrameA d M N P).map d.coevCounit ≫
        (pentLPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentLEB d M N P).hom ≫ (pentLB4ToC4Slot d M N P).hom ≫
        (gamma2Slot d M N P d.T).hom := by
  rw [leftComposite_core_reduction d M N P, leftComposite_closed_core d M N P,
    reassoc_of% (lcr_conn_pass d M N P)]

end TwoDualizableData

end Cattrace
