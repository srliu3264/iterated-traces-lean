import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed

/-!
# `lem_right_composite_straightening_core`

The core of the right straightening bridge: the bridge minus the opening bridge — the hand-built `(θ'2 ▷ ⟨M⟩) ; λ_esh ; (Y5' ≅ A6')`
against `pre⁰' ; (conn' ▷ rest) ; frame-open⁻¹ ; P_C ; Ψ'_1 ; e'_B ; (B4' ≅ C4^{T*}) ; σ'_{T*}`, as 2-cells `⟨⟨N ⊙ T' ⊙ P⟩⟩ ⊙ ⟨M⟩ ⟶ C5^{T*}`.
PROVED from its two sub-nodes (the mirror of the left core's proof): `lem_right_composite_core_reduction` (the hand side reduced to the
unit slot, `StraighteningCore.Reduction`), `lem_right_composite_closed_core` (the closed core at the unit slot, `StraighteningCore.Closed`),
and `rcr_conn_pass` (`conn'` passes the cancellation `P_C`, with the `rfl` frame conversion; `Reduction.ConnPass`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_right_composite_straightening_core`** (the regions (F13'), (F16') and the identification with the generated cells): the
hand-built `(θ'2 ▷ ⟨M⟩) ; λ_esh ; (Y5' ≅ A6')` equals `pre⁰' ; (conn' ▷ rest) ; frame-open⁻¹ ; P_C ; Ψ'_1 ; e'_B ; (B4' ≅ C4^{T*}) ; σ'_{T*}`.
Proof. (1) The slot-generic reading: `θ'2 = β⁻¹ ; κ'(N, T' ⊙ P) ; σ' ; κ'(P, T' ⊙ N)⁻¹ ; β`; after `pre⁰'` (which is `β⁻¹ ; κ'` whiskered by
`⟨M⟩` and the assembly `u'`) the remaining cells `σ' ; κ'(P, T' ⊙ N)⁻¹ ; β`, `λ_esh`'s `[G1]-[G6]` and the reading `Y5' ≅ A6'` are each a
pseudonaturality cell of `a`, `L`, `R`, `b`, a constraint cell of `⊗`, a hexagon or syllepsis cell, or the interchange law, acting on
blocks disjoint from the pair `C*_7 ⊙ C_1` or carrying it as a passive factor; read with a 1-cell `Z` in the slot of the frame
`𝔚⁰'(Z)` they form the slot-generic composite `Ψ'⁰_Z : 𝔚⁰'(Z) ⟶ 𝔙'(Z)` (SlotGenericCells, kinds (α)-(ε), the upper frames with the
bare slot after `(1 ⊗ C*_2) ⊙ R`), and the decomposition at the composite slot (the mirror of `slotGenericCells_decompose`) gives
`u' ; Ψ'⁰_{C*_7 ⊙ C_1} = [rest'] ; [G1]-[G6]` as read on the original words. (2) The naturality of `Ψ'⁰` at `P_C = coevCounit : C*_7 ⊙ C_1 ⟶ 𝟙`
gives `Ψ'⁰_{C*_7 ⊙ C_1} ; 𝔙'(P_C) = 𝔚⁰'(P_C) ; Ψ'⁰_1`, so the left side is `pre⁰' ; 𝔚⁰'(P_C) ; Ψ'⁰_1 ; [G2]-[G6]` with the `[G1]`-type cells
absorbed into `𝔙'(P_C)`. (3) The generated side: `conn'` carries the frame `𝔚⁰'` to `𝔚'_A` (the opening bridge's identification), and
`Ψ'_1 ; e'_B ; (B4' ≅ C4^{T*}) ; σ'_{T*}` (`pentRPsi (𝟙)`, `pentREB`, `pentRB4ToC4Slot`, `gamma2SlotR d.TStar`) and `Ψ'⁰_1 ; [G2]-[G6]` read at
the unit slot are two normalizations between the same words `𝔚'_A(1)` and `C5^{T*}`: the generated comparison cells `Ξ'` of
`lem_pentagon_braid_compat_right` against the hand-built braid cells (`σ'`'s hexagons and syllepsis components, `κ'⁻¹`'s cyclic shift),
the generated box moves against the hand-built interchanges, and the right slot family `σ'_{T*}` of `γ₂` at `T*_A`
(`lem_3_fold_twisting_gamma2_eq_slot_right`); they agree by the coherence of the braid words (the hexagon and syllepsis identities of
`def_symmetric_monoidal_bicategory`, `mathlib_bicategory_coherence` for `a`, `L`, `R`) and the naturality of the tensorator and of `b` in
the 2-cells of their arguments. (4) Composing (1)-(3) gives the claim. In Lean a finite computation along the explicit composites,
best done generator-assisted (the alignment of the hand-built cells with the generated steps, as for the dual-triangle bridge);
deferred. -/
theorem rightComposite_straightening_core :
    ((pentRTheta2 d N P).hom ▷ d.sh.obj M) ≫ d.lambdaEsh (P ≫ (d.upperShadowDatum.T ≫ N)) M ≫ (pentREshT d M N P).hom =
      pre0R d M N P ≫
        ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
          (braid A d.dual ≫ d.ev))) ≫ (frameAOpenR d M N P).inv ≫
        (pentRFrameA d M N P).map d.coevCounit ≫ (pentRPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentREB d M N P).hom ≫
        (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom := by
  rw [rightComposite_core_reduction d M N P, rightComposite_closed_core d M N P, reassoc_of% (rcr_conn_pass d M N P)]

end TwoDualizableData

end Cattrace
