import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore

/-!
# `lem_left_composite_straightening_bridge`: the regions (F11), (F13), (F16) of Figure 7.2

The bridge between the hand-built rearrangement and straightening cells (`gammaLower`, `lambdaEsh`, `pentLIota`, `pentLEshT`) and the generated
`pentLPCA4`, `pentLPsi`, `pentLEB`, `pentLB4ToC4Slot`, `gamma2Slot`; its docstring is the node's proof. Proved as the composite of its two
halves, the opening bridge `leftComposite_opening_bridge` (`lem_left_composite_opening_bridge`, G1; `StraighteningBridge.OpeningBridge`) and
the core `leftComposite_straightening_core` (`lem_left_composite_straightening_core`, G4; `StraighteningBridge.StraighteningCore`), with the
(F13) step `pentLPCA4 = pentLPre ≫ (pentLFrameA).map d.coevCounit` and the frame conversion `eqToIso (pentLFrameA_obj …)`, an identity by
`rfl`. A part of the set of `lem_left_composite_eq_3_fold_twisting`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_left_composite_straightening_bridge`** (the regions (F11), (F13), (F16) of Figure 7.2): from `A4 = Q ⊙ S`, undoing the
insertions `(△*)△` (`ι⁻¹`), the rearrangement `γ_{M,N} = κ ; σ ; κ⁻¹` of the shadow isomorphism (`gammaLower`, the node's `(θ2)`) and
`λ_esh` at `(P, N ⊙ (T ⊙ M))`, then reading the esh word as `C5^{T_A}`, equals the cancellation `P_C^{A4} = pre ; (P_C ⊗ 1)^`, the
slot-generic straightening `Ψ_1 ; e_B` of the pentagon, `B4` read as `C4^{T_A}` and the slot family `σ_{T_A}` of `γ₂`. Proof (the
node's steps 11-12). (1) `Z4 → Z5 := pre⁰ ; (P_C ⊗ 1)^` cancels `C*_2 ⊙ C_5` in `Q ⊙ ⟨M ⊙ T ⊙ N⟩` with `C_5` moved to the front by the
cells `(k1), (k2)` of `κ_{A,A}(M, T ⊙ N)` and the assembly `u` (`lem_unit_equivalences_agree`, `lem_whisker_cancel_equivalence`, the
tensorator); the remaining cells `(k3), (k4), (k5), (s1)-(s4), κ_{A,A}(N,M)⁻¹` of `γ_{M,N}` and `[G2]-[G6]` of `λ_esh`, taken with a
1-cell `Z` in the slot of the cancelled pair, form the slot-generic family `Ψ⁰_Z` (kinds (α)-(ε) of `lem_slot_generic_cells_decompose`);
by `slotGenericCells_decompose` at `Z₁ = C*_2`, `Z₂ = C_5`, `K = C_1`, `u ; Ψ⁰_{C*_2 ⊙ C_5} = [rest]`, so `Q ◁ γ_{M,N} ; λ_esh = pre⁰ ; Ψ⁰_{Z₀}
; (F-comp) ; [G1]…` and, by the naturality of `Ψ⁰` at `P_C`, `= (Z4 → Z5) ; Ψ⁰_1 ; [G2]-[G6]` (region (F13)). (2) The insertions `(△*)△`
act on the strand segments after the triangle `(C_5, E_6)` and after `N`, on blocks disjoint from the cells of `Z4 → Z5` (region
(F11), the interchange law and the naturality of the tensorator), and `Ψ⁰` is natural in the 1-cells on those segments (the same
lemmas as for the naturality in the slot), so `Ψ⁰_1 ; [G2]-[G6]` at the inserted triangles is `str := Ψ_1 ; e_B ; (B4 → C4^{T_A}) ;
σ_{T_A}`, the pentagon's cells read with `T*_A`, `T_A` in the segments (region (F16)). (3) The identification of `pre⁰` with the inserted
triangles against `pentLPre` (the generator's opening of `S`) and of `Ψ⁰` with `pentLPsi` is the bridge between the generator's opening
and `kappaLower` recorded in `def_compare_3_shadows_pentagon_words`: constraint cells, by the coherence of `a, L, R` and the tensorator
(`mathlib_bicategory_coherence`, `lem_tensorator_natural`). -/
theorem leftComposite_straightening_bridge :
    (pentLQplus d M N P ◁ (pentLIota d M N P).inv) ≫ (pentLQplus d M N P ◁ (pentLTheta2 d M N).hom) ≫
        d.lambdaEsh P (N ≫ (d.T ≫ M)) ≫ (pentLEshT d M N P).hom =
      pentLPCA4 d M N P ≫ (pentLPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentLEB d M N P).hom ≫
        (pentLB4ToC4Slot d M N P).hom ≫ (gamma2Slot d M N P d.T).hom := by
  rw [leftComposite_straightening_core d M N P, reassoc_of% (leftComposite_opening_bridge d M N P)]
  change pentLPre d M N P ≫ 𝟙 _ ≫ (pentLFrameA d M N P).map d.coevCounit ≫ _ =
    (pentLPre d M N P ≫ (pentLFrameA d M N P).map d.coevCounit) ≫ _
  simp only [Category.id_comp, Category.assoc]

end TwoDualizableData

end Cattrace
