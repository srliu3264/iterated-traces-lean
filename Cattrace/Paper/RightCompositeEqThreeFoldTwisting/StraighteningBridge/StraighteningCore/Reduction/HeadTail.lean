import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells

/-!
# `lem_right_composite_core_reduction`, part (R1'): the head and the tail of `θ'2`

`θ'2 = pentRTheta2 = γ^{up}_{N,P} = β⁻¹ ; κ°(N, T' ⊙ P) ; σ° ; κ°(P, T' ⊙ N)⁻¹ ; β` (`gammaUpper`, `gammaMirror`), and G1's head
`kappaHeadR = β⁻¹ ≪≫ κ°(N, T' ⊙ P)` is literally its first two links (on the right the whole `κ°` is the head: the pair `C*_7 ⊗ C*_2` is
stacked at the END of the mirror necklace). So `(θ'2).hom = (kappaHeadR).hom ; (σ°.hom ; κ°(P, N)⁻¹ ; β.hom)`: the tail acts on the
mirror necklace `R•_I ⊙ (E*_8 ⊗ E*_8) ⊙ ((U ⊗ N) ⊗ (U ⊗ P)) ⊙ P^{mir} ⊙ (C*_7 ⊗ C*_2) ⊙ R_I` (the words inside are in the atoms of
`d.upperShadowDatum`; G1's `kappaHeadR` meets them by `≫`, defeq). The mirror of the left's `lcr_theta2_hom`. PLAN.md §4.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (N P : A ⟶ A)

/-- (R1') `θ'2` splits as G1's head `κ' = kappaHeadR` and the tail `σ°(N, P) ; κ°(P, N)⁻¹ ; β(P ⊙ T' ⊙ N)`. -/
theorem rcr_theta2_hom :
    (pentRTheta2 d N P).hom =
      (kappaHeadR d N P).hom ≫
        ((ShadowDatum.sigmaMirror d.upperShadowDatum d.upperShadowDatum N P).hom ≫
          (ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum P N).inv ≫
          (ShadowDatum.shadowTransportIso d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom) := by
  change ((ShadowDatum.shadowTransportIso d.upperShadowDatum (N ≫ (d.upperShadowDatum.T ≫ P))).symm ≪≫
      (ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum N P ≪≫
        ShadowDatum.sigmaMirror d.upperShadowDatum d.upperShadowDatum N P ≪≫
        (ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum P N).symm) ≪≫
      ShadowDatum.shadowTransportIso d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom =
    ((ShadowDatum.shadowTransportIso d.upperShadowDatum (N ≫ (d.upperShadowDatum.T ≫ P))).symm ≪≫
      ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum N P).hom ≫
      ((ShadowDatum.sigmaMirror d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum P N).inv ≫
        (ShadowDatum.shadowTransportIso d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom)
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]

end TwoDualizableData

end Cattrace
