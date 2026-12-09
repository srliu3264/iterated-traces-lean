import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural

/-!
# `lem_left_composite_core_reduction`, part (R1): the head and the tail of `θ2`

`θ2 = pentLTheta2 = gammaLower = κ(M, T ⊙ N) ; σ ; κ(N, T ⊙ M)⁻¹`, and `kappaLower` is the chain of the library's tails
`kappaTail_j = (k_j) ≪⊗≫ … ≪⊗≫ (k20)` (`ShadowRearrangementKappaNatural`, `kappaLower_eq_tail`). G1's `kappaHead`
(`OpeningCells`) is its first seven links `(k1) … (k7)`, so `θ2 = kappaHead ; (k8) … (k20) ; σ ; κ(N, T ⊙ M)⁻¹` once the target of
`kappaHead` is read in the atoms of `lowerDatum d` (`lcrHeadTgt`; the coherence glue `⊗≫` is found syntactically, and
`d.coev`, `(lowerDatum d).coev` are different atoms). PLAN.md §2.1 (R1), §7.7.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N : A ⟶ A)

/-- The target of G1's `kappaHead` written with the fields of `lowerDatum d` (the atoms of `kappaLower`'s own words), so that the
coherence glue `⊗≫` towards `kappaTail₈` is found. -/
abbrev lcrHeadTgt : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (((lowerDatum d).coev ⊗ₘ (lowerDatum d).coev) ≫ (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))

theorem lcr_theta2_hom :
    (pentLTheta2 d M N).hom =
      (kappaHead d M N).hom ≫
        (𝟙 (lcrHeadTgt d M N) ⊗≫ ((ShadowDatum.kappaTail₈ (lowerDatum d) (lowerDatum d) M N).hom ≫
          (ShadowDatum.sigmaLower (lowerDatum d) (lowerDatum d) M N).hom ≫
          (ShadowDatum.kappaLower (lowerDatum d) (lowerDatum d) N M).inv)) := by
  rw [pentLTheta2, ShadowDatum.gammaLower, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ShadowDatum.kappaLower_eq_tail]
  simp only [ShadowDatum.kappaTail₁, ShadowDatum.kappaTail₂, ShadowDatum.kappaTail₃,
    ShadowDatum.kappaTail₄, ShadowDatum.kappaTail₅, ShadowDatum.kappaTail₆, ShadowDatum.kappaTail₇, kappaHead,
    bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Category.assoc]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  rfl


end TwoDualizableData

end Cattrace
