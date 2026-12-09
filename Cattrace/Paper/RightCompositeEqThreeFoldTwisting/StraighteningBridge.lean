import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore

/-!
# `lem_right_composite_straightening_bridge`

The identity `rightComposite_straightening_bridge` of the right composite's chase (the regions (F11'), (F13'), (F16') of the mirror
figure): the rearrangement `γ'_{N,P}` of the upper shadow isomorphism and `λ_esh` against the generated `pre'`, `Ψ'_1`, `e'_B` and the
right slot family of `γ₂`, between `A4'` and `A6'`. Proved from its two sub-nodes `lem_right_composite_opening_bridge` (`StraighteningBridge/OpeningBridge`) and
`lem_right_composite_straightening_core` (`StraighteningBridge/StraighteningCore`): `P_C^{A4'} = pre' ; P_C` and the two identities compose
(the mirror of `LeftCompositeEqThreeFoldTwisting.StraighteningBridge`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_right_composite_straightening_bridge`** ((F11'), (F13'), (F16') of the mirror figure): the rearrangement `γ'_{N,P}` of the upper
shadow isomorphism and `λ_esh` against the generated `pre'`, `Ψ'_1`, `e'_B` and the right slot family of `γ₂`, between `A4'` and `A6'`.
Proved from the opening bridge `rightComposite_opening_bridge` ((F11') with the identification of `pre⁰'` and `pre'`) and the core
`rightComposite_straightening_core` (the rest): `P_C^{A4'} = pre' ; P_C` by definition, the core rewrites the hand-built tail, and the
opening bridge folds the head into `pre'`. -/
theorem rightComposite_straightening_bridge :
    (pentRQplus d M N P ◁ (pentRSOpen d M N P).inv) ≫ ((pentRIota d M N P).inv ▷ d.sh.obj M) ≫
        ((pentRTheta2 d N P).hom ▷ d.sh.obj M) ≫
        d.lambdaEsh (P ≫ (d.upperShadowDatum.T ≫ N)) M ≫ (pentREshT d M N P).hom =
      pentRPCA4 d M N P ≫ (pentRPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentREB d M N P).hom ≫
        (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom := by
  rw [rightComposite_straightening_core d M N P]
  change _ = (pentRPre d M N P ≫ (pentRFrameA d M N P).map d.coevCounit) ≫ _
  rw [← rightComposite_opening_bridge d M N P]
  simp only [Category.assoc]


end TwoDualizableData

end Cattrace
