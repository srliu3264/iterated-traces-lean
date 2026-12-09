import Cattrace.Bicategory.Monoidal.SlotUnitForms.Inserts
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges

/-!
# Support for the right reading lemmas of block D' (`lem_right_composite_closed_core`, part HandRead.Support.D)

The generic core of the rung `hsR_DG4` (RIGHT_HAND.md §1.1 row D' and §1.2 [G2]-[G4]): the pseudonaturality of the braiding at
`(U_V, f)`, the merge of the boxes `f ⊗ U` and `g ⊗ U`, the inverse pseudonaturality at `(U_V, f ⊙ g)` and the split of `U ⊗ (f ⊙ g)`
compose to the inverse pseudonaturality at `(U_V, g)` alone (`braidNat_two_events'`), and that cell on `g` exchanges with any 2-cell
on the box `U ⊗ f` before it (the interchange law). G4 worker.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `β_f ▷ (g ⊗ U) ; merge ; β_{f ⊙ g}⁻¹ ; split = (U ⊗ f) ◁ β_g⁻¹`, up to the associators: the pseudonaturality of `b` at a
composite is the composite of the pseudonaturalities (`braidNat_two_events'`). -/
theorem hsRGen_mergeBox_core (V X : B) (f g : X ⟶ X) :
    (braidNat (𝟙 V) f).hom ▷ (g ⊗ₘ 𝟙 V) ≫ (α_ (braid V X) (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V)).hom ≫
        braid V X ◁ (tensorRightComp f g V).hom ≫ (braidNat (𝟙 V) (f ≫ g)).inv ≫
        (tensorLeftComp V f g).inv ▷ braid V X ≫ (α_ (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g) (braid V X)).hom =
      (α_ (𝟙 V ⊗ₘ f) (braid V X) (g ⊗ₘ 𝟙 V)).hom ≫ (𝟙 V ⊗ₘ f) ◁ (braidNat (𝟙 V) g).inv := by
  rw [braidNat_two_events']
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
  simp only [whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The hand side of the merge-box rung as one 2-cell: `β_f`, the merge, `β_{f ⊙ g}⁻¹`, the split, then a 2-cell `σ` on the box `U ⊗ f`
(the dictionaries' splits of the box). -/
abbrev hsRGenMergeL (V X : B) (f g : X ⟶ X) {Q : V ⊗ X ⟶ V ⊗ X} (σ : 𝟙 V ⊗ₘ f ⟶ Q) :
    ((𝟙 V ⊗ₘ f) ≫ braid V X) ≫ (g ⊗ₘ 𝟙 V) ⟶ Q ≫ ((𝟙 V ⊗ₘ g) ≫ braid V X) :=
  (braidNat (𝟙 V) f).hom ▷ (g ⊗ₘ 𝟙 V) ≫ (α_ (braid V X) (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V)).hom ≫
    braid V X ◁ (tensorRightComp f g V).hom ≫ (braidNat (𝟙 V) (f ≫ g)).inv ≫
    (tensorLeftComp V f g).inv ▷ braid V X ≫ (α_ (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g) (braid V X)).hom ≫
    σ ▷ ((𝟙 V ⊗ₘ g) ≫ braid V X)

/-- The engine side: `σ` on the box, then `β_g⁻¹` (the engine's transport of the box `g` across the crossing). -/
abbrev hsRGenMergeR (V X : B) (f g : X ⟶ X) {Q : V ⊗ X ⟶ V ⊗ X} (σ : 𝟙 V ⊗ₘ f ⟶ Q) :
    ((𝟙 V ⊗ₘ f) ≫ braid V X) ≫ (g ⊗ₘ 𝟙 V) ⟶ Q ≫ ((𝟙 V ⊗ₘ g) ≫ braid V X) :=
  (α_ (𝟙 V ⊗ₘ f) (braid V X) (g ⊗ₘ 𝟙 V)).hom ≫ σ ▷ (braid V X ≫ (g ⊗ₘ 𝟙 V)) ≫ Q ◁ (braidNat (𝟙 V) g).inv

/-- The merge-box rung's core, exchanged past the 2-cell `σ` on the box `U ⊗ f` (the interchange law). -/
theorem hsRGen_mergeBox_exchange (V X : B) (f g : X ⟶ X) {Q : V ⊗ X ⟶ V ⊗ X} (σ : 𝟙 V ⊗ₘ f ⟶ Q) :
    hsRGenMergeL V X f g σ = hsRGenMergeR V X f g σ := by
  simp only [hsRGenMergeL, hsRGenMergeR]
  rw [reassoc_of% (hsRGen_mergeBox_core V X f g), whisker_exchange]

variable {A : B}

/-- The splits of the hand's box `U ⊗ (P ⊙ T' ⊙ N)` into the engine's events `U ⊗ P`, `U ⊗ T*_A`, `U ⊗ N` (the two tensorators and
`pentRTStar` on the carried `T'`): the common 2-cell of the dictionaries of block D'. -/
noncomputable def hsRDSplit (d : TwoDualizableData A) (N P : A ⟶ A) :
    𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N)) ⟶ (𝟙 d.dual ⊗ₘ P) ≫ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N)) :=
  (tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv ≫
    (𝟙 d.dual ⊗ₘ P) ◁ ((tensorLeftComp d.dual d.upperShadowDatum.T N).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))).hom ▷ (𝟙 d.dual ⊗ₘ N))

end TwoDualizableData

end Cattrace
