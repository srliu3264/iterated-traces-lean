import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core.Ins

/-!
# `rcrRS_squares`, core V: the generated side

The right-hand side of `rcr_start_boundary` (`gen_start`'s left side: conn' whiskered by the tail, then `topSinkUnnest⁻¹` and the
glue) is, up to casts, the common cell `rsW` (`rs_right`): conn''s cast cells are peeled by `kit_closure`, `Σ_R` is `rs_braidT`,
the two insertions are `rs_insR₁`, `rs_insR₂`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.RSCore
open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.CastConj
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
noncomputable section
variable (d : TwoDualizableData A) (M N P : A ⟶ A)

set_option maxHeartbeats 4000000 in
/-- **The generated side**: the right-hand side of `rcr_start_boundary` is conjugate by casts to the common cell `rsW`. -/
theorem rs_right : CastConj (rsW d M N P)
    (((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P)) := by
  rw [rs_W_split]
  simp only [connR, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  -- conn''s casts before `Σ_R`
  repeat (refine CastConj.comp_left (by kit_closure) ?_)
  refine CastConj.comp (rs_braidT d M N P) ?_
  -- the casts between `Σ_R` and the `T*` insertion
  repeat (refine CastConj.comp_left (by kit_closure) ?_)
  refine CastConj.cast_left (rs_isCast_J₁ d M N P) ?_
  refine CastConj.comp (rs_insR₁ d M N P) ?_
  -- the glue before the `T` insertion
  repeat (refine CastConj.comp_left (by kit_closure) ?_)
  refine CastConj.cast_left (rs_isCast_J₃ d M N P) ?_
  refine CastConj.cast_right ?_ (rs_isCast_J₅ d M N P)
  refine CastConj.comp_right (rs_insR₂ d M N P) ?_
  -- the tail: glue, `topSinkUnnest⁻¹`, glue
  repeat (first | refine IsCast.comp (by kit_closure) ?_ | kit_closure)

end
end Cattrace.RSCore
