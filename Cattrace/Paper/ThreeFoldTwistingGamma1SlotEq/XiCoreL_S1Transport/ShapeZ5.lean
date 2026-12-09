import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW1

/-! # `XiCoreL_S1Transport.ShapeZ5`: the Z shape (piece A), part 5 — the hole-free square as a framed pasting, the sink form's naturality

* `xcLS1_tz_holeFree_sP`: HoleFree's `xcLS1_t_holeFree_sq` read as `(sinkBottomPast F g).symm = squarePaste κ⁻.symm (framed (squarePaste 𝕋₁ 𝔼₁))`.
* `xcLS1_tz_SinkBr_conj`: the sink form at a composite unit constraint `κ ≪≫ ι'` is the sink form at `ι'` behind the conversions `κ`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section HoleFree
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (g : R ⟶ R') {e : R ⟶ R} {e' : R' ⟶ R'} (ι : e ≅ 𝟙 R) (ι' : e' ≅ 𝟙 R')

/-- The erase square of the hole-free letter `g` (𝔼's square for `u ◁ g`). -/
abbrev xcLS1_tz_eraseSq : ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R) ≫ g ≅ (𝟙 (unitObj B) ⊗ₘ g) ≫ ((𝟙 (unitObj B) ⊗ₘ e') ≫ lunit R') :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat g).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso ι ι' g)) _ ≪≫ α_ _ _ _

/-- **The hole-free letter shape as a column**: the sink carried back past `g` is the pasting of the pair-grouping `κ⁻` (bookkeeping) over the
framed pasting of `𝕋`'s and `𝔼`'s squares at `g` (`HoleFree.xcLS1_t_holeFree_sq`, rearranged). -/
theorem xcLS1_tz_holeFree_sP :
    (sinkBottomPast F g).symm =
      squarePaste (slotKappaInv y₁ y₂ g).symm
        (xcLS1_tz_fr (xcLS1_tSinkBr F e ι).symm
          (squarePaste (whiskerNatLeft F (unitSwapIso ι ι' g)) (xcLS1_tz_eraseSq g ι ι')) (xcLS1_tSinkBr F e' ι').symm) := by
  rw [xcLS1_t_holeFree_sq F g ι ι']
  ext
  simp only [xcLS1_tz_fr, xcLS1_tz_eraseSq, squarePaste_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]

end HoleFree

section SinkForm
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R : B} {e e' : R ⟶ R} (κ : e ≅ e') (ι' : e' ≅ 𝟙 R)

omit [SymmetricMonoidalBicategory B] in
/-- A pair of 2-cells with an identity on the left is a composite of such pairs. -/
theorem xcLS1_tz_pair_comp {X Y Z W : B} (f : X ⟶ Y) {a b c : Z ⟶ W} (α : a ⟶ b) (β : b ⟶ c) :
    (𝟙 f ×ₘ (α ≫ β) : (f ×ₘ a : (X, Z) ⟶ (Y, W)) ⟶ f ×ₘ c) = (𝟙 f ×ₘ α) ≫ (𝟙 f ×ₘ β) :=
  Prod.ext (by simp) rfl

/-- The sink form at `κ ≪≫ ι'` is the sink form at `ι'` behind the conversions `κ` on the idle strand. -/
theorem xcLS1_tz_SinkBr_conj :
    xcLS1_tSinkBr F e (κ ≪≫ ι') =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) κ)) _ ≪≫
        whiskerLeftIso _ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) κ)) _) ≪≫
        xcLS1_tSinkBr F e' ι' := by
  ext
  simp only [xcLS1_tSinkBr, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [xcLS1_tz_pair_comp F κ.hom ι'.hom, xcLS1_tz_pair_comp (𝟙 (unitObj B)) κ.hom ι'.hom, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_comp]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

end SinkForm

end

end TwoDualizableData

end Cattrace
