import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.ThreeFoldTwistingMap

/-!
# Small lemmas shared by the bridges of the two composites (`lem_left_composite_eq_3_fold_twisting` and its right twin)

* The `eqToHom`s of the definitional values of the penumbra functors `⟨−⟩`, `⟨⟨−⟩`, `⟨⟨−⟩⟩`, `⟨−⟩⟩` on objects (`sh_obj`, `csh_obj`,
  `dsh_obj`, `esh_obj`, all `rfl`) absorbed into the following cell, also whiskered: the openings `twistStage1`, `pentLIota`,
  `pentLA3Open`, `twistStage5`, `pentLEshT` begin or end with such an `eqToIso`, and the `bicategory` tactic needs the
  1-cells in their expanded form.
* `twistTRemove`, `twistTStarRemove`, `twistDeltaTensor` on the nose (`rfl`), for rewriting with the naturality lemmas of the
  tensorator.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- `eqToHom` of the (definitional) value of `⟨−⟩⟩` on objects, absorbed into the following cell. -/
theorem eqToHom_esh_comp {X : A ⟶ A} (p : d.esh.obj X = d.evDual ≫ ((𝟙 d.dual ⊗ₘ X) ≫ d.ev))
    {Y : unitObj B ⟶ unitObj B} (g : d.evDual ≫ ((𝟙 d.dual ⊗ₘ X) ≫ d.ev) ⟶ Y) : eqToHom p ≫ g = g :=
  Category.id_comp g

/-- `eqToHom` of the (definitional) value of `⟨⟨−⟩` on objects, absorbed into the following cell. -/
theorem eqToHom_csh_comp {X : A ⟶ A} (p : d.csh.obj X = d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))
    {Y : unitObj B ⟶ unitObj B} (g : d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⟶ Y) : eqToHom p ≫ g = g :=
  Category.id_comp g

/-- `eqToHom` of the (definitional) value of `⟨−⟩` on objects, absorbed into the following cell. -/
theorem eqToHom_sh_comp {X : A ⟶ A} (p : d.sh.obj X = d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))
    {Y : unitObj B ⟶ unitObj B} (g : d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⟶ Y) : eqToHom p ≫ g = g :=
  Category.id_comp g

/-- `eqToHom` of the value of `⟨−⟩` on objects, whiskered on the right and absorbed into the following cell. -/
theorem eqToHom_sh_whiskerRight_comp {X : A ⟶ A}
    (p : d.sh.obj X = d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) (Q : unitObj B ⟶ unitObj B)
    {Y : unitObj B ⟶ unitObj B} (g : (d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ Q ⟶ Y) :
    eqToHom p ▷ Q ≫ g = g := by
  change 𝟙 (d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ▷ Q ≫ g = g
  rw [id_whiskerRight, Category.id_comp]

/-- `eqToHom` of the value of `⟨⟨−⟩⟩` on objects, whiskered on the left and absorbed into the following cell. -/
theorem whiskerLeft_eqToHom_dsh_comp (f : unitObj B ⟶ unitObj B) {X : A ⟶ A}
    (p : d.dsh.obj X = d.evDual ≫ (braid d.dual A ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))
    {Y : unitObj B ⟶ unitObj B} (g : f ≫ (d.evDual ≫ (braid d.dual A ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⟶ Y) :
    f ◁ eqToHom p ≫ g = g := by
  change f ◁ 𝟙 (d.evDual ≫ (braid d.dual A ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ g = g
  rw [whiskerLeft_id, Category.id_comp]

/-- `twistTRemove` on the nose: `(U ⊗ △_A⁻¹) ; ι_{A*,A}`. -/
theorem twistTRemove_hom :
    (twistTRemove d).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.inv) ≫ ((tensorFun B).mapId (d.dual, A)).hom := rfl

/-- `twistTStarRemove` on the nose: `(U ⊗ (△*_A)⁻¹) ; ι_{A*,A}`. -/
theorem twistTStarRemove_hom :
    (twistTStarRemove d).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangleStarIso.inv) ≫ ((tensorFun B).mapId (d.dual, A)).hom := rfl

/-- `twistDeltaTensor` on the nose: `ι⁻¹ ; ((△ ; r°⁻¹ ; (T ◁ △*)) ⊗ U)`. -/
theorem twistDeltaTensor_hom :
    (twistDeltaTensor d).hom = ((tensorFun B).mapId (A, d.dual)).inv ≫
      (tensorFun B).map₂ ((d.triangle.hom ≫ (ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) := rfl

end TwoDualizableData

end Cattrace
