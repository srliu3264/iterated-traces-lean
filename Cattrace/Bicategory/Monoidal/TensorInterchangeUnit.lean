import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.TensorInterchangeLeft

/-!
# Merging a unit 1-cell along a unit strand: the interchange 2-cells against the unitors

DAG node `lem_tensor_interchange_unit_strand_unitor`. Let `(B, ⊗, I)` be a monoidal bicategory
(`Cattrace.MonoidalBicategoryStruct`; only the tensor product pseudofunctor is used), `Z` a 0-cell with
unit 1-cell `U := 𝟙 Z`, and for a 1-cell `x` write `X_x := x ⊗ₘ 𝟙 Z` and `Y_x := 𝟙 Z ⊗ₘ x` (a 1-cell acting
on one strand while the strand `Z` is carried along). The merging 2-cells along the unit strand,
`φ_{x,y} = tensorRightMerge x y Z : X_x ⊙ X_y ⇒ X_{x ⊙ y}` (`lem_tensor_interchange_unit_strand_assoc`)
and `ψ_{x,y} = tensorLeftMerge x y Z : Y_x ⊙ Y_y ⇒ Y_{x ⊙ y}` (`lem_tensor_unit_interchange_assoc`), are
the inverse tensorator followed by the removal of the doubled unit strand `U ⊙ U` by its unitor. When
one of the two factors is a unit 1-cell `U_Y`, merging and then removing it by the unitor of `B(−, −)`
inside `⊗` is the same as removing the unit factor `X_{U_Y} = U_Y ⊗ U` by the unit constraint
`ι_{Y,Z} = tensor.mapId (Y, Z) : U_Y ⊗ U ⇒ U_{Y ⊗ Z}` of `⊗` and then the unitor of `B`:

* `tensorRightMerge_id_right`: `φ_{f,U_Y} ; (r_f ⊗ 1_U) = (X_f ◁ ι_{Y,Z}) ; r_{X_f}`;
* `tensorRightMerge_id_left`: `φ_{U_X,f} ; (l_f ⊗ 1_U) = (ι_{X,Z} ▷ X_f) ; l_{X_f}`;
* `tensorLeftMerge_id_right`, `tensorLeftMerge_id_left`: the same for `ψ` and `Y_f`.

These are the right and left unit axioms of the pseudofunctor `⊗` (Mathlib's `map₂_right_unitor`,
`map₂_left_unitor`) at the 1-cells `(f, U)` of `B × B`, whose unitors are componentwise, read with the
tensorator inverted and with `l_U = r_U` (`unitors_equal`) where the merging cell uses the other unitor.
They are the identities the paper's circuit diagrams assume when a unit 1-cell on a strand is drawn as
nothing (Campbell–Ponto, Section 6, lines 1048-1050; Stay, `ccb.tex` lines 694-696, "any 2-morphism
involving the tensorator is the same no matter how it is inserted"), and they are what the unit
axioms (P5)-(P8) of the penumbra of Theorem 6.18 need at the step "`Φ = id_{X_M}`" (DAG nodes
`lem_penumbra_B_P5` to `_P8`, steps 7-9 of `lem_penumbra_B_P6`).

## Conventions

As in `Cattrace.Bicategory.Monoidal.TensorInterchange`: composition is diagrammatic (`f ≫ g` is "`f` then
`g`", the paper's `f ⊙ g`), `x ⊗ₘ y` is `tensor.map (x ×ₘ y)`, 2-cells of `B × B` are pairs, the
tensorator `χ` is `tensor.mapComp`, the unit constraint `ι` is `tensor.mapId`, and `α ⊗ 𝟙` on 2-cells is
`tensor.map₂ (α ×ₘ 𝟙 _)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `φ_{f,U_Y} ; (r_f ⊗ 1_U) = (X_f ◁ ι_{Y,Z}) ; r_{X_f}` (DAG node `lem_tensor_interchange_unit_strand_unitor`
(i)): merging the unit factor `X_{U_Y}` into `X_f` and removing `f ⊙ U_Y` by the right unitor of `B(X, Y)`
inside `⊗` equals removing `X_{U_Y} = U_Y ⊗ U` by the unit constraint `ι_{Y,Z}` of `⊗` and then the right
unitor of `B`.

**Proof.** `φ_{f,U_Y} ; (r_f ⊗ 1) = χ⁻¹ ; ⊗((1_{f ⊙ U_Y}, l_U) ; (r_f, 1_U)) = χ⁻¹ ; ⊗(r_f, l_U)` by the
functoriality of `⊗` on 2-cells (`map₂_comp`, composition in `B × B` being componentwise), and
`(r_f, l_U) = (r_f, r_U) = r_{(f,U)}` by `l_U = r_U` (`unitors_equal`), the right unitor of `B × B` being
componentwise; the right unit axiom of `⊗` (`map₂_right_unitor`) gives
`⊗(r_{(f,U)}) = χ_{(f,U),U_{(Y,Z)}} ; (X_f ◁ ι_{Y,Z}) ; r_{X_f}`, and `χ⁻¹ ; χ` cancels. ∎ -/
theorem tensorRightMerge_id_right {X Y : B} (f : X ⟶ Y) (Z : B) :
    tensorRightMerge f (𝟙 Y) Z ≫ (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 Z)) =
      (f ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).mapId (Y, Z)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Z)).hom := by
  have e : (𝟙 (f ≫ 𝟙 Y) ×ₘ (λ_ (𝟙 Z)).hom) ≫ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 Z)) = (ρ_ (f ×ₘ 𝟙 Z)).hom := by
    refine Prod.ext ?_ ?_
    · show 𝟙 (f ≫ 𝟙 Y) ≫ (ρ_ f).hom = (ρ_ f).hom
      simp
    · show (λ_ (𝟙 Z)).hom ≫ 𝟙 (𝟙 Z) = (ρ_ (𝟙 Z)).hom
      simp [unitors_equal]
  rw [tensorRightMerge, Category.assoc, ← PrelaxFunctor.map₂_comp, e, (tensorFun B).map₂_right_unitor]
  show ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (𝟙 Y ×ₘ 𝟙 Z)).inv ≫
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (𝟙 Y ×ₘ 𝟙 Z)).hom ≫
        (f ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).mapId (Y, Z)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Z)).hom = _
  rw [Iso.inv_hom_id_assoc]

/-- `φ_{U_X,f} ; (l_f ⊗ 1_U) = (ι_{X,Z} ▷ X_f) ; l_{X_f}` (DAG node `lem_tensor_interchange_unit_strand_unitor`
(ii)): the mirror of `tensorRightMerge_id_right` for a unit factor on the left, by the left unit axiom
of `⊗` (`map₂_left_unitor`); here the unitor inside the merging cell is already `l_U`, so `unitors_equal`
is not needed. -/
theorem tensorRightMerge_id_left {X Y : B} (f : X ⟶ Y) (Z : B) :
    tensorRightMerge (𝟙 X) f Z ≫ (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 Z)) =
      ((tensorFun B).mapId (X, Z)).hom ▷ (f ⊗ₘ 𝟙 Z) ≫ (λ_ (f ⊗ₘ 𝟙 Z)).hom := by
  have e : (𝟙 (𝟙 X ≫ f) ×ₘ (λ_ (𝟙 Z)).hom) ≫ ((λ_ f).hom ×ₘ 𝟙 (𝟙 Z)) = (λ_ (f ×ₘ 𝟙 Z)).hom := by
    refine Prod.ext ?_ ?_
    · show 𝟙 (𝟙 X ≫ f) ≫ (λ_ f).hom = (λ_ f).hom
      simp
    · show (λ_ (𝟙 Z)).hom ≫ 𝟙 (𝟙 Z) = (λ_ (𝟙 Z)).hom
      simp
  rw [tensorRightMerge, Category.assoc, ← PrelaxFunctor.map₂_comp, e, (tensorFun B).map₂_left_unitor]
  show ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Z) (f ×ₘ 𝟙 Z)).inv ≫
      ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Z) (f ×ₘ 𝟙 Z)).hom ≫
        ((tensorFun B).mapId (X, Z)).hom ▷ (f ⊗ₘ 𝟙 Z) ≫ (λ_ (f ⊗ₘ 𝟙 Z)).hom = _
  rw [Iso.inv_hom_id_assoc]

/-- `ψ_{f,U_Y} ; (1_U ⊗ r_f) = (Y_f ◁ ι_{Z,Y}) ; r_{Y_f}` (DAG node `lem_tensor_interchange_unit_strand_unitor`
(iii)): `tensorRightMerge_id_right` for the unit strand on the left (`tensorLeftMerge` of
`Cattrace.Bicategory.Monoidal.TensorInterchangeLeft`), by the right unit axiom of `⊗` and `unitors_equal`. -/
theorem tensorLeftMerge_id_right {X Y : B} (f : X ⟶ Y) (Z : B) :
    tensorLeftMerge f (𝟙 Y) Z ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (ρ_ f).hom) =
      (𝟙 Z ⊗ₘ f) ◁ ((tensorFun B).mapId (Z, Y)).hom ≫ (ρ_ (𝟙 Z ⊗ₘ f)).hom := by
  have e : ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 (f ≫ 𝟙 Y)) ≫ (𝟙 (𝟙 Z) ×ₘ (ρ_ f).hom) = (ρ_ (𝟙 Z ×ₘ f)).hom := by
    refine Prod.ext ?_ ?_
    · show (λ_ (𝟙 Z)).hom ≫ 𝟙 (𝟙 Z) = (ρ_ (𝟙 Z)).hom
      simp [unitors_equal]
    · show 𝟙 (f ≫ 𝟙 Y) ≫ (ρ_ f).hom = (ρ_ f).hom
      simp
  rw [tensorLeftMerge, Category.assoc, ← PrelaxFunctor.map₂_comp, e, (tensorFun B).map₂_right_unitor]
  show ((tensorFun B).mapComp (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ 𝟙 Y)).inv ≫
      ((tensorFun B).mapComp (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ 𝟙 Y)).hom ≫
        (𝟙 Z ⊗ₘ f) ◁ ((tensorFun B).mapId (Z, Y)).hom ≫ (ρ_ (𝟙 Z ⊗ₘ f)).hom = _
  rw [Iso.inv_hom_id_assoc]

/-- `ψ_{U_X,f} ; (1_U ⊗ l_f) = (ι_{Z,X} ▷ Y_f) ; l_{Y_f}` (DAG node `lem_tensor_interchange_unit_strand_unitor`
(iv)): the mirror of `tensorLeftMerge_id_right`, by the left unit axiom of `⊗`. -/
theorem tensorLeftMerge_id_left {X Y : B} (f : X ⟶ Y) (Z : B) :
    tensorLeftMerge (𝟙 X) f Z ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (λ_ f).hom) =
      ((tensorFun B).mapId (Z, X)).hom ▷ (𝟙 Z ⊗ₘ f) ≫ (λ_ (𝟙 Z ⊗ₘ f)).hom := by
  have e : ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 (𝟙 X ≫ f)) ≫ (𝟙 (𝟙 Z) ×ₘ (λ_ f).hom) = (λ_ (𝟙 Z ×ₘ f)).hom := by
    refine Prod.ext ?_ ?_
    · show (λ_ (𝟙 Z)).hom ≫ 𝟙 (𝟙 Z) = (λ_ (𝟙 Z)).hom
      simp
    · show 𝟙 (𝟙 X ≫ f) ≫ (λ_ f).hom = (λ_ f).hom
      simp
  rw [tensorLeftMerge, Category.assoc, ← PrelaxFunctor.map₂_comp, e, (tensorFun B).map₂_left_unitor]
  show ((tensorFun B).mapComp (𝟙 Z ×ₘ 𝟙 X) (𝟙 Z ×ₘ f)).inv ≫
      ((tensorFun B).mapComp (𝟙 Z ×ₘ 𝟙 X) (𝟙 Z ×ₘ f)).hom ≫
        ((tensorFun B).mapId (Z, X)).hom ▷ (𝟙 Z ⊗ₘ f) ≫ (λ_ (𝟙 Z ⊗ₘ f)).hom = _
  rw [Iso.inv_hom_id_assoc]

end Cattrace.MonoidalBicategory
