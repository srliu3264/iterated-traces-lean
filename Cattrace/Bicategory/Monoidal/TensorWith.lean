import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.TensorInterchange

/-!
# Tensoring with a 0-cell: the pseudofunctors `− ⊗ Y` and `Y ⊗ −`

DAG node `def_tensor_with_0_cell`. In a monoidal bicategory `B` (Campbell–Ponto, Definition 6.3,
`literature/iterated_traces-src/iterated_traces.tex` lines 963-983; `Cattrace.MonoidalBicategoryStruct`)
with tensor pseudofunctor `⊗ : B × B → B`, every 0-cell `Y` gives two pseudofunctors `B → B`:

* `− ⊗ Y := ⊗ ∘ (1_B, Y)`, `X ↦ X ⊗ Y`, `f ↦ f ⊗ U_Y`, `α ↦ α ⊗ 1_{U_Y}` (Stay's "`f Y`", `ccb.tex`
  lines 700-702; the paper's strands `M ⊗ U_{A*}` of Figures `fig:penumbra_functors_B` and
  `fig:penumbra_maps_B`, read with the unit 1-cells it suppresses, Section 6 line 1048);
* `Y ⊗ − := ⊗ ∘ (Y, 1_B)`, `X ↦ Y ⊗ X`, `f ↦ U_Y ⊗ f`, `α ↦ 1_{U_Y} ⊗ α` (Stay's "`Y f`").

They are the composites of Mathlib's strictly unitary sections `Prod.sectL B Y : B ⥤ B × B`,
`X ↦ (X, Y)`, and `Prod.sectR Y B`, `X ↦ (Y, X)`, with `⊗` (`Pseudofunctor.comp`). Their constraints,
unfolded (the node's `χ^Y_{f,g}` and `ι^Y_X`, in Mathlib's directions `map (f ≫ g) ≅ map f ≫ map g`
and `map (𝟙 X) ≅ 𝟙 (obj X)`):

* composition: `(f ≫ g) ⊗ₘ 𝟙 Y ≅ (f ⊗ₘ 𝟙 Y) ≫ (g ⊗ₘ 𝟙 Y)` is `⊗` applied to the 2-cell
  `(𝟙 (f ≫ g), (λ_ (𝟙 Y)).inv) : (f ≫ g, 𝟙 Y) ⟶ (f ≫ g, 𝟙 Y ≫ 𝟙 Y)` of `B × B` (the composition
  constraint of the section, the inverse unitor of the unit strand), followed by the tensorator
  `⊗.mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)`; the paper's suppressed "interchange 2-cell
  `(M ⊗ U) ⊙ (N ⊗ U) ≅ (M ⊙ N) ⊗ U`" is its inverse. For `Y ⊗ −` the section's constraint is
  `((ρ_ (𝟙 Y)).inv, 𝟙 (f ≫ g))`. (The node and Stay write `r_{U_Y}^{-1}` for both; Mathlib's
  `Prod.sectL` uses `λ_ (𝟙 Y)` and `Prod.sectR` uses `ρ_ (𝟙 Y)`, and `λ_ (𝟙 Y) = ρ_ (𝟙 Y)` in every
  bicategory, `CategoryTheory.Bicategory.unitors_equal`, so the choice is immaterial.)
* unit: `𝟙 X ⊗ₘ 𝟙 Y ≅ 𝟙 (X ⊗ Y)` is the unit constraint `⊗.mapId (X, Y)` of `⊗` (the section's own
  unit constraint is an identity).

## Main definitions

* `Cattrace.MonoidalBicategory.tensorRight Y : B ⥤ᵖ B`, the pseudofunctor `− ⊗ Y`;
* `Cattrace.MonoidalBicategory.tensorLeft Y : B ⥤ᵖ B`, the pseudofunctor `Y ⊗ −`;
* `@[simp]` lemmas for their `obj`, `map`, `map₂`, `mapComp` (also as `hom` and `inv`) and `mapId`;
* their relation to the cells of `Cattrace.Bicategory.Monoidal.Basic`: `(tensorRight Y).mapComp f g`
  is the inverse of `tensorRightComp f g Y` (`tensorRight_mapComp_eq`), `(tensorLeft Y).mapComp f g` is
  the inverse of `tensorLeftComp Y f g` up to `unitors_equal` (`tensorLeft_mapComp_eq`), the merge
  2-cell `tensorRightMerge x y Z` of `Cattrace.Bicategory.Monoidal.TensorInterchange` (the
  `φ_{x,y}` of `lem_tensor_interchange_unit_strand_assoc`) is `((tensorRight Z).mapComp x y).inv`
  (`tensorRightMerge_eq_tensorRight_mapComp_inv`, `rfl`), and at `Y = I` the two pseudofunctors are
  definitionally the sources `rightUnitSource`, `leftUnitSource` of the unitors
  (`tensorRight_unitObj`, `tensorLeft_unitObj`, both `rfl`).

The pseudofunctor axioms for these constraints (the node's PROPERTIES: naturality,
associativity, the two unit axioms) are the axioms of the composite pseudofunctor, available as
`Pseudofunctor.map₂_whisker_left/right`, `map₂_associator`, `map₂_left_unitor`, `map₂_right_unitor`
of `tensorRight Y` and `tensorLeft Y`; they need no statement here.

## Caution

`Pseudofunctor.comp` is not reducible, so after one of the `mapComp`/`mapId` lemmas below has
fired the goal may not be type-correct at reducible transparency and further `simp`/`rw` can refuse to
rewrite; Mathlib's remedy in such files is `set_option backward.isDefEq.respectTransparency false in`
(see `Cattrace.Bicategory.StrongTransWhisker` and the node `def_pseudonatural_transformation_whisker`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The pseudofunctor `− ⊗ Y : B → B`, `X ↦ X ⊗ Y`, `f ↦ f ⊗ₘ 𝟙 Y`, `α ↦ α ⊗ 1_{U_Y}`: the composite
`⊗ ∘ (1_B, Y)` of Mathlib's section `Prod.sectL B Y`, `X ↦ (X, Y)`, with the tensor pseudofunctor
(DAG node `def_tensor_with_0_cell`; Stay's "`f Y`"; the paper's strand `M ⊗ U_{A*}`). At `Y = I` it
is `rightUnitSource B (tensorFun B) (unitObj B)`, the source of the right unitor
(`tensorRight_unitObj`). -/
def tensorRight (Y : B) : B ⥤ᵖ B :=
  (Prod.sectL B Y).toPseudofunctor.comp (tensorFun B)

/-- The pseudofunctor `Y ⊗ − : B → B`, `X ↦ Y ⊗ X`, `f ↦ 𝟙 Y ⊗ₘ f`, `α ↦ 1_{U_Y} ⊗ α`: the composite
`⊗ ∘ (Y, 1_B)` of Mathlib's section `Prod.sectR Y B`, `X ↦ (Y, X)`, with the tensor pseudofunctor
(DAG node `def_tensor_with_0_cell`; Stay's "`Y f`"; the paper's strand `U_{A*} ⊗ M`). At `Y = I` it
is `leftUnitSource B (tensorFun B) (unitObj B)`, the source of the left unitor
(`tensorLeft_unitObj`). -/
def tensorLeft (Y : B) : B ⥤ᵖ B :=
  (Prod.sectR Y B).toPseudofunctor.comp (tensorFun B)

section TensorRight

variable (Y : B)

@[simp] theorem tensorRight_obj (X : B) : (tensorRight Y).obj X = X ⊗ Y := rfl

@[simp] theorem tensorRight_map {X X' : B} (f : X ⟶ X') : (tensorRight Y).map f = f ⊗ₘ 𝟙 Y := rfl

@[simp] theorem tensorRight_map₂ {X X' : B} {f g : X ⟶ X'} (η : f ⟶ g) :
    (tensorRight Y).map₂ η = (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) := rfl

/-- The composition constraint `χ^Y_{f,g} : (f ≫ g) ⊗ₘ 𝟙 Y ≅ (f ⊗ₘ 𝟙 Y) ≫ (g ⊗ₘ 𝟙 Y)` of `− ⊗ Y`:
`⊗` applied to `(𝟙 (f ≫ g), (λ_ (𝟙 Y)).inv)`, then the tensorator of `⊗` at `(f, 𝟙 Y), (g, 𝟙 Y)`. -/
@[simp] theorem tensorRight_mapComp {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    (tensorRight Y).mapComp f g =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 Y)).symm) ≪≫
        (tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y) := rfl

/-- The `hom` of `χ^Y_{f,g}`, the node's `(1_{f ⊙ g} ⊗ l_{U_Y}^{-1}) ; χ_{(f,U_Y),(g,U_Y)}`. -/
@[simp] theorem tensorRight_mapComp_hom {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorRight Y).mapComp f g).hom =
      (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).inv) ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).hom := rfl

/-- The `inv` of `χ^Y_{f,g}`: the paper's interchange 2-cell `(f ⊗ U) ⊙ (g ⊗ U) ⇒ (f ⊙ g) ⊗ U`, i.e.
the inverse tensorator followed by `⊗` applied to `(𝟙 (f ≫ g), (λ_ (𝟙 Y)).hom)`. -/
@[simp] theorem tensorRight_mapComp_inv {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorRight Y).mapComp f g).inv =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).inv ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).hom) := rfl

/-- The unit constraint `ι^Y_X : 𝟙 X ⊗ₘ 𝟙 Y ≅ 𝟙 (X ⊗ Y)` of `− ⊗ Y` is the unit constraint `ι_{X,Y}` of
`⊗` (the section's unit constraint is an identity). -/
@[simp] theorem tensorRight_mapId (X : B) :
    (tensorRight Y).mapId X = (tensorFun B).mapId (X, Y) := by
  ext
  change (tensorFun B).map₂ (𝟙 (𝟙 X ×ₘ 𝟙 Y)) ≫ ((tensorFun B).mapId (X, Y)).hom = _
  rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- `χ^Y_{f,g}` is the inverse of the tensorator cell `tensorRightComp f g Y` of
`Cattrace.Bicategory.Monoidal.Basic`. -/
theorem tensorRight_mapComp_eq {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    (tensorRight Y).mapComp f g = (tensorRightComp f g Y).symm :=
  Iso.ext rfl

/-- The inverse of `χ^Y_{f,g}` is the `hom` of `tensorRightComp f g Y`: the merging of the unit
strand, the `φ_{f,g}` of `lem_tensor_interchange_unit_strand_assoc`. -/
theorem tensorRight_mapComp_inv_eq {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorRight Y).mapComp f g).inv = (tensorRightComp f g Y).hom := rfl

/-- The merge 2-cell `tensorRightMerge x y Z` of `Cattrace.Bicategory.Monoidal.TensorInterchange` is
the inverse of the composition constraint of `− ⊗ Z`, as the same term. -/
theorem tensorRightMerge_eq_tensorRight_mapComp_inv {X X' X'' : B} (x : X ⟶ X') (y : X' ⟶ X'') :
    tensorRightMerge x y Y = ((tensorRight Y).mapComp x y).inv := rfl

/-- At `Y = I`, `− ⊗ Y` is the source `rightUnitSource` of the right unitor, as the same term. -/
theorem tensorRight_unitObj :
    tensorRight (unitObj B) = rightUnitSource B (tensorFun B) (unitObj B) := rfl

end TensorRight

section TensorLeft

variable (Y : B)

@[simp] theorem tensorLeft_obj (X : B) : (tensorLeft Y).obj X = Y ⊗ X := rfl

@[simp] theorem tensorLeft_map {X X' : B} (f : X ⟶ X') : (tensorLeft Y).map f = 𝟙 Y ⊗ₘ f := rfl

@[simp] theorem tensorLeft_map₂ {X X' : B} {f g : X ⟶ X'} (η : f ⟶ g) :
    (tensorLeft Y).map₂ η = (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) := rfl

/-- The composition constraint `χ^{Y,left}_{f,g} : 𝟙 Y ⊗ₘ (f ≫ g) ≅ (𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g)` of `Y ⊗ −`:
`⊗` applied to `((ρ_ (𝟙 Y)).inv, 𝟙 (f ≫ g))`, then the tensorator of `⊗` at `(𝟙 Y, f), (𝟙 Y, g)`. -/
@[simp] theorem tensorLeft_mapComp {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    (tensorLeft Y).mapComp f g =
      (tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 Y)).symm (Iso.refl (f ≫ g))) ≪≫
        (tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g) := rfl

/-- The `hom` of `χ^{Y,left}_{f,g}`, the node's `(r_{U_Y}^{-1} ⊗ 1_{f ⊙ g}) ; χ_{(U_Y,f),(U_Y,g)}`. -/
@[simp] theorem tensorLeft_mapComp_hom {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorLeft Y).mapComp f g).hom =
      (tensorFun B).map₂ ((ρ_ (𝟙 Y)).inv ×ₘ 𝟙 (f ≫ g)) ≫
        ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g)).hom := rfl

/-- The `inv` of `χ^{Y,left}_{f,g}`: the inverse tensorator followed by `⊗` applied to
`((ρ_ (𝟙 Y)).hom, 𝟙 (f ≫ g))`. -/
@[simp] theorem tensorLeft_mapComp_inv {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorLeft Y).mapComp f g).inv =
      ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g)).inv ≫
        (tensorFun B).map₂ ((ρ_ (𝟙 Y)).hom ×ₘ 𝟙 (f ≫ g)) := rfl

/-- The unit constraint of `Y ⊗ −` is the unit constraint `ι_{Y,X}` of `⊗`. -/
@[simp] theorem tensorLeft_mapId (X : B) :
    (tensorLeft Y).mapId X = (tensorFun B).mapId (Y, X) := by
  ext
  change (tensorFun B).map₂ (𝟙 (𝟙 Y ×ₘ 𝟙 X)) ≫ ((tensorFun B).mapId (Y, X)).hom = _
  rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- `χ^{Y,left}_{f,g}` is the inverse of the tensorator cell `tensorLeftComp Y f g` of
`Cattrace.Bicategory.Monoidal.Basic`, which is written with `λ_ (𝟙 Y)` where the section uses
`ρ_ (𝟙 Y)`; the two agree by `unitors_equal` (`λ_ (𝟙 a) = ρ_ (𝟙 a)`). -/
theorem tensorLeft_mapComp_eq {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    (tensorLeft Y).mapComp f g = (tensorLeftComp Y f g).symm := by
  ext
  simp only [tensorLeft_mapComp, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, unitors_inv_equal]
  rfl

/-- The inverse of `χ^{Y,left}_{f,g}` is the `hom` of `tensorLeftComp Y f g` (up to `unitors_equal`). -/
theorem tensorLeft_mapComp_inv_eq {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ((tensorLeft Y).mapComp f g).inv = (tensorLeftComp Y f g).hom := by
  rw [tensorLeft_mapComp_eq]; rfl

/-- At `Y = I`, `Y ⊗ −` is the source `leftUnitSource` of the left unitor, as the same term. -/
theorem tensorLeft_unitObj :
    tensorLeft (unitObj B) = leftUnitSource B (tensorFun B) (unitObj B) := rfl

end TensorLeft

end Cattrace.MonoidalBicategory
