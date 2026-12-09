import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The syllepsis makes the braiding an adjoint equivalence (the symmetry axiom as a triangle identity)

DAG node `lem_syllepsis_adjoint_equivalence_weak` (region 0 of the direct route for `lem_cyclic_shift_braiding_syllepsis_compat`
and its mirror; G1 hand CS, 2026-11-17). Over a symmetric monoidal bicategory in the FULLY WEAK sense
(`Cattrace.SymmetricMonoidalBicategoryWeak`, `def_symmetric_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`,
the symmetry axiom l. 2088-2126, the paper's "equation relating ν applied to A ⊗ B and B ⊗ A", `iterated_traces.tex` l. 1078), for 0-cells
`X, Y` the quadruple

  `(b_{X,Y} : X ⊗ Y → Y ⊗ X,  b_{Y,X} : Y ⊗ X → X ⊗ Y,  η := ν_{X,Y}⁻¹ : U ≅ b_{X,Y} ⊙ b_{Y,X},  ε := ν_{Y,X} : b_{Y,X} ⊙ b_{X,Y} ≅ U)`

is an adjoint equivalence `b_{X,Y} ⊣ b_{Y,X}` in the bicategory `B` (Mathlib's `CategoryTheory.Bicategory.Equivalence`):

* `syllepsis_left_triangle` (T1): `l°⁻¹ ; (η ▷ b_{X,Y}) ; a° ; (b_{X,Y} ◁ ε) ; r° = id` — this IS Stay's symmetry axiom
  (`SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X Y`: `ν_{X,Y} ▷ b_{X,Y} ; l° = a° ; b_{X,Y} ◁ ν_{Y,X} ; r°`), precomposed with
  `ν_{X,Y}⁻¹ ▷ b_{X,Y}`;
* `syllepsis_right_triangle` (T2): `r°⁻¹ ; (b_{Y,X} ◁ η) ; a°⁻¹ ; (ε ▷ b_{Y,X}) ; l° = id`, by Mathlib's
  `Bicategory.right_triangle_of_left_triangle` (an equivalence with the left triangle has the right one);
* `syllepsisEquiv X Y : Bicategory.Equivalence (X ⊗ Y) (Y ⊗ X)`, the structure.

This adjoint equivalence is NOT the braiding's own one `(b_{X,Y}, b•_{X,Y}, η^b, ε^b)` of `def_braided_monoidal_bicategory_weak` (1): the two
share the left adjoint `b_{X,Y}`, so their right adjoints are canonically isomorphic, `b_{Y,X} ≅ b•_{X,Y}` — Stay's mate
`v_{Y,X} = syllepsisMate Y X`, equivalently G4's `syllepsisMateInv` (`lem_syllepsis_mate_inverse`, in which the equation
`v̄_{X,Y} = v_{Y,X}` is shown equivalent to the symmetry axiom). In a merely sylleptic `B` the quadruple is an equivalence but (T1) can fail:
the symmetry axiom is exactly (T1). Consequence used downstream (`lem_syllepsis_compat_iff_vmate_weak`, region 1): the vertical-mate
calculus of `Cattrace.Bicategory.VerticalMate` applies along the braidings with the syllepsis as unit and counit, and
`ν_{Y,X}` is determined by `ν_{X,Y}` (the counit of an adjunction with a given unit is unique), which is what lets a proof written with
`ν_{X,Y}` be read with `ν_{Y,X}` (the mirror dictionary's `ν_{X,Y} ↔ ν_{Y,X}`).

Conventions as in `Cattrace.Bicategory.Monoidal.Weak.Sylleptic`: composition diagrammatic (`f ≫ g` = "f then g"), `syllepsis X Y :
braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y)`; Mathlib's `leftZigzag η ε = η ▷ f ⊗≫ f ◁ ε`, `rightZigzag η ε = g ◁ η ⊗≫ ε ▷ g`.
Edge checks: `X = Y` is the symmetry axiom at `(X, X)`, non-trivial over weak `B` (`ν_{X,X}` a genuine cell); quasistrict `B`: casts.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace SyllepticMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (T1) The left triangle identity of `b_{X,Y} ⊣ b_{Y,X}` with unit `ν_{X,Y}⁻¹` and counit `ν_{Y,X}`:
`(ν_{X,Y}⁻¹ ▷ b_{X,Y}) ⊗≫ (b_{X,Y} ◁ ν_{Y,X}) = l° ; r°⁻¹`. It is Stay's symmetry axiom
(`syllepsis_symmetry X Y`: `ν_{X,Y} ▷ b_{X,Y} ; l° = a° ; b_{X,Y} ◁ ν_{Y,X} ; r°`, Weak/Symmetric.lean l. 36) precomposed with
`ν_{X,Y}⁻¹ ▷ b_{X,Y}` and postcomposed with `r°⁻¹`: `ν⁻¹ ; ν = 𝟙` leaves `l° ; r°⁻¹`. DAG node `lem_syllepsis_adjoint_equivalence_weak`, step 1. -/
theorem syllepsis_left_triangle (X Y : B) :
    leftZigzag (syllepsis X Y).inv (syllepsis Y X).hom =
      (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
  have h := SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X Y
  calc leftZigzag (syllepsis X Y).inv (syllepsis Y X).hom
      = (syllepsis X Y).inv ▷ braid X Y ≫
          ((α_ (braid X Y) (braid Y X) (braid X Y)).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫
            (ρ_ (braid X Y)).hom) ≫ (ρ_ (braid X Y)).inv := by
        dsimp only [leftZigzag]; bicategory
    _ = (syllepsis X Y).inv ▷ braid X Y ≫
          ((syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom) ≫ (ρ_ (braid X Y)).inv := by
        rw [← h]
    _ = (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
        rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
          Category.id_comp]

/-- (T2) The right triangle identity of `b_{X,Y} ⊣ b_{Y,X}` with unit `ν_{X,Y}⁻¹` and counit `ν_{Y,X}`:
`(b_{Y,X} ◁ ν_{X,Y}⁻¹) ⊗≫ (ν_{Y,X} ▷ b_{Y,X}) = r° ; l°⁻¹`. In any bicategory an equivalence satisfying the left triangle satisfies
the right one (Mathlib `Bicategory.right_triangle_of_left_triangle`, Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean), so this
follows from `syllepsis_left_triangle`. DAG node `lem_syllepsis_adjoint_equivalence_weak`, step 2. -/
theorem syllepsis_right_triangle (X Y : B) :
    rightZigzag (syllepsis X Y).inv (syllepsis Y X).hom =
      (ρ_ (braid Y X)).hom ≫ (λ_ (braid Y X)).inv :=
  Bicategory.right_triangle_of_left_triangle (η := (syllepsis X Y).symm) (ε := syllepsis Y X)
    (syllepsis_left_triangle X Y)

/-- The adjoint equivalence `b_{X,Y} ≌ b_{Y,X}` carried by the syllepsis: `hom = b_{X,Y}`, `inv = b_{Y,X}`, unit `ν_{X,Y}⁻¹`, counit
`ν_{Y,X}`, left triangle `syllepsis_left_triangle` (its right triangle is `Bicategory.Equivalence.right_triangle`). DAG node
`lem_syllepsis_adjoint_equivalence_weak`. Its adjunction `(syllepsisEquiv X Y).adj : braid X Y ⊣ braid Y X` is the one the
vertical-mate calculus (`Cattrace.Bicategory.VerticalMate`) uses in `lem_syllepsis_compat_iff_vmate_weak`. -/
def syllepsisEquiv (X Y : B) : Bicategory.Equivalence (X ⊗ Y) (Y ⊗ X) where
  hom := braid X Y
  inv := braid Y X
  unit := (syllepsis X Y).symm
  counit := syllepsis Y X
  left_triangle := Iso.ext (syllepsis_left_triangle X Y)

@[simp] theorem syllepsisEquiv_hom (X Y : B) : (syllepsisEquiv X Y).hom = braid X Y := rfl
@[simp] theorem syllepsisEquiv_inv (X Y : B) : (syllepsisEquiv X Y).inv = braid Y X := rfl
@[simp] theorem syllepsisEquiv_unit (X Y : B) : (syllepsisEquiv X Y).unit = (syllepsis X Y).symm := rfl
@[simp] theorem syllepsisEquiv_counit (X Y : B) : (syllepsisEquiv X Y).counit = syllepsis Y X := rfl

end SyllepticMonoidalBicategory

end Cattrace
