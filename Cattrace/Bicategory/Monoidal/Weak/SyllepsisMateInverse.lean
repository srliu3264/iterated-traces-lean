import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The mate `v̄` of Stay's syllepsis `v`, and the two counit forms of `ν` (the syllepsis mate kit)

DAG node `lem_syllepsis_mate_inverse` (G1 hand SU2's kit statement for region B5 of `lem_syllepsis_unit_left_weak`, owner G4).
Let `B` be a sylleptic monoidal bicategory in the fully weak sense, with only the data of `def_sylleptic_monoidal_bicategory_weak` (1)
used: the braiding's adjoint-equivalence data `b_{X,Y}`, `b•_{X,Y}`, `η^b`, `ε^b` (`Cattrace.Bicategory.Monoidal.Weak.Braided`) and the
syllepsis `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙` with Stay's mate `v_{X,Y} = syllepsisMate X Y : b_{X,Y} ≅ b•_{Y,X}`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`). NO sylleptic axiom and NO symmetry axiom enter the first four declarations.

* `syllepsisMateInv X Y : b•_{X,Y} ≅ b_{Y,X}` — `v̄_{X,Y}`, the mate of `v_{X,Y}` along the two adjoint equivalences `b_{X,Y}` and `b_{Y,X}`
  (`fullMate` with the counit `ε^b_{X,Y}` of the first and the inverse counit `(ε^b_{Y,X})⁻¹ : 𝟙 ≅ b•_{Y,X} ⊙ b_{Y,X}` of the second;
  Stay's "reversing an edge", `ccb.tex` l. 666-688, applied to `v`).
* `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv`: `ν_{X,Y} = (b_{X,Y} ◁ v̄_{X,Y}⁻¹) ; (η^b_{X,Y})⁻¹` — the syllepsis cancelled along its
  SECOND braiding, SY's form (A') (`SyllepsisUnitUnitWeak.lean`, `braid_whiskerLeft_syllepsisMate_comp_unit_inv`) with `v̄_{X,Y}` in
  place of `v_{Y,X}`, and therefore valid WITHOUT the symmetry axiom. Its companion along the FIRST braiding is
  `ν_{X,Y} = (v_{X,Y} ▷ b_{Y,X}) ; ε^b_{Y,X}` (SY's (A), `syllepsisMate_whiskerRight_braid_comp_counit`, which this module re-derives
  as the `Iso` equation `syllepsisMate_whiskerRight_braid_trans_counit`, since it may not import that module: `lem_syllepsis_unit_unit_weak`
  depends on this kit).
* `syllepsisMateInv_whiskerRight_braidInv_comp_unit_inv`: the second triangle-type identity of the pair `(v, v̄)`,
  `(v̄_{X,Y} ▷ b•_{Y,X}) ; (η^b_{Y,X})⁻¹ = (b•_{X,Y} ◁ v_{X,Y}⁻¹) ; ε^b_{X,Y}`.
* `syllepsisMateInv_eq_syllepsisMate_symm_of_symmetry`, `syllepsisMateInv_eq_syllepsisMate_symm`: in a SYMMETRIC monoidal bicategory
  `v̄_{X,Y} = v_{Y,X}⁻¹` (as isomorphisms `b•_{X,Y} ≅ b_{Y,X}`): the symmetry axiom says exactly that the mate of `v` is `v`. The
  converse (the equation for one pair `(X, Y)` gives Stay's symmetry equation at `(X, Y)`) is
  `syllepsis_symmetry_iff_syllepsisMateInv_eq` in `Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`.

Edge checks: in a strict symmetric monoidal 2-category every cell here is an identity; in the quasistrict class every cell is a cast.
Consumers: `lem_syllepsis_unit_left_weak` region B5 (iii) (`R_{b•_{I,Z}}` against `R_{b_{Z,I}}` through `v̄_{I,Z}`: the reason that node needs
no symmetry axiom), `lem_syllepsis_hex_counit_form` and `lem_syllepsis_symmetry_counit_form` (G4), the cyclic-shift ν-compatibility nodes.

Conventions: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is `α ; β`), `α_`, `λ_`, `ρ_` the associator and unitors
of `B` for `⊙`, `◁`, `▷` the whiskerings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section BraidTriangles

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The left triangle identity of the braiding `b_{X,Y}` at `(X, Y)`, explicit:
`(η^b ▷ b) ; a° ; (b ◁ ε^b) = l° ; r°⁻¹`. -/
theorem braidEquiv_left_triangle (X Y : B) :
    (braidUnit X Y).hom ▷ braid X Y ≫ (α_ _ _ _).hom ≫ braid X Y ◁ (braidCounit X Y).hom =
      (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
  have h : leftZigzag (braidUnit X Y).hom (braidCounit X Y).hom =
      (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv :=
    (Pseudofunctor.AdjEquiv.app (braidEquiv B) (X, Y)).left_triangle_hom
  rw [← h]; simp only [leftZigzag]; bicategory

/-- The right triangle identity of the braiding `b_{X,Y}` at `(X, Y)`, explicit:
`(b• ◁ η^b) ; a°⁻¹ ; (ε^b ▷ b•) = r° ; l°⁻¹`. -/
theorem braidEquiv_right_triangle (X Y : B) :
    braidInv X Y ◁ (braidUnit X Y).hom ≫ (α_ _ _ _).inv ≫ (braidCounit X Y).hom ▷ braidInv X Y =
      (ρ_ (braidInv X Y)).hom ≫ (λ_ (braidInv X Y)).inv := by
  have h : rightZigzag (braidUnit X Y).hom (braidCounit X Y).hom =
      (ρ_ (braidInv X Y)).hom ≫ (λ_ (braidInv X Y)).inv :=
    (Pseudofunctor.AdjEquiv.app (braidEquiv B) (X, Y)).right_triangle_hom
  rw [← h]; simp only [rightZigzag]; bicategory

/-- The inverse of the left triangle: `(b ◁ (ε^b)⁻¹) ; a°⁻¹ ; ((η^b)⁻¹ ▷ b) = r° ; l°⁻¹`. -/
theorem braidEquiv_left_triangle_inv (X Y : B) :
    braid X Y ◁ (braidCounit X Y).inv ≫ (α_ _ _ _).inv ≫ (braidUnit X Y).inv ▷ braid X Y =
      (ρ_ (braid X Y)).hom ≫ (λ_ (braid X Y)).inv := by
  rw [← cancel_epi ((braidUnit X Y).hom ▷ braid X Y ≫ (α_ _ _ _).hom ≫ braid X Y ◁ (braidCounit X Y).hom)]
  conv_rhs => rw [braidEquiv_left_triangle]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- The inverse of the right triangle: `((ε^b)⁻¹ ▷ b•) ; a° ; (b• ◁ (η^b)⁻¹) = l° ; r°⁻¹`. -/
theorem braidEquiv_right_triangle_inv (X Y : B) :
    (braidCounit X Y).inv ▷ braidInv X Y ≫ (α_ _ _ _).hom ≫ braidInv X Y ◁ (braidUnit X Y).inv =
      (λ_ (braidInv X Y)).hom ≫ (ρ_ (braidInv X Y)).inv := by
  rw [← cancel_epi (braidInv X Y ◁ (braidUnit X Y).hom ≫ (α_ _ _ _).inv ≫ (braidCounit X Y).hom ▷ braidInv X Y)]
  conv_rhs => rw [braidEquiv_right_triangle]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

end BraidTriangles

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.SyllepticMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory

section MateInverse

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The mate `v̄_{X,Y} : b•_{X,Y} ≅ b_{Y,X}` of Stay's syllepsis `v_{X,Y} = syllepsisMate X Y : b_{X,Y} ≅ b•_{Y,X}` along the two
adjoint equivalences `b_{X,Y}` (counit `ε^b_{X,Y} : b•_{X,Y} ⊙ b_{X,Y} ≅ 𝟙`) and `b_{Y,X}` (inverse counit
`(ε^b_{Y,X})⁻¹ : 𝟙 ≅ b•_{Y,X} ⊙ b_{Y,X}`), by `fullMate` (`Cattrace.Bicategory.Monoidal.Struct`):
`v̄ = r°⁻¹ ; (b•_{X,Y} ◁ (ε^b_{Y,X})⁻¹) ; a°⁻¹ ; ((b•_{X,Y} ◁ v⁻¹) ▷ b_{Y,X}) ; (ε^b_{X,Y} ▷ b_{Y,X}) ; l°` (Stay's "reversing an edge",
`ccb.tex` l. 666-688). Node `lem_syllepsis_mate_inverse`. -/
def syllepsisMateInv (X Y : B) : braidInv X Y ≅ braid Y X :=
  fullMate (braidCounit X Y) (braidCounit Y X).symm (syllepsisMate X Y)

/-- `v̄_{X,Y}` written out. -/
theorem syllepsisMateInv_hom (X Y : B) :
    (syllepsisMateInv X Y).hom =
      (ρ_ (braidInv X Y)).inv ≫ braidInv X Y ◁ (braidCounit Y X).inv ≫ (α_ _ _ _).inv ≫
        (braidInv X Y ◁ (syllepsisMate X Y).inv) ▷ braid Y X ≫ (braidCounit X Y).hom ▷ braid Y X ≫
        (λ_ (braid Y X)).hom := by
  simp [syllepsisMateInv, fullMate]

/-- `v̄_{X,Y}⁻¹` written out. -/
theorem syllepsisMateInv_inv (X Y : B) :
    (syllepsisMateInv X Y).inv =
      (λ_ (braid Y X)).inv ≫ (braidCounit X Y).inv ▷ braid Y X ≫
        (braidInv X Y ◁ (syllepsisMate X Y).hom) ▷ braid Y X ≫ (α_ _ _ _).hom ≫
        braidInv X Y ◁ (braidCounit Y X).hom ≫ (ρ_ (braidInv X Y)).hom := by
  simp [syllepsisMateInv, fullMate]

/-- `ν_{X,Y} = (v_{X,Y} ▷ b_{Y,X}) ; ε^b_{Y,X}` as isomorphisms `b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)`: the syllepsis cancelled along its
FIRST braiding, from the definition of `v` and the left triangle identity of `b_{Y,X}` (SY's (A),
`syllepsisMate_whiskerRight_braid_comp_counit` of `SyllepsisUnitUnitWeak.lean`, which this module may not import and whose
statement text may not be repeated under another name (rule 5); the `Iso` form is the kit's public form, its `.hom` is (A)). The
proof is SY's text. -/
theorem syllepsisMate_whiskerRight_braid_trans_counit (X Y : B) :
    whiskerRightIso (syllepsisMate X Y) (braid Y X) ≪≫ braidCounit Y X = syllepsis X Y := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  calc (syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom
      = 𝟙 _ ⊗≫ braid X Y ◁ ((braidUnit Y X).hom ▷ braid Y X) ⊗≫
          ((syllepsis X Y).hom ▷ (braidInv Y X ≫ braid Y X) ≫ 𝟙 (X ⊗ Y) ◁ (braidCounit Y X).hom) ⊗≫ 𝟙 _ := by
        simp only [syllepsisMate, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ braid X Y ◁ ((braidUnit Y X).hom ▷ braid Y X ≫ (α_ _ _ _).hom ≫ braid Y X ◁ (braidCounit Y X).hom) ⊗≫
          (syllepsis X Y).hom := by
        rw [← whisker_exchange]; bicategory
    _ = (syllepsis X Y).hom := by
        rw [braidEquiv_left_triangle]; bicategory

/-- **Claim (1) of `lem_syllepsis_mate_inverse`**: `ν_{X,Y} = (b_{X,Y} ◁ v̄_{X,Y}⁻¹) ; (η^b_{X,Y})⁻¹` as 2-cells
`b_{X,Y} ⊙ b_{Y,X} ⇒ 𝟙 (X ⊗ Y)`: the syllepsis cancelled along its SECOND braiding through the mate `v̄`, WITHOUT the symmetry axiom
(SY's (A') has `v_{Y,X}` here and needs it).

**Proof.** Unfold `v̄⁻¹ = l°⁻¹ ; ((ε^b_{X,Y})⁻¹ ▷ b_{Y,X}) ; ((b•_{X,Y} ◁ v) ▷ b_{Y,X}) ; a° ; (b•_{X,Y} ◁ ε^b_{Y,X}) ; r°`. Under `b_{X,Y} ◁ −`
the two middle factors are `(b_{X,Y} ⊙ b•_{X,Y}) ◁ ((v ▷ b_{Y,X}) ; ε^b_{Y,X})`, which the interchange law moves past `(η^b_{X,Y})⁻¹`;
what is left in front is `(b_{X,Y} ◁ (ε^b_{X,Y})⁻¹) ; a°⁻¹ ; ((η^b_{X,Y})⁻¹ ▷ b_{X,Y})`, whiskered by `b_{Y,X}`, which the inverse left
triangle identity of `b_{X,Y}` makes `r° ; l°⁻¹`; the remaining `(v ▷ b_{Y,X}) ; ε^b_{Y,X}` is `ν_{X,Y}` by (A). ∎ -/
theorem braid_whiskerLeft_syllepsisMateInv_comp_unit_inv (X Y : B) :
    braid X Y ◁ (syllepsisMateInv X Y).inv ≫ (braidUnit X Y).inv = (syllepsis X Y).hom := by
  calc braid X Y ◁ (syllepsisMateInv X Y).inv ≫ (braidUnit X Y).inv
      = 𝟙 _ ⊗≫ braid X Y ◁ ((braidCounit X Y).inv ▷ braid Y X) ⊗≫
          ((braid X Y ≫ braidInv X Y) ◁ ((syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom) ≫
            (braidUnit X Y).inv ▷ 𝟙 (X ⊗ Y)) ⊗≫ 𝟙 _ := by
        rw [syllepsisMateInv_inv]; bicategory
    _ = 𝟙 _ ⊗≫ (braid X Y ◁ (braidCounit X Y).inv ≫ (α_ _ _ _).inv ≫ (braidUnit X Y).inv ▷ braid X Y) ▷ braid Y X ⊗≫
          ((syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom) := by
        rw [whisker_exchange]; bicategory
    _ = (syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom := by
        rw [braidEquiv_left_triangle_inv]; bicategory
    _ = (syllepsis X Y).hom := by
        simpa using congrArg Iso.hom (syllepsisMate_whiskerRight_braid_trans_counit X Y)

/-- **Claim (2) of `lem_syllepsis_mate_inverse`**, the second triangle-type identity of the pair `(v, v̄)`:
`(v̄_{X,Y} ▷ b•_{Y,X}) ; (η^b_{Y,X})⁻¹ = (b•_{X,Y} ◁ v_{X,Y}⁻¹) ; ε^b_{X,Y}` as 2-cells `b•_{X,Y} ⊙ b•_{Y,X} ⇒ 𝟙 (Y ⊗ X)`.

**Proof.** Unfold `v̄`; the interchange law moves `(η^b_{Y,X})⁻¹` past `ε^b_{X,Y} ▷ b_{Y,X}` and past `(b•_{X,Y} ◁ v⁻¹) ▷ b_{Y,X}`, which
act on the other factor; what is left is `b•_{X,Y} ◁ (((ε^b_{Y,X})⁻¹ ▷ b•_{Y,X}) ; a° ; (b•_{Y,X} ◁ (η^b_{Y,X})⁻¹))`, the inverse right
triangle identity of `b_{Y,X}`, i.e. `l° ; r°⁻¹`. ∎ -/
theorem syllepsisMateInv_whiskerRight_braidInv_comp_unit_inv (X Y : B) :
    (syllepsisMateInv X Y).hom ▷ braidInv Y X ≫ (braidUnit Y X).inv =
      braidInv X Y ◁ (syllepsisMate X Y).inv ≫ (braidCounit X Y).hom := by
  calc (syllepsisMateInv X Y).hom ▷ braidInv Y X ≫ (braidUnit Y X).inv
      = 𝟙 _ ⊗≫ (braidInv X Y ◁ (braidCounit Y X).inv) ▷ braidInv Y X ⊗≫
          (braidInv X Y ◁ (syllepsisMate X Y).inv) ▷ (braid Y X ≫ braidInv Y X) ⊗≫
          ((braidCounit X Y).hom ▷ (braid Y X ≫ braidInv Y X) ≫ 𝟙 (Y ⊗ X) ◁ (braidUnit Y X).inv) ⊗≫ 𝟙 _ := by
        rw [syllepsisMateInv_hom]; bicategory
    _ = 𝟙 _ ⊗≫ (braidInv X Y ◁ (braidCounit Y X).inv) ▷ braidInv Y X ⊗≫
          ((braidInv X Y ◁ (syllepsisMate X Y).inv) ▷ (braid Y X ≫ braidInv Y X) ≫
            (braidInv X Y ≫ braid X Y) ◁ (braidUnit Y X).inv) ⊗≫ (braidCounit X Y).hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ braidInv X Y ◁ ((braidCounit Y X).inv ▷ braidInv Y X ≫ (α_ _ _ _).hom ≫ braidInv Y X ◁ (braidUnit Y X).inv) ⊗≫
          braidInv X Y ◁ (syllepsisMate X Y).inv ⊗≫ (braidCounit X Y).hom := by
        rw [← whisker_exchange]; bicategory
    _ = braidInv X Y ◁ (syllepsisMate X Y).inv ≫ (braidCounit X Y).hom := by
        rw [braidEquiv_right_triangle_inv]; bicategory

/-- **Claim (3) of `lem_syllepsis_mate_inverse`, with the symmetry equation as a hypothesis**: if Stay's symmetry axiom holds at `(X, Y)`
(`SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X Y`, `Weak/Symmetric.lean`: `(ν_{X,Y} ▷ b) ; l° = a° ; (b ◁ ν_{Y,X}) ; r°`), then
`v̄_{X,Y} = v_{Y,X}⁻¹` as isomorphisms `b•_{X,Y} ≅ b_{Y,X}`: the mate of `v` is `v`.

**Proof.** By `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv`, `(b ◁ v̄⁻¹) ; (η^b)⁻¹ = ν_{X,Y}`. By the symmetry equation,
`(b ◁ v_{Y,X}) ; (η^b)⁻¹ = ν_{X,Y}` too (SY's (A'), `braid_whiskerLeft_syllepsisMate_comp_unit_inv`: write
`v_{Y,X} = r°⁻¹ ; (b_{Y,X} ◁ η^b_{X,Y}) ; a°⁻¹ ; (ν_{Y,X} ▷ b•_{X,Y}) ; l°`, exchange `b ◁ ν_{Y,X}` for `ν_{X,Y} ▷ b` by the symmetry
equation, and cancel the whiskered `η^b ; (η^b)⁻¹` by the interchange law). So `b ◁ v̄⁻¹ = b ◁ v_{Y,X}`, and left cancellation along the
equivalence `b_{X,Y}` (`leftCancel_whiskerLeft`, `lem_whisker_cancel_equivalence_section`) gives `v̄⁻¹ = v_{Y,X}`. ∎ -/
theorem syllepsisMateInv_eq_syllepsisMate_symm_of_symmetry (X Y : B)
    (h : (syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom =
      (α_ (braid X Y) (braid Y X) (braid X Y)).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫ (ρ_ (braid X Y)).hom) :
    syllepsisMateInv X Y = (syllepsisMate Y X).symm := by
  -- the symmetry equation solved for `b ◁ ν_{Y,X}`
  have hsym : braid X Y ◁ (syllepsis Y X).hom =
      (α_ (braid X Y) (braid Y X) (braid X Y)).inv ≫ (syllepsis X Y).hom ▷ braid X Y ≫
        (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
    calc braid X Y ◁ (syllepsis Y X).hom
        = (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫ (ρ_ (braid X Y)).hom) ≫
            (ρ_ (braid X Y)).inv := by simp
      _ = (α_ _ _ _).inv ≫ ((syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom) ≫
            (ρ_ (braid X Y)).inv := by rw [← h]
      _ = _ := by simp only [Category.assoc]
  -- SY's (A'): `(b ◁ v_{Y,X}) ; (η^b)⁻¹ = ν_{X,Y}`
  have hA' : braid X Y ◁ (syllepsisMate Y X).hom ≫ (braidUnit X Y).inv = (syllepsis X Y).hom := by
    calc braid X Y ◁ (syllepsisMate Y X).hom ≫ (braidUnit X Y).inv
        = 𝟙 _ ⊗≫ (braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ⊗≫
            (braid X Y ◁ (syllepsis Y X).hom) ▷ braidInv X Y ⊗≫ (braidUnit X Y).inv ⊗≫ 𝟙 _ := by
          simp only [syllepsisMate, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ ((braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ≫
            (syllepsis X Y).hom ▷ (braid X Y ≫ braidInv X Y)) ⊗≫ (braidUnit X Y).inv ⊗≫ 𝟙 _ := by
          rw [hsym]; bicategory
      _ = 𝟙 _ ⊗≫ (syllepsis X Y).hom ▷ 𝟙 (X ⊗ Y) ⊗≫
            ((braidUnit X Y).hom ≫ (braidUnit X Y).inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = (syllepsis X Y).hom := by
          rw [Iso.hom_inv_id]; bicategory
  have hw : braid X Y ◁ (syllepsisMateInv X Y).inv = braid X Y ◁ (syllepsisMate Y X).hom := by
    rw [← cancel_mono (braidUnit X Y).inv, braid_whiskerLeft_syllepsisMateInv_comp_unit_inv, hA']
  have hinv : (syllepsisMateInv X Y).inv = (syllepsisMate Y X).hom := by
    have := congrArg (leftCancel (braidCounit X Y)) hw
    simpa only [leftCancel_whiskerLeft] using this
  exact Iso.ext ((Iso.inv_eq_inv _ _).mp (by rw [Iso.symm_inv, hinv]))

end MateInverse

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Claim (3) of `lem_syllepsis_mate_inverse`**: in a symmetric monoidal bicategory in the fully weak sense, `v̄_{X,Y} = v_{Y,X}⁻¹`
(`syllepsisMateInv X Y = (syllepsisMate Y X).symm`): Stay's symmetry axiom (`ccb.tex` l. 2088-2126) says that the mate of the syllepsis
`v` is `v` itself. From `syllepsisMateInv_eq_syllepsisMate_symm_of_symmetry` and the field `syllepsis_symmetry X Y`. -/
theorem syllepsisMateInv_eq_syllepsisMate_symm (X Y : B) :
    syllepsisMateInv X Y = (syllepsisMate Y X).symm :=
  syllepsisMateInv_eq_syllepsisMate_symm_of_symmetry X Y (SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X Y)

end Symmetric

end Cattrace.SyllepticMonoidalBicategory
