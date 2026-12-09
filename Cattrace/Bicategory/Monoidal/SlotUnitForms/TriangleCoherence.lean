import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The slot bricks at the closed slot, part `TriangleCoherence`: the generic cells of the dual-triangle bridges

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, 2026-10-26; v2 adds `pentVar₂Mirror_hom`): the generic identities that the bridging
lemmas of `Cattrace.Paper.DualTriangleEvents` (`dtb_UT_eq`, `dtb_LT_eq`, and G4's `dtb_pairCancel_eq`, `dtb_CE_eq`) reduce to,
after their non-generic cells are unfolded. Everything is under `MonoidalBicategoryStruct` or a bare pseudofunctor; nothing
mentions `TwoDualizableData`.

* `Pseudofunctor.mapComp_five_left`: the composition constraints of a pseudofunctor `F` on a left-nested five-fold composite
  `(((s₁ ≫ s₂) ≫ s₃) ≫ s₄) ≫ s₅`, split off one factor at a time from the right (the shape of `upperTriangleOpen`'s tensorators on
  `T*_A = R• ⊙ (U ⊗ E*) ⊙ a• ⊙ (C* ⊗ U) ⊙ L`), equal `F.map₂` of the two associators to the blocks `s₁ ≫ s₂`, `s₃ ≫ (s₄ ≫ s₅)`
  (`splitRightIso⁻¹`), the constraint of the two blocks, and the constraints inside each block (the associator axiom of `F` twice,
  one interchange per axiom).
* `Pseudofunctor.mapComp_five_right`: the mirror, for the right-nested `s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ s₅)))` split off from the left
  (`lowerTriangleOpen`'s tensorators on `T_A`), against the blocks `(s₁ ≫ s₂) ≫ s₃`, `s₄ ≫ s₅` (`splitLeftIso⁻¹`).
* `MonoidalBicategory.tensorRightComp_five_left`, `tensorRightComp_five_right`: the same for `− ⊗ W`, in the vocabulary of
  `tensorRightComp` (`tensorRight_mapComp_eq`).
* `MonoidalBicategory.pentVar₂Mirror_hom` (v2): `pentVar₂Mirror X Y Z W`, the mirrored `π_2` of `lowerTriangleOpen`, is the pentagonator
  `π` conjugated by the units of `a`: insert `a_{X,Y⊗Z,W} ⊙ a•` (unit at `(X, Y⊗Z, W)`) and `(U_X ⊗ a_{Y,Z,W}) ⊙ (U_X ⊗ a•)`
  (`whiskerLeftEquivUnit`), apply `π`, remove `a•_{X⊗Y,Z,W} ⊙ a_{X⊗Y,Z,W}` by the counit — the cells `srcRegroup` and `dtbRgCancel'`
  carry. Proved by cancelling the whiskering by the adjoint equivalence `a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})` (`rightCancel_whiskerRight`,
  EquivalenceCancelSection) and de-mating the full reversal `pentRev` (`fullMate_whiskerRight_demate`, `compUnit₂_left_triangle`,
  `whiskerLeftEquiv_left_triangle` of `SlotUnitForms.Syllepsis`).
* `MonoidalBicategory.assocInvNat_inv_eq`: the pseudonaturality cell of `a•` is the mate of that of `a`:
  `(a•)_{(f,g,h)}⁻¹ = (insert a ⊙ a• by the unit at the target) ; a_{(f,g,h)} ; (remove a• ⊙ a by the counit at the source)`,
  from `assocUnit_isModif` (ModificationAxioms), the right triangle identity of `a ⊣ a•` and one `whisker_exchange`. The
  bridges need it because the openings (`upperTriangleOpen`, `lowerTriangleOpen`) move a source through `a•` by `assocInvNat`
  while the comparisons (`rdtCmpEy`, `rdtCmpE6`) move it through `a` by `assocNat`.

Names: `Cattrace.Pseudofunctor.mapComp_five_left`, `Cattrace.Pseudofunctor.mapComp_five_right`,
`Cattrace.MonoidalBicategory.tensorRightComp_five_left`, `Cattrace.MonoidalBicategory.tensorRightComp_five_right`,
`Cattrace.MonoidalBicategory.assocInvNat_inv_eq`, `Cattrace.MonoidalBicategory.pentVar₂Mirror_hom`.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace Pseudofunctor

section PseudofunctorFive

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- The composition constraints of a pseudofunctor on a left-nested five-fold composite, split off one factor at a time
from the right, equal the split into the blocks `s₁ ≫ s₂` and `s₃ ≫ (s₄ ≫ s₅)` followed by the constraints inside the two
blocks (the associator axiom of `F` twice, the interchange of the two blocks). -/
theorem mapComp_five_left {a b c d e k : C} (s₁ : a ⟶ b) (s₂ : b ⟶ c) (s₃ : c ⟶ d) (s₄ : d ⟶ e)
    (s₅ : e ⟶ k) :
    (F.mapComp (((s₁ ≫ s₂) ≫ s₃) ≫ s₄) s₅).hom ≫
        ((F.mapComp ((s₁ ≫ s₂) ≫ s₃) s₄).hom ≫
          ((F.mapComp (s₁ ≫ s₂) s₃).hom ≫ (F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map s₄) ▷ F.map s₅ =
      F.map₂ ((α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ≫ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).hom) ≫
        (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ≫
        (F.mapComp s₁ s₂).hom ▷ F.map (s₃ ≫ (s₄ ≫ s₅)) ≫
        (F.map s₁ ≫ F.map s₂) ◁ ((F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ F.map s₃ ◁ (F.mapComp s₄ s₅).hom) ⊗≫
        𝟙 ((((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ≫ F.map s₄) ≫ F.map s₅) := by
  calc _ = 𝟙 _ ⊗≫ ((F.mapComp (((s₁ ≫ s₂) ≫ s₃) ≫ s₄) s₅).hom ≫ (F.mapComp ((s₁ ≫ s₂) ≫ s₃) s₄).hom ▷ F.map s₅) ⊗≫
          (((F.mapComp (s₁ ≫ s₂) s₃).hom ≫ (F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map s₄) ▷ F.map s₅ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ≫ (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ≫
          F.map ((s₁ ≫ s₂) ≫ s₃) ◁ (F.mapComp s₄ s₅).hom ≫ (α_ _ _ _).inv) ⊗≫
          (((F.mapComp (s₁ ≫ s₂) s₃).hom ≫ (F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map s₄) ▷ F.map s₅ ⊗≫ 𝟙 _ := by
        rw [F.mapComp_assoc_left_hom]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ⊗≫ (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ⊗≫
          (F.map ((s₁ ≫ s₂) ≫ s₃) ◁ (F.mapComp s₄ s₅).hom ≫
            ((F.mapComp (s₁ ≫ s₂) s₃).hom ≫ (F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ (F.map s₄ ≫ F.map s₅)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ⊗≫ (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ⊗≫
          (((F.mapComp (s₁ ≫ s₂) s₃).hom ≫ (F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map (s₄ ≫ s₅) ≫
            ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ⊗≫
          ((F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ≫ (F.mapComp (s₁ ≫ s₂) s₃).hom ▷ F.map (s₄ ≫ s₅)) ⊗≫
          ((F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map (s₄ ≫ s₅) ⊗≫
          ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ⊗≫
          (F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).hom ≫ (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ≫
            F.map (s₁ ≫ s₂) ◁ (F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ (α_ _ _ _).inv) ⊗≫
          ((F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map (s₄ ≫ s₅) ⊗≫
          ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom ⊗≫ 𝟙 _ := by
        rw [F.mapComp_assoc_left_hom]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ⊗≫ F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).hom ⊗≫
          (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ⊗≫
          (F.map (s₁ ≫ s₂) ◁ (F.mapComp s₃ (s₄ ≫ s₅)).hom ≫
            (F.mapComp s₁ s₂).hom ▷ (F.map s₃ ≫ F.map (s₄ ≫ s₅))) ⊗≫
          ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ⊗≫ F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).hom ⊗≫
          (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ⊗≫
          ((F.mapComp s₁ s₂).hom ▷ F.map (s₃ ≫ (s₄ ≫ s₅)) ≫
            (F.map s₁ ≫ F.map s₂) ◁ (F.mapComp s₃ (s₄ ≫ s₅)).hom) ⊗≫
          ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        rw [PrelaxFunctor.map₂_comp]
        bicategory

/-- The mirror of `mapComp_five_left`: the constraints on a right-nested five-fold composite `s₁ ≫ (s₂ ≫ (s₃ ≫ (s₄ ≫ s₅)))`,
split off one factor at a time from the left (the shape of `lowerTriangleOpen`'s tensorators on `T_A = L• ⊙ (C ⊗ U) ⊙ a ⊙
(U ⊗ E) ⊙ R`), equal `F.map₂` of the two associators to the blocks `(s₁ ≫ s₂) ≫ s₃` and `s₄ ≫ s₅` (`splitLeftIso⁻¹`), the
constraint of the two blocks, the constraints inside the first block in their right-nested form (with `F.map₂ α`), and the
constraint inside the second. -/
theorem mapComp_five_right {a b c d e k : C} (s₁ : a ⟶ b) (s₂ : b ⟶ c) (s₃ : c ⟶ d) (s₄ : d ⟶ e) (s₅ : e ⟶ k) :
    (F.mapComp s₁ (s₂ ≫ (s₃ ≫ (s₄ ≫ s₅)))).hom ≫
        F.map s₁ ◁ ((F.mapComp s₂ (s₃ ≫ (s₄ ≫ s₅))).hom ≫
          F.map s₂ ◁ ((F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ F.map s₃ ◁ (F.mapComp s₄ s₅).hom)) =
      F.map₂ ((α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ≫ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).inv) ≫
        (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ≫
        (F.map₂ (α_ s₁ s₂ s₃).hom ≫ (F.mapComp s₁ (s₂ ≫ s₃)).hom ≫ F.map s₁ ◁ (F.mapComp s₂ s₃).hom) ▷
          F.map (s₄ ≫ s₅) ≫
        (F.map s₁ ≫ (F.map s₂ ≫ F.map s₃)) ◁ (F.mapComp s₄ s₅).hom ⊗≫
        𝟙 (F.map s₁ ≫ (F.map s₂ ≫ (F.map s₃ ≫ (F.map s₄ ≫ F.map s₅)))) := by
  calc _ = 𝟙 _ ⊗≫ ((F.mapComp s₁ (s₂ ≫ (s₃ ≫ (s₄ ≫ s₅)))).hom ≫ F.map s₁ ◁ (F.mapComp s₂ (s₃ ≫ (s₄ ≫ s₅))).hom) ⊗≫
          (F.map s₁ ≫ F.map s₂) ◁ ((F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ F.map s₃ ◁ (F.mapComp s₄ s₅).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ≫ (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ≫
            (F.mapComp s₁ s₂).hom ▷ F.map (s₃ ≫ (s₄ ≫ s₅)) ≫ (α_ _ _ _).hom) ⊗≫
          (F.map s₁ ≫ F.map s₂) ◁ ((F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ F.map s₃ ◁ (F.mapComp s₄ s₅).hom) ⊗≫ 𝟙 _ := by
        rw [F.mapComp_assoc_right_hom]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫ (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ⊗≫
          ((F.mapComp s₁ s₂).hom ▷ F.map (s₃ ≫ (s₄ ≫ s₅)) ≫
            (F.map s₁ ≫ F.map s₂) ◁ ((F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ F.map s₃ ◁ (F.mapComp s₄ s₅).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫ (F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ⊗≫
          (F.map (s₁ ≫ s₂) ◁ ((F.mapComp s₃ (s₄ ≫ s₅)).hom ≫ F.map s₃ ◁ (F.mapComp s₄ s₅).hom) ≫
            (F.mapComp s₁ s₂).hom ▷ (F.map s₃ ≫ (F.map s₄ ≫ F.map s₅))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫
          ((F.mapComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅))).hom ≫ F.map (s₁ ≫ s₂) ◁ (F.mapComp s₃ (s₄ ≫ s₅)).hom) ⊗≫
          F.map (s₁ ≫ s₂) ◁ (F.map s₃ ◁ (F.mapComp s₄ s₅).hom) ⊗≫
          (F.mapComp s₁ s₂).hom ▷ (F.map s₃ ≫ (F.map s₄ ≫ F.map s₅)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫
          (F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).inv ≫ (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ≫
            (F.mapComp (s₁ ≫ s₂) s₃).hom ▷ F.map (s₄ ≫ s₅) ≫ (α_ _ _ _).hom) ⊗≫
          F.map (s₁ ≫ s₂) ◁ (F.map s₃ ◁ (F.mapComp s₄ s₅).hom) ⊗≫
          (F.mapComp s₁ s₂).hom ▷ (F.map s₃ ≫ (F.map s₄ ≫ F.map s₅)) ⊗≫ 𝟙 _ := by
        rw [F.mapComp_assoc_right_hom]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫ F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).inv ⊗≫
          (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ⊗≫ (F.mapComp (s₁ ≫ s₂) s₃).hom ▷ F.map (s₄ ≫ s₅) ⊗≫
          ((F.map (s₁ ≫ s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom ≫
            ((F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ (F.map s₄ ≫ F.map s₅)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫ F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).inv ⊗≫
          (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ⊗≫ (F.mapComp (s₁ ≫ s₂) s₃).hom ▷ F.map (s₄ ≫ s₅) ⊗≫
          (((F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map (s₄ ≫ s₅) ≫
            ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ⊗≫ F.map₂ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).inv ⊗≫
          (F.mapComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)).hom ⊗≫
          ((F.mapComp (s₁ ≫ s₂) s₃).hom ≫ (F.mapComp s₁ s₂).hom ▷ F.map s₃) ▷ F.map (s₄ ≫ s₅) ⊗≫
          ((F.map s₁ ≫ F.map s₂) ≫ F.map s₃) ◁ (F.mapComp s₄ s₅).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [F.mapComp_assoc_left_hom, PrelaxFunctor.map₂_comp]
        bicategory


end PseudofunctorFive

end Pseudofunctor

namespace MonoidalBicategory

section TensorRightFive

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `Pseudofunctor.mapComp_five_left` for `− ⊗ W`, in the vocabulary of `tensorRightComp`. -/
theorem tensorRightComp_five_left {a b c d e k : B} (s₁ : a ⟶ b) (s₂ : b ⟶ c) (s₃ : c ⟶ d) (s₄ : d ⟶ e) (s₅ : e ⟶ k)
    (W : B) :
    (tensorRightComp (((s₁ ≫ s₂) ≫ s₃) ≫ s₄) s₅ W).inv ≫
        ((tensorRightComp ((s₁ ≫ s₂) ≫ s₃) s₄ W).inv ≫
          ((tensorRightComp (s₁ ≫ s₂) s₃ W).inv ≫ (tensorRightComp s₁ s₂ W).inv ▷ (s₃ ⊗ₘ 𝟙 W)) ▷ (s₄ ⊗ₘ 𝟙 W)) ▷
          (s₅ ⊗ₘ 𝟙 W) =
      (tensorFun B).map₂ (((α_ ((s₁ ≫ s₂) ≫ s₃) s₄ s₅).hom ≫ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).hom) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (s₁ ≫ s₂) (s₃ ≫ (s₄ ≫ s₅)) W).inv ≫
        (tensorRightComp s₁ s₂ W).inv ▷ ((s₃ ≫ (s₄ ≫ s₅)) ⊗ₘ 𝟙 W) ≫
        ((s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅) W).inv ≫ (s₃ ⊗ₘ 𝟙 W) ◁ (tensorRightComp s₄ s₅ W).inv) ⊗≫
        𝟙 (((((s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W)) ≫ (s₃ ⊗ₘ 𝟙 W)) ≫ (s₄ ⊗ₘ 𝟙 W)) ≫ (s₅ ⊗ₘ 𝟙 W)) :=
  Pseudofunctor.mapComp_five_left (tensorRight W) s₁ s₂ s₃ s₄ s₅

/-- `Pseudofunctor.mapComp_five_right` for `− ⊗ W`, in the vocabulary of `tensorRightComp`. -/
theorem tensorRightComp_five_right {a b c d e k : B} (s₁ : a ⟶ b) (s₂ : b ⟶ c) (s₃ : c ⟶ d) (s₄ : d ⟶ e) (s₅ : e ⟶ k)
    (W : B) :
    (tensorRightComp s₁ (s₂ ≫ (s₃ ≫ (s₄ ≫ s₅))) W).inv ≫
        (s₁ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp s₂ (s₃ ≫ (s₄ ≫ s₅)) W).inv ≫
          (s₂ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅) W).inv ≫ (s₃ ⊗ₘ 𝟙 W) ◁ (tensorRightComp s₄ s₅ W).inv)) =
      (tensorFun B).map₂ (((α_ s₁ s₂ (s₃ ≫ (s₄ ≫ s₅))).inv ≫ (α_ (s₁ ≫ s₂) s₃ (s₄ ≫ s₅)).inv) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅) W).inv ≫
        ((tensorFun B).map₂ ((α_ s₁ s₂ s₃).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp s₁ (s₂ ≫ s₃) W).inv ≫
          (s₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp s₂ s₃ W).inv) ▷ ((s₄ ≫ s₅) ⊗ₘ 𝟙 W) ≫
        ((s₁ ⊗ₘ 𝟙 W) ≫ ((s₂ ⊗ₘ 𝟙 W) ≫ (s₃ ⊗ₘ 𝟙 W))) ◁ (tensorRightComp s₄ s₅ W).inv ⊗≫
        𝟙 ((s₁ ⊗ₘ 𝟙 W) ≫ ((s₂ ⊗ₘ 𝟙 W) ≫ ((s₃ ⊗ₘ 𝟙 W) ≫ ((s₄ ⊗ₘ 𝟙 W) ≫ (s₅ ⊗ₘ 𝟙 W))))) :=
  Pseudofunctor.mapComp_five_right (tensorRight W) s₁ s₂ s₃ s₄ s₅

end TensorRightFive

section Mate

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The pseudonaturality cell of `a•` is the mate of that of `a`: `(a•)_{(f,g,h)}⁻¹ : a• ⊙ ((f ⊗ g) ⊗ h) ≅ (f ⊗ (g ⊗ h)) ⊙ a•`
is "insert `a ⊙ a•` by the unit at the target, apply `a_{(f,g,h)}`, remove `a• ⊙ a` by the counit at the source"
(`assocUnit_isModif`, the right triangle identity of `a ⊣ a•`, one interchange). -/
theorem assocInvNat_inv_eq {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).inv =
      𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom) ⊗≫
        assocInv X Y Z ◁ ((assocNat f g h).hom ▷ assocInv X' Y' Z') ⊗≫
        (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ 𝟙 _ := by
  have E := (assocUnit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom] at E
  have T : assocInv X Y Z ◁ (assocUnit X Y Z).hom ⊗≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
    ((assocEquiv B).app (X, Y, Z)).right_triangle_hom
  rw [← cancel_mono (assocInvNat f g h).hom, Iso.inv_hom_id]
  symm
  calc _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom) ⊗≫
          assocInv X Y Z ◁ ((assocNat f g h).hom ▷ assocInv X' Y' Z') ⊗≫
          ((assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ≫
            𝟙 _ ◁ (assocInvNat f g h).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom) ⊗≫
          assocInv X Y Z ◁ ((assocNat f g h).hom ▷ assocInv X' Y' Z') ⊗≫
          ((assocInv X Y Z ≫ assoc X Y Z) ◁ (assocInvNat f g h).hom ≫
            (assocCounit X Y Z).hom ▷ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
          (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom ≫
          assoc X Y Z ◁ (assocInvNat f g h).hom ≫ (α_ _ _ _).inv) ⊗≫
          (assocCounit X Y Z).hom ▷ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ ((ρ_ ((f ⊗ₘ g) ⊗ₘ h)).hom ≫ (λ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫
          (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
          (assocCounit X Y Z).hom ▷ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫ 𝟙 _ := by
        rw [E]
        simp only [Category.assoc]
    _ = 𝟙 _ ⊗≫ (assocInv X Y Z ◁ (assocUnit X Y Z).hom ⊗≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z) ▷
          ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ := by
        rw [T]
        bicategory

end Mate

section PentVar

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section PentVarMirror

variable (X Y Z W : B)

/-! Local names (file-local notation; `X Y Z W` are the section's). -/

set_option hygiene false in
local notation "a₂" => (assoc X (Y ⊗ Z) W)
set_option hygiene false in
local notation "a₂i" => (assocInv X (Y ⊗ Z) W)
set_option hygiene false in
local notation "a₄" => (assoc (X ⊗ Y) Z W)
set_option hygiene false in
local notation "a₄i" => (assocInv (X ⊗ Y) Z W)
set_option hygiene false in
local notation "a₅" => (assoc X Y (Z ⊗ W))
set_option hygiene false in
local notation "a₅i" => (assocInv X Y (Z ⊗ W))
set_option hygiene false in
local notation "A₁" => (assoc X Y Z ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "A₃" => (𝟙 X ⊗ₘ assoc Y Z W)
set_option hygiene false in
local notation "A₃i" => (𝟙 X ⊗ₘ assocInv Y Z W)
set_option hygiene false in
local notation "Fw" => ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
set_option hygiene false in
local notation "Gw'" => (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)
set_option hygiene false in
local notation "e₀" => (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
set_option hygiene false in
local notation "e₀'" => ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W)
set_option hygiene false in
local notation "η₂h" => (assocUnit X (Y ⊗ Z) W).hom
set_option hygiene false in
local notation "ε₂h" => (assocCounit X (Y ⊗ Z) W).hom
set_option hygiene false in
local notation "ε₄h" => (assocCounit (X ⊗ Y) Z W).hom
set_option hygiene false in
local notation "η₅h" => (assocUnit X Y (Z ⊗ W)).hom
set_option hygiene false in
local notation "ε₅h" => (assocCounit X Y (Z ⊗ W)).hom
set_option hygiene false in
local notation "wU₃h" => (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom
set_option hygiene false in
local notation "wC₃h" => (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom
set_option hygiene false in
local notation "πh" => (pentagonator X Y Z W).hom
set_option hygiene false in
local notation "εF" => (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W)
  (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))))
set_option hygiene false in
local notation "ηG" => (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)))
set_option hygiene false in
local notation "εG" => (compCounit₂ (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W)))
set_option hygiene false in
local notation "FM" => (fullMate εF ηG (pentagonator X Y Z W))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))
set_option hygiene false in
local notation "εE" => (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W)))
set_option hygiene false in
local notation "Φ" => (assocInv (X ⊗ Y) Z W ◁ (pentagonator X Y Z W).hom ⊗≫
  (assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W))
set_option hygiene false in
local notation "Ξ" => (𝟙 (((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
  (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((assocCounit X (Y ⊗ Z) W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
  (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom)

/-- **`pentVar₂Mirror` through the pentagonator**: on `a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W)`, insert `a_{X,Y⊗Z,W} ⊙ a•_{X,Y⊗Z,W}` by
the unit of `a` at `(X, Y⊗Z, W)`, then `(U_X ⊗ a_{Y,Z,W}) ⊙ (U_X ⊗ a•_{Y,Z,W})` by the whiskered unit `whiskerLeftEquivUnit X
(assocUnit Y Z W)`; the pentagonator `π_{X,Y,Z,W}` turns `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})` into
`a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}`, and the counit of `a` at `(X⊗Y, Z, W)` removes `a•_{X⊗Y,Z,W} ⊙ a_{X⊗Y,Z,W}`; what is left is
`a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W}`, the target of `pentVar₂Mirror`.

**Proof.** Whiskering by the adjoint equivalence `e = a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})` is injective (`rightCancel_whiskerRight`),
and so is composing with the counit of `e` (an iso); after both, each side reduces to `N = a• ◁ π ; ε_{X⊗Y,Z,W} ▷ a_{X,Y,Z⊗W}`: the
right side by the left triangle identities of `a` at `(X, Y⊗Z, W)` and of `U_X ⊗ a_{Y,Z,W}` (`whiskerLeftEquiv_left_triangle`); the
left side — `pentVar₂Mirror = varTgtLast (varSrcFirst pentRev⁻¹)`, `pentRev = α⁻¹ ≪≫ fullMate εF ηG π` — because the (V4) tail and the
counit of `e` compose to `εF`, so `fullMate_whiskerRight_demate` (with the triangle `compUnit₂_left_triangle` of
`ηG = compUnit₂ η₄ η₅`, `εG = compCounit₂ ε₄ ε₅`) replaces `(fullMate …)⁻¹ ▷ F ; εF` by `G' ◁ π ; εG`, and the (V1) head `η₅` with the
`ε₅` of `εG` is the left triangle identity at `(X, Y, Z⊗W)`. Two interchanges on each side; the glue is `bicategory`. -/
theorem pentVar₂Mirror_hom :
    (pentVar₂Mirror X Y Z W).hom =
      𝟙 (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ (assocUnit X (Y ⊗ Z) W).hom ⊗≫
        (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
          ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ assocInv X (Y ⊗ Z) W) ⊗≫
        (assocInv (X ⊗ Y) Z W ◁ (pentagonator X Y Z W).hom) ▷
          ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ⊗≫
        ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ▷
          ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ⊗≫
        𝟙 (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) := by
  -- the triangle identities
  have tri₂ : η₂h ▷ a₂ ≫ (α_ a₂ a₂i a₂).hom ≫ a₂ ◁ ε₂h = (λ_ a₂).hom ≫ (ρ_ a₂).inv :=
    ((assocEquiv B).app (X, Y ⊗ Z, W)).adj.left_triangle_explicit
  have tri₃ : (assocUnit Y Z W).hom ▷ assoc Y Z W ≫ (α_ _ _ _).hom ≫ assoc Y Z W ◁ (assocCounit Y Z W).hom =
      (λ_ (assoc Y Z W)).hom ≫ (ρ_ (assoc Y Z W)).inv :=
    ((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit
  have tri₄ : (assocUnit (X ⊗ Y) Z W).hom ▷ a₄ ≫ (α_ _ _ _).hom ≫ a₄ ◁ ε₄h = (λ_ a₄).hom ≫ (ρ_ a₄).inv :=
    ((assocEquiv B).app (X ⊗ Y, Z, W)).adj.left_triangle_explicit
  have tri₅ : η₅h ▷ a₅ ≫ (α_ a₅ a₅i a₅).hom ≫ a₅ ◁ ε₅h = (λ_ a₅).hom ≫ (ρ_ a₅).inv :=
    ((assocEquiv B).app (X, Y, Z ⊗ W)).adj.left_triangle_explicit
  have tri₃' := whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W) tri₃
  have triG := compUnit₂_left_triangle (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))
    (assocCounit X Y (Z ⊗ W)) tri₄ tri₅
  -- the full reversal de-mated
  have demate := fullMate_whiskerRight_demate εF ηG εG triG (pentagonator X Y Z W)
  have demate' : (FM).inv ▷ Fw ≫ (εF).hom = Gw' ◁ πh ≫ (εG).hom := by
    rw [← demate, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  -- the reduction of both sides by `▷ e₀` and the counit of `e₀`
  set N : (a₄i ≫ A₁) ≫ e₀ ⟶ a₅ ≫ 𝟙 _ := 𝟙 _ ⊗≫ a₄i ◁ πh ⊗≫ ε₄h ▷ a₅ ⊗≫ 𝟙 _ with hN
  have hL : (pentVar₂Mirror X Y Z W).hom ▷ e₀ ≫ (α_ _ _ _).hom ≫ a₅ ◁ (εE).hom = N := by
    calc _ = 𝟙 _ ⊗≫ η₅h ▷ (a₄i ≫ Fw) ⊗≫ a₅ ◁ ((FM).inv ▷ Fw ≫ (εF).hom) ⊗≫ 𝟙 _ := by
          unfold pentVar₂Mirror varSrcFirst varTgtLast pentRev
          simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
            Iso.symm_symm_eq, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp, Category.assoc]
          bicategory
      _ = 𝟙 _ ⊗≫ η₅h ▷ (a₄i ≫ Fw) ⊗≫ a₅ ◁ (Gw' ◁ πh ≫ (εG).hom) ⊗≫ 𝟙 _ := by rw [demate']
      _ = 𝟙 _ ⊗≫ (η₅h ▷ (a₄i ≫ Fw) ≫ (a₅ ≫ a₅i) ◁ Φ) ⊗≫ a₅ ◁ ε₅h ⊗≫ 𝟙 _ := by
          simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ Φ ≫ η₅h ▷ (𝟙 _ ≫ a₅)) ⊗≫ a₅ ◁ ε₅h ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ a₄i ◁ πh ⊗≫ ε₄h ▷ a₅ ⊗≫ (η₅h ▷ a₅ ≫ (α_ a₅ a₅i a₅).hom ≫ a₅ ◁ ε₅h) ⊗≫ 𝟙 _ := by bicategory
      _ = N := by rw [tri₅, hN]; bicategory
  have hR : (𝟙 (a₄i ≫ A₁) ⊗≫ (a₄i ≫ A₁) ◁ η₂h ⊗≫ (a₄i ≫ A₁ ≫ a₂) ◁ (wU₃h ▷ a₂i) ⊗≫
      (a₄i ◁ πh) ▷ e₀' ⊗≫ (ε₄h ▷ a₅) ▷ e₀' ⊗≫ 𝟙 (a₅ ≫ e₀')) ▷ e₀ ≫ (α_ _ _ _).hom ≫ a₅ ◁ (εE).hom = N := by
    calc _ = 𝟙 _ ⊗≫ (a₄i ≫ A₁) ◁ (η₂h ▷ e₀) ⊗≫ (a₄i ≫ A₁ ≫ a₂) ◁ (wU₃h ▷ (a₂i ≫ e₀)) ⊗≫
            (Φ ▷ (e₀' ≫ e₀) ≫ (𝟙 _ ≫ a₅) ◁ Ξ) ⊗≫ 𝟙 _ := by
          simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (a₄i ≫ A₁) ◁ (η₂h ▷ e₀) ⊗≫ (a₄i ≫ A₁ ≫ a₂) ◁ (wU₃h ▷ (a₂i ≫ e₀)) ⊗≫
            ((a₄i ≫ Fw) ◁ Ξ ≫ Φ ▷ 𝟙 _) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (a₄i ≫ A₁) ◁ (η₂h ▷ e₀) ⊗≫
            (a₄i ≫ A₁ ≫ a₂) ◁ (wU₃h ▷ ((a₂i ≫ a₂) ≫ A₃) ≫ (A₃ ≫ A₃i) ◁ (ε₂h ▷ A₃)) ⊗≫
            (a₄i ≫ A₁ ≫ a₂ ≫ A₃) ◁ wC₃h ⊗≫ Φ ▷ 𝟙 _ ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (a₄i ≫ A₁) ◁ (η₂h ▷ e₀) ⊗≫
            (a₄i ≫ A₁ ≫ a₂) ◁ (𝟙 _ ◁ (ε₂h ▷ A₃) ≫ wU₃h ▷ (𝟙 _ ≫ A₃)) ⊗≫
            (a₄i ≫ A₁ ≫ a₂ ≫ A₃) ◁ wC₃h ⊗≫ Φ ▷ 𝟙 _ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (a₄i ≫ A₁) ◁ ((η₂h ▷ a₂ ≫ (α_ a₂ a₂i a₂).hom ≫ a₂ ◁ ε₂h) ▷ A₃) ⊗≫
            (a₄i ≫ A₁ ≫ a₂) ◁ (wU₃h ▷ A₃ ≫ (α_ A₃ A₃i A₃).hom ≫ A₃ ◁ wC₃h) ⊗≫ Φ ▷ 𝟙 _ ⊗≫ 𝟙 _ := by
          bicategory
      _ = N := by rw [tri₂, tri₃', hN]; bicategory
  -- cancel `▷ e₀` and the counit
  have key : (pentVar₂Mirror X Y Z W).hom ▷ e₀ =
      (𝟙 (a₄i ≫ A₁) ⊗≫ (a₄i ≫ A₁) ◁ η₂h ⊗≫ (a₄i ≫ A₁ ≫ a₂) ◁ (wU₃h ▷ a₂i) ⊗≫
        (a₄i ◁ πh) ▷ e₀' ⊗≫ (ε₄h ▷ a₅) ▷ e₀' ⊗≫ 𝟙 (a₅ ≫ e₀')) ▷ e₀ := by
    rw [← cancel_mono ((α_ a₅ e₀' e₀).hom ≫ a₅ ◁ (εE).hom), hL, hR]
  calc (pentVar₂Mirror X Y Z W).hom = rightCancel ηE ((pentVar₂Mirror X Y Z W).hom ▷ e₀) :=
        (rightCancel_whiskerRight ηE _).symm
    _ = rightCancel ηE (_ ▷ e₀) := by rw [key]
    _ = _ := rightCancel_whiskerRight ηE _

end PentVarMirror

end PentVar

end MonoidalBicategory

end Cattrace
