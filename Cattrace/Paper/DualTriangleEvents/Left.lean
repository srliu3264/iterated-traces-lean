import Cattrace.Paper.DualTriangleEvents.Conjugate

/-!
# `lem_dual_triangle_events`: the dual-triangle square read on the events (the left bridge's brick)

The square of `lem_dual_triangle_compare` (Figure 6.25) tensored with `U_{A*}` and read on the four events of
`Cattrace.Paper.DualTriangleEvents` (`def_dual_triangle_events_cells`), in the form the brick of `lem_left_composite_dual_triangle_bridge`
uses (the designer's `dtbSquare`): `P_C` on `C*_7 ⊙ C_1` under `E*_8` equals `E*_8 ⊙ C*_7` collapsed before `C_1` (`dtbUT⁻¹`), `C_E`
inserted after `C_1`, `C_1 ⊙ E_x` collapsed (`dtbLT⁻¹`). The proof is `left_of_C` of `DualTriangleEvents.Adjunctions` applied to
`dtbUT_eq_conjugate` (`DualTriangleEvents.Conjugate`): the landed transpose lemma `conjugateEquiv_id_comp_transpose` for the events dual pairs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **`lem_dual_triangle_events`**: the dual-triangle square in events,
`E*_8 ◁ P_C ≫ ρ = α⁻¹ ≫ dtbUT⁻¹ ▷ C_1 ≫ λ ≫ ρ⁻¹ ≫ C_1 ◁ C_E ≫ α⁻¹ ≫ dtbLT⁻¹ ▷ E*_8 ≫ λ` as 2-cells `E*_8 ⊙ (C*_7 ⊙ C_1) ⟶ E*_8`.

**Proof.** 1. *The abstract square.* `dualTriangleCompare d` (`lem_dual_triangle_compare`, `DualTriangleCompare`) states, as 2-cells `P ⟶ Q*`
(`P = splitP`, `Q* = splitQStar`, rest `A`): `(λ_ P).inv ≫ (△* ≫ splitRightIso⁻¹) ▷ P ≫ α ≫ Q* ◁ adjP.counit ≫ (ρ_ Q*).hom =
(ρ_ P).inv ≫ P ◁ adjQ.unit ≫ α⁻¹ ≫ (splitLeftIso ≫ △⁻¹) ▷ Q* ≫ (λ_ Q*).hom`.
2. *Tensoring with `U_{A*}`.* Apply the functor `(tensorFun B).map₂ ((−) ×ₘ 𝟙 (𝟙 A*))` (the pseudofunctor `⊗` on 2-cells, second argument the
identity 2-cell of `U_{A*}`) to both sides; `map₂_comp` distributes it over the composites, and `map₂_whiskerRight_eq`,
`whiskerLeft_map₂_eq` (`SlotUnitForms`) write `⊗((x ▷ y) × 1)` and `⊗((x ◁ y) × 1)` as `⊗(x × 1) ▷ (y ⊗ U)` and `(x ⊗ U) ◁ ⊗(y × 1)` conjugated
by the tensorators `tensorRightComp`; the unitors and associators of `B` on the 1-cells `x ⊗ U` come out as the structural cells of `B`
conjugated by the same tensorators and unit constraints (`tensorIdIso`).
3. *Reading on the events.* Conjugate both sides by `rdtCmpC5` (source) and `rdtCmpEy` (target) and insert `rg ⊙ rg'` (`dtbRgCancel`) and
`rg' ⊙ rg` (`dtbRgCancel'`) between consecutive factors: by the four bridging lemmas, `⊗(adjP.counit × 1)` conjugated is `pairCancel`
(`dtb_pairCancel_eq`), `⊗(adjQ.unit × 1)` conjugated is `dtbCE` (`dtb_CE_eq`), `⊗((△* ≫ splitRightIso⁻¹) × 1)` conjugated is `dtbUT` after the
common `dtbTStarTensor` (`dtb_UT_eq`), and `⊗((△ ≫ splitLeftIso⁻¹) × 1)` conjugated is `dtbLT` (`dtb_LT_eq`); between consecutive cells the
comparison isos cancel pairwise (`rdtCmpC2.inv ≫ rdtCmpC2.hom` and the like), leaving exactly the unitors and associators of `B` of the
statement.
4. *The brick's form.* The statement has the invertible prefix `α⁻¹ ≫ dtbUT⁻¹ ▷ C_1 ≫ λ` on its right side and `E*_8 ◁ P_C ≫ ρ` on its left;
moving `dtbUT ▷ C_1` to the left side and cancelling `λ`, `α` (`Iso.inv_comp_eq`, `whiskerRight_inv_hom`, `bicategory`) turns it into the
square of 3 whiskered by nothing (the events form of 1), so 3 proves it. ∎ -/
theorem leftDualTriangle_events :
    dtbE8 d ◁ pairCancel d.coevDual d.coev d.coevCounit ≫ (ρ_ (dtbE8 d)).hom =
      (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d)).inv ≫ (dtbUT d).inv ▷ dtbC1 d ≫ (λ_ (dtbC1 d)).hom ≫
        (ρ_ (dtbC1 d)).inv ≫ dtbC1 d ◁ dtbCE d ≫ (α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).inv ≫
        (dtbLT d).inv ▷ dtbE8 d ≫ (λ_ (dtbE8 d)).hom :=
  left_of_C d (dtbUT_eq_conjugate d).symm

/-- The designer's name for the left square. -/
theorem dtbSquare :
    dtbE8 d ◁ pairCancel d.coevDual d.coev d.coevCounit ≫ (ρ_ (dtbE8 d)).hom =
      (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d)).inv ≫ (dtbUT d).inv ▷ dtbC1 d ≫ (λ_ (dtbC1 d)).hom ≫
        (ρ_ (dtbC1 d)).inv ≫ dtbC1 d ◁ dtbCE d ≫ (α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).inv ≫
        (dtbLT d).inv ▷ dtbE8 d ≫ (λ_ (dtbE8 d)).hom :=
  leftDualTriangle_events d

end TwoDualizableData

end Cattrace
