import Cattrace.Paper.DualTriangleEvents.Conjugate

/-!
# `lem_dual_triangle_events_mirror`: the mirror dual-triangle square read on the events (the right bridge's brick)

The square of `lem_dual_triangle_compare_mirror` tensored with `U_{A*}` and read on the four events of
`Cattrace.Paper.DualTriangleEvents` (`def_dual_triangle_events_cells`), as the brick (B0) of `lem_right_composite_dual_triangle_bridge` on
the tail `C*_2, C_5, E_6` of `twistWord3a`: on `C*_2 ⟶ E_6`, "`C_E` then `(△*)⁻¹`" (`rdtLHS`) equals "`△` then `P_C`" (`rdtRHS`). The proof is
`right_of_C` of `DualTriangleEvents.Adjunctions` applied to `dtbUT_eq_conjugate` (`DualTriangleEvents.Conjugate`): the landed transpose lemma
`conjugateEquiv_comp_id_transpose` for the events dual pairs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **`lem_dual_triangle_events_mirror`**: `rdtLHS d = rdtRHS d`, i.e. as 2-cells `C*_7 ⟶ E_x` (the right's `C*_2 ⟶ E_6`),
`λ⁻¹ ≫ C_E ▷ C*_7 ≫ α ≫ E_x ◁ dtbUT⁻¹ ≫ ρ = ρ⁻¹ ≫ C*_7 ◁ dtbLT ≫ α⁻¹ ≫ P_C ▷ E_x ≫ λ`.

**Proof.** The mirror of `leftDualTriangle_events` (`DualTriangleEvents.Left`). 1. `dualTriangleCompareMirror d`
(`lem_dual_triangle_compare_mirror`, `DualTriangleCompareMirror`) states the mirror square as 2-cells `P* ⟶ Q` (rest `A`): the unit
`adjQ.unit` inserted before `P*`, then `(△* ≫ splitRightIso⁻¹)⁻¹` collapsing `Q* ⊙ P*`, equals `(△ ≫ splitLeftIso⁻¹)` inserted after `P*`,
then `adjP.counit` cancelling `P* ⊙ P`, with the unitors and associators of `B` between. 2. Apply `(tensorFun B).map₂ ((−) ×ₘ 𝟙 (𝟙 A*))` and
distribute it (`map₂_comp`, `map₂_whiskerRight_eq`, `whiskerLeft_map₂_eq`), the structural cells of `B` coming out conjugated by the
tensorators and unit constraints. 3. Conjugate by `rdtCmpC2` (source `C*_7 ≅ rg ⊙ (P* ⊗ U)`) and `rdtCmpE6` (target `E_x ≅ rg ⊙ (Q ⊗ U)`),
insert `dtbRgCancel`, `dtbRgCancel'` between consecutive factors, and replace the four cells by their events forms through
`dtb_CE_eq`, `dtb_UT_eq`, `dtb_LT_eq`, `dtb_pairCancel_eq`; the comparison isos cancel pairwise, leaving the unitors and associators of the
statement, which is `rdtLHS = rdtRHS` as written (`rdtRHS`'s last three cells are `twistStage3b`'s `(α_).inv ≫ pairCancel ▷ _ ≫ (λ_).hom`
on the tail, by `rfl`). ∎ -/
theorem rightDualTriangle_events : rdtLHS d = rdtRHS d :=
  right_of_C d (dtbUT_eq_conjugate d).symm

end TwoDualizableData

end Cattrace
