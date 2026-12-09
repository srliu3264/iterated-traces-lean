import Cattrace.Paper.ShadowTriangleRotationUpper

/-!
# Unit contraction on the left, upper side: `γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)`

DAG node `lem_shadow_rearrangement_unit_contraction_left_upper` (G1's node, split by G3; the upper side of
`lem_shadow_rearrangement_unit_contraction_left`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems* (`literature/iterated_traces-src/iterated_traces.tex`): Figure `fig:shadow_isomorphism_unit`
(`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21) read in mirror image — the paper draws only "one of the
unit conditions" (line 1110), the one for `θ_{M,U_A}`; this is the corresponding region for `θ_{U_A,M}`, which is
not drawn — and Definition 2.12, the right triangle of the unit diagram (lines 328-331); for the upper side the
paper asserts the second shadow as an instance of Proposition 6.11 (line 1244) and draws nothing.

## Setting

`B` a symmetric monoidal bicategory, `A : B`, `d : ShadowDatum .upper A` an upper one-sided dualizability datum
(`def_shadow_functor_either_side` at `s = upper`): `A' = d.dual`, `C' = d.coev`, `E' = d.ev`, the loop
`T = d.T : A ⟶ A` and the triangle 2-cell `△ = d.triangle : 𝟙 A ≅ T` (with its companion `△'`). `Sh = shadowFunctor d :
(A ⟶ A) ⥤ (I ⟶ I)` is the upper shadow functor, `γ^{up} = gammaUpper d d` the upper rearrangement of
`def_shadow_rearrangement_either_side_upper` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`: the mirrored
necklace rearrangement `γ°` on the mirror functor `Sh°`, conjugated by the transport `β = shadowTransportIso d` of
`def_shadow_functor_upper_transport`), and

`γ''_M := Sh(l°_{T⊙M}⁻¹) ; γ^{up}_{U_A,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ≅ Sh(M ⊙ T)`

is `gammaDoublePrimeUpper d M` of `Cattrace.Paper.ShadowZigzagTransportUpper`, literally the node's `γ''_M`
(`(shadowFunctor d).mapIso (λ_ (d.T ≫ M)).symm ≪≫ gammaUpper d d (𝟙 A) M ≪≫ (shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T))`).
Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is "`α` then `β`"); `l° = λ_`, `r° = ρ_` are
the unitors of `B` for `⊙`.

## Statement

`γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)` as 2-cells `Sh(T ⊙ M) ⇒ Sh(M)`: contracting the inner pair of
the double loop `Sh(T ⊙ M)` by `△⁻¹` (and the unitor `l°`), and rotating the loop by `γ''` so that the other pair
becomes the inner one and contracting that (with `r°`), give the same 2-cell (`gammaDoublePrimeUpper_contraction`).

## Proof (the node's three steps, from (ZZ') of `lem_shadow_triangle_rotation_upper`)

1. (ZZ'), `triangleRotationUpper' d M`: `Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))` as 2-cells
   `Sh(M) ⇒ Sh(M ⊙ T)`.
2. Precompose both sides with `Sh((△⁻¹ ▷ M) ; l°_M) : Sh(T ⊙ M) ⇒ Sh(M)`. On the left,
   `Sh((△⁻¹ ▷ M) ; l°_M) ; Sh(l°_M⁻¹ ; (△ ▷ M)) = Sh((△⁻¹ ; △) ▷ M) = id` by the functoriality of `Sh`
   (`Functor.map_comp`, `Functor.map_id`), of `− ▷ M` (`inv_hom_whiskerRight`) and the invertibility of `l°_M`; so
   `γ''_M = Sh((△⁻¹ ▷ M) ; l°_M ; r°_M⁻¹ ; (M ◁ △)) = Sh(c_M⁻¹)`, the node's form (i).
3. Postcompose with `Sh((M ◁ △⁻¹) ; r°_M)`: `Sh(c_M⁻¹ ; (M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M ; r°_M⁻¹ ; (M ◁ (△ ; △⁻¹)) ; r°_M)
   = Sh((△⁻¹ ▷ M) ; l°_M)` (`whiskerLeft_hom_inv`, `Iso.inv_hom_id`).

The route is the direct one through (ZZ'); the alternative through the involution `γ^{up}_{M,U} ; γ^{up}_{U,M} = id`
would need more. The theorem has no `sorry` of its own; it inherits the `sorry` of `triangleRotationMirror'`
(`lem_shadow_triangle_rotation_upper`, step 9) through `triangleRotationUpper'`.

## Name

After the landed lower sibling `Cattrace.Paper.ShadowRearrangementUnitContraction` (`gammaPrime_contraction`, for
`γ'_M` from `triangleRotation`): the theorem is named after the 2-cell it is about, `gammaDoublePrimeUpper_contraction`;
the lower-left sibling (`lem_shadow_rearrangement_unit_contraction_left_lower`, G1, not yet landed) is then
`gammaDoublePrime_contraction`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- **Unit contraction on the left, upper side** (DAG node `lem_shadow_rearrangement_unit_contraction_left_upper`):
`γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)` as 2-cells `Sh(T ⊙ M) ⇒ Sh(M)` of `B(I, I)`, for an upper
one-sided dualizability datum `d` of `A` and `M : A ⟶ A`, with `Sh = shadowFunctor d`, `△ = d.triangle : 𝟙 A ≅ d.T`
and `γ''_M = gammaDoublePrimeUpper d M = Sh(l°_{T⊙M}⁻¹) ; γ^{up}_{U_A,M} ; Sh(M ◁ r°_T)`.

Proof (the node's three steps): by (ZZ') `triangleRotationUpper' d M`,
`Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))`; precomposing with `Sh((△⁻¹ ▷ M) ; l°_M)`, whose composite with
`Sh(l°_M⁻¹ ; (△ ▷ M))` is `Sh(id)` (functoriality of `Sh` and of `− ▷ M`), gives
`γ''_M = Sh((△⁻¹ ▷ M) ; l°_M ; r°_M⁻¹ ; (M ◁ △))`; postcomposing with `Sh((M ◁ △⁻¹) ; r°_M)` and cancelling
`(M ◁ △) ; (M ◁ △⁻¹)` and `r°_M⁻¹ ; r°_M` inside `Sh` gives the claim. -/
theorem gammaDoublePrimeUpper_contraction :
    (gammaDoublePrimeUpper d M).hom ≫ (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) =
      (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
  -- Step 2: `γ''_M = Sh(c_M⁻¹)`, from (ZZ') by precomposing with `Sh((△⁻¹ ▷ M) ; l°_M)`.
  have hγ : (gammaDoublePrimeUpper d M).hom =
      (shadowFunctor d).map ((d.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ ((ρ_ M).inv ≫ M ◁ d.triangle.hom)) := by
    calc (gammaDoublePrimeUpper d M).hom
        = (shadowFunctor d).map ((d.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ ((λ_ M).inv ≫ d.triangle.hom ▷ M)) ≫
            (gammaDoublePrimeUpper d M).hom := by
          have hid : (d.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ ((λ_ M).inv ≫ d.triangle.hom ▷ M) =
              𝟙 (d.T ≫ M) := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
          rw [hid, Functor.map_id, Category.id_comp]
      _ = (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) ≫
            ((shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (gammaDoublePrimeUpper d M).hom) := by
          rw [Functor.map_comp, Category.assoc]
      _ = _ := by
          rw [triangleRotationUpper', ← Functor.map_comp]
  -- Step 3: postcompose with `Sh((M ◁ △⁻¹) ; r°_M)` and cancel inside `Sh`.
  rw [hγ, ← Functor.map_comp]
  congr 1
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id, Category.comp_id]

end ShadowDatum

end Cattrace
