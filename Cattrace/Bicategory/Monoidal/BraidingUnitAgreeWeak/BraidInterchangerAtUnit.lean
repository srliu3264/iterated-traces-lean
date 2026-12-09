import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.BraidingUnit

/-!
# The braid interchanger at `(I, I, I, I)` is the conjugate by `β` of the identity — region B2 of
`lem_braiding_unit_2cells_agree_weak`

DAG node `lem_braiding_unit_agree_weak_braid_interchanger_at_unit` (G3; region B2 of the direct route of
`lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §3 for `lem_braiding_unit_2cells_agree_weak`). Let `B` be a braided monoidal
bicategory in the fully weak sense of Stay (`Cattrace.BraidedMonoidalBicategoryWeak`; only the braiding's components are used
here, so the main theorem binds `Cattrace.BraidedMonoidalBicategoryStructWeak`, the corollary at `β_I`
`Cattrace.BraidedMonoidalBicategoryHexStructWeak`), `I` its unit, `b := b_{I,I}` and `β : b ≅ U_{I⊗I}` ANY invertible 2-cell
(for instance `β_I = braidUnitBetaIso`, `lem_braiding_unit` (2a)).

Face R6 of Stay's axiom (5), the `(2,2)` shuffle, at `(X, Y, Z, W) = (I, I, I, I)` is the braid interchanger
`braidInterchange I I I I : (b ⊗ U_{I⊗I}) ⊙ (U_{I⊗I} ⊗ b) ≅ (U_{I⊗I} ⊗ b) ⊙ (b ⊗ U_{I⊗I})` (Stay `ccb.tex` line 1509, "a pair of
braidings that commute, so one face is a square"; `Cattrace.Bicategory.Monoidal.Weak.Braided`): the tensorator square
`χ⁻¹ ; (r°_b ⊗ l°_b) ; (l°⁻¹_b ⊗ r°⁻¹_b) ; χ` of the pseudofunctor `⊗` at the pair of 1-cells `(b, b)`.

* `tensoratorSquare_id_id`: **the same square at a pair of identity 1-cells `(U_X, U_Y)` is the identity 2-cell outright**:
  the two tensorators coincide and the middle `⊗(r°_U ; l°⁻¹_U, l°_U ; r°⁻¹_U)` is `⊗(𝟙, 𝟙) = 𝟙` because `λ_ (𝟙 a) = ρ_ (𝟙 a)`
  in every bicategory (`Bicategory.unitors_equal`). (A correction to the plan's "a composite of the unit constraints
  `tensorIdLeft`/`tensorIdRight`, `mapId`": no unit constraint of `⊗` occurs.)
* `braidInterchange_I_eq_unit_constraints`: **the braid interchanger at `I⁴` is the conjugate of that identity square by
  `β ⊗ U` and `U ⊗ β`**, for ANY invertible `β : b ⇒ U_{I⊗I}`:
  `braidInterchange I I I I = ((β ⊗ U) ▷ (U ⊗ b)) ; ((U ⊗ U) ◁ (U ⊗ β)) ; ((U ⊗ U) ◁ (β⁻¹ ⊗ U)) ; ((U ⊗ β⁻¹) ▷ (b ⊗ U))`,
  by the naturality of the tensorator in both 1-cell arguments (Mathlib's `Pseudofunctor.map₂_whisker_right`,
  `map₂_whisker_left` of `⊗`, DAG node `lem_tensorator_natural`, and the functoriality `map₂_comp` of `⊗` on 2-cells) and
  the unitor laws `whiskerRight_id`, `id_whiskerLeft`, `unitors_equal` of `B`.
* `braidInterchange_I_eq_unit_constraints_braidUnitBeta`: the instance at `β := braidUnitBetaIso` (`β_I`,
  `lem_braiding_unit` (2a)), which exists in the library independently of the claim of the parent node: `β` enters only
  through its existence and invertibility, so there is no circularity.

So R6 at `I⁴` is a composite of the four 2-cells `β ⊗ U`, `U ⊗ β` and their inverses, whiskered — no hexagon cell, no
pentagonator, no constraint of `⊗`; region B3 substitutes it into axiom (5).

## Conventions

As in `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`: composition diagrammatic (`f ≫ g` = `f` then `g`), `I = unitObj B`,
`U_X = 𝟙 X`, `b = braid`, `⊗ = tensorFun B` with `f ⊗ₘ g = ⊗.map (f ×ₘ g)`; a 2-cell `α ⊗ θ` of the paper is
`(tensorFun B).map₂ (α ×ₘ θ)`, so `β ⊗ U_{I⊗I}` is `(tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 (I ⊗ I)))`; the tensorator
`χ_{(f,g),(f',g')} : (f ⊙ f') ⊗ (g ⊙ g') ≅ (f ⊗ g) ⊙ (f' ⊗ g')` is `(tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')` (Mathlib's direction).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Square

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **The tensorator square at a pair of identity 1-cells is the identity 2-cell.** The square
`χ⁻¹_{(U_X,U_Y),(U_X,U_Y)} ; (r°_{U_X} ⊗ l°_{U_Y}) ; (l°⁻¹_{U_X} ⊗ r°⁻¹_{U_Y}) ; χ_{(U_X,U_Y),(U_X,U_Y)}` — the shape of
`braidInterchange` (Stay's face R6) with both braidings replaced by identities — equals `𝟙 ((U_X ⊗ U_Y) ⊙ (U_X ⊗ U_Y))`.

**Proof.** `⊗` preserves vertical composition (`map₂_comp`), and in `B × B` the middle 2-cell is
`(r°_{U_X} ; l°⁻¹_{U_X}, l°_{U_Y} ; r°⁻¹_{U_Y}) = (𝟙, 𝟙)` because `λ_ (𝟙 a) = ρ_ (𝟙 a)` (`unitors_equal`, `unitors_inv_equal`);
`⊗(𝟙) = 𝟙` (`map₂_id`) and `χ⁻¹ ; χ = 𝟙`. -/
theorem tensoratorSquare_id_id (X Y : B) :
    ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).inv ≫
        (tensorFun B).map₂ ((ρ_ (𝟙 X)).hom ×ₘ (λ_ (𝟙 Y)).hom) ≫
        (tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (ρ_ (𝟙 Y)).inv) ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).hom =
      𝟙 ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y)) := by
  have h : ((ρ_ (𝟙 X)).hom ×ₘ (λ_ (𝟙 Y)).hom) ≫ ((λ_ (𝟙 X)).inv ×ₘ (ρ_ (𝟙 Y)).inv) =
      𝟙 ((𝟙 X ×ₘ 𝟙 Y) ≫ (𝟙 X ×ₘ 𝟙 Y)) :=
    Prod.ext (by simp [unitors_equal, unitors_inv_equal]) (by simp [unitors_equal, unitors_inv_equal])
  rw [← PrelaxFunctor.map₂_comp_assoc, h, PrelaxFunctor.map₂_id, Category.id_comp, Iso.inv_hom_id]

end Square

section Interchanger

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **The braid interchanger at `(I, I, I, I)` is the conjugate by `β ⊗ U`, `U ⊗ β` of the identity square**, for ANY
invertible 2-cell `β : b_{I,I} ≅ U_{I⊗I}` (DAG node `lem_braiding_unit_agree_weak_braid_interchanger_at_unit`; Stay's face R6
of axiom (5) at `I⁴`, `ccb.tex` line 1509): with `b = b_{I,I}`, `U = U_{I⊗I}`,
`braidInterchange I I I I = ((β ⊗ U) ▷ (U ⊗ b)) ; ((U ⊗ U) ◁ (U ⊗ β)) ; ((U ⊗ U) ◁ (β⁻¹ ⊗ U)) ; ((U ⊗ β⁻¹) ▷ (b ⊗ U))`
as 2-cells `(b ⊗ U) ⊙ (U ⊗ b) ⇒ (U ⊗ b) ⊙ (b ⊗ U)`. The square at `(U, U)` through which the conjugation passes is the
identity (`tensoratorSquare_id_id`), so no constraint of `⊗` is left.

**Proof.** `braidInterchange I I I I = χ⁻¹ ; ⊗(r°_b ⊗ l°_b) ; ⊗(l°⁻¹_b ⊗ r°⁻¹_b) ; χ`. In `B × B`, componentwise, the middle 2-cell
`(r°_b ; l°⁻¹_b, l°_b ; r°⁻¹_b)` equals the 2-cell
`((β, 𝟙) ▷ (U, b)) ; ((U, U) ◁ (𝟙, β)) ; ((U, U) ◁ (β⁻¹, 𝟙)) ; ((𝟙, β⁻¹) ▷ (b, U))`: first component
`(β ▷ U) ; (U ◁ β⁻¹) = (r°_b ; β ; r°⁻¹_U) ; (l°_U ; β⁻¹ ; l°⁻¹_b) = r°_b ; l°⁻¹_b` by `whiskerRight_id`, `id_whiskerLeft` and
`λ_ (𝟙 a) = ρ_ (𝟙 a)` (`unitors_equal`); second component likewise with `unitors_inv_equal`. Then `⊗` of the four-fold composite
splits by `map₂_comp`, and each factor `⊗(θ ▷ h)`, `⊗(f ◁ θ)` is the whiskering `⊗θ ▷ ⊗h`, `⊗f ◁ ⊗θ` conjugated by the
tensorators (Mathlib's `Pseudofunctor.map₂_whisker_right`, `map₂_whisker_left` — DAG node `lem_tensorator_natural`); the
adjacent tensorators cancel and the outer ones cancel against `χ⁻¹`, `χ` of the interchanger. -/
theorem braidInterchange_I_eq_unit_constraints (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) :
    (braidInterchange (unitObj B) (unitObj B) (unitObj B) (unitObj B)).hom =
      (tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 (unitObj B ⊗ unitObj B))) ▷
          (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫
        (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ unitObj B)) ×ₘ β.hom) ≫
        (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁
          (tensorFun B).map₂ (β.inv ×ₘ 𝟙 (𝟙 (unitObj B ⊗ unitObj B))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ unitObj B)) ×ₘ β.inv) ▷
          (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) := by
  have hP : ((ρ_ (braid (unitObj B) (unitObj B))).hom ×ₘ (λ_ (braid (unitObj B) (unitObj B))).hom) ≫
        ((λ_ (braid (unitObj B) (unitObj B))).inv ×ₘ (ρ_ (braid (unitObj B) (unitObj B))).inv) =
      ((β.hom ×ₘ 𝟙 (𝟙 (unitObj B ⊗ unitObj B))) ▷
          (𝟙 (unitObj B ⊗ unitObj B) ×ₘ braid (unitObj B) (unitObj B))) ≫
        ((𝟙 (unitObj B ⊗ unitObj B) ×ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁
          (𝟙 (𝟙 (unitObj B ⊗ unitObj B)) ×ₘ β.hom)) ≫
        ((𝟙 (unitObj B ⊗ unitObj B) ×ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁
          (β.inv ×ₘ 𝟙 (𝟙 (unitObj B ⊗ unitObj B)))) ≫
        ((𝟙 (𝟙 (unitObj B ⊗ unitObj B)) ×ₘ β.inv) ▷
          (braid (unitObj B) (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ unitObj B))) :=
    Prod.ext (by simp [unitors_equal, unitors_inv_equal]) (by simp [unitors_equal, unitors_inv_equal])
  simp only [braidInterchange, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  rw [← PrelaxFunctor.map₂_comp_assoc, hP]
  simp only [PrelaxFunctor.map₂_comp, (tensorFun B).map₂_whisker_right, (tensorFun B).map₂_whisker_left,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end Interchanger

section BetaI

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `braidInterchange_I_eq_unit_constraints` at `β := β_I = braidUnitBetaIso : b_{I,I} ≅ U_{I⊗I}` (`lem_braiding_unit` (2a),
`Cattrace.Bicategory.Monoidal.BraidingUnit`; `braidUnitBeta = braidUnitBetaIso.hom`): the face R6 of axiom (5) at `I⁴` is the
conjugate by `β_I ⊗ U`, `U ⊗ β_I` of the identity. `β_I` is a landed 2-cell built from `u_I` and `υ_I` without the claim of the
parent node, so nothing circular enters. -/
theorem braidInterchange_I_eq_unit_constraints_braidUnitBeta :
    (braidInterchange (unitObj B) (unitObj B) (unitObj B) (unitObj B)).hom =
      (tensorFun B).map₂ (braidUnitBeta ×ₘ 𝟙 (𝟙 (unitObj B ⊗ unitObj B))) ▷
          (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫
        (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ unitObj B)) ×ₘ braidUnitBeta) ≫
        (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁
          (tensorFun B).map₂ (braidUnitBetaIso.inv ×ₘ 𝟙 (𝟙 (unitObj B ⊗ unitObj B))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ unitObj B)) ×ₘ braidUnitBetaIso.inv) ▷
          (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) :=
  braidInterchange_I_eq_unit_constraints braidUnitBetaIso

end BetaI

end Cattrace.BraidedMonoidalBicategory
