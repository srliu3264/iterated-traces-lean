import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (SWAP-snk): the two unit-braiding swaps of a strand at a sink agree through the syllepsis

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (SWAP-snk) is the proposition
`Cattrace.TwoDualizableData.SXSwapSnk e` of the statement module `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, for a
sink `e : Y ⟶ I` into the unit object and a strand `A`. `sxSwapSnk e` proves it; `sx_swap_snk` is its form in an arbitrary bicategory.

## The cells

`I = unitObj B`, `U_X = 𝟙 X`, `b_{X,Y} = braid X Y`, `b_{(f,g)} = braidNat f g`, `L_A = lunit A : I ⊗ A ⟶ A`, `R_A = runit A : A ⊗ I ⟶ A`.

* `ζ_A = braidUnitZetaIso A : b_{A,I} ⊙ L_A ≅ R_A` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`) and
  `u_A = braidUnitUIso A : b_{I,A} ⊙ R_A ≅ L_A` (`Cattrace.Bicategory.Monoidal.BraidingUnit`).
* `ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`).
* The pass through `u_A`: `sxSnkPassU e : b_{Y,A} ⊙ ((U_A ⊗ e) ⊙ R_A) ≅ (e ⊗ U_A) ⊙ L_A` (the statement module) — `b_{(e, U_A)}` inverted,
  then `u_A`; only `b_{−,A}` occurs in it.
* The pass through `ζ_A`: `Cattrace.ZigzagBraided.zbSnkGen A e : b_{A,Y} ⊙ ((e ⊗ U_A) ⊙ L_A) ≅ (U_A ⊗ e) ⊙ R_A`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) — `b_{(U_A, e)}` inverted, then `ζ_A`.

## The theorems

* `sxSwapSnk e : SXSwapSnk e` — `sxSnkPassU e` equals `b_{Y,A} ◁ (zbSnkGen A e)⁻¹` followed by
  `ν_{Y,A} ▷ ((e ⊗ U_A) ⊙ L_A)`, with the associator and the unitor between them.
* `sx_swap_snk` (any bicategory): for squares `n₁ : E ⊙ b ≅ c ⊙ E′`, `n₂ : E′ ⊙ b′ ≅ c′ ⊙ E`, cancellations `ν_I : b ⊙ b′ ≅ 𝟙`,
  `ν_Y : c ⊙ c′ ≅ 𝟙`, isomorphisms `ζ : b′ ⊙ L ≅ R`, `u : b ⊙ R ≅ L`, and two hypotheses — `hν`: the modification axiom of the
  cancellations at `E`, `E ◁ ν_I = (n₁ pasted with n₂) ; ν_Y ▷ E` up to the unitors of `E`; `hU`: `b ◁ ζ ; u = ν_I ▷ L` up to the
  associator and the unitor of `L` — the pass `c ⊙ (E′ ⊙ R) ≅ E ⊙ L` through `n₁⁻¹` and `u` equals `c` whiskered onto the inverse of the
  pass `c′ ⊙ (E ⊙ L) ≅ E′ ⊙ R` (through `n₂⁻¹` and `ζ`), followed by `ν_Y ▷ (E ⊙ L)`.

**The class.** `sx_swap_snk` binds a bicategory, nothing else. `sxSwapSnk` is typed over and binds `SymmetricMonoidalBicategoryWeak`
(the class of the statement module); of its structure the proof uses the braiding, its two unit cells and the syllepsis.

**Proof.** `sx_swap_snk`: `hU` solved for `u`; `hν` solved for `E ◁ ν_I`; one use of the interchange law (`whisker_exchange`, Mathlib) of
`n₁⁻¹` with `ζ⁻¹`, after which `n₁⁻¹ ; n₁` cancels; the tactic `bicategory` between these steps. `sxSwapSnk`: `sx_swap_snk` at
`n₁ = b_{(e, U_A)}`, `n₂ = b_{(U_A, e)}`, `ν_I = ν_{I,A}`, `ν_Y = ν_{Y,A}`, `ζ = ζ_A`, `u = u_A`. Its `hν` is the modification axiom of
the syllepsis at the pair `(e, U_A)`, the field `syllepsis_naturality` of `SyllepticMonoidalBicategoryStructWeak`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`). Its `hU` is the landed `syllepsis_unit_left_weak A`
(`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`).

**Source.** No document states it; (SWAP-snk) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **The two swaps at a sink, in any bicategory.** For squares `n₁ : E ⊙ b ≅ c ⊙ E′`, `n₂ : E′ ⊙ b′ ≅ c′ ⊙ E`, cancellations
`ν_I : b ⊙ b′ ≅ 1`, `ν_Y : c ⊙ c′ ≅ 1` with the modification axiom at `E` (`hν`: `E ◁ ν_I` is the pasting of `n₁`, `n₂` followed by
`ν_Y ▷ E`), and `ζ : b′ ⊙ L ≅ R`, `u : b ⊙ R ≅ L` with `b ◁ ζ ; u = ν_I ▷ L` (`hU`): the pass `c ⊙ E′ ⊙ R ≅ E ⊙ L` through `n₁⁻¹` and `u`
is the pass through `ζ⁻¹` and `n₂`, followed by `ν_Y`. -/
theorem sx_swap_snk {C : Type u} [Bicategory.{w, v} C] {P P' Q Q' T : C} {E : P ⟶ Q} {E' : P' ⟶ Q'} {b : Q ⟶ Q'}
    {b' : Q' ⟶ Q} {c : P ⟶ P'} {c' : P' ⟶ P} {L : Q ⟶ T} {R : Q' ⟶ T}
    (n₁ : E ≫ b ≅ c ≫ E') (n₂ : E' ≫ b' ≅ c' ≫ E) (νI : b ≫ b' ≅ 𝟙 Q) (νY : c ≫ c' ≅ 𝟙 P)
    (ζ : b' ≫ L ≅ R) (u : b ≫ R ≅ L)
    (hν : E ◁ νI.hom ≫ (ρ_ E).hom ≫ (λ_ E).inv =
      ((α_ E b b').inv ≫ n₁.hom ▷ b' ≫ (α_ c E' b').hom ≫ c ◁ n₂.hom ≫ (α_ c c' E).inv) ≫ νY.hom ▷ E)
    (hU : (α_ b b' L).hom ≫ b ◁ ζ.hom ≫ u.hom = νI.hom ▷ L ≫ (λ_ L).hom) :
    (α_ c E' R).symm ≪≫ whiskerRightIso n₁.symm R ≪≫ α_ E b R ≪≫ whiskerLeftIso E u =
      whiskerLeftIso c ((α_ c' E L).symm ≪≫ whiskerRightIso n₂.symm L ≪≫ α_ E' b' L ≪≫
          whiskerLeftIso E' ζ).symm ≪⊗≫
        whiskerRightIso νY (E ≫ L) ≪⊗≫ Iso.refl (E ≫ L) := by
  have hu : u.hom = b ◁ ζ.inv ≫ (α_ b b' L).inv ≫ νI.hom ▷ L ≫ (λ_ L).hom := by
    rw [← hU, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hn : E ◁ νI.hom = (α_ E b b').inv ≫ n₁.hom ▷ b' ≫ (α_ c E' b').hom ≫ c ◁ n₂.hom ≫ (α_ c c' E).inv ≫
      νY.hom ▷ E ≫ (λ_ E).hom ≫ (ρ_ E).inv := by
    calc E ◁ νI.hom = (E ◁ νI.hom ≫ (ρ_ E).hom ≫ (λ_ E).inv) ≫ (λ_ E).hom ≫ (ρ_ E).inv := by simp
      _ = _ := by rw [hν]; simp only [Category.assoc]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ n₁.inv ▷ R ⊗≫ E ◁ u.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n₁.inv ▷ R ⊗≫ (E ≫ b) ◁ ζ.inv ⊗≫ (E ◁ νI.hom) ▷ L ⊗≫ 𝟙 _ := by
        rw [hu]
        bicategory
    _ = 𝟙 _ ⊗≫ (n₁.inv ▷ R ≫ (E ≫ b) ◁ ζ.inv) ⊗≫ n₁.hom ▷ b' ▷ L ⊗≫ (c ◁ n₂.hom) ▷ L ⊗≫ νY.hom ▷ E ▷ L ⊗≫ 𝟙 _ := by
        rw [hn]
        bicategory
    _ = 𝟙 _ ⊗≫ ((c ≫ E') ◁ ζ.inv ≫ n₁.inv ▷ (b' ≫ L)) ⊗≫ n₁.hom ▷ b' ▷ L ⊗≫ (c ◁ n₂.hom) ▷ L ⊗≫
          νY.hom ▷ E ▷ L ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c ≫ E') ◁ ζ.inv ⊗≫ (n₁.inv ≫ n₁.hom) ▷ b' ▷ L ⊗≫ (c ◁ n₂.hom) ▷ L ⊗≫ νY.hom ▷ E ▷ L ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **(SWAP-snk)**: the strand `A` past a sink `e : Y ⟶ I` through `u_A` is the strand past it through `ζ_A` (the cell
`Cattrace.ZigzagBraided.zbSnkGen A e`, inverted) followed by the syllepsis `ν_{Y,A}`: `sx_swap_snk` at the pseudonaturality squares of `b` at `(e, U_A)`,
`(U_A, e)`, with the modification axiom of `ν` at `(e, U_A)` and the landed `syllepsis_unit_left_weak A`. -/
theorem sxSwapSnk {Y : B} (e : Y ⟶ unitObj B) : SXSwapSnk (A := A) e :=
  sx_swap_snk (braidNat e (𝟙 A)) (braidNat (𝟙 A) e) (syllepsis (unitObj B) A) (syllepsis Y A)
    (braidUnitZetaIso A) (braidUnitUIso A)
    (SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality e (𝟙 A)) (syllepsis_unit_left_weak A)

end TwoDualizableData

end Cattrace
