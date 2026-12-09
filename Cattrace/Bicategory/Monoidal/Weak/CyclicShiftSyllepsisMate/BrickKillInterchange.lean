import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchangeR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchangeR2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# BRK-N: a kill through a far move (equalities of isomorphisms)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's DESIGN57.md §7.6.R2 (II.3), §7.6.P0 "FN"). Generic in
four opaque strands. A kill pair `PQ · QP` separated by a crossing `CD` of two disjoint strands: the far move (`braidInterchange`, the interchanger of two
commuting braidings) may carry `CD` before or after the pair, and the kill `ν_{P,Q}` then gives the same 2-cell to `CD` alone. Two orientations:

* `braid_kill_through_interchange_left_eq P Q C D`: the kill pair in the LEFT tensor factor, on `(P ⊗ Q) ⊗ (C ⊗ D)`:
  `(b_{P,Q} ⊗ U) ⊙ (U ⊗ b_{C,D}) ⊙ (b_{Q,P} ⊗ U) ⟶ U_{P⊗Q} ⊗ b_{C,D}`; LEFT: `(braidInterchange Q C P D)⁻¹` on the last two letters, then
  `whiskerRightEquivCounit (syllepsis P Q) (C ⊗ D)`; RIGHT: `braidInterchange P C Q D` on the first two letters, then
  `whiskerRightEquivCounit (syllepsis P Q) (D ⊗ C)`.
* `braid_kill_through_interchange_right_eq P Q C D`: the kill pair in the RIGHT factor, on `(C ⊗ D) ⊗ (P ⊗ Q)`:
  `(U ⊗ b_{P,Q}) ⊙ (b_{C,D} ⊗ U) ⊙ (U ⊗ b_{Q,P}) ⟶ b_{C,D} ⊗ U_{P⊗Q}`; LEFT: `(braidInterchange C P D Q)⁻¹` on the first two letters, then
  `whiskerLeftEquivCounit (D ⊗ C) (syllepsis P Q)`; RIGHT: `braidInterchange C Q D P` on the last two letters, then
  `whiskerLeftEquivCounit (C ⊗ D) (syllepsis P Q)`.

Proof route (words): `braidInterchange X Y Z W` is the tensorator `(tensorFun B).mapComp` inverted, `⊗` applied to the unitors `(ρ_ b, λ_ b)` and
`((λ_ b)⁻¹, (ρ_ b)⁻¹)` in the product bicategory, the tensorator again; `whiskerRightEquivCounit ε W` is `tensorRightComp` (= `mapComp`), `⊗` applied to
`(ε, 𝟙)`, `mapId`. Both sides are therefore `⊗` applied to 2-cells of `B × B` between the tensorators: the naturality of `mapComp` in its two arguments
(`Pseudofunctor.mapComp_naturality_left/right`), `map₂` of composites (`PrelaxFunctor.map₂_comp`), and the interchange law of `B × B` componentwise
(`Prod` of 2-cells: `(ν ▷ b) ≫ (𝟙 ◁ λ)` against `(𝟙 ◁ ρ) ≫ (ν ▷ b)` in the two factors). Stated as equalities of ISOMORPHISMS (lead/CS 14:0xZ): `.hom` is FN (kill through the far move), `.inv` is FN-U (the far move through the
un-kill, read with `ν⁻¹`). No braided axiom, no hexagon; binder
`[SyllepticMonoidalBicategoryStructWeak B]` (the weakest holding `ν`; `braidInterchange` needs only `BraidedMonoidalBicategoryStructWeak`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **BRK-N (kill pair in the left factor).** On `(b_{P,Q} ⊗ U_{C⊗D}) ⊙ (U_{Q⊗P} ⊗ b_{C,D}) ⊙ (b_{Q,P} ⊗ U_{D⊗C})`: the far move carrying `b_{C,D}` past
`b_{Q,P}` then the kill `ν_{P,Q} ⊗ U_{C⊗D}` equals the far move carrying `b_{C,D}` past `b_{P,Q}` then the kill `ν_{P,Q} ⊗ U_{D⊗C}`. -/
theorem braid_kill_through_interchange_left_eq (P Q C D : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (braid P Q ⊗ₘ 𝟙 (C ⊗ D)) (braidInterchange Q C P D).symm ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (syllepsis P Q) (C ⊗ D)) (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ≪⊗≫
        Iso.refl _ : (braid P Q ⊗ₘ 𝟙 (C ⊗ D)) ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid C D) ≫ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ≅ 𝟙 (P ⊗ Q) ⊗ₘ braid C D) =
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (braidInterchange P C Q D) (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ≪⊗≫
        whiskerLeftIso (𝟙 (P ⊗ Q) ⊗ₘ braid C D) (whiskerRightEquivCounit (syllepsis P Q) (D ⊗ C)) ≪⊗≫
        Iso.refl _ : (braid P Q ⊗ₘ 𝟙 (C ⊗ D)) ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid C D) ≫ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ≅ 𝟙 (P ⊗ Q) ⊗ₘ braid C D) := by
  ext
  have hA := congrArg Iso.hom (blockInterchange_comp (braid P Q) (braid Q P) (braid C D))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hA
  have hN := blockInterchange_natural_left (syllepsis P Q).hom (braid C D)
  have hU := whiskerLeft_mapId_eq_blockInterchange_id (X := P ⊗ Q) (braid C D)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    braidInterchange_eq_blockInterchange_symm, Iso.symm_inv, whiskerRightEquivCounit, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ ((blockInterchange (braid P Q) (braid C D)).inv ≫ (blockInterchange (braid P Q) (braid C D)).hom) ▷
            (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ⊗≫
          (braid P Q ⊗ₘ 𝟙 (C ⊗ D)) ◁ (blockInterchange (braid Q P) (braid C D)).hom ⊗≫
          (tensorRightComp (braid P Q) (braid Q P) (C ⊗ D)).hom ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫
          (tensorFun B).map₂ ((syllepsis P Q).hom ×ₘ 𝟙 (𝟙 (C ⊗ D))) ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫
          ((tensorFun B).mapId (P ⊗ Q, C ⊗ D)).hom ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (blockInterchange (braid P Q) (braid C D)).inv ▷ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ⊗≫
          (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ ((tensorRightComp (braid P Q) (braid Q P) (D ⊗ C)).hom ≫
            (tensorRightComp (braid P Q) (braid Q P) (D ⊗ C)).inv) ⊗≫
          (blockInterchange (braid P Q) (braid C D)).hom ▷ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ⊗≫
          (braid P Q ⊗ₘ 𝟙 (C ⊗ D)) ◁ (blockInterchange (braid Q P) (braid C D)).hom ⊗≫
          (tensorRightComp (braid P Q) (braid Q P) (C ⊗ D)).hom ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫
          (tensorFun B).map₂ ((syllepsis P Q).hom ×ₘ 𝟙 (𝟙 (C ⊗ D))) ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫
          ((tensorFun B).mapId (P ⊗ Q, C ⊗ D)).hom ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (blockInterchange (braid P Q) (braid C D)).inv ▷ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ⊗≫
          (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ (tensorRightComp (braid P Q) (braid Q P) (D ⊗ C)).hom ⊗≫
          (blockInterchange (braid P Q ≫ braid Q P) (braid C D)).hom ⊗≫
          (tensorFun B).map₂ ((syllepsis P Q).hom ×ₘ 𝟙 (𝟙 (C ⊗ D))) ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫
          ((tensorFun B).mapId (P ⊗ Q, C ⊗ D)).hom ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫ 𝟙 _ := by
        rw [hA]; bicategory
    _ = 𝟙 _ ⊗≫ (blockInterchange (braid P Q) (braid C D)).inv ▷ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ⊗≫
          (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ (tensorRightComp (braid P Q) (braid Q P) (D ⊗ C)).hom ⊗≫
          ((𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ (tensorFun B).map₂ ((syllepsis P Q).hom ×ₘ 𝟙 (𝟙 (D ⊗ C))) ≫
            (blockInterchange (𝟙 (P ⊗ Q)) (braid C D)).hom) ⊗≫
          ((tensorFun B).mapId (P ⊗ Q, C ⊗ D)).hom ▷ (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ⊗≫ 𝟙 _ := by
        rw [hN]; bicategory
    _ = 𝟙 _ ⊗≫ (blockInterchange (braid P Q) (braid C D)).inv ▷ (braid Q P ⊗ₘ 𝟙 (D ⊗ C)) ⊗≫
          (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ (tensorRightComp (braid P Q) (braid Q P) (D ⊗ C)).hom ⊗≫
          (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ (tensorFun B).map₂ ((syllepsis P Q).hom ×ₘ 𝟙 (𝟙 (D ⊗ C))) ⊗≫
          (𝟙 (P ⊗ Q) ⊗ₘ braid C D) ◁ ((tensorFun B).mapId (P ⊗ Q, D ⊗ C)).hom ⊗≫ 𝟙 _ := by
        rw [hU]; bicategory
    _ = _ := by bicategory

/-- **BRK-N (kill pair in the right factor).** On `(U_{C⊗D} ⊗ b_{P,Q}) ⊙ (b_{C,D} ⊗ U_{Q⊗P}) ⊙ (U_{D⊗C} ⊗ b_{Q,P})`: the far move carrying `b_{C,D}` past
`b_{P,Q}` then the kill `U_{D⊗C} ⊗ ν_{P,Q}` equals the far move carrying `b_{C,D}` past `b_{Q,P}` then the kill `U_{C⊗D} ⊗ ν_{P,Q}`. -/
theorem braid_kill_through_interchange_right_eq (P Q C D : B) :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (braidInterchange C P D Q).symm (𝟙 (D ⊗ C) ⊗ₘ braid Q P) ≪⊗≫
        whiskerLeftIso (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) (whiskerLeftEquivCounit (D ⊗ C) (syllepsis P Q)) ≪⊗≫
        Iso.refl _ : (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ≫ (braid C D ⊗ₘ 𝟙 (Q ⊗ P)) ≫ (𝟙 (D ⊗ C) ⊗ₘ braid Q P) ≅ braid C D ⊗ₘ 𝟙 (P ⊗ Q)) =
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 (C ⊗ D) ⊗ₘ braid P Q) (braidInterchange C Q D P) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit (C ⊗ D) (syllepsis P Q)) (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ≪⊗≫
        Iso.refl _ : (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ≫ (braid C D ⊗ₘ 𝟙 (Q ⊗ P)) ≫ (𝟙 (D ⊗ C) ⊗ₘ braid Q P) ≅ braid C D ⊗ₘ 𝟙 (P ⊗ Q)) := by
  ext
  have hA := blockInterchange_comp_right (braid C D) (braid P Q) (braid Q P)
  have hN := blockInterchange_natural_right (braid C D) (syllepsis P Q).hom
  have hU := whiskerRight_mapId_eq_blockInterchange_unit (braid C D) (P ⊗ Q)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    braidInterchange_eq_blockInterchange_symm, Iso.symm_inv, whiskerLeftEquivCounit, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ◁
            ((blockInterchange (braid C D) (braid Q P)).inv ≫ (blockInterchange (braid C D) (braid Q P)).hom) ⊗≫
          (blockInterchange (braid C D) (braid P Q)).hom ▷ (𝟙 (D ⊗ C) ⊗ₘ braid Q P) ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ (tensorLeftComp (D ⊗ C) (braid P Q) (braid Q P)).hom ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (D ⊗ C)) ×ₘ (syllepsis P Q).hom) ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ ((tensorFun B).mapId (D ⊗ C, P ⊗ Q)).hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ◁ (blockInterchange (braid C D) (braid Q P)).inv ⊗≫
          ((tensorLeftComp (C ⊗ D) (braid P Q) (braid Q P)).hom ≫
            (tensorLeftComp (C ⊗ D) (braid P Q) (braid Q P)).inv) ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ⊗≫
          (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ◁ (blockInterchange (braid C D) (braid Q P)).hom ⊗≫
          (blockInterchange (braid C D) (braid P Q)).hom ▷ (𝟙 (D ⊗ C) ⊗ₘ braid Q P) ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ (tensorLeftComp (D ⊗ C) (braid P Q) (braid Q P)).hom ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (D ⊗ C)) ×ₘ (syllepsis P Q).hom) ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ ((tensorFun B).mapId (D ⊗ C, P ⊗ Q)).hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ◁ (blockInterchange (braid C D) (braid Q P)).inv ⊗≫
          (tensorLeftComp (C ⊗ D) (braid P Q) (braid Q P)).hom ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ⊗≫
          (blockInterchange (braid C D) (braid P Q ≫ braid Q P)).hom ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (D ⊗ C)) ×ₘ (syllepsis P Q).hom) ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ ((tensorFun B).mapId (D ⊗ C, P ⊗ Q)).hom ⊗≫ 𝟙 _ := by
        rw [hA]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ◁ (blockInterchange (braid C D) (braid Q P)).inv ⊗≫
          (tensorLeftComp (C ⊗ D) (braid P Q) (braid Q P)).hom ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 (C ⊗ D)) ×ₘ (syllepsis P Q).hom) ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ≫
            (blockInterchange (braid C D) (𝟙 (P ⊗ Q))).hom) ⊗≫
          (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ◁ ((tensorFun B).mapId (D ⊗ C, P ⊗ Q)).hom ⊗≫ 𝟙 _ := by
        rw [hN]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (C ⊗ D) ⊗ₘ braid P Q) ◁ (blockInterchange (braid C D) (braid Q P)).inv ⊗≫
          (tensorLeftComp (C ⊗ D) (braid P Q) (braid Q P)).hom ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 (C ⊗ D)) ×ₘ (syllepsis P Q).hom) ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ⊗≫
          ((tensorFun B).mapId (C ⊗ D, P ⊗ Q)).hom ▷ (braid C D ⊗ₘ 𝟙 (P ⊗ Q)) ⊗≫ 𝟙 _ := by
        rw [hU]; bicategory
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
