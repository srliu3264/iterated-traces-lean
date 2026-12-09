import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairAssociahedron
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.AdjunctionTransport

/-!
# `pentVar₁` in `pentagonInvPair` letters: the bridge for the slot instance of the evaluation link

Toolkit module for `lem_three_block_openings_eval_link_post_assoc_k2b` (EVAL_LINK_PLAN.md §5e-(I'), (K2b), the (K2') cut of
2026-11-15 02:0xZ; `post_link_assoc_k2b` in EvalLinkAssocK2Cut): there the slot instance's θ₂ = `pentagonInvPair (R⊗P') P S' S` meets
`fiveStrand`'s `pentVar₁ (R⊗P') P S' S` — one pentagonator `π_{R⊗P',P,S',S}` in two forms. `pentagonInvPair` (ShadowRearrangement) is `π`
with the two counits of `a` inserted (`pentagonInvPair_hom_eq_pentagonator`); `pentVar₁` (Weak/Basic) is `π⁻¹` with the edge
`a_{X,Y,Z} ⊗ U_W` reversed by the counit of `a ⊗ U_W` (V2, `varTgtFirst`) and the edge `a_{X,Y,Z⊗W}` reversed by the unit of `a` (V3,
`varSrcLast`). The bridge reads `pentVar₁` as `pentagonInvPair⁻¹` conjugated by two units of `a`:
* `mate_counit_cancel_left`: the left-whiskered twin of `mate_counit_cancel` (EvalLinkPreCells) — for `f ⊣ g` and `θ : S ⟶ f ≫ T`, the
  unit in front of `S`, under `f ◁` the cell `g ◁ θ` and the counit closing `g ≫ f`, give `θ` back (one whisker exchange and the
  triangle identity `left_triangle_explicit`).
* `pentagonInvPair_inv_eq X Y Z W`: the inverse of `pentagonInvPair` letter by letter — the `.inv` twin of
  `pentagonInvPair_hom_eq_pentagonator` (DS), nested as `Iso.trans_inv` nests it; definitional.
* `pentVar₁_counit_eq_pentagonInvPair_inv X Y Z W`: `fiveStrand`'s block — `a•_{X,Y⊗Z,W} ◁ pentVar₁` closed by the counit
  `ε^a_{X,Y⊗Z,W}` equals the unit `η^a_{X,Y,Z⊗W}` opened at the end followed by `pentagonInvPair⁻¹ ▷ a•_{X,Y,Z⊗W}`. Coherence alone: the
  two definitions unfolded carry the same cells (`η^a_{X,Y,Z⊗W}`, `π⁻¹`, the counit of `a_{X,Y,Z} ⊗ U_W` in its three tensorator
  pieces, `ε^a_{X,Y⊗Z,W}`) in the same order.
* `pentVar₁_eq_pentagonInvPair X Y Z W`: `pentVar₁` alone — `η^a_{X,Y⊗Z,W}` in front and, under `a_{X,Y⊗Z,W} ◁`, the previous right-hand
  side (`mate_counit_cancel_left` at `a_{X,Y⊗Z,W} ⊣ a•_{X,Y⊗Z,W}`). The form that rewrites `(pentVar₁ X Y Z W).hom` inside a pasting; the
  unit it introduces meets `fiveStrand`'s counit `ε^a_{X,Y⊗Z,W}` by the triangle identity.
* `pentVar₁_hom`, `pentVar₂_hom`, `pentShiftRight_hom`: the three cells of the five-strand pentagon unfolded to hom form (the style of
  `pentVar₂Mirror_hom`, SlotUnitForms/TriangleCoherence): `π` or `π⁻¹` with the units and counits of `a` and of `U_X ⊗ a`, `a ⊗ U_W` that the
  variant constructors insert, in `⊗≫` glue — citable in (K2b)'s normalisation to `π` letters in place of `simp only` with the definitions.
Orientation note: in these bridges a pair `a ⊙ a•` is closed by a UNIT inverted (`assocUnit⁻¹`, `whiskerRightEquivUnit⁻¹`,
`whiskerLeftEquivUnit⁻¹`) and a pair `a• ⊙ a` by a counit (`assocCounit`, `whiskerRightEquivCounit`); `pentagonInvPair`'s own cells are the
two counits `ε^a_{X,Y⊗Z,W}`, `ε^a_{X,Y,Z} ⊗ U_W` inverted.
BRICKS: `pentVar₁_eq_pentagonInvPair`, `pentVar₁_counit_eq_pentagonInvPair_inv` — `pentVar₁ X Y Z W` in `pIP` letters (`pIP⁻¹` with the
units of `a_{X,Y⊗Z,W}` and `a_{X,Y,Z⊗W}`) — PentVarPentagonInvPair (MF) — for (K2b) `post_link_assoc_k2b` (MS, DS's C1);
`pentVar₁_hom` / `pentVar₂_hom` / `pentShiftRight_hom` — the five-strand cells in `π` letters — PentVarPentagonInvPair (MF) — (K2b);
`pentagonInvPair_inv_eq` — `pIP⁻¹` letter by letter — PentVarPentagonInvPair (MF) — companion of DS's brick 1;
`mate_counit_cancel_left` — mate of the mate, left-whiskered — PentVarPentagonInvPair (MF) — generic.
Binder `MonoidalBicategoryWeak` (`pentVar₁`'s); no cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory` (the toolkit's).
G3 hand MF under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section MateLeft

variable {C : Type u} [Bicategory.{w, v} C]

/-- The left-whiskered twin of `mate_counit_cancel` (EvalLinkPreCells): for `f ⊣ g` and `θ : S ⟶ f ≫ T`, the unit `η : 𝟙 ⟶ f ≫ g`
in front of `S`, then under `f ◁`: `g ◁ θ` and the counit `ε : g ≫ f ⟶ 𝟙` closing `g ≫ f`, is `θ` again (the mate of the mate along
`f ⊣ g`). Proof: one whisker exchange moves `θ` in front of `η ▷`, and the triangle identity `η ▷ f ≫ α ≫ f ◁ ε = λ ≫ ρ⁻¹`
(`left_triangle_explicit`) closes; `bicategory` for the glue. -/
theorem mate_counit_cancel_left {a b c : C} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {S : a ⟶ c} {T : b ⟶ c} (θ : S ⟶ f ≫ T) :
    𝟙 S ⊗≫ adj.unit ▷ S ⊗≫ f ◁ (g ◁ θ ⊗≫ adj.counit ▷ T ⊗≫ 𝟙 T) ⊗≫ 𝟙 (f ≫ T) = θ := by
  calc _ = 𝟙 S ⊗≫ (adj.unit ▷ S ≫ (f ≫ g) ◁ θ) ⊗≫ f ◁ (adj.counit ▷ T) ⊗≫ 𝟙 (f ≫ T) := by bicategory
    _ = 𝟙 S ⊗≫ (𝟙 a ◁ θ ≫ adj.unit ▷ (f ≫ T)) ⊗≫ f ◁ (adj.counit ▷ T) ⊗≫ 𝟙 (f ≫ T) := by rw [whisker_exchange]
    _ = 𝟙 S ⊗≫ θ ⊗≫ (adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit) ▷ T ⊗≫ 𝟙 (f ≫ T) := by bicategory
    _ = 𝟙 S ⊗≫ θ ⊗≫ ((λ_ f).hom ≫ (ρ_ f).inv) ▷ T ⊗≫ 𝟙 (f ≫ T) := by rw [adj.left_triangle_explicit]
    _ = θ := by bicategory

end MateLeft

section PentVar

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The inverse of `pentagonInvPair` letter by letter** (the `.inv` twin of `pentagonInvPair_hom_eq_pentagonator`): under
`a•_{X,Y⊗Z,W} ◁`, `π⁻¹_{X,Y,Z,W}` under `(a•_{X,Y,Z} ⊗ U_W) ◁`, the associator, then in front of `a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})`: the
tensorator `tensorRightComp`, `⊗` applied to `(ε^a_{X,Y,Z}, 𝟙 U_W)`, the unit constraint `tensorFun.mapId`, the unitor; then the
associator, the counit `ε^a_{X,Y⊗Z,W}` whiskered by `U_X ⊗ a_{Y,Z,W}`, the unitor. Nested as `Iso.trans_inv` nests it (to the left);
definitional (ShadowRearrangement, `pentagonInvPair`). -/
theorem pentagonInvPair_inv_eq (X Y Z W : B) :
    (pentagonInvPair X Y Z W).inv =
      (((assocInv X (Y ⊗ Z) W ◁
          ((((((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).inv ≫
            (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv) ≫
            (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫
            (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫
            ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫
            (λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom)) ≫
        (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).inv) ≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
        (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom := by
  simp only [pentagonInvPair]
  rfl

/-- **`fiveStrand`'s block in `pentagonInvPair` letters.** `a•_{X,Y⊗Z,W} ◁ pentVar₁ X Y Z W` closed by the counit `ε^a_{X,Y⊗Z,W}`
(the cells `fiveStrand` carries at `(X⊗Y', Y, Z', Z)`) equals the unit `η^a_{X,Y,Z⊗W}` opened behind `a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙
a_{X⊗Y,Z,W}` and then `(pentagonInvPair X Y Z W)⁻¹ ▷ a•_{X,Y,Z⊗W}`. Coherence alone: unfolded, both sides are `η^a_{X,Y,Z⊗W}`, `π⁻¹`
(`pentagonator X Y Z W` inverted), the counit of `a_{X,Y,Z} ⊗ U_W` in its three pieces (`tensorRightComp`, `⊗` applied to
`(ε^a_{X,Y,Z}, 𝟙)`, `tensorFun.mapId`), `ε^a_{X,Y⊗Z,W}`, in this order, with the associators and unitors between them
(`pentagonInvPair_inv_eq` for the inverse's letters, since `simp only [Iso.trans_inv]` does not reach `pentagonInvPair`'s inner `≪≫`). -/
theorem pentVar₁_counit_eq_pentagonInvPair_inv (X Y Z W : B) :
    assocInv X (Y ⊗ Z) W ◁ (pentVar₁ X Y Z W).hom ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) =
      𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (assocUnit X Y (Z ⊗ W)).hom ⊗≫
        (pentagonInvPair X Y Z W).inv ▷ assocInv X Y (Z ⊗ W) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by
  rw [pentagonInvPair_inv_eq]
  simp only [pentVar₁, varSrcLast, varTgtFirst, whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  bicategory

/-- **`pentVar₁` in `pentagonInvPair` letters.** `(pentVar₁ X Y Z W).hom` is: the unit `η^a_{X,Y⊗Z,W}` in front, and under
`a_{X,Y⊗Z,W} ◁`: the unit `η^a_{X,Y,Z⊗W}` opened behind `a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W}` and
`(pentagonInvPair X Y Z W)⁻¹ ▷ a•_{X,Y,Z⊗W}`; the associators and unitors between them. Proof: `mate_counit_cancel_left` at
`a_{X,Y⊗Z,W} ⊣ a•_{X,Y⊗Z,W}` (`assocAdj`) writes `pentVar₁` as the mate of its mate, whose inner block is the left-hand side of
`pentVar₁_counit_eq_pentagonInvPair_inv`. In a pasting where `pentVar₁` sits under `a•_{X,Y⊗Z,W} ◁` and is followed by the counit
`ε^a_{X,Y⊗Z,W}` (`fiveStrand`), the unit this form introduces is cancelled by the triangle identity — or
`pentVar₁_counit_eq_pentagonInvPair_inv` is used directly. -/
theorem pentVar₁_eq_pentagonInvPair (X Y Z W : B) :
    (pentVar₁ X Y Z W).hom =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        (assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        assoc X (Y ⊗ Z) W ◁
          ((assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (assocUnit X Y (Z ⊗ W)).hom ⊗≫
            (pentagonInvPair X Y Z W).inv ▷ assocInv X Y (Z ⊗ W) ⊗≫
            𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by
  have h := mate_counit_cancel_left (assocAdj X (Y ⊗ Z) W) (pentVar₁ X Y Z W).hom
  rw [assocAdj_unit, assocAdj_counit] at h
  refine h.symm.trans ?_
  -- the inner block, re-elaborated so that `rw` with the previous lemma matches its coherence instances
  calc _ = 𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        (assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        assoc X (Y ⊗ Z) W ◁
          (assocInv X (Y ⊗ Z) W ◁ (pentVar₁ X Y Z W).hom ⊗≫
            (assocCounit X (Y ⊗ Z) W).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
            𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by bicategory
    _ = _ := by rw [pentVar₁_counit_eq_pentagonInvPair_inv]; bicategory

end PentVar

section Unfolding

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentVar₁` unfolded** (hom form, in the style of `pentVar₂Mirror_hom`): the unit `η^a_{X,Y,Z⊗W}` opened behind the source
`(a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W}`, then under `− ▷ a•_{X,Y,Z⊗W}`: `π⁻¹_{X,Y,Z,W}` under `(a•_{X,Y,Z} ⊗ U_W) ◁` and the counit of
`a_{X,Y,Z} ⊗ U_W` (`whiskerRightEquivCounit (assocCounit X Y Z) W`) in front of `a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})`. Definitional
(`varSrcLast`, `varTgtFirst`); the glue is `bicategory`. -/
theorem pentVar₁_hom (X Y Z W : B) :
    (pentVar₁ X Y Z W).hom =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (assocUnit X Y (Z ⊗ W)).hom ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).inv) ▷ assocInv X Y (Z ⊗ W) ⊗≫
        ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ▷
          assocInv X Y (Z ⊗ W) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by
  simp only [pentVar₁, varSrcLast, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  bicategory

/-- **`pentVar₂` unfolded** (hom form): under `− ▷ (U_X ⊗ a•_{Y,Z,W})`, the counit `ε^a_{X⊗Y,Z,W}` inverted in front of `a_{X,Y,Z⊗W}`
and `π⁻¹_{X,Y,Z,W}` under `a•_{X⊗Y,Z,W} ◁`; then the unit of `U_X ⊗ a_{Y,Z,W}` (`whiskerLeftEquivUnit X (assocUnit Y Z W)`) inverted
behind `a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}`. Definitional (`varTgtLast`, `varSrcFirst`); the glue is `bicategory`. -/
theorem pentVar₂_hom (X Y Z W : B) :
    (pentVar₂ X Y Z W).hom =
      𝟙 (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        ((assocCounit (X ⊗ Y) Z W).inv ▷ assoc X Y (Z ⊗ W)) ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
        (assocInv (X ⊗ Y) Z W ◁ (pentagonator X Y Z W).inv) ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗≫
        (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
          (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ⊗≫
        𝟙 (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) := by
  simp only [pentVar₂, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc]
  bicategory

/-- **`pentShiftRight` unfolded** (hom form): the unit `η^a_{X⊗Y,Z,W}` in front, and under `a_{X⊗Y,Z,W} ◁`: the unit of
`U_X ⊗ a_{Y,Z,W}` behind `a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}`, then under `− ▷ (U_X ⊗ a•_{Y,Z,W})`: `π_{X,Y,Z,W}` under
`a•_{X⊗Y,Z,W} ◁` and the counit `ε^a_{X⊗Y,Z,W}` in front of `a_{X,Y,Z⊗W}` (`pentVar₂` inverted, ShadowThreeBlockRebracket).
Definitional; the glue is `bicategory`. -/
theorem pentShiftRight_hom (X Y Z W : B) :
    (pentShiftRight X Y Z W).hom =
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗≫
        (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗≫
        assoc (X ⊗ Y) Z W ◁
          ((assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
            (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocInv (X ⊗ Y) Z W ◁ (pentagonator X Y Z W).hom) ▷ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ (((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ▷ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) := by
  simp only [pentShiftRight, pentVar₂, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  bicategory

end Unfolding

end Cattrace.MonoidalBicategory
