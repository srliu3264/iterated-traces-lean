import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# `pentagonInvPair` and the pentagonator: the bridge (for the associahedron in `pentagonInvPair` letters)

Toolkit module for `lem_three_block_openings_eval_link_post_assoc_k2` (EVAL_LINK_PLAN.md §5e-(I'), (K2), Design decisions 01:2xZ): the
letter-free remainder of (K2) is one instance of the class axiom `associahedron` (Weak/Basic.lean), whose faces are pentagonators `π`,
while the cells of the evaluation link are `pentagonInvPair`s (`pIP`: `π` with the two counits of `a` inserted, ShadowRearrangement).
* `pentagonInvPair_hom_eq_pentagonator`: the decomposition `pentagonInvPair`'s definition carries, as an equation of 2-cells — the unitor, the
  counit `ε^a_{X,Y⊗Z,W}` (`assocCounit`), the associator, and under `a•_{X,Y⊗Z,W}`: the unitor, the unit constraint `ι` of `⊗`
  (`tensorFun.mapId`), `⊗` applied to `(ε^a_{X,Y,Z}⁻¹, 𝟙)`, the tensorator `tensorRightComp`, the associator, and `π_{X,Y,Z,W}` under
  `a•_{X,Y,Z} ⊗ U_W`. It is the bridge through which every `pIP` of a pasting is read as a `π` with explicit counit cells.
* `pentagonator_eq_pentagonInvPair`: the bridge read backwards and freed of its whiskers by the units of `a` — `(pentagonator X Y Z W).hom`
  as the unit insertion, the counit cells inverted, `(pentagonInvPair X Y Z W).hom`, the unit cancellation; the form `rw` substitutes.
* `pentagonInvPair_associahedron X Y Z W V`: the axiom `associahedron X Y Z W V` in `pIP` letters — its five pentagonators replaced through
  `pentagonator_eq_pentagonInvPair`, `tensorLeftIso₃₂`/`tensorRightIso₃₂` unfolded, the two `a`-naturality faces folded to `assocNatFirst`
  and `k16Gen` (`pentSrc₄`'s face); the statement is Lean's own print of the rewritten axiom (faces `f1 … f5 = g1 … g4` in its docstring).
Binder `MonoidalBicategoryWeak` (`pentagonInvPair`'s); no cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory` (the toolkit's).
G3 hand DS under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The bridge `pentagonInvPair` ↔ `pentagonator`.** `(pentagonInvPair X Y Z W).hom` is, letter by letter of its definition: the
unitor `λ⁻¹`, the counit `(ε^a_{X,Y⊗Z,W})⁻¹` whiskered by `U_X ⊗ a_{Y,Z,W}`, the associator, and under `a•_{X,Y⊗Z,W}`: the unitor `λ⁻¹`,
the unit constraint `ι⁻¹ = (tensorFun.mapId (X⊗(Y⊗Z), W))⁻¹`, `⊗` applied to `((ε^a_{X,Y,Z})⁻¹, 𝟙 U_W)`, the inverse tensorator
`tensorRightComp (a•_{X,Y,Z}) (a_{X,Y,Z}) W`, the associator, and the pentagonator `π_{X,Y,Z,W}` under `a•_{X,Y,Z} ⊗ U_W` — every
whiskering by the 1-cell `a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})` (`pentSrc`'s tail). Definitional (ShadowRearrangement, `pentagonInvPair`). -/
theorem pentagonInvPair_hom_eq_pentagonator (X Y Z W : B) :
    (pentagonInvPair X Y Z W).hom =
      (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫
        (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
        assocInv X (Y ⊗ Z) W ◁
          ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫
            ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) := by
  simp only [pentagonInvPair, Iso.trans_hom, Iso.symm_hom]
  rfl

/-- The unit pair `𝟙 ≅ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W)`: `assocUnit X Y Z` under `− ⊗ U_W` (with
`tensorFun.mapId`, `tensorRightComp`) and `assocUnit X (Y⊗Z) W` between the two. Private: the conjugating iso of `pentagonator_eq_pentagonInvPair`. -/
private def unitPair (X Y Z W : B) :
    𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ≅ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) :=
  ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (assocUnit X Y Z) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).symm ≪⊗≫
    whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 W) (whiskerRightIso (assocUnit X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W)) ≪⊗≫
    Iso.refl _

/-- **The pentagonator in `pentagonInvPair` letters** (brick 1 read backwards, with the units of `a` to free `π`): `(pentagonator X Y Z W).hom`
is the unit insertion `𝟙 ⟶ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W)` in front (`assocUnit X Y Z` under `− ⊗ U_W` with
`tensorFun.mapId`/`tensorRightComp`, then `assocUnit X (Y⊗Z) W`), then under `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}`: the two counit cells of
`pentagonInvPair_hom_eq_pentagonator` inverted (`tensorRightComp`, `assocCounit X Y Z` under `− ⊗ U_W`, `tensorFun.mapId`, then
`assocCounit X (Y⊗Z) W`) followed by `(pentagonInvPair X Y Z W).hom`, then the same unit insertion cancelled behind. Every `⊗≫` is
hom-category glue. The form in which `rw` replaces the five pentagonators of the associahedron axiom (`pentagonInvPair_associahedron`). -/
theorem pentagonator_eq_pentagonInvPair (X Y Z W : B) :
    (pentagonator X Y Z W).hom =
      (𝟙 _ ⊗≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).inv ▷ pentSrc X Y Z W ⊗≫
        (tensorFun B).map₂ ((assocUnit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ pentSrc X Y Z W ⊗≫
        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).inv ▷ pentSrc X Y Z W ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentSrc X Y Z W)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
          (assocInv X (Y ⊗ Z) W ◁ ((tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
           assocInv X (Y ⊗ Z) W ◁ ((tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
           assocInv X (Y ⊗ Z) W ◁ (((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
           (assocCounit X (Y ⊗ Z) W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫
           (pentagonInvPair X Y Z W).hom) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentTgt X Y Z W)) ⊗≫
        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).hom ▷ pentTgt X Y Z W ⊗≫
        (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ▷ pentTgt X Y Z W ⊗≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).hom ▷ pentTgt X Y Z W ⊗≫ 𝟙 _ :
        pentSrc X Y Z W ⟶ pentTgt X Y Z W) := by
  have hmap : (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W) : ((assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ⟶ (𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W)) ≫
      (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : (𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W) ⟶ ((assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (Iso.hom_inv_id _) (Category.comp_id _)
  have hmap' : (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W) : ((assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ⟶ (𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
      (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : (𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W) ⟶ ((assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) = 𝟙 _ := by
    rw [← comp_whiskerRight, hmap, id_whiskerRight]
  -- brick 1 read backwards: `π` under `a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W)` is the counit cells inverted, then `pentagonInvPair`
  have hw : assocInv X (Y ⊗ Z) W ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) =
      assocInv X (Y ⊗ Z) W ◁ ((α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom) ≫
          (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (assocCounit X (Y ⊗ Z) W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (pentagonInvPair X Y Z W).hom := by
    rw [pentagonInvPair_hom_eq_pentagonator]
    simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp]
    congr 1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, reassoc_of% hmap']
  have hx := (whisker_exchange (unitPair X Y Z W).hom (pentagonator X Y Z W).hom).symm
  symm
  calc _ = (𝟙 _ ⊗≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).inv ▷ pentSrc X Y Z W ⊗≫
        (tensorFun B).map₂ ((assocUnit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ pentSrc X Y Z W ⊗≫
        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).inv ▷ pentSrc X Y Z W ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentSrc X Y Z W)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
          (assocInv X (Y ⊗ Z) W ◁ ((α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom) ≫
          (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (assocCounit X (Y ⊗ Z) W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (pentagonInvPair X Y Z W).hom) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentTgt X Y Z W)) ⊗≫
        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).hom ▷ pentTgt X Y Z W ⊗≫
        (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ▷ pentTgt X Y Z W ⊗≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).hom ▷ pentTgt X Y Z W ⊗≫ 𝟙 _ :
        pentSrc X Y Z W ⟶ pentTgt X Y Z W) := by bicategory
    _ = (𝟙 _ ⊗≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).inv ▷ pentSrc X Y Z W ⊗≫
        (tensorFun B).map₂ ((assocUnit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ pentSrc X Y Z W ⊗≫
        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).inv ▷ pentSrc X Y Z W ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentSrc X Y Z W)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
          (assocInv X (Y ⊗ Z) W ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentTgt X Y Z W)) ⊗≫
        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).hom ▷ pentTgt X Y Z W ⊗≫
        (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ▷ pentTgt X Y Z W ⊗≫
        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).hom ▷ pentTgt X Y Z W ⊗≫ 𝟙 _ :
        pentSrc X Y Z W ⟶ pentTgt X Y Z W) := by rw [← hw]
    _ = (λ_ (pentSrc X Y Z W)).inv ≫ (unitPair X Y Z W).hom ▷ pentSrc X Y Z W ≫ (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ◁ (pentagonator X Y Z W).hom ≫
        (unitPair X Y Z W).inv ▷ pentTgt X Y Z W ≫ (λ_ (pentTgt X Y Z W)).hom := by
        simp only [unitPair, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
          Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
        bicategory
    _ = _ := by
        rw [reassoc_of% hx]
        simp only [hom_inv_whiskerRight_assoc]
        bicategory

/-- **The associahedron axiom read in `pentagonInvPair` letters** (`pentagonInvPair_associahedron`): the class axiom
`MonoidalBicategoryWeak.associahedron X Y Z W V` (Weak/Basic) with its five pentagonators replaced through `pentagonator_eq_pentagonInvPair`,
the whiskering cells `tensorLeftIso₃₂`/`tensorRightIso₃₂` unfolded (`tensorLeftComp₃`, `tensorLeftComp`, `tensorRightComp₃`, `tensorRightComp`
and `⊗` applied to the pair) and the two `a`-naturality faces folded to their named cells. Faces, in the order of the axiom (the labels
MF/MS use): LEFT = `f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5` with
* `f1` = `assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)` (the naturality of `a` at `(U_X, a_{Y,Z,W}, U_V)`), whiskered;
* `f2` = `U_X ⊗ π_{Y,Z,W,V}` in `pentagonInvPair` letters: `tensorLeftComp₃`, `⊗` applied to `(𝟙 U_X, pentagonator_eq_pentagonInvPair Y Z W V)`
  (so `pentagonInvPair Y Z W V` with its unit insertion in front and cancellation behind), `tensorLeftComp⁻¹` (the 4-merge/split);
* `f3` = `π_{X,Y⊗Z,W,V}` = `pentagonInvPair X (Y ⊗ Z) W V` with its units/counits, whiskered by `(a_{X,Y,Z} ⊗ U_W) ⊗ U_V` and `U_X ⊗ a_{Y,Z,W⊗V}`;
* `f4` = `(assocNatFirst (assoc X Y Z) W V).hom` (the naturality of `a` at `(a_{X,Y,Z}, U_W, U_V)` with `tensorIdRight`), whiskered;
* `f5` = `π_{X,Y,Z,W⊗V}` = `pentagonInvPair X Y Z (W ⊗ V)` with its units/counits, under `a_{(X⊗Y)⊗Z,W,V}`;
RIGHT = `g1 ≫ g2 ≫ g3 ≫ g4` with
* `g1` = `π_{X,Y,Z,W} ⊗ U_V` in `pentagonInvPair` letters: `tensorRightComp₃`, `⊗` applied to `(pentagonator_eq_pentagonInvPair X Y Z W, 𝟙 U_V)`,
  `tensorRightComp⁻¹`;
* `g2` = `π_{X,Y,Z⊗W,V}` = `pentagonInvPair X Y (Z ⊗ W) V` with its units/counits, under `a_{X⊗Y,Z,W} ⊗ U_V`, over `U_X ⊗ (U_Y ⊗ a_{Z,W,V})`;
* `g3` = `(k16Gen X Y (assoc Z W V)).hom` (the inverse naturality of `a` at `(U_X, U_Y, a_{Z,W,V})` with `tensorIdLeft`: `pentSrc₄`'s face), whiskered;
* `g4` = `π_{X⊗Y,Z,W,V}` = `pentagonInvPair (X ⊗ Y) Z W V` with its units/counits, over `a_{X,Y,Z⊗(W⊗V)}`.
The statement is the axiom's, rewritten (`rw`/`simp only`) — true by construction; `⊗≫` is the hom-category glue of the axiom. -/
theorem pentagonInvPair_associahedron (X Y Z W V : B) :
    𝟙
          (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫
            (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
              ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫
                assoc X (Y ⊗ Z ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ 𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
            (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
              (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ 𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
          ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
              (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
                assoc X ((Y ⊗ Z) ⊗ W) V ◁
                  ((tensorLeftComp₃ X (assoc Y Z W ⊗ₘ 𝟙 V) (assoc Y (Z ⊗ W) V) (𝟙 Y ⊗ₘ assoc Z W V)).hom ≫
                    (tensorFun B).map₂
                        (𝟙 (𝟙 X) ×ₘ
                          𝟙 (pentSrc Y Z W V) ⊗≫
                            ((tensorFun B).mapId ((Y ⊗ Z) ⊗ W, V)).inv ▷ pentSrc Y Z W V ⊗≫
                              (tensorFun B).map₂ ((assocUnit Y Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷ pentSrc Y Z W V ⊗≫
                                (tensorRightComp (assoc Y Z W) (assocInv Y Z W) V).inv ▷ pentSrc Y Z W V ⊗≫
                                  (assoc Y Z W ⊗ₘ 𝟙 V) ◁
                                      (assocUnit Y (Z ⊗ W) V).hom ▷ ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ pentSrc Y Z W V) ⊗≫
                                    ((assoc Y Z W ⊗ₘ 𝟙 V) ≫ assoc Y (Z ⊗ W) V) ◁
                                        (assocInv Y (Z ⊗ W) V ◁
                                            (tensorRightComp (assocInv Y Z W) (assoc Y Z W) V).hom ▷
                                              (assoc Y (Z ⊗ W) V ≫ (𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
                                          assocInv Y (Z ⊗ W) V ◁
                                              (tensorFun B).map₂ ((assocCounit Y Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷
                                                (assoc Y (Z ⊗ W) V ≫ (𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
                                            assocInv Y (Z ⊗ W) V ◁
                                                ((tensorFun B).mapId (Y ⊗ Z ⊗ W, V)).hom ▷
                                                  (assoc Y (Z ⊗ W) V ≫ (𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
                                              (assocCounit Y (Z ⊗ W) V).hom ▷ (𝟙 Y ⊗ₘ assoc Z W V) ⊗≫
                                                (pentagonInvPair Y Z W V).hom) ⊗≫
                                      (assoc Y Z W ⊗ₘ 𝟙 V) ◁
                                          (assocUnit Y (Z ⊗ W) V).inv ▷ ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ pentTgt Y Z W V) ⊗≫
                                        (tensorRightComp (assoc Y Z W) (assocInv Y Z W) V).hom ▷ pentTgt Y Z W V ⊗≫
                                          (tensorFun B).map₂ ((assocUnit Y Z W).inv ×ₘ 𝟙 (𝟙 V)) ▷ pentTgt Y Z W V ⊗≫
                                            ((tensorFun B).mapId ((Y ⊗ Z) ⊗ W, V)).hom ▷ pentTgt Y Z W V ⊗≫
                                              𝟙 (pentTgt Y Z W V)) ≫
                      (tensorLeftComp X (assoc (Y ⊗ Z) W V) (assoc Y Z (W ⊗ V))).inv) ⊗≫
            ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
                (𝟙 (pentSrc X (Y ⊗ Z) W V) ⊗≫
                    ((tensorFun B).mapId ((X ⊗ Y ⊗ Z) ⊗ W, V)).inv ▷ pentSrc X (Y ⊗ Z) W V ⊗≫
                      (tensorFun B).map₂ ((assocUnit X (Y ⊗ Z) W).hom ×ₘ 𝟙 (𝟙 V)) ▷ pentSrc X (Y ⊗ Z) W V ⊗≫
                        (tensorRightComp (assoc X (Y ⊗ Z) W) (assocInv X (Y ⊗ Z) W) V).inv ▷ pentSrc X (Y ⊗ Z) W V ⊗≫
                          (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
                              (assocUnit X ((Y ⊗ Z) ⊗ W) V).hom ▷
                                ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ pentSrc X (Y ⊗ Z) W V) ⊗≫
                            ((assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V) ◁
                                (assocInv X ((Y ⊗ Z) ⊗ W) V ◁
                                    (tensorRightComp (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) V).hom ▷
                                      (assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ⊗≫
                                  assocInv X ((Y ⊗ Z) ⊗ W) V ◁
                                      (tensorFun B).map₂ ((assocCounit X (Y ⊗ Z) W).hom ×ₘ 𝟙 (𝟙 V)) ▷
                                        (assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ⊗≫
                                    assocInv X ((Y ⊗ Z) ⊗ W) V ◁
                                        ((tensorFun B).mapId (X ⊗ (Y ⊗ Z) ⊗ W, V)).hom ▷
                                          (assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ⊗≫
                                      (assocCounit X ((Y ⊗ Z) ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ⊗≫
                                        (pentagonInvPair X (Y ⊗ Z) W V).hom) ⊗≫
                              (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
                                  (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ▷
                                    ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ pentTgt X (Y ⊗ Z) W V) ⊗≫
                                (tensorRightComp (assoc X (Y ⊗ Z) W) (assocInv X (Y ⊗ Z) W) V).hom ▷
                                    pentTgt X (Y ⊗ Z) W V ⊗≫
                                  (tensorFun B).map₂ ((assocUnit X (Y ⊗ Z) W).inv ×ₘ 𝟙 (𝟙 V)) ▷ pentTgt X (Y ⊗ Z) W V ⊗≫
                                    ((tensorFun B).mapId ((X ⊗ Y ⊗ Z) ⊗ W, V)).hom ▷ pentTgt X (Y ⊗ Z) W V ⊗≫
                                      𝟙 (pentTgt X (Y ⊗ Z) W V)) ▷
                  (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)) ⊗≫
              (assocNatFirst (assoc X Y Z) W V).hom ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
                assoc ((X ⊗ Y) ⊗ Z) W V ◁
                  (𝟙 (pentSrc X Y Z (W ⊗ V)) ⊗≫
                    ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W ⊗ V)).inv ▷ pentSrc X Y Z (W ⊗ V) ⊗≫
                      (tensorFun B).map₂ ((assocUnit X Y Z).hom ×ₘ 𝟙 (𝟙 (W ⊗ V))) ▷ pentSrc X Y Z (W ⊗ V) ⊗≫
                        (tensorRightComp (assoc X Y Z) (assocInv X Y Z) (W ⊗ V)).inv ▷ pentSrc X Y Z (W ⊗ V) ⊗≫
                          (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁
                              (assocUnit X (Y ⊗ Z) (W ⊗ V)).hom ▷
                                ((assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ pentSrc X Y Z (W ⊗ V)) ⊗≫
                            ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ assoc X (Y ⊗ Z) (W ⊗ V)) ◁
                                (assocInv X (Y ⊗ Z) (W ⊗ V) ◁
                                    (tensorRightComp (assocInv X Y Z) (assoc X Y Z) (W ⊗ V)).hom ▷
                                      (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
                                  assocInv X (Y ⊗ Z) (W ⊗ V) ◁
                                      (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 (W ⊗ V))) ▷
                                        (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
                                    assocInv X (Y ⊗ Z) (W ⊗ V) ◁
                                        ((tensorFun B).mapId (X ⊗ Y ⊗ Z, W ⊗ V)).hom ▷
                                          (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
                                      (assocCounit X (Y ⊗ Z) (W ⊗ V)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)) ⊗≫
                                        (pentagonInvPair X Y Z (W ⊗ V)).hom) ⊗≫
                              (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁
                                  (assocUnit X (Y ⊗ Z) (W ⊗ V)).inv ▷
                                    ((assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ pentTgt X Y Z (W ⊗ V)) ⊗≫
                                (tensorRightComp (assoc X Y Z) (assocInv X Y Z) (W ⊗ V)).hom ▷ pentTgt X Y Z (W ⊗ V) ⊗≫
                                  (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 (W ⊗ V))) ▷ pentTgt X Y Z (W ⊗ V) ⊗≫
                                    ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W ⊗ V)).hom ▷ pentTgt X Y Z (W ⊗ V) ⊗≫
                                      𝟙 (pentTgt X Y Z (W ⊗ V))) =
      𝟙
          (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫
            (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
              ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫
                assoc X (Y ⊗ Z ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ 𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
        ((tensorRightComp₃ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom ≫
              (tensorFun B).map₂
                  (𝟙 (pentSrc X Y Z W) ⊗≫
                      ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).inv ▷ pentSrc X Y Z W ⊗≫
                        (tensorFun B).map₂ ((assocUnit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷ pentSrc X Y Z W ⊗≫
                          (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).inv ▷ pentSrc X Y Z W ⊗≫
                            (assoc X Y Z ⊗ₘ 𝟙 W) ◁
                                (assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentSrc X Y Z W) ⊗≫
                              ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
                                  (assocInv X (Y ⊗ Z) W ◁
                                      (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).hom ▷
                                        (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
                                    assocInv X (Y ⊗ Z) W ◁
                                        (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) ▷
                                          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
                                      assocInv X (Y ⊗ Z) W ◁
                                          ((tensorFun B).mapId (X ⊗ Y ⊗ Z, W)).hom ▷
                                            (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
                                        (assocCounit X (Y ⊗ Z) W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫
                                          (pentagonInvPair X Y Z W).hom) ⊗≫
                                (assoc X Y Z ⊗ₘ 𝟙 W) ◁
                                    (assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ pentTgt X Y Z W) ⊗≫
                                  (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).hom ▷ pentTgt X Y Z W ⊗≫
                                    (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ▷ pentTgt X Y Z W ⊗≫
                                      ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).hom ▷ pentTgt X Y Z W ⊗≫
                                        𝟙 (pentTgt X Y Z W) ×ₘ
                    𝟙 (𝟙 V)) ≫
                (tensorRightComp (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W)) V).inv) ▷
            (assoc X (Y ⊗ Z ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ 𝟙 Y ⊗ₘ assoc Z W V)) ⊗≫
          (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
              (𝟙 (pentSrc X Y (Z ⊗ W) V) ⊗≫
                  ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z ⊗ W, V)).inv ▷ pentSrc X Y (Z ⊗ W) V ⊗≫
                    (tensorFun B).map₂ ((assocUnit X Y (Z ⊗ W)).hom ×ₘ 𝟙 (𝟙 V)) ▷ pentSrc X Y (Z ⊗ W) V ⊗≫
                      (tensorRightComp (assoc X Y (Z ⊗ W)) (assocInv X Y (Z ⊗ W)) V).inv ▷ pentSrc X Y (Z ⊗ W) V ⊗≫
                        (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ◁
                            (assocUnit X (Y ⊗ Z ⊗ W) V).hom ▷ ((assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ pentSrc X Y (Z ⊗ W) V) ⊗≫
                          ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ Z ⊗ W) V) ◁
                              (assocInv X (Y ⊗ Z ⊗ W) V ◁
                                  (tensorRightComp (assocInv X Y (Z ⊗ W)) (assoc X Y (Z ⊗ W)) V).hom ▷
                                    (assoc X (Y ⊗ Z ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V)) ⊗≫
                                assocInv X (Y ⊗ Z ⊗ W) V ◁
                                    (tensorFun B).map₂ ((assocCounit X Y (Z ⊗ W)).hom ×ₘ 𝟙 (𝟙 V)) ▷
                                      (assoc X (Y ⊗ Z ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V)) ⊗≫
                                  assocInv X (Y ⊗ Z ⊗ W) V ◁
                                      ((tensorFun B).mapId (X ⊗ Y ⊗ Z ⊗ W, V)).hom ▷
                                        (assoc X (Y ⊗ Z ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V)) ⊗≫
                                    (assocCounit X (Y ⊗ Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ⊗≫
                                      (pentagonInvPair X Y (Z ⊗ W) V).hom) ⊗≫
                            (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ◁
                                (assocUnit X (Y ⊗ Z ⊗ W) V).inv ▷
                                  ((assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ pentTgt X Y (Z ⊗ W) V) ⊗≫
                              (tensorRightComp (assoc X Y (Z ⊗ W)) (assocInv X Y (Z ⊗ W)) V).hom ▷
                                  pentTgt X Y (Z ⊗ W) V ⊗≫
                                (tensorFun B).map₂ ((assocUnit X Y (Z ⊗ W)).inv ×ₘ 𝟙 (𝟙 V)) ▷ pentTgt X Y (Z ⊗ W) V ⊗≫
                                  ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z ⊗ W, V)).hom ▷ pentTgt X Y (Z ⊗ W) V ⊗≫
                                    𝟙 (pentTgt X Y (Z ⊗ W) V)) ▷
                (𝟙 X ⊗ₘ 𝟙 Y ⊗ₘ assoc Z W V) ⊗≫
            (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ (k16Gen X Y (assoc Z W V)).hom ⊗≫
              (𝟙 (pentSrc (X ⊗ Y) Z W V) ⊗≫
                    ((tensorFun B).mapId (((X ⊗ Y) ⊗ Z) ⊗ W, V)).inv ▷ pentSrc (X ⊗ Y) Z W V ⊗≫
                      (tensorFun B).map₂ ((assocUnit (X ⊗ Y) Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷ pentSrc (X ⊗ Y) Z W V ⊗≫
                        (tensorRightComp (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) V).inv ▷ pentSrc (X ⊗ Y) Z W V ⊗≫
                          (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
                              (assocUnit (X ⊗ Y) (Z ⊗ W) V).hom ▷
                                ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ pentSrc (X ⊗ Y) Z W V) ⊗≫
                            ((assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ assoc (X ⊗ Y) (Z ⊗ W) V) ◁
                                (assocInv (X ⊗ Y) (Z ⊗ W) V ◁
                                    (tensorRightComp (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) V).hom ▷
                                      (assoc (X ⊗ Y) (Z ⊗ W) V ≫ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V)) ⊗≫
                                  assocInv (X ⊗ Y) (Z ⊗ W) V ◁
                                      (tensorFun B).map₂ ((assocCounit (X ⊗ Y) Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷
                                        (assoc (X ⊗ Y) (Z ⊗ W) V ≫ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V)) ⊗≫
                                    assocInv (X ⊗ Y) (Z ⊗ W) V ◁
                                        ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z ⊗ W, V)).hom ▷
                                          (assoc (X ⊗ Y) (Z ⊗ W) V ≫ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V)) ⊗≫
                                      (assocCounit (X ⊗ Y) (Z ⊗ W) V).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ⊗≫
                                        (pentagonInvPair (X ⊗ Y) Z W V).hom) ⊗≫
                              (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
                                  (assocUnit (X ⊗ Y) (Z ⊗ W) V).inv ▷
                                    ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ pentTgt (X ⊗ Y) Z W V) ⊗≫
                                (tensorRightComp (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) V).hom ▷
                                    pentTgt (X ⊗ Y) Z W V ⊗≫
                                  (tensorFun B).map₂ ((assocUnit (X ⊗ Y) Z W).inv ×ₘ 𝟙 (𝟙 V)) ▷ pentTgt (X ⊗ Y) Z W V ⊗≫
                                    ((tensorFun B).mapId (((X ⊗ Y) ⊗ Z) ⊗ W, V)).hom ▷ pentTgt (X ⊗ Y) Z W V ⊗≫
                                      𝟙 (pentTgt (X ⊗ Y) Z W V)) ▷
                  assoc X Y (Z ⊗ W ⊗ V) ⊗≫
                𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ W ⊗ V)) := by
  have h := MonoidalBicategoryWeak.associahedron X Y Z W V
  have hF : (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom =
      (assocNatFirst (assoc X Y Z) W V).hom := rfl
  have hK : (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) =
      (k16Gen X Y (assoc Z W V)).hom := rfl
  rw [hF, hK] at h
  simp only [tensorLeftIso₃₂, tensorRightIso₃₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    pentagonator_eq_pentagonInvPair] at h
  exact h

end Cattrace.MonoidalBicategory
