import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairAssociahedron
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands

/-!
# `pentagonInvPair ⊗ U_V`: the K₅ bridge cell carried through the slot `(−) ⊗ U_V`

Toolkit brick for `lem_three_block_openings_eval_link_post_assoc_k2b` ((C3-Mid) `mid3_normal`, hand LB, step (D)): `closePhi ⊗ U_V`, i.e.
`(tensorRight V).map₂ (pentagonInvPair X Y Z W).hom = ⊗.map₂ (pIP.hom ×ₘ 𝟙 U_V)`, in the letters of MS's common normal form `coreNormal`:
the two counit insertions `INS1 = (whiskerRightEquivCounit (assocCounit X (Y⊗Z) W) V)⁻¹` (the cell `a•_{X,Y⊗Z,W} ⊙ a_{X,Y⊗Z,W}` under
`− ⊗ U_V`) and `INS2 = (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V)⁻¹` (the cell `(a•_{X,Y,Z} ⊗ U_W) ⊙
(a_{X,Y,Z} ⊗ U_W)` under `− ⊗ U_V`, nested), then `g1 = (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom` (the pentagonator under `− ⊗ U_V`,
its three source letters merged by `tensorRightComp₃` and its two target letters split by `tensorRightComp`), then the merge of the four
target letters `a•_{X,Y⊗Z,W}, a•_{X,Y,Z} ⊗ U_W, a_{X⊗Y,Z,W}, a_{X,Y,Z⊗W}` into `L ⊗ U_V` (`tensorRightComp₃` of the last three under
`a•_{X,Y⊗Z,W} ⊗ U_V`, then `tensorRightComp`); `⊗≫` is the hom-category glue. It is brick 1 (`pentagonInvPair_hom_eq_pentagonator`, the
definition of `pentagonInvPair` letter by letter) pushed through the pseudofunctor `tensorRight V` (`tensorRight_map₂_whiskerLeft_weak`,
`tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_associator`, `Pseudofunctor.map₂_left_unitor`, `tensorRight_mapComp_eq`,
`tensorRight_mapId`): every `λ⁻¹`/`mapId⁻¹` factor of brick 1 becomes a `whiskerRightEquivCounit` letter, every tensorator pair cancels.
Binder `MonoidalBicategoryWeak` (that of `pentagonInvPair`). The plug for LB, `closePhi_tensorRight_hom` (namespace
`Cattrace.BraidedMonoidalBicategory`, the binder of `closePhi`): `botAssemblyCore`'s `⊗.map₂ ((closePhi X X' Y Y').hom ×ₘ 𝟙 U_V)` followed by
its split `(tensorRightComp (a•_{X',X⊗Y',Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{X'⊗X,Y',Y}) a_{X',X,Y'⊗Y} V)⁻¹`, in the same letters, the merge being
`tensorRightComp₃` of the three letters of `closePhi`'s `φ` whiskered by `a_{X',X,Y'⊗Y} ⊗ U_V` (`coreNormal`'s merge letter); `@[reassoc]`,
so that `closePhi_tensorRight_hom_assoc` rewrites inside a right-associated chain. G3 hand DS under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section LeftUnitor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The slot form of `⊗.map₂ ((λ_ f)⁻¹, 𝟙)` in `(−) ⊗ U_V`: `Pseudofunctor.map₂_left_unitor` of `tensorRight V` inverted and read in the
letters `tensorFun.mapId`, `tensorRightComp` (`tensorRight_mapId`, `tensorRight_mapComp_eq`) — the companion of `tensorRight_map₂_associator`
and `tensorRight_map₂_whiskerLeft_weak`/`_whiskerRight_weak` for the unitor factors of a pasting carried through the slot. -/
theorem tensorRight_map₂_leftUnitor_inv {A A' : B} (f : A ⟶ A') (V : B) :
    (tensorFun B).map₂ ((λ_ f).inv ×ₘ 𝟙 (𝟙 V)) =
      (λ_ (f ⊗ₘ 𝟙 V)).inv ≫ ((tensorFun B).mapId (A, V)).inv ▷ (f ⊗ₘ 𝟙 V) ≫ (tensorRightComp (𝟙 A) f V).hom := by
  have h : (tensorRight V).map₂ (λ_ f).inv =
      (λ_ ((tensorRight V).map f)).inv ≫ ((tensorRight V).mapId A).inv ▷ (tensorRight V).map f ≫
        ((tensorRight V).mapComp (𝟙 A) f).inv := by
    rw [← cancel_mono ((tensorRight V).map₂ (λ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_left_unitor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
  rw [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_inv] at h
  exact h

end LeftUnitor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentagonInvPair X Y Z W` under `− ⊗ U_V`** (module docstring): `⊗.map₂ ((pentagonInvPair X Y Z W).hom ×ₘ 𝟙 U_V)` is the counit
insertion `INS1 = (whiskerRightEquivCounit (assocCounit X (Y⊗Z) W) V)⁻¹` on the letter `(U_X ⊗ a_{Y,Z,W}) ⊗ U_V`, under `a•_{X,Y⊗Z,W} ⊗ U_V`
the nested insertion `INS2 = (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V)⁻¹` on `(a_{X,Y⊗Z,W} ⊗ U_V) ⊙
((U_X ⊗ a_{Y,Z,W}) ⊗ U_V)`, under the two inverse letters `g1 = (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom`, then the merge of the four
target letters into `(a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}) ⊗ U_V` (`tensorRightComp₃` under `a•_{X,Y⊗Z,W} ⊗ U_V`,
then `tensorRightComp`). -/
theorem pentagonInvPair_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentagonInvPair X Y Z W).hom ×ₘ 𝟙 (𝟙 V)) =
      (𝟙 _ ⊗≫
        (whiskerRightEquivCounit (assocCounit X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
          ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷
            ((assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V))) ⊗≫
        ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁
          (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
          (tensorRightComp₃ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W)) V).hom ⊗≫
        (tensorRightComp (assocInv X (Y ⊗ Z) W) ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V ⟶
          (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗ₘ 𝟙 V) := by
  rw [pentagonInvPair_hom_eq_pentagonator]
  have hsplit : (tensorFun B).map₂ (((λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (assocCounit X (Y ⊗ Z) W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ assocInv X (Y ⊗ Z) W ◁ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)) ×ₘ 𝟙 (𝟙 V) : ((𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ×ₘ 𝟙 V) =
      (tensorFun B).map₂ ((λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ×ₘ 𝟙 (𝟙 V) : ((𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V ⟶ (𝟙 (X ⊗ ((Y ⊗ Z) ⊗ W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ (((assocCounit X (Y ⊗ Z) W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 (𝟙 V) : (𝟙 (X ⊗ ((Y ⊗ Z) ⊗ W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V ⟶ ((assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ×ₘ 𝟙 (𝟙 V) : ((assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((assocInv X (Y ⊗ Z) W ◁ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)) ×ₘ 𝟙 (𝟙 V) : (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ×ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ×ₘ 𝟙 V) := by
    have h : (tensorRight V).map₂ ((λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (assocCounit X (Y ⊗ Z) W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ assocInv X (Y ⊗ Z) W ◁ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)) =
        (tensorRight V).map₂ ((λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv) ≫ (tensorRight V).map₂ ((assocCounit X (Y ⊗ Z) W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRight V).map₂ ((α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom) ≫ (tensorRight V).map₂ (assocInv X (Y ⊗ Z) W ◁ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)) := by
      simp only [PrelaxFunctor.map₂_comp]
    exact h
  have hsplit2 : (tensorFun B).map₂ (((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) ×ₘ 𝟙 (𝟙 V) : ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ×ₘ 𝟙 V) =
      (tensorFun B).map₂ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ×ₘ 𝟙 (𝟙 V) : ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 (𝟙 V) : (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ (((tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 (𝟙 V) : ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ (((assocInv X Y Z ≫ assoc X Y Z) ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ (((tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 (𝟙 V) : (((assocInv X Y Z ≫ assoc X Y Z) ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ (((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V) ≫
        (tensorFun B).map₂ ((α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ×ₘ 𝟙 (𝟙 V) : (((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ (((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) ×ₘ 𝟙 (𝟙 V) : ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ×ₘ 𝟙 V) := by
    have h : (tensorRight V).map₂ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) =
        (tensorRight V).map₂ ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv) ≫ (tensorRight V).map₂ (((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫ (tensorRight V).map₂ ((tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫ (tensorRight V).map₂ ((tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫ (tensorRight V).map₂ ((α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom) ≫ (tensorRight V).map₂ ((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) := by
      simp only [PrelaxFunctor.map₂_comp]
    exact h
  have hW : (tensorFun B).map₂ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ×ₘ 𝟙 (𝟙 V) : (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ×ₘ 𝟙 V) =
      (tensorFun B).map₂ (((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ×ₘ 𝟙 (𝟙 V) : (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ×ₘ 𝟙 V ⟶ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ 𝟙 W) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W) ×ₘ 𝟙 (𝟙 V) : (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ 𝟙 W) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ≫ assoc X Y Z) ⊗ₘ 𝟙 W) ×ₘ 𝟙 V) ≫
        (tensorFun B).map₂ ((tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv ×ₘ 𝟙 (𝟙 V) : ((assocInv X Y Z ≫ assoc X Y Z) ⊗ₘ 𝟙 W) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ×ₘ 𝟙 V) := by
    have h : (tensorRight V).map₂ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv) = (tensorRight V).map₂ (((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv) ≫ (tensorRight V).map₂ ((tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ 𝟙 W ⟶ (assocInv X Y Z ≫ assoc X Y Z) ×ₘ 𝟙 W)) ≫ (tensorRight V).map₂ ((tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv) := by
      simp only [whiskerRightEquivCounit, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
        PrelaxFunctor.map₂_comp, Category.assoc]
    exact h
  have hINS2 : (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv =
      ((tensorFun B).mapId ((X ⊗ (Y ⊗ Z)) ⊗ W, V)).inv ≫ (tensorFun B).map₂ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ×ₘ 𝟙 (𝟙 V) : (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ×ₘ 𝟙 V ⟶ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ×ₘ 𝟙 V) ≫
        (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) V).inv := by
    simp only [whiskerRightEquivCounit, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  have ex : 𝟙 (((X ⊗ (Y ⊗ Z)) ⊗ W) ⊗ V) ◁ (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom ≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗ₘ 𝟙 V) =
      (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ ((assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)) ≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom :=
    whisker_exchange _ _
  calc _ = (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗ₘ 𝟙 V)) ⊗≫
        ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) V).hom ≫ (tensorFun B).map₂ ((pentagonator X Y Z W).hom ×ₘ 𝟙 (𝟙 V))) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫
        (tensorRightComp (assocInv X (Y ⊗ Z) W) ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗ₘ 𝟙 V) := by
        rw [hsplit, tensorRight_map₂_whiskerLeft_weak, hsplit2, tensorRight_map₂_leftUnitor_inv,
          tensorRight_map₂_leftUnitor_inv, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_whiskerRight_weak,
          tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator,
          tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak, hINS2, hW]
        simp only [whiskerRightEquivCounit, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
          Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, Iso.symm_hom, bicategoricalComp,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, whiskerRightIso_hom, id_whiskerRight,
          Category.id_comp, Category.comp_id, Category.assoc, prod_id]
        simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
        bicategory
    _ = _ := by
        simp only [tensorRightIso₃₂, tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
          Iso.prod_hom, Iso.refl_hom, Iso.symm_hom]
        symm
        calc _ = (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ ((assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)) ≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom) ⊗≫
        ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) V).hom ≫ (tensorFun B).map₂ ((pentagonator X Y Z W).hom ×ₘ 𝟙 (𝟙 V))) ⊗≫
        ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ ((tensorRightComp (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W)) V).inv ≫ (tensorRightComp (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W)) V).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫
        (tensorRightComp (assocInv X (Y ⊗ Z) W) ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗ₘ 𝟙 V) := by bicategory
          _ = (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ ((assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)) ≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom) ⊗≫
        ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) V).hom ≫ (tensorFun B).map₂ ((pentagonator X Y Z W).hom ×ₘ 𝟙 (𝟙 V))) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫
        (tensorRightComp (assocInv X (Y ⊗ Z) W) ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗ₘ 𝟙 V) := by rw [Iso.inv_hom_id, whiskerLeft_id]; bicategory
          _ = (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ (𝟙 (((X ⊗ (Y ⊗ Z)) ⊗ W) ⊗ V) ◁ (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom ≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗ₘ 𝟙 V)) ⊗≫
        ((assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) V).hom ≫ (tensorFun B).map₂ ((pentagonator X Y Z W).hom ×ₘ 𝟙 (𝟙 V))) ⊗≫
        (assocInv X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫
        (tensorRightComp (assocInv X (Y ⊗ Z) W) ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) V).hom ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V ⟶ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗ₘ 𝟙 V) := by rw [← ex]
          _ = _ := by bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **`closePhi ⊗ U_V` with its split, in `coreNormal`'s letters** (module docstring): `⊗.map₂ ((closePhi X X' Y Y').hom ×ₘ 𝟙 U_V) ≫
(tensorRightComp φ a_{X',X,Y'⊗Y} V)⁻¹` is `INS1` on `(U_{X'} ⊗ a_{X,Y',Y}) ⊗ U_V`, `INS2` under `a•_{X',X⊗Y',Y} ⊗ U_V`, `g1 =
(tensorRightIso₃₂ (pentagonator X' X Y' Y) V).hom` under the two inverse letters, then the merge `(tensorRightComp₃ φ V).hom` of the three
letters of `φ = a•_{X',X⊗Y',Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{X'⊗X,Y',Y}` whiskered by `a_{X',X,Y'⊗Y} ⊗ U_V` (`pentagonInvPair_tensorRight_hom`
with `closePhi = pentagonInvPair X' X Y' Y` re-bracketed, `tensorRight_map₂_associator_inv` for the bracket). -/
@[reassoc]
theorem closePhi_tensorRight_hom (X X' Y Y' V : B) :
    (tensorFun B).map₂ ((closePhi X X' Y Y').hom ×ₘ 𝟙 (𝟙 V)) ≫
      (tensorRightComp (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y)) V).inv =
    (𝟙 _ ⊗≫
      (whiskerRightEquivCounit (assocCounit X' (X ⊗ Y') Y) V).inv ▷ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 V) ⊗≫
      (assocInv X' (X ⊗ Y') Y ⊗ₘ 𝟙 V) ◁
        ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X' X Y') Y) V).inv ▷
          ((assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 V))) ⊗≫
      ((assocInv X' (X ⊗ Y') Y ⊗ₘ 𝟙 V) ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V)) ◁
        (tensorRightIso₃₂ (pentagonator X' X Y' Y) V).hom ⊗≫
      (tensorRightComp₃ (assocInv X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y) V).hom ▷
        (assoc X' X (Y' ⊗ Y) ⊗ₘ 𝟙 V) ⊗≫ 𝟙 _ :
      (𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 V ⟶
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 V) ≫ (assoc X' X (Y' ⊗ Y) ⊗ₘ 𝟙 V)) := by
  have hcp : (closePhi X X' Y Y').hom = (pentagonInvPair X' X Y' Y).hom ≫ assocInv X' (X ⊗ Y') Y ◁ (α_ (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv ≫ (α_ (assocInv X' (X ⊗ Y') Y) ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv := by
    simp only [closePhi, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
    bicategory
  have hsplit : (tensorFun B).map₂ (((pentagonInvPair X' X Y' Y).hom ≫ assocInv X' (X ⊗ Y') Y ◁ (α_ (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv ≫ (α_ (assocInv X' (X ⊗ Y') Y) ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv) ×ₘ 𝟙 (𝟙 V) : ((𝟙 X' ⊗ₘ assoc X Y' Y)) ×ₘ 𝟙 V ⟶ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assoc X' X (Y' ⊗ Y)) ×ₘ 𝟙 V) =
      (tensorFun B).map₂ ((pentagonInvPair X' X Y' Y).hom ×ₘ 𝟙 (𝟙 V) : ((𝟙 X' ⊗ₘ assoc X Y' Y)) ×ₘ 𝟙 V ⟶ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y ≫ assoc X' X (Y' ⊗ Y)) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((assocInv X' (X ⊗ Y') Y ◁ (α_ (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv) ×ₘ 𝟙 (𝟙 V) : (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y ≫ assoc X' X (Y' ⊗ Y)) ×ₘ 𝟙 V ⟶ (assocInv X' (X ⊗ Y') Y ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assoc X' X (Y' ⊗ Y)) ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((α_ (assocInv X' (X ⊗ Y') Y) ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv ×ₘ 𝟙 (𝟙 V) : (assocInv X' (X ⊗ Y') Y ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assoc X' X (Y' ⊗ Y)) ×ₘ 𝟙 V ⟶ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assoc X' X (Y' ⊗ Y)) ×ₘ 𝟙 V) := by
    have h : (tensorRight V).map₂ ((pentagonInvPair X' X Y' Y).hom ≫ assocInv X' (X ⊗ Y') Y ◁ (α_ (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv ≫ (α_ (assocInv X' (X ⊗ Y') Y) ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv) = (tensorRight V).map₂ ((pentagonInvPair X' X Y' Y).hom) ≫ (tensorRight V).map₂ (assocInv X' (X ⊗ Y') Y ◁ (α_ (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv) ≫ (tensorRight V).map₂ ((α_ (assocInv X' (X ⊗ Y') Y) ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assoc X' X (Y' ⊗ Y))).inv) := by
      simp only [PrelaxFunctor.map₂_comp]
    exact h
  rw [hcp, hsplit, pentagonInvPair_tensorRight_hom, tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv,
    tensorRight_map₂_associator_inv]
  simp only [tensorRightIso₃₂, tensorRightComp₃, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerLeftIso_hom, Iso.symm_hom, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    whiskerRightIso_hom, id_whiskerRight, comp_whiskerLeft, Category.id_comp, Category.comp_id, Category.assoc]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Cattrace.BraidedMonoidalBicategory
