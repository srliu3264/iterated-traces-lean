import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftAssoc
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.AdjunctionTransport

/-!
# The evaluator shift along `a•_{X',M,W}` (Shift 1), derived from Shift 3

rightB's `evalGen_assocInv_evaluator` (bricks (e), Shift 1): `evalGen (a• ⊙ u) g` in letters — the window of `(M, W)` opened under
`U_{X'} ⊗ (−)`, the counit `(a• ⊗ U_A) ⊙ (a ⊗ U_A) ≅ U` inserted, the pentagonator, `k16Gen X' M` at `U_W ⊗ g` and at `R_W`, the unit
`a ⊙ a• ≅ U` removed; then `evalGen u g` under `a• ⊗ U_A` and the merge. It is Shift 3 (`evalGen_assoc_evaluator`, EvalGenShiftAssoc) at the
evaluator `a• ⊙ u` read backwards: `evalGen (a ⊙ a• ⊙ u) g` is `evalGen u g` moved along the unit `a ⊙ a• ≅ U` (`evalGen_natural_evaluator`),
and `evalGen (a• ⊙ u) g` is recovered from `(a ⊗ U_A) ◁ evalGen (a• ⊙ u) g` by the counit (`whiskerRightEquivCounit`), the letters of Shift 3
cancelling against their inverses; the merges close by the triangle identity of `a• ⊣ a` (`tensorIdCompRight_counit_unit`).
Binder `MonoidalBicategoryWeak`. G2 hand et, 2026-11-15.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Pseudofunctor

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- `map₂_associator` solved for the two inverse compositors on the right (`mapComp_inv_whiskerRight_comp_mapComp_inv` read the other way). -/
@[reassoc]
theorem whiskerLeft_mapComp_inv_comp_mapComp_inv {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv =
      (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫ F.map₂ (α_ f g h).hom := by
  rw [mapComp_inv_whiskerRight_comp_mapComp_inv_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]

/-- `map₂_left_unitor` solved for the unit constraint whiskered on the right. -/
@[reassoc]
theorem mapId_whiskerRight_comp_leftUnitor {a b : C} (k : a ⟶ b) :
    (F.mapId a).hom ▷ F.map k ≫ (λ_ (F.map k)).hom = (F.mapComp (𝟙 a) k).inv ≫ F.map₂ (λ_ k).hom := by
  rw [F.map₂_left_unitor, Iso.inv_hom_id_assoc]

end Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable (X' M W : B) {T A : B} (u : (X' ⊗ M) ⊗ W ⟶ T) (g : A ⟶ unitObj B)

/-- `⊗` on the pairs `(U, e)`, `(U, e⁻¹)`: the two cancel. -/
@[reassoc]
theorem tensor_map₂_id_hom_inv (X : B) {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.hom : (𝟙 X ×ₘ s) ⟶ (𝟙 X ×ₘ t)) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.inv : (𝟙 X ×ₘ t) ⟶ (𝟙 X ×ₘ s)) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have h : (𝟙 (𝟙 X) ×ₘ e.hom : (𝟙 X ×ₘ s) ⟶ (𝟙 X ×ₘ t)) ≫ (𝟙 (𝟙 X) ×ₘ e.inv : (𝟙 X ×ₘ t) ⟶ (𝟙 X ×ₘ s)) = 𝟙 _ :=
    Prod.ext (by simp) (by simp)
  rw [h, PrelaxFunctor.map₂_id]

/-- The merges of Shift 3 at the evaluator `a• ⊙ u`, read back through the unit `a ⊙ a• ≅ U` and the counit `(a• ⊗ U) ⊙ (a ⊗ U) ≅ U`:
the merge of Shift 1 (the triangle identity of `a• ⊣ a` on the first strand, the unitors of `g` on the second). -/
theorem tensorIdCompRight_counit_unit :
    (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g (assoc X' M W) (assocInv X' M W ≫ u)).hom ≫
        (tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g)) ≫
      (tensorIdCompRight g (assocInv X' M W) u).hom =
    (α_ _ _ _).inv ≫ (whiskerRightEquivCounit (assocCounit X' M W) A).hom ▷ ((assocInv X' M W ≫ u) ⊗ₘ g) ≫ (λ_ _).hom := by
  -- the triangle identity of `a ⊣ a•`, whiskered by `u`
  have t := (assocAdj X' M W).right_triangle_explicit
  rw [assocAdj_unit, assocAdj_counit] at t
  have tE : (assocCounit X' M W).hom ▷ assocInv X' M W =
      (α_ _ _ _).hom ≫ assocInv X' M W ◁ (assocUnit X' M W).inv ≫ (ρ_ (assocInv X' M W)).hom ≫ (λ_ (assocInv X' M W)).inv := by
    rw [← t]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  have tri : (α_ (assocInv X' M W) (assoc X' M W) (assocInv X' M W ≫ u)).hom ≫
      assocInv X' M W ◁ ((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) =
      (assocCounit X' M W).hom ▷ (assocInv X' M W ≫ u) ≫ (λ_ (assocInv X' M W ≫ u)).hom := by
    rw [show (assocCounit X' M W).hom ▷ (assocInv X' M W ≫ u) =
        (α_ _ _ _).inv ≫ ((assocCounit X' M W).hom ▷ assocInv X' M W) ▷ u ≫ (α_ _ _ _).hom by bicategory, tE]
    bicategory
  simp only [tensorIdCompRight, whiskerRightEquivCounit, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  erw [Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc,
    whiskerLeft_mapComp_inv_comp_mapComp_inv_assoc, mapId_whiskerRight_comp_leftUnitor,
    Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc, Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc]
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp]
  rw [cancel_epi, cancel_epi]
  erw [cancel_epi]
  congr 1
  refine Prod.ext ?_ ?_
  · show (α_ (assocInv X' M W) (assoc X' M W) (assocInv X' M W ≫ u)).hom ≫ assocInv X' M W ◁ 𝟙 (assoc X' M W ≫ assocInv X' M W ≫ u) ≫
        assocInv X' M W ◁ ((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ≫ 𝟙 (assocInv X' M W ≫ u) =
      𝟙 (assocInv X' M W ≫ assoc X' M W) ▷ (assocInv X' M W ≫ u) ≫ (assocCounit X' M W).hom ▷ (assocInv X' M W ≫ u) ≫
        (λ_ (assocInv X' M W ≫ u)).hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    exact tri
  · show (α_ (𝟙 A) (𝟙 A) g).hom ≫ 𝟙 A ◁ (λ_ g).hom ≫ 𝟙 A ◁ 𝟙 g ≫ (λ_ g).hom =
      (λ_ (𝟙 A)).hom ▷ g ≫ 𝟙 (𝟙 A) ▷ g ≫ (λ_ g).hom
    bicategory

/-- **Shift 1** — the evaluator `a•_{X',M,W} ⊙ u`, `u : (X' ⊗ M) ⊗ W ⟶ T` (the pair `(X', M ⊗ W)` becomes `(X' ⊗ M, W)`).
The window of the pair `(X', M ⊗ W)` at `g`, followed by `a•`, is `a• ⊗ U_A` followed by the window of `(X' ⊗ M, W)`:
inside `U_{X'} ⊗ (−)` the slot block of `(M, W)` opens to its window (`evalWindow M W g`, through `tensorLeftComp`/`tensorLeftComp₃`);
`a_{X',M⊗W,A} ⊙ (U_{X'} ⊗ a_{M,W,A}) = (a•_{X',M,W} ⊗ U_A) ⊙ a_{X'⊗M,W,A} ⊙ a_{X',M,W⊗A}` (the pentagonator after the counit of `a•_{X',M,W} ⊗ U_A`);
`a_{X',M,W⊗A}` and `a_{X',M,W⊗I}` pass the two slot letters by `k16Gen X' M (U_W ⊗ g)`, `k16Gen X' M (R_W)`; `a_{X',M,W} ⊙ a•_{X',M,W}`
cancels (`assocUnit`). Then `evalGen u g` under `a• ⊗ U_A`, and the merge `tensorIdCompRight g a• u`.
Proof: unfold `evalGen` on both sides; `k16Gen X' (M ⊗ W) g` against `k16Gen (X' ⊗ M) W g` under the pentagon (`assocNat` of the pentagonator,
i.e. `pentagonator_naturality` at `(𝟙, 𝟙, 𝟙, g)` + `tensorIdLeft` bookkeeping), `rightTwoUnitor X' (M ⊗ W)` against `rightTwoUnitor (X' ⊗ M) W`
and `rightTwoUnitor M W` (the 2-unitor axiom relating `ρ` at a triple — `unit_XYZI`/the `ρ`–`π` axiom), `runitNat (a• ⊙ u) = runitNat a• ; runitNat u`
(`UnitNatComp`), `unitBlockMerge (a• ⊙ u) g` (`UnitBlockMergeComp`), and `runitNat a•` is `rightTwoUnitor`'s naturality at `a•`. -/
theorem evalGen_assocInv_evaluator {X' M W T A : B} (u : (X' ⊗ M) ⊗ W ⟶ T) (g : A ⟶ unitObj B) :
    evalGen (assocInv X' M W ≫ u) g =
      𝟙 _ ⊗≫
      assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
          (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u)) ⊗≫
      (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷
        (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ assoc M W A) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫
          assocInv X' M W ≫ u) ⊗≫
      (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' M W A).hom ▷
        ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫
      (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁
        ((k16Gen X' M (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u))) ⊗≫
      (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁
        ((k16Gen X' M (runit W)).hom ▷ (assocInv X' M W ≫ u)))) ⊗≫
      (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((𝟙 (X' ⊗ M) ⊗ₘ runit W) ◁
        ((assocUnit X' M W).inv ▷ u)))) ⊗≫
      (assocInv X' M W ⊗ₘ 𝟙 A) ◁ evalGen u g ⊗≫
      (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
  have hS3 := evalGen_assoc_evaluator (X := X') (Y := M) (Z := W) (assocInv X' M W ≫ u) g
  have hN := evalGen_natural_evaluator (X' := X' ⊗ M) (X := W) (u := assoc X' M W ≫ (assocInv X' M W ≫ u)) (u' := u)
    ((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) g
  have hT := tensorIdCompRight_counit_unit X' M W u g
  have hLW : ((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ≫ ((tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).inv) ≫
              (tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).inv) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [tensor_map₂_id_hom_inv_assoc, Iso.hom_inv_id]
  symm
  calc _ = 𝟙 _ ⊗≫
          (𝟙 ((X' ⊗ (M ⊗ W)) ⊗ A) ◁ (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u))) ≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (((𝟙 X' ⊗ₘ assoc M W A) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W))) ≫ (assocInv X' M W ≫ u)))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' M W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((k16Gen X' M (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u))) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((k16Gen X' M (runit W)).hom ▷ (assocInv X' M W ≫ u)))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((𝟙 (X' ⊗ M) ⊗ₘ runit W) ◁ ((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom))) ≫ evalGen u g) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (((𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W))) ≫ (assocInv X' M W ≫ u))) ≫ ((assocInv X' M W ⊗ₘ 𝟙 A) ≫ (assoc X' M W ⊗ₘ 𝟙 A)) ◁ (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u)))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' M W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((k16Gen X' M (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u))) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((k16Gen X' M (runit W)).hom ▷ (assocInv X' M W ≫ u)))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (evalGen (assoc X' M W ≫ (assocInv X' M W ≫ u)) g ≫ (tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g) ▷ runit T) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocCounit X' M W) A).inv (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u))), hN]
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u)))) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' M W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((k16Gen X' M (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u))) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((k16Gen X' M (runit W)).hom ▷ (assocInv X' M W ≫ u)))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ evalGen (assoc X' M W ≫ (assocInv X' M W ≫ u)) g ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g) ▷ runit T) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u)))) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' M W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ ((k16Gen X' M (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ M) W A ≫ (𝟙 (X' ⊗ M) ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (((k16Gen X' M (runit W)).hom ≫ (k16Gen X' M (runit W)).inv) ▷ (assocInv X' M W ≫ u))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ assoc (X' ⊗ M) W A ◁ ((k16Gen X' M (𝟙 W ⊗ₘ g)).inv ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (pentagonator X' M W A).inv ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ≫ assoc X' (M ⊗ W) A) ◁ (((tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).inv) ≫
              (tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).inv) ▷ (assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ evalGen (assocInv X' M W ≫ u) g) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g (assoc X' M W) (assocInv X' M W ≫ u)).hom ▷ runit T) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g) ▷ runit T) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [hS3]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u)))) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' M W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ M) W A ◁ (((k16Gen X' M (𝟙 W ⊗ₘ g)).hom ≫ (k16Gen X' M (𝟙 W ⊗ₘ g)).inv) ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (pentagonator X' M W A).inv ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ≫ assoc X' (M ⊗ W) A) ◁ (((tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).inv) ≫
              (tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).inv) ▷ (assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ evalGen (assocInv X' M W ≫ u) g) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g (assoc X' M W) (assocInv X' M W ≫ u)).hom ▷ runit T) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g) ▷ runit T) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ (assoc X' (M ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ▷ (assocInv X' M W ≫ u)))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (((pentagonator X' M W A).hom ≫ (pentagonator X' M W A).inv) ▷ ((𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ runit W)) ≫ assocInv X' M W ≫ u)) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ≫ assoc X' (M ⊗ W) A) ◁ (((tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).inv) ≫
              (tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).inv) ▷ (assocInv X' M W ≫ u)) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ evalGen (assocInv X' M W ≫ u) g) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g (assoc X' M W) (assocInv X' M W ≫ u)).hom ▷ runit T) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g) ▷ runit T) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ (((assoc X' M W ⊗ₘ 𝟙 A) ≫ assoc X' (M ⊗ W) A) ◁ ((((tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).hom) ≫
              (tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).inv) ≫ ((tensorLeftComp₃ X' (assoc M W A) (𝟙 M ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 M ⊗ₘ runit W)).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow M W g).inv) ≫
              (tensorLeftComp X' (𝟙 (M ⊗ W) ⊗ₘ g) (runit (M ⊗ W))).inv)) ▷ (assocInv X' M W ≫ u))) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ evalGen (assocInv X' M W ≫ u) g) ⊗≫
          (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g (assoc X' M W) (assocInv X' M W ≫ u)).hom ▷ runit T) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g) ▷ runit T) ⊗≫ (tensorIdCompRight g (assocInv X' M W) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫ (assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((assoc X' M W ⊗ₘ 𝟙 A) ◁ evalGen (assocInv X' M W ≫ u) g) ⊗≫
          (((assocInv X' M W ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g (assoc X' M W) (assocInv X' M W ≫ u)).hom ≫ (tensorFun B).map₂ (((α_ _ _ _).inv ≫ (assocUnit X' M W).inv ▷ u ≫ (λ_ u).hom) ×ₘ 𝟙 g)) ≫ (tensorIdCompRight g (assocInv X' M W) u).hom) ▷ runit T) ⊗≫ 𝟙 _ := by
        rw [hLW, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ⊗≫
          (((assocInv X' M W ⊗ₘ 𝟙 A) ≫ (assoc X' M W ⊗ₘ 𝟙 A)) ◁ evalGen (assocInv X' M W ≫ u) g ≫ (whiskerRightEquivCounit (assocCounit X' M W) A).hom ▷ (((assocInv X' M W ≫ u) ⊗ₘ g) ≫ runit T)) ⊗≫ 𝟙 _ := by
        rw [hT]
        bicategory
    _ = 𝟙 _ ⊗≫ ((whiskerRightEquivCounit (assocCounit X' M W) A).inv ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u) ≫ (whiskerRightEquivCounit (assocCounit X' M W) A).hom ▷ (assoc X' (M ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 (M ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit (M ⊗ W)) ≫ assocInv X' M W ≫ u)) ⊗≫
          𝟙 ((X' ⊗ (M ⊗ W)) ⊗ A) ◁ evalGen (assocInv X' M W ≫ u) g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocCounit X' M W) A).hom (evalGen (assocInv X' M W ≫ u) g)]
        bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight]
        bicategory

end Cattrace.MonoidalBicategory
