import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftAssocInv
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.AdjunctionTransport

/-!
# The evaluator shift along `a•_{X',M,W}` (Shift 1), derived from Shift 3

rightB's `evalGen_assocInv_evaluator_mirror` (bricks (e), Shift 1): `evalGenMirror (a• ⊙ u) g` in letters — the window of `(M, W)` opened under
`U_{X'} ⊗ (−)`, the counit `(a• ⊗ U_A) ⊙ (a ⊗ U_A) ≅ U` inserted, the pentagonator, `k6Gen X' M` at `U_W ⊗ g` and at `R_W`, the unit
`a ⊙ a• ≅ U` removed; then `evalGenMirror u g` under `a• ⊗ U_A` and the merge. It is Shift 3 (`evalGen_assoc_evaluator_mirror`, EvalGenShiftAssoc) at the
evaluator `a• ⊙ u` read backwards: `evalGenMirror (a ⊙ a• ⊙ u) g` is `evalGenMirror u g` moved along the unit `a ⊙ a• ≅ U` (`evalGen_natural_evaluator_mirror`),
and `evalGenMirror (a• ⊙ u) g` is recovered from `(a ⊗ U_A) ◁ evalGenMirror (a• ⊙ u) g` by the counit (`whiskerLeftEquivCounit`), the letters of Shift 3
cancelling against their inverses; the merges close by the triangle identity of `a• ⊣ a` (`tensorIdCompRight_counit_unit_mirror`).
Binder `MonoidalBicategoryWeak`. G2 hand et, 2026-11-15.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Pseudofunctor

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

end Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable (X' M W : B) {T A : B} (u : W ⊗ (M ⊗ X') ⟶ T) (g : A ⟶ unitObj B)

/-- `⊗` on the pairs `(U, e)`, `(U, e⁻¹)`: the two cancel. -/
@[reassoc]
theorem tensor_map₂_id_hom_inv_mirror (X : B) {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 X) : (s ×ₘ 𝟙 X) ⟶ (t ×ₘ 𝟙 X)) ≫
      (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 X) : (t ×ₘ 𝟙 X) ⟶ (s ×ₘ 𝟙 X)) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have h : (e.hom ×ₘ 𝟙 (𝟙 X) : (s ×ₘ 𝟙 X) ⟶ (t ×ₘ 𝟙 X)) ≫ (e.inv ×ₘ 𝟙 (𝟙 X) : (t ×ₘ 𝟙 X) ⟶ (s ×ₘ 𝟙 X)) = 𝟙 _ :=
    Prod.ext (by simp) (by simp)
  rw [h, PrelaxFunctor.map₂_id]

/-- The merges of Shift 3 at the evaluator `a• ⊙ u`, read back through the unit `a ⊙ a• ≅ U` and the counit `(a• ⊗ U) ⊙ (a ⊗ U) ≅ U`:
the merge of Shift 1 (the triangle identity of `a• ⊣ a` on the first strand, the unitors of `g` on the second). -/
theorem tensorIdCompRight_counit_unit_mirror :
    (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorIdCompLeft g (assocInv W M X') (assoc W M X' ≫ u)).hom ≫
        (tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom))) ≫
      (tensorIdCompLeft g (assoc W M X') u).hom =
    (α_ _ _ _).inv ≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).hom ▷ (g ⊗ₘ (assoc W M X' ≫ u)) ≫ (λ_ _).hom := by
  -- the triangle identity of `a ⊣ a•`, whiskered by `u`
  have t := (assocInvAdj W M X').right_triangle_explicit
  rw [assocInvAdj_unit, assocInvAdj_counit] at t
  have tE : (assocUnit W M X').inv ▷ assoc W M X' =
      (α_ _ _ _).hom ≫ assoc W M X' ◁ (assocCounit W M X').hom ≫ (ρ_ (assoc W M X')).hom ≫ (λ_ (assoc W M X')).inv := by
    rw [← t]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  have tri : (α_ (assoc W M X') (assocInv W M X') (assoc W M X' ≫ u)).hom ≫
      assoc W M X' ◁ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom) =
      (assocUnit W M X').inv ▷ (assoc W M X' ≫ u) ≫ (λ_ (assoc W M X' ≫ u)).hom := by
    rw [show (assocUnit W M X').inv ▷ (assoc W M X' ≫ u) =
        (α_ _ _ _).inv ≫ ((assocUnit W M X').inv ▷ assoc W M X') ▷ u ≫ (α_ _ _ _).hom by bicategory, tE]
    bicategory
  simp only [tensorIdCompLeft, whiskerLeftEquivCounit, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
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
  · show (α_ (𝟙 A) (𝟙 A) g).hom ≫ 𝟙 A ◁ (λ_ g).hom ≫ 𝟙 A ◁ 𝟙 g ≫ (λ_ g).hom =
      (λ_ (𝟙 A)).hom ▷ g ≫ 𝟙 (𝟙 A) ▷ g ≫ (λ_ g).hom
    bicategory
  · show (α_ (assoc W M X') (assocInv W M X') (assoc W M X' ≫ u)).hom ≫ assoc W M X' ◁ 𝟙 (assocInv W M X' ≫ assoc W M X' ≫ u) ≫
        assoc W M X' ◁ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom) ≫ 𝟙 (assoc W M X' ≫ u) =
      𝟙 (assoc W M X' ≫ assocInv W M X') ▷ (assoc W M X' ≫ u) ≫ (assocUnit W M X').inv ▷ (assoc W M X' ≫ u) ≫
        (λ_ (assoc W M X' ≫ u)).hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    exact tri

/-- **Shift 1** — the evaluator `a•_{X',M,W} ⊙ u`, `u : (X' ⊗ M) ⊗ W ⟶ T` (the pair `(X', M ⊗ W)` becomes `(X' ⊗ M, W)`).
The window of the pair `(X', M ⊗ W)` at `g`, followed by `a•`, is `a• ⊗ U_A` followed by the window of `(X' ⊗ M, W)`:
inside `U_{X'} ⊗ (−)` the slot block of `(M, W)` opens to its window (`evalWindowMirror M W g`, through `tensorRightComp`/`tensorRightComp₃`);
`a_{X',M⊗W,A} ⊙ (U_{X'} ⊗ a_{M,W,A}) = (a•_{X',M,W} ⊗ U_A) ⊙ a_{X'⊗M,W,A} ⊙ a_{X',M,W⊗A}` (the pentagonator after the counit of `a•_{X',M,W} ⊗ U_A`);
`a_{X',M,W⊗A}` and `a_{X',M,W⊗I}` pass the two slot letters by `k6Gen X' M (U_W ⊗ g)`, `k6Gen X' M (R_W)`; `a_{X',M,W} ⊙ a•_{X',M,W}`
cancels (`assocCounit`). Then `evalGenMirror u g` under `a• ⊗ U_A`, and the merge `tensorIdCompLeft g a• u`.
Proof: unfold `evalGenMirror` on both sides; `k6Gen X' (M ⊗ W) g` against `k6Gen (X' ⊗ M) W g` under the pentagon (`assocInvNat` of the pentagonator,
i.e. `pentagonator_naturality` at `(𝟙, 𝟙, 𝟙, g)` + `tensorIdRight` bookkeeping), `leftTwoUnitorAssocInv X' (M ⊗ W)` against `leftTwoUnitorAssocInv (X' ⊗ M) W`
and `leftTwoUnitorAssocInv M W` (the 2-unitor axiom relating `ρ` at a triple — `unit_XYZI`/the `ρ`–`π` axiom), `lunitNat (a• ⊙ u) = lunitNat a• ; lunitNat u`
(`UnitNatComp`), `blockUnitMerge (a• ⊙ u) g` (`UnitBlockMergeComp`), and `lunitNat a•` is `leftTwoUnitorAssocInv`'s naturality at `a•`. -/
theorem evalGen_assocInv_evaluator_mirror {X' M W T A : B} (u : W ⊗ (M ⊗ X') ⟶ T) (g : A ⟶ unitObj B) :
    evalGenMirror (assoc W M X' ≫ u) g =
      𝟙 _ ⊗≫
      assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
          (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
          (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u)) ⊗≫
      (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷
        (assocInv A (W ⊗ M) X' ≫ (assocInv A W M ⊗ₘ 𝟙 X') ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫
          assoc W M X' ≫ u) ⊗≫
      (𝟙 A ⊗ₘ assoc W M X') ◁ ((pentRev A W M X').hom ▷
        ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫
      (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁
        ((k6Gen (g ⊗ₘ 𝟙 W) M X').hom ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u))) ⊗≫
      (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X')) ◁
        ((k6Gen (lunit W) M X').hom ▷ (assoc W M X' ≫ u)))) ⊗≫
      (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X')) ◁ ((lunit W ⊗ₘ 𝟙 (M ⊗ X')) ◁
        ((assocCounit W M X').hom ▷ u)))) ⊗≫
      (𝟙 A ⊗ₘ assoc W M X') ◁ evalGenMirror u g ⊗≫
      (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  have hS3 := evalGen_assoc_evaluator_mirror (X := X') (Y := M) (Z := W) (assoc W M X' ≫ u) g
  have hN := evalGen_natural_evaluator_mirror (X' := M ⊗ X') (X := W) (u := assocInv W M X' ≫ (assoc W M X' ≫ u)) (u' := u)
    ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom) g
  have hT := tensorIdCompRight_counit_unit_mirror X' M W u g
  have hLW : ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ≫ ((tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').inv) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [tensor_map₂_id_hom_inv_mirror_assoc, Iso.hom_inv_id]
  symm
  calc _ = 𝟙 _ ⊗≫
          (𝟙 (A ⊗ ((W ⊗ M) ⊗ X')) ◁ (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u))) ≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ (((assocInv A W M ⊗ₘ 𝟙 X') ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X')) ≫ (assoc W M X' ≫ u)))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((pentRev A W M X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) M X').hom ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u))) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X')) ◁ ((k6Gen (lunit W) M X').hom ▷ (assoc W M X' ≫ u)))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X')) ◁ ((lunit W ⊗ₘ 𝟙 (M ⊗ X')) ◁ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom))) ≫ evalGenMirror u g) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X')) ≫ (assoc W M X' ≫ u))) ≫ ((𝟙 A ⊗ₘ assoc W M X') ≫ (𝟙 A ⊗ₘ assocInv W M X')) ◁ (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u)))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((pentRev A W M X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) M X').hom ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u))) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X')) ◁ ((k6Gen (lunit W) M X').hom ▷ (assoc W M X' ≫ u)))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ (evalGenMirror (assocInv W M X' ≫ (assoc W M X' ≫ u)) g ≫ (tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom)) ▷ lunit T) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u))), hN]
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u)))) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((pentRev A W M X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) M X').hom ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u))) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X')) ◁ ((k6Gen (lunit W) M X').hom ▷ (assoc W M X' ≫ u)))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ evalGenMirror (assocInv W M X' ≫ (assoc W M X' ≫ u)) g ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom)) ▷ lunit T) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u)))) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((pentRev A W M X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) M X').hom ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((assocInv A W (M ⊗ X') ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (M ⊗ X'))) ◁ (((k6Gen (lunit W) M X').hom ≫ (k6Gen (lunit W) M X').inv) ▷ (assoc W M X' ≫ u))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ assocInv A W (M ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) M X').inv ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ (pentRev A W M X').inv ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ≫ assocInv A (W ⊗ M) X') ◁ (((tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').inv) ▷ (assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ evalGenMirror (assoc W M X' ≫ u) g) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorIdCompLeft g (assocInv W M X') (assoc W M X' ≫ u)).hom ▷ lunit T) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom)) ▷ lunit T) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [hS3]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u)))) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((pentRev A W M X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ (assocInv A W (M ⊗ X') ◁ (((k6Gen (g ⊗ₘ 𝟙 W) M X').hom ≫ (k6Gen (g ⊗ₘ 𝟙 W) M X').inv) ▷ (((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ (pentRev A W M X').inv ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ≫ assocInv A (W ⊗ M) X') ◁ (((tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').inv) ▷ (assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ evalGenMirror (assoc W M X' ≫ u) g) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorIdCompLeft g (assocInv W M X') (assoc W M X' ≫ u)).hom ▷ lunit T) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom)) ▷ lunit T) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ (assocInv A (W ⊗ M) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ▷ (assoc W M X' ≫ u)))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ (((pentRev A W M X').hom ≫ (pentRev A W M X').inv) ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ≫ assocInv A (W ⊗ M) X') ◁ (((tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').inv) ▷ (assoc W M X' ≫ u)) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ evalGenMirror (assoc W M X' ≫ u) g) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorIdCompLeft g (assocInv W M X') (assoc W M X' ≫ u)).hom ▷ lunit T) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom)) ▷ lunit T) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ (((𝟙 A ⊗ₘ assocInv W M X') ≫ assocInv A (W ⊗ M) X') ◁ ((((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').inv) ≫ ((tensorRightComp₃ (assocInv A W M) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 M) (lunit W ⊗ₘ 𝟙 M) X').hom ≫
              (tensorFun B).map₂ ((evalWindowMirror M W g).inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ M)) (lunit (W ⊗ M)) X').inv)) ▷ (assoc W M X' ≫ u))) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ evalGenMirror (assoc W M X' ≫ u) g) ⊗≫
          (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorIdCompLeft g (assocInv W M X') (assoc W M X' ≫ u)).hom ▷ lunit T) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom)) ▷ lunit T) ⊗≫ (tensorIdCompLeft g (assoc W M X') u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫ (𝟙 A ⊗ₘ assoc W M X') ◁ ((𝟙 A ⊗ₘ assocInv W M X') ◁ evalGenMirror (assoc W M X' ≫ u) g) ⊗≫
          (((𝟙 A ⊗ₘ assoc W M X') ◁ ((tensorIdCompLeft g (assocInv W M X') (assoc W M X' ≫ u)).hom ≫ (tensorFun B).map₂ (𝟙 g ×ₘ ((α_ _ _ _).inv ≫ (assocCounit W M X').hom ▷ u ≫ (λ_ u).hom))) ≫ (tensorIdCompLeft g (assoc W M X') u).hom) ▷ lunit T) ⊗≫ 𝟙 _ := by
        rw [hLW, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ⊗≫
          (((𝟙 A ⊗ₘ assoc W M X') ≫ (𝟙 A ⊗ₘ assocInv W M X')) ◁ evalGenMirror (assoc W M X' ≫ u) g ≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).hom ▷ ((g ⊗ₘ (assoc W M X' ≫ u)) ≫ lunit T)) ⊗≫ 𝟙 _ := by
        rw [hT]
        bicategory
    _ = 𝟙 _ ⊗≫ ((whiskerLeftEquivCounit A (assocUnit W M X').symm).inv ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u) ≫ (whiskerLeftEquivCounit A (assocUnit W M X').symm).hom ▷ (assocInv A (W ⊗ M) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ M)) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ M) ⊗ₘ 𝟙 X') ≫ assoc W M X' ≫ u)) ⊗≫
          𝟙 (A ⊗ ((W ⊗ M) ⊗ X')) ◁ evalGenMirror (assoc W M X' ≫ u) g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (whiskerLeftEquivCounit A (assocUnit W M X').symm).hom (evalGenMirror (assoc W M X' ≫ u) g)]
        bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight]
        bicategory

end Cattrace.MonoidalBicategory
