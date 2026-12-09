import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPext
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambda
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# `a•` at a two-slot composite box, and `coevExtract` as the prefix extraction (brick (A) of G1)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (A). The pseudonaturality cell of `a•` at the box `u ⊗ v`
(`assocInvNat u v (𝟙 W)`) against its two factorizations: `a•` passing `(u ⊗ U_Q) ⊗ 1_W` (`k6Gen u Q W`) then `(U_{P'} ⊗ v) ⊗ 1_W`
(`k8Gen P' v W`) is `a•` at `u ⊗ v` conjugated by the merges `tensorRightComp`, `blockUnitMerge` (`assocInvNat_pass_fst_snd`); passing
`(U_P ⊗ v) ⊗ 1_W` (`k8Gen P v W`) then `(u ⊗ U_{Q'}) ⊗ 1_W` (`k6Gen u Q' W`) is the same cell conjugated by `tensorRightComp`,
`unitBlockMerge` (`assocInvNat_pass_snd_fst`) — both from `SlotRemovalSteps.assocInvNat_comp` (the cell at a componentwise composite of
`B × B × B` as the pasting of the two, with the constraints of the two bracketings) transported to `(u, v, 𝟙 W)` along the unitors of the
components (`assocInvNat_natural₁`, `assocInvNat_natural₂`, `assocInvNat_natural₃_weak`), the constraints read as tensorators. Hence
**(A2)** `assocInvNat_pass_interchange`: interchanging the factors first (`k3Gen C f W`), then `k6Gen`, `k8Gen`, equals `k8Gen`, `k6Gen`, then
the interchange of `C` with `f ⊗ 1_W` — the two merges of `blockInterchange = unitBlockMerge ≪≫ blockUnitMerge⁻¹` cancel. With (A1)
(`SortBotLevelsCoevLambda`) this gives `coevExtract_eq_pext`: `kappaLower`'s k2-k8 at the box `f` equal the prefix extraction
`pext (cR ⊙ (f ⊗ 1)) C` followed by the tensorator bookkeeping `tensorLeftComp⁻¹ ; blockUnitMerge C cR`.
Source: Campbell–Ponto, proof of Proposition 6.11 (the coevaluation moves of Figure 6.14).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section TwoSlot

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {P P' Q Q' W : B} (u : P ⟶ P') (v : Q ⟶ Q')

/-- `a•` past `(u ⊗ U_Q) ⊗ 1_W` (`k6Gen`) then past `(U_{P'} ⊗ v) ⊗ 1_W` (`k8Gen`) is `a•` at the box `u ⊗ v` (`assocInvNat u v (𝟙 W)`), the two
factors merged in front (`tensorRightComp`, `blockUnitMerge u v`) and split behind (`blockUnitMerge u (v ⊗ 1_W)`): the pasting law of
`assocInvNat` at the composite `(u, U_Q, U_W) ≫ (U_{P'}, v, U_W)` of `B × B × B`, transported to `(u, v, U_W)` along the unitors `ρ_ u`,
`λ_ v`, `λ_ (𝟙 W)` of the components. -/
@[reassoc]
theorem assocInvNat_pass_fst_snd :
    (k6Gen u Q W).hom ▷ ((𝟙 P' ⊗ₘ v) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 (Q ⊗ W)) ◁ (k8Gen P' v W).hom =
      (α_ _ _ _).hom ≫
        assocInv P Q W ◁ ((tensorRightComp (u ⊗ₘ 𝟙 Q) (𝟙 P' ⊗ₘ v) W).hom ≫
          (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 W))) ≫
        (assocInvNat u v (𝟙 W)).inv ≫ (blockUnitMerge u (v ⊗ₘ 𝟙 W)).inv ▷ assocInv P' Q' W ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(u, U_Q, U_W)`, `(U_{P'}, v, U_W)`, the unit constraint moved behind
  have h1 : (k6Gen u Q W).hom ▷ ((𝟙 P' ⊗ₘ v) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 (Q ⊗ W)) ◁ (k8Gen P' v W).hom =
      (α_ _ _ _).hom ≫ (squarePaste (assocInvNat u (𝟙 Q) (𝟙 W)) (assocInvNat (𝟙 P') v (𝟙 W))).inv ≫ (α_ _ _ _).hom ≫
        (tensorIdRight u Q W).hom ▷ ((𝟙 P' ⊗ₘ (v ⊗ₘ 𝟙 W)) ≫ assocInv P' Q' W) := by
    have ex : (tensorIdRight u Q W).hom ▷ (assocInv P' Q W ≫ ((𝟙 P' ⊗ₘ v) ⊗ₘ 𝟙 W)) ≫
          (u ⊗ₘ 𝟙 (Q ⊗ W)) ◁ (assocInvNat (𝟙 P') v (𝟙 W)).inv =
        (u ⊗ₘ (𝟙 Q ⊗ₘ 𝟙 W)) ◁ (assocInvNat (𝟙 P') v (𝟙 W)).inv ≫
          (tensorIdRight u Q W).hom ▷ ((𝟙 P' ⊗ₘ (v ⊗ₘ 𝟙 W)) ≫ assocInv P' Q' W) :=
      (whisker_exchange _ _).symm
    simp only [k6Gen, k8Gen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    calc _ = (assocInvNat u (𝟙 Q) (𝟙 W)).inv ▷ ((𝟙 P' ⊗ₘ v) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
            ((tensorIdRight u Q W).hom ▷ (assocInv P' Q W ≫ ((𝟙 P' ⊗ₘ v) ⊗ₘ 𝟙 W)) ≫
              (u ⊗ₘ 𝟙 (Q ⊗ W)) ◁ (assocInvNat (𝟙 P') v (𝟙 W)).inv) := by bicategory
      _ = _ := by rw [ex]; bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocInvNat u (𝟙 Q) (𝟙 W)) (assocInvNat (𝟙 P') v (𝟙 W))).inv =
      assocInv P Q W ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Q) (𝟙 P' ×ₘ v))
            (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Q) ×ₘ 𝟙 W) ((𝟙 P' ⊗ₘ v) ×ₘ 𝟙 W)).inv ≫
        (assocInvNat (u ≫ 𝟙 P') (𝟙 Q ≫ v) (𝟙 W ≫ 𝟙 W)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 P')) ((tensorFun B).mapComp (𝟙 Q ×ₘ 𝟙 W) (v ×ₘ 𝟙 W))) ≪≫
          (tensorFun B).mapComp (u ×ₘ (𝟙 Q ⊗ₘ 𝟙 W)) (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))).hom ▷ assocInv P' Q' W := by
    rw [BraidedMonoidalBicategory.assocInvNat_comp u (𝟙 P') (𝟙 Q) v (𝟙 W) (𝟙 W)]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, v, U_W)`, transported along the unitors of the three components
  have hN : (assocInvNat (u ≫ 𝟙 P') (𝟙 Q ≫ v) (𝟙 W ≫ 𝟙 W)).inv =
      assocInv P Q W ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Q ≫ v)) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (λ_ (𝟙 W)).hom)) ≫
        (assocInvNat u v (𝟙 W)).inv ≫
        ((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ (𝟙 W)).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W))) ≫
          (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 ((𝟙 Q ≫ v) ⊗ₘ (𝟙 W ≫ 𝟙 W)))) ▷ assocInv P' Q' W := by
    have e1 := assocInvNat_natural₁ (ρ_ u).hom (𝟙 Q ≫ v) (𝟙 W ≫ 𝟙 W)
    have e2 := assocInvNat_natural₂ u (λ_ v).hom (𝟙 W ≫ 𝟙 W)
    have e3 := assocInvNat_natural₃_weak u v (λ_ (𝟙 W)).hom
    have E1 : (assocInvNat (u ≫ 𝟙 P') (𝟙 Q ≫ v) (𝟙 W ≫ 𝟙 W)).inv =
        (assocInv P Q W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Q ≫ v)) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (assocInvNat u (𝟙 Q ≫ v) (𝟙 W ≫ 𝟙 W)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (ρ_ u) (Iso.refl ((𝟙 Q ≫ v) ⊗ₘ (𝟙 W ≫ 𝟙 W)))))
          (assocInv P' Q' W)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocInvNat u (𝟙 Q ≫ v) (𝟙 W ≫ 𝟙 W)).inv =
        (assocInv P Q W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (assocInvNat u v (𝟙 W ≫ 𝟙 W)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (λ_ v) (Iso.refl (𝟙 W ≫ 𝟙 W)))))) (assocInv P' Q' W)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocInvNat u v (𝟙 W ≫ 𝟙 W)).inv =
        (assocInv P Q W ◁ (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (λ_ (𝟙 W)).hom) ≫ (assocInvNat u v (𝟙 W)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl v) (λ_ (𝟙 W)))))) (assocInv P' Q' W)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ v) ⊗ 1_W`
  have c1 : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Q) (𝟙 P' ×ₘ v)) (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Q) ×ₘ 𝟙 W) ((𝟙 P' ⊗ₘ v) ×ₘ 𝟙 W)).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Q ≫ v)) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
        (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (λ_ (𝟙 W)).hom) =
      (tensorRightComp (u ⊗ₘ 𝟙 Q) (𝟙 P' ⊗ₘ v) W).hom ≫ (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 W)) := by
    simp only [tensorRightComp, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext
      (by
        show ((tensorFun B).mapComp (u ×ₘ 𝟙 Q) (𝟙 P' ×ₘ v)).inv ≫ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Q ≫ v)) ≫
            ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).hom) ≫ 𝟙 (u ⊗ₘ v))) =
          𝟙 ((u ⊗ₘ 𝟙 Q) ≫ (𝟙 P' ⊗ₘ v)) ≫ (((tensorFun B).mapComp (u ×ₘ 𝟙 Q) (𝟙 P' ×ₘ v)).inv ≫
            (tensorFun B).map₂ ((ρ_ u).hom ×ₘ (λ_ v).hom))
        rw [Category.comp_id, Category.id_comp, ← PrelaxFunctor.map₂_comp]
        congr 2
        exact Prod.ext (by simp) (by simp))
      (by simp)
  -- (5) the constraints behind split `u ⊗ (v ⊗ 1_W)` into `(u ⊗ U_{Q⊗W}) ⊙ (U_{P'} ⊗ (v ⊗ 1_W))`
  have c2 : (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ (𝟙 W)).inv)) ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W))) ≫
        (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 ((𝟙 Q ≫ v) ⊗ₘ (𝟙 W ≫ 𝟙 W))) ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 P')) ((tensorFun B).mapComp (𝟙 Q ×ₘ 𝟙 W) (v ×ₘ 𝟙 W))) ≪≫
          (tensorFun B).mapComp (u ×ₘ (𝟙 Q ⊗ₘ 𝟙 W)) (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))).hom ≫
        (tensorIdRight u Q W).hom ▷ (𝟙 P' ⊗ₘ (v ⊗ₘ 𝟙 W)) =
      (blockUnitMerge u (v ⊗ₘ 𝟙 W)).inv := by
    have nat : ((tensorFun B).mapComp (u ×ₘ (𝟙 Q ⊗ₘ 𝟙 W)) (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))).hom ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ ((tensorFun B).mapId (Q, W)).hom) ▷ (𝟙 P' ⊗ₘ (v ⊗ₘ 𝟙 W)) =
        (tensorFun B).map₂ ((𝟙 u ×ₘ ((tensorFun B).mapId (Q, W)).hom) ▷ (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))) ≫
          ((tensorFun B).mapComp (u ×ₘ 𝟙 (Q ⊗ W)) (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))).hom := by
      rw [(tensorFun B).map₂_whisker_right]; simp
    have hl : (λ_ (v ⊗ₘ 𝟙 W)).inv =
        (tensorFun B).map₂ (λ_ (v ×ₘ 𝟙 W)).inv ≫ ((tensorFun B).mapComp (𝟙 (Q, W)) (v ×ₘ 𝟙 W)).hom ≫
          ((tensorFun B).mapId (Q, W)).hom ▷ (v ⊗ₘ 𝟙 W) := by
      rw [Cattrace.Pseudofunctor.map₂_left_unitor_inv]; simp
    simp only [blockUnitMerge, tensorIdRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext (by simp) ?_
    show (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ (𝟙 W)).inv) ≫ ((tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
        (𝟙 ((𝟙 Q ≫ v) ⊗ₘ (𝟙 W ≫ 𝟙 W)) ≫ (((tensorFun B).mapComp (𝟙 Q ×ₘ 𝟙 W) (v ×ₘ 𝟙 W)).hom ≫
          ((tensorFun B).mapId (Q, W)).hom ▷ (v ⊗ₘ 𝟙 W)))) = (λ_ (v ⊗ₘ 𝟙 W)).inv
    rw [hl, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫
        assocInv P Q W ◁ (((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Q) (𝟙 P' ×ₘ v))
            (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Q) ×ₘ 𝟙 W) ((𝟙 P' ⊗ₘ v) ×ₘ 𝟙 W)).inv ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Q ≫ v)) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (λ_ (𝟙 W)).hom)) ≫
        (assocInvNat u v (𝟙 W)).inv ≫
        (((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ (𝟙 W)).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W))) ≫
          (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 ((𝟙 Q ≫ v) ⊗ₘ (𝟙 W ≫ 𝟙 W))) ≫
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 P')) ((tensorFun B).mapComp (𝟙 Q ×ₘ 𝟙 W) (v ×ₘ 𝟙 W))) ≪≫
            (tensorFun B).mapComp (u ×ₘ (𝟙 Q ⊗ₘ 𝟙 W)) (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))).hom ≫
          (tensorIdRight u Q W).hom ▷ (𝟙 P' ⊗ₘ (v ⊗ₘ 𝟙 W))) ▷ assocInv P' Q' W) ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Q) (𝟙 P' ×ₘ v))
            (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Q) ×ₘ 𝟙 W) ((𝟙 P' ⊗ₘ v) ×ₘ 𝟙 W)).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 P')) ((tensorFun B).mapComp (𝟙 Q ×ₘ 𝟙 W) (v ×ₘ 𝟙 W))) ≪≫
            (tensorFun B).mapComp (u ×ₘ (𝟙 Q ⊗ₘ 𝟙 W)) (𝟙 P' ×ₘ (v ⊗ₘ 𝟙 W))).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

/-- `a•` past `(U_P ⊗ v) ⊗ 1_W` (`k8Gen`) then past `(u ⊗ U_{Q'}) ⊗ 1_W` (`k6Gen`) is `a•` at the box `u ⊗ v`, the two factors merged in front
(`tensorRightComp`, `unitBlockMerge u v`) and split behind (`unitBlockMerge u (v ⊗ 1_W)`): the pasting law at the composite
`(U_P, v, U_W) ≫ (u, U_{Q'}, U_W)`, transported along `λ_ u`, `ρ_ v`, `λ_ (𝟙 W)`. -/
@[reassoc]
theorem assocInvNat_pass_snd_fst :
    (k8Gen P v W).hom ▷ ((u ⊗ₘ 𝟙 Q') ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (𝟙 P ⊗ₘ (v ⊗ₘ 𝟙 W)) ◁ (k6Gen u Q' W).hom =
      (α_ _ _ _).hom ≫
        assocInv P Q W ◁ ((tensorRightComp (𝟙 P ⊗ₘ v) (u ⊗ₘ 𝟙 Q') W).hom ≫
          (tensorFun B).map₂ ((unitBlockMerge u v).hom ×ₘ 𝟙 (𝟙 W))) ≫
        (assocInvNat u v (𝟙 W)).inv ≫ (unitBlockMerge u (v ⊗ₘ 𝟙 W)).inv ▷ assocInv P' Q' W ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(U_P, v, U_W)`, `(u, U_{Q'}, U_W)`, the unit constraint behind
  have h1 : (k8Gen P v W).hom ▷ ((u ⊗ₘ 𝟙 Q') ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (𝟙 P ⊗ₘ (v ⊗ₘ 𝟙 W)) ◁ (k6Gen u Q' W).hom =
      (α_ _ _ _).hom ≫ (squarePaste (assocInvNat (𝟙 P) v (𝟙 W)) (assocInvNat u (𝟙 Q') (𝟙 W))).inv ≫ (α_ _ _ _).hom ≫
        (𝟙 P ⊗ₘ (v ⊗ₘ 𝟙 W)) ◁ ((tensorIdRight u Q' W).hom ▷ assocInv P' Q' W) := by
    simp only [k6Gen, k8Gen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocInvNat (𝟙 P) v (𝟙 W)) (assocInvNat u (𝟙 Q') (𝟙 W))).inv =
      assocInv P Q W ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 P ×ₘ v) (u ×ₘ 𝟙 Q'))
            (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((𝟙 P ⊗ₘ v) ×ₘ 𝟙 W) ((u ⊗ₘ 𝟙 Q') ×ₘ 𝟙 W)).inv ≫
        (assocInvNat (𝟙 P ≫ u) (v ≫ 𝟙 Q') (𝟙 W ≫ 𝟙 W)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 P ≫ u)) ((tensorFun B).mapComp (v ×ₘ 𝟙 W) (𝟙 Q' ×ₘ 𝟙 W))) ≪≫
          (tensorFun B).mapComp (𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) (u ×ₘ (𝟙 Q' ⊗ₘ 𝟙 W))).hom ▷ assocInv P' Q' W := by
    rw [BraidedMonoidalBicategory.assocInvNat_comp (𝟙 P) u v (𝟙 Q') (𝟙 W) (𝟙 W)]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, v, U_W)`, transported along the unitors `λ_ u`, `ρ_ v`, `ρ_ (𝟙 W)`
  have hN : (assocInvNat (𝟙 P ≫ u) (v ≫ 𝟙 Q') (𝟙 W ≫ 𝟙 W)).inv =
      assocInv P Q W ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (v ≫ 𝟙 Q')) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ (𝟙 W)).hom)) ≫
        (assocInvNat u v (𝟙 W)).inv ≫
        ((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ (𝟙 W)).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W))) ≫
          (tensorFun B).map₂ ((λ_ u).inv ×ₘ 𝟙 ((v ≫ 𝟙 Q') ⊗ₘ (𝟙 W ≫ 𝟙 W)))) ▷ assocInv P' Q' W := by
    have e1 := assocInvNat_natural₁ (λ_ u).hom (v ≫ 𝟙 Q') (𝟙 W ≫ 𝟙 W)
    have e2 := assocInvNat_natural₂ u (ρ_ v).hom (𝟙 W ≫ 𝟙 W)
    have e3 := assocInvNat_natural₃_weak u v (ρ_ (𝟙 W)).hom
    have E1 : (assocInvNat (𝟙 P ≫ u) (v ≫ 𝟙 Q') (𝟙 W ≫ 𝟙 W)).inv =
        (assocInv P Q W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (v ≫ 𝟙 Q')) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (assocInvNat u (v ≫ 𝟙 Q') (𝟙 W ≫ 𝟙 W)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (λ_ u) (Iso.refl ((v ≫ 𝟙 Q') ⊗ₘ (𝟙 W ≫ 𝟙 W)))))
          (assocInv P' Q' W)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocInvNat u (v ≫ 𝟙 Q') (𝟙 W ≫ 𝟙 W)).inv =
        (assocInv P Q W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (assocInvNat u v (𝟙 W ≫ 𝟙 W)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (ρ_ v) (Iso.refl (𝟙 W ≫ 𝟙 W)))))) (assocInv P' Q' W)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocInvNat u v (𝟙 W ≫ 𝟙 W)).inv =
        (assocInv P Q W ◁ (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ (𝟙 W)).hom) ≫ (assocInvNat u v (𝟙 W)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl v) (ρ_ (𝟙 W)))))) (assocInv P' Q' W)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ v) ⊗ 1_W` (the unitors of `𝟙 W` agreeing)
  have c1 : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 P ×ₘ v) (u ×ₘ 𝟙 Q')) (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((𝟙 P ⊗ₘ v) ×ₘ 𝟙 W) ((u ⊗ₘ 𝟙 Q') ×ₘ 𝟙 W)).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (v ≫ 𝟙 Q')) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
        (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ (𝟙 W)).hom) =
      (tensorRightComp (𝟙 P ⊗ₘ v) (u ⊗ₘ 𝟙 Q') W).hom ≫ (tensorFun B).map₂ ((unitBlockMerge u v).hom ×ₘ 𝟙 (𝟙 W)) := by
    simp only [tensorRightComp, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext
      (by
        show ((tensorFun B).mapComp (𝟙 P ×ₘ v) (u ×ₘ 𝟙 Q')).inv ≫ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (v ≫ 𝟙 Q')) ≫
            ((tensorFun B).map₂ (𝟙 u ×ₘ (ρ_ v).hom) ≫ 𝟙 (u ⊗ₘ v))) =
          𝟙 ((𝟙 P ⊗ₘ v) ≫ (u ⊗ₘ 𝟙 Q')) ≫ (((tensorFun B).mapComp (𝟙 P ×ₘ v) (u ×ₘ 𝟙 Q')).inv ≫
            (tensorFun B).map₂ ((λ_ u).hom ×ₘ (ρ_ v).hom))
        rw [Category.comp_id, Category.id_comp, ← PrelaxFunctor.map₂_comp]
        congr 2
        exact Prod.ext (by simp) (by simp))
      (by simp [unitors_equal])
  -- (5) the constraints behind split `u ⊗ (v ⊗ 1_W)` into `(U_P ⊗ (v ⊗ 1_W)) ⊙ (u ⊗ U_{Q'⊗W})`
  have c2 : (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ (𝟙 W)).inv)) ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W))) ≫
        (tensorFun B).map₂ ((λ_ u).inv ×ₘ 𝟙 ((v ≫ 𝟙 Q') ⊗ₘ (𝟙 W ≫ 𝟙 W))) ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 P ≫ u)) ((tensorFun B).mapComp (v ×ₘ 𝟙 W) (𝟙 Q' ×ₘ 𝟙 W))) ≪≫
          (tensorFun B).mapComp (𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) (u ×ₘ (𝟙 Q' ⊗ₘ 𝟙 W))).hom ≫
        (𝟙 P ⊗ₘ (v ⊗ₘ 𝟙 W)) ◁ (tensorIdRight u Q' W).hom =
      (unitBlockMerge u (v ⊗ₘ 𝟙 W)).inv := by
    have nat : ((tensorFun B).mapComp (𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) (u ×ₘ (𝟙 Q' ⊗ₘ 𝟙 W))).hom ≫
          (𝟙 P ⊗ₘ (v ⊗ₘ 𝟙 W)) ◁ (tensorFun B).map₂ (𝟙 u ×ₘ ((tensorFun B).mapId (Q', W)).hom) =
        (tensorFun B).map₂ ((𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) ◁ (𝟙 u ×ₘ ((tensorFun B).mapId (Q', W)).hom)) ≫
          ((tensorFun B).mapComp (𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) (u ×ₘ 𝟙 (Q' ⊗ W))).hom := by
      rw [(tensorFun B).map₂_whisker_left]; simp
    have hr : (ρ_ (v ⊗ₘ 𝟙 W)).inv =
        (tensorFun B).map₂ (ρ_ (v ×ₘ 𝟙 W)).inv ≫ ((tensorFun B).mapComp (v ×ₘ 𝟙 W) (𝟙 (Q', W))).hom ≫
          (v ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Q', W)).hom := by
      rw [Cattrace.Pseudofunctor.map₂_right_unitor_inv]; simp
    simp only [unitBlockMerge, tensorIdRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext (by simp) ?_
    show (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ (𝟙 W)).inv) ≫ ((tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
        (𝟙 ((v ≫ 𝟙 Q') ⊗ₘ (𝟙 W ≫ 𝟙 W)) ≫ (((tensorFun B).mapComp (v ×ₘ 𝟙 W) (𝟙 Q' ×ₘ 𝟙 W)).hom ≫
          (v ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Q', W)).hom))) = (ρ_ (v ⊗ₘ 𝟙 W)).inv
    rw [hr, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫
        assocInv P Q W ◁ (((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 P ×ₘ v) (u ×ₘ 𝟙 Q'))
            (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((𝟙 P ⊗ₘ v) ×ₘ 𝟙 W) ((u ⊗ₘ 𝟙 Q') ×ₘ 𝟙 W)).inv ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (v ≫ 𝟙 Q')) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W)) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ (𝟙 W)).hom)) ≫
        (assocInvNat u v (𝟙 W)).inv ≫
        (((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ (𝟙 W)).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W))) ≫
          (tensorFun B).map₂ ((λ_ u).inv ×ₘ 𝟙 ((v ≫ 𝟙 Q') ⊗ₘ (𝟙 W ≫ 𝟙 W))) ≫
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 P ≫ u)) ((tensorFun B).mapComp (v ×ₘ 𝟙 W) (𝟙 Q' ×ₘ 𝟙 W))) ≪≫
            (tensorFun B).mapComp (𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) (u ×ₘ (𝟙 Q' ⊗ₘ 𝟙 W))).hom ≫
          (𝟙 P ⊗ₘ (v ⊗ₘ 𝟙 W)) ◁ (tensorIdRight u Q' W).hom) ▷ assocInv P' Q' W) ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 P ×ₘ v) (u ×ₘ 𝟙 Q'))
            (Iso.refl (𝟙 W ≫ 𝟙 W))) ≪≫
          (tensorFun B).mapComp ((𝟙 P ⊗ₘ v) ×ₘ 𝟙 W) ((u ⊗ₘ 𝟙 Q') ×ₘ 𝟙 W)).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 P ≫ u)) ((tensorFun B).mapComp (v ×ₘ 𝟙 W) (𝟙 Q' ×ₘ 𝟙 W))) ≪≫
            (tensorFun B).mapComp (𝟙 P ×ₘ (v ⊗ₘ 𝟙 W)) (u ×ₘ (𝟙 Q' ⊗ₘ 𝟙 W))).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

end TwoSlot

section A2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {A A' X Y W : B} (C : unitObj B ⟶ A ⊗ A') (f : X ⟶ Y)

/-- **(A2)** `a•` passing the two-factor box `(U_I ⊗ f) ⊙ (C ⊗ U_Y)` under `− ⊗ 1_W`: interchanging the factors first (`k3Gen`), then `a•` past
`C ⊗ U_X` (`k6Gen`) and past `U_{A⊗A'} ⊗ f` (`k8Gen`), equals `a•` past `U_I ⊗ f` (`k8Gen`), past `C ⊗ U_Y` (`k6Gen`), then the interchange of
`C` with `f ⊗ 1_W` (`blockInterchange`): both are `a•` at `C ⊗ f` conjugated by the merge `unitBlockMerge C f` in front and the split
`blockUnitMerge C (f ⊗ 1_W)` behind (`assocInvNat_pass_fst_snd`, `assocInvNat_pass_snd_fst`, the two merges of `blockInterchange` cancelling). -/
theorem assocInvNat_pass_interchange :
    assocInv (unitObj B) X W ◁ (k3Gen C f W).hom ≫ (α_ _ _ _).inv ≫
        (k6Gen C X W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (C ⊗ₘ 𝟙 (X ⊗ W)) ◁ (k8Gen (A ⊗ A') f W).hom =
      (α_ _ _ _).inv ≫ (k8Gen (unitObj B) f W).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ (f ⊗ₘ 𝟙 W)) ◁ (k6Gen C Y W).hom ≫ (α_ _ _ _).inv ≫
        (blockInterchange C (f ⊗ₘ 𝟙 W)).hom ▷ assocInv (A ⊗ A') Y W ≫ (α_ _ _ _).hom := by
  rw [assocInvNat_pass_fst_snd C f, assocInvNat_pass_snd_fst_assoc C f]
  have e1 : (k3Gen C f W).hom ≫ (tensorRightComp (C ⊗ₘ 𝟙 X) (𝟙 (A ⊗ A') ⊗ₘ f) W).hom ≫
        (tensorFun B).map₂ ((blockUnitMerge C f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (C ⊗ₘ 𝟙 Y) W).hom ≫
        (tensorFun B).map₂ ((unitBlockMerge C f).hom ×ₘ 𝟙 (𝟙 W)) := by
    simp only [k3Gen, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp [blockInterchange]) (by simp)
  have e2 : (unitBlockMerge C (f ⊗ₘ 𝟙 W)).inv ≫ (blockInterchange C (f ⊗ₘ 𝟙 W)).hom =
      (blockUnitMerge C (f ⊗ₘ 𝟙 W)).inv := by
    simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
  calc _ = assocInv (unitObj B) X W ◁ ((k3Gen C f W).hom ≫ (tensorRightComp (C ⊗ₘ 𝟙 X) (𝟙 (A ⊗ A') ⊗ₘ f) W).hom ≫
          (tensorFun B).map₂ ((blockUnitMerge C f).hom ×ₘ 𝟙 (𝟙 W))) ≫
        (assocInvNat C f (𝟙 W)).inv ≫ (blockUnitMerge C (f ⊗ₘ 𝟙 W)).inv ▷ assocInv (A ⊗ A') Y W ≫ (α_ _ _ _).hom := by
        bicategory
    _ = assocInv (unitObj B) X W ◁ ((tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (C ⊗ₘ 𝟙 Y) W).hom ≫
          (tensorFun B).map₂ ((unitBlockMerge C f).hom ×ₘ 𝟙 (𝟙 W))) ≫
        (assocInvNat C f (𝟙 W)).inv ≫
        ((unitBlockMerge C (f ⊗ₘ 𝟙 W)).inv ≫ (blockInterchange C (f ⊗ₘ 𝟙 W)).hom) ▷ assocInv (A ⊗ A') Y W ≫
        (α_ _ _ _).hom := by
        rw [e1, e2]
    _ = _ := by bicategory

end A2

end Cattrace.MonoidalBicategory
