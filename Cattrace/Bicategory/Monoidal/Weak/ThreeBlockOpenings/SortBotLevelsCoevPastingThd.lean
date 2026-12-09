import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextExtract
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural

/-!
# `a•` at a box in the first and third slots (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The pseudonaturality cell of `a•` at `(u, U_Y, m)` against its two
factorizations, the mirror of `SortBotLevelsCoevPextExtract`'s `assocInvNat_pass_fst_snd`/`_snd_fst` with the third slot in place of the
second: `m` carried through `a•_{X,Y,−}` (`assocInvNat (𝟙 X) (𝟙 Y) m`, the unit constraint `tensorIdLeft`) then `a•` past `(u ⊗ U_Y) ⊗ U`
(`k6Gen u Y K'`) is `a•` at `u ⊗ (U_Y ⊗ m)` conjugated by the merges `unitBlockMerge` (`assocInvNat_pass_thd_fst`); `a•` past `(u ⊗ U_Y) ⊗ U`
(`k6Gen u Y K`) then `m` carried through `a•_{X',Y,−}` is the same cell conjugated by `blockUnitMerge` (`assocInvNat_pass_fst_thd`) — both from
`SlotRemovalSteps.assocInvNat_comp` (the cell at a componentwise composite of `B × B × B` as the pasting of the two, with the constraints of the
two bracketings) transported to `(u, U_Y, m)` along the unitors of the components (`assocInvNat_natural₁`, `assocInvNat_natural₂`,
`assocInvNat_natural₃_weak`), the constraints read as merges (the pseudofunctor unit axioms `map₂_left_unitor`, `map₂_right_unitor`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section ThdFst

variable {X X' : B} (u : X ⟶ X') (Y : B) {K K' : B} (m : K ⟶ K')

/-- `m` carried through `a•_{X,Y,−}` (`assocInvNat (𝟙 X) (𝟙 Y) m` with `tensorIdLeft`) then `a•` past `(u ⊗ U_Y) ⊗ U_{K'}` (`k6Gen`) is `a•` at the
box `u ⊗ (U_Y ⊗ m)` (`assocInvNat u (𝟙 Y) m`), the two factors merged in front (`unitBlockMerge (u ⊗ U_Y) m`) and split behind
(`unitBlockMerge u (U_Y ⊗ m)`): the pasting law of `assocInvNat` at the composite `(U_X, U_Y, m) ≫ (u, U_Y, U_{K'})` of `B × B × B`, transported
to `(u, U_Y, m)` along the unitors `λ_ u`, `λ_ (𝟙 Y)`, `ρ_ m` of the components. -/
theorem assocInvNat_pass_thd_fst :
    (assocInv X Y K ◁ (tensorIdLeft X Y m).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) m).inv) ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen u Y K').hom =
      (α_ _ _ _).hom ≫ assocInv X Y K ◁ (unitBlockMerge (u ⊗ₘ 𝟙 Y) m).hom ≫ (assocInvNat u (𝟙 Y) m).inv ≫
        (unitBlockMerge u (𝟙 Y ⊗ₘ m)).inv ▷ assocInv X' Y K' ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(U_X, U_Y, m)`, `(u, U_Y, U_{K'})`, the unit constraints outside
  have h1 : (assocInv X Y K ◁ (tensorIdLeft X Y m).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) m).inv) ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen u Y K').hom =
      (α_ _ _ _).hom ≫ assocInv X Y K ◁ ((tensorIdLeft X Y m).inv ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ≫
        (squarePaste (assocInvNat (𝟙 X) (𝟙 Y) m) (assocInvNat u (𝟙 Y) (𝟙 K'))).inv ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ ((tensorIdRight u Y K').hom ▷ assocInv X' Y K') := by
    simp only [k6Gen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocInvNat (𝟙 X) (𝟙 Y) m) (assocInvNat u (𝟙 Y) (𝟙 K'))).inv =
      assocInv X Y K ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (u ×ₘ 𝟙 Y))
            (Iso.refl (m ≫ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ m) ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K')).inv ≫
        (assocInvNat (𝟙 X ≫ u) (𝟙 Y ≫ 𝟙 Y) (m ≫ 𝟙 K')).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ u)) ((tensorFun B).mapComp (𝟙 Y ×ₘ m) (𝟙 Y ×ₘ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K'))).hom ▷ assocInv X' Y K' := by
    rw [BraidedMonoidalBicategory.assocInvNat_comp (𝟙 X) u (𝟙 Y) (𝟙 Y) m (𝟙 K')]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, U_Y, m)`, transported along the unitors of the three components
  have hN : (assocInvNat (𝟙 X ≫ u) (𝟙 Y ≫ 𝟙 Y) (m ≫ 𝟙 K')).inv =
      assocInv X Y K ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (ρ_ m).hom)) ≫
        (assocInvNat u (𝟙 Y) m).inv ≫
        ((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ρ_ m).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (m ≫ 𝟙 K'))) ≫
          (tensorFun B).map₂ ((λ_ u).inv ×ₘ 𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (m ≫ 𝟙 K')))) ▷ assocInv X' Y K' := by
    have e1 := assocInvNat_natural₁ (λ_ u).hom (𝟙 Y ≫ 𝟙 Y) (m ≫ 𝟙 K')
    have e2 := assocInvNat_natural₂ u (λ_ (𝟙 Y)).hom (m ≫ 𝟙 K')
    have e3 := assocInvNat_natural₃_weak u (𝟙 Y) (ρ_ m).hom
    have E1 : (assocInvNat (𝟙 X ≫ u) (𝟙 Y ≫ 𝟙 Y) (m ≫ 𝟙 K')).inv =
        (assocInv X Y K ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
          (assocInvNat u (𝟙 Y ≫ 𝟙 Y) (m ≫ 𝟙 K')).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (λ_ u) (Iso.refl ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (m ≫ 𝟙 K')))))
          (assocInv X' Y K')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocInvNat u (𝟙 Y ≫ 𝟙 Y) (m ≫ 𝟙 K')).inv =
        (assocInv X Y K ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
          (assocInvNat u (𝟙 Y) (m ≫ 𝟙 K')).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Y)) (Iso.refl (m ≫ 𝟙 K')))))) (assocInv X' Y K')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocInvNat u (𝟙 Y) (m ≫ 𝟙 K')).inv =
        (assocInv X Y K ◁ (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (ρ_ m).hom) ≫ (assocInvNat u (𝟙 Y) m).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (ρ_ m))))) (assocInv X' Y K')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ U_Y) ⊗ m`
  have c1 : (tensorIdLeft X Y m).inv ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (u ×ₘ 𝟙 Y)) (Iso.refl (m ≫ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ m) ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K')).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
        (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (ρ_ m).hom) =
      (unitBlockMerge (u ⊗ₘ 𝟙 Y) m).hom := by
    simp only [tensorIdLeft, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_inv, Category.assoc]
    rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ (by simp)
    show ((tensorFun B).mapId (X, Y)).inv ▷ (u ⊗ₘ 𝟙 Y) ≫ (((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (u ×ₘ 𝟙 Y)).inv ≫
        ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ≫ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ≫ 𝟙 (u ⊗ₘ 𝟙 Y)))) =
      (λ_ (u ⊗ₘ 𝟙 Y)).hom
    rw [Category.comp_id, ← PrelaxFunctor.map₂_comp]
    have hl : (tensorFun B).map₂ (λ_ (u ×ₘ 𝟙 Y)).hom =
        ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (u ×ₘ 𝟙 Y)).hom ≫ ((tensorFun B).mapId (X, Y)).hom ▷ (u ⊗ₘ 𝟙 Y) ≫
          (λ_ (u ⊗ₘ 𝟙 Y)).hom :=
      (tensorFun B).map₂_left_unitor (u ×ₘ 𝟙 Y)
    have hc : ((λ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ≫ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) = (λ_ (u ×ₘ 𝟙 Y)).hom :=
      Prod.ext (by simp) (by simp)
    rw [hc, hl]
    simp only [Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  -- (5) the constraints behind split `u ⊗ (U_Y ⊗ m)` into `(U_X ⊗ (U_Y ⊗ m)) ⊙ (u ⊗ U_{Y⊗K'})`
  have c2 : (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ρ_ m).inv)) ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (m ≫ 𝟙 K'))) ≫
        (tensorFun B).map₂ ((λ_ u).inv ×ₘ 𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (m ≫ 𝟙 K'))) ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ u)) ((tensorFun B).mapComp (𝟙 Y ×ₘ m) (𝟙 Y ×ₘ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K'))).hom ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (tensorIdRight u Y K').hom =
      (unitBlockMerge u (𝟙 Y ⊗ₘ m)).inv := by
    have nat : ((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K'))).hom ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (tensorFun B).map₂ (𝟙 u ×ₘ ((tensorFun B).mapId (Y, K')).hom) =
        (tensorFun B).map₂ ((𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) ◁ (𝟙 u ×ₘ ((tensorFun B).mapId (Y, K')).hom)) ≫
          ((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) (u ×ₘ 𝟙 (Y ⊗ K'))).hom := by
      rw [(tensorFun B).map₂_whisker_left]; simp
    have hr : (ρ_ (𝟙 Y ⊗ₘ m)).inv =
        (tensorFun B).map₂ (ρ_ (𝟙 Y ×ₘ m)).inv ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ m) (𝟙 (Y, K'))).hom ≫
          (𝟙 Y ⊗ₘ m) ◁ ((tensorFun B).mapId (Y, K')).hom := by
      rw [Cattrace.Pseudofunctor.map₂_right_unitor_inv]; simp
    simp only [unitBlockMerge, tensorIdRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext (by simp) ?_
    show (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ρ_ m).inv) ≫ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
        (𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (m ≫ 𝟙 K')) ≫ (((tensorFun B).mapComp (𝟙 Y ×ₘ m) (𝟙 Y ×ₘ 𝟙 K')).hom ≫
          (𝟙 Y ⊗ₘ m) ◁ ((tensorFun B).mapId (Y, K')).hom))) = (ρ_ (𝟙 Y ⊗ₘ m)).inv
    rw [hr, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫
        assocInv X Y K ◁ ((tensorIdLeft X Y m).inv ▷ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (u ×ₘ 𝟙 Y)) (Iso.refl (m ≫ 𝟙 K'))) ≪≫
            (tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ m) ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K')).inv ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (m ≫ 𝟙 K')) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (ρ_ m).hom)) ≫
        (assocInvNat u (𝟙 Y) m).inv ≫
        (((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ρ_ m).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (m ≫ 𝟙 K'))) ≫
          (tensorFun B).map₂ ((λ_ u).inv ×ₘ 𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (m ≫ 𝟙 K'))) ≫
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ u)) ((tensorFun B).mapComp (𝟙 Y ×ₘ m) (𝟙 Y ×ₘ 𝟙 K'))) ≪≫
            (tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K'))).hom ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (tensorIdRight u Y K').hom) ▷ assocInv X' Y K') ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (u ×ₘ 𝟙 Y)) (Iso.refl (m ≫ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ m) ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K')).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ u)) ((tensorFun B).mapComp (𝟙 Y ×ₘ m) (𝟙 Y ×ₘ 𝟙 K'))) ≪≫
            (tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ m)) (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K'))).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

end ThdFst

section FstThd

variable {X X' : B} (u : X ⟶ X') (Y : B) {K K' : B} (m : K ⟶ K')

/-- `a•` past `(u ⊗ U_Y) ⊗ U_K` (`k6Gen`) then `m` carried through `a•_{X',Y,−}` (`assocInvNat (𝟙 X') (𝟙 Y) m` with `tensorIdLeft`) is `a•` at the
box `u ⊗ (U_Y ⊗ m)`, the two factors merged in front (`blockUnitMerge (u ⊗ U_Y) m`) and split behind (`blockUnitMerge u (U_Y ⊗ m)`): the
pasting law at the composite `(u, U_Y, U_K) ≫ (U_{X'}, U_Y, m)`, transported along `ρ_ u`, `λ_ (𝟙 Y)`, `λ_ m`. -/
theorem assocInvNat_pass_fst_thd :
    (k6Gen u Y K).hom ▷ (𝟙 (X' ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        (u ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv X' Y K ◁ (tensorIdLeft X' Y m).inv ≫ (assocInvNat (𝟙 X') (𝟙 Y) m).inv) =
      (α_ _ _ _).hom ≫ assocInv X Y K ◁ (blockUnitMerge (u ⊗ₘ 𝟙 Y) m).hom ≫ (assocInvNat u (𝟙 Y) m).inv ≫
        (blockUnitMerge u (𝟙 Y ⊗ₘ m)).inv ▷ assocInv X' Y K' ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(u, U_Y, U_K)`, `(U_{X'}, U_Y, m)`, the unit constraints outside
  have h1 : (k6Gen u Y K).hom ▷ (𝟙 (X' ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        (u ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv X' Y K ◁ (tensorIdLeft X' Y m).inv ≫ (assocInvNat (𝟙 X') (𝟙 Y) m).inv) =
      (α_ _ _ _).hom ≫ assocInv X Y K ◁ (((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ◁ (tensorIdLeft X' Y m).inv) ≫
        (squarePaste (assocInvNat u (𝟙 Y) (𝟙 K)) (assocInvNat (𝟙 X') (𝟙 Y) m)).inv ≫ (α_ _ _ _).hom ≫
        (tensorIdRight u Y K).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ m)) ≫ assocInv X' Y K') := by
    have ex1 : (tensorIdRight u Y K).hom ▷ (assocInv X' Y K ≫ (𝟙 (X' ⊗ Y) ⊗ₘ m)) ≫
          (u ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv X' Y K ◁ (tensorIdLeft X' Y m).inv ≫ (assocInvNat (𝟙 X') (𝟙 Y) m).inv) =
        (u ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 K)) ◁ (assocInv X' Y K ◁ (tensorIdLeft X' Y m).inv ≫ (assocInvNat (𝟙 X') (𝟙 Y) m).inv) ≫
          (tensorIdRight u Y K).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ m)) ≫ assocInv X' Y K') :=
      (whisker_exchange _ _).symm
    have ex2 : (assocInvNat u (𝟙 Y) (𝟙 K)).inv ▷ (𝟙 (X' ⊗ Y) ⊗ₘ m) ≫
          ((u ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 K)) ≫ assocInv X' Y K) ◁ (tensorIdLeft X' Y m).inv =
        (assocInv X Y K ≫ ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K)) ◁ (tensorIdLeft X' Y m).inv ≫
          (assocInvNat u (𝟙 Y) (𝟙 K)).inv ▷ ((𝟙 X' ⊗ₘ 𝟙 Y) ⊗ₘ m) :=
      (whisker_exchange _ _).symm
    simp only [k6Gen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    calc _ = (assocInvNat u (𝟙 Y) (𝟙 K)).inv ▷ (𝟙 (X' ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
            ((tensorIdRight u Y K).hom ▷ (assocInv X' Y K ≫ (𝟙 (X' ⊗ Y) ⊗ₘ m)) ≫
              (u ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv X' Y K ◁ (tensorIdLeft X' Y m).inv ≫ (assocInvNat (𝟙 X') (𝟙 Y) m).inv)) := by
          bicategory
      _ = ((assocInvNat u (𝟙 Y) (𝟙 K)).inv ▷ (𝟙 (X' ⊗ Y) ⊗ₘ m) ≫
            ((u ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 K)) ≫ assocInv X' Y K) ◁ (tensorIdLeft X' Y m).inv) ≫ (α_ _ _ _).hom ≫
            (u ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 K)) ◁ (assocInvNat (𝟙 X') (𝟙 Y) m).inv ≫
            (tensorIdRight u Y K).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ m)) ≫ assocInv X' Y K') := by
          rw [ex1]; bicategory
      _ = _ := by rw [ex2]; bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocInvNat u (𝟙 Y) (𝟙 K)) (assocInvNat (𝟙 X') (𝟙 Y) m)).inv =
      assocInv X Y K ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y))
            (Iso.refl (𝟙 K ≫ m))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K) ((𝟙 X' ⊗ₘ 𝟙 Y) ×ₘ m)).inv ≫
        (assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ 𝟙 Y) (𝟙 K ≫ m)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 K) (𝟙 Y ×ₘ m))) ≪≫
          (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K)) (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))).hom ▷ assocInv X' Y K' := by
    rw [BraidedMonoidalBicategory.assocInvNat_comp u (𝟙 X') (𝟙 Y) (𝟙 Y) (𝟙 K) m]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, U_Y, m)`, transported along the unitors of the three components
  have hN : (assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ 𝟙 Y) (𝟙 K ≫ m)).inv =
      assocInv X Y K ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (λ_ m).hom)) ≫
        (assocInvNat u (𝟙 Y) m).inv ≫
        ((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (λ_ m).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 K ≫ m))) ≫
          (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 K ≫ m)))) ▷ assocInv X' Y K' := by
    have e1 := assocInvNat_natural₁ (ρ_ u).hom (𝟙 Y ≫ 𝟙 Y) (𝟙 K ≫ m)
    have e2 := assocInvNat_natural₂ u (λ_ (𝟙 Y)).hom (𝟙 K ≫ m)
    have e3 := assocInvNat_natural₃_weak u (𝟙 Y) (λ_ m).hom
    have E1 : (assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ 𝟙 Y) (𝟙 K ≫ m)).inv =
        (assocInv X Y K ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (assocInvNat u (𝟙 Y ≫ 𝟙 Y) (𝟙 K ≫ m)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (ρ_ u) (Iso.refl ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 K ≫ m)))))
          (assocInv X' Y K')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocInvNat u (𝟙 Y ≫ 𝟙 Y) (𝟙 K ≫ m)).inv =
        (assocInv X Y K ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (assocInvNat u (𝟙 Y) (𝟙 K ≫ m)).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Y)) (Iso.refl (𝟙 K ≫ m)))))) (assocInv X' Y K')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocInvNat u (𝟙 Y) (𝟙 K ≫ m)).inv =
        (assocInv X Y K ◁ (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (λ_ m).hom) ≫ (assocInvNat u (𝟙 Y) m).inv) ≫
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (λ_ m))))) (assocInv X' Y K')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ U_Y) ⊗ m`
  have c1 : ((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ◁ (tensorIdLeft X' Y m).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 K ≫ m))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K) ((𝟙 X' ⊗ₘ 𝟙 Y) ×ₘ m)).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
        (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (λ_ m).hom) =
      (blockUnitMerge (u ⊗ₘ 𝟙 Y) m).hom := by
    simp only [tensorIdLeft, blockUnitMerge, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
    rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ (by simp)
    show (u ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv ≫ (((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)).inv ≫
        ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ≫ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ≫ 𝟙 (u ⊗ₘ 𝟙 Y)))) =
      (ρ_ (u ⊗ₘ 𝟙 Y)).hom
    rw [Category.comp_id, ← PrelaxFunctor.map₂_comp]
    have hr : (tensorFun B).map₂ (ρ_ (u ×ₘ 𝟙 Y)).hom =
        ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).hom ≫
          (ρ_ (u ⊗ₘ 𝟙 Y)).hom :=
      (tensorFun B).map₂_right_unitor (u ×ₘ 𝟙 Y)
    have hc : ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ≫ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) = (ρ_ (u ×ₘ 𝟙 Y)).hom :=
      Prod.ext (by simp) (by simp [unitors_equal])
    rw [hc, hr]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  -- (5) the constraints behind split `u ⊗ (U_Y ⊗ m)` into `(u ⊗ U_{Y⊗K}) ⊙ (U_{X'} ⊗ (U_Y ⊗ m))`
  have c2 : (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (λ_ m).inv)) ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 K ≫ m))) ≫
        (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 K ≫ m))) ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 K) (𝟙 Y ×ₘ m))) ≪≫
          (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K)) (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))).hom ≫
        (tensorIdRight u Y K).hom ▷ (𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ m)) =
      (blockUnitMerge u (𝟙 Y ⊗ₘ m)).inv := by
    have nat : ((tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K)) (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))).hom ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ ((tensorFun B).mapId (Y, K)).hom) ▷ (𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ m)) =
        (tensorFun B).map₂ ((𝟙 u ×ₘ ((tensorFun B).mapId (Y, K)).hom) ▷ (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))) ≫
          ((tensorFun B).mapComp (u ×ₘ 𝟙 (Y ⊗ K)) (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))).hom := by
      rw [(tensorFun B).map₂_whisker_right]; simp
    have hl : (λ_ (𝟙 Y ⊗ₘ m)).inv =
        (tensorFun B).map₂ (λ_ (𝟙 Y ×ₘ m)).inv ≫ ((tensorFun B).mapComp (𝟙 (Y, K)) (𝟙 Y ×ₘ m)).hom ≫
          ((tensorFun B).mapId (Y, K)).hom ▷ (𝟙 Y ⊗ₘ m) := by
      rw [Cattrace.Pseudofunctor.map₂_left_unitor_inv]; simp
    simp only [blockUnitMerge, tensorIdRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext (by simp) ?_
    show (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (λ_ m).inv) ≫ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
        (𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 K ≫ m)) ≫ (((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 K) (𝟙 Y ×ₘ m)).hom ≫
          ((tensorFun B).mapId (Y, K)).hom ▷ (𝟙 Y ⊗ₘ m)))) = (λ_ (𝟙 Y ⊗ₘ m)).inv
    rw [hl, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫
        assocInv X Y K ◁ (((u ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ◁ (tensorIdLeft X' Y m).inv ≫
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 K ≫ m))) ≪≫
            (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K) ((𝟙 X' ⊗ₘ 𝟙 Y) ×ₘ m)).inv ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (tensorFun B).map₂ (𝟙 (u ⊗ₘ 𝟙 Y) ×ₘ (λ_ m).hom)) ≫
        (assocInvNat u (𝟙 Y) m).inv ≫
        (((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (λ_ m).inv)) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 K ≫ m))) ≫
          (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 K ≫ m))) ≫
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 K) (𝟙 Y ×ₘ m))) ≪≫
            (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K)) (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))).hom ≫
          (tensorIdRight u Y K).hom ▷ (𝟙 X' ⊗ₘ (𝟙 Y ⊗ₘ m))) ▷ assocInv X' Y K') ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 K ≫ m))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ 𝟙 K) ((𝟙 X' ⊗ₘ 𝟙 Y) ×ₘ m)).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 K) (𝟙 Y ×ₘ m))) ≪≫
            (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ 𝟙 K)) (𝟙 X' ×ₘ (𝟙 Y ⊗ₘ m))).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

end FstThd

end Cattrace.MonoidalBicategory
