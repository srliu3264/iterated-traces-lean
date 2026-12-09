import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural

/-!
# Two pasting laws of `a•`'s pseudonaturality: slots (2, 3) and (1 3, 2) (G1, step (E), B345; for G3 by the text protocol)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The pseudonaturality cell `assocInvNat f g h` of the inverse
associator `a•` at a letter `(f, g, h)` of `B × B × B` is compatible with composition (`assocInvNat_comp`, SlotRemovalSteps.lean 1497): at a
composite letter it is the square paste of the cells at the factors, conjugated by the compositors of `⊗ ∘ (1 × ⊗)` and `⊗ ∘ (⊗ × 1)`. The
two laws here are the two instances the box brick needs, written with the named tensorator cells and the unit constraints instead of the raw
compositors, in the style of `SortBotLevelsCoevPextExtract.assocInvNat_pass_fst_snd` (slots (1, 2)) and
`SortBotLevelsCoevPastingThd.assocInvNat_pass_thd_fst`, `assocInvNat_pass_fst_thd` (slots (1, 3)):
* `assocInvNat_pass_snd_thd`: `(U_Z, v, U_K)` then `(U_Z, U_{Y'}, m)` make `(U_Z, v, m)` (slots 2 and 3);
* `assocInvNat_pass_fstthd_snd`: `(u, U_Y, w)` then `(U_{X'}, v, U_{K'})` make `(u, v, w)` (slots 1 and 3, then slot 2).
Source: Campbell–Ponto, proof of Proposition 6.11 (the a•-bookkeeping of the "nested coevaluation extraction").
Proofs: `assocInvNat_pass_snd_thd` by G3's hand DS, `assocInvNat_pass_fstthd_snd` by G3's hand UE (2026-11-15, text protocol;
statements by lv).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section SndThd

variable (Z : B) {Y Y' K K' : B} (v : Y ⟶ Y') (m : K ⟶ K')

/-- **Pasting of `a•`'s cells in slots 2 and 3.** Both sides are 2-cells
`(U_Z ⊗ (v ⊗ U_K)) ⊙ a•_{Z,Y',K} ⊙ (U_{Z⊗Y'} ⊗ m) ⟹ a•_{Z,Y,K} ⊙ ((U_Z ⊗ v) ⊗ m)`.
Left: `a•` passes the slot letter `U_Z ⊗ (v ⊗ U_K)` (`k8Gen Z v K`, inverted: `assocInvNat (𝟙 Z) v (𝟙 K)`), then the two letters
`(U_Z ⊗ v) ⊗ U_K` and `U_{Z⊗Y'} ⊗ m` merge (`blockUnitMerge (𝟙 Z ⊗ₘ v) m`).
Right: `m` is carried into the slot through `a•` (`tensorIdLeft Z Y' m`, `assocInvNat (𝟙 Z) (𝟙 Y') m` inverted), the two slot letters merge
(`tensorLeftComp Z`, i.e. `(tensorLeft Z).mapComp` inverted, then `blockUnitMerge v m` in the slot), and `a•` passes the merged letter `U_Z ⊗ (v ⊗ m)` (`assocInvNat (𝟙 Z) v m`).
PROOF (natural language): `assocInvNat_comp (𝟙 Z) (𝟙 Z) v (𝟙 Y') (𝟙 K) m` writes `assocInvNat (𝟙 Z ≫ 𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)` as the
compositor of `⊗ ∘ (1 × ⊗)` at the two letters, the square paste of `assocInvNat (𝟙 Z) v (𝟙 K)` and `assocInvNat (𝟙 Z) (𝟙 Y') m`
(`squarePaste_hom`), and the inverse compositor of `⊗ ∘ (⊗ × 1)`. Transport the three composites to `𝟙 Z`, `v`, `m` by the naturality of
`assocInvNat` in its three 1-cells (`assocInvNat_natural₁`, `assocInvNat_natural₂`, `assocInvNat_natural₃_weak`) at the unitors
`(λ_ (𝟙 Z)).hom`, `(ρ_ v).hom`, `(λ_ m).hom`, so that the merged cell is `assocInvNat (𝟙 Z) v m`. The front compositor becomes
`tensorLeftComp Z (v ⊗ₘ 𝟙 K) (𝟙 Y' ⊗ₘ m)` followed by `⊗` applied to `(𝟙 (𝟙 Z), blockUnitMerge v m)` (unfold `blockUnitMerge`,
`tensorLeftComp`: `mapComp` of `tensorFun` at `(𝟙 Z, v ⊗ₘ 𝟙 K), (𝟙 Z, 𝟙 Y' ⊗ₘ m)` and at `(v, 𝟙 K), (𝟙 Y', m)`, with
`map₂_left_unitor`/`map₂_right_unitor` for the unitors of `B × B`, `Prod.ext` on the components); the back compositor becomes
`blockUnitMerge (𝟙 Z ⊗ₘ v) m` after the unit constraint `tensorIdLeft Z Y' m` (the pair `(𝟙 Z ⊗ₘ 𝟙 Y', m)` read as `(𝟙 (Z ⊗ Y'), m)`,
`tensorFun.mapId`). Finally regroup with `whisker_exchange` and the associators of `B` (`bicategory`). The same derivation, slots (1, 2),
is `SortBotLevelsCoevPextExtract.assocInvNat_pass_fst_snd` (h1 square paste, hSP via `assocInvNat_comp`, hN transport, c1/c2 compositors). -/
theorem assocInvNat_pass_snd_thd :
    (α_ _ _ _).inv ≫ (k8Gen Z v K).inv ▷ (𝟙 (Z ⊗ Y') ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        assocInv Z Y K ◁ (blockUnitMerge (𝟙 Z ⊗ₘ v) m).hom =
      (𝟙 Z ⊗ₘ (v ⊗ₘ 𝟙 K)) ◁ (assocInv Z Y' K ◁ (tensorIdLeft Z Y' m).inv ≫ (assocInvNat (𝟙 Z) (𝟙 Y') m).inv) ≫ (α_ _ _ _).inv ≫
        ((tensorLeftComp Z (v ⊗ₘ 𝟙 K) (𝟙 Y' ⊗ₘ m)).hom ≫
          (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ (blockUnitMerge v m).hom : (𝟙 Z ×ₘ ((v ⊗ₘ 𝟙 K) ≫ (𝟙 Y' ⊗ₘ m))) ⟶ (𝟙 Z ×ₘ (v ⊗ₘ m))))) ▷
          assocInv Z Y' K' ≫
        (assocInvNat (𝟙 Z) v m).hom := by
  -- (0) the two cells of the right side that face the left one (`m` into the slot through `a•`, the unit constraint) are an
  --     isomorphism: cancel it, so that the right side begins at the tensorator and the left side carries both `a•`-cells
  rw [← cancel_epi ((𝟙 Z ⊗ₘ (v ⊗ₘ 𝟙 K)) ◁
    ((assocInvNat (𝟙 Z) (𝟙 Y') m).hom ≫ assocInv Z Y' K ◁ (tensorIdLeft Z Y' m).hom))]
  conv_rhs => rw [← Category.assoc, ← whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    whiskerLeft_id, Category.id_comp]
  -- (1) the left side, so preceded, is the square paste of `a•`'s cells at `(U_Z, v, U_K)`, `(U_Z, U_{Y'}, m)`, the unit
  --     constraint moved behind (one `whisker_exchange`)
  have h1 : (𝟙 Z ⊗ₘ (v ⊗ₘ 𝟙 K)) ◁ ((assocInvNat (𝟙 Z) (𝟙 Y') m).hom ≫ assocInv Z Y' K ◁ (tensorIdLeft Z Y' m).hom) ≫
        (α_ _ _ _).inv ≫ (k8Gen Z v K).inv ▷ (𝟙 (Z ⊗ Y') ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        assocInv Z Y K ◁ (blockUnitMerge (𝟙 Z ⊗ₘ v) m).hom =
      (α_ _ _ _).inv ≫ (squarePaste (assocInvNat (𝟙 Z) v (𝟙 K)) (assocInvNat (𝟙 Z) (𝟙 Y') m)).hom ≫
        assocInv Z Y K ◁ (((𝟙 Z ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorIdLeft Z Y' m).hom ≫ (blockUnitMerge (𝟙 Z ⊗ₘ v) m).hom) := by
    have ex : ((𝟙 Z ⊗ₘ (v ⊗ₘ 𝟙 K)) ≫ assocInv Z Y' K) ◁ (tensorIdLeft Z Y' m).hom ≫
          (assocInvNat (𝟙 Z) v (𝟙 K)).hom ▷ (𝟙 (Z ⊗ Y') ⊗ₘ m) =
        (assocInvNat (𝟙 Z) v (𝟙 K)).hom ▷ ((𝟙 Z ⊗ₘ 𝟙 Y') ⊗ₘ m) ≫
          (assocInv Z Y K ≫ ((𝟙 Z ⊗ₘ v) ⊗ₘ 𝟙 K)) ◁ (tensorIdLeft Z Y' m).hom :=
      whisker_exchange _ _
    simp only [k8Gen, squarePaste_hom, Iso.symm_inv, whiskerLeft_comp, Category.assoc]
    calc _ = (𝟙 Z ⊗ₘ (v ⊗ₘ 𝟙 K)) ◁ (assocInvNat (𝟙 Z) (𝟙 Y') m).hom ≫ (α_ _ _ _).inv ≫
            (((𝟙 Z ⊗ₘ (v ⊗ₘ 𝟙 K)) ≫ assocInv Z Y' K) ◁ (tensorIdLeft Z Y' m).hom ≫
              (assocInvNat (𝟙 Z) v (𝟙 K)).hom ▷ (𝟙 (Z ⊗ Y') ⊗ₘ m)) ≫
            (α_ _ _ _).hom ≫ assocInv Z Y K ◁ (blockUnitMerge (𝟙 Z ⊗ₘ v) m).hom := by bicategory
      _ = _ := by rw [ex]; bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocInvNat (𝟙 Z) v (𝟙 K)) (assocInvNat (𝟙 Z) (𝟙 Y') m)).hom =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z ≫ 𝟙 Z)) ((tensorFun B).mapComp (v ×ₘ 𝟙 K) (𝟙 Y' ×ₘ m))) ≪≫
          (tensorFun B).mapComp (𝟙 Z ×ₘ (v ⊗ₘ 𝟙 K)) (𝟙 Z ×ₘ (𝟙 Y' ⊗ₘ m))).inv ▷ assocInv Z Y' K' ≫
        (assocInvNat (𝟙 Z ≫ 𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)).hom ≫
        assocInv Z Y K ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (𝟙 Z ×ₘ 𝟙 Y'))
            (Iso.refl (𝟙 K ≫ m))) ≪≫
          (tensorFun B).mapComp ((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) ((𝟙 Z ⊗ₘ 𝟙 Y') ×ₘ m)).hom := by
    rw [BraidedMonoidalBicategory.assocInvNat_comp (𝟙 Z) (𝟙 Z) v (𝟙 Y') (𝟙 K) m]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
      Category.comp_id]
  -- (3) the cell at the composite is the cell at `(U_Z, v, m)`, transported along the unitors of the three components
  have hN : (assocInvNat (𝟙 Z ≫ 𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)).hom =
      ((tensorFun B).map₂ ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 ((v ≫ 𝟙 Y') ⊗ₘ (𝟙 K ≫ m))) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 (𝟙 K ≫ m))) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ m).hom))) ▷ assocInv Z Y' K' ≫
        (assocInvNat (𝟙 Z) v m).hom ≫
        assocInv Z Y K ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z ⊗ₘ v) ×ₘ (λ_ m).inv) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (ρ_ v).inv) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (v ≫ 𝟙 Y')) ×ₘ 𝟙 (𝟙 K ≫ m))) := by
    have e1 := assocInvNat_natural₁ (λ_ (𝟙 Z)).hom (v ≫ 𝟙 Y') (𝟙 K ≫ m)
    have e2 := assocInvNat_natural₂ (𝟙 Z) (ρ_ v).hom (𝟙 K ≫ m)
    have e3 := assocInvNat_natural₃_weak (𝟙 Z) v (λ_ m).hom
    have E1 : (assocInvNat (𝟙 Z ≫ 𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)).hom =
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)) (Iso.refl ((v ≫ 𝟙 Y') ⊗ₘ (𝟙 K ≫ m)))))
          (assocInv Z Y' K')).hom ≫
        (assocInvNat (𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)).hom ≫
        (whiskerLeftIso (assocInv Z Y K) ((tensorFun B).map₂Iso (Iso.prod
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)) (Iso.refl (v ≫ 𝟙 Y')))) (Iso.refl (𝟙 K ≫ m))))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e1.symm
    have E2 : (assocInvNat (𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)).hom =
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z))
          ((tensorFun B).map₂Iso (Iso.prod (ρ_ v) (Iso.refl (𝟙 K ≫ m)))))) (assocInv Z Y' K')).hom ≫
        (assocInvNat (𝟙 Z) v (𝟙 K ≫ m)).hom ≫
        (whiskerLeftIso (assocInv Z Y K) ((tensorFun B).map₂Iso (Iso.prod
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) (ρ_ v))) (Iso.refl (𝟙 K ≫ m))))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e2.symm
    have E3 : (assocInvNat (𝟙 Z) v (𝟙 K ≫ m)).hom =
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl v) (λ_ m))))) (assocInv Z Y' K')).hom ≫
        (assocInvNat (𝟙 Z) v m).hom ≫
        (whiskerLeftIso (assocInv Z Y K) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z ⊗ₘ v)) (λ_ m)))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e3.symm
    rw [E1, E2, E3]
    simp only [whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
      Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  -- (4) the constraints in front merge the two slot letters into `U_Z ⊗ (v ⊗ m)`: `tensorLeftComp`, then `blockUnitMerge v m` in the slot
  have c1 : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z ≫ 𝟙 Z)) ((tensorFun B).mapComp (v ×ₘ 𝟙 K) (𝟙 Y' ×ₘ m))) ≪≫
          (tensorFun B).mapComp (𝟙 Z ×ₘ (v ⊗ₘ 𝟙 K)) (𝟙 Z ×ₘ (𝟙 Y' ⊗ₘ m))).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 ((v ≫ 𝟙 Y') ⊗ₘ (𝟙 K ≫ m))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 (𝟙 K ≫ m))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ m).hom)) =
      (tensorLeftComp Z (v ⊗ₘ 𝟙 K) (𝟙 Y' ⊗ₘ m)).hom ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ (blockUnitMerge v m).hom :
          (𝟙 Z ×ₘ ((v ⊗ₘ 𝟙 K) ≫ (𝟙 Y' ⊗ₘ m))) ⟶ (𝟙 Z ×ₘ (v ⊗ₘ m)))) := by
    simp only [tensorLeftComp, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext (by simp) ?_
    show ((tensorFun B).mapComp (v ×ₘ 𝟙 K) (𝟙 Y' ×ₘ m)).inv ≫ (𝟙 ((tensorFun B).map ((v ×ₘ 𝟙 K) ≫ (𝟙 Y' ×ₘ m))) ≫
        ((tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 (𝟙 K ≫ m)) ≫ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ m).hom))) =
      𝟙 ((v ⊗ₘ 𝟙 K) ≫ (𝟙 Y' ⊗ₘ m)) ≫ (((tensorFun B).mapComp (v ×ₘ 𝟙 K) (𝟙 Y' ×ₘ m)).inv ≫
        (tensorFun B).map₂ ((ρ_ v).hom ×ₘ (λ_ m).hom))
    rw [Category.id_comp, Category.id_comp, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  -- (5) the constraints behind split `(U_Z ⊗ v) ⊗ m` into `((U_Z ⊗ v) ⊗ U_K) ⊙ (U_{Z⊗Y'} ⊗ m)`: `blockUnitMerge (𝟙 Z ⊗ₘ v) m` inverted,
  --     after the unit constraint `tensorIdLeft`
  have c2 : (tensorFun B).map₂ (𝟙 (𝟙 Z ⊗ₘ v) ×ₘ (λ_ m).inv) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (ρ_ v).inv) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (v ≫ 𝟙 Y')) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (𝟙 Z ×ₘ 𝟙 Y')) (Iso.refl (𝟙 K ≫ m))) ≪≫
          (tensorFun B).mapComp ((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) ((𝟙 Z ⊗ₘ 𝟙 Y') ×ₘ m)).hom ≫
        ((𝟙 Z ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorIdLeft Z Y' m).hom =
      (blockUnitMerge (𝟙 Z ⊗ₘ v) m).inv := by
    have nat : ((tensorFun B).mapComp ((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) ((𝟙 Z ⊗ₘ 𝟙 Y') ×ₘ m)).hom ≫
          ((𝟙 Z ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (Z, Y')).hom ×ₘ 𝟙 m) =
        (tensorFun B).map₂ (((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) ◁ (((tensorFun B).mapId (Z, Y')).hom ×ₘ 𝟙 m)) ≫
          ((tensorFun B).mapComp ((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) (𝟙 (Z ⊗ Y') ×ₘ m)).hom := by
      rw [(tensorFun B).map₂_whisker_left]; simp
    have hr : (ρ_ (𝟙 Z ⊗ₘ v)).inv =
        (tensorFun B).map₂ (ρ_ (𝟙 Z ×ₘ v)).inv ≫ ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (𝟙 (Z, Y'))).hom ≫
          (𝟙 Z ⊗ₘ v) ◁ ((tensorFun B).mapId (Z, Y')).hom := by
      rw [Cattrace.Pseudofunctor.map₂_right_unitor_inv]; simp
    simp only [blockUnitMerge, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext ?_ (by simp)
    show 𝟙 (𝟙 Z ⊗ₘ v) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (ρ_ v).inv) ≫
        ((tensorFun B).map₂ ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (v ≫ 𝟙 Y')) ≫
          (((tensorFun B).mapComp (𝟙 Z ×ₘ v) (𝟙 Z ×ₘ 𝟙 Y')).hom ≫ (𝟙 Z ⊗ₘ v) ◁ ((tensorFun B).mapId (Z, Y')).hom))) =
      (ρ_ (𝟙 Z ⊗ₘ v)).inv
    rw [hr, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp [unitors_inv_equal]) (by simp)
  -- (6) assemble: regroup the constraints to the two named cells
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).inv ≫
        (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z ≫ 𝟙 Z)) ((tensorFun B).mapComp (v ×ₘ 𝟙 K) (𝟙 Y' ×ₘ m))) ≪≫
            (tensorFun B).mapComp (𝟙 Z ×ₘ (v ⊗ₘ 𝟙 K)) (𝟙 Z ×ₘ (𝟙 Y' ⊗ₘ m))).inv ≫
          (tensorFun B).map₂ ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 ((v ≫ 𝟙 Y') ⊗ₘ (𝟙 K ≫ m))) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 (𝟙 K ≫ m))) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (λ_ m).hom))) ▷ assocInv Z Y' K' ≫
        (assocInvNat (𝟙 Z) v m).hom ≫
        assocInv Z Y K ◁ (((tensorFun B).map₂ (𝟙 (𝟙 Z ⊗ₘ v) ×ₘ (λ_ m).inv) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (ρ_ v).inv) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (v ≫ 𝟙 Y')) ×ₘ 𝟙 (𝟙 K ≫ m)) ≫
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (𝟙 Z ×ₘ 𝟙 Y')) (Iso.refl (𝟙 K ≫ m))) ≪≫
            (tensorFun B).mapComp ((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) ((𝟙 Z ⊗ₘ 𝟙 Y') ×ₘ m)).hom ≫
          ((𝟙 Z ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorIdLeft Z Y' m).hom) ≫ (blockUnitMerge (𝟙 Z ⊗ₘ v) m).hom) := by
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z ≫ 𝟙 Z)) ((tensorFun B).mapComp (v ×ₘ 𝟙 K) (𝟙 Y' ×ₘ m))) ≪≫
            (tensorFun B).mapComp (𝟙 Z ×ₘ (v ⊗ₘ 𝟙 K)) (𝟙 Z ×ₘ (𝟙 Y' ⊗ₘ m))).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (𝟙 Z ×ₘ 𝟙 Y')) (Iso.refl (𝟙 K ≫ m))) ≪≫
            (tensorFun B).mapComp ((𝟙 Z ⊗ₘ v) ×ₘ 𝟙 K) ((𝟙 Z ⊗ₘ 𝟙 Y') ×ₘ m)).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end SndThd

section FstThdSnd

variable {X X' Y Y' K K' : B} (u : X ⟶ X') (v : Y ⟶ Y') (w : K ⟶ K')

/-- **Pasting of `a•`'s cells in slots 1 and 3, then slot 2.** Both sides are 2-cells
`(u ⊗ (U_Y ⊗ w)) ⊙ (U_{X'} ⊗ (v ⊗ U_{K'})) ⊙ a•_{X',Y',K'} ⟹ a•_{X,Y,K} ⊙ ((u ⊗ v) ⊗ w)`.
Left: `a•` passes the slot letter `U_{X'} ⊗ (v ⊗ U_{K'})` (`k8Gen X' v K'` inverted), then the letter `u ⊗ (U_Y ⊗ w)`
(`assocInvNat u (𝟙 Y) w`), and the two letters `(u ⊗ U_Y) ⊗ w`, `(U_{X'} ⊗ v) ⊗ U_{K'}` merge (`compTensorRightId`, `blockUnitMerge u v`
in the first factor).
Right: the two letters merge first (`compTensorLeftId`, `unitBlockMerge v w` in the second factor) and `a•` passes `u ⊗ (v ⊗ w)`
(`assocInvNat u v w`).
PROOF (natural language): `assocInvNat_comp u (𝟙 X') (𝟙 Y) v w (𝟙 K')` writes `assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ v) (w ≫ 𝟙 K')` as the
compositor of `⊗ ∘ (1 × ⊗)` at the letters `(u, 𝟙 Y, w)`, `(𝟙 X', v, 𝟙 K')`, the square paste of `assocInvNat u (𝟙 Y) w` and
`assocInvNat (𝟙 X') v (𝟙 K')` (`squarePaste_hom`; the second cell is `(k8Gen X' v K').inv`), and the inverse compositor of `⊗ ∘ (⊗ × 1)`.
Transport the composites `u ≫ 𝟙 X'`, `𝟙 Y ≫ v`, `w ≫ 𝟙 K'` to `u`, `v`, `w` by `assocInvNat_natural₁`, `assocInvNat_natural₂`,
`assocInvNat_natural₃_weak` at `(ρ_ u).hom`, `(λ_ v).hom`, `(ρ_ w).hom`. The front compositor (`mapComp` of `tensorFun` at
`(u, 𝟙 Y ⊗ₘ w), (𝟙 X', v ⊗ₘ 𝟙 K')` and at `(𝟙 Y, w), (v, 𝟙 K')`, with the unitors) is `compTensorLeftId u (𝟙 Y ⊗ₘ w) (v ⊗ₘ 𝟙 K')`
followed by `⊗` applied to `(𝟙 u, unitBlockMerge v w)`; the back compositor (at `(u ⊗ₘ 𝟙 Y, w), (𝟙 X' ⊗ₘ v, 𝟙 K')` and at
`(u, 𝟙 Y), (𝟙 X', v)`) is `compTensorRightId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)` followed by `⊗` applied to `(blockUnitMerge u v, 𝟙 w)` (unfold
`compTensorLeftId`, `compTensorRightId`, `unitBlockMerge`, `blockUnitMerge`; `map₂_left_unitor`/`map₂_right_unitor`, `Prod.ext` on the
components). Regroup with the associators of `B` (`bicategory`). Same pattern as `SortBotLevelsCoevPextExtract.assocInvNat_pass_fst_snd`. -/
theorem assocInvNat_pass_fstthd_snd :
    (u ⊗ₘ (𝟙 Y ⊗ₘ w)) ◁ (k8Gen X' v K').inv ≫ (α_ _ _ _).inv ≫
        (assocInvNat u (𝟙 Y) w).hom ▷ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 K') ≫ (α_ _ _ _).hom ≫
        assocInv X Y K ◁ ((compTensorRightId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 w)) =
      (α_ _ _ _).inv ≫
        ((compTensorLeftId u (𝟙 Y ⊗ₘ w) (v ⊗ₘ 𝟙 K')).hom ≫ (tensorFun B).map₂ (𝟙 u ×ₘ (unitBlockMerge v w).hom)) ▷
          assocInv X' Y' K' ≫
        (assocInvNat u v w).hom := by
  -- (1) the left side is the square paste of `a•`'s cells at `(u, U_Y, w)`, `(U_{X'}, v, U_{K'})`, followed by the merge behind
  have h1 : (u ⊗ₘ (𝟙 Y ⊗ₘ w)) ◁ (k8Gen X' v K').inv ≫ (α_ _ _ _).inv ≫
        (assocInvNat u (𝟙 Y) w).hom ▷ ((𝟙 X' ⊗ₘ v) ⊗ₘ 𝟙 K') ≫ (α_ _ _ _).hom ≫
        assocInv X Y K ◁ ((compTensorRightId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 w)) =
      (α_ _ _ _).inv ≫ (squarePaste (assocInvNat u (𝟙 Y) w) (assocInvNat (𝟙 X') v (𝟙 K'))).hom ≫
        assocInv X Y K ◁ ((compTensorRightId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 w)) := by
    simp only [k8Gen, Iso.symm_inv, squarePaste_hom, Category.assoc, Iso.inv_hom_id_assoc]
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the compositors of the two bracketings
  have hSP : (squarePaste (assocInvNat u (𝟙 Y) w) (assocInvNat (𝟙 X') v (𝟙 K'))).hom =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ w) (v ×ₘ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ w)) (𝟙 X' ×ₘ (v ⊗ₘ 𝟙 K'))).inv ▷ assocInv X' Y' K' ≫
        (assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ v) (w ≫ 𝟙 K')).hom ≫
        assocInv X Y K ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ v))
            (Iso.refl (w ≫ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ w) ((𝟙 X' ⊗ₘ v) ×ₘ 𝟙 K')).hom := by
    rw [BraidedMonoidalBicategory.assocInvNat_comp u (𝟙 X') (𝟙 Y) v w (𝟙 K')]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
      comp_whiskerRight, whiskerLeft_comp, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
      Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, v, w)`, transported along the unitors `ρ_ u`, `λ_ v`, `ρ_ w` of the components
  have hN : (assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ v) (w ≫ 𝟙 K')).hom =
      (tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 ((𝟙 Y ≫ v) ⊗ₘ (w ≫ 𝟙 K'))) ▷ assocInv X' Y' K' ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 (w ≫ 𝟙 K'))) ▷ assocInv X' Y' K' ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ w).hom)) ▷ assocInv X' Y' K' ≫
        (assocInvNat u v w).hom ≫
        assocInv X Y K ◁ (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ w).inv) ≫
        assocInv X Y K ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).inv) ×ₘ 𝟙 (w ≫ 𝟙 K')) ≫
        assocInv X Y K ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 (𝟙 Y ≫ v)) ×ₘ 𝟙 (w ≫ 𝟙 K')) := by
    have e1 := assocInvNat_natural₁ (ρ_ u).hom (𝟙 Y ≫ v) (w ≫ 𝟙 K')
    have e2 := assocInvNat_natural₂ u (λ_ v).hom (w ≫ 𝟙 K')
    have e3 := assocInvNat_natural₃_weak u v (ρ_ w).hom
    have E1 : (assocInvNat (u ≫ 𝟙 X') (𝟙 Y ≫ v) (w ≫ 𝟙 K')).hom =
        ((tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 ((𝟙 Y ≫ v) ⊗ₘ (w ≫ 𝟙 K'))) ▷ assocInv X' Y' K' ≫
          (assocInvNat u (𝟙 Y ≫ v) (w ≫ 𝟙 K')).hom) ≫
        (whiskerLeftIso (assocInv X Y K) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ u)
          (Iso.refl (𝟙 Y ≫ v)))) (Iso.refl (w ≫ 𝟙 K'))))).inv := by
      rw [Iso.eq_comp_inv, e1]; rfl
    have E2 : (assocInvNat u (𝟙 Y ≫ v) (w ≫ 𝟙 K')).hom =
        ((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 (w ≫ 𝟙 K'))) ▷ assocInv X' Y' K' ≫
          (assocInvNat u v (w ≫ 𝟙 K')).hom) ≫
        (whiskerLeftIso (assocInv X Y K) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u)
          (λ_ v))) (Iso.refl (w ≫ 𝟙 K'))))).inv := by
      rw [Iso.eq_comp_inv, e2]; rfl
    have E3 : (assocInvNat u v (w ≫ 𝟙 K')).hom =
        ((tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ w).hom)) ▷ assocInv X' Y' K' ≫
          (assocInvNat u v w).hom) ≫
        (whiskerLeftIso (assocInv X Y K) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ⊗ₘ v)) (ρ_ w)))).inv := by
      rw [Iso.eq_comp_inv, e3]; rfl
    rw [E1, E2, E3]
    simp only [whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  -- (4) the compositor in front, with the unit transports, is `compTensorLeftId` followed by `⊗` applied to `(𝟙 u, unitBlockMerge v w)`
  have c1 : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ w) (v ×ₘ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ w)) (𝟙 X' ×ₘ (v ⊗ₘ 𝟙 K'))).inv ≫
        (tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 ((𝟙 Y ≫ v) ⊗ₘ (w ≫ 𝟙 K'))) ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 (w ≫ 𝟙 K'))) ≫
        (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ w).hom)) =
      (compTensorLeftId u (𝟙 Y ⊗ₘ w) (v ⊗ₘ 𝟙 K')).hom ≫ (tensorFun B).map₂ (𝟙 u ×ₘ (unitBlockMerge v w).hom) := by
    simp only [compTensorLeftId, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 1
    refine congrArg (tensorFun B).map₂ (Prod.ext (by simp) ?_)
    show ((tensorFun B).mapComp (𝟙 Y ×ₘ w) (v ×ₘ 𝟙 K')).inv ≫ 𝟙 ((𝟙 Y ≫ v) ⊗ₘ (w ≫ 𝟙 K')) ≫
        (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 (w ≫ 𝟙 K')) ≫ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ w).hom) =
      𝟙 ((𝟙 Y ⊗ₘ w) ≫ (v ⊗ₘ 𝟙 K')) ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ w) (v ×ₘ 𝟙 K')).inv ≫
        (tensorFun B).map₂ ((λ_ v).hom ×ₘ (ρ_ w).hom)
    erw [Category.id_comp, Category.id_comp]
    rw [← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  -- (5) the compositor behind, with the unit transports, cancels against `compTensorRightId` and `⊗` applied to `(blockUnitMerge u v, 𝟙 w)`
  have c2 : (tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ w).inv) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).inv) ×ₘ 𝟙 (w ≫ 𝟙 K')) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 (𝟙 Y ≫ v)) ×ₘ 𝟙 (w ≫ 𝟙 K')) ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ v)) (Iso.refl (w ≫ 𝟙 K'))) ≪≫
          (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ w) ((𝟙 X' ⊗ₘ v) ×ₘ 𝟙 K')).hom ≫
        (compTensorRightId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 w) =
      𝟙 ((u ⊗ₘ v) ⊗ₘ w) := by
    simp only [compTensorRightId, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    refine Eq.trans (congrArg (tensorFun B).map₂ ?_) ((tensorFun B).map₂_id _)
    refine Prod.ext ?_ (by simp)
    show 𝟙 (u ⊗ₘ v) ≫ (tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).inv) ≫ (tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 (𝟙 Y ≫ v)) ≫
        ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ v)).hom ≫ 𝟙 ((u ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ v)) ≫
        (((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ v)).inv ≫ (tensorFun B).map₂ ((ρ_ u).hom ×ₘ (λ_ v).hom)) =
      𝟙 (u ⊗ₘ v)
    simp only [Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    exact Eq.trans (congrArg (tensorFun B).map₂ (Prod.ext (by simp) (by simp))) ((tensorFun B).map₂_id _)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).inv ≫
        (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (u ≫ 𝟙 X')) ((tensorFun B).mapComp (𝟙 Y ×ₘ w) (v ×ₘ 𝟙 K'))) ≪≫
            (tensorFun B).mapComp (u ×ₘ (𝟙 Y ⊗ₘ w)) (𝟙 X' ×ₘ (v ⊗ₘ 𝟙 K'))).inv ≫
          (tensorFun B).map₂ ((ρ_ u).hom ×ₘ 𝟙 ((𝟙 Y ≫ v) ⊗ₘ (w ≫ 𝟙 K'))) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 (w ≫ 𝟙 K'))) ≫
          (tensorFun B).map₂ (𝟙 u ×ₘ (tensorFun B).map₂ (𝟙 v ×ₘ (ρ_ w).hom))) ▷ assocInv X' Y' K' ≫
        (assocInvNat u v w).hom ≫
        assocInv X Y K ◁ ((tensorFun B).map₂ (𝟙 (u ⊗ₘ v) ×ₘ (ρ_ w).inv) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 u ×ₘ (λ_ v).inv) ×ₘ 𝟙 (w ≫ 𝟙 K')) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ u).inv ×ₘ 𝟙 (𝟙 Y ≫ v)) ×ₘ 𝟙 (w ≫ 𝟙 K')) ≫
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ v)) (Iso.refl (w ≫ 𝟙 K'))) ≪≫
            (tensorFun B).mapComp ((u ⊗ₘ 𝟙 Y) ×ₘ w) ((𝟙 X' ⊗ₘ v) ×ₘ 𝟙 K')).hom ≫
          (compTensorRightId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 w)) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [c1, c2, whiskerLeft_id, Category.comp_id]

end FstThdSnd

end Cattrace.MonoidalBicategory
