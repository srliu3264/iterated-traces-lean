import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# `a` at a two-slot composite box, and `coevExtractMirror` as the prefix extraction (brick (A°) of G1°)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su), step (A°): the mirror, under the design's dictionary (CANONICAL_FORMS.md
v3.4, md5 aab8048c, §5), of lv's `SortBotLevelsCoevPextExtract` (682a13bd), generated from the landed text by
`gen/gen_lv.py` (statements and proofs by the token mirror: `assocInvNat_comp ↦ assocNat_comp`, `assocInvNat_natural₁/₂/₃_weak ↦
assocNat_natural₃_weak/₂/₁` (the slots reversed), `k6Gen ↦ k16Gen`, `k8Gen ↦ k8MirrorGen`, `k3Gen ↦ k3MirrorGen`, `tensorIdRight ↦ tensorIdLeft`,
`unitBlockMerge ↔ blockUnitMerge`, the two components of every product swapped). The pseudonaturality cell of `a` at the box `v ⊗ u`
(`assocNat (𝟙 W) v u`) against its two factorizations (`assocNat_pass_fst_snd`, `assocNat_pass_snd_fst`), hence **(A2°)**
`assocNat_pass_interchange`. The prose of the declaration docstrings is lv's read through the name dictionary.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section TwoSlot

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {P P' Q Q' W : B} (u : P ⟶ P') (v : Q ⟶ Q')

/-- Mirror of `assocInvNat_pass_fst_snd` (`SortBotLevelsCoevPextExtract`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a` past `(u ⊗ U_Q) ⊗ 1_W` (`k16Gen`) then past `(U_{P'} ⊗ v) ⊗ 1_W` (`k8MirrorGen`) is `a` at the box `u ⊗ v` (`assocNat u v (𝟙 W)`), the two
factors merged in front (`tensorLeftComp`, `blockUnitMerge u v`) and split behind (`blockUnitMerge u (v ⊗ 1_W)`): the pasting law of
`assocNat` at the composite `(u, U_Q, U_W) ≫ (U_{P'}, v, U_W)` of `B × B × B`, transported to `(u, v, U_W)` along the unitors `ρ_ u`,
`λ_ v`, `λ_ (𝟙 W)` of the components. -/
@[reassoc]
theorem assocNat_pass_fst_snd :
    (k16Gen W Q u).hom ▷ (𝟙 W ⊗ₘ (v ⊗ₘ 𝟙 P')) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ Q) ⊗ₘ u) ◁ (k8MirrorGen W v P').hom =
      (α_ _ _ _).hom ≫ assoc W Q P ◁ ((tensorLeftComp W (𝟙 Q ⊗ₘ u) (v ⊗ₘ 𝟙 P')).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (unitBlockMerge v u).hom)) ≫ (assocNat (𝟙 W) v u).inv ≫ (unitBlockMerge (𝟙 W ⊗ₘ v) u).inv ▷ assoc W Q' P' ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(u, U_Q, U_W)`, `(U_{P'}, v, U_W)`, the unit constraint moved behind
  have h1 : (k16Gen W Q u).hom ▷ (𝟙 W ⊗ₘ (v ⊗ₘ 𝟙 P')) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ Q) ⊗ₘ u) ◁ (k8MirrorGen W v P').hom = (α_ _ _ _).hom ≫ (squarePaste (assocNat (𝟙 W) (𝟙 Q) u) (assocNat (𝟙 W) v (𝟙 P'))).inv ≫ (α_ _ _ _).hom ≫ (tensorIdLeft W Q u).hom ▷ (((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P') ≫ assoc W Q' P') := by
    have ex : (tensorIdLeft W Q u).hom ▷ (assoc W Q P' ≫ (𝟙 W ⊗ₘ (v ⊗ₘ 𝟙 P'))) ≫ (𝟙 (W ⊗ Q) ⊗ₘ u) ◁ (assocNat (𝟙 W) v (𝟙 P')).inv = ((𝟙 W ⊗ₘ 𝟙 Q) ⊗ₘ u) ◁ (assocNat (𝟙 W) v (𝟙 P')).inv ≫ (tensorIdLeft W Q u).hom ▷ (((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P') ≫ assoc W Q' P') :=
      (whisker_exchange _ _).symm
    simp only [k16Gen, k8MirrorGen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    calc _ = (assocNat (𝟙 W) (𝟙 Q) u).inv ▷ (𝟙 W ⊗ₘ (v ⊗ₘ 𝟙 P')) ≫ (α_ _ _ _).hom ≫ ((tensorIdLeft W Q u).hom ▷ (assoc W Q P' ≫ (𝟙 W ⊗ₘ (v ⊗ₘ 𝟙 P'))) ≫ (𝟙 (W ⊗ Q) ⊗ₘ u) ◁ (assocNat (𝟙 W) v (𝟙 P')).inv) := by bicategory
      _ = _ := by rw [ex]; bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocNat (𝟙 W) (𝟙 Q) u) (assocNat (𝟙 W) v (𝟙 P'))).inv = assoc W Q P ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (𝟙 Q ×ₘ u) (v ×ₘ 𝟙 P'))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (𝟙 Q ⊗ₘ u)) (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P'))).inv ≫ (assocNat (𝟙 W ≫ 𝟙 W) (𝟙 Q ≫ v) (u ≫ 𝟙 P')).inv ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 Q) (𝟙 W ×ₘ v)) (Iso.refl (u ≫ 𝟙 P'))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ 𝟙 Q) ×ₘ u) ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')).hom ▷ assoc W Q' P' := by
    rw [BraidedMonoidalBicategory.assocNat_comp (𝟙 W) (𝟙 W) (𝟙 Q) v u (𝟙 P')]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, v, U_W)`, transported along the unitors of the three components
  have hN : (assocNat (𝟙 W ≫ 𝟙 W) (𝟙 Q ≫ v) (u ≫ 𝟙 P')).inv = assoc W Q P ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Q ≫ v) ×ₘ (ρ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u))) ≫ (assocNat (𝟙 W) v u).inv ≫ ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 v) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (λ_ v).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (𝟙 Q ≫ v)) ×ₘ (ρ_ u).inv)) ▷ assoc W Q' P' := by
    have e1 := assocNat_natural₃_weak (𝟙 W ≫ 𝟙 W) (𝟙 Q ≫ v) (ρ_ u).hom
    have e2 := assocNat_natural₂ (𝟙 W ≫ 𝟙 W) (λ_ v).hom u
    have e3 := assocNat_natural₁ (λ_ (𝟙 W)).hom v u
    have E1 : (assocNat (𝟙 W ≫ 𝟙 W) (𝟙 Q ≫ v) (u ≫ 𝟙 P')).inv = (assoc W Q P ◁ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Q ≫ v) ×ₘ (ρ_ u).hom)) ≫ (assocNat (𝟙 W ≫ 𝟙 W) (𝟙 Q ≫ v) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((𝟙 W ≫ 𝟙 W) ⊗ₘ (𝟙 Q ≫ v))) (ρ_ u))) (assoc W Q' P')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocNat (𝟙 W ≫ 𝟙 W) (𝟙 Q ≫ v) u).inv = (assoc W Q P ◁ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 u)) ≫ (assocNat (𝟙 W ≫ 𝟙 W) v u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) (λ_ v))) (Iso.refl u))) (assoc W Q' P')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocNat (𝟙 W ≫ 𝟙 W) v u).inv = (assoc W Q P ◁ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u)) ≫ (assocNat (𝟙 W) v u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)) (Iso.refl v))) (Iso.refl u))) (assoc W Q' P')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ v) ⊗ 1_W`
  have c1 : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (𝟙 Q ×ₘ u) (v ×ₘ 𝟙 P'))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (𝟙 Q ⊗ₘ u)) (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P'))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Q ≫ v) ×ₘ (ρ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u)) = (tensorLeftComp W (𝟙 Q ⊗ₘ u) (v ⊗ₘ 𝟙 P')).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (unitBlockMerge v u).hom) := by
    simp only [tensorLeftComp, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by
        show ((tensorFun B).mapComp (𝟙 Q ×ₘ u) (v ×ₘ 𝟙 P')).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 Q ≫ v) ×ₘ (ρ_ u).hom) ≫ ((tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 u) ≫ 𝟙 (v ⊗ₘ u))) = 𝟙 ((𝟙 Q ⊗ₘ u) ≫ (v ⊗ₘ 𝟙 P')) ≫ (((tensorFun B).mapComp (𝟙 Q ×ₘ u) (v ×ₘ 𝟙 P')).inv ≫ (tensorFun B).map₂ ((λ_ v).hom ×ₘ (ρ_ u).hom))
        rw [Category.comp_id, Category.id_comp, ← PrelaxFunctor.map₂_comp]
        congr 2
        exact Prod.ext (by simp) (by simp))
  -- (5) the constraints behind split `u ⊗ (v ⊗ 1_W)` into `(u ⊗ U_{Q⊗W}) ⊙ (U_{P'} ⊗ (v ⊗ 1_W))`
  have c2 : (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 v) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (λ_ v).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (𝟙 Q ≫ v)) ×ₘ (ρ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 Q) (𝟙 W ×ₘ v)) (Iso.refl (u ≫ 𝟙 P'))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ 𝟙 Q) ×ₘ u) ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')).hom ≫ (tensorIdLeft W Q u).hom ▷ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P') = (unitBlockMerge (𝟙 W ⊗ₘ v) u).inv := by
    have nat : ((tensorFun B).mapComp ((𝟙 W ⊗ₘ 𝟙 Q) ×ₘ u) ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')).hom ≫ (tensorFun B).map₂ (((tensorFun B).mapId (W, Q)).hom ×ₘ 𝟙 u) ▷ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P') = (tensorFun B).map₂ ((((tensorFun B).mapId (W, Q)).hom ×ₘ 𝟙 u) ▷ ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')) ≫ ((tensorFun B).mapComp (𝟙 (W ⊗ Q) ×ₘ u) ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')).hom := by
      rw [(tensorFun B).map₂_whisker_right]; simp
    have hl : (λ_ (𝟙 W ⊗ₘ v)).inv = (tensorFun B).map₂ (λ_ (𝟙 W ×ₘ v)).inv ≫ ((tensorFun B).mapComp (𝟙 (W, Q)) (𝟙 W ×ₘ v)).hom ≫ ((tensorFun B).mapId (W, Q)).hom ▷ (𝟙 W ⊗ₘ v) := by
      rw [Cattrace.Pseudofunctor.map₂_left_unitor_inv]; simp
    simp only [unitBlockMerge, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext ?_ (by simp)
    show (tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 v) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (λ_ v).inv) ≫ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (𝟙 Q ≫ v)) ≫ (((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 Q) (𝟙 W ×ₘ v)).hom ≫ ((tensorFun B).mapId (W, Q)).hom ▷ (𝟙 W ⊗ₘ v)))) = (λ_ (𝟙 W ⊗ₘ v)).inv
    rw [hl, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫ assoc W Q P ◁ (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (𝟙 Q ×ₘ u) (v ×ₘ 𝟙 P'))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (𝟙 Q ⊗ₘ u)) (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P'))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Q ≫ v) ×ₘ (ρ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((λ_ v).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u))) ≫ (assocNat (𝟙 W) v u).inv ≫ (((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 v) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (λ_ v).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (𝟙 Q ≫ v)) ×ₘ (ρ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 Q) (𝟙 W ×ₘ v)) (Iso.refl (u ≫ 𝟙 P'))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ 𝟙 Q) ×ₘ u) ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')).hom ≫ (tensorIdLeft W Q u).hom ▷ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P')) ▷ assoc W Q' P') ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (𝟙 Q ×ₘ u) (v ×ₘ 𝟙 P'))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (𝟙 Q ⊗ₘ u)) (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P'))).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 Q) (𝟙 W ×ₘ v)) (Iso.refl (u ≫ 𝟙 P'))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ 𝟙 Q) ×ₘ u) ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P')).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

/-- Mirror of `assocInvNat_pass_snd_fst` (`SortBotLevelsCoevPextExtract`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a` past `(U_P ⊗ v) ⊗ 1_W` (`k8MirrorGen`) then past `(u ⊗ U_{Q'}) ⊗ 1_W` (`k16Gen`) is `a` at the box `u ⊗ v`, the two factors merged in front
(`tensorLeftComp`, `unitBlockMerge u v`) and split behind (`unitBlockMerge u (v ⊗ 1_W)`): the pasting law at the composite
`(U_P, v, U_W) ≫ (u, U_{Q'}, U_W)`, transported along `λ_ u`, `ρ_ v`, `λ_ (𝟙 W)`. -/
@[reassoc]
theorem assocNat_pass_snd_fst :
    (k8MirrorGen W v P).hom ▷ (𝟙 W ⊗ₘ (𝟙 Q' ⊗ₘ u)) ≫ (α_ _ _ _).hom ≫ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P) ◁ (k16Gen W Q' u).hom =
      (α_ _ _ _).hom ≫ assoc W Q P ◁ ((tensorLeftComp W (v ⊗ₘ 𝟙 P) (𝟙 Q' ⊗ₘ u)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockUnitMerge v u).hom)) ≫ (assocNat (𝟙 W) v u).inv ≫ (blockUnitMerge (𝟙 W ⊗ₘ v) u).inv ▷ assoc W Q' P' ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(U_P, v, U_W)`, `(u, U_{Q'}, U_W)`, the unit constraint behind
  have h1 : (k8MirrorGen W v P).hom ▷ (𝟙 W ⊗ₘ (𝟙 Q' ⊗ₘ u)) ≫ (α_ _ _ _).hom ≫ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P) ◁ (k16Gen W Q' u).hom = (α_ _ _ _).hom ≫ (squarePaste (assocNat (𝟙 W) v (𝟙 P)) (assocNat (𝟙 W) (𝟙 Q') u)).inv ≫ (α_ _ _ _).hom ≫ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P) ◁ ((tensorIdLeft W Q' u).hom ▷ assoc W Q' P') := by
    simp only [k16Gen, k8MirrorGen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocNat (𝟙 W) v (𝟙 P)) (assocNat (𝟙 W) (𝟙 Q') u)).inv = assoc W Q P ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (v ×ₘ 𝟙 P) (𝟙 Q' ×ₘ u))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P)) (𝟙 W ×ₘ (𝟙 Q' ⊗ₘ u))).inv ≫ (assocNat (𝟙 W ≫ 𝟙 W) (v ≫ 𝟙 Q') (𝟙 P ≫ u)).inv ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ v) (𝟙 W ×ₘ 𝟙 Q')) (Iso.refl (𝟙 P ≫ u))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) ((𝟙 W ⊗ₘ 𝟙 Q') ×ₘ u)).hom ▷ assoc W Q' P' := by
    rw [BraidedMonoidalBicategory.assocNat_comp (𝟙 W) (𝟙 W) v (𝟙 Q') (𝟙 P) u]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, v, U_W)`, transported along the unitors `λ_ u`, `ρ_ v`, `ρ_ (𝟙 W)`
  have hN : (assocNat (𝟙 W ≫ 𝟙 W) (v ≫ 𝟙 Q') (𝟙 P ≫ u)).inv = assoc W Q P ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Q') ×ₘ (λ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((ρ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u))) ≫ (assocNat (𝟙 W) v u).inv ≫ ((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ (𝟙 W)).inv ×ₘ 𝟙 v) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (ρ_ v).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (v ≫ 𝟙 Q')) ×ₘ (λ_ u).inv)) ▷ assoc W Q' P' := by
    have e1 := assocNat_natural₃_weak (𝟙 W ≫ 𝟙 W) (v ≫ 𝟙 Q') (λ_ u).hom
    have e2 := assocNat_natural₂ (𝟙 W ≫ 𝟙 W) (ρ_ v).hom u
    have e3 := assocNat_natural₁ (ρ_ (𝟙 W)).hom v u
    have E1 : (assocNat (𝟙 W ≫ 𝟙 W) (v ≫ 𝟙 Q') (𝟙 P ≫ u)).inv = (assoc W Q P ◁ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Q') ×ₘ (λ_ u).hom)) ≫ (assocNat (𝟙 W ≫ 𝟙 W) (v ≫ 𝟙 Q') u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((𝟙 W ≫ 𝟙 W) ⊗ₘ (v ≫ 𝟙 Q'))) (λ_ u))) (assoc W Q' P')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocNat (𝟙 W ≫ 𝟙 W) (v ≫ 𝟙 Q') u).inv = (assoc W Q P ◁ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 u)) ≫ (assocNat (𝟙 W ≫ 𝟙 W) v u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) (ρ_ v))) (Iso.refl u))) (assoc W Q' P')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocNat (𝟙 W ≫ 𝟙 W) v u).inv = (assoc W Q P ◁ (tensorFun B).map₂ ((ρ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u)) ≫ (assocNat (𝟙 W) v u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W)) (Iso.refl v))) (Iso.refl u))) (assoc W Q' P')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ v) ⊗ 1_W` (the unitors of `𝟙 W` agreeing)
  have c1 : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (v ×ₘ 𝟙 P) (𝟙 Q' ×ₘ u))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P)) (𝟙 W ×ₘ (𝟙 Q' ⊗ₘ u))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Q') ×ₘ (λ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((ρ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u)) = (tensorLeftComp W (v ⊗ₘ 𝟙 P) (𝟙 Q' ⊗ₘ u)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockUnitMerge v u).hom) := by
    simp only [tensorLeftComp, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp [unitors_equal]) (by
        show ((tensorFun B).mapComp (v ×ₘ 𝟙 P) (𝟙 Q' ×ₘ u)).inv ≫ ((tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Q') ×ₘ (λ_ u).hom) ≫ ((tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 u) ≫ 𝟙 (v ⊗ₘ u))) = 𝟙 ((v ⊗ₘ 𝟙 P) ≫ (𝟙 Q' ⊗ₘ u)) ≫ (((tensorFun B).mapComp (v ×ₘ 𝟙 P) (𝟙 Q' ×ₘ u)).inv ≫ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ (λ_ u).hom))
        rw [Category.comp_id, Category.id_comp, ← PrelaxFunctor.map₂_comp]
        congr 2
        exact Prod.ext (by simp) (by simp))
  -- (5) the constraints behind split `u ⊗ (v ⊗ 1_W)` into `(U_P ⊗ (v ⊗ 1_W)) ⊙ (u ⊗ U_{Q'⊗W})`
  have c2 : (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ (𝟙 W)).inv ×ₘ 𝟙 v) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (ρ_ v).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (v ≫ 𝟙 Q')) ×ₘ (λ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ v) (𝟙 W ×ₘ 𝟙 Q')) (Iso.refl (𝟙 P ≫ u))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) ((𝟙 W ⊗ₘ 𝟙 Q') ×ₘ u)).hom ≫ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P) ◁ (tensorIdLeft W Q' u).hom = (blockUnitMerge (𝟙 W ⊗ₘ v) u).inv := by
    have nat : ((tensorFun B).mapComp ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) ((𝟙 W ⊗ₘ 𝟙 Q') ×ₘ u)).hom ≫ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (W, Q')).hom ×ₘ 𝟙 u) = (tensorFun B).map₂ (((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) ◁ (((tensorFun B).mapId (W, Q')).hom ×ₘ 𝟙 u)) ≫ ((tensorFun B).mapComp ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) (𝟙 (W ⊗ Q') ×ₘ u)).hom := by
      rw [(tensorFun B).map₂_whisker_left]; simp
    have hr : (ρ_ (𝟙 W ⊗ₘ v)).inv = (tensorFun B).map₂ (ρ_ (𝟙 W ×ₘ v)).inv ≫ ((tensorFun B).mapComp (𝟙 W ×ₘ v) (𝟙 (W, Q'))).hom ≫ (𝟙 W ⊗ₘ v) ◁ ((tensorFun B).mapId (W, Q')).hom := by
      rw [Cattrace.Pseudofunctor.map₂_right_unitor_inv]; simp
    simp only [blockUnitMerge, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext ?_ (by simp)
    show (tensorFun B).map₂ ((ρ_ (𝟙 W)).inv ×ₘ 𝟙 v) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (ρ_ v).inv) ≫ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (v ≫ 𝟙 Q')) ≫ (((tensorFun B).mapComp (𝟙 W ×ₘ v) (𝟙 W ×ₘ 𝟙 Q')).hom ≫ (𝟙 W ⊗ₘ v) ◁ ((tensorFun B).mapId (W, Q')).hom))) = (ρ_ (𝟙 W ⊗ₘ v)).inv
    rw [hr, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫ assoc W Q P ◁ (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (v ×ₘ 𝟙 P) (𝟙 Q' ×ₘ u))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P)) (𝟙 W ×ₘ (𝟙 Q' ⊗ₘ u))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Q') ×ₘ (λ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (tensorFun B).map₂ ((ρ_ v).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((ρ_ (𝟙 W)).hom ×ₘ 𝟙 (v ⊗ₘ u))) ≫ (assocNat (𝟙 W) v u).inv ≫ (((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ (𝟙 W)).inv ×ₘ 𝟙 v) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (ρ_ v).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 W ≫ 𝟙 W) ⊗ₘ (v ≫ 𝟙 Q')) ×ₘ (λ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ v) (𝟙 W ×ₘ 𝟙 Q')) (Iso.refl (𝟙 P ≫ u))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) ((𝟙 W ⊗ₘ 𝟙 Q') ×ₘ u)).hom ≫ ((𝟙 W ⊗ₘ v) ⊗ₘ 𝟙 P) ◁ (tensorIdLeft W Q' u).hom) ▷ assoc W Q' P') ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W ≫ 𝟙 W)) ((tensorFun B).mapComp (v ×ₘ 𝟙 P) (𝟙 Q' ×ₘ u))) ≪≫ (tensorFun B).mapComp (𝟙 W ×ₘ (v ⊗ₘ 𝟙 P)) (𝟙 W ×ₘ (𝟙 Q' ⊗ₘ u))).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 W ×ₘ v) (𝟙 W ×ₘ 𝟙 Q')) (Iso.refl (𝟙 P ≫ u))) ≪≫ (tensorFun B).mapComp ((𝟙 W ⊗ₘ v) ×ₘ 𝟙 P) ((𝟙 W ⊗ₘ 𝟙 Q') ×ₘ u)).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

end TwoSlot

section A2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {A A' X Y W : B} (C : unitObj B ⟶ A' ⊗ A) (f : X ⟶ Y)

/-- Mirror of `assocInvNat_pass_interchange` (`SortBotLevelsCoevPextExtract`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(A2)** `a` passing the two-factor box `(U_I ⊗ f) ⊙ (C ⊗ U_Y)` under `− ⊗ 1_W`: interchanging the factors first (`k3MirrorGen`), then `a` past
`C ⊗ U_X` (`k16Gen`) and past `U_{A⊗A'} ⊗ f` (`k8MirrorGen`), equals `a` past `U_I ⊗ f` (`k8MirrorGen`), past `C ⊗ U_Y` (`k16Gen`), then the interchange of
`C` with `f ⊗ 1_W` (`blockInterchange`): both are `a` at `C ⊗ f` conjugated by the merge `unitBlockMerge C f` in front and the split
`blockUnitMerge C (f ⊗ 1_W)` behind (`assocNat_pass_fst_snd`, `assocNat_pass_snd_fst`, the two merges of `blockInterchange` cancelling). -/
theorem assocNat_pass_interchange :
    assoc W X (unitObj B) ◁ (k3MirrorGen W C f).hom ≫ (α_ _ _ _).inv ≫ (k16Gen W X C).hom ▷ (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ X) ⊗ₘ C) ◁ (k8MirrorGen W f (A' ⊗ A)).hom =
      (α_ _ _ _).inv ≫ (k8MirrorGen W f (unitObj B)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (α_ _ _ _).hom ≫ ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 W ⊗ₘ f) C).inv ▷ assoc W Y (A' ⊗ A) ≫ (α_ _ _ _).hom := by
  rw [assocNat_pass_fst_snd C f, assocNat_pass_snd_fst_assoc C f]
  have e1 : (k3MirrorGen W C f).hom ≫ (tensorLeftComp W (𝟙 X ⊗ₘ C) (f ⊗ₘ 𝟙 (A' ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (unitBlockMerge f C).hom) = (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ C)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockUnitMerge f C).hom) := by
    simp only [k3MirrorGen, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp [blockInterchange])
  have e2 : (blockUnitMerge (𝟙 W ⊗ₘ f) C).inv ≫ (blockInterchange (𝟙 W ⊗ₘ f) C).inv = (unitBlockMerge (𝟙 W ⊗ₘ f) C).inv := by
    simp only [blockInterchange, Iso.inv_hom_id_assoc, Iso.trans_inv, Iso.symm_inv]
  calc _ = assoc W X (unitObj B) ◁ ((k3MirrorGen W C f).hom ≫ (tensorLeftComp W (𝟙 X ⊗ₘ C) (f ⊗ₘ 𝟙 (A' ⊗ A))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (unitBlockMerge f C).hom)) ≫ (assocNat (𝟙 W) f C).inv ≫ (unitBlockMerge (𝟙 W ⊗ₘ f) C).inv ▷ assoc W Y (A' ⊗ A) ≫ (α_ _ _ _).hom := by
        bicategory
    _ = assoc W X (unitObj B) ◁ ((tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ C)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockUnitMerge f C).hom)) ≫ (assocNat (𝟙 W) f C).inv ≫ ((blockUnitMerge (𝟙 W ⊗ₘ f) C).inv ≫ (blockInterchange (𝟙 W ⊗ₘ f) C).inv) ▷ assoc W Y (A' ⊗ A) ≫ (α_ _ _ _).hom := by
        rw [e1, e2]
    _ = _ := by bicategory

end A2

end Cattrace.MonoidalBicategory
