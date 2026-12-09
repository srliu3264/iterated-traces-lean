import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextExtractMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingThd

/-!
# MIRROR — `a` at a box in the first and third slots (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevPastingThd` (cb55b173), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `a` at a box in the third and first slots (the pass calculus)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The pseudonaturality cell of `a` at `(u, U_Y, m)` against its two
factorizations, the mirror of `SortBotLevelsCoevPextExtract`'s `assocNat_pass_fst_snd`/`_snd_fst` with the third slot in place of the
second: `m` carried through `a_{X,Y,−}` (`assocNat (𝟙 X) (𝟙 Y) m`, the unit constraint `tensorIdRight`) then `a` past `(u ⊗ U_Y) ⊗ U`
(`k16Gen u Y K'`) is `a` at `u ⊗ (U_Y ⊗ m)` conjugated by the merges `blockUnitMerge` (`assocInvNat_pass_thd_fst`); `a` past `(u ⊗ U_Y) ⊗ U`
(`k16Gen u Y K`) then `m` carried through `a_{X',Y,−}` is the same cell conjugated by `unitBlockMerge` (`assocInvNat_pass_fst_thd`) — both from
`SlotRemovalSteps.assocInvNat_comp` (the cell at a componentwise composite of `B × B × B` as the pasting of the two, with the constraints of the
two bracketings) transported to `(u, U_Y, m)` along the unitors of the components (`assocNat_natural₃_weak`, `assocNat_natural₂`,
`assocNat_natural₁`), the constraints read as merges (the pseudofunctor unit axioms `map₂_left_unitor`, `map₂_right_unitor`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section ThdFst

variable {X X' : B} (u : X ⟶ X') (Y : B) {K K' : B} (m : K ⟶ K')

/-- Mirror of `assocInvNat_pass_thd_fst` (`SortBotLevelsCoevPastingThd`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `m` carried through `a_{X,Y,−}` (`assocNat (𝟙 X) (𝟙 Y) m` with `tensorIdRight`) then `a` past `(u ⊗ U_Y) ⊗ U_{K'}` (`k16Gen`) is `a` at the
box `u ⊗ (U_Y ⊗ m)` (`assocNat u (𝟙 Y) m`), the two factors merged in front (`blockUnitMerge (u ⊗ U_Y) m`) and split behind
(`blockUnitMerge u (U_Y ⊗ m)`): the pasting law of `assocNat` at the composite `(U_X, U_Y, m) ≫ (u, U_Y, U_{K'})` of `B × B × B`, transported
to `(u, U_Y, m)` along the unitors `λ_ u`, `λ_ (𝟙 Y)`, `ρ_ m` of the components. -/
theorem assocInvNatMirror_pass_thd_fst :
    (assoc K Y X ◁ (tensorIdRight m Y X).inv ≫ (assocNat m (𝟙 Y) (𝟙 X)).inv) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ u)) ≫ (α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (k16Gen K' Y u).hom =
      (α_ _ _ _).hom ≫ assoc K Y X ◁ (blockUnitMerge m (𝟙 Y ⊗ₘ u)).hom ≫ (assocNat m (𝟙 Y) u).inv ≫ (blockUnitMerge (m ⊗ₘ 𝟙 Y) u).inv ▷ assoc K' Y X' ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(U_X, U_Y, m)`, `(u, U_Y, U_{K'})`, the unit constraints outside
  have h1 : (assoc K Y X ◁ (tensorIdRight m Y X).inv ≫ (assocNat m (𝟙 Y) (𝟙 X)).inv) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ u)) ≫ (α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (k16Gen K' Y u).hom = (α_ _ _ _).hom ≫ assoc K Y X ◁ ((tensorIdRight m Y X).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ u))) ≫ (squarePaste (assocNat m (𝟙 Y) (𝟙 X)) (assocNat (𝟙 K') (𝟙 Y) u)).inv ≫ (α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ ((tensorIdLeft K' Y u).hom ▷ assoc K' Y X') := by
    simp only [k16Gen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocNat m (𝟙 Y) (𝟙 X)) (assocNat (𝟙 K') (𝟙 Y) u)).inv = assoc K Y X ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (m ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (𝟙 Y ×ₘ u))) ≪≫ (tensorFun B).mapComp (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (𝟙 K' ×ₘ (𝟙 Y ⊗ₘ u))).inv ≫ (assocNat (m ≫ 𝟙 K') (𝟙 Y ≫ 𝟙 Y) (𝟙 X ≫ u)).inv ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (m ×ₘ 𝟙 Y) (𝟙 K' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 X ≫ u))) ≪≫ (tensorFun B).mapComp ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ((𝟙 K' ⊗ₘ 𝟙 Y) ×ₘ u)).hom ▷ assoc K' Y X' := by
    rw [BraidedMonoidalBicategory.assocNat_comp m (𝟙 K') (𝟙 Y) (𝟙 Y) (𝟙 X) u]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, U_Y, m)`, transported along the unitors of the three components
  have hN : (assocNat (m ≫ 𝟙 K') (𝟙 Y ≫ 𝟙 Y) (𝟙 X ≫ u)).inv = assoc K Y X ◁ ((tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (λ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((ρ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u))) ≫ (assocNat m (𝟙 Y) u).inv ≫ ((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((m ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ×ₘ (λ_ u).inv)) ▷ assoc K' Y X' := by
    have e1 := assocNat_natural₃_weak (m ≫ 𝟙 K') (𝟙 Y ≫ 𝟙 Y) (λ_ u).hom
    have e2 := assocNat_natural₂ (m ≫ 𝟙 K') (λ_ (𝟙 Y)).hom u
    have e3 := assocNat_natural₁ (ρ_ m).hom (𝟙 Y) u
    have E1 : (assocNat (m ≫ 𝟙 K') (𝟙 Y ≫ 𝟙 Y) (𝟙 X ≫ u)).inv = (assoc K Y X ◁ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (λ_ u).hom)) ≫ (assocNat (m ≫ 𝟙 K') (𝟙 Y ≫ 𝟙 Y) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((m ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ 𝟙 Y))) (λ_ u))) (assoc K' Y X')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocNat (m ≫ 𝟙 K') (𝟙 Y ≫ 𝟙 Y) u).inv = (assoc K Y X ◁ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (assocNat (m ≫ 𝟙 K') (𝟙 Y) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (m ≫ 𝟙 K')) (λ_ (𝟙 Y)))) (Iso.refl u))) (assoc K' Y X')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocNat (m ≫ 𝟙 K') (𝟙 Y) u).inv = (assoc K Y X ◁ (tensorFun B).map₂ ((ρ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u)) ≫ (assocNat m (𝟙 Y) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ m) (Iso.refl (𝟙 Y)))) (Iso.refl u))) (assoc K' Y X')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ U_Y) ⊗ m`
  have c1 : (tensorIdRight m Y X).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ u)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (m ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (𝟙 Y ×ₘ u))) ≪≫ (tensorFun B).mapComp (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (𝟙 K' ×ₘ (𝟙 Y ⊗ₘ u))).inv ≫ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (λ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((ρ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u)) = (blockUnitMerge m (𝟙 Y ⊗ₘ u)).hom := by
    simp only [tensorIdRight, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_inv, Category.assoc]
    rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext (by simp) ?_
    show ((tensorFun B).mapId (Y, X)).inv ▷ (𝟙 Y ⊗ₘ u) ≫ (((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (𝟙 Y ×ₘ u)).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (λ_ u).hom) ≫ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u) ≫ 𝟙 (𝟙 Y ⊗ₘ u)))) = (λ_ (𝟙 Y ⊗ₘ u)).hom
    rw [Category.comp_id, ← PrelaxFunctor.map₂_comp]
    have hl : (tensorFun B).map₂ (λ_ (𝟙 Y ×ₘ u)).hom = ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (𝟙 Y ×ₘ u)).hom ≫ ((tensorFun B).mapId (Y, X)).hom ▷ (𝟙 Y ⊗ₘ u) ≫ (λ_ (𝟙 Y ⊗ₘ u)).hom :=
      (tensorFun B).map₂_left_unitor (𝟙 Y ×ₘ u)
    have hc : (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (λ_ u).hom) ≫ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u) = (λ_ (𝟙 Y ×ₘ u)).hom :=
      Prod.ext (by simp) (by simp)
    rw [hc, hl]
    simp only [Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  -- (5) the constraints behind split `u ⊗ (U_Y ⊗ m)` into `(U_X ⊗ (U_Y ⊗ m)) ⊙ (u ⊗ U_{Y⊗K'})`
  have c2 : (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((m ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ×ₘ (λ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (m ×ₘ 𝟙 Y) (𝟙 K' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 X ≫ u))) ≪≫ (tensorFun B).mapComp ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ((𝟙 K' ⊗ₘ 𝟙 Y) ×ₘ u)).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (tensorIdLeft K' Y u).hom = (blockUnitMerge (m ⊗ₘ 𝟙 Y) u).inv := by
    have nat : ((tensorFun B).mapComp ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ((𝟙 K' ⊗ₘ 𝟙 Y) ×ₘ u)).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (K', Y)).hom ×ₘ 𝟙 u) = (tensorFun B).map₂ (((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ◁ (((tensorFun B).mapId (K', Y)).hom ×ₘ 𝟙 u)) ≫ ((tensorFun B).mapComp ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) (𝟙 (K' ⊗ Y) ×ₘ u)).hom := by
      rw [(tensorFun B).map₂_whisker_left]; simp
    have hr : (ρ_ (m ⊗ₘ 𝟙 Y)).inv = (tensorFun B).map₂ (ρ_ (m ×ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapComp (m ×ₘ 𝟙 Y) (𝟙 (K', Y))).hom ≫ (m ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (K', Y)).hom := by
      rw [Cattrace.Pseudofunctor.map₂_right_unitor_inv]; simp
    simp only [blockUnitMerge, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext ?_ (by simp)
    show (tensorFun B).map₂ ((ρ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ≫ ((tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (λ_ (𝟙 Y)).inv) ≫ (𝟙 ((m ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ≫ (((tensorFun B).mapComp (m ×ₘ 𝟙 Y) (𝟙 K' ×ₘ 𝟙 Y)).hom ≫ (m ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (K', Y)).hom))) = (ρ_ (m ⊗ₘ 𝟙 Y)).inv
    rw [hr, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫ assoc K Y X ◁ ((tensorIdRight m Y X).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ u)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (m ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (𝟙 Y ×ₘ u))) ≪≫ (tensorFun B).mapComp (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (𝟙 K' ×ₘ (𝟙 Y ⊗ₘ u))).inv ≫ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (λ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((ρ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u))) ≫ (assocNat m (𝟙 Y) u).inv ≫ (((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (m ≫ 𝟙 K') ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((m ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ×ₘ (λ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (m ×ₘ 𝟙 Y) (𝟙 K' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 X ≫ u))) ≪≫ (tensorFun B).mapComp ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ((𝟙 K' ⊗ₘ 𝟙 Y) ×ₘ u)).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (tensorIdLeft K' Y u).hom) ▷ assoc K' Y X') ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (m ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (𝟙 Y ×ₘ u))) ≪≫ (tensorFun B).mapComp (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (𝟙 K' ×ₘ (𝟙 Y ⊗ₘ u))).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (m ×ₘ 𝟙 Y) (𝟙 K' ×ₘ 𝟙 Y)) (Iso.refl (𝟙 X ≫ u))) ≪≫ (tensorFun B).mapComp ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ((𝟙 K' ⊗ₘ 𝟙 Y) ×ₘ u)).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

end ThdFst

section FstThd

variable {X X' : B} (u : X ⟶ X') (Y : B) {K K' : B} (m : K ⟶ K')

/-- Mirror of `assocInvNat_pass_fst_thd` (`SortBotLevelsCoevPastingThd`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a` past `(u ⊗ U_Y) ⊗ U_K` (`k16Gen`) then `m` carried through `a_{X',Y,−}` (`assocNat (𝟙 X') (𝟙 Y) m` with `tensorIdRight`) is `a` at the
box `u ⊗ (U_Y ⊗ m)`, the two factors merged in front (`blockUnitMerge (u ⊗ U_Y) m`) and split behind (`blockUnitMerge u (U_Y ⊗ m)`): the
pasting law at the composite `(u, U_Y, U_K) ≫ (U_{X'}, U_Y, m)`, transported along `ρ_ u`, `λ_ (𝟙 Y)`, `λ_ m`. -/
theorem assocInvNatMirror_pass_fst_thd :
    (k16Gen K Y u).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (α_ _ _ _).hom ≫ (𝟙 (K ⊗ Y) ⊗ₘ u) ◁ (assoc K Y X' ◁ (tensorIdRight m Y X').inv ≫ (assocNat m (𝟙 Y) (𝟙 X')).inv) =
      (α_ _ _ _).hom ≫ assoc K Y X ◁ (unitBlockMerge m (𝟙 Y ⊗ₘ u)).hom ≫ (assocNat m (𝟙 Y) u).inv ≫ (unitBlockMerge (m ⊗ₘ 𝟙 Y) u).inv ▷ assoc K' Y X' ≫ (α_ _ _ _).hom := by
  -- (1) the left side is the inverse square paste of `a•`'s cells at `(u, U_Y, U_K)`, `(U_{X'}, U_Y, m)`, the unit constraints outside
  have h1 : (k16Gen K Y u).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (α_ _ _ _).hom ≫ (𝟙 (K ⊗ Y) ⊗ₘ u) ◁ (assoc K Y X' ◁ (tensorIdRight m Y X').inv ≫ (assocNat m (𝟙 Y) (𝟙 X')).inv) = (α_ _ _ _).hom ≫ assoc K Y X ◁ ((𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ u)) ◁ (tensorIdRight m Y X').inv) ≫ (squarePaste (assocNat (𝟙 K) (𝟙 Y) u) (assocNat m (𝟙 Y) (𝟙 X'))).inv ≫ (α_ _ _ _).hom ≫ (tensorIdLeft K Y u).hom ▷ (((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X') ≫ assoc K' Y X') := by
    have ex1 : (tensorIdLeft K Y u).hom ▷ (assoc K Y X' ≫ (m ⊗ₘ 𝟙 (Y ⊗ X'))) ≫ (𝟙 (K ⊗ Y) ⊗ₘ u) ◁ (assoc K Y X' ◁ (tensorIdRight m Y X').inv ≫ (assocNat m (𝟙 Y) (𝟙 X')).inv) = ((𝟙 K ⊗ₘ 𝟙 Y) ⊗ₘ u) ◁ (assoc K Y X' ◁ (tensorIdRight m Y X').inv ≫ (assocNat m (𝟙 Y) (𝟙 X')).inv) ≫ (tensorIdLeft K Y u).hom ▷ (((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X') ≫ assoc K' Y X') :=
      (whisker_exchange _ _).symm
    have ex2 : (assocNat (𝟙 K) (𝟙 Y) u).inv ▷ (m ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (((𝟙 K ⊗ₘ 𝟙 Y) ⊗ₘ u) ≫ assoc K Y X') ◁ (tensorIdRight m Y X').inv = (assoc K Y X ≫ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ u))) ◁ (tensorIdRight m Y X').inv ≫ (assocNat (𝟙 K) (𝟙 Y) u).inv ▷ (m ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X')) :=
      (whisker_exchange _ _).symm
    simp only [k16Gen, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    calc _ = (assocNat (𝟙 K) (𝟙 Y) u).inv ▷ (m ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (α_ _ _ _).hom ≫ ((tensorIdLeft K Y u).hom ▷ (assoc K Y X' ≫ (m ⊗ₘ 𝟙 (Y ⊗ X'))) ≫ (𝟙 (K ⊗ Y) ⊗ₘ u) ◁ (assoc K Y X' ◁ (tensorIdRight m Y X').inv ≫ (assocNat m (𝟙 Y) (𝟙 X')).inv)) := by
          bicategory
      _ = ((assocNat (𝟙 K) (𝟙 Y) u).inv ▷ (m ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (((𝟙 K ⊗ₘ 𝟙 Y) ⊗ₘ u) ≫ assoc K Y X') ◁ (tensorIdRight m Y X').inv) ≫ (α_ _ _ _).hom ≫ ((𝟙 K ⊗ₘ 𝟙 Y) ⊗ₘ u) ◁ (assocNat m (𝟙 Y) (𝟙 X')).inv ≫ (tensorIdLeft K Y u).hom ▷ (((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X') ≫ assoc K' Y X') := by
          rw [ex1]; bicategory
      _ = _ := by rw [ex2]; bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocNat (𝟙 K) (𝟙 Y) u) (assocNat m (𝟙 Y) (𝟙 X'))).inv = assoc K Y X ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (𝟙 Y ⊗ₘ u)) (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X'))).inv ≫ (assocNat (𝟙 K ≫ m) (𝟙 Y ≫ 𝟙 Y) (u ≫ 𝟙 X')).inv ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ 𝟙 Y) (m ×ₘ 𝟙 Y)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ 𝟙 Y) ×ₘ u) ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')).hom ▷ assoc K' Y X' := by
    rw [BraidedMonoidalBicategory.assocNat_comp (𝟙 K) m (𝟙 Y) (𝟙 Y) u (𝟙 X')]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, U_Y, m)`, transported along the unitors of the three components
  have hN : (assocNat (𝟙 K ≫ m) (𝟙 Y ≫ 𝟙 Y) (u ≫ 𝟙 X')).inv = assoc K Y X ◁ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (ρ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u))) ≫ (assocNat m (𝟙 Y) u).inv ≫ ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ×ₘ (ρ_ u).inv)) ▷ assoc K' Y X' := by
    have e1 := assocNat_natural₃_weak (𝟙 K ≫ m) (𝟙 Y ≫ 𝟙 Y) (ρ_ u).hom
    have e2 := assocNat_natural₂ (𝟙 K ≫ m) (λ_ (𝟙 Y)).hom u
    have e3 := assocNat_natural₁ (λ_ m).hom (𝟙 Y) u
    have E1 : (assocNat (𝟙 K ≫ m) (𝟙 Y ≫ 𝟙 Y) (u ≫ 𝟙 X')).inv = (assoc K Y X ◁ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (ρ_ u).hom)) ≫ (assocNat (𝟙 K ≫ m) (𝟙 Y ≫ 𝟙 Y) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((𝟙 K ≫ m) ⊗ₘ (𝟙 Y ≫ 𝟙 Y))) (ρ_ u))) (assoc K' Y X')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E2 : (assocNat (𝟙 K ≫ m) (𝟙 Y ≫ 𝟙 Y) u).inv = (assoc K Y X ◁ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (assocNat (𝟙 K ≫ m) (𝟙 Y) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) (λ_ (𝟙 Y)))) (Iso.refl u))) (assoc K' Y X')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have E3 : (assocNat (𝟙 K ≫ m) (𝟙 Y) u).inv = (assoc K Y X ◁ (tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u)) ≫ (assocNat m (𝟙 Y) u).inv) ≫ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ m) (Iso.refl (𝟙 Y)))) (Iso.refl u))) (assoc K' Y X')).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, ← e3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [E1, E2, E3]
    simp only [whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- (4) the constraints in front merge the two factors into `(u ⊗ U_Y) ⊗ m`
  have c1 : (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ u)) ◁ (tensorIdRight m Y X').inv ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (𝟙 Y ⊗ₘ u)) (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X'))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (ρ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u)) = (unitBlockMerge m (𝟙 Y ⊗ₘ u)).hom := by
    simp only [tensorIdRight, unitBlockMerge, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext (by simp) ?_
    show (𝟙 Y ⊗ₘ u) ◁ ((tensorFun B).mapId (Y, X')).inv ≫ (((tensorFun B).mapComp (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ 𝟙 X')).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (ρ_ u).hom) ≫ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u) ≫ 𝟙 (𝟙 Y ⊗ₘ u)))) = (ρ_ (𝟙 Y ⊗ₘ u)).hom
    rw [Category.comp_id, ← PrelaxFunctor.map₂_comp]
    have hr : (tensorFun B).map₂ (ρ_ (𝟙 Y ×ₘ u)).hom = ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ 𝟙 X')).hom ≫ (𝟙 Y ⊗ₘ u) ◁ ((tensorFun B).mapId (Y, X')).hom ≫ (ρ_ (𝟙 Y ⊗ₘ u)).hom :=
      (tensorFun B).map₂_right_unitor (𝟙 Y ×ₘ u)
    have hc : (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (ρ_ u).hom) ≫ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u) = (ρ_ (𝟙 Y ×ₘ u)).hom :=
      Prod.ext (by simp [unitors_equal]) (by simp)
    rw [hc, hr]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  -- (5) the constraints behind split `u ⊗ (U_Y ⊗ m)` into `(u ⊗ U_{Y⊗K}) ⊙ (U_{X'} ⊗ (U_Y ⊗ m))`
  have c2 : (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ×ₘ (ρ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ 𝟙 Y) (m ×ₘ 𝟙 Y)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ 𝟙 Y) ×ₘ u) ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')).hom ≫ (tensorIdLeft K Y u).hom ▷ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X') = (unitBlockMerge (m ⊗ₘ 𝟙 Y) u).inv := by
    have nat : ((tensorFun B).mapComp ((𝟙 K ⊗ₘ 𝟙 Y) ×ₘ u) ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')).hom ≫ (tensorFun B).map₂ (((tensorFun B).mapId (K, Y)).hom ×ₘ 𝟙 u) ▷ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X') = (tensorFun B).map₂ ((((tensorFun B).mapId (K, Y)).hom ×ₘ 𝟙 u) ▷ ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')) ≫ ((tensorFun B).mapComp (𝟙 (K ⊗ Y) ×ₘ u) ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')).hom := by
      rw [(tensorFun B).map₂_whisker_right]; simp
    have hl : (λ_ (m ⊗ₘ 𝟙 Y)).inv = (tensorFun B).map₂ (λ_ (m ×ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapComp (𝟙 (K, Y)) (m ×ₘ 𝟙 Y)).hom ≫ ((tensorFun B).mapId (K, Y)).hom ▷ (m ⊗ₘ 𝟙 Y) := by
      rw [Cattrace.Pseudofunctor.map₂_left_unitor_inv]; simp
    simp only [unitBlockMerge, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext ?_ (by simp)
    show (tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (λ_ (𝟙 Y)).inv) ≫ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ≫ (((tensorFun B).mapComp (𝟙 K ×ₘ 𝟙 Y) (m ×ₘ 𝟙 Y)).hom ≫ ((tensorFun B).mapId (K, Y)).hom ▷ (m ⊗ₘ 𝟙 Y)))) = (λ_ (m ⊗ₘ 𝟙 Y)).inv
    rw [hl, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).hom ≫ assoc K Y X ◁ ((𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ u)) ◁ (tensorIdRight m Y X').inv ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (𝟙 Y ⊗ₘ u)) (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X'))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ 𝟙 Y) ×ₘ (ρ_ u).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ u))) ≫ (assocNat m (𝟙 Y) u).inv ≫ (((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (𝟙 Y ≫ 𝟙 Y)) ×ₘ (ρ_ u).inv) ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ 𝟙 Y) (m ×ₘ 𝟙 Y)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ 𝟙 Y) ×ₘ u) ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')).hom ≫ (tensorIdLeft K Y u).hom ▷ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X')) ▷ assoc K' Y X') ≫ (α_ _ _ _).hom := by
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (𝟙 Y ⊗ₘ u)) (m ×ₘ (𝟙 Y ⊗ₘ 𝟙 X'))).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ 𝟙 Y) (m ×ₘ 𝟙 Y)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ 𝟙 Y) ×ₘ u) ((m ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X')).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2]

end FstThd

end Cattrace.MonoidalBicategory
