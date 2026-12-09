import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingSndThd

/-!
# MIRROR — Two pasting laws of `a`'s pseudonaturality: slots (2, 3) and (1 3, 2) (G1, step (E), B345; for G3 by the text protocol)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevPastingSndThd` (92d905a5), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; two pasting laws of `a`'s pseudonaturality, slots (2, 1) and (3 1, 2) (the mirror of lv's (2, 3) and (1 3, 2) for `a•`)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The pseudonaturality cell `assocNat f g h` of the inverse
associator `a` at a letter `(f, g, h)` of `B × B × B` is compatible with composition (`assocInvNat_comp`, SlotRemovalSteps.lean 1497): at a
composite letter it is the square paste of the cells at the factors, conjugated by the compositors of `⊗ ∘ (1 × ⊗)` and `⊗ ∘ (⊗ × 1)`. The
two laws here are the two instances the box brick needs, written with the named tensorator cells and the unit constraints instead of the raw
compositors, in the style of `SortBotLevelsCoevPextExtract.assocInvNat_pass_fst_snd` (slots (1, 2)) and
`SortBotLevelsCoevPastingThd.assocInvNat_pass_thd_fst`, `assocInvNat_pass_fst_thd` (slots (1, 3)):
* `assocInvNat_pass_snd_thd`: `(U_Z, v, U_K)` then `(U_Z, U_{Y'}, m)` make `(U_Z, v, m)` (slots 2 and 3);
* `assocInvNat_pass_fstthd_snd`: `(u, U_Y, w)` then `(U_{X'}, v, U_{K'})` make `(u, v, w)` (slots 1 and 3, then slot 2).
Source: Campbell–Ponto, proof of Proposition 6.11 (the a-bookkeeping of the "nested coevaluation extraction").
Proofs: `assocInvNat_pass_snd_thd` by G3's hand DS, `assocInvNat_pass_fstthd_snd` by G3's hand UE (2026-11-15, text protocol;
statements by lv).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section SndThd

variable (Z : B) {Y Y' K K' : B} (v : Y ⟶ Y') (m : K ⟶ K')

/-- Mirror of `assocInvNat_pass_snd_thd` (`SortBotLevelsCoevPastingSndThd`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **Pasting of `a`'s cells in slots 2 and 3.** Both sides are 2-cells
`(U_Z ⊗ (v ⊗ U_K)) ⊙ a_{Z,Y',K} ⊙ (U_{Z⊗Y'} ⊗ m) ⟹ a_{Z,Y,K} ⊙ ((U_Z ⊗ v) ⊗ m)`.
Left: `a` passes the slot letter `U_Z ⊗ (v ⊗ U_K)` (`k8MirrorGen Z v K`, inverted: `assocNat (𝟙 Z) v (𝟙 K)`), then the two letters
`(U_Z ⊗ v) ⊗ U_K` and `U_{Z⊗Y'} ⊗ m` merge (`blockUnitMerge (𝟙 Z ⊗ₘ v) m`).
Right: `m` is carried into the slot through `a` (`tensorIdRight Z Y' m`, `assocNat (𝟙 Z) (𝟙 Y') m` inverted), the two slot letters merge
(`tensorLeftComp Z`, i.e. `(tensorRight Z).mapComp` inverted, then `blockUnitMerge v m` in the slot), and `a` passes the merged letter `U_Z ⊗ (v ⊗ m)` (`assocNat (𝟙 Z) v m`).
PROOF (natural language): `assocInvNat_comp (𝟙 Z) (𝟙 Z) v (𝟙 Y') (𝟙 K) m` writes `assocNat (𝟙 Z ≫ 𝟙 Z) (v ≫ 𝟙 Y') (𝟙 K ≫ m)` as the
compositor of `⊗ ∘ (1 × ⊗)` at the two letters, the square paste of `assocNat (𝟙 Z) v (𝟙 K)` and `assocNat (𝟙 Z) (𝟙 Y') m`
(`squarePaste_hom`), and the inverse compositor of `⊗ ∘ (⊗ × 1)`. Transport the three composites to `𝟙 Z`, `v`, `m` by the naturality of
`assocNat` in its three 1-cells (`assocNat_natural₃_weak`, `assocNat_natural₂`, `assocNat_natural₁`) at the unitors
`(λ_ (𝟙 Z)).hom`, `(ρ_ v).hom`, `(λ_ m).hom`, so that the merged cell is `assocNat (𝟙 Z) v m`. The front compositor becomes
`tensorLeftComp Z (v ⊗ₘ 𝟙 K) (𝟙 Y' ⊗ₘ m)` followed by `⊗` applied to `(𝟙 (𝟙 Z), blockUnitMerge v m)` (unfold `blockUnitMerge`,
`tensorLeftComp`: `mapComp` of `tensorFun` at `(𝟙 Z, v ⊗ₘ 𝟙 K), (𝟙 Z, 𝟙 Y' ⊗ₘ m)` and at `(v, 𝟙 K), (𝟙 Y', m)`, with
`map₂_left_unitor`/`map₂_right_unitor` for the unitors of `B × B`, `Prod.ext` on the components); the back compositor becomes
`blockUnitMerge (𝟙 Z ⊗ₘ v) m` after the unit constraint `tensorIdRight Z Y' m` (the pair `(𝟙 Z ⊗ₘ 𝟙 Y', m)` read as `(𝟙 (Z ⊗ Y'), m)`,
`tensorFun.mapId`). Finally regroup with `whisker_exchange` and the associators of `B` (`bicategory`). The same derivation, slots (1, 2),
is `SortBotLevelsCoevPextExtract.assocInvNat_pass_fst_snd` (h1 square paste, hSP via `assocInvNat_comp`, hN transport, c1/c2 compositors). -/
theorem assocInvNatMirror_pass_snd_thd :
    (α_ _ _ _).inv ≫ (k8MirrorGen K v Z).inv ▷ (m ⊗ₘ 𝟙 (Y' ⊗ Z)) ≫ (α_ _ _ _).hom ≫ assoc K Y Z ◁ (unitBlockMerge m (v ⊗ₘ 𝟙 Z)).hom =
      ((𝟙 K ⊗ₘ v) ⊗ₘ 𝟙 Z) ◁ (assoc K Y' Z ◁ (tensorIdRight m Y' Z).inv ≫ (assocNat m (𝟙 Y') (𝟙 Z)).inv) ≫ (α_ _ _ _).inv ≫ ((tensorRightComp (𝟙 K ⊗ₘ v) (m ⊗ₘ 𝟙 Y') Z).hom ≫ (tensorFun B).map₂ (((unitBlockMerge m v).hom ×ₘ 𝟙 (𝟙 Z) : (((𝟙 K ⊗ₘ v) ≫ (m ⊗ₘ 𝟙 Y')) ×ₘ 𝟙 Z) ⟶ ((m ⊗ₘ v) ×ₘ 𝟙 Z)))) ▷ assoc K' Y' Z ≫ (assocNat m v (𝟙 Z)).hom := by
  -- (0) the two cells of the right side that face the left one (`m` into the slot through `a•`, the unit constraint) are an
  --     isomorphism: cancel it, so that the right side begins at the tensorator and the left side carries both `a•`-cells
  rw [← cancel_epi (((𝟙 K ⊗ₘ v) ⊗ₘ 𝟙 Z) ◁ ((assocNat m (𝟙 Y') (𝟙 Z)).hom ≫ assoc K Y' Z ◁ (tensorIdRight m Y' Z).hom))]
  conv_rhs => rw [← Category.assoc, ← whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    whiskerLeft_id, Category.id_comp]
  -- (1) the left side, so preceded, is the square paste of `a•`'s cells at `(U_Z, v, U_K)`, `(U_Z, U_{Y'}, m)`, the unit
  --     constraint moved behind (one `whisker_exchange`)
  have h1 : ((𝟙 K ⊗ₘ v) ⊗ₘ 𝟙 Z) ◁ ((assocNat m (𝟙 Y') (𝟙 Z)).hom ≫ assoc K Y' Z ◁ (tensorIdRight m Y' Z).hom) ≫ (α_ _ _ _).inv ≫ (k8MirrorGen K v Z).inv ▷ (m ⊗ₘ 𝟙 (Y' ⊗ Z)) ≫ (α_ _ _ _).hom ≫ assoc K Y Z ◁ (unitBlockMerge m (v ⊗ₘ 𝟙 Z)).hom = (α_ _ _ _).inv ≫ (squarePaste (assocNat (𝟙 K) v (𝟙 Z)) (assocNat m (𝟙 Y') (𝟙 Z))).hom ≫ assoc K Y Z ◁ ((𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 Z)) ◁ (tensorIdRight m Y' Z).hom ≫ (unitBlockMerge m (v ⊗ₘ 𝟙 Z)).hom) := by
    have ex : (((𝟙 K ⊗ₘ v) ⊗ₘ 𝟙 Z) ≫ assoc K Y' Z) ◁ (tensorIdRight m Y' Z).hom ≫ (assocNat (𝟙 K) v (𝟙 Z)).hom ▷ (m ⊗ₘ 𝟙 (Y' ⊗ Z)) = (assocNat (𝟙 K) v (𝟙 Z)).hom ▷ (m ⊗ₘ (𝟙 Y' ⊗ₘ 𝟙 Z)) ≫ (assoc K Y Z ≫ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 Z))) ◁ (tensorIdRight m Y' Z).hom :=
      whisker_exchange _ _
    simp only [k8MirrorGen, squarePaste_hom, Iso.symm_inv, whiskerLeft_comp, Category.assoc]
    calc _ = ((𝟙 K ⊗ₘ v) ⊗ₘ 𝟙 Z) ◁ (assocNat m (𝟙 Y') (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫ ((((𝟙 K ⊗ₘ v) ⊗ₘ 𝟙 Z) ≫ assoc K Y' Z) ◁ (tensorIdRight m Y' Z).hom ≫ (assocNat (𝟙 K) v (𝟙 Z)).hom ▷ (m ⊗ₘ 𝟙 (Y' ⊗ Z))) ≫ (α_ _ _ _).hom ≫ assoc K Y Z ◁ (unitBlockMerge m (v ⊗ₘ 𝟙 Z)).hom := by bicategory
      _ = _ := by rw [ex]; bicategory
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the constraints of the two bracketings
  have hSP : (squarePaste (assocNat (𝟙 K) v (𝟙 Z)) (assocNat m (𝟙 Y') (𝟙 Z))).hom = ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ v) (m ×ₘ 𝟙 Y')) (Iso.refl (𝟙 Z ≫ 𝟙 Z))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ v) ×ₘ 𝟙 Z) ((m ⊗ₘ 𝟙 Y') ×ₘ 𝟙 Z)).inv ▷ assoc K' Y' Z ≫ (assocNat (𝟙 K ≫ m) (v ≫ 𝟙 Y') (𝟙 Z ≫ 𝟙 Z)).hom ≫ assoc K Y Z ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (v ×ₘ 𝟙 Z) (𝟙 Y' ×ₘ 𝟙 Z))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) (m ×ₘ (𝟙 Y' ⊗ₘ 𝟙 Z))).hom := by
    rw [BraidedMonoidalBicategory.assocNat_comp (𝟙 K) m v (𝟙 Y') (𝟙 Z) (𝟙 Z)]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(U_Z, v, m)`, transported along the unitors of the three components
  have hN : (assocNat (𝟙 K ≫ m) (v ≫ 𝟙 Y') (𝟙 Z ≫ 𝟙 Z)).hom = ((tensorFun B).map₂ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (v ≫ 𝟙 Y')) ×ₘ (λ_ (𝟙 Z)).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 v) ×ₘ 𝟙 (𝟙 Z))) ▷ assoc K' Y' Z ≫ (assocNat m v (𝟙 Z)).hom ≫ assoc K Y Z ◁ ((tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (v ⊗ₘ 𝟙 Z)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 Z))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Y') ×ₘ (λ_ (𝟙 Z)).inv))) := by
    have e1 := assocNat_natural₃_weak (𝟙 K ≫ m) (v ≫ 𝟙 Y') (λ_ (𝟙 Z)).hom
    have e2 := assocNat_natural₂ (𝟙 K ≫ m) (ρ_ v).hom (𝟙 Z)
    have e3 := assocNat_natural₁ (λ_ m).hom v (𝟙 Z)
    have E1 : (assocNat (𝟙 K ≫ m) (v ≫ 𝟙 Y') (𝟙 Z ≫ 𝟙 Z)).hom = (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((𝟙 K ≫ m) ⊗ₘ (v ≫ 𝟙 Y'))) (λ_ (𝟙 Z)))) (assoc K' Y' Z)).hom ≫ (assocNat (𝟙 K ≫ m) (v ≫ 𝟙 Y') (𝟙 Z)).hom ≫ (whiskerLeftIso (assoc K Y Z) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (v ≫ 𝟙 Y')) (λ_ (𝟙 Z))))))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e1.symm
    have E2 : (assocNat (𝟙 K ≫ m) (v ≫ 𝟙 Y') (𝟙 Z)).hom = (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) (ρ_ v))) (Iso.refl (𝟙 Z)))) (assoc K' Y' Z)).hom ≫ (assocNat (𝟙 K ≫ m) v (𝟙 Z)).hom ≫ (whiskerLeftIso (assoc K Y Z) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ v) (Iso.refl (𝟙 Z))))))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e2.symm
    have E3 : (assocNat (𝟙 K ≫ m) v (𝟙 Z)).hom = (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ m) (Iso.refl v))) (Iso.refl (𝟙 Z)))) (assoc K' Y' Z)).hom ≫ (assocNat m v (𝟙 Z)).hom ≫ (whiskerLeftIso (assoc K Y Z) ((tensorFun B).map₂Iso (Iso.prod (λ_ m) (Iso.refl (v ⊗ₘ 𝟙 Z))))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e3.symm
    rw [E1, E2, E3]
    simp only [whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  -- (4) the constraints in front merge the two slot letters into `U_Z ⊗ (v ⊗ m)`: `tensorRightComp`, then `unitBlockMerge v m` in the slot
  have c1 : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ v) (m ×ₘ 𝟙 Y')) (Iso.refl (𝟙 Z ≫ 𝟙 Z))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ v) ×ₘ 𝟙 Z) ((m ⊗ₘ 𝟙 Y') ×ₘ 𝟙 Z)).inv ≫ (tensorFun B).map₂ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (v ≫ 𝟙 Y')) ×ₘ (λ_ (𝟙 Z)).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 v) ×ₘ 𝟙 (𝟙 Z)) = (tensorRightComp (𝟙 K ⊗ₘ v) (m ⊗ₘ 𝟙 Y') Z).hom ≫ (tensorFun B).map₂ (((unitBlockMerge m v).hom ×ₘ 𝟙 (𝟙 Z) : (((𝟙 K ⊗ₘ v) ≫ (m ⊗ₘ 𝟙 Y')) ×ₘ 𝟙 Z) ⟶ ((m ⊗ₘ v) ×ₘ 𝟙 Z))) := by
    simp only [tensorRightComp, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ (by simp)
    show ((tensorFun B).mapComp (𝟙 K ×ₘ v) (m ×ₘ 𝟙 Y')).inv ≫ (𝟙 ((tensorFun B).map ((𝟙 K ×ₘ v) ≫ (m ×ₘ 𝟙 Y'))) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (ρ_ v).hom) ≫ (tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 v))) = 𝟙 ((𝟙 K ⊗ₘ v) ≫ (m ⊗ₘ 𝟙 Y')) ≫ (((tensorFun B).mapComp (𝟙 K ×ₘ v) (m ×ₘ 𝟙 Y')).inv ≫ (tensorFun B).map₂ ((λ_ m).hom ×ₘ (ρ_ v).hom))
    rw [Category.id_comp, Category.id_comp, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  -- (5) the constraints behind split `(U_Z ⊗ v) ⊗ m` into `((U_Z ⊗ v) ⊗ U_K) ⊙ (U_{Z⊗Y'} ⊗ m)`: `unitBlockMerge (𝟙 Z ⊗ₘ v) m` inverted,
  --     after the unit constraint `tensorIdRight`
  have c2 : (tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (v ⊗ₘ 𝟙 Z)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 Z))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Y') ×ₘ (λ_ (𝟙 Z)).inv)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (v ×ₘ 𝟙 Z) (𝟙 Y' ×ₘ 𝟙 Z))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) (m ×ₘ (𝟙 Y' ⊗ₘ 𝟙 Z))).hom ≫ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 Z)) ◁ (tensorIdRight m Y' Z).hom = (unitBlockMerge m (v ⊗ₘ 𝟙 Z)).inv := by
    have nat : ((tensorFun B).mapComp (𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) (m ×ₘ (𝟙 Y' ⊗ₘ 𝟙 Z))).hom ≫ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 Z)) ◁ (tensorFun B).map₂ (𝟙 m ×ₘ ((tensorFun B).mapId (Y', Z)).hom) = (tensorFun B).map₂ ((𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) ◁ (𝟙 m ×ₘ ((tensorFun B).mapId (Y', Z)).hom)) ≫ ((tensorFun B).mapComp (𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) (m ×ₘ 𝟙 (Y' ⊗ Z))).hom := by
      rw [(tensorFun B).map₂_whisker_left]; simp
    have hr : (ρ_ (v ⊗ₘ 𝟙 Z)).inv = (tensorFun B).map₂ (ρ_ (v ×ₘ 𝟙 Z)).inv ≫ ((tensorFun B).mapComp (v ×ₘ 𝟙 Z) (𝟙 (Y', Z))).hom ≫ (v ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).mapId (Y', Z)).hom := by
      rw [Cattrace.Pseudofunctor.map₂_right_unitor_inv]; simp
    simp only [unitBlockMerge, tensorIdRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
    rw [nat]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    refine Prod.ext (by simp) ?_
    show 𝟙 (v ⊗ₘ 𝟙 Z) ≫ ((tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 Z)) ≫ ((tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Y') ×ₘ (λ_ (𝟙 Z)).inv) ≫ (((tensorFun B).mapComp (v ×ₘ 𝟙 Z) (𝟙 Y' ×ₘ 𝟙 Z)).hom ≫ (v ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).mapId (Y', Z)).hom))) = (ρ_ (v ⊗ₘ 𝟙 Z)).inv
    rw [hr, Category.id_comp, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp [unitors_inv_equal])
  -- (6) assemble: regroup the constraints to the two named cells
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).inv ≫ (((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ v) (m ×ₘ 𝟙 Y')) (Iso.refl (𝟙 Z ≫ 𝟙 Z))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ v) ×ₘ 𝟙 Z) ((m ⊗ₘ 𝟙 Y') ×ₘ 𝟙 Z)).inv ≫ (tensorFun B).map₂ (𝟙 ((𝟙 K ≫ m) ⊗ₘ (v ≫ 𝟙 Y')) ×ₘ (λ_ (𝟙 Z)).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (ρ_ v).hom) ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ m).hom ×ₘ 𝟙 v) ×ₘ 𝟙 (𝟙 Z))) ▷ assoc K' Y' Z ≫ (assocNat m v (𝟙 Z)).hom ≫ assoc K Y Z ◁ (((tensorFun B).map₂ ((λ_ m).inv ×ₘ 𝟙 (v ⊗ₘ 𝟙 Z)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ ((ρ_ v).inv ×ₘ 𝟙 (𝟙 Z))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K ≫ m) ×ₘ (tensorFun B).map₂ (𝟙 (v ≫ 𝟙 Y') ×ₘ (λ_ (𝟙 Z)).inv)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (v ×ₘ 𝟙 Z) (𝟙 Y' ×ₘ 𝟙 Z))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) (m ×ₘ (𝟙 Y' ⊗ₘ 𝟙 Z))).hom ≫ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 Z)) ◁ (tensorIdRight m Y' Z).hom) ≫ (unitBlockMerge m (v ⊗ₘ 𝟙 Z)).hom) := by
        generalize ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 K ×ₘ v) (m ×ₘ 𝟙 Y')) (Iso.refl (𝟙 Z ≫ 𝟙 Z))) ≪≫ (tensorFun B).mapComp ((𝟙 K ⊗ₘ v) ×ₘ 𝟙 Z) ((m ⊗ₘ 𝟙 Y') ×ₘ 𝟙 Z)).inv = k₂
        generalize ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 K ≫ m)) ((tensorFun B).mapComp (v ×ₘ 𝟙 Z) (𝟙 Y' ×ₘ 𝟙 Z))) ≪≫ (tensorFun B).mapComp (𝟙 K ×ₘ (v ⊗ₘ 𝟙 Z)) (m ×ₘ (𝟙 Y' ⊗ₘ 𝟙 Z))).hom = k₁
        bicategory
    _ = _ := by rw [c1, c2, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end SndThd

section FstThdSnd

variable {X X' Y Y' K K' : B} (u : X ⟶ X') (v : Y ⟶ Y') (w : K ⟶ K')

/-- Mirror of `assocInvNat_pass_fstthd_snd` (`SortBotLevelsCoevPastingSndThd`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **Pasting of `a`'s cells in slots 1 and 3, then slot 2.** Both sides are 2-cells
`(u ⊗ (U_Y ⊗ w)) ⊙ (U_{X'} ⊗ (v ⊗ U_{K'})) ⊙ a_{X',Y',K'} ⟹ a_{X,Y,K} ⊙ ((u ⊗ v) ⊗ w)`.
Left: `a` passes the slot letter `U_{X'} ⊗ (v ⊗ U_{K'})` (`k8MirrorGen X' v K'` inverted), then the letter `u ⊗ (U_Y ⊗ w)`
(`assocNat u (𝟙 Y) w`), and the two letters `(u ⊗ U_Y) ⊗ w`, `(U_{X'} ⊗ v) ⊗ U_{K'}` merge (`compTensorLeftId`, `blockUnitMerge u v`
in the first factor).
Right: the two letters merge first (`compTensorLeftId`, `blockUnitMerge v w` in the second factor) and `a` passes `u ⊗ (v ⊗ w)`
(`assocNat u v w`).
PROOF (natural language): `assocInvNat_comp u (𝟙 X') (𝟙 Y) v w (𝟙 K')` writes `assocNat (u ≫ 𝟙 X') (𝟙 Y ≫ v) (w ≫ 𝟙 K')` as the
compositor of `⊗ ∘ (1 × ⊗)` at the letters `(u, 𝟙 Y, w)`, `(𝟙 X', v, 𝟙 K')`, the square paste of `assocNat u (𝟙 Y) w` and
`assocNat (𝟙 X') v (𝟙 K')` (`squarePaste_hom`; the second cell is `(k8MirrorGen X' v K').inv`), and the inverse compositor of `⊗ ∘ (⊗ × 1)`.
Transport the composites `u ≫ 𝟙 X'`, `𝟙 Y ≫ v`, `w ≫ 𝟙 K'` to `u`, `v`, `w` by `assocNat_natural₃_weak`, `assocNat_natural₂`,
`assocNat_natural₁` at `(ρ_ u).hom`, `(λ_ v).hom`, `(ρ_ w).hom`. The front compositor (`mapComp` of `tensorFun` at
`(u, 𝟙 Y ⊗ₘ w), (𝟙 X', v ⊗ₘ 𝟙 K')` and at `(𝟙 Y, w), (v, 𝟙 K')`, with the unitors) is `compTensorLeftId u (𝟙 Y ⊗ₘ w) (v ⊗ₘ 𝟙 K')`
followed by `⊗` applied to `(𝟙 u, blockUnitMerge v w)`; the back compositor (at `(u ⊗ₘ 𝟙 Y, w), (𝟙 X' ⊗ₘ v, 𝟙 K')` and at
`(u, 𝟙 Y), (𝟙 X', v)`) is `compTensorLeftId w (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)` followed by `⊗` applied to `(blockUnitMerge u v, 𝟙 w)` (unfold
`compTensorLeftId`, `compTensorLeftId`, `blockUnitMerge`, `blockUnitMerge`; `map₂_left_unitor`/`map₂_right_unitor`, `Prod.ext` on the
components). Regroup with the associators of `B` (`bicategory`). Same pattern as `SortBotLevelsCoevPextExtract.assocInvNat_pass_fst_snd`. -/
theorem assocInvNatMirror_pass_fstthd_snd :
    ((w ⊗ₘ 𝟙 Y) ⊗ₘ u) ◁ (k8MirrorGen K' v X').inv ≫ (α_ _ _ _).inv ≫ (assocNat w (𝟙 Y) u).hom ▷ (𝟙 K' ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (α_ _ _ _).hom ≫ assoc K Y X ◁ ((compTensorLeftId w (𝟙 Y ⊗ₘ u) (v ⊗ₘ 𝟙 X')).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ (unitBlockMerge v u).hom)) =
      (α_ _ _ _).inv ≫ ((compTensorRightId u (w ⊗ₘ 𝟙 Y) (𝟙 K' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge w v).hom ×ₘ 𝟙 u)) ▷ assoc K' Y' X' ≫ (assocNat w v u).hom := by
  -- (1) the left side is the square paste of `a•`'s cells at `(u, U_Y, w)`, `(U_{X'}, v, U_{K'})`, followed by the merge behind
  have h1 : ((w ⊗ₘ 𝟙 Y) ⊗ₘ u) ◁ (k8MirrorGen K' v X').inv ≫ (α_ _ _ _).inv ≫ (assocNat w (𝟙 Y) u).hom ▷ (𝟙 K' ⊗ₘ (v ⊗ₘ 𝟙 X')) ≫ (α_ _ _ _).hom ≫ assoc K Y X ◁ ((compTensorLeftId w (𝟙 Y ⊗ₘ u) (v ⊗ₘ 𝟙 X')).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ (unitBlockMerge v u).hom)) = (α_ _ _ _).inv ≫ (squarePaste (assocNat w (𝟙 Y) u) (assocNat (𝟙 K') v (𝟙 X'))).hom ≫ assoc K Y X ◁ ((compTensorLeftId w (𝟙 Y ⊗ₘ u) (v ⊗ₘ 𝟙 X')).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ (unitBlockMerge v u).hom)) := by
    simp only [k8MirrorGen, Iso.symm_inv, squarePaste_hom, Category.assoc, Iso.inv_hom_id_assoc]
  -- (2) the square paste is `a•`'s cell at the componentwise composite, with the compositors of the two bracketings
  have hSP : (squarePaste (assocNat w (𝟙 Y) u) (assocNat (𝟙 K') v (𝟙 X'))).hom = ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (w ×ₘ 𝟙 Y) (𝟙 K' ×ₘ v)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((w ⊗ₘ 𝟙 Y) ×ₘ u) ((𝟙 K' ⊗ₘ v) ×ₘ 𝟙 X')).inv ▷ assoc K' Y' X' ≫ (assocNat (w ≫ 𝟙 K') (𝟙 Y ≫ v) (u ≫ 𝟙 X')).hom ≫ assoc K Y X ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (w ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (v ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (w ×ₘ (𝟙 Y ⊗ₘ u)) (𝟙 K' ×ₘ (v ⊗ₘ 𝟙 X'))).hom := by
    rw [BraidedMonoidalBicategory.assocNat_comp w (𝟙 K') (𝟙 Y) v u (𝟙 X')]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom, Category.comp_id]
  -- (3) the cell at the composite is the cell at `(u, v, w)`, transported along the unitors `ρ_ u`, `λ_ v`, `ρ_ w` of the components
  have hN : (assocNat (w ≫ 𝟙 K') (𝟙 Y ≫ v) (u ≫ 𝟙 X')).hom = (tensorFun B).map₂ (𝟙 ((w ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ v)) ×ₘ (ρ_ u).hom) ▷ assoc K' Y' X' ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (λ_ v).hom) ×ₘ 𝟙 u) ▷ assoc K' Y' X' ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ w).hom ×ₘ 𝟙 v) ×ₘ 𝟙 u) ▷ assoc K' Y' X' ≫ (assocNat w v u).hom ≫ assoc K Y X ◁ (tensorFun B).map₂ ((ρ_ w).inv ×ₘ 𝟙 (v ⊗ₘ u)) ≫ assoc K Y X ◁ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 u)) ≫ assoc K Y X ◁ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ v) ×ₘ (ρ_ u).inv)) := by
    have e1 := assocNat_natural₃_weak (w ≫ 𝟙 K') (𝟙 Y ≫ v) (ρ_ u).hom
    have e2 := assocNat_natural₂ (w ≫ 𝟙 K') (λ_ v).hom u
    have e3 := assocNat_natural₁ (ρ_ w).hom v u
    have E1 : (assocNat (w ≫ 𝟙 K') (𝟙 Y ≫ v) (u ≫ 𝟙 X')).hom = ((tensorFun B).map₂ (𝟙 ((w ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ v)) ×ₘ (ρ_ u).hom) ▷ assoc K' Y' X' ≫ (assocNat (w ≫ 𝟙 K') (𝟙 Y ≫ v) u).hom) ≫ (whiskerLeftIso (assoc K Y X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (w ≫ 𝟙 K')) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y ≫ v)) (ρ_ u)))))).inv := by
      rw [Iso.eq_comp_inv, e1]; rfl
    have E2 : (assocNat (w ≫ 𝟙 K') (𝟙 Y ≫ v) u).hom = ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (λ_ v).hom) ×ₘ 𝟙 u) ▷ assoc K' Y' X' ≫ (assocNat (w ≫ 𝟙 K') v u).hom) ≫ (whiskerLeftIso (assoc K Y X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (w ≫ 𝟙 K')) ((tensorFun B).map₂Iso (Iso.prod (λ_ v) (Iso.refl u)))))).inv := by
      rw [Iso.eq_comp_inv, e2]; rfl
    have E3 : (assocNat (w ≫ 𝟙 K') v u).hom = ((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ w).hom ×ₘ 𝟙 v) ×ₘ 𝟙 u) ▷ assoc K' Y' X' ≫ (assocNat w v u).hom) ≫ (whiskerLeftIso (assoc K Y X) ((tensorFun B).map₂Iso (Iso.prod (ρ_ w) (Iso.refl (v ⊗ₘ u))))).inv := by
      rw [Iso.eq_comp_inv, e3]; rfl
    rw [E1, E2, E3]
    simp only [whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  -- (4) the compositor in front, with the unit transports, is `compTensorRightId` followed by `⊗` applied to `(𝟙 u, blockUnitMerge v w)`
  have c1 : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (w ×ₘ 𝟙 Y) (𝟙 K' ×ₘ v)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((w ⊗ₘ 𝟙 Y) ×ₘ u) ((𝟙 K' ⊗ₘ v) ×ₘ 𝟙 X')).inv ≫ (tensorFun B).map₂ (𝟙 ((w ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ v)) ×ₘ (ρ_ u).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (λ_ v).hom) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ w).hom ×ₘ 𝟙 v) ×ₘ 𝟙 u) = (compTensorRightId u (w ⊗ₘ 𝟙 Y) (𝟙 K' ⊗ₘ v)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge w v).hom ×ₘ 𝟙 u) := by
    simp only [compTensorRightId, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 1
    refine congrArg (tensorFun B).map₂ (Prod.ext ?_ (by simp))
    show ((tensorFun B).mapComp (w ×ₘ 𝟙 Y) (𝟙 K' ×ₘ v)).inv ≫ 𝟙 ((w ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ v)) ≫ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (λ_ v).hom) ≫ (tensorFun B).map₂ ((ρ_ w).hom ×ₘ 𝟙 v) = 𝟙 ((w ⊗ₘ 𝟙 Y) ≫ (𝟙 K' ⊗ₘ v)) ≫ ((tensorFun B).mapComp (w ×ₘ 𝟙 Y) (𝟙 K' ×ₘ v)).inv ≫ (tensorFun B).map₂ ((ρ_ w).hom ×ₘ (λ_ v).hom)
    erw [Category.id_comp, Category.id_comp]
    rw [← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  -- (5) the compositor behind, with the unit transports, cancels against `compTensorLeftId` and `⊗` applied to `(unitBlockMerge u v, 𝟙 w)`
  have c2 : (tensorFun B).map₂ ((ρ_ w).inv ×ₘ 𝟙 (v ⊗ₘ u)) ≫ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ v) ×ₘ (ρ_ u).inv)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (w ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (v ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (w ×ₘ (𝟙 Y ⊗ₘ u)) (𝟙 K' ×ₘ (v ⊗ₘ 𝟙 X'))).hom ≫ (compTensorLeftId w (𝟙 Y ⊗ₘ u) (v ⊗ₘ 𝟙 X')).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ (unitBlockMerge v u).hom) = 𝟙 (w ⊗ₘ (v ⊗ₘ u)) := by
    simp only [compTensorLeftId, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    refine Eq.trans (congrArg (tensorFun B).map₂ ?_) ((tensorFun B).map₂_id _)
    refine Prod.ext (by simp) ?_
    show 𝟙 (v ⊗ₘ u) ≫ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ v) ×ₘ (ρ_ u).inv) ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (v ×ₘ 𝟙 X')).hom ≫ 𝟙 ((𝟙 Y ⊗ₘ u) ≫ (v ⊗ₘ 𝟙 X')) ≫ (((tensorFun B).mapComp (𝟙 Y ×ₘ u) (v ×ₘ 𝟙 X')).inv ≫ (tensorFun B).map₂ ((λ_ v).hom ×ₘ (ρ_ u).hom)) = 𝟙 (v ⊗ₘ u)
    simp only [Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    exact Eq.trans (congrArg (tensorFun B).map₂ (Prod.ext (by simp) (by simp))) ((tensorFun B).map₂_id _)
  rw [h1, hSP, hN]
  calc _ = (α_ _ _ _).inv ≫ (((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (w ×ₘ 𝟙 Y) (𝟙 K' ×ₘ v)) (Iso.refl (u ≫ 𝟙 X'))) ≪≫ (tensorFun B).mapComp ((w ⊗ₘ 𝟙 Y) ×ₘ u) ((𝟙 K' ⊗ₘ v) ×ₘ 𝟙 X')).inv ≫ (tensorFun B).map₂ (𝟙 ((w ≫ 𝟙 K') ⊗ₘ (𝟙 Y ≫ v)) ×ₘ (ρ_ u).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (λ_ v).hom) ×ₘ 𝟙 u) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ w).hom ×ₘ 𝟙 v) ×ₘ 𝟙 u)) ▷ assoc K' Y' X' ≫ (assocNat w v u).hom ≫ assoc K Y X ◁ ((tensorFun B).map₂ ((ρ_ w).inv ×ₘ 𝟙 (v ⊗ₘ u)) ≫ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ ((λ_ v).inv ×ₘ 𝟙 u)) ≫ (tensorFun B).map₂ (𝟙 (w ≫ 𝟙 K') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y ≫ v) ×ₘ (ρ_ u).inv)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (w ≫ 𝟙 K')) ((tensorFun B).mapComp (𝟙 Y ×ₘ u) (v ×ₘ 𝟙 X'))) ≪≫ (tensorFun B).mapComp (w ×ₘ (𝟙 Y ⊗ₘ u)) (𝟙 K' ×ₘ (v ⊗ₘ 𝟙 X'))).hom ≫ (compTensorLeftId w (𝟙 Y ⊗ₘ u) (v ⊗ₘ 𝟙 X')).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ (unitBlockMerge v u).hom)) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [c1, c2, whiskerLeft_id, Category.comp_id]

end FstThdSnd

end Cattrace.MonoidalBicategory
