import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompRightInv
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms

/-!
# MIRROR — Slot forms of the front and of the merges (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevSlotForms` (ca7a9fa6), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; slot forms of the front and of the merges).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). Three bookkeeping identities for the assembly of the box brick:
`frontStep C` (`SortBotLevelsCoevPeel`) is the slot lift of `frontMerge C Y K` along `− ⊗ U_W`, i.e. `frontMerge` applied in the slot between
the tensorators `tensorLeftComp` (`frontStep_hom_eq`); and the two merges with a 1-cell `v` in the second factor — `compTensorLeftId v g h :
(g ⊗ v) ⊙ (h ⊗ U) ≅ (g ⊙ h) ⊗ v` and `tensorIdCompLeft v g h : (g ⊗ U) ⊙ (h ⊗ v) ≅ (g ⊙ h) ⊗ v` — are the tensorator `tensorLeftComp g h` in the
slot after the letter `U ⊗ v`, conjugated by `blockUnitMerge` (and, for the second, the interchange of `g` with `v`): `compTensorLeftId_eq_unitBlockMerge`,
`tensorIdCompLeft_eq_unitBlockMerge`. All three are the coherence of the compositor of `⊗` (`mapComp_whiskerRight_assoc_hom`, `mapComp_inv_assoc`,
`whiskerLeft_map₂_eq`, `map₂_whiskerRight_eq`) and the unitors of `B × B`, componentwise.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Front

variable {A A' Y K W : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `tensorRightComp_comp_assoc` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The compositor of `− ⊗ U_W` at a composite of three: `tensorLeftComp (u ⊙ v) w` followed by `a_{u,v,w} ⊗ U` is `tensorLeftComp u v`
inverted, the associator, and `tensorLeftComp v w`, `tensorLeftComp u (v ⊙ w)` (`mapComp_inv_assoc` for `tensorLeft W`). -/
theorem tensorRightCompMirror_comp_assoc {X₀ X₁ X₂ X₃ : B} (u : X₀ ⟶ X₁) (v : X₁ ⟶ X₂) (w : X₂ ⟶ X₃) :
    (tensorLeftComp W (u ≫ v) w).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ u v w).hom) =
      (tensorLeftComp W u v).inv ▷ (𝟙 W ⊗ₘ w) ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ u) ◁ (tensorLeftComp W v w).hom ≫ (tensorLeftComp W u (v ≫ w)).hom := by
  simp only [tensorLeftComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [map₂_whiskerRight_eq (tensorFun B) (f := 𝟙 W ×ₘ (u ≫ v)) (g := (𝟙 W ×ₘ u) ≫ (𝟙 W ×ₘ v)) ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (u ≫ v)) (𝟙 W ×ₘ w)]
  simp only [Category.assoc]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (𝟙 W ×ₘ u) (𝟙 W ×ₘ v) (𝟙 W ×ₘ w), Iso.hom_inv_id_assoc, mapComp_hom_comp_map₂_whiskerLeft_assoc (tensorFun B) (𝟙 W ×ₘ u) (g := (𝟙 W ×ₘ v) ≫ (𝟙 W ×ₘ w)) (k := 𝟙 W ×ₘ (v ≫ w)) ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (v ≫ w)), Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `Iso.prod_trans_refl'` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Iso.prod` of a composite with the identity, split. -/
theorem Iso.prodMirror_trans_refl' {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁] {X Y Z : C₁} (α : X ≅ Y) (β : Y ≅ Z) (W : D₁) :
    Iso.prod (Iso.refl W) (α ≪≫ β) =
      Iso.prod (Iso.refl W) α ≪≫ Iso.prod (Iso.refl W) β :=
  Iso.ext (Prod.ext (Category.comp_id _).symm rfl)

-- `map₂Iso_trans'` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevSlotForms`, not re-stated.

/-- Mirror of `map₂_comp_fst_id` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗` applied to a composite 2-cell in the first factor over the identity of `U_W`, split. -/
theorem map₂_comp_fst_id_mirror {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (W : B) :
    (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (η ≫ θ) : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ h))) =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (Category.comp_id _).symm rfl

/-- Mirror of `frontMerge_eq` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `frontMergeMirror` as the composite of its three cells. -/
theorem frontMergeMirror_eq :
    frontMergeMirror C Y K =
      whiskerRightIso (runitInvTensor K Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (K ⊗ Y)) (k16Gen K Y C) :=
  Iso.ext (by rw [frontMergeMirror_hom]; simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom])

/-- Mirror of `frontStep_hom_eq` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`frontStepMirror` is the slot lift of `frontMergeMirror`**: the two front letters merged in the slot `− ⊗ U_W` (`tensorLeftComp`), `frontMergeMirror C Y K`
applied there (`⊗` on `(frontMergeMirror, U)`), and the three letters of the result split (`tensorLeftComp₃⁻¹`). -/
theorem frontStepMirror_hom_eq :
    (frontStepMirror (W := W) C).hom =
      (tensorLeftComp W (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (frontMergeMirror C Y K))).hom ≫ (tensorLeftComp₃ W (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv := by
  rw [frontMergeMirror_eq, Iso.prodMirror_trans_refl', Iso.prodMirror_trans_refl', map₂Iso_trans', map₂Iso_trans']
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have h1 := (DualPair.tensorLeftComp_natural_left W (runitInvTensor K Y).hom (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).symm
  have h2 := tensorRightCompMirror_comp_assoc (W := W) (runitInv (K ⊗ Y)) (assoc K Y (unitObj B)) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))
  have h3 := (DualPair.tensorLeftComp_natural_right W (runitInv (K ⊗ Y)) (k16Gen K Y C).hom).symm
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (tensorLeftComp W _ _).hom, h2]
  simp only [Category.assoc]
  rw [← Category.assoc (tensorLeftComp W _ _).hom, h3]
  simp only [frontStepMirror, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp]

end Front

section Compositor

variable {C₁ : Type u₁} [Bicategory.{w₁, v₁} C₁] {D₁ : Type u₂} [Bicategory.{w₂, v₂} D₁] (F : C₁ ⥤ᵖ D₁)

-- `mapComp_hom_comp_whiskerLeft_mapComp_hom` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevSlotForms`, not re-stated.

end Compositor

section Merges

variable {X₂ Q' Y Y' Y'' : B} (v : X₂ ⟶ Q') (g : Y ⟶ Y') (h : Y' ⟶ Y'')

/-- Mirror of `compTensorRightId_eq_blockUnitMerge` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`compTensorLeftId` in the slot after `U ⊗ v`**: `(g ⊗ v) ⊙ (h ⊗ U) ≅ (g ⊙ h) ⊗ v` is `blockUnitMerge g v` inverted, the tensorator
`tensorLeftComp g h` after the letter `U ⊗ v`, and `blockUnitMerge (g ⊙ h) v`. -/
theorem compTensorRightIdMirror_eq_unitBlockMerge :
    (compTensorLeftId v g h).hom =
      (blockUnitMerge v g).inv ▷ (𝟙 Q' ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (v ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp Q' g h).hom ≫ (blockUnitMerge v (g ≫ h)).hom := by
  simp only [compTensorLeftId, blockUnitMerge, tensorLeftComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [map₂_whiskerRight_eq (tensorFun B) (f := v ×ₘ g) (g := (v ×ₘ 𝟙 Y) ≫ (𝟙 Q' ×ₘ g)) ((ρ_ v).inv ×ₘ (λ_ g).inv) (𝟙 Q' ×ₘ h)]
  simp only [Category.assoc]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (v ×ₘ 𝟙 Y) (𝟙 Q' ×ₘ g) (𝟙 Q' ×ₘ h), mapComp_hom_comp_map₂_whiskerLeft_assoc (tensorFun B) (v ×ₘ 𝟙 Y) (g := (𝟙 Q' ×ₘ g) ≫ (𝟙 Q' ×ₘ h)) (k := 𝟙 Q' ×ₘ (g ≫ h)) ((λ_ (𝟙 Q')).hom ×ₘ 𝟙 (g ≫ h)), Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp, Iso.hom_inv_id_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `tensorIdCompRight_eq_compTensorRightId` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `tensorIdCompLeft v g h` through `compTensorLeftId v g h`: `h ⊗ v` split (`blockUnitMerge h v` inverted), `g ⊗ U ⊙ U ⊗ v` merged
(`blockUnitMerge g v`), then `compTensorLeftId`. -/
theorem tensorIdCompRightMirror_eq_compTensorRightId :
    (tensorIdCompLeft v g h).hom =
      (𝟙 X₂ ⊗ₘ g) ◁ (blockUnitMerge v h).inv ≫ (α_ _ _ _).inv ≫ (unitBlockMerge v g).hom ▷ (𝟙 Q' ⊗ₘ h) ≫ (compTensorLeftId v g h).hom := by
  simp only [tensorIdCompLeft, compTensorLeftId, blockUnitMerge, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [whiskerLeft_map₂_eq (tensorFun B) (𝟙 X₂ ×ₘ g) (g := v ×ₘ h) (h := (v ×ₘ 𝟙 Y') ≫ (𝟙 Q' ×ₘ h)) ((ρ_ v).inv ×ₘ (λ_ h).inv), map₂_whiskerRight_eq (tensorFun B) (f := (𝟙 X₂ ×ₘ g) ≫ (v ×ₘ 𝟙 Y')) (g := v ×ₘ g) ((λ_ v).hom ×ₘ (ρ_ g).hom) (𝟙 Q' ×ₘ h)]
  simp only [Category.assoc]
  rw [mapComp_hom_comp_whiskerLeft_mapComp_hom_assoc (tensorFun B) (𝟙 X₂ ×ₘ g) (v ×ₘ 𝟙 Y') (𝟙 Q' ×ₘ h)]
  simp only [Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `tensorIdCompRight_eq_blockUnitMerge` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`tensorIdCompLeft` in the slot after `U ⊗ v`**: `(g ⊗ U) ⊙ (h ⊗ v) ≅ (g ⊙ h) ⊗ v` is `blockUnitMerge h v` inverted under `g ⊗ U`, the
interchange of `g` with `v` inverted, the tensorator `tensorLeftComp g h` after the letter `U ⊗ v`, and `blockUnitMerge (g ⊙ h) v`. -/
theorem tensorIdCompRightMirror_eq_unitBlockMerge :
    (tensorIdCompLeft v g h).hom =
      (𝟙 X₂ ⊗ₘ g) ◁ (blockUnitMerge v h).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange v g).hom ▷ (𝟙 Q' ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (v ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp Q' g h).hom ≫ (blockUnitMerge v (g ≫ h)).hom := by
  rw [tensorIdCompRightMirror_eq_compTensorRightId, compTensorRightIdMirror_eq_unitBlockMerge]
  have e : (blockInterchange v g).hom ≫ (blockUnitMerge v g).hom = (unitBlockMerge v g).hom := by
    simp only [blockInterchange, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.trans_hom, Iso.symm_hom]
  rw [← e]
  simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]

/-- Mirror of `compTensorRightId_inv_eq_blockUnitMerge` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse of `compTensorLeftId` in the `blockUnitMerge` form. -/
theorem compTensorRightIdMirror_inv_eq_unitBlockMerge :
    (compTensorLeftId v g h).inv =
      (blockUnitMerge v (g ≫ h)).inv ≫ (v ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp Q' g h).inv ≫ (α_ _ _ _).inv ≫ (blockUnitMerge v g).hom ▷ (𝟙 Q' ⊗ₘ h) := by
  rw [← cancel_epi (compTensorLeftId v g h).hom, Iso.hom_inv_id, compTensorRightIdMirror_eq_unitBlockMerge]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight]

/-- Mirror of `tensorIdCompRight_inv_eq_blockUnitMerge` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse of `tensorIdCompLeft` in the `blockUnitMerge` form. -/
theorem tensorIdCompRightMirror_inv_eq_unitBlockMerge :
    (tensorIdCompLeft v g h).inv =
      (blockUnitMerge v (g ≫ h)).inv ≫ (v ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp Q' g h).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange v g).inv ▷ (𝟙 Q' ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (𝟙 X₂ ⊗ₘ g) ◁ (blockUnitMerge v h).hom := by
  rw [← cancel_epi (tensorIdCompLeft v g h).hom, Iso.hom_inv_id, tensorIdCompRightMirror_eq_unitBlockMerge]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom]

end Merges

section InterchangeSplit

variable {X X' X'' X''' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (w : X'' ⟶ X''') (G : Y ⟶ Y')

/-- Mirror of `blockInterchange_comp₃_hom` (`SortBotLevelsCoevSlotForms`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `blockInterchange` at a three-letter first argument `u ⊙ v ⊙ w`: `blockInterchange_comp_right_inv` twice. -/
theorem blockInterchangeMirror_comp₃_hom :
    (blockInterchange G (u ≫ v ≫ w)).inv =
      (G ⊗ₘ 𝟙 X) ◁ (tensorLeftComp Y' u (v ≫ w)).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange G u).inv ▷ (𝟙 Y' ⊗ₘ (v ≫ w)) ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ u) ◁ ((G ⊗ₘ 𝟙 X') ◁ (tensorLeftComp Y' v w).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange G v).inv ▷ (𝟙 Y' ⊗ₘ w) ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ v) ◁ (blockInterchange G w).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftComp Y v w).hom ▷ (G ⊗ₘ 𝟙 X''')) ≫ (α_ _ _ _).inv ≫ (tensorLeftComp Y u (v ≫ w)).hom ▷ (G ⊗ₘ 𝟙 X''') := by
  rw [blockInterchange_comp_right_inv, blockInterchange_comp_right_inv]

end InterchangeSplit

end Cattrace.MonoidalBicategory
