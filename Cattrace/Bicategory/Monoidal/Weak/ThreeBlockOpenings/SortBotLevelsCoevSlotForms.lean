import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPass
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# Slot forms of the front and of the merges (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). Three bookkeeping identities for the assembly of the box brick:
`frontStep C` (`SortBotLevelsCoevPeel`) is the slot lift of `frontMerge C Y K` along `− ⊗ U_W`, i.e. `frontMerge` applied in the slot between
the tensorators `tensorRightComp` (`frontStep_hom_eq`); and the two merges with a 1-cell `v` in the second factor — `compTensorRightId v g h :
(g ⊗ v) ⊙ (h ⊗ U) ≅ (g ⊙ h) ⊗ v` and `tensorIdCompRight v g h : (g ⊗ U) ⊙ (h ⊗ v) ≅ (g ⊙ h) ⊗ v` — are the tensorator `tensorRightComp g h` in the
slot after the letter `U ⊗ v`, conjugated by `unitBlockMerge` (and, for the second, the interchange of `g` with `v`): `compTensorRightId_eq_unitBlockMerge`,
`tensorIdCompRight_eq_unitBlockMerge`. All three are the coherence of the compositor of `⊗` (`mapComp_whiskerRight_assoc_hom`, `mapComp_inv_assoc`,
`whiskerLeft_map₂_eq`, `map₂_whiskerRight_eq`) and the unitors of `B × B`, componentwise.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Front

variable {A A' Y K W : B} (C : unitObj B ⟶ A ⊗ A')

/-- The compositor of `− ⊗ U_W` at a composite of three: `tensorRightComp (u ⊙ v) w` followed by `a_{u,v,w} ⊗ U` is `tensorRightComp u v`
inverted, the associator, and `tensorRightComp v w`, `tensorRightComp u (v ⊙ w)` (`mapComp_inv_assoc` for `tensorRight W`). -/
theorem tensorRightComp_comp_assoc {X₀ X₁ X₂ X₃ : B} (u : X₀ ⟶ X₁) (v : X₁ ⟶ X₂) (w : X₂ ⟶ X₃) :
    (tensorRightComp (u ≫ v) w W).hom ≫ (tensorFun B).map₂ ((α_ u v w).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp u v W).inv ▷ (w ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 W) ◁ (tensorRightComp v w W).hom ≫
        (tensorRightComp u (v ≫ w) W).hom := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [map₂_whiskerRight_eq (tensorFun B) (f := (u ≫ v) ×ₘ 𝟙 W) (g := (u ×ₘ 𝟙 W) ≫ (v ×ₘ 𝟙 W)) (𝟙 (u ≫ v) ×ₘ (λ_ (𝟙 W)).inv)
    (w ×ₘ 𝟙 W)]
  simp only [Category.assoc]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (u ×ₘ 𝟙 W) (v ×ₘ 𝟙 W) (w ×ₘ 𝟙 W), Iso.hom_inv_id_assoc,
    mapComp_hom_comp_map₂_whiskerLeft_assoc (tensorFun B) (u ×ₘ 𝟙 W) (g := (v ×ₘ 𝟙 W) ≫ (w ×ₘ 𝟙 W)) (k := (v ≫ w) ×ₘ 𝟙 W)
      (𝟙 (v ≫ w) ×ₘ (λ_ (𝟙 W)).hom), Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `Iso.prod` of a composite with the identity, split. -/
theorem Iso.prod_trans_refl' {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁] {X Y Z : C₁} (α : X ≅ Y) (β : Y ≅ Z)
    (W : D₁) : Iso.prod (α ≪≫ β) (Iso.refl W) = Iso.prod α (Iso.refl W) ≪≫ Iso.prod β (Iso.refl W) :=
  Iso.ext (Prod.ext rfl (Category.comp_id _).symm)

/-- `map₂Iso` of a composite, split. -/
theorem map₂Iso_trans' {C₁ : Type u₁} [Bicategory.{w₁, v₁} C₁] {D₁ : Type u₂} [Bicategory.{w₂, v₂} D₁] (F : C₁ ⥤ᵖ D₁) {a b : C₁}
    {f g h : a ⟶ b} (α : f ≅ g) (β : g ≅ h) : F.map₂Iso (α ≪≫ β) = F.map₂Iso α ≪≫ F.map₂Iso β :=
  Iso.ext (F.map₂_comp _ _)

/-- `⊗` applied to a composite 2-cell in the first factor over the identity of `U_W`, split. -/
theorem map₂_comp_fst_id {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (W : B) :
    (tensorFun B).map₂ (((η ≫ θ) ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (h ×ₘ 𝟙 W))) =
      (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.comp_id _).symm

/-- `frontMerge` as the composite of its three cells. -/
theorem frontMerge_eq :
    frontMerge C Y K =
      whiskerRightIso (lunitInvTensor Y K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (lunitInv (Y ⊗ K)) (k6Gen C Y K) :=
  Iso.ext (by rw [frontMerge_hom]; simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom])

/-- **`frontStep` is the slot lift of `frontMerge`**: the two front letters merged in the slot `− ⊗ U_W` (`tensorRightComp`), `frontMerge C Y K`
applied there (`⊗` on `(frontMerge, U)`), and the three letters of the result split (`tensorRightComp₃⁻¹`). -/
theorem frontStep_hom_eq :
    (frontStep (W := W) C).hom =
      (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) W).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (frontMerge C Y K) (Iso.refl (𝟙 W)))).hom ≫
        (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) W).inv := by
  rw [frontMerge_eq, Iso.prod_trans_refl', Iso.prod_trans_refl', map₂Iso_trans', map₂Iso_trans']
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  have h1 := (tensorRightComp_natural_left (lunitInvTensor Y K).hom ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) W).symm
  have h2 := tensorRightComp_comp_assoc (W := W) (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K)
  have h3 := (tensorRightComp_natural_right (lunitInv (Y ⊗ K)) (k6Gen C Y K).hom W).symm
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((tensorRightComp _ _ W).hom), h2]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorRightComp _ _ W).hom), h3]
  simp only [frontStep, tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
    whiskerLeft_comp]

end Front

section Compositor

variable {C₁ : Type u₁} [Bicategory.{w₁, v₁} C₁] {D₁ : Type u₂} [Bicategory.{w₂, v₂} D₁] (F : C₁ ⥤ᵖ D₁)

/-- The associator axiom of a pseudofunctor solved for the constraint at `(u ⊙ v, w)`: the constraint at `(u, v ⊙ w)`, then the constraint at
`(v, w)` under `F u`, the associator, and the inverse constraint at `(u, v)` over `F w`, equal `F(a⁻¹_{u,v,w})` followed by the constraint at
`(u ⊙ v, w)` (`mapComp_inv_assoc` rearranged). -/
@[reassoc]
theorem mapComp_hom_comp_whiskerLeft_mapComp_hom {a b c d : C₁} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) :
    (F.mapComp u (v ≫ w)).hom ≫ F.map u ◁ (F.mapComp v w).hom ≫ (α_ (F.map u) (F.map v) (F.map w)).inv ≫
        (F.mapComp u v).inv ▷ F.map w =
      F.map₂ (α_ u v w).inv ≫ (F.mapComp (u ≫ v) w).hom := by
  rw [← cancel_mono (F.mapComp (u ≫ v) w).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Cattrace.Pseudofunctor.mapComp_inv_assoc, Iso.hom_inv_id_assoc]

end Compositor

section Merges

variable {X₂ Q' Y Y' Y'' : B} (v : X₂ ⟶ Q') (g : Y ⟶ Y') (h : Y' ⟶ Y'')

/-- **`compTensorRightId` in the slot after `U ⊗ v`**: `(g ⊗ v) ⊙ (h ⊗ U) ≅ (g ⊙ h) ⊗ v` is `unitBlockMerge g v` inverted, the tensorator
`tensorRightComp g h` after the letter `U ⊗ v`, and `unitBlockMerge (g ⊙ h) v`. -/
theorem compTensorRightId_eq_unitBlockMerge :
    (compTensorRightId v g h).hom =
      (unitBlockMerge g v).inv ▷ (h ⊗ₘ 𝟙 Q') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ v) ◁ (tensorRightComp g h Q').hom ≫
        (unitBlockMerge (g ≫ h) v).hom := by
  simp only [compTensorRightId, unitBlockMerge, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  rw [map₂_whiskerRight_eq (tensorFun B) (f := g ×ₘ v) (g := (𝟙 Y ×ₘ v) ≫ (g ×ₘ 𝟙 Q')) ((λ_ g).inv ×ₘ (ρ_ v).inv) (h ×ₘ 𝟙 Q')]
  simp only [Category.assoc]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (𝟙 Y ×ₘ v) (g ×ₘ 𝟙 Q') (h ×ₘ 𝟙 Q'),
    mapComp_hom_comp_map₂_whiskerLeft_assoc (tensorFun B) (𝟙 Y ×ₘ v) (g := (g ×ₘ 𝟙 Q') ≫ (h ×ₘ 𝟙 Q')) (k := (g ≫ h) ×ₘ 𝟙 Q')
      (𝟙 (g ≫ h) ×ₘ (λ_ (𝟙 Q')).hom), Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp, Iso.hom_inv_id_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `tensorIdCompRight v g h` through `compTensorRightId v g h`: `h ⊗ v` split (`unitBlockMerge h v` inverted), `g ⊗ U ⊙ U ⊗ v` merged
(`blockUnitMerge g v`), then `compTensorRightId`. -/
theorem tensorIdCompRight_eq_compTensorRightId :
    (tensorIdCompRight v g h).hom =
      (g ⊗ₘ 𝟙 X₂) ◁ (unitBlockMerge h v).inv ≫ (α_ _ _ _).inv ≫ (blockUnitMerge g v).hom ▷ (h ⊗ₘ 𝟙 Q') ≫
        (compTensorRightId v g h).hom := by
  simp only [tensorIdCompRight, compTensorRightId, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  rw [whiskerLeft_map₂_eq (tensorFun B) (g ×ₘ 𝟙 X₂) (g := h ×ₘ v) (h := (𝟙 Y' ×ₘ v) ≫ (h ×ₘ 𝟙 Q')) ((λ_ h).inv ×ₘ (ρ_ v).inv),
    map₂_whiskerRight_eq (tensorFun B) (f := (g ×ₘ 𝟙 X₂) ≫ (𝟙 Y' ×ₘ v)) (g := g ×ₘ v) ((ρ_ g).hom ×ₘ (λ_ v).hom) (h ×ₘ 𝟙 Q')]
  simp only [Category.assoc]
  rw [mapComp_hom_comp_whiskerLeft_mapComp_hom_assoc (tensorFun B) (g ×ₘ 𝟙 X₂) (𝟙 Y' ×ₘ v) (h ×ₘ 𝟙 Q')]
  simp only [Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- **`tensorIdCompRight` in the slot after `U ⊗ v`**: `(g ⊗ U) ⊙ (h ⊗ v) ≅ (g ⊙ h) ⊗ v` is `unitBlockMerge h v` inverted under `g ⊗ U`, the
interchange of `g` with `v` inverted, the tensorator `tensorRightComp g h` after the letter `U ⊗ v`, and `unitBlockMerge (g ⊙ h) v`. -/
theorem tensorIdCompRight_eq_unitBlockMerge :
    (tensorIdCompRight v g h).hom =
      (g ⊗ₘ 𝟙 X₂) ◁ (unitBlockMerge h v).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g v).inv ▷ (h ⊗ₘ 𝟙 Q') ≫ (α_ _ _ _).hom ≫
        (𝟙 Y ⊗ₘ v) ◁ (tensorRightComp g h Q').hom ≫ (unitBlockMerge (g ≫ h) v).hom := by
  rw [tensorIdCompRight_eq_compTensorRightId, compTensorRightId_eq_unitBlockMerge]
  have e : (blockInterchange g v).inv ≫ (unitBlockMerge g v).hom = (blockUnitMerge g v).hom := by
    simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← e]
  simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]

/-- The inverse of `compTensorRightId` in the `unitBlockMerge` form. -/
theorem compTensorRightId_inv_eq_unitBlockMerge :
    (compTensorRightId v g h).inv =
      (unitBlockMerge (g ≫ h) v).inv ≫ (𝟙 Y ⊗ₘ v) ◁ (tensorRightComp g h Q').inv ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge g v).hom ▷ (h ⊗ₘ 𝟙 Q') := by
  rw [← cancel_epi (compTensorRightId v g h).hom, Iso.hom_inv_id, compTensorRightId_eq_unitBlockMerge]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom,
    hom_inv_whiskerRight, inv_hom_whiskerRight, Category.comp_id]

/-- The inverse of `tensorIdCompRight` in the `unitBlockMerge` form. -/
theorem tensorIdCompRight_inv_eq_unitBlockMerge :
    (tensorIdCompRight v g h).inv =
      (unitBlockMerge (g ≫ h) v).inv ≫ (𝟙 Y ⊗ₘ v) ◁ (tensorRightComp g h Q').inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange g v).hom ▷ (h ⊗ₘ 𝟙 Q') ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 X₂) ◁ (unitBlockMerge h v).hom := by
  rw [← cancel_epi (tensorIdCompRight v g h).hom, Iso.hom_inv_id, tensorIdCompRight_eq_unitBlockMerge]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom,
    hom_inv_whiskerRight, inv_hom_whiskerRight, Category.comp_id]

end Merges

section InterchangeSplit

variable {X X' X'' X''' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (w : X'' ⟶ X''') (G : Y ⟶ Y')

/-- `blockInterchange` at a three-letter first argument `u ⊙ v ⊙ w`: `blockInterchange_comp_hom` twice. -/
theorem blockInterchange_comp₃_hom :
    (blockInterchange (u ≫ v ≫ w) G).hom =
      (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u (v ≫ w) Y').inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange u G).hom ▷ ((v ≫ w) ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ ((𝟙 X' ⊗ₘ G) ◁ (tensorRightComp v w Y').inv ≫ (α_ _ _ _).inv ≫
          (blockInterchange v G).hom ▷ (w ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
          (v ⊗ₘ 𝟙 Y) ◁ (blockInterchange w G).hom ≫ (α_ _ _ _).inv ≫
          (tensorRightComp v w Y).hom ▷ (𝟙 X''' ⊗ₘ G)) ≫ (α_ _ _ _).inv ≫
        (tensorRightComp u (v ≫ w) Y).hom ▷ (𝟙 X''' ⊗ₘ G) := by
  rw [blockInterchange_comp_hom, blockInterchange_comp_hom]

end InterchangeSplit

end Cattrace.MonoidalBicategory
