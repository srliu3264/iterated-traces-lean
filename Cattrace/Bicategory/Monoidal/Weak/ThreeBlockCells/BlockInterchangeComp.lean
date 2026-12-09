import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# S2° toolkit (3): the interchange cell at a composite block, and the pasting lemmas it rests on

The first S2° brick bc left open (lean/.sandbox/G2/lem_shadow_three_block_openings_agree_lower_weak/REPORT_TWINPREP.md,
"Next S2 brick"; scratch/brick10.lean): the interchange cell `blockInterchange f (g₁ ≫ g₂)` at a composite block. Pure
`⊗`-pseudofunctor coherence: the cell is `mapComp⁻¹ ≫ ⊗.map₂ Θ ≫ mapComp` for a 2-cell `Θ` of `B × B`, the pasting on the
right is normalized to that form by the pseudofunctor axioms (`map₂_whisker_left/right`, `mapComp_assoc_left/right_hom`),
and the two `Θ`'s agree componentwise by the coherence of the bicategory `B` (unitors and associators; `simp`). Binder:
`MonoidalBicategoryWeak` (the binder of `blockInterchange` after the generalization set
`coord/changes/weak_generalization.md`). The generic pasting lemmas (`Pseudofunctor.map₂_whiskerRight_eq_conj`,
`whiskerLeft_map₂_eq_conj`, `StrongTrans.naturality_iso_comp_hom`) serve the associator bricks of `AssocSlotComp` too.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (F : C ⥤ᵖ D)

/-- `map₂_whisker_right` solved for the whiskered `map₂`: `F.map₂ η ▷ F.map z` is `F.map₂ (η ▷ z)` conjugated by the
composition constraints. The same fact is `Cattrace.MonoidalBicategory.map₂_whiskerRight_eq` of the slot kit
`Cattrace.Bicategory.Monoidal.SlotUnitForms` (G4); restated privately here so that the weak toolkit does not import the
slot kit (dup_cross: BINDER-only, not a hazard). -/
private theorem map₂_whiskerRight_eq_conj {a b c : C} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c) :
    F.map₂ η ▷ F.map z = (F.mapComp x z).inv ≫ F.map₂ (η ▷ z) ≫ (F.mapComp y z).hom := by
  rw [F.map₂_whisker_right]; simp

/-- `map₂_whisker_left` solved for the whiskered `map₂` (= `Cattrace.MonoidalBicategory.whiskerLeft_map₂_eq` of
`SlotUnitForms`, restated privately for the same reason). -/
private theorem whiskerLeft_map₂_eq_conj {a b c : C} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z) :
    F.map x ◁ F.map₂ η = (F.mapComp x y).inv ≫ F.map₂ (x ◁ η) ≫ (F.mapComp x z).hom := by
  rw [F.map₂_whisker_left]; simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] {F G : C ⥤ᵖ D} (σ : StrongTrans F G)

/-- The pseudonaturality 2-cell of `σ` at a 1-cell `h` isomorphic to a composite `f₁ ≫ f₂`, as the pasting of the
cells at `f₁` and `f₂`: `naturality_comp_hom` transported along `û` by `naturality_naturality`. The constraint parts
are grouped: `((F.map₂Iso û).inv ≫ (F.mapComp f₁ f₂).hom) ▷ σ.app c` in front, `σ.app a ◁ ((G.mapComp f₁ f₂).inv ≫
G.map₂ û.hom)` behind — the S2° form for a cell taken at a box that is a composite only up to unit constraints
(`(𝟙 X ×ₘ f) ≫ (𝟙 X ×ₘ g) = (𝟙 X ≫ 𝟙 X) ×ₘ (f ≫ g)` against `𝟙 X ×ₘ (f ≫ g)`). -/
theorem naturality_iso_comp_hom {a b c : C} (f₁ : a ⟶ b) (f₂ : b ⟶ c) {h : a ⟶ c} (û : f₁ ≫ f₂ ≅ h) :
    (σ.naturality h).hom =
      ((F.map₂Iso û).inv ≫ (F.mapComp f₁ f₂).hom) ▷ σ.app c ≫ (α_ _ _ _).hom ≫
        F.map f₁ ◁ (σ.naturality f₂).hom ≫ (α_ _ _ _).inv ≫ (σ.naturality f₁).hom ▷ G.map f₂ ≫ (α_ _ _ _).hom ≫
        σ.app a ◁ ((G.mapComp f₁ f₂).inv ≫ G.map₂ û.hom) := by
  have h1 := σ.naturality_naturality û.hom
  rw [σ.naturality_comp_hom] at h1
  rw [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  refine (Iso.eq_inv_comp (whiskerRightIso (F.map₂Iso û) (σ.app c))).mpr ?_
  simpa only [Category.assoc, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom] using h1

end CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Interchange

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2° for the interchange cell at a composite block (`k3Mirror` at the box `F`, `k10Mirror` at the box `G`, and
their lower originals `k3`, `k10`): `blockInterchange f (g₁ ≫ g₂)` is the pasting of `blockInterchange f g₁` and
`blockInterchange f g₂` with the tensorators `tensorLeftComp X g₁ g₂`, `tensorLeftComp X' g₁ g₂`.

PROOF (bc's route, REPORT_TWINPREP.md, carried out). Unfold `blockInterchange = unitBlockMerge ≪≫ (blockUnitMerge)⁻¹`,
`unitBlockMerge f g = (⊗.mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y'))⁻¹ ≪≫ ⊗.map₂Iso (λ_ f, ρ_ g)`,
`blockUnitMerge f g = (⊗.mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g))⁻¹ ≪≫ ⊗.map₂Iso (ρ_ f, λ_ g)` and `tensorLeftComp`. The left side is
`mapComp⁻¹ ≫ ⊗.map₂ Θ_L ≫ mapComp` with `Θ_L = (λ_ f, ρ_ (g₁ ≫ g₂)) ≫ (ρ_ f, λ_ (g₁ ≫ g₂))⁻¹` a 2-cell of `B × B`. On the right
side, carry the whiskerings `(𝟙 X ⊗ₘ g₁) ◁ −`, `− ▷ (𝟙 X' ⊗ₘ g₂)` through `⊗.map₂` by the axioms `map₂_whisker_left`,
`map₂_whisker_right` of `⊗` (`Pseudofunctor.map₂_whisker_left/right`; in the slot form `tensorLeft_map₂_whiskerLeft/Right`
of `TensorSlotLift`), the associators `α_` by `map₂_associator`, and cancel the adjacent `mapComp ≫ mapComp⁻¹`; the right
side becomes `mapComp⁻¹ ≫ ⊗.map₂ Θ_R ≫ mapComp` with `Θ_R` the corresponding pasting in `B × B`. `Θ_L = Θ_R` holds
componentwise (`Prod.ext`): in the first component it is an equation between unitors and associators of `B` on `f`, `𝟙 X`,
`𝟙 X'` (`λ_ f`, `ρ_ f`, `λ_ (𝟙 X)`, `α_`), in the second one on `g₁`, `g₂` (`ρ_ (g₁ ≫ g₂)`, `λ_ (g₁ ≫ g₂)`, `ρ_ g₁`, `λ_ g₂`, `α_`) —
both are coherence equations of the bicategory `B` (`mathlib_bicategory_coherence`, the `bicategory` tactic).
The library's `Cattrace.MonoidalBicategory.blockInterchange_comp` (`Cattrace.Bicategory.Monoidal.SlotUnitForms` l. 271, binder `[MonoidalBicategory B]`, cast-free, `Iso` form) is the OTHER slot: the composite in the FIRST argument, `blockInterchange (u ≫ v) G` (the lower side's `k10` at `G`); this lemma is the composite in the SECOND argument (`k3`/`k3Mirror` at `F`, `k10Mirror` at `G`), hence `_right` as in the library's `*_natural_right`. The first-slot one is to be reused once its section is an in-place row of the generalization set. -/
theorem blockInterchange_comp_right {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (blockInterchange f (g₁ ≫ g₂)).hom =
      (tensorLeftComp X g₁ g₂).inv ▷ (f ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom ≫ (α_ _ _ _).inv ≫
        (blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).hom := by
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [Pseudofunctor.map₂_whiskerRight_eq_conj, Pseudofunctor.whiskerLeft_map₂_eq_conj, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_left_hom (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂) (f ×ₘ 𝟙 Y')),
    reassoc_of% ((tensorFun B).mapComp_assoc_right_hom (𝟙 X ×ₘ g₁) (f ×ₘ 𝟙 Y₁) (𝟙 X' ×ₘ g₂)),
    reassoc_of% ((tensorFun B).mapComp_assoc_left_hom (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g₁) (𝟙 X' ×ₘ g₂))]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

end Interchange


end Cattrace.MonoidalBicategory
