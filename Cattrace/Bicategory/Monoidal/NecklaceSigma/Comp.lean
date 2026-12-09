import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# The Σ-commutation library, part 6: `Σ` against a composite of `n` 1-cells (`sigma_comp_list`)

The interchanger of a box `f` with a composite event `g₁ ≫ … ≫ gₙ` is the chain of the `n` interchangers `Σ_{f,gᵢ}`, pasted,
between the tensorators of the whiskered chain (`Chain.tlIso`: `(𝟙 X ⊗ₘ g₁) ≫ … ≫ (𝟙 X ⊗ₘ gₙ) ≅ 𝟙 X ⊗ₘ (g₁ ≫ … ≫ gₙ)`, casts
under R0) — by induction from the landed `blockInterchange_comp_right` (`SlotUnitForms.SrcCarry`); and the twin for a composite
box `u₁ ≫ … ≫ uₙ` against one event, from `blockInterchange_comp_left` (`SlotUnitForms.Hex`). The box-split κ-square
(`Σ(e, box T) ≫ split = split ≫ Σ(e, t₁) ≫ …` up to the tensorators) and the open-pair square are instances.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- A non-empty composable chain of 1-cells, right-nested like the engine's words. -/
inductive Chain : B → B → Type (max u v)
  | single {X Y : B} (g : X ⟶ Y) : Chain X Y
  | cons {X Y Z : B} (g : X ⟶ Y) (c : Chain Y Z) : Chain X Z

namespace Chain

/-- The composite 1-cell `g₁ ≫ … ≫ gₙ`. -/
def comp : {X Y : B} → Chain X Y → (X ⟶ Y)
  | _, _, single g => g
  | _, _, cons g c => g ≫ c.comp

/-- The chain under a strand: `𝟙 W ⊗ₘ gᵢ`. -/
def tl (W : B) : {X Y : B} → Chain X Y → Chain (W ⊗ X) (W ⊗ Y)
  | _, _, single g => single (𝟙 W ⊗ₘ g)
  | _, _, cons g c => cons (𝟙 W ⊗ₘ g) (c.tl W)

/-- The chain on a strand: `gᵢ ⊗ₘ 𝟙 W`. -/
def tr (W : B) : {X Y : B} → Chain X Y → Chain (X ⊗ W) (Y ⊗ W)
  | _, _, single g => single (g ⊗ₘ 𝟙 W)
  | _, _, cons g c => cons (g ⊗ₘ 𝟙 W) (c.tr W)

/-- The tensorator of the chain under a strand: `(𝟙 W ⊗ₘ g₁) ≫ … ≫ (𝟙 W ⊗ₘ gₙ) ≅ 𝟙 W ⊗ₘ (g₁ ≫ … ≫ gₙ)` (iterated
`tensorLeftComp`; a cast under R0). -/
def tlIso (W : B) : {X Y : B} → (c : Chain X Y) → ((c.tl W).comp ≅ 𝟙 W ⊗ₘ c.comp)
  | _, _, single _ => Iso.refl _
  | _, _, cons g c => whiskerLeftIso (𝟙 W ⊗ₘ g) (c.tlIso W) ≪≫ tensorLeftComp W g c.comp

/-- The tensorator of the chain on a strand (iterated `tensorRightComp`). -/
def trIso (W : B) : {X Y : B} → (c : Chain X Y) → ((c.tr W).comp ≅ c.comp ⊗ₘ 𝟙 W)
  | _, _, single _ => Iso.refl _
  | _, _, cons g c => whiskerLeftIso (g ⊗ₘ 𝟙 W) (c.trIso W) ≪≫ tensorRightComp g c.comp W

end Chain

/-- **The chain of interchangers of a box with the events of a chain**, pasted (`squarePaste`), from
`(𝟙 X ⊗ₘ g₁) ≫ … ≫ (𝟙 X ⊗ₘ gₙ) ≫ (f ⊗ₘ 𝟙 Z)` to `(f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g₁) ≫ … ≫ (𝟙 X' ⊗ₘ gₙ)`. -/
def sigmaChain {X X' : B} (f : X ⟶ X') : {Y Z : B} → (c : Chain Y Z) →
    ((c.tl X).comp ≫ (f ⊗ₘ 𝟙 Z) ≅ (f ⊗ₘ 𝟙 Y) ≫ (c.tl X').comp)
  | _, _, .single g => blockInterchange f g
  | _, _, .cons g c => squarePaste (blockInterchange f g) (sigmaChain f c)

/-- **The chain of interchangers of the boxes of a chain with one event**, composed (`compNat`), from
`(𝟙 X ⊗ₘ G) ≫ (u₁ ⊗ₘ 𝟙 Y') ≫ … ≫ (uₙ ⊗ₘ 𝟙 Y')` to `(u₁ ⊗ₘ 𝟙 Y) ≫ … ≫ (uₙ ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ G)`. -/
def sigmaChainL {Y Y' : B} (G : Y ⟶ Y') : {X X'' : B} → (c : Chain X X'') →
    ((𝟙 X ⊗ₘ G) ≫ (c.tr Y').comp ≅ (c.tr Y).comp ≫ (𝟙 X'' ⊗ₘ G))
  | _, _, .single u => blockInterchange u G
  | _, _, .cons u c => compNat (blockInterchange u G) (sigmaChainL G c)

/-- **`sigma_comp_list`**: the interchanger of `f` with the composite of a chain is the chain of interchangers between the
tensorators of the whiskered chains. -/
theorem sigma_comp_list {X X' : B} (f : X ⟶ X') : {Y Z : B} → (c : Chain Y Z) →
    blockInterchange f c.comp =
      whiskerRightIso (c.tlIso X).symm (f ⊗ₘ 𝟙 Z) ≪≫ sigmaChain f c ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 Y) (c.tlIso X')
  | _, _, .single g => by
      ext
      simp only [Chain.tl, Chain.comp, Chain.tlIso, sigmaChain, Iso.trans_hom, Iso.refl_symm, Iso.refl_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  | _, _, .cons g c => by
      have ih := sigma_comp_list f c
      show blockInterchange f (g ≫ c.comp) = _
      rw [blockInterchange_comp_right, ih]
      ext
      simp only [Chain.tl, Chain.comp, Chain.tlIso, sigmaChain, squarePaste_hom, Iso.trans_hom, Iso.symm_hom,
        Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc, whiskerLeft_comp,
        comp_whiskerRight]
      have h := sigma_far_comm (blockInterchange f g) (Chain.tlIso X' c).hom
      simp only [Category.assoc] at h
      rw [reassoc_of% h]
      bicategory

/-- **`sigma_comp_list`, first slot**: the interchanger of a composite box with `G` is the composed chain of interchangers
between the tensorators of the chains on the strand. -/
theorem sigma_comp_list_left {Y Y' : B} (G : Y ⟶ Y') : {X X'' : B} → (c : Chain X X'') →
    blockInterchange c.comp G =
      whiskerLeftIso (𝟙 X ⊗ₘ G) (c.trIso Y').symm ≪≫ sigmaChainL G c ≪≫ whiskerRightIso (c.trIso Y) (𝟙 X'' ⊗ₘ G)
  | _, _, .single u => by
      ext
      simp only [Chain.tr, Chain.comp, Chain.trIso, sigmaChainL, Iso.trans_hom, Iso.refl_symm, Iso.refl_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  | _, _, .cons u c => by
      have ih := sigma_comp_list_left G c
      show blockInterchange (u ≫ c.comp) G = _
      rw [blockInterchange_comp_left, ih]
      ext
      simp only [Chain.tr, Chain.comp, Chain.trIso, sigmaChainL, compNat_hom, Iso.trans_hom, Iso.symm_hom,
        Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight,
        whiskerLeft_comp]
      have h := sigma_far_comm (blockInterchange u G) (Chain.trIso Y' c).inv
      simp only [Category.assoc] at h
      rw [reassoc_of% h]
      bicategory

end Cattrace.MonoidalBicategory
