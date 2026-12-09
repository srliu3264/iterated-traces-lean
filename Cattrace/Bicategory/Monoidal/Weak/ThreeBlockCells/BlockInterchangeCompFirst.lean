import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# S2 toolkit (6): the interchange cell at a composite block in the FIRST argument (hom form of SlotUnitForms' `blockInterchange_comp`)

The twin of `BlockInterchangeComp.blockInterchange_comp_right` for a composite in the first argument: `blockInterchange (u ≫ v) G`
is the pasting of `blockInterchange u G` and `blockInterchange v G` with the tensorators `tensorRightComp u v Y'`,
`tensorRightComp u v Y`. This is the lower side's `k10` at the composite box `G = N ⊙ (T_P ⊙ Q)` of `κ^{(b)}`
(`blockInterchange G dS.ev`, `lem_three_block_openings_sort_bot` step S2) and the upper side's `k3Mirror`
(`blockInterchange F dP.coev`). It is the HOM-COMPONENT (binder `MonoidalBicategoryWeak`) of the `Iso` lemma
`Cattrace.MonoidalBicategory.blockInterchange_comp` of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (section
`BlockInterchangeComp`, `[MonoidalBicategory B]`, a cast-kit module the weak modules do not import; its proof is cast-free and is the
one carried out here with the pseudofunctor axioms of `⊗`), hence the name `blockInterchange_comp_hom` (the maintainer's ruling for
the toolkit: the hom-equation of an existing `Iso` carries `_hom`); the second-argument fact, which has no `Iso`, is
`BlockInterchangeComp.blockInterchange_comp_right`.
Proof as for `blockInterchange_comp_right`: both sides are `mapComp⁻¹ ≫ ⊗.map₂ Θ ≫ mapComp` for a 2-cell `Θ` of `B × B`
(`map₂_whisker_left/right`, `mapComp_assoc_left/right_hom`), and the two `Θ`'s agree componentwise by the coherence of `B`.

G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2 for the interchange cell at a composite block in the FIRST argument (the lower `k10` at `G`, the upper `k3Mirror` at `F`):
`blockInterchange (u ⊙ v) G = ((U_X ⊗ G) ◁ χ⁻¹_{u,v}) ; α⁻¹ ; (blockInterchange u G ▷ (v ⊗ U)) ; α ; ((u ⊗ U) ◁ blockInterchange v G) ;
α⁻¹ ; (χ_{u,v} ▷ (U_{X''} ⊗ G))`, `χ = tensorRightComp`. This is the hom-component (over `MonoidalBicategoryWeak`) of the `Iso`
`Cattrace.MonoidalBicategory.blockInterchange_comp` of `Cattrace.Bicategory.Monoidal.SlotUnitForms` l. 271 (binder `[MonoidalBicategory B]`,
a cast-kit module the weak modules do not import; its proof is cast-free and is the one carried out here), hence the `_hom` suffix
(the maintainer's ruling of 2026-11-14 05:3xZ for the toolkit); the SECOND-argument fact, which has no `Iso`, is
`BlockInterchangeComp.blockInterchange_comp_right`. -/
theorem blockInterchange_comp_hom {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    (blockInterchange (u ≫ v) G).hom =
      (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).hom ≫ (α_ _ _ _).inv ≫
        (tensorRightComp u v Y).hom ▷ (𝟙 X'' ⊗ₘ G) := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_right_hom (𝟙 X ×ₘ G) (u ×ₘ 𝟙 Y') (v ×ₘ 𝟙 Y')),
    reassoc_of% ((tensorFun B).mapComp_assoc_left_hom (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ G) (v ×ₘ 𝟙 Y')),
    reassoc_of% ((tensorFun B).mapComp_assoc_right_hom (u ×ₘ 𝟙 Y) (v ×ₘ 𝟙 Y) (𝟙 X'' ×ₘ G))]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
