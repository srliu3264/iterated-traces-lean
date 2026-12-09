import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TwoHoleTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Strand

/-!
# The Σ-commutation library: the source hexagon three and four strands down, the box hexagons one to four strands down (G3, F1 assembler, 2026-10-31)

`sigma_hexagon_src_rest S θ rest` (NecklaceSigma.Basic) is the hexagon of a source mover `S` passing a pair `E₁ E₂` whose own swap is
`θ`, stated with the source at the front of its window; `sigma_hexagon_rest f θ rest` / `sigma_hexagon_rest_mid f θ rest` the hexagon
of a box `f` on the bottom strand. In the leaves' κ-runs the mover often sits under one or two strands (the source `E8 = d.evDual`
under `A` or under `A ⊗ d.dual`, the box `M` under two), so every cell of the hexagon carries the whiskers `tlComp₂₂ x₁ (tlComp₂₂ x₂ _)`
and every letter `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ _)`. `sigma_hexagon_src_under₁` / `sigma_hexagon_src_under₂` (SortProper) are the source hexagon one and two strands down; this module adds the
source hexagon three and four strands down and the box hexagons two to four strands down (`sigma_hexagon_under_rest` (Strand) is the forward box hexagon one strand down) and the
`_mid` forms one to four strands down: the landed paste laws `srcBottomPast_swap S θ`
(SrcCarry) and `blockInterchange_paste_swapH f θ` (TwoHoleTransport) lifted by `tlComp_lift_swap` once to four times and whiskered by the
rest (`swap_rest_of`), exactly as `SinkHexInvTwoDown` lifts the sink hexagon; the `_mid` forms by the same rearrangement as
`sigma_hexagon_rest_mid`. Used by the REORDER squares `kapSq_rcLg1sBOpStep5/45/28` of `rcL_sideB_leaf` (one/two down) and K5B's `rcR_sideA` squares (three/four down).

Appended (re-land, F1 assembler, 17:1xZ, for K5B's `rcR_sideA` square `kapSq_rcRg1rAOpStep32`): the box hexagon as an equation of isomorphisms
(`sigma_hexagon_iso_under₁..₄`, as Basic's `sigma_hexagon_iso`) and its backward orientation (`sigma_hexagon_rest_back_under₁..₄`: the box at the
front moving right, every interchanger inverted — `congrArg Iso.inv` of the iso form, as Basic proves `sigma_hexagon_rest_back`), one to four
strands down.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section HexagonsDown

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The source hexagon three strands down** (`sigma_hexagon_src_rest` under `x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (_))`): the source `S`, placed after
the pair `E₁ E₂` (whose own swap is `θ`), passes both (`E₂` first), against: the pair swaps first, the source passes `E₂'`, `E₁'`, and the
swap acts under the source — every cell lifted by `tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ _))`, every letter by `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ _))`. -/
theorem sigma_hexagon_src_under₃ (x₁ x₂ x₃ : B) {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (z₁ ⊗ (z₂ ⊗ R'')))) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ θ))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ E₁'))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (srcBottomPast S E₂')))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (srcBottomPast S E₁')))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂'))))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ E₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (srcBottomPast S E₂)))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (srcBottomPast S E₁)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ))))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (tlComp_lift_swap x₃ (srcBottomPast_swap S θ)))) rest

/-- **The source hexagon four strands down** (`sigma_hexagon_src_rest` under `x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (_)))`): the source `S`, placed after
the pair `E₁ E₂` (whose own swap is `θ`), passes both (`E₂` first), against: the pair swaps first, the source passes `E₂'`, `E₁'`, and the
swap acts under the source — every cell lifted by `tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ _)))`, every letter by `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ _)))`. -/
theorem sigma_hexagon_src_under₄ (x₁ x₂ x₃ x₄ : B) {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (z₁ ⊗ (z₂ ⊗ R''))))) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ θ)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R''))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ E₁')))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (srcBottomPast S E₂'))))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (srcBottomPast S E₁'))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂')))))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ E₁)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (srcBottomPast S E₂))))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (srcBottomPast S E₁))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)))))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (tlComp_lift_swap x₃ (tlComp_lift_swap x₄ (srcBottomPast_swap S θ))))) rest

/-- **The box hexagon one strand down, the box starting between the two events** (`sigma_hexagon_rest_mid` under the strands `x₁`):
`f` passes `g₂` backwards, the events swap (`θ`), `f` passes `g₂'` forwards; against: `f` passes `g₁` forwards, the swapped events are
carried, `f` passes `g₁'` backwards. -/
theorem sigma_hexagon_rest_mid_under₁ (x₁ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (X' ⊗ Y') ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₂)).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ X θ)).hom ▷ ((𝟙 x₁ ⊗ₘ (f ⊗ₘ 𝟙 Y')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁')) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₂')).hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₁)).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂)) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (f ⊗ₘ 𝟙 Y)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ X' θ)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₁')).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂')) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg (fun z => (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₂)).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
    z ≫ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₁')).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂')) ≫ rest) ≫ (α_ _ _ _).hom))
    (sigma_hexagon_under_rest x₁ f θ rest)
  simp only [Category.assoc] at h
  rw [← whiskerLeft_comp_assoc] at h
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, whiskerLeft_id, Category.assoc] at h
  exact h

/-- **The box hexagon two strands down, forward orientation** (`sigma_hexagon_rest` under the strands `x₁ x₂`): the box `f` after the
pair `g₁ g₂` passes both, against: the pair swaps (`θ`), the box passes `g₂'`, `g₁'`. -/
theorem sigma_hexagon_rest_under₂ (x₁ x₂ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (X' ⊗ Y')) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X θ))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y'))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁'))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂'))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁'))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X' θ))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (blockInterchange_paste_swapH f θ))) rest

/-- **The box hexagon two strands down, the box starting between the two events** (`sigma_hexagon_rest_mid` under the strands `x₁ x₂`):
`f` passes `g₂` backwards, the events swap (`θ`), `f` passes `g₂'` forwards; against: `f` passes `g₁` forwards, the swapped events are
carried, `f` passes `g₁'` backwards. -/
theorem sigma_hexagon_rest_mid_under₂ (x₁ x₂ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (X' ⊗ Y')) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X θ))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y'))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁'))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂'))).hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X' θ))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁'))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg (fun z => (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
    z ≫ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁'))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))) ≫ rest) ≫ (α_ _ _ _).hom))
    (sigma_hexagon_rest_under₂ x₁ x₂ f θ rest)
  simp only [Category.assoc] at h
  rw [← whiskerLeft_comp_assoc] at h
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, whiskerLeft_id, Category.assoc] at h
  exact h

/-- **The box hexagon three strands down, forward orientation** (`sigma_hexagon_rest` under the strands `x₁ x₂ x₃`): the box `f` after the
pair `g₁ g₂` passes both, against: the pair swaps (`θ`), the box passes `g₂'`, `g₁'`. -/
theorem sigma_hexagon_rest_under₃ (x₁ x₂ x₃ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (X' ⊗ Y'))) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X θ)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y')))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁')))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂')))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁')))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂')))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂)))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X' θ)))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (tlComp_lift_swap x₃ (blockInterchange_paste_swapH f θ)))) rest

/-- **The box hexagon three strands down, the box starting between the two events** (`sigma_hexagon_rest_mid` under the strands `x₁ x₂ x₃`):
`f` passes `g₂` backwards, the events swap (`θ`), `f` passes `g₂'` forwards; against: `f` passes `g₁` forwards, the swapped events are
carried, `f` passes `g₁'` backwards. -/
theorem sigma_hexagon_rest_mid_under₃ (x₁ x₂ x₃ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (X' ⊗ Y'))) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂)))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X θ)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y')))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁')))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂')))).hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X' θ)))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁')))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂')))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg (fun z => (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂)))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
    z ≫ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁')))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂')))) ≫ rest) ≫ (α_ _ _ _).hom))
    (sigma_hexagon_rest_under₃ x₁ x₂ x₃ f θ rest)
  simp only [Category.assoc] at h
  rw [← whiskerLeft_comp_assoc] at h
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, whiskerLeft_id, Category.assoc] at h
  exact h

/-- **The box hexagon four strands down, forward orientation** (`sigma_hexagon_rest` under the strands `x₁ x₂ x₃ x₄`): the box `f` after the
pair `g₁ g₂` passes both, against: the pair swaps (`θ`), the box passes `g₂'`, `g₁'`. -/
theorem sigma_hexagon_rest_under₄ (x₁ x₂ x₃ x₄ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (X' ⊗ Y')))) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X θ))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y'))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁'))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂'))))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁'))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂))))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X' θ))))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (tlComp_lift_swap x₃ (tlComp_lift_swap x₄ (blockInterchange_paste_swapH f θ))))) rest

/-- **The box hexagon four strands down, the box starting between the two events** (`sigma_hexagon_rest_mid` under the strands `x₁ x₂ x₃ x₄`):
`f` passes `g₂` backwards, the events swap (`θ`), `f` passes `g₂'` forwards; against: `f` passes `g₁` forwards, the swapped events are
carried, `f` passes `g₁'` backwards. -/
theorem sigma_hexagon_rest_mid_under₄ (x₁ x₂ x₃ x₄ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (X' ⊗ Y')))) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂))))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X θ))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y'))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁'))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂'))))).hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X' θ))))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁'))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg (fun z => (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂))))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
    z ≫ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁'))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))))) ≫ rest) ≫ (α_ _ _ _).hom))
    (sigma_hexagon_rest_under₄ x₁ x₂ x₃ x₄ f θ rest)
  simp only [Category.assoc] at h
  rw [← whiskerLeft_comp_assoc] at h
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, whiskerLeft_id, Category.assoc] at h
  exact h

/-- The box hexagon one strand down as an equation of isomorphisms, in the emitter's text (`sigma_hexagon_iso` under the strands `x₁`). -/
theorem sigma_hexagon_iso_under₁ (x₁ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (X' ⊗ Y') ⟶ T) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ X θ)) ((𝟙 x₁ ⊗ₘ (f ⊗ₘ 𝟙 Y')) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁')) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (blockInterchange f g₂')) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (blockInterchange f g₁')) ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂')) ≫ rest) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (blockInterchange f g₂)) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (blockInterchange f g₁)) ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂)) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (f ⊗ₘ 𝟙 Y)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ X' θ)) rest ≪≫ α_ _ _ _) := by
  ext
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
    using sigma_hexagon_under_rest x₁ f θ rest

/-- **The box hexagon one strand down, backward orientation** (`sigma_hexagon_rest_back` under the strands `x₁`): from the word with the
box `f` before the swapped events, the events swap back under `f` and `f` passes `g₁`, `g₂` backwards, against: `f` passes `g₁'`, `g₂'`
backwards and the events swap back — the inverse of the iso form. -/
theorem sigma_hexagon_rest_back_under₁ (x₁ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (X' ⊗ Y') ⟶ T) :
    (𝟙 x₁ ⊗ₘ (f ⊗ₘ 𝟙 Y)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ X' θ)).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₁)).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂)) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₂)).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₁')).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 X' ⊗ₘ g₂')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 X ⊗ₘ g₁')) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (blockInterchange f g₂')).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ X θ)).inv ▷ ((𝟙 x₁ ⊗ₘ (f ⊗ₘ 𝟙 Y')) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.inv (sigma_hexagon_iso_under₁ x₁ f θ rest)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
    using h.symm

/-- The box hexagon two strands down as an equation of isomorphisms, in the emitter's text (`sigma_hexagon_iso` under the strands `x₁ x₂`). -/
theorem sigma_hexagon_iso_under₂ (x₁ x₂ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (X' ⊗ Y')) ⟶ T) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X θ))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y'))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁'))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂'))) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁'))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))) ≫ rest) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂))) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X' θ))) rest ≪≫ α_ _ _ _) := by
  ext
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
    using sigma_hexagon_rest_under₂ x₁ x₂ f θ rest

/-- **The box hexagon two strands down, backward orientation** (`sigma_hexagon_rest_back` under the strands `x₁ x₂`): from the word with the
box `f` before the swapped events, the events swap back under `f` and `f` passes `g₁`, `g₂` backwards, against: `f` passes `g₁'`, `g₂'`
backwards and the events swap back — the inverse of the iso form. -/
theorem sigma_hexagon_rest_back_under₂ (x₁ x₂ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (X' ⊗ Y')) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X' θ))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂))).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₁'))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 X ⊗ₘ g₁'))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (blockInterchange f g₂'))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ X θ))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (f ⊗ₘ 𝟙 Y'))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.inv (sigma_hexagon_iso_under₂ x₁ x₂ f θ rest)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
    using h.symm

/-- The box hexagon three strands down as an equation of isomorphisms, in the emitter's text (`sigma_hexagon_iso` under the strands `x₁ x₂ x₃`). -/
theorem sigma_hexagon_iso_under₃ (x₁ x₂ x₃ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (X' ⊗ Y'))) ⟶ T) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X θ)))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y')))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁')))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂')))) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁')))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂')))) ≫ rest) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁)))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂)))) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁)))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂)))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y)))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X' θ)))) rest ≪≫ α_ _ _ _) := by
  ext
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
    using sigma_hexagon_rest_under₃ x₁ x₂ x₃ f θ rest

/-- **The box hexagon three strands down, backward orientation** (`sigma_hexagon_rest_back` under the strands `x₁ x₂ x₃`): from the word with the
box `f` before the swapped events, the events swap back under `f` and `f` passes `g₁`, `g₂` backwards, against: `f` passes `g₁'`, `g₂'`
backwards and the events swap back — the inverse of the iso form. -/
theorem sigma_hexagon_rest_back_under₃ (x₁ x₂ x₃ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (X' ⊗ Y'))) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X' θ)))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁)))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁)))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂)))).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₁')))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X' ⊗ₘ g₂')))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 X ⊗ₘ g₁')))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (blockInterchange f g₂')))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ X θ)))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (f ⊗ₘ 𝟙 Y')))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.inv (sigma_hexagon_iso_under₃ x₁ x₂ x₃ f θ rest)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
    using h.symm

/-- The box hexagon four strands down as an equation of isomorphisms, in the emitter's text (`sigma_hexagon_iso` under the strands `x₁ x₂ x₃ x₄`). -/
theorem sigma_hexagon_iso_under₄ (x₁ x₂ x₃ x₄ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (X' ⊗ Y')))) ⟶ T) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X θ))))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y'))))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁'))))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂'))))) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁'))))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))))) ≫ rest) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁))))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂))))) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁))))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂))))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y))))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X' θ))))) rest ≪≫ α_ _ _ _) := by
  ext
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
    using sigma_hexagon_rest_under₄ x₁ x₂ x₃ x₄ f θ rest

/-- **The box hexagon four strands down, backward orientation** (`sigma_hexagon_rest_back` under the strands `x₁ x₂ x₃ x₄`): from the word with the
box `f` before the swapped events, the events swap back under `f` and `f` passes `g₁`, `g₂` backwards, against: `f` passes `g₁'`, `g₂'`
backwards and the events swap back — the inverse of the iso form. -/
theorem sigma_hexagon_rest_back_under₄ (x₁ x₂ x₃ x₄ : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (X' ⊗ Y')))) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X' θ))))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂))))).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₁'))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X' ⊗ₘ g₂'))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 X ⊗ₘ g₁'))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (blockInterchange f g₂'))))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ X θ))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (f ⊗ₘ 𝟙 Y'))))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.inv (sigma_hexagon_iso_under₄ x₁ x₂ x₃ x₄ f θ rest)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
    using h.symm

end HexagonsDown

end Cattrace.MonoidalBicategory
