import Cattrace.Bicategory.Monoidal.SlotUnitForms.TwoHoleTransport
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry

/-!
# The Σ-commutation library, part 1: the Gray laws of `blockInterchange` and the two Coxeter relations

`Σ` is the landed interchanger `blockInterchange f g : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), the cell of every swap of two generating events on disjoint strand
bundles (`NecklaceMoveA`: `boxAbove`, `boxBelow` are `blockInterchange` itself; the carries `srcBottomPast`, `sinkBottomPast`,
`srcEmptyPast`, `sinkTopEmptyPast`, `srcTopPast` and the top swaps contain one `blockInterchange` between unit and associator
bookkeeping). This library states the laws the Σ-sorting of a necklace word needs, on `blockInterchange` and in the emitter's
spelling of a swap sitting before the rest of the word, `(α_ _ _ _).symm ≪≫ whiskerRightIso σ rest ≪≫ α_ _ _ _`
(prefixes are `whiskerLeftIso` layers and need nothing: they are functorial). Everything holds in every monoidal bicategory;
no quasistrict field is used (REQUIREMENTS.md §b5, SIGMA_LIB.md).

## §1 The Gray laws GM1–GM4 of `Σ`: all landed, used by name (not restated)

* GM1 (naturality): `blockInterchange_natural_left`, `blockInterchange_natural_right` (`TensoratorCellsNatural`, `@[reassoc]`),
  `blockInterchange_inv_natural_left` (`SlotGenericCells`), `blockInterchange_transports_left/right` (`StructureCellsTransport`).
* GM2 (a composite event): `blockInterchange_comp`, `blockInterchange_comp_compNat` (`SlotUnitForms`, composite first block),
  `blockInterchange_comp_left` (`SlotUnitForms.Hex`, `compNat` form), `blockInterchange_comp_right` (`SlotUnitForms.SrcCarry`,
  composite second block, `squarePaste` form), `squarePaste_blockInterchange_hom` (`SlotUnitForms.TwoHoleTransport`).
  SIGMA_LIB.md §1 lists `blockInterchange_comp_right` as "to prove": it is landed.
* GM3 (an identity event): `blockInterchange_id_unit` (`ShadowRearrangement`), `blockInterchange_id_left_inv/_hom/_symm/_eq`,
  `blockInterchange_id_unit_hom`, `blockInterchange_id_right/_hom` (`SlotRemovalSteps`), in terms of `unitSwapIso`,
  `tensorIdIso` and the unit constraint `(tensorFun B).mapId`.
* GM4 (the inverse is the swap read backwards): `Iso.symm`; the conjugated-cast forms `blockInterchange_eq_postNat`
  (`SlotRemovalSteps`), `blockInterchange_symm_eq_whiskerNatLeft` (`SlotUnitForms.Hex25Unit`),
  `whiskerNatLeft_triv_eq_blockInterchange_symm`, `whiskerNatRight_triv_eq_blockInterchange` (`SlotUnitForms.JumpStackNat`).
* GM1+GM2 in the generated shapes: `blockInterchange_split` (`StageSquares`), `blockInterchange_split_splitH`,
  `blockInterchange_paste_swapH` (`TwoHoleTransport`), `blockInterchange_fuse₃` (`FuseShapesRight`), `blockInterchange_hex'`
  (`WalkHex`).

* GM2 explicit, added here (`blockInterchange_comp_right_hom`, `blockInterchange_comp_left_hom`): the two landed cocycle
  equations with their `squarePaste`/`≪≫` wrappers unfolded, for the interchange of an event with a composite braid word.

## §2 The two Coxeter relations of the interchangers

* Far commutation (`sigma_far_comm`, `sigma_far_comm_inv`, `sigma_far_comm₂`): a swap of the first two events commutes with
  any 2-cell on the rest of the word (the interchange law of `B` with the emitter's associators; pure bicategory).
* The Σ-hexagon (`sigma_hexagon_rest`, `sigma_hexagon_rest_mid`, `sigma_hexagon_iso`, `sigma_hexagon_rest_back`,
  `sigma_hexagon_boxes_rest`): a box `f` on the bottom strand passes two events `g₁`, `g₂` on the strands above it, against
  the two events swapping first by `θ` under the strand (`tlComp₂₂ X θ`, the engine's spelling of a swap at depth ≥ 1) and `f`
  passing them afterwards; in the three orientations of the box's path (forward through both, from between them, backward
  through both). The paste form is the landed `blockInterchange_paste_swapH f θ`; with `θ := blockInterchange g h` it is the
  hexagon of three boxes on three strands. `sigma_hexagon_src_rest`, `sigma_hexagon_sink_rest` are the same relation for a
  bottom source or sink as the mover (the landed `srcBottomPast_swap`, `sinkBottomPast_swap` lifted to the word): the shape
  of the landed generic bricks `hsNat_swap_swap_1..7`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Cocycle

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **GM2, second block, explicit**: the interchanger of `f` with a composite event `g₁ ≫ g₂` is the composite of the two
interchangers (`g₂` first), between the tensorators `tensorLeftComp` and the associators — `blockInterchange_comp_right`
(`SlotUnitForms.SrcCarry`) with its `squarePaste` unfolded. An event interchanged with a composite braid word is the composite
of the interchanges with its letters, up to this bookkeeping. -/
theorem blockInterchange_comp_right_hom {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    (blockInterchange f (g₁ ≫ g₂)).hom =
      (tensorLeftComp X g₁ g₂).inv ▷ (f ⊗ₘ 𝟙 Y'') ≫ (α_ (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂) (f ⊗ₘ 𝟙 Y'')).hom ≫
        (𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom ≫ (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).inv ≫
        (blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂) ≫ (α_ (f ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ g₁) (𝟙 X' ⊗ₘ g₂)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).hom := by
  rw [blockInterchange_comp_right]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc]

/-- **GM2, first block, explicit**: the interchanger of a composite box `u ≫ v` with `G` is the composite of the two
interchangers (`u` first), between the tensorators `tensorRightComp` and the associators — `blockInterchange_comp`
(`SlotUnitForms`) in `hom` form. -/
theorem blockInterchange_comp_left_hom {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    (blockInterchange (u ≫ v) G).hom =
      (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').inv ≫ (α_ (𝟙 X ⊗ₘ G) (u ⊗ₘ 𝟙 Y') (v ⊗ₘ 𝟙 Y')).inv ≫
        (blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).hom ≫ (α_ (u ⊗ₘ 𝟙 Y) (v ⊗ₘ 𝟙 Y) (𝟙 X'' ⊗ₘ G)).inv ≫
        (tensorRightComp u v Y).hom ▷ (𝟙 X'' ⊗ₘ G) := by
  rw [blockInterchange_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]

end Cocycle

section FarComm

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Far commutation.** A swap `σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂` of the first two events of a word, in the emitter's spelling before
the rest `S`, commutes with any 2-cell `θ : S ⟶ S'` on the rest (a swap further along the word, under any number of
`whiskerLeft` layers): the interchange law of `C` with the associators of the spelling. -/
theorem sigma_far_comm {a b c e e' : C} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (θ : S ⟶ S') :
    ((α_ f₁ f₂ S).inv ≫ σ.hom ▷ S ≫ (α_ g₁ g₂ S).hom) ≫ g₁ ◁ (g₂ ◁ θ) =
      f₁ ◁ (f₂ ◁ θ) ≫ ((α_ f₁ f₂ S').inv ≫ σ.hom ▷ S' ≫ (α_ g₁ g₂ S').hom) := by
  calc _ = (α_ f₁ f₂ S).inv ≫ (σ.hom ▷ S ≫ (g₁ ≫ g₂) ◁ θ) ≫ (α_ g₁ g₂ S').hom := by bicategory
    _ = (α_ f₁ f₂ S).inv ≫ ((f₁ ≫ f₂) ◁ θ ≫ σ.hom ▷ S') ≫ (α_ g₁ g₂ S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- `sigma_far_comm` for the swap read backwards (`σ.inv`, the spelling of a `boxAbove`-type move). -/
theorem sigma_far_comm_inv {a b c e e' : C} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : g₁ ≫ g₂ ≅ f₁ ≫ f₂) (θ : S ⟶ S') :
    ((α_ f₁ f₂ S).inv ≫ σ.inv ▷ S ≫ (α_ g₁ g₂ S).hom) ≫ g₁ ◁ (g₂ ◁ θ) =
      f₁ ◁ (f₂ ◁ θ) ≫ ((α_ f₁ f₂ S').inv ≫ σ.inv ▷ S' ≫ (α_ g₁ g₂ S').hom) :=
  sigma_far_comm σ.symm θ

/-- Far commutation with both swaps spelled: `σ` on the first two events, `τ` on the next two, `q` the rest. -/
theorem sigma_far_comm₂ {a b c c' e e' d d' : C} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b}
    {k₁ : b ⟶ d} {k₂ : d ⟶ c} {l₁ : b ⟶ d'} {l₂ : d' ⟶ c} {q : c ⟶ c'}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : k₁ ≫ k₂ ≅ l₁ ≫ l₂) :
    ((α_ f₁ f₂ (k₁ ≫ k₂ ≫ q)).inv ≫ σ.hom ▷ (k₁ ≫ k₂ ≫ q) ≫ (α_ g₁ g₂ (k₁ ≫ k₂ ≫ q)).hom) ≫
        g₁ ◁ (g₂ ◁ ((α_ k₁ k₂ q).inv ≫ τ.hom ▷ q ≫ (α_ l₁ l₂ q).hom)) =
      f₁ ◁ (f₂ ◁ ((α_ k₁ k₂ q).inv ≫ τ.hom ▷ q ≫ (α_ l₁ l₂ q).hom)) ≫
        ((α_ f₁ f₂ (l₁ ≫ l₂ ≫ q)).inv ≫ σ.hom ▷ (l₁ ≫ l₂ ≫ q) ≫ (α_ g₁ g₂ (l₁ ≫ l₂ ≫ q)).hom) :=
  sigma_far_comm σ _

end FarComm

section Hexagon

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The Σ-hexagon, forward orientation, with the rest of the word.** A box `f` on the bottom strand, placed after two
events `g₁ ≫ g₂` on the strands above, passes both (two interchanges, `g₂` first), against: the two events swap first by
`θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂'` under the strand (`tlComp₂₂ X θ`), then `f` passes `g₂'`, `g₁'`. The paste form is the landed
`blockInterchange_paste_swapH f θ`; this is its `swap_rest_of` spelling, proved directly (the lift is pure bicategory). -/
theorem sigma_hexagon_rest {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂') (rest : X' ⊗ Y' ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ X θ).hom ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁') ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂').hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (blockInterchange f g₁').hom ▷ ((𝟙 X' ⊗ₘ g₂') ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 X ⊗ₘ g₁) ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (blockInterchange f g₁).hom ▷ ((𝟙 X' ⊗ₘ g₂) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X' θ).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  have H := blockInterchange_paste_swapH f θ
  simp only [squarePaste_hom, Category.assoc] at H
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      ((tlComp₂₂ X θ).hom ▷ (f ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g₁') ◁ (blockInterchange f g₂').hom ≫
        (α_ _ _ _).inv ≫ (blockInterchange f g₁').hom ▷ (𝟙 X' ⊗ₘ g₂') ≫ (α_ _ _ _).hom) ▷ rest ≫
      (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [H]
    bicategory

/-- **The Σ-hexagon, the box starting between the two events.** `f` passes `g₂` backwards, the events swap (`θ`), `f` passes
`g₂'` forwards; against: `f` passes `g₁` forwards, the swapped events are carried (`tlComp₂₂ X' θ`), `f` passes `g₁'` backwards. -/
theorem sigma_hexagon_rest_mid {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂') (rest : X' ⊗ Y' ⟶ T) :
    (𝟙 X ⊗ₘ g₁) ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ X θ).hom ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁') ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂').hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (blockInterchange f g₁).hom ▷ ((𝟙 X' ⊗ₘ g₂) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X' θ).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (blockInterchange f g₁').inv ▷ ((𝟙 X' ⊗ₘ g₂') ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg (fun z => (𝟙 X ⊗ₘ g₁) ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
    z ≫ ((α_ _ _ _).inv ≫ (blockInterchange f g₁').inv ▷ ((𝟙 X' ⊗ₘ g₂') ≫ rest) ≫ (α_ _ _ _).hom))
    (sigma_hexagon_rest f θ rest)
  simp only [Category.assoc] at h
  rw [← whiskerLeft_comp_assoc] at h
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, whiskerLeft_id, Category.assoc] at h
  exact h

/-- The Σ-hexagon as an equation of isomorphisms, in the emitter's text (`(α_ _ _ _).symm ≪≫ whiskerRightIso σ rest ≪≫ α_ _ _ _`
for a swap before the rest, `whiskerLeftIso` for a swap after one event). -/
theorem sigma_hexagon_iso {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂') (rest : X' ⊗ Y' ⟶ T) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X θ) ((f ⊗ₘ 𝟙 Y') ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g₁') ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f g₂') rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f g₁') ((𝟙 X' ⊗ₘ g₂') ≫ rest) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 X ⊗ₘ g₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f g₂) rest ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f g₁) ((𝟙 X' ⊗ₘ g₂) ≫ rest) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 Y) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X' θ) rest ≪≫ α_ _ _ _) := by
  ext
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
    using sigma_hexagon_rest f θ rest

/-- **The Σ-hexagon, backward orientation** (the inverse of `sigma_hexagon_rest`): from the word with the box `f` before the
swapped events `g₁' ≫ g₂'`, the events swap back under `f` (`(tlComp₂₂ X' θ).inv`) and `f` passes `g₁`, `g₂` backwards, against:
`f` passes `g₁'`, `g₂'` backwards and the events swap back (`(tlComp₂₂ X θ).inv`). -/
theorem sigma_hexagon_rest_back {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂') (rest : X' ⊗ Y' ⟶ T) :
    (f ⊗ₘ 𝟙 Y) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X' θ).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (blockInterchange f g₁).inv ▷ ((𝟙 X' ⊗ₘ g₂) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁) ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (blockInterchange f g₁').inv ▷ ((𝟙 X' ⊗ₘ g₂') ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁') ◁ ((α_ _ _ _).inv ≫ (blockInterchange f g₂').inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ X θ).inv ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.inv (sigma_hexagon_iso f θ rest)
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
    using h.symm

/-- **The hexagon of three boxes on three strands** (`f` on `X`, `g` on `Y`, `h` on `Z`; stacking `X ⊗ (Y ⊗ Z)`): the three
pairwise interchanges `blockInterchange f (g ⊗ₘ 𝟙 _)`, `blockInterchange f (𝟙 _ ⊗ₘ h)` and `tlComp₂₂ X (blockInterchange g h)`
satisfy the Coxeter braid relation — `sigma_hexagon_rest` at `θ := blockInterchange g h`. -/
theorem sigma_hexagon_boxes_rest {X X' Y Y' Z Z' T : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (rest : X' ⊗ (Y' ⊗ Z') ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ X (blockInterchange g h)).hom ▷ ((f ⊗ₘ 𝟙 (Y' ⊗ Z')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 Z)) ◁ ((α_ _ _ _).inv ≫ (blockInterchange f (𝟙 Y' ⊗ₘ h)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (blockInterchange f (g ⊗ₘ 𝟙 Z)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 Y' ⊗ₘ h)) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h)) ◁ ((α_ _ _ _).inv ≫ (blockInterchange f (g ⊗ₘ 𝟙 Z')).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (blockInterchange f (𝟙 Y ⊗ₘ h)).hom ▷ ((𝟙 X' ⊗ₘ (g ⊗ₘ 𝟙 Z')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 (Y ⊗ Z)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X' (blockInterchange g h)).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  sigma_hexagon_rest f (blockInterchange g h) rest

end Hexagon

section Carriers

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The Σ-hexagon with a bottom source as the mover**: the source `S` inserted at the bottom after two events `E₁ ≫ E₂`
passes both (`srcBottomPast`, `E₂` first), against: the events swap first by `θ`, the source passes them, and the swap is
carried two strands up (`tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)`). The landed `srcBottomPast_swap S θ` with the rest of the word
(`swap_rest_of`): the law behind the generic bricks `hsNat_swap_swap_*`. -/
theorem sigma_hexagon_src_rest {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : z₁ ⊗ (z₂ ⊗ R'') ⟶ T) :
    (α_ _ _ _).inv ≫ θ.hom ▷ ((lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'') ≫ rest) ≫ (α_ _ _ _).hom ≫
        E₁' ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₂').hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcBottomPast S E₁').hom ▷ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂')) ≫ rest) ≫ (α_ _ _ _).hom =
      E₁ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₂).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcBottomPast S E₁).hom ▷ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (srcBottomPast_swap S θ) rest

/-- **The Σ-hexagon with a bottom sink as the mover**: the sink `F` on the two bottom strands, after two events carried two
strands up, passes both (`sinkBottomPast`, `E₂` first), against: the carried events swap first (`tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)`),
the sink passes them, and the swap `θ` acts below. The landed `sinkBottomPast_swap F θ` with the rest (`swap_rest_of`). -/
theorem sigma_hexagon_sink_rest {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : R'' ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)).hom ▷ ((assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'') ≫ rest) ≫
        (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁')) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂').hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (sinkBottomPast F E₁').hom ▷ (E₂' ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (sinkBottomPast F E₁).hom ▷ (E₂ ≫ rest) ≫ (α_ _ _ _).hom ≫
        (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ ((α_ _ _ _).inv ≫ θ.hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (sinkBottomPast_swap F θ) rest

end Carriers

end Cattrace.MonoidalBicategory
