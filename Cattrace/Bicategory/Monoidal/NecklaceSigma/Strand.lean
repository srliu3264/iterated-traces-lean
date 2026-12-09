import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TwoHoleTransport
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares

/-!
# The Σ-commutation library, part 3: `Σ` under a strand

The engine nests a swap of two events that both sit under the strand `x` as `tlComp₂₂ x σ`
(`NecklaceMoves`: `tensorLeftComp x _ _ ≪≫ tlWhisk x σ ≪≫ (tensorLeftComp x _ _).symm`; the route closure `nest x` of
`NecklaceRoute` produces exactly this cell on a two-event window). The laws of part 1 that are generic in the swap cell
(`sigma_far_comm*`) apply to `tlComp₂₂ x σ` as they stand. What needs a lemma is the transport of the laws stated on
`blockInterchange` itself:

* GM1 under a strand: `sigma_under_isModif` (the generic transport of a modification square through `tlComp₂₂ x`, from
  `tlWhisk_isModif` and `tlComp₂₂_eq_whiskerNatLeft`), `sigma_under_natural_left`, `sigma_under_natural_right`;
* GM3 under a strand: `sigma_under_id_left`, `sigma_under_id_right` (the unit swaps, `blockInterchange_id_*`);
* functoriality in the cell: the landed `tlComp₂₂_trans` (`SlotUnitForms.Hex25Unit`), `tlComp₂₂_symm`, `tlComp₂₂_symm_hom`
  (`SlotRemovalSteps`, `StageSquares`) — used by name;
* the Σ-hexagon one strand down, `sigma_hexagon_under_rest`: the landed `tlComp_lift_swap` carries the paste form
  `blockInterchange_paste_swapH f θ` through `tlComp₂₂ x`, and `swap_rest_of` spells it before the rest of the word. Deeper
  nestings iterate `tlComp_lift_swap` before the `swap_rest_of` step. (`tlComp_lift_swap` and `swap_rest_of` are landed in a
  `[BraidedMonoidalBicategory B]` section of `SlotUnitForms.SrcCarry` without `omit`, so this lemma carries that hypothesis
  although its content is monoidal.)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **A modification square passes under a strand**: `IsModif n n' θ θ'` gives `IsModif` of the `tlComp₂₂ x` images with the
2-cells whiskered by `U_x` (`tlWhisk_isModif` read on `tlComp₂₂`). -/
theorem sigma_under_isModif (x : B) {P Q R S : B} {a : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : a ≫ s ≅ t ≫ y} {n' : a ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') :
    IsModif (tlComp₂₂ x n) (tlComp₂₂ x n') ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ')) := by
  rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
  exact tlWhisk_isModif x h

/-- **GM1 under a strand, first block**: `tlComp₂₂ x (blockInterchange f g)` is natural in the box `f` (the whiskered
`blockInterchange_natural_left`). -/
theorem sigma_under_natural_left (x : B) {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (𝟙 x ⊗ₘ (𝟙 X ⊗ₘ g)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y'))) ≫
        (tlComp₂₂ x (blockInterchange f' g)).hom =
      (tlComp₂₂ x (blockInterchange f g)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y))) ▷ (𝟙 x ⊗ₘ (𝟙 X' ⊗ₘ g)) := by
  have h : IsModif (blockInterchange f g) (blockInterchange f' g) ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')))
      ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y))) := blockInterchange_natural_left φ g
  exact sigma_under_isModif x h

/-- **GM1 under a strand, second block**: `tlComp₂₂ x (blockInterchange f g)` is natural in the event `g` (the whiskered
`blockInterchange_natural_right`, in its shape: the 2-cell enters on the left of the first factor). -/
theorem sigma_under_natural_right (x : B) {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (ψ : g ⟶ g') :
    (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ)) ▷ (𝟙 x ⊗ₘ (f ⊗ₘ 𝟙 Y')) ≫
        (tlComp₂₂ x (blockInterchange f g')).hom =
      (tlComp₂₂ x (blockInterchange f g)).hom ≫
        (𝟙 x ⊗ₘ (f ⊗ₘ 𝟙 Y)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ ψ)) := by
  have h₀ := blockInterchange_natural_right f ψ
  have h : IsModif (blockInterchange f g).symm (blockInterchange f g').symm
      ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ ψ)) ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ)) := by
    unfold IsModif
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h' := sigma_under_isModif x h
  unfold IsModif at h'
  rw [tlComp₂₂_symm_hom, tlComp₂₂_symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq] at h'
  exact h'.symm

/-- GM3 under a strand, identity second block: the whiskered unit swap (`blockInterchange_id_right`). -/
theorem sigma_under_id_right (x : B) {X X' Y : B} (f : X ⟶ X') :
    tlComp₂₂ x (blockInterchange f (𝟙 Y)) =
      tlComp₂₂ x (unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (X', Y)) (f ⊗ₘ 𝟙 Y)) := by
  rw [blockInterchange_id_right]

/-- GM3 under a strand, identity first block: the whiskered inverse unit swap (`blockInterchange_id_left_eq`). -/
theorem sigma_under_id_left (x : B) {X Y Y' : B} (g : Y ⟶ Y') :
    tlComp₂₂ x (blockInterchange (𝟙 X) g) =
      tlComp₂₂ x (unitSwapIso (tensorIdIso X Y) (tensorIdIso X Y') (𝟙 X ⊗ₘ g)).symm := by
  rw [blockInterchange_id_left_eq]

end Mono

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The Σ-hexagon one strand down, with the rest of the word**: `sigma_hexagon_rest` with every cell under the strand `x`
(`tlComp₂₂ x`): the box `𝟙 x ⊗ₘ (f ⊗ₘ 𝟙 _)` passes the two nested events, against their swap `tlComp₂₂ x (tlComp₂₂ X θ)`
first. `tlComp_lift_swap x (blockInterchange_paste_swapH f θ)` lifted by `swap_rest_of`; one more strand is one more
`tlComp_lift_swap`. -/
theorem sigma_hexagon_under_rest (x : B) {X X' Y Y₁ Y₁' Y' T : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'}
    {g₁' : Y ⟶ Y₁'} {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂') (rest : x ⊗ (X' ⊗ Y') ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ X θ)).hom ▷ ((𝟙 x ⊗ₘ (f ⊗ₘ 𝟙 Y')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x ⊗ₘ (𝟙 X ⊗ₘ g₁')) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x (blockInterchange f g₂')).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x (blockInterchange f g₁')).hom ▷ ((𝟙 x ⊗ₘ (𝟙 X' ⊗ₘ g₂')) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x ⊗ₘ (𝟙 X ⊗ₘ g₁)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (blockInterchange f g₂)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x (blockInterchange f g₁)).hom ▷ ((𝟙 x ⊗ₘ (𝟙 X' ⊗ₘ g₂)) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x ⊗ₘ (f ⊗ₘ 𝟙 Y)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ X' θ)).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x (blockInterchange_paste_swapH f θ)) rest

end Braided

end Cattrace.MonoidalBicategory
