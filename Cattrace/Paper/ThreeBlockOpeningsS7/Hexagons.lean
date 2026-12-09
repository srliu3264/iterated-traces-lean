import Cattrace.Paper.ThreeBlockOpeningsLetters
import Cattrace.Paper.PairSwapWordEquationCasts

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.Hexagons`: hexagon and cancellation sites of the S7 sorting (G2 lower hand)

For the proof of `Cattrace.ShadowDatum.shadowThreeBlockOpeningsAgree_S7` (`threeblock_s7/PLAN.md`; atoms `L1 … L14`, `R1 … R13`
in G3's numbering, `lean/.sandbox/G3/threeblock/S7_ATOMS.md`). Letters are bare interchangers `(interchanger f k).hom/.inv` in frames
`F ◁ (Λ ▷ R)` with the goal's 1-cell texts (`Cattrace.Paper.ThreeBlockOpeningsLetters`); currency: `CastWordₙ` facts
(`Cattrace.Paper.PairSwapCastWordAlgebra`).

**Site §5.3, the cancellation `L4 · L5 · L6`.** `L4 = (unitBlockMerge (Q ⊗ U) (F ⊗ U)).hom` merges the box block from its split
form `(U ⊗ (F ⊗ U)) ⊙ ((Q ⊗ U) ⊗ U)`, `L6 = (unitBlockMerge …).inv` splits it again, and between them `L5 = (unitBlockMerge dR.ev dP.ev).hom`
acts on the evaluation tail under the merged block. The tails of `L4` and of `L6` are the source and the target of `L5`'s tail up to
casts (`s7_tail_L4_eq`: the κ-cells `k14`, `pentagonInvPair`, `k16`, `rightTwoUnitor`, `k18`; `s7_tail_L6_eq`: `cyclicShift` unfolded and
`υ_I : lunit I = runit I`), so `L5` passes `L6` by `whisker_exchange` (`s7_frame_exchange`) and `L4 · L6` cancel (`s7_frame_cancel`):
the segment is the single letter `Σ_{E'_R,E'_P}⁻¹` in `L5`'s frame with the block in its SPLIT form (`s7_cancel_L4L6`).

**The hexagons (§5.1, §5.2 and the three triangles of PLAN §5.5) are one generic lemma.** Each is a 1-cell `f` passing two events in
either order while a 2-cell `θ : k₁ ≫ k₂ ⟶ k₁' ≫ k₂'` swaps the events: GM1 (`interchanger_naturality_right`) for `Σ_{f, −}` with both
interchangers split by (C) (`s7_pass_second`, and `s7_pass_second_inv` for the merges `μ = Σ⁻¹` the words contain); `s7_pass_first(_inv)`
is the same for a 2-cell on the first argument (GM1-left, (C-left)); `s7_nat_second_inv`, `s7_nat_first_inv` are the unsplit GM1 squares
for the slot letters of the return trips (§5.4), `s7_return_trip_first/second` the trips themselves (`Σ⁻¹ · α · Σ` = `α` on the other
side of the passed 1-cell); `s7_interchanger_comp_right/left_inv_eqToHom` are (C) for `.inv` letters. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Frames
variable {B : Type u} [Bicategory.{w, v} B]

/-- Two letters on disjoint segments under a two-level frame `u ◁ (v ◁ −)` exchange (`whisker_exchange`). -/
theorem s7_frame_exchange {a b c d e : B} (u : a ⟶ b) (v : b ⟶ c) {f g : c ⟶ d} (η : f ⟶ g) {h i : d ⟶ e} (θ : h ⟶ i) :
    u ◁ (v ◁ (f ◁ θ)) ≫ u ◁ (v ◁ (η ▷ i)) = u ◁ (v ◁ (η ▷ h)) ≫ u ◁ (v ◁ (g ◁ θ)) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp, whiskerLeft_comp]

/-- A cell and its inverse, whiskered alike under a two-level frame, cancel. -/
theorem s7_frame_cancel {a b c d e : B} (u : a ⟶ b) (v : b ⟶ c) {f g : c ⟶ d} (ε : f ≅ g) (T : d ⟶ e) :
    u ◁ (v ◁ (ε.hom ▷ T)) ≫ u ◁ (v ◁ (ε.inv ▷ T)) = 𝟙 _ := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id,
    whiskerLeft_id]

end Frames

section Passes
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The hexagons as GM1 + (C)

Every hexagon of the sorting (a 1-cell `f` passing two events in either order while a 2-cell `θ` swaps the events; §5.1, §5.2 and the
three triangles of PLAN §5.5) is one instance of GM1 (`interchanger_naturality_right/left`) with both interchangers split by (C):
`θ : k₁ ≫ k₂ ⟶ k₁' ≫ k₂'` acts on the second argument's word, `Σ_{f, k₁ ≫ k₂}` is `Σ_{f,k₁} · Σ_{f,k₂}`. The `_inv` forms are the ones
the words contain (merges `μ = Σ⁻¹`). -/

/-- GM1 in the second argument, `.inv` letters, no split: `Σ_{f,k}⁻¹ · (f ⊗ U) ◁ (U ⊗ β) = (U ⊗ β) ▷ (f ⊗ U) · Σ_{f,k'}⁻¹`. -/
theorem s7_nat_second_inv {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k') :
    (interchanger f k).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ (f ⊗ₘ 𝟙 Y') ≫ (interchanger f k').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact interchanger_naturality_right f β

/-- GM1 in the first argument, `.inv` letters, no split: `Σ_{f,k}⁻¹ · (α ⊗ U) ▷ (U ⊗ k) = (U ⊗ k) ◁ (α ⊗ U) · Σ_{f',k}⁻¹`. -/
theorem s7_nat_first_inv {X X' Y Y' : B} {f f' : X ⟶ X'} (α : f ⟶ f') (k : Y ⟶ Y') :
    (interchanger f k).inv ≫ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) =
      (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ≫ (interchanger f' k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact interchanger_naturality_left α k

/-- (C) inverted: `Σ_{f, k₁ ≫ k₂}⁻¹` is `(U ⊗ k₁) ◁ Σ_{f,k₂}⁻¹` then `Σ_{f,k₁}⁻¹ ▷ (U ⊗ k₂)` between casts (`f` passes `k₂` first). -/
theorem s7_interchanger_comp_right_inv_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    (interchanger f (k ≫ k')).inv =
      eqToHom (comp_comp_id_tensorHom_eq f k k').symm ≫ (𝟙 X ⊗ₘ k) ◁ (interchanger f k').inv ≫
        eqToHom (Bicategory.Strict.assoc (𝟙 X ⊗ₘ k) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ k')).symm ≫
        (interchanger f k).inv ▷ (𝟙 X' ⊗ₘ k') ≫ eqToHom (id_tensorHom_comp_comp_eq f k k').symm := by
  apply Iso.inv_ext
  rw [interchanger_comp_right_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, eqToHom_trans]

/-- (C-left) inverted: `Σ_{f ≫ f', k}⁻¹` is `Σ_{f,k}⁻¹ ▷ (f' ⊗ U)` then `(f ⊗ U) ◁ Σ_{f',k}⁻¹` between casts (`k` passes `f` first). -/
theorem s7_interchanger_comp_left_inv_eqToHom {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    (interchanger (f ≫ f') k).inv =
      eqToHom (comp_id_tensorHom_comp_eq f f' k).symm ≫ (interchanger f k).inv ▷ (f' ⊗ₘ 𝟙 Y') ≫
        eqToHom (Bicategory.Strict.assoc (f ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ k) (f' ⊗ₘ 𝟙 Y')) ≫
        (f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).inv ≫ eqToHom (comp_tensorHom_id_comp_eq f f' k).symm := by
  apply Iso.inv_ext
  rw [interchanger_comp_left_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, eqToHom_trans]

/-- **The hexagon, second argument, `.hom` letters.** `f` passes `k₁ ≫ k₂` after `θ` acted (left) or before (right). -/
theorem s7_pass_second {X X' Y Y₁ Y₁' Y' : B} (f : X ⟶ X') {k₁ : Y ⟶ Y₁} {k₂ : Y₁ ⟶ Y'} {k₁' : Y ⟶ Y₁'} {k₂' : Y₁' ⟶ Y'}
    (θ : k₁ ≫ k₂ ⟶ k₁' ≫ k₂') :
    (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ) ≫ eqToHom (id_tensorHom_comp_comp_eq f k₁' k₂') ≫
        (interchanger f k₁').hom ▷ (𝟙 X' ⊗ₘ k₂') ≫
        eqToHom (Bicategory.Strict.assoc (𝟙 X ⊗ₘ k₁') (f ⊗ₘ 𝟙 Y₁') (𝟙 X' ⊗ₘ k₂')) ≫
        (𝟙 X ⊗ₘ k₁') ◁ (interchanger f k₂').hom ≫ eqToHom (comp_comp_id_tensorHom_eq f k₁' k₂') =
      eqToHom (id_tensorHom_comp_comp_eq f k₁ k₂) ≫ (interchanger f k₁).hom ▷ (𝟙 X' ⊗ₘ k₂) ≫
        eqToHom (Bicategory.Strict.assoc (𝟙 X ⊗ₘ k₁) (f ⊗ₘ 𝟙 Y₁) (𝟙 X' ⊗ₘ k₂)) ≫
        (𝟙 X ⊗ₘ k₁) ◁ (interchanger f k₂).hom ≫ eqToHom (comp_comp_id_tensorHom_eq f k₁ k₂) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (f ⊗ₘ 𝟙 Y') := by
  have h := interchanger_naturality_right f θ
  rw [interchanger_comp_right_eqToHom, interchanger_comp_right_eqToHom] at h
  simpa only [Category.assoc] using h

/-- **The hexagon, second argument, `.inv` letters** (the merges of the words): `θ` first, then `f` passes `k₂'` and `k₁'`, equals
`f` passes `k₂` and `k₁`, then `θ`. -/
theorem s7_pass_second_inv {X X' Y Y₁ Y₁' Y' : B} (f : X ⟶ X') {k₁ : Y ⟶ Y₁} {k₂ : Y₁ ⟶ Y'} {k₁' : Y ⟶ Y₁'} {k₂' : Y₁' ⟶ Y'}
    (θ : k₁ ≫ k₂ ⟶ k₁' ≫ k₂') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (f ⊗ₘ 𝟙 Y') ≫ eqToHom (comp_comp_id_tensorHom_eq f k₁' k₂').symm ≫
        (𝟙 X ⊗ₘ k₁') ◁ (interchanger f k₂').inv ≫
        eqToHom (Bicategory.Strict.assoc (𝟙 X ⊗ₘ k₁') (f ⊗ₘ 𝟙 Y₁') (𝟙 X' ⊗ₘ k₂')).symm ≫
        (interchanger f k₁').inv ▷ (𝟙 X' ⊗ₘ k₂') ≫ eqToHom (id_tensorHom_comp_comp_eq f k₁' k₂').symm =
      eqToHom (comp_comp_id_tensorHom_eq f k₁ k₂).symm ≫ (𝟙 X ⊗ₘ k₁) ◁ (interchanger f k₂).inv ≫
        eqToHom (Bicategory.Strict.assoc (𝟙 X ⊗ₘ k₁) (f ⊗ₘ 𝟙 Y₁) (𝟙 X' ⊗ₘ k₂)).symm ≫
        (interchanger f k₁).inv ▷ (𝟙 X' ⊗ₘ k₂) ≫ eqToHom (id_tensorHom_comp_comp_eq f k₁ k₂).symm ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ) := by
  have h := s7_nat_second_inv f θ
  rw [s7_interchanger_comp_right_inv_eqToHom, s7_interchanger_comp_right_inv_eqToHom] at h
  simpa only [Category.assoc] using h.symm

/-- **The hexagon, first argument, `.hom` letters.** -/
theorem s7_pass_first {X X₁ X₁' X' Y Y' : B} {f₁ : X ⟶ X₁} {f₂ : X₁ ⟶ X'} {f₁' : X ⟶ X₁'} {f₂' : X₁' ⟶ X'}
    (α : f₁ ≫ f₂ ⟶ f₁' ≫ f₂') (k : Y ⟶ Y') :
    (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) ≫ eqToHom (comp_tensorHom_id_comp_eq f₁' f₂' k) ≫
        (f₁' ⊗ₘ 𝟙 Y) ◁ (interchanger f₂' k).hom ≫
        eqToHom (Bicategory.Strict.assoc (f₁' ⊗ₘ 𝟙 Y) (𝟙 X₁' ⊗ₘ k) (f₂' ⊗ₘ 𝟙 Y')).symm ≫
        (interchanger f₁' k).hom ▷ (f₂' ⊗ₘ 𝟙 Y') ≫ eqToHom (comp_id_tensorHom_comp_eq f₁' f₂' k) =
      eqToHom (comp_tensorHom_id_comp_eq f₁ f₂ k) ≫ (f₁ ⊗ₘ 𝟙 Y) ◁ (interchanger f₂ k).hom ≫
        eqToHom (Bicategory.Strict.assoc (f₁ ⊗ₘ 𝟙 Y) (𝟙 X₁ ⊗ₘ k) (f₂ ⊗ₘ 𝟙 Y')).symm ≫
        (interchanger f₁ k).hom ▷ (f₂ ⊗ₘ 𝟙 Y') ≫ eqToHom (comp_id_tensorHom_comp_eq f₁ f₂ k) ≫
        (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) := by
  have h := interchanger_naturality_left α k
  rw [interchanger_comp_left_eqToHom, interchanger_comp_left_eqToHom] at h
  simpa only [Category.assoc] using h

/-- **The hexagon, first argument, `.inv` letters.** -/
theorem s7_pass_first_inv {X X₁ X₁' X' Y Y' : B} {f₁ : X ⟶ X₁} {f₂ : X₁ ⟶ X'} {f₁' : X ⟶ X₁'} {f₂' : X₁' ⟶ X'}
    (α : f₁ ≫ f₂ ⟶ f₁' ≫ f₂') (k : Y ⟶ Y') :
    (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ≫ eqToHom (comp_id_tensorHom_comp_eq f₁' f₂' k).symm ≫
        (interchanger f₁' k).inv ▷ (f₂' ⊗ₘ 𝟙 Y') ≫
        eqToHom (Bicategory.Strict.assoc (f₁' ⊗ₘ 𝟙 Y) (𝟙 X₁' ⊗ₘ k) (f₂' ⊗ₘ 𝟙 Y')) ≫
        (f₁' ⊗ₘ 𝟙 Y) ◁ (interchanger f₂' k).inv ≫ eqToHom (comp_tensorHom_id_comp_eq f₁' f₂' k).symm =
      eqToHom (comp_id_tensorHom_comp_eq f₁ f₂ k).symm ≫ (interchanger f₁ k).inv ▷ (f₂ ⊗ₘ 𝟙 Y') ≫
        eqToHom (Bicategory.Strict.assoc (f₁ ⊗ₘ 𝟙 Y) (𝟙 X₁ ⊗ₘ k) (f₂ ⊗ₘ 𝟙 Y')) ≫
        (f₁ ⊗ₘ 𝟙 Y) ◁ (interchanger f₂ k).inv ≫ eqToHom (comp_tensorHom_id_comp_eq f₁ f₂ k).symm ≫
        (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) := by
  have h := s7_nat_first_inv α k
  rw [s7_interchanger_comp_left_inv_eqToHom, s7_interchanger_comp_left_inv_eqToHom] at h
  simpa only [Category.assoc] using h.symm

/-- **Return trip, first argument** (§5.4): a 2-cell `α` on the first argument's word between `Σ_{f,k}⁻¹` and `Σ_{f',k}` is the same
2-cell on the other side of `k`: `Σ_{f,k}⁻¹ · (α ⊗ U) ▷ (U ⊗ k) · Σ_{f',k} = (U ⊗ k) ◁ (α ⊗ U)`. -/
theorem s7_return_trip_first {X X' Y Y' : B} {f f' : X ⟶ X'} (α : f ⟶ f') (k : Y ⟶ Y') :
    (interchanger f k).inv ≫ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) ≫ (interchanger f' k).hom =
      (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) := by
  rw [← Category.assoc, s7_nat_first_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Return trip, second argument**: `Σ_{f,k}⁻¹ · (f ⊗ U) ◁ (U ⊗ β) · Σ_{f,k'} = (U ⊗ β) ▷ (f ⊗ U)`. -/
theorem s7_return_trip_second {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k') :
    (interchanger f k).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ≫ (interchanger f k').hom =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ (f ⊗ₘ 𝟙 Y') := by
  rw [← Category.assoc, s7_nat_second_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The N-step of a slot letter, second argument** (PLAN §4, §6.3): the slot `f ⊗ β` read with the 2-cell AFTER `f`,
`(f ⊗ U) ◁ (U_{X'} ⊗ β)`, is `Σ_{f,k} · (U_X ⊗ β) ▷ (f ⊗ U) · Σ_{f,k'}⁻¹` (the 2-cell BEFORE `f`) — GM1, not a cast. -/
theorem s7_nstep_second {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k') :
    (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) =
      (interchanger f k).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ (f ⊗ₘ 𝟙 Y') ≫ (interchanger f k').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact interchanger_naturality_right f β

/-- **The N-step of a slot letter, first argument**: `(α ⊗ U) ▷ (U ⊗ k)` is `Σ_{f,k} · (U ⊗ k) ◁ (α ⊗ U) · Σ_{f',k}⁻¹`. -/
theorem s7_nstep_first {X X' Y Y' : B} {f f' : X ⟶ X'} (α : f ⟶ f') (k : Y ⟶ Y') :
    (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) =
      (interchanger f k).hom ≫ (𝟙 X ⊗ₘ k) ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ≫ (interchanger f' k).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact interchanger_naturality_left α k

/-- **`s7_pass_second_inv` in a frame `u ◁ (− ▷ rest)`**, each letter in the convention form `F ◁ (Λ ▷ R)`, the casts between the
letters taken as hypotheses (any proofs): the three-letter segment `θ-slot · Σ_{f,k₂'}⁻¹ · Σ_{f,k₁'}⁻¹` is the cast word
`Σ_{f,k₂}⁻¹ · Σ_{f,k₁}⁻¹ · θ-slot` (`CastWord₃`); apply with the goal's casts and `rw [reassoc_of% e]` on the equation obtained. -/
theorem s7_pass_second_inv_framed {A T X X' Y Y₁ Y₁' Y' : B} (u : A ⟶ X ⊗ Y) (f : X ⟶ X') {k₁ : Y ⟶ Y₁} {k₂ : Y₁ ⟶ Y'}
    {k₁' : Y ⟶ Y₁'} {k₂' : Y₁' ⟶ Y'} (θ : k₁ ≫ k₂ ⟶ k₁' ≫ k₂') (rest : X' ⊗ Y' ⟶ T)
    (h₁ : u ≫ ((𝟙 X ⊗ₘ (k₁' ≫ k₂')) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)) =
      u ≫ ((𝟙 X ⊗ₘ k₁') ≫ (((𝟙 X ⊗ₘ k₂') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)))
    (h₂ : u ≫ ((𝟙 X ⊗ₘ k₁') ≫ (((f ⊗ₘ 𝟙 Y₁') ≫ (𝟙 X' ⊗ₘ k₂')) ≫ rest)) =
      u ≫ (((𝟙 X ⊗ₘ k₁') ≫ (f ⊗ₘ 𝟙 Y₁')) ≫ ((𝟙 X' ⊗ₘ k₂') ≫ rest))) :
    CastWord₃
      (u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest)) ≫ eqToHom h₁ ≫
        u ◁ ((𝟙 X ⊗ₘ k₁') ◁ ((interchanger f k₂').inv ▷ rest)) ≫ eqToHom h₂ ≫
        u ◁ ((interchanger f k₁').inv ▷ ((𝟙 X' ⊗ₘ k₂') ≫ rest)))
      (u ◁ ((𝟙 X ⊗ₘ k₁) ◁ ((interchanger f k₂).inv ▷ rest)))
      (u ◁ ((interchanger f k₁).inv ▷ ((𝟙 X' ⊗ₘ k₂) ≫ rest)))
      (u ◁ ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ) ▷ rest))) := by
  have h := congrArg (fun η => u ◁ (η ▷ rest)) (s7_pass_second_inv f θ)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whiskerRight_whiskerRight_eq, whisker_assoc,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [eqToHom_comp_iff] at h
  simp only [eqToHom_trans_assoc] at h
  refine ⟨?_, by simp only [Category.assoc], ?_, ?_, ?_⟩
  · show u ≫ ((𝟙 X ⊗ₘ (k₁ ≫ k₂)) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ ((𝟙 X ⊗ₘ k₁) ≫ (((𝟙 X ⊗ₘ k₂) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest))
    rw [id_tensorHom_comp]; simp only [Category.assoc]
  · show u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k₁)) ≫ ((𝟙 X' ⊗ₘ k₂) ≫ rest)) = u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ (k₁ ≫ k₂)) ≫ rest))
    rw [id_tensorHom_comp]; simp only [Category.assoc]
  · show u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ (k₁' ≫ k₂')) ≫ rest)) = u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k₁')) ≫ ((𝟙 X' ⊗ₘ k₂') ≫ rest))
    rw [id_tensorHom_comp]; simp only [Category.assoc]
  rw [← cancel_mono (eqToHom (show u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k₁')) ≫ ((𝟙 X' ⊗ₘ k₂') ≫ rest)) =
    u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ (k₁' ≫ k₂'))) ≫ rest) by rw [id_tensorHom_comp]; simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans]
  exact h

/-- **`s7_pass_first_inv` in a frame `u ◁ (− ▷ rest)`** (letters in convention form, casts as hypotheses). -/
theorem s7_pass_first_inv_framed {A T X X₁ X₁' X' Y Y' : B} (u : A ⟶ X ⊗ Y) {f₁ : X ⟶ X₁} {f₂ : X₁ ⟶ X'} {f₁' : X ⟶ X₁'}
    {f₂' : X₁' ⟶ X'} (α : f₁ ≫ f₂ ⟶ f₁' ≫ f₂') (k : Y ⟶ Y') (rest : X' ⊗ Y' ⟶ T)
    (h₁ : u ≫ ((𝟙 X ⊗ₘ k) ≫ (((f₁' ≫ f₂') ⊗ₘ 𝟙 Y') ≫ rest)) =
      u ≫ (((𝟙 X ⊗ₘ k) ≫ (f₁' ⊗ₘ 𝟙 Y')) ≫ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest)))
    (h₂ : u ≫ (((f₁' ⊗ₘ 𝟙 Y) ≫ (𝟙 X₁' ⊗ₘ k)) ≫ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest)) =
      u ≫ ((f₁' ⊗ₘ 𝟙 Y) ≫ (((𝟙 X₁' ⊗ₘ k) ≫ (f₂' ⊗ₘ 𝟙 Y')) ≫ rest))) :
    CastWord₃
      (u ◁ ((𝟙 X ⊗ₘ k) ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ▷ rest)) ≫ eqToHom h₁ ≫
        u ◁ ((interchanger f₁' k).inv ▷ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest)) ≫ eqToHom h₂ ≫
        u ◁ ((f₁' ⊗ₘ 𝟙 Y) ◁ ((interchanger f₂' k).inv ▷ rest)))
      (u ◁ ((interchanger f₁ k).inv ▷ ((f₂ ⊗ₘ 𝟙 Y') ≫ rest)))
      (u ◁ ((f₁ ⊗ₘ 𝟙 Y) ◁ ((interchanger f₂ k).inv ▷ rest)))
      (u ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ ((𝟙 X' ⊗ₘ k) ≫ rest))) := by
  have h := congrArg (fun η => u ◁ (η ▷ rest)) (s7_pass_first_inv α k)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whiskerRight_whiskerRight_eq, whisker_assoc,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [eqToHom_comp_iff] at h
  simp only [eqToHom_trans_assoc] at h
  refine ⟨?_, by simp only [Category.assoc], ?_, ?_, ?_⟩
  · show u ≫ ((𝟙 X ⊗ₘ k) ≫ (((f₁ ≫ f₂) ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ (((𝟙 X ⊗ₘ k) ≫ (f₁ ⊗ₘ 𝟙 Y')) ≫ ((f₂ ⊗ₘ 𝟙 Y') ≫ rest))
    rw [comp_tensorHom_id]; simp only [Category.assoc]
  · show u ≫ ((f₁ ⊗ₘ 𝟙 Y) ≫ (((f₂ ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest)) = u ≫ (((f₁ ≫ f₂) ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest))
    rw [comp_tensorHom_id]; simp only [Category.assoc]
  · show u ≫ (((f₁' ≫ f₂') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)) = u ≫ ((f₁' ⊗ₘ 𝟙 Y) ≫ (((f₂' ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest))
    rw [comp_tensorHom_id]; simp only [Category.assoc]
  rw [← cancel_mono (eqToHom (show u ≫ ((f₁' ⊗ₘ 𝟙 Y) ≫ (((f₂' ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest)) =
    u ≫ ((((f₁' ≫ f₂') ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) by rw [comp_tensorHom_id]; simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans]
  exact h

/-- **`s7_pass_second` in a frame `u ◁ (− ▷ rest)`** (`.hom` letters; letters in convention form, casts as hypotheses). -/
theorem s7_pass_second_framed {A T X X' Y Y₁ Y₁' Y' : B} (u : A ⟶ X ⊗ Y) (f : X ⟶ X') {k₁ : Y ⟶ Y₁} {k₂ : Y₁ ⟶ Y'}
    {k₁' : Y ⟶ Y₁'} {k₂' : Y₁' ⟶ Y'} (θ : k₁ ≫ k₂ ⟶ k₁' ≫ k₂') (rest : X' ⊗ Y' ⟶ T)
    (h₁ : u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ (k₁' ≫ k₂')) ≫ rest)) =
      u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k₁')) ≫ ((𝟙 X' ⊗ₘ k₂') ≫ rest)))
    (h₂ : u ≫ (((𝟙 X ⊗ₘ k₁') ≫ (f ⊗ₘ 𝟙 Y₁')) ≫ ((𝟙 X' ⊗ₘ k₂') ≫ rest)) =
      u ≫ ((𝟙 X ⊗ₘ k₁') ≫ (((f ⊗ₘ 𝟙 Y₁') ≫ (𝟙 X' ⊗ₘ k₂')) ≫ rest))) :
    CastWord₃
      (u ◁ ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ) ▷ rest)) ≫ eqToHom h₁ ≫
        u ◁ ((interchanger f k₁').hom ▷ ((𝟙 X' ⊗ₘ k₂') ≫ rest)) ≫ eqToHom h₂ ≫
        u ◁ ((𝟙 X ⊗ₘ k₁') ◁ ((interchanger f k₂').hom ▷ rest)))
      (u ◁ ((interchanger f k₁).hom ▷ ((𝟙 X' ⊗ₘ k₂) ≫ rest)))
      (u ◁ ((𝟙 X ⊗ₘ k₁) ◁ ((interchanger f k₂).hom ▷ rest)))
      (u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest))) := by
  have h := congrArg (fun η => u ◁ (η ▷ rest)) (s7_pass_second f θ)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whiskerRight_whiskerRight_eq, whisker_assoc,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [eqToHom_comp_iff] at h
  simp only [eqToHom_trans_assoc] at h
  refine ⟨?_, by simp only [Category.assoc], ?_, ?_, ?_⟩
  · show u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ (k₁ ≫ k₂)) ≫ rest)) = u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k₁)) ≫ ((𝟙 X' ⊗ₘ k₂) ≫ rest))
    rw [id_tensorHom_comp]; simp only [Category.assoc]
  · show u ≫ ((𝟙 X ⊗ₘ k₁) ≫ (((𝟙 X ⊗ₘ k₂) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) = u ≫ ((𝟙 X ⊗ₘ (k₁ ≫ k₂)) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest))
    rw [id_tensorHom_comp]; simp only [Category.assoc]
  · show u ≫ ((𝟙 X ⊗ₘ (k₁' ≫ k₂')) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ ((𝟙 X ⊗ₘ k₁') ≫ (((𝟙 X ⊗ₘ k₂') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest))
    rw [id_tensorHom_comp]; simp only [Category.assoc]
  rw [← cancel_mono (eqToHom (show u ≫ ((𝟙 X ⊗ₘ k₁') ≫ (((𝟙 X ⊗ₘ k₂') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest)) =
    u ≫ (((𝟙 X ⊗ₘ (k₁' ≫ k₂')) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest) by rw [id_tensorHom_comp]; simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans]
  exact h

/-- **`s7_pass_first` in a frame `u ◁ (− ▷ rest)`** (`.hom` letters). -/
theorem s7_pass_first_framed {A T X X₁ X₁' X' Y Y' : B} (u : A ⟶ X ⊗ Y) {f₁ : X ⟶ X₁} {f₂ : X₁ ⟶ X'} {f₁' : X ⟶ X₁'}
    {f₂' : X₁' ⟶ X'} (α : f₁ ≫ f₂ ⟶ f₁' ≫ f₂') (k : Y ⟶ Y') (rest : X' ⊗ Y' ⟶ T)
    (h₁ : u ≫ (((f₁' ≫ f₂') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)) =
      u ≫ ((f₁' ⊗ₘ 𝟙 Y) ≫ (((f₂' ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest)))
    (h₂ : u ≫ ((f₁' ⊗ₘ 𝟙 Y) ≫ (((𝟙 X₁' ⊗ₘ k) ≫ (f₂' ⊗ₘ 𝟙 Y')) ≫ rest)) =
      u ≫ (((f₁' ⊗ₘ 𝟙 Y) ≫ (𝟙 X₁' ⊗ₘ k)) ≫ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest))) :
    CastWord₃
      (u ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ ((𝟙 X' ⊗ₘ k) ≫ rest)) ≫ eqToHom h₁ ≫
        u ◁ ((f₁' ⊗ₘ 𝟙 Y) ◁ ((interchanger f₂' k).hom ▷ rest)) ≫ eqToHom h₂ ≫
        u ◁ ((interchanger f₁' k).hom ▷ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest)))
      (u ◁ ((f₁ ⊗ₘ 𝟙 Y) ◁ ((interchanger f₂ k).hom ▷ rest)))
      (u ◁ ((interchanger f₁ k).hom ▷ ((f₂ ⊗ₘ 𝟙 Y') ≫ rest)))
      (u ◁ ((𝟙 X ⊗ₘ k) ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ▷ rest))) := by
  have h := congrArg (fun η => u ◁ (η ▷ rest)) (s7_pass_first α k)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whiskerRight_whiskerRight_eq, whisker_assoc,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [eqToHom_comp_iff] at h
  simp only [eqToHom_trans_assoc] at h
  refine ⟨?_, by simp only [Category.assoc], ?_, ?_, ?_⟩
  · show u ≫ (((f₁ ≫ f₂) ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)) = u ≫ ((f₁ ⊗ₘ 𝟙 Y) ≫ (((f₂ ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest))
    rw [comp_tensorHom_id]; simp only [Category.assoc]
  · show u ≫ (((𝟙 X ⊗ₘ k) ≫ (f₁ ⊗ₘ 𝟙 Y')) ≫ ((f₂ ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ ((𝟙 X ⊗ₘ k) ≫ (((f₁ ≫ f₂) ⊗ₘ 𝟙 Y') ≫ rest))
    rw [comp_tensorHom_id]; simp only [Category.assoc]
  · show u ≫ ((𝟙 X ⊗ₘ k) ≫ (((f₁' ≫ f₂') ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ (((𝟙 X ⊗ₘ k) ≫ (f₁' ⊗ₘ 𝟙 Y')) ≫ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest))
    rw [comp_tensorHom_id]; simp only [Category.assoc]
  rw [← cancel_mono (eqToHom (show u ≫ (((𝟙 X ⊗ₘ k) ≫ (f₁' ⊗ₘ 𝟙 Y')) ≫ ((f₂' ⊗ₘ 𝟙 Y') ≫ rest)) =
    u ≫ (((𝟙 X ⊗ₘ k) ≫ ((f₁' ≫ f₂') ⊗ₘ 𝟙 Y')) ≫ rest) by rw [comp_tensorHom_id]; simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans]
  exact h

/-- **Return trip, first argument, framed**: `Σ_{f,k}⁻¹ · (α ⊗ U) ▷ (U ⊗ k) · Σ_{f',k}` under `u ◁ (− ▷ rest)` is the letter `(U ⊗ k) ◁ (α ⊗ U)`. -/
theorem s7_return_trip_first_framed {A T X X' Y Y' : B} (u : A ⟶ X ⊗ Y) {f f' : X ⟶ X'} (α : f ⟶ f') (k : Y ⟶ Y')
    (rest : X' ⊗ Y' ⟶ T)
    (h₁ : u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) = u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)))
    (h₂ : u ≫ ((f' ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)) = u ≫ (((f' ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest)) :
    CastWord₁
      (u ◁ ((interchanger f k).inv ▷ rest) ≫ eqToHom h₁ ≫
        u ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ ((𝟙 X' ⊗ₘ k) ≫ rest)) ≫ eqToHom h₂ ≫
        u ◁ ((interchanger f' k).hom ▷ rest))
      (u ◁ ((𝟙 X ⊗ₘ k) ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ▷ rest))) := by
  have h := congrArg (fun η => u ◁ (η ▷ rest)) (s7_return_trip_first α k)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    whiskerRight_whiskerRight_eq, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
  exact ⟨_, _, h⟩

/-- **Return trip, second argument, framed**: `Σ_{f,k}⁻¹ · (f ⊗ U) ◁ (U ⊗ β) · Σ_{f,k'}` under `u ◁ (− ▷ rest)` is the letter `(U ⊗ β) ▷ (f ⊗ U)`. -/
theorem s7_return_trip_second_framed {A T X X' Y Y' : B} (u : A ⟶ X ⊗ Y) (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k')
    (rest : X' ⊗ Y' ⟶ T)
    (h₁ : u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) = u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)))
    (h₂ : u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k') ≫ rest)) = u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k')) ≫ rest)) :
    CastWord₁
      (u ◁ ((interchanger f k).inv ▷ rest) ≫ eqToHom h₁ ≫
        u ◁ ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ▷ rest)) ≫ eqToHom h₂ ≫
        u ◁ ((interchanger f k').hom ▷ rest))
      (u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest))) := by
  have h := congrArg (fun η => u ◁ (η ▷ rest)) (s7_return_trip_second f β)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    whiskerRight_whiskerRight_eq, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
  exact ⟨_, _, h⟩

end Passes

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Site456

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The tail of `L6` (the goal's `cyclicShift R R' P P' ≫ (E'_R ⊗ E'_P) ≫ lunit I`) is the target tail of `L5`: `cyclicShift` unfolded
and `υ_I : lunit I = runit I` (`isCast_unitorsAgreeIso`). -/
theorem s7_tail_L6_eq :
    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
      assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫
        (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B) := by
  rw [(isCast_unitorsAgreeIso (B := B)).choose]
  simp only [cyclicShift, Category.assoc]

/-- The tail of `L4` (the goal's `a• ≫ (a ⊗ U) ≫ ((U ⊗ E'_P) ⊗ U) ≫ (r ⊗ U) ≫ b ≫ E'_R`) is the source tail of `L5`, by the κ-cells
`k14 dR dP`, `pentagonInvPair`, `k16 dR dP`, `rightTwoUnitor`, `k18 dR` (all casts, `PairSwapWordEquationCastsK`; the two-datum form of
`tailNoBox_eq`). -/
theorem s7_tail_L4_eq :
    assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
      assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫
        (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫
        ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  have e14 := (isCast_k14 dR dP).choose
  have e15 := (isCast_pentagonInvPair dR.dual R dP.dual P).choose
  have e16 := (isCast_k16 dR dP).choose
  have e17 := (isCast_rightTwoUnitor dR.dual R).choose
  have e18 := (isCast_k18 dR).choose
  unfold rightTwoUnitorSrc rightTwoUnitorTgt at e17
  rw [reassoc_of% e14, e15]
  simp only [Category.assoc]
  rw [reassoc_of% e16, ← reassoc_of% e17, e18]

/-- **Site §5.3.** The goal segment `L4 ≫ c₄ ≫ L5 ≫ c₅ ≫ L6` of the left side (`c₄ = eqToHom pf24`, `c₅ = eqToHom pf23`; any proofs
`h₁ h₂` of those 1-cell equations) is the single letter `Σ_{E'_R,E'_P}⁻¹ = (interchanger dR.ev dP.ev).inv` in the frame of `L5`, the
box block `(Q ⊗ U_{P'}) ⊗ (F ⊗ U_{R'})` replaced by its split form `(U_{P⊗P'} ⊗ (F ⊗ U_{R'})) ⊙ ((Q ⊗ U_{P'}) ⊗ U_{P⊗R'})` (the source of
`L4`): `L5` passes `L6` by `whisker_exchange` and `L4 · L6 = 𝟙` (`F = M ≫ dS.T ≫ N`). -/
theorem s7_cancel_L4L6
    (h₁ : lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫
            assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
          lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫
            assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫
            (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫
            ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))
    (h₂ : lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫
            assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫
            (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B) =
          dR.passengerTop dS dP M N Q) :
    CastWord₁
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ dR.coev) ◁
          ((unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).hom ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
              (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫
        eqToHom h₁ ≫
        lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁
              ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B))))))))) ≫
        eqToHom h₂ ≫
        lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ dR.coev) ◁
          ((unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).inv ▷
            (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))))
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ dR.coev) ◁
        (((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁
              ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) := by
  obtain ⟨p₅, q₅, h₅⟩ := unitBlockMerge_castWord₁ dR.ev dP.ev
  refine ⟨?p, ?q, ?main⟩
  case main =>
    conv_lhs =>
      rw [whiskerRight_eq_of_eq (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).inv (s7_tail_L6_eq dR dP),
        whiskerRight_eq_of_eq (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).hom (s7_tail_L4_eq dR dP)]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% s7_frame_exchange, reassoc_of% s7_frame_cancel, h₅]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc]

/-- The goal frame of L13/L14 (six whiskerings), with the inner cell as parameter. -/
local notation "F₁₄[" θ "]" =>
  lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
    (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
      (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ θ)))))

/-- **The N-step of the left `o` (L14)** for ac25's (F) slide (PLAN §4; ac25/NOTES.md 01:40Z). In the slot reading
`(E'_R ⊗ U_{X₁₄}) ◁ ((U_I ⊗ β) ▷ lunit I)` of L14's slot (`β : w ⟶ w'` the slot 2-cell on `X₁₄ = P' ⊗ ((P ⊗ S') ⊗ S)`, in whatever letter
form ac25 delivers it), the atom is the cast word `Σ_{E'_R,w} · (U_{R'⊗R} ⊗ β) ▷ (E'_R ⊗ U_I) · Σ_{E'_R,w'}⁻¹` in the goal frame `F₁₄`:
`o` passes BEFORE `E'_R`, creating the two `Σ_{E'_R,−}` letters (the `n`/`g` family of the twin §5.2), by GM1 (`s7_nstep_second`). -/
theorem s7_nstep_L14 {w w' : dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S) ⟶ unitObj B} (β : w ⟶ w') :
    CastWord₃
      (F₁₄[(dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ β) ▷ lunit (unitObj B))])
      (F₁₄[(interchanger dR.ev w).hom ▷ lunit (unitObj B)])
      (F₁₄[(tensorFun B).map₂ (𝟙 (𝟙 (ShadowSide.lower.pair dR.dual R)) ×ₘ β) ▷
        ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))])
      (F₁₄[(interchanger dR.ev w').inv ▷ lunit (unitObj B)]) := by
  refine ⟨?p, ?q, ?r, ?s, ?main⟩
  case main =>
    conv_lhs =>
      rw [whiskerLeft_whiskerRight_eq' (dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S)))
          ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ β)) (lunit (unitObj B)),
        s7_nstep_second, comp_whiskerRight, comp_whiskerRight,
        whiskerRight_whiskerRight_eq _ (dR.ev ⊗ₘ 𝟙 (unitObj B)) (lunit (unitObj B))]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans,
        eqToHom_trans_assoc]

end Site456

end ShadowDatum

end Cattrace
