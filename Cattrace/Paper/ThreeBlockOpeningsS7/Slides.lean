import Cattrace.Paper.ThreeBlockOpeningsLetters
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.Slides`: slot unwrapping, exchanges and slides of the (O) S7 sorting (G2 hand ac25)

For the S7 sorting of `lem_shadow_three_block_openings_agree_lower` (`Cattrace.ShadowDatum.shadowThreeBlockOpeningsAgree_S7`,
`threeblock_s7/PLAN.md` §4, §6). Part 1, the toolkit: generic `CastWord₁` rules (`Cattrace.Paper.PairSwapCastWordAlgebra`) for

* the slot `(tensorFun B).map₂ (𝟙 k ×ₘ θ)` / `(θ ×ₘ 𝟙 k)` of a 2-cell beside a 1-cell `k`: the cubical cast `tensorHom_eq_comp`
  (`s7_slot_left/right`, from `blockUnitMerge_natural_right/left` and T2), then `𝟙 Z ⊗ −` / `− ⊗ 𝟙 W` through whiskers
  (`s7_tl_whiskerLeft/Right`, `s7_tr_whiskerLeft/Right`: the tensorators `tensorLeftComp`/`tensorRightComp` are casts), the unit laws
  (`s7_tl_unit`, `s7_tr_unit`: `𝟙 I ⊗ θ`, `θ ⊗ 𝟙 I` are `θ` up to casts), and (D-ii)/(D-i) with the conjugating 1-cells `assoc`/`assocInv`
  WRITTEN OUT on the letter's side (`s7_dii_hom/inv`, `s7_di_hom/inv`), since `𝟙 Z ⊗ Σ_{f,k}` and `Σ_{𝟙 Z ⊗ f, k}` live in different
  hom-categories (`tensorObj_assoc` is propositional);
* `s7_reconj_assoc/assocInv`: re-conjugation `θ = cast ≫ (a• ◁ ((a ◁ θ) ▷ a•)) ▷ a ≫ cast` in a strict `B`;
* `CastWord₁.map₂_id_left/right`: `map₂ (𝟙 k ×ₘ −)` preserves `CastWord₁`; `CastWord₂.s7_exchange(')`: the two-letter `whisker_exchange`.
  (The reversal `CastWord₁.symm` is the landed one of `PairSwapWordEquationMirrorCasts`; nothing here needs it.)

Part 2 (the instance): `s7_unwrap_L7 … s7_unwrap_R13`, the slot atoms of the goal (G3's numbering `S7_ATOMS.md`) as outer letters in the
form `F ◁ (Λ ▷ R)` with the goal's 1-cell texts. Conventions: PLAN.md §8. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section CastWordGeneric

variable {B : Type u} [Bicategory.{w, v} B]

/-- The exchange of two adjacent letters on disjoint segments (`whisker_exchange`): `f ◁ η ; θ ▷ i` is `θ ▷ h ; g ◁ η`. -/
theorem CastWord₂.s7_exchange {X Y Z : B} {φ ψ : X ⟶ Z} {ω : φ ⟶ ψ} {f g : X ⟶ Y} {θ : f ⟶ g} {h i : Y ⟶ Z} {η : h ⟶ i}
    (hw : CastWord₂ ω (f ◁ η) (θ ▷ i)) : CastWord₂ ω (θ ▷ h) (g ◁ η) := by
  obtain ⟨p, q, r, rfl⟩ := hw
  refine ⟨p, rfl, r, ?_⟩
  rw [eqToHom_refl _ q, eqToHom_refl, Category.id_comp, Category.id_comp, ← Category.assoc (f ◁ η), whisker_exchange, Category.assoc]

/-- The exchange in the other direction: `θ ▷ h ; g ◁ η` is `f ◁ η ; θ ▷ i`. -/
theorem CastWord₂.s7_exchange' {X Y Z : B} {φ ψ : X ⟶ Z} {ω : φ ⟶ ψ} {f g : X ⟶ Y} {θ : f ⟶ g} {h i : Y ⟶ Z} {η : h ⟶ i}
    (hw : CastWord₂ ω (θ ▷ h) (g ◁ η)) : CastWord₂ ω (f ◁ η) (θ ▷ i) := by
  obtain ⟨p, q, r, rfl⟩ := hw
  refine ⟨p, rfl, r, ?_⟩
  rw [eqToHom_refl _ q, eqToHom_refl, Category.id_comp, Category.id_comp, ← Category.assoc (θ ▷ h), ← whisker_exchange, Category.assoc]

end CastWordGeneric

section CastWordMap₂

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `map₂ (𝟙 k ×ₘ −)` preserves one-letter words (the casts `𝟙 k ⊗ eqToHom` are casts, `tensor_map₂_id_eqToHom`). -/
theorem CastWord₁.map₂_id_left {X X' Y Y' : B} (k : X ⟶ X') {f g : Y ⟶ Y'} {θ : f ⟶ g} {a b : Y ⟶ Y'} {L : a ⟶ b}
    (h : CastWord₁ θ L) :
    CastWord₁ ((tensorFun B).map₂ (𝟙 k ×ₘ θ : (k ×ₘ f) ⟶ (k ×ₘ g))) ((tensorFun B).map₂ (𝟙 k ×ₘ L : (k ×ₘ a) ⟶ (k ×ₘ b))) := by
  obtain ⟨p, q, rfl⟩ := h
  refine ⟨congrArg (fun x => k ⊗ₘ x) p, congrArg (fun x => k ⊗ₘ x) q, ?_⟩
  rw [← tensor_map₂_id_eqToHom k p, ← tensor_map₂_id_eqToHom k q, ← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- `map₂ (− ×ₘ 𝟙 k)` preserves one-letter words. -/
theorem CastWord₁.map₂_id_right {X X' Y Y' : B} {f g : X ⟶ X'} {θ : f ⟶ g} {a b : X ⟶ X'} {L : a ⟶ b}
    (h : CastWord₁ θ L) (k : Y ⟶ Y') :
    CastWord₁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 k : (f ×ₘ k) ⟶ (g ×ₘ k))) ((tensorFun B).map₂ (L ×ₘ 𝟙 k : (a ×ₘ k) ⟶ (b ×ₘ k))) := by
  obtain ⟨p, q, rfl⟩ := h
  refine ⟨congrArg (fun x => x ⊗ₘ k) p, congrArg (fun x => x ⊗ₘ k) q, ?_⟩
  rw [← tensor_map₂_eqToHom_id p k, ← tensor_map₂_eqToHom_id q k, ← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

end CastWordMap₂

namespace MonoidalBicategory

section Toolkit

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Re-conjugation by inverse pairs of 1-cells (`B` strict) -/

/-- `θ = cast ≫ (θ ▷ v) ▷ v' ≫ cast` when `v ≫ v' = 𝟙`. -/
theorem s7_reconj_right {A C C' : B} (v : C' ⟶ C) (v' : C ⟶ C') (hv : v ≫ v' = 𝟙 C') {f g : A ⟶ C'} (θ : f ⟶ g) :
    CastWord₁ θ ((θ ▷ v) ▷ v') := by
  obtain ⟨p, q, hq⟩ := (CastWord₁.whiskerRight_comp' θ v v').trans (CastWord₁.whiskerRight_id θ hv)
  exact ⟨p.symm, q.symm, by rw [hq]; simp⟩

/-- `θ = cast ≫ u' ◁ (u ◁ θ) ≫ cast` when `u' ≫ u = 𝟙`. -/
theorem s7_reconj_left {A A' C : B} (u : A ⟶ A') (u' : A' ⟶ A) (hu : u' ≫ u = 𝟙 A') {f g : A' ⟶ C} (θ : f ⟶ g) :
    CastWord₁ θ (u' ◁ (u ◁ θ)) := by
  obtain ⟨p, q, hq⟩ := (CastWord₁.comp_whiskerLeft' u' u θ).trans (CastWord₁.whiskerLeft_id hu θ)
  exact ⟨p.symm, q.symm, by rw [hq]; simp⟩

/-- Re-conjugation on both sides: `θ = cast ≫ (u' ◁ ((u ◁ θ) ▷ v)) ▷ v' ≫ cast`. -/
theorem s7_reconj {A A' C C' : B} (u : A ⟶ A') (u' : A' ⟶ A) (hu : u' ≫ u = 𝟙 A') (v : C' ⟶ C) (v' : C ⟶ C')
    (hv : v ≫ v' = 𝟙 C') {f g : A' ⟶ C'} (θ : f ⟶ g) :
    CastWord₁ θ ((u' ◁ ((u ◁ θ) ▷ v)) ▷ v') := by
  have h₁ : CastWord₁ (u' ◁ (((u ◁ θ) ▷ v) ▷ v')) ((u' ◁ ((u ◁ θ) ▷ v)) ▷ v') :=
    CastWord₁.whiskerLeft_whiskerRight' _ _ _
  have h₂ : CastWord₁ (u ◁ θ) (((u ◁ θ) ▷ v) ▷ v') := s7_reconj_right v v' hv _
  exact ((s7_reconj_left u u' hu θ).trans (h₂.whiskerLeft u')).trans h₁

/-- Re-conjugation by `a•_{X,Y,Z} ◁ − ▷ a_{X',Y',Z'}` inside `a ◁ − ▷ a•`: `θ` on `(X ⊗ Y) ⊗ Z`-words. -/
theorem s7_reconj_assocInv {X Y Z X' Y' Z' : B} {f g : (X ⊗ Y) ⊗ Z ⟶ (X' ⊗ Y') ⊗ Z'} (θ : f ⟶ g) :
    CastWord₁ θ ((assoc X Y Z ◁ ((assocInv X Y Z ◁ θ) ▷ assoc X' Y' Z')) ▷ assocInv X' Y' Z') :=
  s7_reconj (assocInv X Y Z) (assoc X Y Z) (assoc_comp_assocInv X Y Z) (assoc X' Y' Z') (assocInv X' Y' Z')
    (assoc_comp_assocInv X' Y' Z') θ

/-- Re-conjugation by `a_{X,Y,Z} ◁ − ▷ a•_{X',Y',Z'}` inside `a• ◁ − ▷ a`: `θ` on `X ⊗ (Y ⊗ Z)`-words. -/
theorem s7_reconj_assoc {X Y Z X' Y' Z' : B} {f g : X ⊗ (Y ⊗ Z) ⟶ X' ⊗ (Y' ⊗ Z')} (θ : f ⟶ g) :
    CastWord₁ θ ((assocInv X Y Z ◁ ((assoc X Y Z ◁ θ) ▷ assocInv X' Y' Z')) ▷ assoc X' Y' Z') :=
  s7_reconj (assoc X Y Z) (assocInv X Y Z) (assocInv_comp_assoc X Y Z) (assocInv X' Y' Z') (assoc X' Y' Z')
    (assocInv_comp_assoc X' Y' Z') θ

/-! ### The slot: `𝟙 k ⊗ θ`, `θ ⊗ 𝟙 k` as whiskers (T2: `blockUnitMerge` is the cast of `tensorHom_eq_comp`) -/

/-- `𝟙 k ⊗ θ = cast ≫ (k ⊗ U_Y) ◁ (U_{X'} ⊗ θ) ≫ cast` (`blockUnitMerge_natural_right`). -/
theorem s7_slot_left {X X' Y Y' : B} (k : X ⟶ X') {f g : Y ⟶ Y'} (θ : f ⟶ g) :
    CastWord₁ ((tensorFun B).map₂ (𝟙 k ×ₘ θ : (k ×ₘ f) ⟶ (k ×ₘ g)))
      ((k ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ : (𝟙 X' ×ₘ f) ⟶ (𝟙 X' ×ₘ g))) := by
  have h := blockUnitMerge_natural_right k θ
  rw [blockUnitMerge_hom_eqToHom, blockUnitMerge_hom_eqToHom] at h
  exact ⟨tensorHom_eq_comp k f, (tensorHom_eq_comp k g).symm, by rw [h]; simp⟩

/-- `θ ⊗ 𝟙 k = cast ≫ (θ ⊗ U_Y) ▷ (U_{X'} ⊗ k) ≫ cast` (`blockUnitMerge_natural_left`). -/
theorem s7_slot_right {X X' Y Y' : B} {f g : X ⟶ X'} (θ : f ⟶ g) (k : Y ⟶ Y') :
    CastWord₁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 k : (f ×ₘ k) ⟶ (g ×ₘ k)))
      ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (g ×ₘ 𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k)) := by
  have h := blockUnitMerge_natural_left θ k
  rw [blockUnitMerge_hom_eqToHom, blockUnitMerge_hom_eqToHom] at h
  exact ⟨tensorHom_eq_comp f k, (tensorHom_eq_comp g k).symm, by rw [h]; simp⟩

/-! ### `U_Z ⊗ −` and `− ⊗ U_W` through whiskers (the tensorators `tensorLeftComp`/`tensorRightComp` are casts) -/

theorem s7_tl_whiskerLeft (Z : B) {X' Y' W : B} (x : X' ⟶ Y') {y y' : Y' ⟶ W} (η : y ⟶ y') :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (x ◁ η) : (𝟙 Z ×ₘ (x ≫ y)) ⟶ (𝟙 Z ×ₘ (x ≫ y'))))
      ((𝟙 Z ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η : (𝟙 Z ×ₘ y) ⟶ (𝟙 Z ×ₘ y'))) := by
  have h := DualPair.tensorLeftComp_natural_right Z x η
  rw [IsCast.eq_eqToHom (isCast_tensorLeftComp Z x y), IsCast.eq_eqToHom (isCast_tensorLeftComp Z x y')] at h
  exact ⟨(isCast_tensorLeftComp Z x y).choose.symm, (isCast_tensorLeftComp Z x y').choose, by rw [h]; simp⟩

theorem s7_tl_whiskerRight (Z : B) {X' Y' W : B} {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ W) :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (η ▷ y) : (𝟙 Z ×ₘ (x ≫ y)) ⟶ (𝟙 Z ×ₘ (x' ≫ y))))
      ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η : (𝟙 Z ×ₘ x) ⟶ (𝟙 Z ×ₘ x')) ▷ (𝟙 Z ⊗ₘ y)) := by
  have h := DualPair.tensorLeftComp_natural_left Z η y
  rw [IsCast.eq_eqToHom (isCast_tensorLeftComp Z x y), IsCast.eq_eqToHom (isCast_tensorLeftComp Z x' y)] at h
  exact ⟨(isCast_tensorLeftComp Z x y).choose.symm, (isCast_tensorLeftComp Z x' y).choose, by rw [h]; simp⟩

theorem s7_tr_whiskerLeft {X' Y' W : B} (x : X' ⟶ Y') {y y' : Y' ⟶ W} (η : y ⟶ y') (Z : B) :
    CastWord₁ ((tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 Z) : ((x ≫ y) ×ₘ 𝟙 Z) ⟶ ((x ≫ y') ×ₘ 𝟙 Z)))
      ((x ⊗ₘ 𝟙 Z) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z) : (y ×ₘ 𝟙 Z) ⟶ (y' ×ₘ 𝟙 Z))) := by
  have h := tensorRightComp_natural_right x η Z
  rw [IsCast.eq_eqToHom (isCast_tensorRightComp x y Z), IsCast.eq_eqToHom (isCast_tensorRightComp x y' Z)] at h
  exact ⟨(isCast_tensorRightComp x y Z).choose.symm, (isCast_tensorRightComp x y' Z).choose, by rw [h]; simp⟩

theorem s7_tr_whiskerRight {X' Y' W : B} {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ W) (Z : B) :
    CastWord₁ ((tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 Z) : ((x ≫ y) ×ₘ 𝟙 Z) ⟶ ((x' ≫ y) ×ₘ 𝟙 Z)))
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z) : (x ×ₘ 𝟙 Z) ⟶ (x' ×ₘ 𝟙 Z)) ▷ (y ⊗ₘ 𝟙 Z)) := by
  have h := tensorRightComp_natural_left η y Z
  rw [IsCast.eq_eqToHom (isCast_tensorRightComp x y Z), IsCast.eq_eqToHom (isCast_tensorRightComp x' y Z)] at h
  exact ⟨(isCast_tensorRightComp x y Z).choose.symm, (isCast_tensorRightComp x' y Z).choose, by rw [h]; simp⟩

/-! ### The unit laws on 2-cells: `U_I ⊗ θ`, `θ ⊗ U_I` are `θ` conjugated by `L`/`R` (GM2 slides, `L`, `R` casts) -/

/-- `U_I ⊗ α = cast ≫ (L_X ◁ α) ▷ L•_{X'} ≫ cast`. -/
theorem s7_tl_unit {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α : (𝟙 (unitObj B) ×ₘ a) ⟶ (𝟙 (unitObj B) ×ₘ a')))
      ((lunit X ◁ α) ▷ lunitInv X') :=
  (s7_reconj_right (lunit X') (lunitInv X') (lunit_comp_lunitInv X') _).trans
    ((CastWord₁.of_eq (id_tensor_map₂_whiskerRight_lunit α)).whiskerRight (lunitInv X'))

/-- `α ⊗ U_I = cast ≫ (R_X ◁ α) ▷ R•_{X'} ≫ cast`. -/
theorem s7_tr_unit {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') :
    CastWord₁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B)) : (a ×ₘ 𝟙 (unitObj B)) ⟶ (a' ×ₘ 𝟙 (unitObj B))))
      ((runit X ◁ α) ▷ runitInv X') :=
  (s7_reconj_right (runit X') (runitInv X') (runit_comp_runitInv X') _).trans
    ((CastWord₁.of_eq (tensor_map₂_id_whiskerRight_runit α)).whiskerRight (runitInv X'))

/-! ### (D-ii), (D-i) with the conjugating associators written out on the letter's side -/

/-- (D-ii) `U_Z ⊗ Σ_{f,k} = cast ≫ (a•_{Z,X,Y} ◁ Σ_{U_Z ⊗ f, k}) ▷ a_{Z,X',Y'} ≫ cast`. -/
theorem s7_dii_hom (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).hom :
        (𝟙 Z ×ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k))) ⟶ (𝟙 Z ×ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))))
      ((assocInv Z X Y ◁ (interchanger (𝟙 Z ⊗ₘ f) k).hom) ▷ assoc Z X' Y') :=
  (s7_reconj_assoc _).trans
    (((CastWord₁.of_eq (id_tensorHom_interchanger_assoc_conj Z f k)).whiskerLeft (assocInv Z X Y)).whiskerRight
      (assoc Z X' Y'))

/-- (D-ii) inverted: `U_Z ⊗ Σ_{f,k}⁻¹ = cast ≫ (a• ◁ Σ_{U_Z ⊗ f, k}⁻¹) ▷ a ≫ cast`. -/
theorem s7_dii_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).inv :
        (𝟙 Z ×ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y'))) ⟶ (𝟙 Z ×ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)))))
      ((assocInv Z X Y ◁ (interchanger (𝟙 Z ⊗ₘ f) k).inv) ▷ assoc Z X' Y') := by
  have h : CastWord₁ ((tensorFun B).map₂Iso (a := (Z, X ⊗ Y)) (b := (Z, X' ⊗ Y'))
      (Iso.prod (Iso.refl (𝟙 Z)) (interchanger f k))).hom
      (whiskerRightIso (whiskerLeftIso (assocInv Z X Y) (interchanger (𝟙 Z ⊗ₘ f) k)) (assoc Z X' Y')).hom := by
    simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom] using
      s7_dii_hom Z f k
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod, Iso.refl_inv] using
    CastWord₁.inv_of_hom h

/-- (D-i) `Σ_{f,k} ⊗ U_Z = cast ≫ (a_{X,Y,Z} ◁ Σ_{f, k ⊗ U_Z}) ▷ a•_{X',Y',Z} ≫ cast`. -/
theorem s7_di_hom {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    CastWord₁ ((tensorFun B).map₂ ((interchanger f k).hom ×ₘ 𝟙 (𝟙 Z) :
        (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ×ₘ 𝟙 Z) ⟶ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ×ₘ 𝟙 Z)))
      ((assoc X Y Z ◁ (interchanger f (k ⊗ₘ 𝟙 Z)).hom) ▷ assocInv X' Y' Z) :=
  (s7_reconj_assocInv _).trans
    (((CastWord₁.of_eq (interchanger_tensorHom_id_assoc_conj f k Z)).whiskerLeft (assoc X Y Z)).whiskerRight
      (assocInv X' Y' Z))

/-- (D-i) inverted. -/
theorem s7_di_inv {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    CastWord₁ ((tensorFun B).map₂ ((interchanger f k).inv ×ₘ 𝟙 (𝟙 Z) :
        (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ×ₘ 𝟙 Z) ⟶ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ×ₘ 𝟙 Z)))
      ((assoc X Y Z ◁ (interchanger f (k ⊗ₘ 𝟙 Z)).inv) ▷ assocInv X' Y' Z) := by
  have h : CastWord₁ ((tensorFun B).map₂Iso (a := (X ⊗ Y, Z)) (b := (X' ⊗ Y', Z))
      (Iso.prod (interchanger f k) (Iso.refl (𝟙 Z)))).hom
      (whiskerRightIso (whiskerLeftIso (assoc X Y Z) (interchanger f (k ⊗ₘ 𝟙 Z))) (assocInv X' Y' Z)).hom := by
    simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom] using
      s7_di_hom f k Z
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod, Iso.refl_inv] using
    CastWord₁.inv_of_hom h

/-! ### Slides through the cast 1-cells `a`, `a•`, `L`, `R` (GM2) and through the braiding (F), as one-letter words -/

/-- GM2: `((α ⊗ β) ⊗ γ) ▷ a_{X',Y',Z'}` is `a_{X,Y,Z} ◁ (α ⊗ (β ⊗ γ))`. -/
theorem s7_slide_assoc {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'} (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    CastWord₁ ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β : (a ×ₘ b) ⟶ (a' ×ₘ b')) ×ₘ γ) ▷ assoc X' Y' Z')
      (assoc X Y Z ◁ (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ : (b ×ₘ c) ⟶ (b' ×ₘ c')))) :=
  CastWord₁.of_eq (tensor_map₂_whiskerRight_assoc α β γ)

/-- GM2: `(α ⊗ (β ⊗ γ)) ▷ a•_{X',Y',Z'}` is `a•_{X,Y,Z} ◁ ((α ⊗ β) ⊗ γ)`. -/
theorem s7_slide_assocInv {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'} (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    CastWord₁ ((tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ : (b ×ₘ c) ⟶ (b' ×ₘ c'))) ▷ assocInv X' Y' Z')
      (assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β : (a ×ₘ b) ⟶ (a' ×ₘ b')) ×ₘ γ)) :=
  CastWord₁.of_eq (tensor_map₂_whiskerRight_assocInv α β γ)

/-- GM2: `(U_I ⊗ α) ▷ L_{X'}` is `L_X ◁ α`. -/
theorem s7_slide_lunit {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α : (𝟙 (unitObj B) ×ₘ a) ⟶ (𝟙 (unitObj B) ×ₘ a')) ▷ lunit X') (lunit X ◁ α) :=
  CastWord₁.of_eq (id_tensor_map₂_whiskerRight_lunit α)

/-- GM2: `(α ⊗ U_I) ▷ R_{X'}` is `R_X ◁ α`. -/
theorem s7_slide_runit {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') :
    CastWord₁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B)) : (a ×ₘ 𝟙 (unitObj B)) ⟶ (a' ×ₘ 𝟙 (unitObj B))) ▷ runit X') (runit X ◁ α) :=
  CastWord₁.of_eq (tensor_map₂_id_whiskerRight_runit α)

end Toolkit

section BraidSlides

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
open BraidedMonoidalBicategory

/-- (F, left strand): `(θ ⊗ U_Y) ▷ b_{X',Y}` is `b_{X,Y} ◁ (U_Y ⊗ θ)` — the strand of `θ` crosses `Y`. -/
theorem s7_slide_braid_fst {X X' Y : B} {f f' : X ⟶ X'} (θ : f ⟶ f') :
    CastWord₁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (f' ×ₘ 𝟙 Y)) ▷ braid X' Y)
      (braid X Y ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ θ : (𝟙 Y ×ₘ f) ⟶ (𝟙 Y ×ₘ f'))) :=
  CastWord₁.of_eq (tensor_map₂_id_whiskerRight_braid θ)

/-- (F, right strand): `(U_X ⊗ θ) ▷ b_{X,Y'}` is `b_{X,Y} ◁ (θ ⊗ U_X)`. -/
theorem s7_slide_braid_snd {X Y Y' : B} {g g' : Y ⟶ Y'} (θ : g ⟶ g') :
    CastWord₁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ : (𝟙 X ×ₘ g) ⟶ (𝟙 X ×ₘ g')) ▷ braid X Y')
      (braid X Y ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X) : (g ×ₘ 𝟙 X) ⟶ (g' ×ₘ 𝟙 X))) :=
  CastWord₁.of_eq (id_tensor_map₂_whiskerRight_braid θ)

end BraidSlides

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Unwrap

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **L7 unwrapped.** `L7 = dR.k3 dS M` in the `𝟙 dP.coev` slot is the outer letter `Σ_{𝟙 (P ⊗ P') ⊗ C'_S, M ⊗ U_{R'}}⁻¹` ((D-i) then (D-ii)). -/
theorem s7_unwrap_L7 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ dR.coev) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv R ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ assoc (unitObj B) R dR.dual) ◁ (assocInv (P ⊗ dP.dual) (unitObj B) (R ⊗ dR.dual)) ◁ (interchanger (𝟙 (P ⊗ dP.dual) ⊗ₘ dS.coev) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (S ⊗ dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (S ⊗ dS.dual) S dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_left dP.coev _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((s7_tl_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.map₂_id_left _ (k3_castWord₁_map₂ _ _ _)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.map₂_id_left _ (s7_di_inv _ _ _)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((s7_tl_whiskerRight _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((s7_tl_whiskerLeft _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((((s7_dii_inv _ _ _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact ((((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L8 unwrapped.** `L8 = unitBlockMerge dS.coev dR.coev` in the `𝟙 dP.coev` slot is the outer letter `Σ_{𝟙 (P ⊗ P') ⊗ C'_S, C'_R}⁻¹` ((D-ii)). -/
theorem s7_unwrap_L8 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((lunitInv (unitObj B)) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv (unitObj B)) ◁ (assocInv (P ⊗ dP.dual) (unitObj B) (unitObj B)) ◁ (interchanger (𝟙 (P ⊗ dP.dual) ⊗ₘ dS.coev) dR.coev).inv ▷ (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_left dP.coev _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((s7_tl_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((CastWord₁.map₂_id_left _ (unitBlockMerge_castWord₁ _ _)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((s7_dii_inv _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact ((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L9 unwrapped.** `L9 = dR.w10 dS N` in the `𝟙 dP.coev` slot is the outer letter `Σ_{𝟙 (P ⊗ P') ⊗ N, E'_S ⊗ U_{R'}}⁻¹` ((D-i) then (D-ii)). -/
theorem s7_unwrap_L9 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (assocInv (S ⊗ dS.dual) S dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S (dS.dual ⊗ S) dR.dual) ◁ (assocInv (P ⊗ dP.dual) S ((dS.dual ⊗ S) ⊗ dR.dual)) ◁ (interchanger (𝟙 (P ⊗ dP.dual) ⊗ₘ N) (dS.ev ⊗ₘ 𝟙 dR.dual)).inv ▷ (assoc (P ⊗ dP.dual) P ((unitObj B) ⊗ dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv P (unitObj B) dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_left dP.coev _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((((s7_tl_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((((CastWord₁.map₂_id_left _ (w10_castWord₁_map₂ _ _ _)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((((CastWord₁.map₂_id_left _ (s7_di_inv _ _ _)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((((s7_tl_whiskerRight _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((((((s7_tl_whiskerLeft _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((((((s7_dii_inv _ _ _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact (((((((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L10 unwrapped.** `L10 = unitBlockMerge (N ⊗ 1) (M ⊗ 1)` in the `𝟙 dP.coev` slot is the outer letter `Σ_{𝟙 (P ⊗ P') ⊗ (N ⊗ U_{S'}), M ⊗ U_{R'}}⁻¹` ((D-ii)). -/
theorem s7_unwrap_L10 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (assocInv (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)) ◁ (interchanger (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ (assoc (P ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_left dP.coev _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((s7_tl_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.map₂_id_left _ (unitBlockMerge_castWord₁ _ _)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((s7_dii_inv _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact (((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L14 unwrapped.** `L14 = unitBlockMerge dP.ev dS.ev` in the `𝟙 dR.ev ×ₘ −` slot (`U_I ⊗ −`: the unit law) is the outer letter `Σ_{E'_P, E'_S}⁻¹`. -/
theorem s7_unwrap_L14 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ ((assocInv dP.dual (P ⊗ dS.dual) S) ◁ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S) ◁ (unitBlockMerge dP.ev dS.ev).hom ▷ (runit (unitObj B))))) ▷ (lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ◁ (dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) ◁ (lunit (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) ◁ (assocInv dP.dual (P ⊗ dS.dual) S) ◁ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S) ◁ (interchanger dP.ev dS.ev).inv ▷ (runit (unitObj B) ≫ lunitInv (unitObj B) ≫ lunit (unitObj B))) := by
  refine ((((((((s7_slot_left dR.ev _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((s7_tl_unit _).whiskerLeft _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((((((((unitBlockMerge_castWord₁ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact (((((((((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **R7 unwrapped.** `R7 = dS.k3 dP N` in the `− ×ₘ 𝟙 dR.coev` slot (`− ⊗ U_I`: the unit law) is the outer letter `Σ_{C'_P, N ⊗ U_{S'}}⁻¹` ((D-i)). -/
theorem s7_unwrap_R7 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ ((dS.coev ◁ (lunitInv S ⊗ₘ 𝟙 dS.dual) ◁ (dS.k3 dP N).hom ▷ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual))) ×ₘ 𝟙 dR.coev)) ▷ ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (runit (unitObj B)) ◁ dS.coev ◁ (lunitInv S ⊗ₘ 𝟙 dS.dual) ◁ (assoc (unitObj B) S dS.dual) ◁ (interchanger dP.coev (N ⊗ₘ 𝟙 dS.dual)).inv ▷ (assocInv (P ⊗ dP.dual) P dS.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual) ≫ runitInv (R ⊗ dS.dual) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_right _ dR.coev).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tr_unit _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((((k3_castWord₁_map₂ _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((((s7_di_inv _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact (((((CastWord₁.whiskerRight_congr _ (by simp only [Category.assoc])).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **R8 unwrapped.** `R8 = unitBlockMerge dP.coev dS.coev` in the `− ×ₘ 𝟙 dR.coev` slot is the outer letter `Σ_{C'_P, C'_S}⁻¹`. -/
theorem s7_unwrap_R8 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (((lunitInv (unitObj B)) ◁ (unitBlockMerge dP.coev dS.coev).hom ▷ (assocInv (P ⊗ dP.dual) S dS.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual))) ×ₘ 𝟙 dR.coev)) ▷ ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (runit (unitObj B)) ◁ (lunitInv (unitObj B)) ◁ (interchanger dP.coev dS.coev).inv ▷ (assocInv (P ⊗ dP.dual) S dS.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual) ≫ runitInv (R ⊗ dS.dual) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_right _ dR.coev).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tr_unit _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((unitBlockMerge_castWord₁ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact (((CastWord₁.whiskerRight_congr _ (by simp only [Category.assoc])).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **R9 unwrapped.** `R9 = dS.w10 dP Q` in the `− ×ₘ 𝟙 dR.coev` slot is the outer letter `Σ_{Q, E'_P ⊗ U_{S'}}⁻¹` ((D-i)). -/
theorem s7_unwrap_R9 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (((lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ◁ (assocInv (P ⊗ dP.dual) P dS.dual) ◁ (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ◁ (dS.w10 dP Q).hom ▷ (runit R ⊗ₘ 𝟙 dS.dual)) ×ₘ 𝟙 dR.coev)) ▷ ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (runit (unitObj B)) ◁ (lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ◁ (assocInv (P ⊗ dP.dual) P dS.dual) ◁ (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ◁ (assoc P (dP.dual ⊗ P) dS.dual) ◁ (interchanger Q (dP.ev ⊗ₘ 𝟙 dS.dual)).inv ▷ (assocInv R (unitObj B) dS.dual ≫ (runit R ⊗ₘ 𝟙 dS.dual) ≫ runitInv (R ⊗ dS.dual) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_right _ dR.coev).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tr_unit _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((((((w10_castWord₁_map₂ _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((((((((((s7_di_inv _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact ((((((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **R10 unwrapped.** `R10 = unitBlockMerge (Q ⊗ 1) (N ⊗ 1)` in the `− ×ₘ 𝟙 dR.coev` slot is the outer letter `Σ_{Q ⊗ U_{P'}, N ⊗ U_{S'}}⁻¹`. -/
theorem s7_unwrap_R10 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ ((tensorFun B).map₂ (((lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev) ◁ (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)).hom ▷ (assocInv (R ⊗ dP.dual) P dS.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual))) ×ₘ 𝟙 dR.coev)) ▷ ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (runit (unitObj B)) ◁ (lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev) ◁ (interchanger (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)).inv ▷ (assocInv (R ⊗ dP.dual) P dS.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual) ≫ runitInv (R ⊗ dS.dual) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) := by
  refine (((s7_slot_right _ dR.coev).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tr_unit _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((((((((unitBlockMerge_castWord₁ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans ?_
  refine ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact ((((CastWord₁.whiskerRight_congr _ (by simp only [Category.assoc])).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **R13 unwrapped.** `R13 = unitBlockMerge dR.ev dP.ev` in the `− ×ₘ 𝟙 dS.ev` slot is the outer letter `Σ_{E'_R, E'_P ⊗ U_{S' ⊗ S}}⁻¹` ((D-i)). -/
theorem s7_unwrap_R13 :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ◁ ((tensorFun B).map₂ (((assocInv dR.dual (R ⊗ dP.dual) P) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P) ◁ (unitBlockMerge dR.ev dP.ev).hom ▷ (runit (unitObj B))) ×ₘ 𝟙 dS.ev)) ▷ (lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ◁ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ◁ (interchanger dR.ev (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S))).inv ▷ (assocInv (unitObj B) (unitObj B) (dS.dual ⊗ S) ≫ ((runit (unitObj B)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (unitObj B) ⊗ₘ dS.ev) ≫ lunit (unitObj B))) := by
  refine ((((((((s7_slot_right _ dS.ev).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((s7_tr_whiskerLeft _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((s7_tr_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((((s7_tr_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((((s7_tr_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((((((CastWord₁.map₂_id_right (unitBlockMerge_castWord₁ _ _) _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((((((s7_di_inv _ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine ((((((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact ((((((((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L14 in the slot form** (the state after the slot step `s7_slot_left dR.ev`, before the unit law): the hypothesis form of a229's N-step `s7_nstep_L14` (`(E'_R ⊗ U_{X₁₄}) ◁ ((U_I ⊗ β) ▷ lunit I)` in the goal frame, `β` = the goal's slot 2-cell). -/
theorem s7_unwrap_L14_slot :
    CastWord₁
      ((lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ ((assocInv dP.dual (P ⊗ dS.dual) S) ◁ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S) ◁ (unitBlockMerge dP.ev dS.ev).hom ▷ (runit (unitObj B))))) ▷ (lunit (unitObj B)))
      ((lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ◁ (dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ((assocInv dP.dual (P ⊗ dS.dual) S) ◁ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S) ◁ (unitBlockMerge dP.ev dS.ev).hom ▷ (runit (unitObj B))))) ▷ (lunit (unitObj B))) := by
  refine ((((((((s7_slot_left dR.ev _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  refine (((((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ?_
  exact (((((((CastWord₁.whiskerRight_congr _ (by rfl)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

end Unwrap

end ShadowDatum

end Cattrace
