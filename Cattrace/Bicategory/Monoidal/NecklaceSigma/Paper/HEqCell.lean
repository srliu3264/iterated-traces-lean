import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestGapInv

/-!
# The core-instance encoding kit, layer W (module 4j): 2-cells across hom-categories with their boundaries (`HEqCell`)

Substituting a step's 2-cell inside the braid whiskers of the nest's dissolution needs the boundary 1-cells' `HEq` too. `HEqCell θ θ'`
bundles: equal objects, heterogeneously equal boundary 1-cells, heterogeneously equal cells; it has the congruences (whiskers, casts,
strict associators) and every landed `CastConj` row gives one for free (the row's 1-cell equalities are its boundaries). The nest/gap step
rows are restated here in that form, homs and inverses. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-cell against another in a possibly different hom-category: equal objects, heterogeneously equal boundary 1-cells and cells. -/
structure HEqCell {A₁ B₁ A₂ B₂ : B} {u v : A₁ ⟶ B₁} {u' v' : A₂ ⟶ B₂} (θ : u ⟶ v) (θ' : u' ⟶ v') : Prop where
  hA : A₁ = A₂
  hB : B₁ = B₂
  hu : HEq u u'
  hv : HEq v v'
  hθ : HEq θ θ'

namespace HEqCell

variable {A₁ B₁ A₂ B₂ A₃ B₃ : B} {u v : A₁ ⟶ B₁} {u' v' : A₂ ⟶ B₂} {u'' v'' : A₃ ⟶ B₃}

theorem refl (θ : u ⟶ v) : HEqCell θ θ := ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem symm {θ : u ⟶ v} {θ' : u' ⟶ v'} (h : HEqCell θ θ') : HEqCell θ' θ :=
  ⟨h.hA.symm, h.hB.symm, h.hu.symm, h.hv.symm, h.hθ.symm⟩

theorem trans {θ : u ⟶ v} {θ' : u' ⟶ v'} {θ'' : u'' ⟶ v''} (h : HEqCell θ θ') (h' : HEqCell θ' θ'') : HEqCell θ θ'' :=
  ⟨h.hA.trans h'.hA, h.hB.trans h'.hB, h.hu.trans h'.hu, h.hv.trans h'.hv, h.hθ.trans h'.hθ⟩

/-- Equal 2-cells of one hom-category. -/
theorem of_eq {θ θ' : u ⟶ v} (h : θ = θ') : HEqCell θ θ' := ⟨rfl, rfl, HEq.rfl, HEq.rfl, heq_of_eq h⟩

/-- A cast conjugate (one hom-category): the row's 1-cell equalities are the boundaries. -/
theorem of_castConj {s t s' t' : A₁ ⟶ B₁} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) : HEqCell θ W := by
  obtain ⟨p, q, e⟩ := h
  exact ⟨rfl, rfl, heq_of_eq p, heq_of_eq q.symm, heq_of_castConj ⟨p, q, e⟩⟩

theorem whiskerLeft {A₀ A₀' : B} {f : A₀ ⟶ A₁} {f' : A₀' ⟶ A₂} (hA₀ : A₀ = A₀') (hf : HEq f f') {θ : u ⟶ v} {θ' : u' ⟶ v'}
    (h : HEqCell θ θ') : HEqCell (f ◁ θ) (f' ◁ θ') :=
  ⟨hA₀, h.hB, heq_comp_congr hA₀ h.hA h.hB hf h.hu, heq_comp_congr hA₀ h.hA h.hB hf h.hv,
    heq_whiskerLeft_congr hA₀ h.hA h.hB hf h.hu h.hv h.hθ⟩

theorem whiskerRight {C C' : B} {g : B₁ ⟶ C} {g' : B₂ ⟶ C'} (hC : C = C') (hg : HEq g g') {θ : u ⟶ v} {θ' : u' ⟶ v'}
    (h : HEqCell θ θ') : HEqCell (θ ▷ g) (θ' ▷ g') :=
  ⟨h.hA, hC, heq_comp_congr h.hA h.hB hC h.hu hg, heq_comp_congr h.hA h.hB hC h.hv hg,
    heq_whiskerRight_congr h.hA h.hB hC h.hu h.hv h.hθ hg⟩

theorem comp {w : A₁ ⟶ B₁} {w' : A₂ ⟶ B₂} {θ₁ : u ⟶ v} {θ₂ : v ⟶ w} {θ₁' : u' ⟶ v'} {θ₂' : v' ⟶ w'}
    (h₁ : HEqCell θ₁ θ₁') (h₂ : HEqCell θ₂ θ₂') : HEqCell (θ₁ ≫ θ₂) (θ₁' ≫ θ₂') :=
  ⟨h₁.hA, h₁.hB, h₁.hu, h₂.hv, Cattrace.heq_vcomp h₁.hA h₁.hB h₁.hu h₁.hv h₂.hv h₁.hθ h₂.hθ⟩

end HEqCell

section Strict
variable [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace HEqCell

/-- Object casts whiskered around a 2-cell, `eqToHom ◁ (θ ▷ eqToHom)`. -/
theorem strip_whisker {X Y Z W : B} (h₁ : X = Y) (h₂ : Z = W) {u v : Y ⟶ Z} (θ : u ⟶ v) :
    HEqCell (eqToHom h₁ ◁ (θ ▷ eqToHom h₂)) θ :=
  ⟨h₁, h₂.symm, (heq_of_eq_conj_hom h₁ h₂ rfl).symm, (heq_of_eq_conj_hom h₁ h₂ rfl).symm, heq_eqToHom_whisker_cells h₁ h₂ θ⟩

/-- The other association, `(eqToHom ◁ θ) ▷ eqToHom`. -/
theorem strip_whisker' {X Y Z W : B} (h₁ : X = Y) (h₂ : Z = W) {u v : Y ⟶ Z} (θ : u ⟶ v) :
    HEqCell ((eqToHom h₁ ◁ θ) ▷ eqToHom h₂) θ :=
  ⟨h₁, h₂.symm, (heq_of_eq_conj_hom h₁ h₂ (Bicategory.Strict.assoc _ _ _)).symm,
    (heq_of_eq_conj_hom h₁ h₂ (Bicategory.Strict.assoc _ _ _)).symm, heq_eqToHom_whisker_cells' h₁ h₂ θ⟩

/-- The strict associators around a 2-cell. -/
theorem strip_assoc {X Y Z W Y' Z' : B} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {f' : X ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ W}
    (θ : (f ≫ g) ≫ h ⟶ (f' ≫ g') ≫ h') : HEqCell ((α_ f g h).inv ≫ θ ≫ (α_ f' g' h').hom) θ :=
  ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.assoc _ _ _).symm, heq_of_eq (Bicategory.Strict.assoc _ _ _).symm, heq_assoc_conj_cells θ⟩

/-- Casts in one hom-category around a 2-cell. -/
theorem strip_conj {X Y : B} {u v u' v' : X ⟶ Y} (p : u' = u) (q : v = v') (θ : u ⟶ v) :
    HEqCell (eqToHom p ≫ θ ≫ eqToHom q) θ := ⟨rfl, rfl, heq_of_eq p, heq_of_eq q.symm, heq_eqToHom_conj_cells p q θ⟩

end HEqCell

/-! ### The nest and gap step rows, with their boundaries -/

variable {m : ℕ}

/-- `tlComp₂₂` congruence in its iso argument (homs), bundled. -/
theorem tlComp₂₂_cell_congr (x : B) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B} (hY : Y = Y₀) (hZ : Z = Z₀) (hZ' : Z' = Z₀') (hW : W = W₀)
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    (ha : HEq a a₀) (hb : HEq b b₀) (ha' : HEq a' a₀') (hb' : HEq b' b₀') {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEq σ.hom e.hom) : HEqCell (tlComp₂₂ x σ).hom (tlComp₂₂ x e).hom :=
  ⟨congrArg (x ⊗ ·) hY, congrArg (x ⊗ ·) hW,
    heq_comp_congr (congrArg (x ⊗ ·) hY) (congrArg (x ⊗ ·) hZ) (congrArg (x ⊗ ·) hW) (heq_id_tensorHom_congr x hY hZ ha)
      (heq_id_tensorHom_congr x hZ hW hb),
    heq_comp_congr (congrArg (x ⊗ ·) hY) (congrArg (x ⊗ ·) hZ') (congrArg (x ⊗ ·) hW) (heq_id_tensorHom_congr x hY hZ' ha')
      (heq_id_tensorHom_congr x hZ' hW hb'),
    tlComp₂₂_heq_congr x hY hZ hZ' hW ha hb ha' hb' h⟩

/-- The same for the inverses. -/
theorem tlComp₂₂_cell_congr_inv (x : B) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B} (hY : Y = Y₀) (hZ : Z = Z₀) (hZ' : Z' = Z₀') (hW : W = W₀)
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    (ha : HEq a a₀) (hb : HEq b b₀) (ha' : HEq a' a₀') (hb' : HEq b' b₀') {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEq σ.inv e.inv) : HEqCell (tlComp₂₂ x σ).inv (tlComp₂₂ x e).inv :=
  ⟨congrArg (x ⊗ ·) hY, congrArg (x ⊗ ·) hW,
    heq_comp_congr (congrArg (x ⊗ ·) hY) (congrArg (x ⊗ ·) hZ') (congrArg (x ⊗ ·) hW) (heq_id_tensorHom_congr x hY hZ' ha')
      (heq_id_tensorHom_congr x hZ' hW hb'),
    heq_comp_congr (congrArg (x ⊗ ·) hY) (congrArg (x ⊗ ·) hZ) (congrArg (x ⊗ ·) hW) (heq_id_tensorHom_congr x hY hZ ha)
      (heq_id_tensorHom_congr x hZ hW hb),
    tlComp₂₂_heq_congr_inv x hY hZ hZ' hW ha hb ha' hb' h⟩

/-- One layer ((D-ii)), homs and inverses. -/
theorem tlComp₂₂_blockInterchange_cell (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (tlComp₂₂ Z (blockInterchange f k)).hom (blockInterchange (𝟙 Z ⊗ₘ f) k).hom :=
  (HEqCell.strip_whisker' _ _ _).symm.trans (HEqCell.of_castConj (tlComp₂₂_blockInterchange_castConj Z f k))

theorem tlComp₂₂_blockInterchange_cell_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (tlComp₂₂ Z (blockInterchange f k)).inv (blockInterchange (𝟙 Z ⊗ₘ f) k).inv :=
  (HEqCell.strip_whisker' _ _ _).symm.trans (HEqCell.of_castConj (CastConj.inv (W := blockInterchange (𝟙 Z ⊗ₘ f) k)
    (e := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc Z X Y)) (tlComp₂₂ Z (blockInterchange f k)))
      (eqToHom (tensorObj_assoc Z X' Y').symm)) (tlComp₂₂_blockInterchange_castConj Z f k)))

/-- The nest moves into the first argument, homs and inverses. -/
theorem wrapIso_blockInterchange_cell (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y'),
    HEqCell (wrapIso obj Wl (blockInterchange f k)).hom (blockInterchange (wrapHom obj Wl f) k).hom
  | [], _, _, _, _, _, _ => HEqCell.refl _
  | w :: Wl, X, X', Y, Y', f, k =>
    (tlComp₂₂_cell_congr (obj w) (wrapObj_tensor obj Wl X Y) (wrapObj_tensor obj Wl X Y') (wrapObj_tensor obj Wl X' Y)
      (wrapObj_tensor obj Wl X' Y') (wrapHom_id_tensor_heq obj Wl X k) (wrapHom_tensor_id_heq obj Wl f Y')
      (wrapHom_tensor_id_heq obj Wl f Y) (wrapHom_id_tensor_heq obj Wl X' k) (wrapIso_blockInterchange_cell obj Wl f k).hθ).trans
      (tlComp₂₂_blockInterchange_cell (obj w) (wrapHom obj Wl f) k)

theorem wrapIso_blockInterchange_cell_inv (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y'),
    HEqCell (wrapIso obj Wl (blockInterchange f k)).inv (blockInterchange (wrapHom obj Wl f) k).inv
  | [], _, _, _, _, _, _ => HEqCell.refl _
  | w :: Wl, X, X', Y, Y', f, k =>
    (tlComp₂₂_cell_congr_inv (obj w) (wrapObj_tensor obj Wl X Y) (wrapObj_tensor obj Wl X Y') (wrapObj_tensor obj Wl X' Y)
      (wrapObj_tensor obj Wl X' Y') (wrapHom_id_tensor_heq obj Wl X k) (wrapHom_tensor_id_heq obj Wl f Y')
      (wrapHom_tensor_id_heq obj Wl f Y) (wrapHom_id_tensor_heq obj Wl X' k) (wrapIso_blockInterchange_cell_inv obj Wl f k).hθ).trans
      (tlComp₂₂_blockInterchange_cell_inv (obj w) (wrapHom obj Wl f) k)

/-- The strand below passes the lower letter, homs and inverses. -/
theorem blockInterchange_strandBelow_cell (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) :=
  HEqCell.of_castConj (blockInterchange_castConj_strandBelow Z f k)

theorem blockInterchange_strandBelow_cell_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (blockInterchange (𝟙 Z ⊗ₘ f) k).inv
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).inv ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) :=
  HEqCell.of_castConj (CastConj.inv
    (W := whiskerLeftIso (braid Z X ⊗ₘ 𝟙 Y) (whiskerRightIso (blockInterchange (f ⊗ₘ 𝟙 Z) k) (braid X' Z ⊗ₘ 𝟙 Y')))
    (e := blockInterchange (𝟙 Z ⊗ₘ f) k) (blockInterchange_castConj_strandBelow Z f k))

/-- (D-iii), homs and inverses. -/
theorem blockInterchange_tensorHom_id_id_tensorHom_cell {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEqCell (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom (blockInterchange f (𝟙 Z ⊗ₘ k)).hom :=
  (HEqCell.strip_whisker' _ _ _).symm.trans (HEqCell.of_castConj (blockInterchange_castConj_tensorHom_id_id_tensorHom f Z k))

theorem blockInterchange_tensorHom_id_id_tensorHom_cell_inv {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEqCell (blockInterchange (f ⊗ₘ 𝟙 Z) k).inv (blockInterchange f (𝟙 Z ⊗ₘ k)).inv :=
  (HEqCell.strip_whisker' _ _ _).symm.trans (HEqCell.of_castConj (CastConj.inv (W := blockInterchange f (𝟙 Z ⊗ₘ k))
    (e := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc X Z Y).symm) (blockInterchange (f ⊗ₘ 𝟙 Z) k))
      (eqToHom (tensorObj_assoc X' Z Y'))) (blockInterchange_castConj_tensorHom_id_id_tensorHom f Z k)))

/-- **One strand joins the gap**, with its boundaries, homs and inverses. -/
theorem blockInterchange_strandBelow_gap_cell (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((eqToHom (tensorObj_assoc X Z Y) ◁
        ((blockInterchange f (𝟙 Z ⊗ₘ k)).hom ▷ eqToHom (tensorObj_assoc X' Z Y').symm)) ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) :=
  (blockInterchange_strandBelow_cell Z f k).trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
    ((blockInterchange_tensorHom_id_id_tensorHom_cell f Z k).trans (HEqCell.strip_whisker _ _ _).symm)))

theorem blockInterchange_strandBelow_gap_cell_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (blockInterchange (𝟙 Z ⊗ₘ f) k).inv
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((eqToHom (tensorObj_assoc X Z Y) ◁
        ((blockInterchange f (𝟙 Z ⊗ₘ k)).inv ▷ eqToHom (tensorObj_assoc X' Z Y').symm)) ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) :=
  (blockInterchange_strandBelow_cell_inv Z f k).trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
    ((blockInterchange_tensorHom_id_id_tensorHom_cell_inv f Z k).trans (HEqCell.strip_whisker _ _ _).symm)))

end Strict

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
