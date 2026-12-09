import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# The Σ-commutation library, part 7: heterogeneous equalities into conjugacies
(G4 hand, Σ-core pilot of `lcj1s18NB1ES1`.) `HEq` congruences for `≫`, `◁`, `▷`, `𝟙 x ⊗ −`, `− ⊗ 𝟙 x`, `interchanger`; the
**transport** `CastConj.of_heq` (a 2-cell heterogeneously equal to `θ` over equal 0-cells is conjugate to `θ` whiskered by the casts of
the 0-cell equalities); one strand-law layer `sigma_layer_heq` (GM4 `id_tensorHom_interchanger_heq` with its endpoint equalities carried
along); `CastConj.symm`; the peel `tlComp₂₂_castConj_tlWhisk`; `blockInterchange_inv_eq_interchanger_hom`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

section HEqHelpers

variable {B : Type u} [Bicategory.{w, v} B]

theorem heq_comp_congr {X Y Z X' Y' Z' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'} (ha : HEq a a') (hb : HEq b b') :
    HEq (a ≫ b) (a' ≫ b') := by
  subst hX hY hZ; cases eq_of_heq ha; cases eq_of_heq hb; rfl

theorem heq_whiskerRight_congr {X Y Z X' Y' Z' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {θ : f ⟶ g} {θ' : f' ⟶ g'} (hf : HEq f f') (hg : HEq g g') (hθ : HEq θ θ')
    {v : Y ⟶ Z} {v' : Y' ⟶ Z'} (hv : HEq v v') : HEq (θ ▷ v) (θ' ▷ v') := by
  subst hX hY hZ; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hθ; cases eq_of_heq hv; rfl

theorem heq_whiskerLeft_congr {X Y Z X' Y' Z' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {u : X ⟶ Y} {u' : X' ⟶ Y'} (hu : HEq u u') {f g : Y ⟶ Z} {f' g' : Y' ⟶ Z'} {θ : f ⟶ g} {θ' : f' ⟶ g'}
    (hf : HEq f f') (hg : HEq g g') (hθ : HEq θ θ') : HEq (u ◁ θ) (u' ◁ θ') := by
  subst hX hY hZ; cases eq_of_heq hu; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hθ; rfl

/-- **Transport of a heterogeneous equality of 2-cells into a conjugacy**: over equal 0-cells, a 2-cell `θ'` heterogeneously equal to
`θ` is conjugate to `θ` whiskered by the casts of the 0-cell equalities. -/
theorem CastConj.of_heq [Bicategory.Strict B] {X Y X' Y' : B} (hX : X = X') (hY : Y = Y')
    {s t : X ⟶ Y} {s' t' : X' ⟶ Y'} {θ : s ⟶ t} {θ' : s' ⟶ t'} (hs : HEq s s') (ht : HEq t t') (h : HEq θ θ') :
    CastConj ((eqToHom hX.symm ◁ θ) ▷ eqToHom hY) θ' := by
  subst hX hY; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq h
  simp only [eqToHom_refl]
  refine CastConj.of_both ?_ (CastConj.refl θ)
  rw [Bicategory.whiskerRight_id, Bicategory.id_whiskerLeft]
  exact CastConj.comp_left (IsCastIso.rightUnitor _)
    (CastConj.comp_right (CastConj.comp_left (IsCastIso.leftUnitor _)
      (CastConj.comp_right (CastConj.refl θ) (IsCastIso.leftUnitor _).inv)) (IsCastIso.rightUnitor _).inv)

end HEqHelpers

namespace MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- One strand-law layer (GM4, `id_tensorHom_interchanger_heq`) applied to a 2-cell heterogeneously equal to an interchanger, with the
endpoint equalities carried along. -/
theorem sigma_layer_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') {P Q : B} (hP : P = X ⊗ Y) (hQ : Q = X' ⊗ Y')
    {s t : P ⟶ Q} {θ : s ⟶ t} (hs : HEq s ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k))) (ht : HEq t ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))
    (h : HEq θ (interchanger f k).hom) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) : 𝟙 Z ⊗ₘ s ⟶ 𝟙 Z ⊗ₘ t) (interchanger (𝟙 Z ⊗ₘ f) k).hom ∧
      HEq (𝟙 Z ⊗ₘ s) (((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ (𝟙 (Z ⊗ X') ⊗ₘ k)) ∧
      HEq (𝟙 Z ⊗ₘ t) ((𝟙 (Z ⊗ X) ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y')) := by
  subst hP hQ; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq h
  exact ⟨id_tensorHom_interchanger_heq Z f k, Cattrace.BraidedMonoidalBicategory.heq_src_id_tensorHom_interchanger Z f k,
    Cattrace.BraidedMonoidalBicategory.heq_tgt_id_tensorHom_interchanger Z f k⟩

end Braided

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- HEq congruence for the interchanger's `hom`. -/
theorem interchanger_hom_congr_heq {X X₀ X' X₀' Y Y₀ Y' Y₀' : B} (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀)
    (hY' : Y' = Y₀') {f : X ⟶ X'} {f₀ : X₀ ⟶ X₀'} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} (hf : HEq f f₀) (hg : HEq g g₀) :
    HEq (interchanger f g).hom (interchanger f₀ g₀).hom := by
  subst hX hX' hY hY'; cases eq_of_heq hf; cases eq_of_heq hg; rfl

theorem heq_id_tensorHom_congr (P : B) {Y Y' Y₀ Y₀' : B} (hY : Y = Y₀) (hY' : Y' = Y₀') {ψ : Y ⟶ Y'} {ψ₀ : Y₀ ⟶ Y₀'}
    (h : HEq ψ ψ₀) : HEq (𝟙 P ⊗ₘ ψ) (𝟙 P ⊗ₘ ψ₀) := by
  subst hY hY'; cases eq_of_heq h; rfl

theorem heq_tensorHom_id_congr {X X' X₀ X₀' : B} (hX : X = X₀) (hX' : X' = X₀') {φ : X ⟶ X'} {φ₀ : X₀ ⟶ X₀'}
    (h : HEq φ φ₀) (P : B) : HEq (φ ⊗ₘ 𝟙 P) (φ₀ ⊗ₘ 𝟙 P) := by
  subst hX hX'; cases eq_of_heq h; rfl

theorem heq_tensorHom_congr {X X' : B} (φ : X ⟶ X') {Y Y' Y₀ Y₀' : B} (hY : Y = Y₀) (hY' : Y' = Y₀') {ψ : Y ⟶ Y'} {ψ₀ : Y₀ ⟶ Y₀'}
    (h : HEq ψ ψ₀) : HEq (φ ⊗ₘ ψ) (φ ⊗ₘ ψ₀) := by
  subst hY hY'; cases eq_of_heq h; rfl

end Mono

end MonoidalBicategory

end Cattrace

namespace Cattrace

section Symm

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B}

theorem CastConj.symm {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) : CastConj θ W := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p.symm, q.symm, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]⟩

end Symm

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The engine's `tlComp₂₂ x σ` is conjugate to the bare `tlWhisk x σ` (the tensorators are casts). -/
theorem tlComp₂₂_castConj_tlWhisk (x : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (σ : a ≫ b ≅ a' ≫ b') : CastConj (tlWhisk x σ).hom (tlComp₂₂ x σ).hom := by
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom]
  exact CastConj.comp_left (isCast_tensorLeftComp x _ _) (CastConj.comp_right (CastConj.refl _) (isCast_tensorLeftComp x _ _).inv)

/-- `(blockInterchange f g).inv` is `(interchanger f g).hom`. -/
theorem blockInterchange_inv_eq_interchanger_hom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).inv = (interchanger f g).hom := by
  rw [← Iso.symm_hom, blockInterchange_symm_eq_interchanger]

end MonoidalBicategory

end Cattrace
