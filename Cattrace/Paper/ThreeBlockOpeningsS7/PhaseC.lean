import Cattrace.Paper.ThreeBlockOpeningsS7.HexMoves3

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.PhaseC`: phase C of the S7 sort — the generic layer (G2 lower hand, a229; ARB11, PLAN §6f)

The sorted LEFT and the post-A′ RIGHT read the same sixteen letters; phase C identifies them one by one (`LEFTᵢ = cast ≫ RIGHTᵢ ≫ cast`). This module is the
generic layer: `CastWord₁` facts in the flat form `F ◁ (L ▷ W)` with the frame `F` and the whisker `W` free, which turn a decorated letter into its bare
twin — the unit faces (`Σ(𝟙 I ⊗ₘ f, k)`, `Σ(f, 𝟙 I ⊗ₘ k)`, `𝟙 I ⊗ₘ θ`), the one-sided cast peels off an interchanger argument, the slot letters
`(tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ)` with inner frames and casts, and the (F) slide on the right strand. Together with HexMoves3's `s7_fl_di/dii/diii`,
`s7_fl_braid_fst`, `s7_fl_peel_fst/snd` they are the steps of every letter lemma `s7_pc_<letter>` (§6f, table). Conventions: frame appends LEFT-nested
`(F ≫ c)`, whisker prepends right-nested `(c ≫ W)`, as `CastWord₁.comp_whiskerLeft'`/`whiskerRight_comp'` produce them. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

section PhaseCGeneric
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The unit face of a slot letter, flat: `F ◁ ((U_I ⊗ α) ▷ W)` is `(F ≫ L_X) ◁ (α ▷ (L•_{X'} ≫ W))`. -/
theorem s7_fl_tl_unit {A T X X' : B} (F : A ⟶ unitObj B ⊗ X) {a a' : X ⟶ X'} (α : a ⟶ a') (W : unitObj B ⊗ X' ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ▷ W)) ((F ≫ lunit X) ◁ (α ▷ (lunitInv X' ≫ W))) :=
  (((((s7_tl_unit α).whiskerRight W).trans (CastWord₁.whiskerRight_comp' _ _ _)).trans
    (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans (CastWord₁.comp_whiskerLeft' F (lunit X) _)

/-- The unit face on the right, flat: `F ◁ ((α ⊗ U_I) ▷ W)` is `(F ≫ R_X) ◁ (α ▷ (R•_{X'} ≫ W))`. -/
theorem s7_fl_tr_unit {A T X X' : B} (F : A ⟶ X ⊗ unitObj B) {a a' : X ⟶ X'} (α : a ⟶ a') (W : X' ⊗ unitObj B ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ W)) ((F ≫ runit X) ◁ (α ▷ (runitInv X' ≫ W))) :=
  (((((s7_tr_unit α).whiskerRight W).trans (CastWord₁.whiskerRight_comp' _ _ _)).trans
    (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans (CastWord₁.comp_whiskerLeft' F (runit X) _)

/-- **U1: undecorating the first argument.** `Σ(U_I ⊗ f, k)⁻¹` is `Σ(f,k)⁻¹` behind `a ≫ L_{X⊗Y}` and before `L•_{X'⊗Y'} ≫ a•` ((D-ii) backwards, the unit face). -/
theorem s7_fl_undecFst {A T X X' Y Y' : B} (F : A ⟶ (unitObj B ⊗ X) ⊗ Y) (f : X ⟶ X') (k : Y ⟶ Y') (W : (unitObj B ⊗ X') ⊗ Y' ⟶ T) :
    CastWord₁ (F ◁ ((interchanger (𝟙 (unitObj B) ⊗ₘ f) k).inv ▷ W))
      (((F ≫ assoc (unitObj B) X Y) ≫ lunit (X ⊗ Y)) ◁
        ((interchanger f k).inv ▷ (lunitInv (X' ⊗ Y') ≫ (assocInv (unitObj B) X' Y' ≫ W)))) := by
  refine (CastWord₁.of_eq (whiskerLeft_eq_of_eq (show F = (F ≫ assoc (unitObj B) X Y) ≫ assocInv (unitObj B) X Y by
    rw [Category.assoc, assoc_comp_assocInv, Category.comp_id]) _)).trans ?_
  refine (s7_fl_dii (F ≫ assoc (unitObj B) X Y) f k W).symm.trans ?_
  exact s7_fl_tl_unit (F ≫ assoc (unitObj B) X Y) (interchanger f k).inv (assocInv (unitObj B) X' Y' ≫ W)

/-- `f ⊗ U_I = R_X ≫ f ≫ R•_{X'}` (runit naturality). -/
theorem s7_tensorHom_id_unit_eq {X X' : B} (f : X ⟶ X') : f ⊗ₘ 𝟙 (unitObj B) = runit X ≫ (f ≫ runitInv X') := by
  rw [← Category.assoc, ← tensorHom_id_comp_runit f, Category.assoc, runit_comp_runitInv, Category.comp_id]

/-- **U2: undecorating the second argument.** `Σ(f, U_I ⊗ k)⁻¹` is `Σ(f,k)⁻¹` behind `a• ≫ (R_X ⊗ U)` and before `(R•_{X'} ⊗ U) ≫ a` ((D-iii) backwards, the
cast factors `R`, `R•` of `f ⊗ U_I` peeled). -/
theorem s7_fl_undecSnd {A T X X' Y Y' : B} (F : A ⟶ X ⊗ (unitObj B ⊗ Y)) (f : X ⟶ X') (k : Y ⟶ Y') (W : X' ⊗ (unitObj B ⊗ Y') ⟶ T) :
    CastWord₁ (F ◁ ((interchanger f (𝟙 (unitObj B) ⊗ₘ k)).inv ▷ W))
      (((F ≫ assocInv X (unitObj B) Y) ≫ (runit X ⊗ₘ 𝟙 Y)) ◁
        ((interchanger f k).inv ▷ ((runitInv X' ⊗ₘ 𝟙 Y') ≫ (assoc X' (unitObj B) Y' ≫ W)))) := by
  refine (CastWord₁.of_eq (whiskerLeft_eq_of_eq (show F = (F ≫ assocInv X (unitObj B) Y) ≫ assoc X (unitObj B) Y by
    rw [Category.assoc, assocInv_comp_assoc, Category.comp_id]) _)).trans ?_
  refine (s7_fl_diii (F ≫ assocInv X (unitObj B) Y) f k W).symm.trans ?_
  refine (((s7_interchanger_congr_fst_inv (s7_tensorHom_id_unit_eq f) k).whiskerRight _).whiskerLeft _).trans ?_
  exact s7_fl_peel_fst (F ≫ assocInv X (unitObj B) Y) (IsCastHom.runit X) f (IsCastHom.runitInv X') k (assoc X' (unitObj B) Y' ≫ W)

/-- P1 (prefix): `Σ(p ≫ f, k)⁻¹` with `p` a cast is `(p ⊗ U) ◁ Σ(f,k)⁻¹`, flat. -/
theorem s7_fl_peel_fst_pre {A T X₀ X X' Y Y' : B} (F : A ⟶ X₀ ⊗ Y) {p : X₀ ⟶ X} (hp : IsCastHom p) (f : X ⟶ X') (k : Y ⟶ Y')
    (W : X' ⊗ Y' ⟶ T) :
    CastWord₁ (F ◁ ((interchanger (p ≫ f) k).inv ▷ W)) ((F ≫ (p ⊗ₘ 𝟙 Y)) ◁ ((interchanger f k).inv ▷ W)) := by
  have hp' : (interchanger p k).inv = eqToHom (s7_isCastIso_interchanger_castHom_fst hp k).inv.choose :=
    (s7_isCastIso_interchanger_castHom_fst hp k).inv.eq_eqToHom
  have e₁ : CastWord₁ (interchanger (p ≫ f) k).inv ((p ⊗ₘ 𝟙 Y) ◁ (interchanger f k).inv) := by
    have e := s7_interchanger_comp_left_inv_eqToHom p f k
    rw [hp'] at e
    simp only [MonoidalBicategory.DualPair.eqToHom_whiskerRight', eqToHom_trans_assoc] at e
    exact CastWord₁.of_eq e
  exact (((e₁.whiskerRight W).trans (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans
    (CastWord₁.comp_whiskerLeft' F (p ⊗ₘ 𝟙 Y) _)

/-- P1 (suffix): `Σ(f ≫ q, k)⁻¹` with `q` a cast is `Σ(f,k)⁻¹ ▷ (q ⊗ U)`, flat. -/
theorem s7_fl_peel_fst_post {A T X X' X₁ Y Y' : B} (F : A ⟶ X ⊗ Y) (f : X ⟶ X') {q : X' ⟶ X₁} (hq : IsCastHom q) (k : Y ⟶ Y')
    (W : X₁ ⊗ Y' ⟶ T) :
    CastWord₁ (F ◁ ((interchanger (f ≫ q) k).inv ▷ W)) (F ◁ ((interchanger f k).inv ▷ ((q ⊗ₘ 𝟙 Y') ≫ W))) := by
  have hq' : (interchanger q k).inv = eqToHom (s7_isCastIso_interchanger_castHom_fst hq k).inv.choose :=
    (s7_isCastIso_interchanger_castHom_fst hq k).inv.eq_eqToHom
  have e₂ : CastWord₁ (interchanger (f ≫ q) k).inv ((interchanger f k).inv ▷ (q ⊗ₘ 𝟙 Y')) := by
    have e := s7_interchanger_comp_left_inv_eqToHom f q k
    rw [hq'] at e
    simp only [MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans] at e
    exact CastWord₁.of_eq e
  exact ((e₂.whiskerRight W).trans (CastWord₁.whiskerRight_comp' _ _ _)).whiskerLeft F

/-- P2 (prefix): `Σ(f, c ≫ k)⁻¹` with `c` a cast is `(U ⊗ c) ◁ Σ(f,k)⁻¹`, flat. -/
theorem s7_fl_peel_snd_pre {A T X X' Y₀ Y Y' : B} (F : A ⟶ X ⊗ Y₀) (f : X ⟶ X') {c : Y₀ ⟶ Y} (hc : IsCastHom c) (k : Y ⟶ Y')
    (W : X' ⊗ Y' ⟶ T) :
    CastWord₁ (F ◁ ((interchanger f (c ≫ k)).inv ▷ W)) ((F ≫ (𝟙 X ⊗ₘ c)) ◁ ((interchanger f k).inv ▷ W)) := by
  have hc' : (interchanger f c).inv = eqToHom (s7_isCastIso_interchanger_castHom_snd f hc).inv.choose :=
    (s7_isCastIso_interchanger_castHom_snd f hc).inv.eq_eqToHom
  have e₁ : CastWord₁ (interchanger f (c ≫ k)).inv ((𝟙 X ⊗ₘ c) ◁ (interchanger f k).inv) := by
    have e := s7_interchanger_comp_right_inv_eqToHom f c k
    rw [hc'] at e
    simp only [MonoidalBicategory.DualPair.eqToHom_whiskerRight', eqToHom_trans] at e
    exact CastWord₁.of_eq e
  exact (((e₁.whiskerRight W).trans (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans
    (CastWord₁.comp_whiskerLeft' F (𝟙 X ⊗ₘ c) _)

/-- P2 (suffix): `Σ(f, k ≫ c)⁻¹` with `c` a cast is `Σ(f,k)⁻¹ ▷ (U ⊗ c)`, flat. -/
theorem s7_fl_peel_snd_post {A T X X' Y Y' Y₁ : B} (F : A ⟶ X ⊗ Y) (f : X ⟶ X') (k : Y ⟶ Y') {c : Y' ⟶ Y₁} (hc : IsCastHom c)
    (W : X' ⊗ Y₁ ⟶ T) :
    CastWord₁ (F ◁ ((interchanger f (k ≫ c)).inv ▷ W)) (F ◁ ((interchanger f k).inv ▷ ((𝟙 X' ⊗ₘ c) ≫ W))) := by
  have hc' : (interchanger f c).inv = eqToHom (s7_isCastIso_interchanger_castHom_snd f hc).inv.choose :=
    (s7_isCastIso_interchanger_castHom_snd f hc).inv.eq_eqToHom
  have e₂ : CastWord₁ (interchanger f (k ≫ c)).inv ((interchanger f k).inv ▷ (𝟙 X' ⊗ₘ c)) := by
    have e := s7_interchanger_comp_right_inv_eqToHom f k c
    rw [hc'] at e
    simp only [MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans_assoc] at e
    exact CastWord₁.of_eq e
  exact ((e₂.whiskerRight W).trans (CastWord₁.whiskerRight_comp' _ _ _)).whiskerLeft F

/-- S0: casts inside a slot letter come out (`𝟙 Z ⊗ eqToHom` is a cast). -/
theorem s7_fl_slot_casts {A T Z Y Y' : B} (F : A ⟶ Z ⊗ Y) {y y' a b : Y ⟶ Y'} {p : y = a} {q : b = y'} (η : a ⟶ b) (W : Z ⊗ Y' ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (eqToHom p ≫ η ≫ eqToHom q)) ▷ W))
      (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η) ▷ W)) :=
  ((CastWord₁.map₂_id_left (𝟙 Z) ⟨p, q, rfl⟩).whiskerRight W).whiskerLeft F

/-- S1: an inner left whisker of a slot letter becomes a frame factor `U_Z ⊗ x`. -/
theorem s7_fl_slot_whiskerLeft {A T Z X' Y' W' : B} (F : A ⟶ Z ⊗ X') (x : X' ⟶ Y') {y y' : Y' ⟶ W'} (η : y ⟶ y') (W : Z ⊗ W' ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (x ◁ η)) ▷ W))
      ((F ≫ (𝟙 Z ⊗ₘ x)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η) ▷ W)) :=
  ((((s7_tl_whiskerLeft Z x η).whiskerRight W).trans (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans
    (CastWord₁.comp_whiskerLeft' F (𝟙 Z ⊗ₘ x) _)

/-- S2: an inner right whisker of a slot letter becomes a whisker factor `U_Z ⊗ y`. -/
theorem s7_fl_slot_whiskerRight {A T Z X' Y' W' : B} (F : A ⟶ Z ⊗ X') {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ W') (W : Z ⊗ W' ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (η ▷ y)) ▷ W))
      (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ η) ▷ ((𝟙 Z ⊗ₘ y) ≫ W))) :=
  (((s7_tl_whiskerRight Z η y).whiskerRight W).trans (CastWord₁.whiskerRight_comp' _ _ _)).whiskerLeft F

/-- S1 on the right strand (`− ×ₘ 𝟙 (𝟙 Z)`). -/
theorem s7_fl_slotR_whiskerLeft {A T Z X' Y' W' : B} (F : A ⟶ X' ⊗ Z) (x : X' ⟶ Y') {y y' : Y' ⟶ W'} (η : y ⟶ y') (W : W' ⊗ Z ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 Z)) ▷ W))
      ((F ≫ (x ⊗ₘ 𝟙 Z)) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ▷ W)) :=
  ((((s7_tr_whiskerLeft x η Z).whiskerRight W).trans (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans
    (CastWord₁.comp_whiskerLeft' F (x ⊗ₘ 𝟙 Z) _)

/-- S2 on the right strand. -/
theorem s7_fl_slotR_whiskerRight {A T Z X' Y' W' : B} (F : A ⟶ X' ⊗ Z) {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ W') (W : W' ⊗ Z ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 Z)) ▷ W))
      (F ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ▷ ((y ⊗ₘ 𝟙 Z) ≫ W))) :=
  (((s7_tr_whiskerRight η y Z).whiskerRight W).trans (CastWord₁.whiskerRight_comp' _ _ _)).whiskerLeft F

/-- Insert an inverse pair `c ≫ c' = 𝟙` behind the frame (a `CastWord₁`, for `refine (…).trans ?_` chains). -/
theorem s7_fl_frame_ins {A X Y Z : B} (F : A ⟶ X) (c : X ⟶ Y) (c' : Y ⟶ X) (h : c ≫ c' = 𝟙 X) {f g : X ⟶ Z} (θ : f ⟶ g) :
    CastWord₁ (F ◁ θ) (((F ≫ c) ≫ c') ◁ θ) :=
  CastWord₁.of_eq (whiskerLeft_eq_of_eq (show F = (F ≫ c) ≫ c' by rw [Category.assoc, h, Category.comp_id]) θ)

/-- Insert an inverse pair `c ≫ c' = 𝟙` in front of the whisker. -/
theorem s7_fl_whisker_ins {A X Y Z T : B} (F : A ⟶ X) {f g : X ⟶ Y} (θ : f ⟶ g) (c : Y ⟶ Z) (c' : Z ⟶ Y) (h : c ≫ c' = 𝟙 Y) (W : Y ⟶ T) :
    CastWord₁ (F ◁ (θ ▷ W)) (F ◁ (θ ▷ (c ≫ (c' ≫ W)))) :=
  (CastWord₁.whiskerRight_congr θ (show W = c ≫ (c' ≫ W) by rw [← Category.assoc, h, Category.id_comp])).whiskerLeft F

end PhaseCGeneric

section PhaseCBraid
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
open BraidedMonoidalBicategory

/-- (F, right strand), flat: `(U_X ⊗ θ)` followed by the braiding `b_{X,Y'}` is `b_{X,Y}` followed by `θ ⊗ U_X`. -/
theorem s7_fl_braid_snd {A T X Y Y' : B} (F : A ⟶ X ⊗ Y) {g g' : Y ⟶ Y'} (θ : g ⟶ g') (W : Y' ⊗ X ⟶ T) :
    CastWord₁ (F ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (braid X Y' ≫ W)))
      ((F ≫ braid X Y) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X)) ▷ W)) :=
  ((((CastWord₁.whiskerRight_comp' _ _ _).symm.trans ((s7_slide_braid_snd θ).whiskerRight W)).trans
    (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft F).trans (CastWord₁.comp_whiskerLeft' F (braid X Y) _)

end PhaseCBraid

end MonoidalBicategory

namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory

section PhaseCLetters
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
include dR dS dP M N Q

/-! ### The sixteen letter lemmas (§6f): LEFT atom (decorated face, as printed after B15) ↔ RIGHT atom (post-A′), frames `u` and whiskers `W` free -/

set_option linter.unusedSectionVars false in
/-- **h.** `Σ(U_I ⊗ C'_S, M ⊗ U)⁻¹` ↔ `Σ(C'_S, M ⊗ U)⁻¹` (R#1). -/
theorem s7_pc_h {A T : B} (u : A ⟶ (unitObj B ⊗ unitObj B) ⊗ (R ⊗ dR.dual)) (W : (unitObj B ⊗ (S ⊗ dS.dual)) ⊗ (S ⊗ dR.dual) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (𝟙 (unitObj B) ⊗ₘ dS.coev) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ W))
      (((u ≫ assoc (unitObj B) (unitObj B) (R ⊗ dR.dual)) ≫ lunit (unitObj B ⊗ (R ⊗ dR.dual))) ◁
        ((interchanger dS.coev (M ⊗ₘ 𝟙 dR.dual)).inv ▷ (lunitInv ((S ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) ≫ (assocInv (unitObj B) (S ⊗ dS.dual) (S ⊗ dR.dual) ≫ W)))) :=
  s7_fl_undecFst u dS.coev (M ⊗ₘ 𝟙 dR.dual) W

set_option linter.unusedSectionVars false in
/-- **j.** `Σ(U_I ⊗ N, E_S ⊗ U)⁻¹` ↔ `Σ(N, E_S ⊗ U)⁻¹` (R#2). -/
theorem s7_pc_j {A T : B} (u : A ⟶ (unitObj B ⊗ S) ⊗ ((dS.dual ⊗ S) ⊗ dR.dual)) (W : (unitObj B ⊗ P) ⊗ (unitObj B ⊗ dR.dual) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (𝟙 (unitObj B) ⊗ₘ N) (dS.ev ⊗ₘ 𝟙 dR.dual)).inv ▷ W))
      (((u ≫ assoc (unitObj B) S ((dS.dual ⊗ S) ⊗ dR.dual)) ≫ lunit (S ⊗ ((dS.dual ⊗ S) ⊗ dR.dual))) ◁
        ((interchanger N (dS.ev ⊗ₘ 𝟙 dR.dual)).inv ▷ (lunitInv (P ⊗ (unitObj B ⊗ dR.dual)) ≫ (assocInv (unitObj B) P (unitObj B ⊗ dR.dual) ≫ W)))) :=
  s7_fl_undecFst u N (dS.ev ⊗ₘ 𝟙 dR.dual) W

set_option linter.unusedSectionVars false in
/-- **k.** `Σ(U_I ⊗ (N ⊗ U), M ⊗ U)⁻¹` ↔ `Σ(N ⊗ U, M ⊗ U)⁻¹` (R#4). -/
theorem s7_pc_k {A T : B} (u : A ⟶ (unitObj B ⊗ (S ⊗ dS.dual)) ⊗ (R ⊗ dR.dual)) (W : (unitObj B ⊗ (P ⊗ dS.dual)) ⊗ (S ⊗ dR.dual) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (𝟙 (unitObj B) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ W))
      (((u ≫ assoc (unitObj B) (S ⊗ dS.dual) (R ⊗ dR.dual)) ≫ lunit ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual))) ◁
        ((interchanger (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ (lunitInv ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) ≫ (assocInv (unitObj B) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ W)))) :=
  s7_fl_undecFst u (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) W

set_option linter.unusedSectionVars false in
/-- **e.** `Σ(C'_P, U_I ⊗ C'_R)⁻¹` ↔ `Σ(C'_P ⊗ U_I, C'_R)⁻¹` (R#15): (D-iii) with `Z = I`. -/
theorem s7_pc_e {A T : B} (u : A ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)) (W : (P ⊗ dP.dual) ⊗ (unitObj B ⊗ (R ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dP.coev (𝟙 (unitObj B) ⊗ₘ dR.coev)).inv ▷ W))
      ((u ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ◁
        ((interchanger (dP.coev ⊗ₘ 𝟙 (unitObj B)) dR.coev).inv ▷ (assoc (P ⊗ dP.dual) (unitObj B) (R ⊗ dR.dual) ≫ W))) := by
  refine (CastWord₁.of_eq (whiskerLeft_eq_of_eq (show u = (u ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B) by
    rw [Category.assoc, assocInv_comp_assoc, Category.comp_id]) _)).trans ?_
  exact (s7_fl_diii (u ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) dP.coev dR.coev W).symm

set_option linter.unusedSectionVars false in
/-- **i.** the slot letter `U_{P⊗P'} ⊗ Σ(C'_S, C'_R)⁻¹` ↔ `Σ(U_{P⊗P'} ⊗ C'_S, C'_R)⁻¹` (R#16): (D-ii). -/
theorem s7_pc_i {A T : B} (u : A ⟶ (P ⊗ dP.dual) ⊗ (unitObj B ⊗ unitObj B)) (W : (P ⊗ dP.dual) ⊗ ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ dP.dual)) ×ₘ (interchanger dS.coev dR.coev).inv) ▷ W))
      ((u ≫ assocInv (P ⊗ dP.dual) (unitObj B) (unitObj B)) ◁
        ((interchanger (𝟙 (P ⊗ dP.dual) ⊗ₘ dS.coev) dR.coev).inv ▷ (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ W))) := by
  refine ((CastWord₁.whiskerRight_congr _ (show W = assocInv (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ W) by
    rw [← Category.assoc, assocInv_comp_assoc, Category.id_comp])).whiskerLeft u).trans ?_
  exact s7_fl_dii u dS.coev dR.coev (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ W)

set_option linter.unusedSectionVars false in
/-- **a.** `Σ(C'_P, (N ⊗ U) ⊗ U_{R⊗R'})⁻¹` ↔ the (D-i) slot `Σ(C'_P, N ⊗ U)⁻¹ ⊗ U_{R⊗R'}` (R#11's letter after the ε trip). -/
theorem s7_pc_a {A T : B} (u : A ⟶ unitObj B ⊗ ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual))) (W : (P ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷ W))
      ((u ≫ assocInv (unitObj B) (S ⊗ dS.dual) (R ⊗ dR.dual)) ◁
        ((tensorFun B).map₂ ((interchanger dP.coev (N ⊗ₘ 𝟙 dS.dual)).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (assoc (P ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ W))) := by
  refine ((CastWord₁.whiskerRight_congr _ (show W = assocInv (P ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ (assoc (P ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ W) by
    rw [← Category.assoc, assocInv_comp_assoc, Category.id_comp])).whiskerLeft u).trans ?_
  exact s7_fl_di u dP.coev (N ⊗ₘ 𝟙 dS.dual) (assoc (P ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ W)

set_option linter.unusedSectionVars false in
/-- **c.** `Σ(C'_P, C'_S ⊗ U_{R⊗R'})⁻¹` ↔ the (D-i) slot `Σ(C'_P, C'_S)⁻¹ ⊗ U_{R⊗R'}` (R#12's letter after the ε trip). -/
theorem s7_pc_c {A T : B} (u : A ⟶ unitObj B ⊗ (unitObj B ⊗ (R ⊗ dR.dual))) (W : (P ⊗ dP.dual) ⊗ ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dP.coev (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷ W))
      ((u ≫ assocInv (unitObj B) (unitObj B) (R ⊗ dR.dual)) ◁
        ((tensorFun B).map₂ ((interchanger dP.coev dS.coev).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ W))) := by
  refine ((CastWord₁.whiskerRight_congr _ (show W = assocInv (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ W) by
    rw [← Category.assoc, assocInv_comp_assoc, Category.id_comp])).whiskerLeft u).trans ?_
  exact s7_fl_di u dP.coev dS.coev (assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ W)

set_option linter.unusedSectionVars false in
/-- **m₁.** `Σ(Q ⊗ U, (N ⊗ U) ⊗ U_{R⊗R'})⁻¹` ↔ the (D-i) slot `Σ(Q ⊗ U, N ⊗ U)⁻¹ ⊗ U_{R⊗R'}` (R#14). -/
theorem s7_pc_m1 {A T : B} (u : A ⟶ (P ⊗ dP.dual) ⊗ ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual))) (W : (R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷ W))
      ((u ≫ assocInv (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)) ◁
        ((tensorFun B).map₂ ((interchanger (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ W))) := by
  refine ((CastWord₁.whiskerRight_congr _ (show W = assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ W) by
    rw [← Category.assoc, assocInv_comp_assoc, Category.id_comp])).whiskerLeft u).trans ?_
  exact s7_fl_di u (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (R ⊗ dR.dual) ≫ W)

set_option linter.unusedSectionVars false in
/-- **n.** `Σ(E_R, (U_I ⊗ E_S) ≫ R_I)⁻¹` ↔ `Σ(E_R, E_S)⁻¹` (the `n′` of `s7_exch_f_n`): the cast `R_I` peeled, the unit face of the second argument. -/
theorem s7_pc_n {A T : B} (u : A ⟶ (dR.dual ⊗ R) ⊗ (unitObj B ⊗ (dS.dual ⊗ S))) (W : unitObj B ⊗ unitObj B ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dR.ev ((𝟙 (unitObj B) ⊗ₘ dS.ev) ≫ runit (unitObj B))).inv ▷ W))
      (((u ≫ assocInv (dR.dual ⊗ R) (unitObj B) (dS.dual ⊗ S)) ≫ (runit (dR.dual ⊗ R) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁
        ((interchanger dR.ev dS.ev).inv ▷ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
          (assoc (unitObj B) (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ W))))) :=
  (s7_fl_peel_snd_post u dR.ev (𝟙 (unitObj B) ⊗ₘ dS.ev) (IsCastHom.runit (unitObj B)) W).trans
    (s7_fl_undecSnd u dR.ev dS.ev ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ W))

set_option linter.unusedSectionVars false in
/-- **g.** `Σ(E_R, a• ≫ (a• ⊗ U) ≫ a ≫ (E_P ⊗ U))⁻¹` ↔ `Σ(E_R, E_P ⊗ U_{S'⊗S})⁻¹` (R#18): the three cast factors peeled into the frame. -/
theorem s7_pc_g {A T : B} (u : A ⟶ (dR.dual ⊗ R) ⊗ (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) (W : unitObj B ⊗ (unitObj B ⊗ (dS.dual ⊗ S)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dR.ev (assocInv dP.dual (P ⊗ dS.dual) S ≫ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S)))))).inv ▷ W))
      ((((u ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ◁
        ((interchanger dR.ev (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S))).inv ▷ W)) :=
  ((s7_fl_peel_snd_pre u dR.ev (IsCastHom.assocInv dP.dual (P ⊗ dS.dual) S) _ W).trans
    (s7_fl_peel_snd_pre _ dR.ev (IsCastHom.tensorHom (IsCastHom.assocInv dP.dual P dS.dual) (IsCastHom.id S)) _ W)).trans
    (s7_fl_peel_snd_pre _ dR.ev (IsCastHom.assoc (dP.dual ⊗ P) dS.dual S) _ W)

set_option linter.unusedSectionVars false in
/-- `(U_P ⊗ E_S) ⊗ U_{R'}` through the associators. -/
theorem s7_pc_bsnd : (𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual =
    assoc P (dS.dual ⊗ S) dR.dual ≫ ((𝟙 P ⊗ₘ (dS.ev ⊗ₘ 𝟙 dR.dual)) ≫ assocInv P (unitObj B) dR.dual) :=
  (s7_pushtail_eq P dS.ev dR.dual).symm

set_option linter.unusedSectionVars false in
/-- `U_{P⊗S'} ⊗ (M ⊗ U)` through the associators. -/
theorem s7_pc_dsnd : 𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual) =
    assoc P dS.dual (R ⊗ dR.dual) ≫ ((𝟙 P ⊗ₘ (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv P dS.dual (S ⊗ dR.dual)) := by
  have e : (𝟙 P ⊗ₘ 𝟙 dS.dual : P ⊗ dS.dual ⟶ P ⊗ dS.dual) = 𝟙 (P ⊗ dS.dual) := MonoidalBicategory.tensor_map_id (P, dS.dual)
  rw [← e, ← Category.assoc, ← tensorHom_assoc_comp_assoc (𝟙 P) (𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual), Category.assoc, assoc_comp_assocInv, Category.comp_id]

set_option linter.unusedSectionVars false in
/-- `(Q ⊗ U_{P'}) ⊗ U_P` through the associators. -/
theorem s7_pc_m2fst : (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 P = assoc P dP.dual P ≫ ((Q ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assocInv R dP.dual P) := by
  have e : (𝟙 dP.dual ⊗ₘ 𝟙 P : dP.dual ⊗ P ⟶ dP.dual ⊗ P) = 𝟙 (dP.dual ⊗ P) := MonoidalBicategory.tensor_map_id (dP.dual, P)
  rw [← e, ← Category.assoc, ← tensorHom_assoc_comp_assoc Q (𝟙 dP.dual) (𝟙 P), Category.assoc, assoc_comp_assocInv, Category.comp_id]

set_option linter.unusedSectionVars false in
/-- **b.** `Σ(C'_P, (U_P ⊗ E_S) ⊗ U)⁻¹` ↔ `Σ(C'_P ⊗ U_P, E_S ⊗ U)⁻¹` (R#3): the second argument re-bracketed, (D-iii) backwards. -/
theorem s7_pc_b {A T : B} (u : A ⟶ unitObj B ⊗ ((P ⊗ (dS.dual ⊗ S)) ⊗ dR.dual)) (W : (P ⊗ dP.dual) ⊗ ((P ⊗ unitObj B) ⊗ dR.dual) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dP.coev ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷ W))
      (((u ≫ (𝟙 (unitObj B) ⊗ₘ assoc P (dS.dual ⊗ S) dR.dual)) ≫ assocInv (unitObj B) P ((dS.dual ⊗ S) ⊗ dR.dual)) ◁
        ((interchanger (dP.coev ⊗ₘ 𝟙 P) (dS.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assoc (P ⊗ dP.dual) P (unitObj B ⊗ dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv P (unitObj B) dR.dual) ≫ W)))) := by
  refine (((s7_interchanger_congr_snd_inv dP.coev (s7_pc_bsnd dR dS dP M N Q)).whiskerRight _).whiskerLeft _).trans ?_
  refine (s7_fl_peel_snd _ dP.coev (IsCastHom.assoc P (dS.dual ⊗ S) dR.dual) (𝟙 P ⊗ₘ (dS.ev ⊗ₘ 𝟙 dR.dual))
    (IsCastHom.assocInv P (unitObj B) dR.dual) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assocInv (unitObj B) P ((dS.dual ⊗ S) ⊗ dR.dual)) (assoc (unitObj B) P ((dS.dual ⊗ S) ⊗ dR.dual))
    (assocInv_comp_assoc _ _ _) _).trans ?_
  exact (s7_fl_diii _ dP.coev (dS.ev ⊗ₘ 𝟙 dR.dual) _).symm

set_option linter.unusedSectionVars false in
/-- **d.** `Σ(C'_P, U_{P⊗S'} ⊗ (M ⊗ U))⁻¹` ↔ `Σ((C'_P ⊗ U_P) ⊗ U_{S'}, M ⊗ U)⁻¹` (R#5): re-bracketing, (D-iii) backwards twice. -/
theorem s7_pc_d {A T : B} (u : A ⟶ unitObj B ⊗ ((P ⊗ dS.dual) ⊗ (R ⊗ dR.dual))) (W : (P ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger dP.coev (𝟙 (P ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)).inv ▷ W))
      ((((u ≫ (𝟙 (unitObj B) ⊗ₘ assoc P dS.dual (R ⊗ dR.dual))) ≫ assocInv (unitObj B) P (dS.dual ⊗ (R ⊗ dR.dual))) ≫
          assocInv (unitObj B ⊗ P) dS.dual (R ⊗ dR.dual)) ◁
        ((interchanger ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assoc ((P ⊗ dP.dual) ⊗ P) dS.dual (S ⊗ dR.dual) ≫ (assoc (P ⊗ dP.dual) P (dS.dual ⊗ (S ⊗ dR.dual)) ≫
            ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv P dS.dual (S ⊗ dR.dual)) ≫ W))))) := by
  refine (((s7_interchanger_congr_snd_inv dP.coev (s7_pc_dsnd dR dS dP M N Q)).whiskerRight _).whiskerLeft _).trans ?_
  refine (s7_fl_peel_snd _ dP.coev (IsCastHom.assoc P dS.dual (R ⊗ dR.dual)) (𝟙 P ⊗ₘ (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
    (IsCastHom.assocInv P dS.dual (S ⊗ dR.dual)) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assocInv (unitObj B) P (dS.dual ⊗ (R ⊗ dR.dual))) (assoc (unitObj B) P (dS.dual ⊗ (R ⊗ dR.dual)))
    (assocInv_comp_assoc _ _ _) _).trans ?_
  refine (s7_fl_diii _ dP.coev (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assocInv (unitObj B ⊗ P) dS.dual (R ⊗ dR.dual)) (assoc (unitObj B ⊗ P) dS.dual (R ⊗ dR.dual))
    (assocInv_comp_assoc _ _ _) _).trans ?_
  exact (s7_fl_diii _ (dP.coev ⊗ₘ 𝟙 P) (M ⊗ₘ 𝟙 dR.dual) _).symm

set_option linter.unusedSectionVars false in
/-- **m₂.** `Σ(Q ⊗ U, U_{P⊗S'} ⊗ (M ⊗ U))⁻¹` ↔ `Σ((Q ⊗ U_{P'⊗P}) ⊗ U_{S'}, M ⊗ U)⁻¹` (the `m₂′` of `s7_rt_eps`). -/
theorem s7_pc_m2 {A T : B} (u : A ⟶ (P ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (R ⊗ dR.dual))) (W : (R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (Q ⊗ₘ 𝟙 dP.dual) (𝟙 (P ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)).inv ▷ W))
      (((((u ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assoc P dS.dual (R ⊗ dR.dual))) ≫ assocInv (P ⊗ dP.dual) P (dS.dual ⊗ (R ⊗ dR.dual))) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ (R ⊗ dR.dual)))) ≫ assocInv (P ⊗ (dP.dual ⊗ P)) dS.dual (R ⊗ dR.dual)) ◁
        ((interchanger ((Q ⊗ₘ 𝟙 (dP.dual ⊗ P)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assoc (R ⊗ (dP.dual ⊗ P)) dS.dual (S ⊗ dR.dual) ≫ ((assocInv R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ (S ⊗ dR.dual))) ≫
            (assoc (R ⊗ dP.dual) P (dS.dual ⊗ (S ⊗ dR.dual)) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv P dS.dual (S ⊗ dR.dual)) ≫ W)))))) := by
  refine (((s7_interchanger_congr_snd_inv (Q ⊗ₘ 𝟙 dP.dual) (s7_pc_dsnd dR dS dP M N Q)).whiskerRight _).whiskerLeft _).trans ?_
  refine (s7_fl_peel_snd _ (Q ⊗ₘ 𝟙 dP.dual) (IsCastHom.assoc P dS.dual (R ⊗ dR.dual)) (𝟙 P ⊗ₘ (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
    (IsCastHom.assocInv P dS.dual (S ⊗ dR.dual)) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assocInv (P ⊗ dP.dual) P (dS.dual ⊗ (R ⊗ dR.dual))) (assoc (P ⊗ dP.dual) P (dS.dual ⊗ (R ⊗ dR.dual))) (assocInv_comp_assoc _ _ _) _).trans ?_
  refine (s7_fl_diii _ (Q ⊗ₘ 𝟙 dP.dual) (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) _).symm.trans ?_
  refine (((s7_interchanger_congr_fst_inv (s7_pc_m2fst dR dS dP M N Q) (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).whiskerRight _).whiskerLeft _).trans ?_
  refine (s7_fl_peel_fst _ (IsCastHom.assoc P dP.dual P) (Q ⊗ₘ 𝟙 (dP.dual ⊗ P)) (IsCastHom.assocInv R dP.dual P) (𝟙 dS.dual ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) _).trans ?_
  refine (s7_fl_frame_ins _ (assocInv (P ⊗ (dP.dual ⊗ P)) dS.dual (R ⊗ dR.dual)) (assoc (P ⊗ (dP.dual ⊗ P)) dS.dual (R ⊗ dR.dual))
    (assocInv_comp_assoc _ _ _) _).trans ?_
  exact (s7_fl_diii _ (Q ⊗ₘ 𝟙 (dP.dual ⊗ P)) (M ⊗ₘ 𝟙 dR.dual) _).symm

set_option linter.unusedSectionVars false in
/-- **l.** `Σ(U_{R'} ⊗ Q, (U_I ⊗ E_S) ≫ R_I)⁻¹` after the cyclic shift of `P` ↔ `Σ(Q, E_S ⊗ U_{R'})⁻¹` before it (R#7): the `R_I` cast peeled, the
unit face, then back through (D-ii), the braiding (F) and (D-i). -/
theorem s7_pc_l {A T : B} (u : A ⟶ (dR.dual ⊗ P) ⊗ (unitObj B ⊗ (dS.dual ⊗ S))) (W : (dR.dual ⊗ R) ⊗ unitObj B ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (𝟙 dR.dual ⊗ₘ Q) ((𝟙 (unitObj B) ⊗ₘ dS.ev) ≫ runit (unitObj B))).inv ▷ W))
      ((((((u ≫ assocInv (dR.dual ⊗ P) (unitObj B) (dS.dual ⊗ S)) ≫ (runit (dR.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ assoc dR.dual P (dS.dual ⊗ S)) ≫
          braidInv (P ⊗ (dS.dual ⊗ S)) dR.dual) ≫ assoc P (dS.dual ⊗ S) dR.dual) ◁
        ((interchanger Q (dS.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assocInv R (unitObj B) dR.dual ≫ (braid (R ⊗ unitObj B) dR.dual ≫ (assocInv dR.dual R (unitObj B) ≫
            ((runitInv (dR.dual ⊗ R) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc (dR.dual ⊗ R) (unitObj B) (unitObj B) ≫
              ((𝟙 (dR.dual ⊗ R) ⊗ₘ runit (unitObj B)) ≫ W)))))))) := by
  refine (s7_fl_peel_snd_post u (𝟙 dR.dual ⊗ₘ Q) (𝟙 (unitObj B) ⊗ₘ dS.ev) (IsCastHom.runit (unitObj B)) W).trans ?_
  refine (s7_fl_undecSnd u (𝟙 dR.dual ⊗ₘ Q) dS.ev _).trans ?_
  refine (s7_fl_frame_ins _ (assoc dR.dual P (dS.dual ⊗ S)) (assocInv dR.dual P (dS.dual ⊗ S)) (assoc_comp_assocInv _ _ _) _).trans ?_
  refine (s7_fl_dii _ Q dS.ev _).symm.trans ?_
  refine (s7_fl_frame_ins _ (braidInv (P ⊗ (dS.dual ⊗ S)) dR.dual) (braid (P ⊗ (dS.dual ⊗ S)) dR.dual) (SyllepticMonoidalBicategory.braidInv_comp_braid _ _) _).trans ?_
  refine (s7_fl_braid_fst _ ((interchanger Q dS.ev).inv) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assoc P (dS.dual ⊗ S) dR.dual) (assocInv P (dS.dual ⊗ S) dR.dual) (assoc_comp_assocInv _ _ _) _).trans ?_
  exact (s7_fl_di _ Q dS.ev _).symm

set_option linter.unusedSectionVars false in
/-- `U_{R'⊗P} ⊗ E_P` through the associators. -/
theorem s7_pc_ofst : 𝟙 (dR.dual ⊗ P) ⊗ₘ dP.ev =
    assoc dR.dual P (dP.dual ⊗ P) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.ev)) ≫ assocInv dR.dual P (unitObj B)) := by
  have e : (𝟙 dR.dual ⊗ₘ 𝟙 P : dR.dual ⊗ P ⟶ dR.dual ⊗ P) = 𝟙 (dR.dual ⊗ P) := MonoidalBicategory.tensor_map_id (dR.dual, P)
  rw [← e, ← Category.assoc, ← tensorHom_assoc_comp_assoc (𝟙 dR.dual) (𝟙 P) dP.ev, Category.assoc, assoc_comp_assocInv, Category.comp_id]

set_option linter.unusedSectionVars false in
/-- `(E_P ⊗ U_{S'⊗S}) ⊗ U_{R'}` as `(E_P ⊗ U_{S'}) ⊗ U_{S⊗R'}` between associator casts. -/
theorem s7_pc_fsnd : (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual =
    ((assocInv (dP.dual ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ assoc ((dP.dual ⊗ P) ⊗ dS.dual) S dR.dual) ≫ (((dP.ev ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (assocInv (unitObj B ⊗ dS.dual) S dR.dual ≫ (assoc (unitObj B) dS.dual S ⊗ₘ 𝟙 dR.dual))) := by
  have e₁ : (𝟙 S ⊗ₘ 𝟙 dR.dual : S ⊗ dR.dual ⟶ S ⊗ dR.dual) = 𝟙 (S ⊗ dR.dual) := MonoidalBicategory.tensor_map_id (S, dR.dual)
  have e₂ : (𝟙 dS.dual ⊗ₘ 𝟙 S : dS.dual ⊗ S ⟶ dS.dual ⊗ S) = 𝟙 (dS.dual ⊗ S) := MonoidalBicategory.tensor_map_id (dS.dual, S)
  simp only [Category.assoc]
  rw [← e₁, ← reassoc_of% (tensorHom_assoc_comp_assoc (dP.ev ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)),
    ← Category.assoc (assoc (unitObj B ⊗ dS.dual) S dR.dual), assoc_comp_assocInv, Category.id_comp,
    ← reassoc_of% (comp_tensorHom_id (assocInv (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) dR.dual),
    ← comp_tensorHom_id, ← tensorHom_assoc_comp_assocInv dP.ev (𝟙 dS.dual) (𝟙 S), Category.assoc, assocInv_comp_assoc, Category.comp_id, e₂]

set_option linter.unusedSectionVars false in
/-- **o.** the slot letter `U_{R'⊗P} ⊗ θ` (`θ` = the swap of `E_P` and `E_S` with its casts and inner frames, after the cyclic shift of `P`) ↔
`Σ(U_P ⊗ E_P, E_S ⊗ U_{R'})⁻¹` before the shift (R#6): casts and inner frames out of the slot, (D-ii), the first argument re-bracketed, then back
through (D-ii), the braiding (F) and (D-i). -/
theorem s7_pc_o {A T : B} (u : A ⟶ (dR.dual ⊗ P) ⊗ (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) (W : (dR.dual ⊗ P) ⊗ unitObj B ⟶ T) :
    CastWord₁ (u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ P)) ×ₘ (eqToHom (s7_hexE_p dR dS dP M N Q) ≫ (assocInv dP.dual (P ⊗ dS.dual) S ◁ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S ◁ ((interchanger dP.ev dS.ev).inv ▷ runit (unitObj B))))) ≫ eqToHom (s7_hexE_q dR dS dP M N Q))) ▷ W))
      (((((((((u ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ assocInv (dR.dual ⊗ P) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫
          (assoc dR.dual P (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ assoc dR.dual (P ⊗ (dP.dual ⊗ P)) (dS.dual ⊗ S)) ≫ braidInv ((P ⊗ (dP.dual ⊗ P)) ⊗ (dS.dual ⊗ S)) dR.dual) ≫
          assoc (P ⊗ (dP.dual ⊗ P)) (dS.dual ⊗ S) dR.dual) ◁
        ((interchanger (𝟙 P ⊗ₘ dP.ev) (dS.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assocInv (P ⊗ unitObj B) (unitObj B) dR.dual ≫ (braid ((P ⊗ unitObj B) ⊗ unitObj B) dR.dual ≫
            (assocInv dR.dual (P ⊗ unitObj B) (unitObj B) ≫ ((assocInv dR.dual P (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
              (assoc (dR.dual ⊗ P) (unitObj B) (unitObj B) ≫ ((𝟙 (dR.dual ⊗ P) ⊗ₘ runit (unitObj B)) ≫ W)))))))) := by
  refine (s7_fl_slot_casts u _ W).trans ?_
  refine (s7_fl_slot_whiskerLeft _ (assocInv dP.dual (P ⊗ dS.dual) S) _ _).trans ?_
  refine (s7_fl_slot_whiskerLeft _ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) _ _).trans ?_
  refine (s7_fl_slot_whiskerLeft _ (assoc (dP.dual ⊗ P) dS.dual S) _ _).trans ?_
  refine (s7_fl_slot_whiskerRight _ ((interchanger dP.ev dS.ev).inv) (runit (unitObj B)) _).trans ?_
  refine (s7_fl_whisker_ins _ _ (assocInv (dR.dual ⊗ P) (unitObj B) (unitObj B)) (assoc (dR.dual ⊗ P) (unitObj B) (unitObj B)) (assocInv_comp_assoc _ _ _) _).trans ?_
  refine (s7_fl_dii _ dP.ev dS.ev _).trans ?_
  refine (((s7_interchanger_congr_fst_inv (s7_pc_ofst dR dS dP M N Q) dS.ev).whiskerRight _).whiskerLeft _).trans ?_
  refine (s7_fl_peel_fst _ (IsCastHom.assoc dR.dual P (dP.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.ev)) (IsCastHom.assocInv dR.dual P (unitObj B)) dS.ev _).trans ?_
  refine (s7_fl_frame_ins _ (assoc dR.dual (P ⊗ (dP.dual ⊗ P)) (dS.dual ⊗ S)) (assocInv dR.dual (P ⊗ (dP.dual ⊗ P)) (dS.dual ⊗ S)) (assoc_comp_assocInv _ _ _) _).trans ?_
  refine (s7_fl_dii _ (𝟙 P ⊗ₘ dP.ev) dS.ev _).symm.trans ?_
  refine (s7_fl_frame_ins _ (braidInv ((P ⊗ (dP.dual ⊗ P)) ⊗ (dS.dual ⊗ S)) dR.dual) (braid ((P ⊗ (dP.dual ⊗ P)) ⊗ (dS.dual ⊗ S)) dR.dual)
    (SyllepticMonoidalBicategory.braidInv_comp_braid _ _) _).trans ?_
  refine (s7_fl_braid_fst _ ((interchanger (𝟙 P ⊗ₘ dP.ev) dS.ev).inv) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assoc (P ⊗ (dP.dual ⊗ P)) (dS.dual ⊗ S) dR.dual) (assocInv (P ⊗ (dP.dual ⊗ P)) (dS.dual ⊗ S) dR.dual) (assoc_comp_assocInv _ _ _) _).trans ?_
  exact (s7_fl_di _ (𝟙 P ⊗ₘ dP.ev) dS.ev _).symm

set_option linter.unusedSectionVars false in
/-- **f.** `Σ(U_{R'} ⊗ Q, a• ≫ (a• ⊗ U) ≫ a ≫ (E_P ⊗ U_{S'⊗S}))⁻¹` after the cyclic shift of `P` ↔ the (D-i) slot `Σ(Q, E_P ⊗ U_{S'})⁻¹ ⊗ U_{S⊗R'}`
before it (the `f⁗` of `s7_rt_eps`, whose frame also carries `U ⊗ (M ⊗ U)`): three casts peeled, back through (D-ii), (F), (D-i), the second argument
re-bracketed, (D-i). -/
theorem s7_pc_f {A T : B} (u : A ⟶ (dR.dual ⊗ P) ⊗ (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) (W : (dR.dual ⊗ R) ⊗ (unitObj B ⊗ (dS.dual ⊗ S)) ⟶ T) :
    CastWord₁ (u ◁ ((interchanger (𝟙 dR.dual ⊗ₘ Q) (assocInv dP.dual (P ⊗ dS.dual) S ≫ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S)))))).inv ▷ W))
      (((((((((u ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ assoc dR.dual P ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) ≫
          braidInv (P ⊗ ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) dR.dual) ≫ assoc P ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) dR.dual) ≫ (𝟙 P ⊗ₘ ((assocInv (dP.dual ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ assoc ((dP.dual ⊗ P) ⊗ dS.dual) S dR.dual))) ≫
          assocInv P ((dP.dual ⊗ P) ⊗ dS.dual) (S ⊗ dR.dual)) ◁
        ((tensorFun B).map₂ ((interchanger Q (dP.ev ⊗ₘ 𝟙 dS.dual)).inv ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual))) ▷
          (assoc R (unitObj B ⊗ dS.dual) (S ⊗ dR.dual) ≫ ((𝟙 R ⊗ₘ (assocInv (unitObj B ⊗ dS.dual) S dR.dual ≫ (assoc (unitObj B) dS.dual S ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv R (unitObj B ⊗ (dS.dual ⊗ S)) dR.dual ≫
            (braid (R ⊗ (unitObj B ⊗ (dS.dual ⊗ S))) dR.dual ≫ (assocInv dR.dual R (unitObj B ⊗ (dS.dual ⊗ S)) ≫ W))))))) := by
  refine (s7_fl_peel_snd_pre u (𝟙 dR.dual ⊗ₘ Q) (IsCastHom.assocInv dP.dual (P ⊗ dS.dual) S) _ W).trans ?_
  refine (s7_fl_peel_snd_pre _ (𝟙 dR.dual ⊗ₘ Q) (IsCastHom.tensorHom (IsCastHom.assocInv dP.dual P dS.dual) (IsCastHom.id S)) _ W).trans ?_
  refine (s7_fl_peel_snd_pre _ (𝟙 dR.dual ⊗ₘ Q) (IsCastHom.assoc (dP.dual ⊗ P) dS.dual S) _ W).trans ?_
  refine (s7_fl_frame_ins _ (assoc dR.dual P ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) (assocInv dR.dual P ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) (assoc_comp_assocInv _ _ _) _).trans ?_
  refine (s7_fl_dii _ Q (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S)) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (braidInv (P ⊗ ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) dR.dual) (braid (P ⊗ ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))) dR.dual)
    (SyllepticMonoidalBicategory.braidInv_comp_braid _ _) _).trans ?_
  refine (s7_fl_braid_fst _ ((interchanger Q (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S))).inv) _).symm.trans ?_
  refine (s7_fl_frame_ins _ (assoc P ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) dR.dual) (assocInv P ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) dR.dual) (assoc_comp_assocInv _ _ _) _).trans ?_
  refine (s7_fl_di _ Q (dP.ev ⊗ₘ 𝟙 (dS.dual ⊗ S)) _).symm.trans ?_
  refine (((s7_interchanger_congr_snd_inv Q (s7_pc_fsnd dR dS dP M N Q)).whiskerRight _).whiskerLeft _).trans ?_
  refine (s7_fl_peel_snd _ Q (IsCastHom.comp (IsCastHom.tensorHom (IsCastHom.assocInv (dP.dual ⊗ P) dS.dual S) (IsCastHom.id dR.dual))
    (IsCastHom.assoc ((dP.dual ⊗ P) ⊗ dS.dual) S dR.dual)) ((dP.ev ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))
    (IsCastHom.comp (IsCastHom.assocInv (unitObj B ⊗ dS.dual) S dR.dual) (IsCastHom.tensorHom (IsCastHom.assoc (unitObj B) dS.dual S) (IsCastHom.id dR.dual))) _).symm.trans ?_
  refine (s7_fl_whisker_ins _ _ (assocInv R (unitObj B ⊗ dS.dual) (S ⊗ dR.dual)) (assoc R (unitObj B ⊗ dS.dual) (S ⊗ dR.dual)) (assocInv_comp_assoc _ _ _) _).trans ?_
  exact s7_fl_di _ Q (dP.ev ⊗ₘ 𝟙 dS.dual) _

end PhaseCLetters
end ShadowDatum
end Cattrace
