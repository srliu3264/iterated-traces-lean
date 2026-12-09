import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# The weak tensorator cells of the library, normalized to `Σ` (NecklaceSigma.Tensorator)

Under the quasistrict model (`coord/changes/quasistrict.md`; `open scoped Cattrace.Quasistrict`) the tensorator `χ = (tensorFun B).mapComp`
is a cast whenever the later pair's first factor or the earlier pair's second factor is an identity (the cubical fields); what stays weak is
exactly the interchanger `Σ_{f,g}`, the landed `blockInterchange f g : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)` (= the
inverse of Gray.lean's `interchanger f g`, T1). This module writes every weak tensorator-type cell of the library as
`casts ≫ one blockInterchange (whiskered) ≫ casts`, so that the erase+sort mode (the designer's `erase_sort.py` over the Σ-library
`NecklaceSigma`) sees only `Σ` swaps and casts in the three-block instances (O), (O°), (Σ), (Σ°) and in the junction residues:

* T1 `blockInterchange_symm_eq_interchanger` — any monoidal bicategory;
* T2 `isCast_blockUnitMerge`, `blockUnitMerge_hom_eqToHom` — the half of `Σ` with the cubical position: a cast;
* T3 `unitBlockMerge_hom_eq` — the other half: `Σ` followed by a cast;
* T4 `isCast_tensorIdCompRight`, T5 `isCast_compTensorLeftId` — casts (cubical position);
* T6 `tensorIdCompLeft_hom_eq`, T7 `compTensorRightId_hom_eq` — casts around one whiskered `Σ`;
* T8 `tensor_mapComp_hom_eq` — the master form: `χ` at an arbitrary pair `(a, b), (c, d)` is casts around `a ⊗ 𝟙 ◁ Σ_{c,b}⁻¹ ▷ 𝟙 ⊗ d`.

T6-T8 are proved by the cast-conjugation calculus `Cattrace.CastConj` of this module (both sides of each are the one weak tensorator
`mapComp (𝟙 ×ₘ b) (c ×ₘ 𝟙)` whiskered into place, conjugated by casts; `CastConj.ext` is proof irrelevance), from Mathlib's
`Pseudofunctor.mapComp_assoc_left_hom/right_hom` read under the cubical casts (`CastConj.mapComp_comp_left/right`). 0 sorry.
Names coordinated with the Σ-library's author (SIGMA_LIB.md); the calculus is generic and may move to `NecklaceSigma.Cast` later.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory Cattrace.Quasistrict

/-! ## The cast-conjugation calculus

`CastConj W θ` says `θ = eqToHom p ≫ W ≫ eqToHom q`: `θ` is the 2-cell `W` conjugated by casts. Two 2-cells conjugate to the same
`W` are equal (`CastConj.ext`, proof irrelevance), and the predicate is closed under composition with casts, whiskering, inversion
and transport along equal 1-cells. With `CastConj.mapComp_comp_left/right` (the pseudofunctor laws `mapComp_assoc_*` read under
the cubical casts) it gives T6-T8 in a few lines each: both sides of each are conjugate to the one weak tensorator
`mapComp (𝟙 ×ₘ b) (c ×ₘ 𝟙)` whiskered into place. Generic (any bicategory / any pseudofunctor between strict bicategories). -/

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B]

/-- `θ` is the 2-cell `W` conjugated by casts: `θ = eqToHom p ≫ W ≫ eqToHom q`. -/
def CastConj {X Y : B} {s t s' t' : X ⟶ Y} (W : s ⟶ t) (θ : s' ⟶ t') : Prop :=
  ∃ (p : s' = s) (q : t = t'), θ = eqToHom p ≫ W ≫ eqToHom q

namespace CastConj

variable {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t}

theorem ext {θ θ' : s' ⟶ t'} (h : CastConj W θ) (h' : CastConj W θ') : θ = θ' := by
  obtain ⟨p, q, rfl⟩ := h; obtain ⟨p', q', rfl⟩ := h'; rfl

theorem refl (W : s ⟶ t) : CastConj W W := ⟨rfl, rfl, by simp⟩

theorem of_eq {θ θ' : s' ⟶ t'} (h : CastConj W θ) (e : θ' = θ) : CastConj W θ' := e ▸ h

theorem comp_left {s'' : X ⟶ Y} {κ : s'' ⟶ s'} {θ : s' ⟶ t'} (hκ : IsCast κ) (h : CastConj W θ) :
    CastConj W (κ ≫ θ) := by
  obtain ⟨r, rfl⟩ := hκ; obtain ⟨p, q, rfl⟩ := h
  exact ⟨r.trans p, q, by rw [← Category.assoc, eqToHom_trans]⟩

theorem comp_right {t'' : X ⟶ Y} {θ : s' ⟶ t'} {κ : t' ⟶ t''} (h : CastConj W θ) (hκ : IsCast κ) :
    CastConj W (θ ≫ κ) := by
  obtain ⟨r, rfl⟩ := hκ; obtain ⟨p, q, rfl⟩ := h
  exact ⟨p, q.trans r, by simp only [Category.assoc, eqToHom_trans]⟩

/-- `θ ≫ κ = θ'` with `κ` a cast: `θ` is conjugate to whatever `θ'` is. -/
theorem of_comp_cast {t'' : X ⟶ Y} {θ : s' ⟶ t'} {κ : t' ⟶ t''} {θ' : s' ⟶ t''} (e : θ ≫ κ = θ') (hκ : IsCast κ)
    (h : CastConj W θ') : CastConj W θ := by
  obtain ⟨r, rfl⟩ := hκ
  refine (h.comp_right (IsCast.eqToHom r.symm)).of_eq ?_
  rw [← e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem of_cast_comp {s'' : X ⟶ Y} {κ : s'' ⟶ s'} {θ : s' ⟶ t'} {θ' : s'' ⟶ t'} (e : κ ≫ θ = θ') (hκ : IsCast κ)
    (h : CastConj W θ') : CastConj W θ := by
  obtain ⟨r, rfl⟩ := hκ
  refine (h.comp_left (IsCast.eqToHom r.symm)).of_eq ?_
  rw [← e, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem trans {s₀ t₀ : X ⟶ Y} {W₀ : s₀ ⟶ t₀} {θ : s' ⟶ t'} (h : CastConj W θ) (h₀ : CastConj W₀ W) : CastConj W₀ θ := by
  obtain ⟨p, q, rfl⟩ := h; obtain ⟨p₀, q₀, rfl⟩ := h₀
  exact ⟨p.trans p₀, q₀.trans q, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- `θ' = eqToHom p ≫ θ ≫ eqToHom q` with `θ` conjugate to `W`: so is `θ'`. -/
theorem congr_eqToHom {s'' t'' : X ⟶ Y} {θ : s' ⟶ t'} {θ' : s'' ⟶ t''} (h : CastConj W θ) {p : s'' = s'} {q : t' = t''}
    (e : θ' = eqToHom p ≫ θ ≫ eqToHom q) : CastConj W θ' := by
  obtain ⟨p₀, q₀, rfl⟩ := h
  exact ⟨p.trans p₀, q₀.trans q, by rw [e]; simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

theorem whiskerLeft {Z : B} (u : Z ⟶ X) {θ : s' ⟶ t'} (h : CastConj W θ) : CastConj (u ◁ W) (u ◁ θ) := by
  obtain ⟨p, q, rfl⟩ := h; subst p; subst q; exact ⟨rfl, rfl, by simp⟩

theorem whiskerRight {Z : B} {θ : s' ⟶ t'} (h : CastConj W θ) (u : Y ⟶ Z) : CastConj (W ▷ u) (θ ▷ u) := by
  obtain ⟨p, q, rfl⟩ := h; subst p; subst q; exact ⟨rfl, rfl, by simp⟩

theorem inv {W : s ≅ t} {e : s' ≅ t'} (h : CastConj W.hom e.hom) : CastConj W.inv e.inv := by
  obtain ⟨p, q, hh⟩ := h; subst p; subst q
  have : e = W := Iso.ext (by simpa using hh)
  subst this; exact refl _

end CastConj

/-- `mapComp` at equal 1-cells, as casts. -/
theorem _root_.CategoryTheory.Pseudofunctor.mapComp_congr_hom {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : Pseudofunctor B C) {P Q R : B} {u u' : P ⟶ Q} {v v' : Q ⟶ R} (hu : u = u') (hv : v = v') :
    (F.mapComp u v).hom = eqToHom (by rw [hu, hv]) ≫ (F.mapComp u' v').hom ≫ eqToHom (by rw [hu, hv]) := by
  subst hu; subst hv; simp

section Pseudofunctor

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict B] [Bicategory.Strict C] (F : Pseudofunctor B C)

/-- The tensorator at `(f ≫ g, h)` is the tensorator at `(g, h)` whiskered by `F.map f`, up to casts, when every tensorator
`(f, −)` is a cast. -/
theorem CastConj.mapComp_comp_left {P₀ P₁ P₂ P₃ : B} (f : P₀ ⟶ P₁) (g : P₁ ⟶ P₂) (h : P₂ ⟶ P₃)
    (hf : ∀ {Q : B} (v : P₁ ⟶ Q), IsCastIso (F.mapComp f v)) :
    CastConj (F.map f ◁ (F.mapComp g h).hom) (F.mapComp (f ≫ g) h).hom := by
  refine CastConj.of_comp_cast (F.mapComp_assoc_left_hom f g h) (IsCast.whiskerRight (hf g) _) ?_
  refine CastConj.comp_left (IsCast.map₂ F (IsCastIso.associator f g h)) ?_
  refine CastConj.comp_left (hf (g ≫ h)) ?_
  exact CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _).inv

/-- The tensorator at `(g, h ≫ k)` is the tensorator at `(g, h)` whiskered by `F.map k`, up to casts, when every tensorator
`(−, k)` is a cast. -/
theorem CastConj.mapComp_comp_right {P₁ P₂ P₃ P₄ : B} (g : P₁ ⟶ P₂) (h : P₂ ⟶ P₃) (k : P₃ ⟶ P₄)
    (hk : ∀ {Q : B} (u : Q ⟶ P₃), IsCastIso (F.mapComp u k)) :
    CastConj ((F.mapComp g h).hom ▷ F.map k) (F.mapComp g (h ≫ k)).hom := by
  refine CastConj.of_comp_cast (F.mapComp_assoc_right_hom g h k) (IsCast.whiskerLeft _ (hk h)) ?_
  refine CastConj.comp_left (IsCast.map₂ F (IsCastIso.associator g h k).inv) ?_
  refine CastConj.comp_left (hk (g ≫ h)) ?_
  exact CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)

theorem CastConj.mapComp_comp_comp {P₀ P₁ P₂ P₃ P₄ : B} (f : P₀ ⟶ P₁) (g : P₁ ⟶ P₂) (h : P₂ ⟶ P₃) (k : P₃ ⟶ P₄)
    (hf : ∀ {Q : B} (v : P₁ ⟶ Q), IsCastIso (F.mapComp f v)) (hk : ∀ {Q : B} (u : Q ⟶ P₃), IsCastIso (F.mapComp u k)) :
    CastConj (F.map f ◁ ((F.mapComp g h).hom ▷ F.map k)) (F.mapComp (f ≫ g) (h ≫ k)).hom :=
  (CastConj.mapComp_comp_left F f g (h ≫ k) hf).trans ((CastConj.mapComp_comp_right F g h k hk).whiskerLeft _)

end Pseudofunctor

end Cattrace

namespace Cattrace.MonoidalBicategory

section AnyMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **T1.** The landed interchanger `blockInterchange f g` is the inverse of Gray.lean's `interchanger f g` (both are the two halves
of the tensorator at `(f, 𝟙), (𝟙, g)` and `(𝟙, g), (f, 𝟙)` with the unitors of the identity 1-cells between them); any monoidal
bicategory. -/
theorem blockInterchange_symm_eq_interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).symm = interchanger f g := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, interchanger, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Category.assoc]
  congr 1
  rw [← Category.assoc]
  congr 1
  show (tensorFun B).map₂ _ ≫ (tensorFun B).map₂ _ = (tensorFun B).map₂ _
  rw [← (tensorFun B).map₂_comp]
  congr 1

end AnyMonoidal

section Quasistrict

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **T2.** `blockUnitMerge f g : (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g) ≅ f ⊗ₘ g` is the cast of `tensorHom_eq_comp` (its tensorator has the
identity in the cubical position, `tensor_mapComp_cubical_snd`; its unitors are casts). -/
theorem isCast_blockUnitMerge {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') : IsCastIso (blockUnitMerge f g) := by
  unfold blockUnitMerge
  exact (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd f (𝟙 X') g)).symm.trans
    (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor f) (IsCastIso.leftUnitor g))

theorem blockUnitMerge_hom_eqToHom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockUnitMerge f g).hom = eqToHom (tensorHom_eq_comp f g).symm :=
  (isCast_blockUnitMerge f g).eq_of _

/-- **T3.** `unitBlockMerge f g : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ f ⊗ₘ g` is `Σ_{f,g}` followed by the cast of T2
(`blockInterchange f g = unitBlockMerge f g ≪≫ (blockUnitMerge f g).symm` by definition). -/
theorem unitBlockMerge_hom_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (unitBlockMerge f g).hom = (blockInterchange f g).hom ≫ eqToHom (tensorHom_eq_comp f g).symm := by
  rw [← blockUnitMerge_hom_eqToHom]
  simp [blockInterchange]

/-- **T4.** `tensorIdCompRight f g h : (g ⊗ₘ 𝟙 X) ≫ (h ⊗ₘ f) ≅ (g ≫ h) ⊗ₘ f` is a cast (the identity in the cubical position). -/
theorem isCast_tensorIdCompRight {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    IsCastIso (tensorIdCompRight f g h) := by
  unfold tensorIdCompRight
  exact (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd g h f)).symm.trans
    (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.leftUnitor f))

/-- **T5.** `compTensorLeftId f g h : (f ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ h) ≅ f ⊗ₘ (g ≫ h)` is a cast. -/
theorem isCast_compTensorLeftId {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    IsCastIso (compTensorLeftId f g h) := by
  unfold compTensorLeftId
  exact (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_fst f g h)).symm.trans
    (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor f) (IsCastIso.refl _))

/-- The 1-cell equations behind T6 and T7. -/
theorem tensorIdCompLeft_src_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ h) = ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (𝟙 X' ⊗ₘ h) := by
  rw [tensorHom_eq_comp f h, Category.assoc]

theorem tensorIdCompLeft_tgt_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ h) = f ⊗ₘ (g ≫ h) := by
  rw [tensorHom_eq_comp f (g ≫ h), id_tensorHom_comp, Category.assoc]

theorem compTensorRightId_src_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (g ⊗ₘ f) ≫ (h ⊗ₘ 𝟙 X') = (g ⊗ₘ 𝟙 X) ≫ ((𝟙 Y' ⊗ₘ f) ≫ (h ⊗ₘ 𝟙 X')) := by
  rw [tensorHom_eq_comp g f, Category.assoc]

theorem compTensorRightId_tgt_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (g ⊗ₘ 𝟙 X) ≫ ((h ⊗ₘ 𝟙 X) ≫ (𝟙 Y'' ⊗ₘ f)) = (g ≫ h) ⊗ₘ f := by
  rw [tensorHom_eq_comp (g ≫ h) f, comp_tensorHom_id, Category.assoc]

/-- The cubical casts as the hypotheses of `CastConj.mapComp_comp_left/right`: every tensorator `((a, U_Y), −)` and every
`(−, (U_X, d))` is a cast (`tensor_mapComp_cubical_snd/fst` at the components of the other 1-cell of `B × B`). -/
theorem isCast_mapComp_tensorHom_id_left {X X' : B} (a : X ⟶ X') (Y : B) {Q : B × B} (v : (X', Y) ⟶ Q) :
    IsCastIso ((tensorFun B).mapComp (a ×ₘ 𝟙 Y) v) :=
  IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd a v.1 v.2)

theorem isCast_mapComp_id_tensorHom_right {Y' Y'' : B} (d : Y' ⟶ Y'') (X'' : B) {Q : B × B} (u : Q ⟶ (X'', Y')) :
    IsCastIso ((tensorFun B).mapComp u (𝟙 X'' ×ₘ d)) :=
  IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_fst u.1 u.2 d)

/-- "First the maps on the left" in `B × B` (a strict bicategory): `(a, b) = (a, U_Y) ⊙ (U_{X'}, b)`. -/
theorem prod_eq_comp_left {X X' Y Y' : B} (a : X ⟶ X') (b : Y ⟶ Y') : a ×ₘ b = (a ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ b) :=
  Prod.hom_ext (Bicategory.Strict.comp_id a).symm (Bicategory.Strict.id_comp b).symm

/-- **T6.** `tensorIdCompLeft f g h : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ h) ≅ f ⊗ₘ (g ≫ h)` is `Σ_{f,g}` whiskered on the right by `𝟙 X' ⊗ₘ h`,
between the casts of the two 1-cell equations above. -/
theorem tensorIdCompLeft_hom_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompLeft f g h).hom =
      eqToHom (tensorIdCompLeft_src_eq f g h) ≫ (blockInterchange f g).hom ▷ (𝟙 X' ⊗ₘ h) ≫
        eqToHom (tensorIdCompLeft_tgt_eq f g h) := by
  have H := CastConj.mapComp_comp_right (tensorFun B) (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y') (𝟙 X' ×ₘ h) (isCast_mapComp_id_tensorHom_right h X')
  have H' : CastConj (whiskerRightIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')) (𝟙 X' ⊗ₘ h)).hom
      ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ h)).hom :=
    H.congr_eqToHom ((tensorFun B).mapComp_congr_hom rfl (prod_eq_comp_left f h))
  have Hi := CastConj.inv H'
  refine CastConj.ext (W := ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).inv ▷ (𝟙 X' ⊗ₘ h)) ?_ ?_
  · exact (Hi.comp_right (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.refl (g ≫ h)))).of_eq rfl
  · refine CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right ?_ (IsCast.eqToHom _))
    refine CastConj.whiskerRight ?_ _
    exact (((CastConj.refl _).comp_right (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.rightUnitor g))).comp_right
      (isCast_blockUnitMerge f g).inv).of_eq rfl

/-- **T7.** `compTensorRightId f g h : (g ⊗ₘ f) ≫ (h ⊗ₘ 𝟙 X') ≅ (g ≫ h) ⊗ₘ f` is `Σ_{h,f}` whiskered on the left by `g ⊗ₘ 𝟙 X`,
between the casts of the two 1-cell equations above. -/
theorem compTensorRightId_hom_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (compTensorRightId f g h).hom =
      eqToHom (compTensorRightId_src_eq f g h) ≫ (g ⊗ₘ 𝟙 X) ◁ (blockInterchange h f).hom ≫
        eqToHom (compTensorRightId_tgt_eq f g h) := by
  have H := CastConj.mapComp_comp_left (tensorFun B) (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f) (h ×ₘ 𝟙 X') (isCast_mapComp_tensorHom_id_left g X)
  have H' : CastConj (whiskerLeftIso (g ⊗ₘ 𝟙 X) ((tensorFun B).mapComp (𝟙 Y' ×ₘ f) (h ×ₘ 𝟙 X'))).hom
      ((tensorFun B).mapComp (g ×ₘ f) (h ×ₘ 𝟙 X')).hom :=
    H.congr_eqToHom ((tensorFun B).mapComp_congr_hom (prod_eq_comp_left g f) rfl)
  have Hi := CastConj.inv H'
  refine CastConj.ext (W := (g ⊗ₘ 𝟙 X) ◁ ((tensorFun B).mapComp (𝟙 Y' ×ₘ f) (h ×ₘ 𝟙 X')).inv) ?_ ?_
  · exact (Hi.comp_right (IsCastIso.tensor_map₂_prod (IsCastIso.refl (g ≫ h)) (IsCastIso.rightUnitor f))).of_eq rfl
  · refine CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right ?_ (IsCast.eqToHom _))
    refine CastConj.whiskerLeft _ ?_
    exact (((CastConj.refl _).comp_right (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor h) (IsCastIso.rightUnitor f))).comp_right
      (isCast_blockUnitMerge h f).inv).of_eq rfl

/-- The 1-cell equations behind T8. -/
theorem tensor_mapComp_src_eq {X X' X'' Y Y' Y'' : B} (a : X ⟶ X') (b : Y ⟶ Y') (c : X' ⟶ X'') (d : Y' ⟶ Y'') :
    (tensorFun B).map ((a ×ₘ b) ≫ (c ×ₘ d)) = (a ⊗ₘ 𝟙 Y) ≫ (((c ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ b)) ≫ (𝟙 X'' ⊗ₘ d)) := by
  show (a ≫ c) ⊗ₘ (b ≫ d) = _
  rw [tensorHom_eq_comp (a ≫ c) (b ≫ d), comp_tensorHom_id, id_tensorHom_comp]
  simp only [Category.assoc]

theorem tensor_mapComp_tgt_eq {X X' X'' Y Y' Y'' : B} (a : X ⟶ X') (b : Y ⟶ Y') (c : X' ⟶ X'') (d : Y' ⟶ Y'') :
    (a ⊗ₘ 𝟙 Y) ≫ (((𝟙 X' ⊗ₘ b) ≫ (c ⊗ₘ 𝟙 Y')) ≫ (𝟙 X'' ⊗ₘ d)) = (a ⊗ₘ b) ≫ (c ⊗ₘ d) := by
  rw [tensorHom_eq_comp a b, tensorHom_eq_comp c d]
  simp only [Category.assoc]

/-- **T8 (master form).** The tensorator at an arbitrary pair, `χ_{(a,b),(c,d)} : (a ⊙ c) ⊗ (b ⊙ d) ≅ (a ⊗ b) ⊙ (c ⊗ d)`, is the
inverse interchanger `Σ_{c,b}⁻¹ : (c ⊗ 𝟙) ⊙ (𝟙 ⊗ b) ⇒ (𝟙 ⊗ b) ⊙ (c ⊗ 𝟙)` whiskered by `a ⊗ 𝟙` on the left and `𝟙 ⊗ d` on the right,
between the casts of the two 1-cell equations above; T3, T6, T7 are its instances. -/
theorem tensor_mapComp_hom_eq {X X' X'' Y Y' Y'' : B} (a : X ⟶ X') (b : Y ⟶ Y') (c : X' ⟶ X'') (d : Y' ⟶ Y'') :
    ((tensorFun B).mapComp (a ×ₘ b) (c ×ₘ d)).hom =
      eqToHom (tensor_mapComp_src_eq a b c d) ≫
        (a ⊗ₘ 𝟙 Y) ◁ ((blockInterchange c b).inv ▷ (𝟙 X'' ⊗ₘ d)) ≫ eqToHom (tensor_mapComp_tgt_eq a b c d) := by
  have H := CastConj.mapComp_comp_comp (tensorFun B) (a ×ₘ 𝟙 Y) (𝟙 X' ×ₘ b) (c ×ₘ 𝟙 Y') (𝟙 X'' ×ₘ d)
    (isCast_mapComp_tensorHom_id_left a Y) (isCast_mapComp_id_tensorHom_right d X'')
  refine CastConj.ext (W := (a ⊗ₘ 𝟙 Y) ◁ (((tensorFun B).mapComp (𝟙 X' ×ₘ b) (c ×ₘ 𝟙 Y')).hom ▷ (𝟙 X'' ⊗ₘ d))) ?_ ?_
  · exact H.congr_eqToHom ((tensorFun B).mapComp_congr_hom (prod_eq_comp_left a b) (prod_eq_comp_left c d))
  · refine CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right ?_ (IsCast.eqToHom _))
    refine CastConj.whiskerLeft _ (CastConj.whiskerRight ?_ _)
    have e : (blockInterchange c b).inv = (blockUnitMerge c b).hom ≫
        (((tensorFun B).map₂Iso (Iso.prod (λ_ c) (ρ_ b))).inv ≫ ((tensorFun B).mapComp (𝟙 X' ×ₘ b) (c ×ₘ 𝟙 Y')).hom) := rfl
    refine CastConj.of_eq ?_ e
    exact CastConj.comp_left (isCast_blockUnitMerge c b)
      (CastConj.comp_left (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor c) (IsCastIso.rightUnitor b)).inv (CastConj.refl _))

end Quasistrict

end Cattrace.MonoidalBicategory
