import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right tetrahedron T2 of (Σ), region B2: the two units of the normal form under `U_{Ez} ⊗ −` (generic part)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/TwoUnitsSlot` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

The normal form ends with the cell `g ⊗ U_Y = a_{X',Bx,Y} ⊙ φ ⊙ a•_{Ex,Y',Y}` (two units of `a`) under `U_{Ez} ⊗ −` and the inverse tensorator
`tensorLeftComp₃`. On the left side the same two units arrive as units of the whiskered equivalences (`whiskerLeftEquivUnit`), with the
tensorator `tensorLeftComp₃` of `rebracketPostB` merging the middle letters. For a pseudofunctor `F`:

* `iso_conj_whiskerLeft` (plain bicategory): a cell behind `u` conjugated by an iso `m : u ≅ v` is the cell behind `v` (one interchange);
* `pseudofunctor_two_units`: the image of `η₁ ▷ k ; (g₁ ≫ g₁' ≫ k) ◁ η₂` split by the constraints of `F` is the image of `η₁` (between the
  unit and composition constraints of `F`) in front of `F k`, then the image of `η₂` behind it, and the constraints merging the middle letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]

/-- A cell `Z : 𝟙 ⟶ p ≫ q` behind `u`, conjugated by an iso `m : u ≅ v`, is `Z` behind `v`. -/
theorem iso_conj_whiskerLeft {a b c : D} {u v : a ⟶ b} (m : u ≅ v) {p : b ⟶ c} {q : c ⟶ b} (Z : 𝟙 b ⟶ p ≫ q) :
    m.inv ≫ (ρ_ u).inv ≫ u ◁ Z ≫ (α_ u p q).inv ≫ (m.hom ▷ p) ▷ q = (ρ_ v).inv ≫ v ◁ Z ≫ (α_ v p q).inv := by
  calc _ = 𝟙 _ ⊗≫ (m.inv ▷ 𝟙 _ ≫ u ◁ Z) ⊗≫ m.hom ▷ (p ≫ q) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (v ◁ Z ≫ m.inv ▷ (p ≫ q)) ⊗≫ m.hom ▷ (p ≫ q) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ v ◁ Z ⊗≫ (m.inv ≫ m.hom) ▷ (p ≫ q) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

/-- The image under a pseudofunctor `F` of the cell `k ⟶ g₁ ≫ (g₁' ≫ k ≫ g₃') ≫ g₃` built from two units `η₁ : 𝟙 ≅ g₁ ≫ g₁'` (in front of
`k`) and `η₂ : 𝟙 ≅ g₃' ≫ g₃` (behind), followed by the constraints of `F` splitting the three letters. -/
theorem pseudofunctor_two_units (F : Pseudofunctor C D) {P Q R S : C} {g₁ : P ⟶ Q} {g₁' : Q ⟶ P} {k : P ⟶ R} {g₃' : R ⟶ S}
    {g₃ : S ⟶ R} (η₁ : 𝟙 P ≅ g₁ ≫ g₁') (η₂ : 𝟙 R ≅ g₃' ≫ g₃) :
    F.map₂ ((λ_ k).inv ≫ η₁.hom ▷ k ≫ (α_ g₁ g₁' k).hom ≫
          g₁ ◁ ((ρ_ (g₁' ≫ k)).inv ≫ (g₁' ≫ k) ◁ η₂.hom ≫ (α_ (g₁' ≫ k) g₃' g₃).inv ≫ (α_ g₁' k g₃').hom ▷ g₃)) ≫
        (F.mapComp g₁ ((g₁' ≫ k ≫ g₃') ≫ g₃)).hom ≫ F.map g₁ ◁ (F.mapComp (g₁' ≫ k ≫ g₃') g₃).hom =
      (λ_ (F.map k)).inv ≫ ((F.mapId P).inv ≫ F.map₂ η₁.hom ≫ (F.mapComp g₁ g₁').hom) ▷ F.map k ≫ (α_ _ _ _).hom ≫
        F.map g₁ ◁ ((ρ_ _).inv ≫ (F.map g₁' ≫ F.map k) ◁ ((F.mapId R).inv ≫ F.map₂ η₂.hom ≫ (F.mapComp g₃' g₃).hom) ≫
          (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ F.map g₁' ◁ (F.mapComp k g₃').inv ≫ (F.mapComp g₁' (k ≫ g₃')).inv) ▷ F.map g₃) := by
  have hL : F.map₂ (λ_ k).inv ≫ (F.mapComp (𝟙 P) k).hom = (λ_ (F.map k)).inv ≫ (F.mapId P).inv ▷ F.map k := by
    rw [F.whiskerRight_mapId_inv k, Iso.inv_hom_id_assoc]
  have hR : F.map₂ (ρ_ (g₁' ≫ k)).inv ≫ (F.mapComp (g₁' ≫ k) (𝟙 R)).hom =
      (ρ_ (F.map (g₁' ≫ k))).inv ≫ F.map (g₁' ≫ k) ◁ (F.mapId R).inv := by
    rw [F.whiskerLeft_mapId_inv (g₁' ≫ k), Iso.inv_hom_id_assoc]
  have h5 := F.mapComp_assoc_right_hom (g₁' ≫ k) g₃' g₃
  have h5' : F.map₂ (α_ (g₁' ≫ k) g₃' g₃).inv ≫ (F.mapComp ((g₁' ≫ k) ≫ g₃') g₃).hom ≫
        (F.mapComp (g₁' ≫ k) g₃').hom ▷ F.map g₃ =
      (F.mapComp (g₁' ≫ k) (g₃' ≫ g₃)).hom ≫ F.map (g₁' ≫ k) ◁ (F.mapComp g₃' g₃).hom ≫ (α_ _ _ _).inv := by
    rw [reassoc_of% h5, Iso.hom_inv_id, Category.comp_id]
  have hc := iso_conj_whiskerLeft (F.mapComp g₁' k)
    ((F.mapId R).inv ≫ F.map₂ η₂.hom ≫ (F.mapComp g₃' g₃).hom)
  simp only [Bicategory.whiskerLeft_comp, Category.assoc] at hc
  have hΩ : (F.mapComp g₁' k).inv ≫
        F.map₂ ((ρ_ (g₁' ≫ k)).inv ≫ (g₁' ≫ k) ◁ η₂.hom ≫ (α_ (g₁' ≫ k) g₃' g₃).inv ≫ (α_ g₁' k g₃').hom ▷ g₃) ≫
        (F.mapComp (g₁' ≫ k ≫ g₃') g₃).hom =
      (ρ_ _).inv ≫ (F.map g₁' ≫ F.map k) ◁ (F.mapId R).inv ≫ (F.map g₁' ≫ F.map k) ◁ F.map₂ η₂.hom ≫
        (F.map g₁' ≫ F.map k) ◁ (F.mapComp g₃' g₃).hom ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ F.map g₃ ≫
        (F.map g₁' ◁ (F.mapComp k g₃').inv) ▷ F.map g₃ ≫ (F.mapComp g₁' (k ≫ g₃')).inv ▷ F.map g₃ := by
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_associator, Category.assoc, comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hR, reassoc_of% h5', Iso.inv_hom_id_assoc, reassoc_of% hc]
  have hΩ' := congrArg (fun t => F.map g₁ ◁ t) hΩ
  simp only [Bicategory.whiskerLeft_comp] at hΩ'
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hL, hΩ']

end Generic

end Cattrace.MonoidalBicategory
