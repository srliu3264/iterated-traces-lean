import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6f₃FBv: two round trips of the variations, for brick FB

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; DESIGN57.md §7.5.D''' brick FB, sub-bricks FB-0 and FB-C).
Generic, in a bicategory.

* `varSrcLast_varSrcFirst_inv_counit` (FB-0): the inverse of `varSrcLast η (varSrcFirst ε θ)` followed by the re-insertion of the counit `ε`
  is `e' ◁ varTgtLast η θ⁻¹` — the counit of the inner variation cancels against the re-inserted one (CS's hint: `pentVar₃`'s
  `whiskerRightEquivCounit (assocCounit S R S') R'` against KillL's cell (1)).
* `unit_hom_eq_varSrcLast_whiskerRight` (FB-A): the twin on the other side — `θ : F ≫ e ≅ G` followed by the re-insertion of the unit `η`
  is `(the mate of θ along the counit) ▷ e` (B1's head cell against KillL's re-created `(a_{R,S',S} ⊗ R') ⊙ (a•_{R,S',S} ⊗ R')`).
* `counit_inv_eq_whiskerLeft_varSrcFirst` (FB-C): a cell `θ : g' ≫ F ≅ 𝟙` followed by the re-insertion of the counit `ε` is `g' ◁ (the mate of θ
  along the unit)` — the frame letter `g'` stays untouched (B1's tail cell against slide_Z's re-created `S ⊗ a•_{R',R,S'}`).
-/

universe w v u
open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- **(FB-0)** `(varSrcLast η (varSrcFirst ε θ))⁻¹ ; λ⁻¹ ; ε⁻¹ ▷ F' = α ; e' ◁ (varTgtLast η (θ⁻¹ ; α⁻¹)) ; α⁻¹`. -/
theorem varSrcLast_varSrcFirst_inv_counit {X Y P Q : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y)
    {g : P ⟶ Q} {g' : Q ⟶ P} (η : 𝟙 P ≅ g ≫ g') {F' : Y ⟶ P} {G : X ⟶ Q} (θ : e ≫ F' ≫ g ≅ G) :
    (varSrcLast η (varSrcFirst ε θ)).inv ≫ (λ_ F').inv ≫ ε.inv ▷ F' =
      (α_ e' G g').hom ≫ e' ◁ (varTgtLast η (θ.symm ≪≫ (α_ e F' g).symm)).hom ≫ (α_ e' e F').inv := by
  simp only [varSrcLast, varSrcFirst, varTgtLast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 ((e' ≫ G) ≫ g') ⊗≫ (e' ◁ θ.inv) ▷ g' ⊗≫
        (ε.hom ▷ ((F' ≫ g) ≫ g') ≫ 𝟙 Y ◁ ((α_ F' g g').hom ≫ F' ◁ η.inv ≫ (ρ_ F').hom)) ⊗≫
        ε.inv ▷ F' ⊗≫ 𝟙 ((e' ≫ e) ≫ F') := by
        bicategory
    _ = 𝟙 ((e' ≫ G) ≫ g') ⊗≫ (e' ◁ θ.inv) ▷ g' ⊗≫
        ((e' ≫ e) ◁ ((α_ F' g g').hom ≫ F' ◁ η.inv ≫ (ρ_ F').hom) ≫ ε.hom ▷ F') ⊗≫
        ε.inv ▷ F' ⊗≫ 𝟙 ((e' ≫ e) ≫ F') := by
        rw [← whisker_exchange]
    _ = 𝟙 ((e' ≫ G) ≫ g') ⊗≫ (e' ◁ θ.inv) ▷ g' ⊗≫
        (e' ≫ e) ◁ ((α_ F' g g').hom ≫ F' ◁ η.inv ≫ (ρ_ F').hom) ⊗≫
        (ε.hom ▷ F' ≫ ε.inv ▷ F') ⊗≫ 𝟙 ((e' ≫ e) ≫ F') := by
        bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight]
        bicategory

/-- **(FB-C)** For an adjoint equivalence `(g, g', η, ε)` (left triangle `tri`) and `θ : g' ≫ F ≅ 𝟙`:
`θ ; ε⁻¹ = g' ◁ (varSrcFirst η⁻¹ θ ; ρ)` — the letter `g'` is untouched. -/
theorem counit_inv_eq_whiskerLeft_varSrcFirst {X Y : C} {g : X ⟶ Y} {g' : Y ⟶ X} (η : 𝟙 X ≅ g ≫ g') (ε : g' ≫ g ≅ 𝟙 Y)
    (tri : η.hom ▷ g ≫ (α_ g g' g).hom ≫ g ◁ ε.hom = (λ_ g).hom ≫ (ρ_ g).inv) {F : X ⟶ Y} (θ : g' ≫ F ≅ 𝟙 Y) :
    θ.hom ≫ ε.inv = g' ◁ (varSrcFirst η.symm θ ≪≫ ρ_ g).hom := by
  have hη : g' ◁ η.hom = (ρ_ g').hom ≫ (λ_ g').inv ≫ ε.inv ▷ g' ≫ (α_ g' g g').hom := by
    have h := right_triangle_of_left η ε tri
    calc g' ◁ η.hom = (g' ◁ η.hom ≫ (α_ g' g g').inv ≫ ε.hom ▷ g') ≫ ε.inv ▷ g' ≫ (α_ g' g g').hom := by
          simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by rw [h]; simp only [Category.assoc]
  simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc θ.hom ≫ ε.inv = 𝟙 (g' ≫ F) ⊗≫ (ε.inv ▷ (g' ≫ F) ≫ (g' ≫ g) ◁ θ.hom) ⊗≫ 𝟙 (g' ≫ g) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 (g' ≫ F) ⊗≫ ((ρ_ g').hom ≫ (λ_ g').inv ≫ ε.inv ▷ g' ≫ (α_ g' g g').hom) ▷ F ⊗≫ g' ◁ (g ◁ θ.hom) ⊗≫ 𝟙 (g' ≫ g) := by
        bicategory
    _ = _ := by
        rw [← hη]
        bicategory

/-- **(FB-A)** For an adjoint equivalence `(e', e, η : 𝟙 ≅ e' ≫ e, ε : e ≫ e' ≅ 𝟙)` (left triangle `tri` on `e'`) and `θ : F ≫ e ≅ G`:
`θ ; ρ⁻¹ ; G ◁ η = (varSrcLast ε⁻¹ θ) ▷ e ; α` — the letter `e` is untouched (B1's head cell followed by KillL's re-created
`(a_{R,S',S} ⊗ R') ⊙ (a•_{R,S',S} ⊗ R')` is the frame cell `Front ≅ a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')` whiskered by the letter). -/
theorem unit_hom_eq_varSrcLast_whiskerRight {X Y W : C} {e : Y ⟶ X} {e' : X ⟶ Y} (η : 𝟙 X ≅ e' ≫ e) (ε : e ≫ e' ≅ 𝟙 Y)
    (tri : η.hom ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ ε.hom = (λ_ e').hom ≫ (ρ_ e').inv) {F : W ⟶ Y} {G : W ⟶ X}
    (θ : F ≫ e ≅ G) :
    θ.hom ≫ (ρ_ G).inv ≫ G ◁ η.hom = (varSrcLast ε.symm θ).hom ▷ e ≫ (α_ G e' e).hom := by
  have hη : e ◁ η.hom = (ρ_ e).hom ≫ (λ_ e).inv ≫ ε.inv ▷ e ≫ (α_ e e' e).hom := by
    have h := right_triangle_of_left η ε tri
    calc e ◁ η.hom = (e ◁ η.hom ≫ (α_ e e' e).inv ≫ ε.hom ▷ e) ≫ ε.inv ▷ e ≫ (α_ e e' e).hom := by
          simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by rw [h]; simp only [Category.assoc]
  calc θ.hom ≫ (ρ_ G).inv ≫ G ◁ η.hom = 𝟙 (F ≫ e) ⊗≫ ((F ≫ e) ◁ η.hom ≫ θ.hom ▷ (e' ≫ e)) ⊗≫ 𝟙 (G ≫ e' ≫ e) := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 (F ≫ e) ⊗≫ F ◁ (e ◁ η.hom) ⊗≫ θ.hom ▷ (e' ≫ e) ⊗≫ 𝟙 (G ≫ e' ≫ e) := by
        bicategory
    _ = 𝟙 (F ≫ e) ⊗≫ F ◁ ((ρ_ e).hom ≫ (λ_ e).inv ≫ ε.inv ▷ e ≫ (α_ e e' e).hom) ⊗≫ θ.hom ▷ (e' ≫ e) ⊗≫
          𝟙 (G ≫ e' ≫ e) := by
        rw [hη]
    _ = _ := by
        simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- `varTgtLast η θ` followed by the re-insertion of its unit `η` is `θ ▷ e' ; α` (the `η⁻¹ ; η` pair cancels) — the cancellation of
`pentVar₃`'s unit `whiskerLeftEquivUnit S (assocUnit R S' R')` against slide_Z's. -/
theorem varTgtLast_unit_cancel {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F : W ⟶ Y} {G' : W ⟶ X}
    (θ : F ≅ G' ≫ e) :
    (varTgtLast η θ).hom ≫ (ρ_ G').inv ≫ G' ◁ η.hom = θ.hom ▷ e' ≫ (α_ G' e e').hom := by
  simp only [varTgtLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

end Cattrace.BraidedMonoidalBicategory
