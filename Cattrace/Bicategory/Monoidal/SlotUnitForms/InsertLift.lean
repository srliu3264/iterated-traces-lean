import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcrossW

/-! # The insertion of a cancelling pair after a letter, against the opening of the letter and under `U_X ⊗ −`

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `SrcAcrossW`, for `tlCancel`). G4's
`nu_insert` moves (the right identity's step 36, `g1eRAStg36A`): the slot program inserts the cancelling pair `s ⊙ t ≅ U`
after the slot letter `K` as `ρ⁻¹ ; K ◁ p` (`p : U ≅ s ⊙ t`), under three layers `U_X ⊗ −` by `tlComp₁₃`; the opened program
inserts it after the last letter `C` of the opening `o : K ≅ E ⊙ C`. This part has

* `open_insert_rest`: the insertion after `K` followed by the opening is the opening followed by the insertion after `C`,
  whiskered by the rest of the word, in the generated form (one interchange, the naturality of `ρ` and `α`);
* `bicatIsoComp_insert_hom`: the generator's `Iso.refl ≪⊗≫ whiskerLeftIso K p ≪⊗≫ Iso.refl` is `ρ⁻¹ ; K ◁ p`;
* `Pseudofunctor.map₂_insert`, `tlComp₁₃_insert_hom`: a pseudofunctor carries the insertion `ρ⁻¹ ; K ◁ e⁻¹` of the inverse of
  a cancellation `e : s ⊙ t ≅ U` to the insertion of the inverse of the carried cancellation; for `U_X ⊗ −` the generator's
  `tlComp₁₃ X (ρ⁻¹ ; K ◁ e⁻¹)` is `ρ⁻¹ ; (U_X ⊗ K) ◁ (tlCancel X e)⁻¹`. Iterable through the layers. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The insertion `ρ⁻¹ ; K ◁ p` of a pair `p : U ≅ s ⊙ t` after the letter `K`, then the opening `o : K ≅ E ⊙ C` of the
letter with the pair behind it, equals the opening followed by the insertion after `C`, whiskered by the rest of the word,
in the generated form (one interchange, the naturality of `ρ` and of `α`). -/
theorem open_insert_rest {P Q R R' S : C} {K : P ⟶ R} {E : P ⟶ Q} {Cm : Q ⟶ R} (o : K ≅ E ≫ Cm) {s : R ⟶ R'}
    {t : R' ⟶ R} (p : 𝟙 R ≅ s ≫ t) (rest : R ⟶ S) :
    ((ρ_ K).inv ≫ K ◁ p.hom) ▷ rest ≫ (α_ K (s ≫ t) rest).hom ≫ K ◁ (α_ s t rest).hom ≫
        o.hom ▷ (s ≫ (t ≫ rest)) ≫ (α_ E Cm (s ≫ (t ≫ rest))).hom =
      o.hom ▷ rest ≫ (α_ E Cm rest).hom ≫
        E ◁ (((ρ_ Cm).inv ≫ Cm ◁ p.hom) ▷ rest ≫ (α_ Cm (s ≫ t) rest).hom ≫ Cm ◁ (α_ s t rest).hom) := by
  calc ((ρ_ K).inv ≫ K ◁ p.hom) ▷ rest ≫ (α_ K (s ≫ t) rest).hom ≫ K ◁ (α_ s t rest).hom ≫
        o.hom ▷ (s ≫ (t ≫ rest)) ≫ (α_ E Cm (s ≫ (t ≫ rest))).hom
      = ((ρ_ K).inv ≫ K ◁ p.hom ≫ o.hom ▷ (s ≫ t)) ▷ rest ≫ (α_ (E ≫ Cm) (s ≫ t) rest).hom ≫
          (E ≫ Cm) ◁ (α_ s t rest).hom ≫ (α_ E Cm (s ≫ (t ≫ rest))).hom := by
        rw [whisker_exchange_assoc, ← associator_naturality_left_assoc]
        simp only [comp_whiskerRight, Category.assoc]
    _ = (o.hom ≫ (ρ_ (E ≫ Cm)).inv ≫ (E ≫ Cm) ◁ p.hom) ▷ rest ≫ (α_ (E ≫ Cm) (s ≫ t) rest).hom ≫
          (E ≫ Cm) ◁ (α_ s t rest).hom ≫ (α_ E Cm (s ≫ (t ≫ rest))).hom := by
        rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc]
    _ = _ := by
        rw [comp_whiskerRight, Category.assoc]
        congr 1
        bicategory

/-- The generator's insertion cell `Iso.refl K ≪⊗≫ whiskerLeftIso K p ≪⊗≫ Iso.refl _ : K ≅ K ⊙ s ⊙ t` is `ρ⁻¹ ; K ◁ p`. -/
theorem bicatIsoComp_insert_hom {P R R' : C} (K : P ⟶ R) {s : R ⟶ R'} {t : R' ⟶ R} (p : 𝟙 R ≅ s ≫ t) :
    (Iso.refl K ≪⊗≫ whiskerLeftIso K p ≪⊗≫ Iso.refl (K ≫ s ≫ t)).hom = (ρ_ K).inv ≫ K ◁ p.hom := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor on the insertion `ρ⁻¹ ; f ◁ e⁻¹` of the inverse of a cancellation `e : s ⊙ t ≅ U`, read with the
composition constraints at the two splits: it is the insertion of the inverse of the carried cancellation
`mapId⁻¹ ; map₂ e⁻¹ ; mapComp` (`map₂_right_unitor`, `map₂_whisker_left`). -/
theorem Pseudofunctor.map₂_insert {a b c : C} (f : a ⟶ b) {s : b ⟶ c} {t : c ⟶ b} (e : s ≫ t ≅ 𝟙 b) :
    F.map₂ ((ρ_ f).inv ≫ f ◁ e.inv) ≫ (F.mapComp f (s ≫ t)).hom ≫ F.map f ◁ (F.mapComp s t).hom =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ ((F.mapId b).inv ≫ F.map₂ e.inv ≫ (F.mapComp s t).hom) := by
  have hρ : F.map₂ (ρ_ f).inv = (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv := by
    rw [← cancel_mono (F.map₂ (ρ_ f).hom), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, F.map₂_right_unitor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  rw [F.map₂_comp, F.map₂_whisker_left, hρ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `tlComp₁₃ X` of the insertion `ρ⁻¹ ; f ◁ e⁻¹` (`e : s ⊙ t ≅ U`) is the insertion `ρ⁻¹ ; (U_X ⊗ f) ◁ (tlCancel X e)⁻¹`
(`Pseudofunctor.map₂_insert` for `U_X ⊗ −`). Stated for any `h` whose cell is the insertion, so that it iterates through the
layers. -/
theorem tlComp₁₃_insert_hom (X : B) {Y Y' Y'' : B} {f : Y ⟶ Y'} {s : Y' ⟶ Y''} {t : Y'' ⟶ Y'} {h : f ≅ f ≫ s ≫ t}
    {e : s ≫ t ≅ 𝟙 Y'} (hh : h.hom = (ρ_ f).inv ≫ f ◁ e.inv) :
    (tlComp₁₃ X h).hom = (ρ_ (𝟙 X ⊗ₘ f)).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tlCancel X e).inv := by
  have key := Pseudofunctor.map₂_insert (tensorLeft X) f e
  have e₁ : ∀ {Z Z' Z'' : B} (g : Z ⟶ Z') (g' : Z' ⟶ Z''),
      ((tensorLeft X).mapComp g g').hom = (tensorLeftComp X g g').inv := fun g g' => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e₁, tensorLeft_map, tensorLeft_map₂, tensorLeft_mapId] at key
  simp only [tlComp₁₃, tensorLeftComp₃, tlCancel, tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, hh]
  exact key

end MonoidalBicategory

end Cattrace
