import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore

/-! # The zsopen core of the side-B slot steps, IV: the lift and the generated shapes

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `FuseCore`). The shape lemmas that reduce
G4's zsopen stage squares (`g1eBStg24B`, …) to the core `zsOpen_core`:

* `open_disjoint_rest`: the opening of a letter commutes with cells on the letters after it (one interchange);
* `Pseudofunctor.map₂_shape_split₂`, `tlComp_lift_split₂`: the split identity "open the letter, pass the two events" =
  "pass the letter, open it behind the crossing" lifted through `U_X ⊗ −` (the pseudofunctor laws; iterable);
* `split₂_rest_of`: the split identity whiskered by the rest of the word, in the generated form
  `slot across ≫ Op_N = Op_{N-1} ≫ sink across ≫ source across`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

noncomputable section

section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The opening `o : K ≅ E ⊙ C` of a letter commutes with cells `θ₁`, `θ₂` on the letters after it (one interchange), in the
generated form with the continuation `ρ`. -/
theorem open_disjoint_rest {P Q R S : C} {K : P ⟶ R} {E : P ⟶ Q} {Cm : Q ⟶ R} (o : K ≅ E ≫ Cm) {X₁ Y₁ Y₂ : R ⟶ S}
    {θ₁ : X₁ ⟶ Y₁} {θ₂ : Y₁ ⟶ Y₂} {Z : P ⟶ S} (ρ : E ≫ (Cm ≫ Y₂) ⟶ Z) :
    o.hom ▷ X₁ ≫ (α_ E Cm X₁).hom ≫ E ◁ (Cm ◁ θ₁) ≫ E ◁ (Cm ◁ θ₂) ≫ ρ =
      K ◁ θ₁ ≫ K ◁ θ₂ ≫ o.hom ▷ Y₂ ≫ (α_ E Cm Y₂).hom ≫ ρ := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    whiskerLeft_comp_assoc]

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor on the split shape: if `o ▷ w'' ≫ squarePaste σ τ = s ≫ w ◁ o'` (open the letter `K` into `E ⊙ C`, pass
the two; or pass `K` and open it behind), the same holds for the images with the composition constraints at the splits
(`map₂_whisker_left/right`, `map₂_associator`). Stated at the hom level in the bracketing of `tlComp₂₂`. -/
theorem Pseudofunctor.map₂_shape_split₂ {P Q R P' Q' R' : C} {K : P ⟶ R} {E : P ⟶ Q} {Cm : Q ⟶ R} {w'' : R ⟶ R'}
    {w' : Q ⟶ Q'} {w : P ⟶ P'} {E' : P' ⟶ Q'} {C' : Q' ⟶ R'} {K' : P' ⟶ R'} (o : K ≅ E ≫ Cm) (σ : E ≫ w' ≅ w ≫ E')
    (τ : Cm ≫ w'' ≅ w' ≫ C') (s : K ≫ w'' ≅ w ≫ K') (o' : K' ≅ E' ≫ C')
    (H : whiskerRightIso o w'' ≪≫ squarePaste σ τ = s ≪≫ whiskerLeftIso w o') :
    (F.map₂ o.hom ≫ (F.mapComp E Cm).hom) ▷ F.map w'' ≫ (α_ _ _ _).hom ≫
        F.map E ◁ ((F.mapComp Cm w'').inv ≫ F.map₂ τ.hom ≫ (F.mapComp w' C').hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp E w').inv ≫ F.map₂ σ.hom ≫ (F.mapComp w E').hom) ▷ F.map C' ≫ (α_ _ _ _).hom =
      (F.mapComp K w'').inv ≫ F.map₂ s.hom ≫ (F.mapComp w K').hom ≫ F.map w ◁ (F.map₂ o'.hom ≫ (F.mapComp E' C').hom) := by
  have h := congrArg (fun e : K ≫ w'' ≅ w ≫ (E' ≫ C') => F.map₂ e.hom) H
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [← cancel_epi (F.mapComp K w'').hom,
    ← cancel_mono (F.map w ◁ (F.mapComp E' C').inv ≫ (F.mapComp w (E' ≫ C')).inv)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  exact h

end Generic

section Lifts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **Lifting the split identity through `U_X ⊗ −`**: the opening lifts to `tlComp₁₂`, the passes to `tlComp₂₂`
(`Pseudofunctor.map₂_shape_split₂` for `U_X ⊗ −`). Iterable. -/
theorem tlComp_lift_split₂ (X : B) {P Q R P' Q' R' : B} {K : P ⟶ R} {E : P ⟶ Q} {Cm : Q ⟶ R} {w'' : R ⟶ R'}
    {w' : Q ⟶ Q'} {w : P ⟶ P'} {E' : P' ⟶ Q'} {C' : Q' ⟶ R'} {K' : P' ⟶ R'} {o : K ≅ E ≫ Cm} {σ : E ≫ w' ≅ w ≫ E'}
    {τ : Cm ≫ w'' ≅ w' ≫ C'} {s : K ≫ w'' ≅ w ≫ K'} {o' : K' ≅ E' ≫ C'}
    (H : whiskerRightIso o w'' ≪≫ squarePaste σ τ = s ≪≫ whiskerLeftIso w o') :
    whiskerRightIso (tlComp₁₂ X o) (𝟙 X ⊗ₘ w'') ≪≫ squarePaste (tlComp₂₂ X σ) (tlComp₂₂ X τ) =
      tlComp₂₂ X s ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ w) (tlComp₁₂ X o') := by
  have h := Pseudofunctor.map₂_shape_split₂ (tensorLeft X) o σ τ s o' H
  have e : ∀ {Y Y' Y'' : B} (f : Y ⟶ Y') (g : Y' ⟶ Y''),
      ((tensorLeft X).mapComp f g).hom = (tensorLeftComp X f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at h
  ext
  simp only [tlComp₁₂, tlComp₂₂, tlWhisk, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  exact h

end Lifts

section Shapes

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The split identity whiskered by the rest of the word, in the generated form
`slot across ≫ Op_N = Op_{N-1} ≫ sink across ≫ source across`. -/
theorem split₂_rest_of {P Q R P' Q' R' Y : C} {K : P ⟶ R} {E : P ⟶ Q} {Cm : Q ⟶ R} {w'' : R ⟶ R'} {w' : Q ⟶ Q'}
    {w : P ⟶ P'} {E' : P' ⟶ Q'} {C' : Q' ⟶ R'} {K' : P' ⟶ R'} {o : K ≅ E ≫ Cm} {σ : E ≫ w' ≅ w ≫ E'}
    {τ : Cm ≫ w'' ≅ w' ≫ C'} {s : K ≫ w'' ≅ w ≫ K'} {o' : K' ≅ E' ≫ C'}
    (H : whiskerRightIso o w'' ≪≫ squarePaste σ τ = s ≪≫ whiskerLeftIso w o') (rest : R' ⟶ Y) :
    (α_ K w'' rest).inv ≫ s.hom ▷ rest ≫ (α_ w K' rest).hom ≫ w ◁ (o'.hom ▷ rest ≫ (α_ E' C' rest).hom) =
      o.hom ▷ (w'' ≫ rest) ≫ (α_ E Cm (w'' ≫ rest)).hom ≫
        E ◁ ((α_ Cm w'' rest).inv ≫ τ.hom ▷ rest ≫ (α_ w' C' rest).hom) ≫ (α_ E w' (C' ≫ rest)).inv ≫
        σ.hom ▷ (C' ≫ rest) ≫ (α_ w E' (C' ≫ rest)).hom := by
  have h := congrArg Iso.hom H
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom] at h
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (s.hom ≫ w ◁ o'.hom) ▷ rest ≫ (α_ _ _ _).hom ≫ w ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  rw [← h]
  bicategory

end Shapes

end

end Cattrace
