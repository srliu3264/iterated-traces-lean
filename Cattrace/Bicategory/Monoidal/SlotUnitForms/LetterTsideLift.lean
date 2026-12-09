import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenLift

/-! # Step 28 (G4's side-B stage `g1eBStg28`), M5: the T side of one letter lifted through `U_W ⊗ −`

FROZEN statement file (G3 worker a3502c, 2026-10-26). The taker replaces only the `sorry`; helpers go in a section above,
names prefixed `m5_`. Nothing here may be renamed or restated. The shape is the T side of the enclosed slide of a letter
`L ⊙ F` (bare, under the content strand `W = A*`): the letter `K' = L_Y ⊗ U_T` in front of the T-side cell `τ` of the sink
`F` (`U_x ⊗ e'_r`-cancel and enclosed block), the pass `pass` of `K'` across `a₃ = a ⊙ (U_x ⊗ e'_r)`, the carry `cr` back
past the E6 block `G`, the unnest `u` and the unfuse `o`. Lifted through `U_W ⊗ −` exactly as `tlComp_lift_split₂` lifts
the split identity (`Pseudofunctor.map₂_shape_split₂` for `tensorLeft W`: `map₂_whisker_left`, `map₂_whisker_right`,
`map₂_associator`, `tensorLeft_mapComp_eq`): the left side is `U_W ⊗ (the bare composite)` between the tensorators
`tensorLeftComp W K' X` and `(tensorLeftComp₃ W a₃ G Kf)⁻¹`; the right side is the same composite in the images
`tlComp₂₂ W pass`, `(tlComp₂₂ W cr)⁻¹`, `(tlWhisk W u)⁻¹`, `(tlComp₁₂ W o)⁻¹` and `U_W ⊗ K'` in front of
`tlWhisk W τ ≪≫ (tensorLeftComp₃ W a₃ G S)⁻¹`. Pure pseudofunctor coherence: no `whisker_exchange`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section M5

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A cell `θ` on the last letter, applied before a pass `η` of the first two letters, moves behind the pass (the
interchange law with the associators). -/
theorem m5_exchange_bridge {A B₁ C₁ : D} {k : A ⟶ A} {a : A ⟶ B₁} {n : B₁ ⟶ B₁} {x x' : B₁ ⟶ C₁} {y y' : A ⟶ C₁}
    {z : B₁ ⟶ C₁} (ψ₁ : y ⟶ y') (ψ₂ : y' ⟶ a ≫ x) (θ : x ⟶ x') (η : k ≫ a ⟶ a ≫ n) (Q : n ≫ x' ⟶ z) :
    k ◁ (ψ₁ ≫ ψ₂ ≫ a ◁ θ) ≫ (α_ k a x').inv ≫ η ▷ x' ≫ (α_ a n x').hom ≫ a ◁ Q =
      k ◁ (ψ₁ ≫ ψ₂) ≫ (α_ k a x).inv ≫ η ▷ x ≫ (α_ a n x).hom ≫ a ◁ (n ◁ θ ≫ Q) := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

/-- Two whiskerings of an isomorphism and its inverse cancel. -/
theorem m5_whiskerLeft_whiskerLeft_inv_hom_assoc {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) {h₁ h₂ : c ⟶ d}
    (η : h₁ ≅ h₂) {k : a ⟶ d} (φ : f ≫ g ≫ h₂ ⟶ k) :
    f ◁ g ◁ η.inv ≫ f ◁ g ◁ η.hom ≫ φ = φ := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id,
    Category.id_comp]

/-- A pseudofunctor on the T-side shape: `F` applied to the bare composite `K' ◁ τ ; pass ▷ (G ⊙ S) ; a₃ ◁ (cr⁻¹ ▷ S) ;
a₃ ◁ G ◁ (u⁻¹ ▷ S ; o⁻¹)` between the composition constraints is the composite of the images with the constraints at the
splits (`map₂_whisker_left/right`, `map₂_associator`; one interchange moves the split of `G ⊙ S` before the pass). Stated at
the hom level in the bracketing of `tlComp₁₂`/`tlComp₂₂`/`tensorLeftComp₃` (the model: `Pseudofunctor.map₂_shape_split₂`). -/
theorem m5_Pseudofunctor.map₂_shape_Tside {A₀ A₁ A₂ A₃ : C} {a₃ : A₀ ⟶ A₁} {G : A₁ ⟶ A₂} {S Kf : A₂ ⟶ A₃}
    {Zs Kn : A₂ ⟶ A₂} {Kn' : A₁ ⟶ A₁} {K' : A₀ ⟶ A₀} {X : A₀ ⟶ A₃}
    (τ : X ≅ a₃ ≫ (G ≫ S)) (pass : K' ≫ a₃ ≅ a₃ ≫ Kn') (cr : G ≫ Kn ≅ Kn' ≫ G) (u : Zs ≅ Kn) (o : Kf ≅ Zs ≫ S) :
    (F.mapComp K' X).inv ≫
        F.map₂ (K' ◁ τ.hom ≫ (α_ _ _ _).inv ≫ pass.hom ▷ (G ≫ S) ≫ (α_ _ _ _).hom ≫
          a₃ ◁ ((α_ _ _ _).inv ≫ cr.inv ▷ S ≫ (α_ _ _ _).hom ≫ G ◁ (u.inv ▷ S ≫ o.inv))) ≫
        (F.mapComp a₃ (G ≫ Kf)).hom ≫ F.map a₃ ◁ (F.mapComp G Kf).hom =
      F.map K' ◁ (F.map₂ τ.hom ≫ (F.mapComp a₃ (G ≫ S)).hom ≫ F.map a₃ ◁ (F.mapComp G S).hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp K' a₃).inv ≫ F.map₂ pass.hom ≫ (F.mapComp a₃ Kn').hom) ▷ (F.map G ≫ F.map S) ≫ (α_ _ _ _).hom ≫
        F.map a₃ ◁ ((α_ _ _ _).inv ≫ ((F.mapComp Kn' G).inv ≫ F.map₂ cr.inv ≫ (F.mapComp G Kn).hom) ▷ F.map S ≫
          (α_ _ _ _).hom ≫ F.map G ◁ (F.map₂ u.inv ▷ F.map S ≫ (F.mapComp Zs S).inv ≫ F.map₂ o.inv)) := by
  rw [m5_exchange_bridge]
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom, Category.comp_id,
    m5_whiskerLeft_whiskerLeft_inv_hom_assoc]

end M5

/-- **The T side of one letter lifted through `U_W ⊗ −`**: `U_W ⊗ −` of the bare composite `K' ◁ τ`, `pass ▷ (G ⊙ S)`,
`a₃ ◁ (cr⁻¹ ▷ S)`, `a₃ ◁ G ◁ (u⁻¹ ▷ S ≪≫ o⁻¹)`, between the tensorators `tensorLeftComp W K' X` and
`(tensorLeftComp₃ W a₃ G Kf)⁻¹`, is the composite of the images: `U_W ⊗ K'` in front of `tlWhisk W τ` and
`(tensorLeftComp₃ W a₃ G S)⁻¹`, then `tlComp₂₂ W pass`, `(tlComp₂₂ W cr)⁻¹`, `(tlWhisk W u)⁻¹`, `(tlComp₁₂ W o)⁻¹`. -/
theorem tlComp_lift_Tside (W : B) {A₀ A₁ A₂ A₃ : B} {a₃ : A₀ ⟶ A₁} {G : A₁ ⟶ A₂} {S Kf : A₂ ⟶ A₃} {Zs Kn : A₂ ⟶ A₂}
    {Kn' : A₁ ⟶ A₁} {K' : A₀ ⟶ A₀} {X : A₀ ⟶ A₃}
    (τ : X ≅ a₃ ≫ (G ≫ S)) (pass : K' ≫ a₃ ≅ a₃ ≫ Kn') (cr : G ≫ Kn ≅ Kn' ≫ G) (u : Zs ≅ Kn) (o : Kf ≅ Zs ≫ S) :
    tensorLeftComp W K' X ≪≫
        tlWhisk W (whiskerLeftIso K' τ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pass (G ≫ S) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso a₃ ((α_ _ _ _).symm ≪≫ whiskerRightIso cr.symm S ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso G (whiskerRightIso u.symm S ≪≫ o.symm))) ≪≫
        (tensorLeftComp₃ W a₃ G Kf).symm =
      whiskerLeftIso (𝟙 W ⊗ₘ K') (tlWhisk W τ ≪≫ (tensorLeftComp₃ W a₃ G S).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₂ W pass) ((𝟙 W ⊗ₘ G) ≫ (𝟙 W ⊗ₘ S)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ a₃) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ W cr).symm (𝟙 W ⊗ₘ S) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (𝟙 W ⊗ₘ G) (whiskerRightIso (tlWhisk W u).symm (𝟙 W ⊗ₘ S) ≪≫ (tlComp₁₂ W o).symm)) := by
  have h := m5_Pseudofunctor.map₂_shape_Tside (tensorLeft W) τ pass cr u o
  have e : ∀ {Y Y' Y'' : B} (f : Y ⟶ Y') (g : Y' ⟶ Y''),
      ((tensorLeft W).mapComp f g).hom = (tensorLeftComp W f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at h
  ext
  simp only [tlComp₁₂, tlComp₂₂, tlWhisk, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  exact h

end

end Cattrace
