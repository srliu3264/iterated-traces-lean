import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandErase
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceMoves

/-! # The paste law of `− ⊗ k` and `f ⊗ −` on a pasted square

`whiskerNatRight (squarePaste σ τ) k` is the paste of `whiskerNatRight σ k` and `whiskerNatRight τ (𝟙 _)`, conjugated by the
tensorators `Word.eraseTensR`; symmetrically `whiskerNatLeft f (squarePaste σ τ)` with `Word.eraseTensL`. Both are
`Pseudofunctor.mapComp_conj_squarePaste` for `tensorFun B`, after splitting the unit square `idNat k` of the fixed factor into
the paste of `idNat k` and `idNat (𝟙 _)` (`squarePaste_unit`).

Also the unit-whisker of a square with upper edge `ρ_`: `whiskerNatRight (ρ_ x ≪≫ φ) (𝟙 T)` and `whiskerNatLeft (𝟙 T) (ρ_ x ≪≫ φ)`
are the unit constraint of `⊗`, `ρ_`, then `trComp₁₂ φ T` resp. `tlComp₁₂ T φ` (pseudofunctor unit axiom `mapComp_id_right`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

omit [BraidedMonoidalBicategoryHexStruct B] in
/-- `postNat` of a square conjugated on its upper and lower edges. -/
theorem postNat_conj_edges {C : Type*} [Bicategory C] (F : C ⥤ᵖ B) {X X' Y Y' : C} {a a₀ : X ⟶ X'} {w' : X' ⟶ Y'}
    {w : X ⟶ Y} {a' a₀' : Y ⟶ Y'} (e : a₀ ≅ a) (ξ : a ≫ w' ≅ w ≫ a') (e' : a' ≅ a₀') :
    postNat F (whiskerRightIso e w' ≪≫ ξ ≪≫ whiskerLeftIso w e') =
      whiskerRightIso (F.map₂Iso e) (F.map w') ≪≫ postNat F ξ ≪≫ whiskerLeftIso (F.map w) (F.map₂Iso e') := by
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [BraidedMonoidalBicategoryHexStruct B] in
/-- The unit square of `k`, in `B × B` next to a pasted square, is the paste of the two unit squares `idNat k`, `idNat (𝟙 _)`
(conjugated by `ρ_ k`). -/
theorem prod_squarePaste_idNat {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') {D D' : B} (k : D ⟶ D') :
    (Iso.prod (squarePaste σ τ) (idNat k) : ((a ≫ b) ×ₘ k) ≫ (w'' ×ₘ 𝟙 D') ≅ (w ×ₘ 𝟙 D) ≫ ((a' ≫ b') ×ₘ k)) =
      whiskerRightIso (Iso.prod (Iso.refl (a ≫ b)) (ρ_ k).symm : (a ≫ b) ×ₘ k ≅ (a ×ₘ k) ≫ (b ×ₘ 𝟙 D')) (w'' ×ₘ 𝟙 D') ≪≫
        squarePaste (Iso.prod σ (idNat k) : (a ×ₘ k) ≫ (w' ×ₘ 𝟙 D') ≅ (w ×ₘ 𝟙 D) ≫ (a' ×ₘ k))
          (Iso.prod τ (idNat (𝟙 D')) : (b ×ₘ 𝟙 D') ≫ (w'' ×ₘ 𝟙 D') ≅ (w' ×ₘ 𝟙 D') ≫ (b' ×ₘ 𝟙 D')) ≪≫
        whiskerLeftIso (w ×ₘ 𝟙 D) (Iso.prod (Iso.refl (a' ≫ b')) (ρ_ k) : (a' ×ₘ k) ≫ (b' ×ₘ 𝟙 D') ≅ (a' ≫ b') ×ₘ k) := by
  have h := squarePaste_unit (ρ_ k).symm
  rw [Iso.symm_symm_eq] at h
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
  ext
  · show (squarePaste σ τ).hom = (Iso.refl (a ≫ b)).hom ▷ w'' ≫ (squarePaste σ τ).hom ≫ w ◁ (Iso.refl (a' ≫ b')).hom
    simp
  · show (idNat k).hom = (ρ_ k).inv ▷ 𝟙 D' ≫ (squarePaste (idNat k) (idNat (𝟙 D'))).hom ≫ 𝟙 D ◁ (ρ_ k).hom
    exact h'.symm

/-- **The paste law of `− ⊗ k`**: `whiskerNatRight` of a pasted square is the paste of the whiskered squares, the fixed factor
`k` running through the first one and `𝟙` through the second, conjugated by the tensorators `Word.eraseTensR`. -/
theorem whiskerNatRight_squarePaste_eraseTensR {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b')
    {D D' : B} (k : D ⟶ D') :
    whiskerNatRight (squarePaste σ τ) k =
      whiskerRightIso (Word.eraseTensR a b k) (w'' ⊗ₘ 𝟙 D') ≪≫
        squarePaste (whiskerNatRight σ k) (whiskerNatRight τ (𝟙 D')) ≪≫
        whiskerLeftIso (w ⊗ₘ 𝟙 D) (Word.eraseTensR a' b' k).symm := by
  have key := Pseudofunctor.mapComp_conj_squarePaste (tensorFun B)
    (Iso.prod σ (idNat k) : (a ×ₘ k) ≫ (w' ×ₘ 𝟙 D') ≅ (w ×ₘ 𝟙 D) ≫ (a' ×ₘ k))
    (Iso.prod τ (idNat (𝟙 D')) : (b ×ₘ 𝟙 D') ≫ (w'' ×ₘ 𝟙 D') ≅ (w' ×ₘ 𝟙 D') ≫ (b' ×ₘ 𝟙 D'))
  rw [whiskerNatRight_eq_postNat]
  change postNat (tensorFun B) (Iso.prod (squarePaste σ τ) (idNat k) :
    ((a ≫ b) ×ₘ k) ≫ (w'' ×ₘ 𝟙 D') ≅ (w ×ₘ 𝟙 D) ≫ ((a' ≫ b') ×ₘ k)) = _
  rw [prod_squarePaste_idNat, postNat_conj_edges, postNat, key]
  simp only [whiskerNatRight_eq_postNat, postNat, Word.eraseTensR, Iso.trans_assoc, idNat]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]

omit [BraidedMonoidalBicategoryHexStruct B] in
/-- The unit square of `f`, in `B × B` before a pasted square, is the paste of the two unit squares `idNat f`, `idNat (𝟙 _)`
(conjugated by `ρ_ f`). -/
theorem prod_idNat_squarePaste {A A' : B} (f : A ⟶ A') {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    (Iso.prod (idNat f) (squarePaste σ τ) : (f ×ₘ (a ≫ b)) ≫ (𝟙 A' ×ₘ w'') ≅ (𝟙 A ×ₘ w) ≫ (f ×ₘ (a' ≫ b'))) =
      whiskerRightIso (Iso.prod (ρ_ f).symm (Iso.refl (a ≫ b)) : f ×ₘ (a ≫ b) ≅ (f ×ₘ a) ≫ (𝟙 A' ×ₘ b)) (𝟙 A' ×ₘ w'') ≪≫
        squarePaste (Iso.prod (idNat f) σ : (f ×ₘ a) ≫ (𝟙 A' ×ₘ w') ≅ (𝟙 A ×ₘ w) ≫ (f ×ₘ a'))
          (Iso.prod (idNat (𝟙 A')) τ : (𝟙 A' ×ₘ b) ≫ (𝟙 A' ×ₘ w'') ≅ (𝟙 A' ×ₘ w') ≫ (𝟙 A' ×ₘ b')) ≪≫
        whiskerLeftIso (𝟙 A ×ₘ w) (Iso.prod (ρ_ f) (Iso.refl (a' ≫ b')) : (f ×ₘ a') ≫ (𝟙 A' ×ₘ b') ≅ f ×ₘ (a' ≫ b')) := by
  have h := squarePaste_unit (ρ_ f).symm
  rw [Iso.symm_symm_eq] at h
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
  ext
  · show (idNat f).hom = (ρ_ f).inv ▷ 𝟙 A' ≫ (squarePaste (idNat f) (idNat (𝟙 A'))).hom ≫ 𝟙 A ◁ (ρ_ f).hom
    exact h'.symm
  · show (squarePaste σ τ).hom = (Iso.refl (a ≫ b)).hom ▷ w'' ≫ (squarePaste σ τ).hom ≫ w ◁ (Iso.refl (a' ≫ b')).hom
    simp

/-- **The paste law of `f ⊗ −`**: `whiskerNatLeft f` of a pasted square is the paste of the whiskered squares, the fixed factor
`f` running through the first one and `𝟙` through the second, conjugated by the tensorators `Word.eraseTensL`. -/
theorem whiskerNatLeft_squarePaste_eraseTensL {A A' : B} (f : A ⟶ A') {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''}
    {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    whiskerNatLeft f (squarePaste σ τ) =
      whiskerRightIso (Word.eraseTensL f a b) (𝟙 A' ⊗ₘ w'') ≪≫
        squarePaste (whiskerNatLeft f σ) (whiskerNatLeft (𝟙 A') τ) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ w) (Word.eraseTensL f a' b').symm := by
  have key := Pseudofunctor.mapComp_conj_squarePaste (tensorFun B)
    (Iso.prod (idNat f) σ : (f ×ₘ a) ≫ (𝟙 A' ×ₘ w') ≅ (𝟙 A ×ₘ w) ≫ (f ×ₘ a'))
    (Iso.prod (idNat (𝟙 A')) τ : (𝟙 A' ×ₘ b) ≫ (𝟙 A' ×ₘ w'') ≅ (𝟙 A' ×ₘ w') ≫ (𝟙 A' ×ₘ b'))
  rw [whiskerNatLeft_eq_postNat]
  change postNat (tensorFun B) (Iso.prod (idNat f) (squarePaste σ τ) :
    (f ×ₘ (a ≫ b)) ≫ (𝟙 A' ×ₘ w'') ≅ (𝟙 A ×ₘ w) ≫ (f ×ₘ (a' ≫ b'))) = _
  rw [prod_idNat_squarePaste, postNat_conj_edges, postNat, key]
  simp only [whiskerNatLeft_eq_postNat, postNat, Word.eraseTensL, Iso.trans_assoc, idNat]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- `whiskerNatRight` by `𝟙 T` of a square whose upper edge is `ρ_ x` followed by a rewriting `φ : x ≅ s ≫ y`: the unit
constraint of `⊗` at `(Y, T)`, `ρ_`, then `trComp₁₂ φ T` (pseudofunctor unit axiom `mapComp_id_right`). -/
theorem whiskerNatRight_runitor_trans {X₀ Y₀ Y₀' : B} {x : X₀ ⟶ Y₀} {s : X₀ ⟶ Y₀'} {y : Y₀' ⟶ Y₀} (φ : x ≅ s ≫ y) (T : B) :
    whiskerNatRight (ρ_ x ≪≫ φ) (𝟙 T) =
      whiskerLeftIso (x ⊗ₘ 𝟙 T) ((tensorFun B).mapId (Y₀, T)) ≪≫ ρ_ (x ⊗ₘ 𝟙 T) ≪≫ trComp₁₂ φ T := by
  ext
  simp only [whiskerNatRight, trComp₁₂, trWhisk, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv]
  have e1 : ((ρ_ x).hom ≫ φ.hom ×ₘ (ρ_ (𝟙 T)).hom ≫ (λ_ (𝟙 T)).inv) =
      ((ρ_ x).hom ×ₘ (ρ_ (𝟙 T)).hom) ≫ (φ.hom ×ₘ (λ_ (𝟙 T)).inv) := rfl
  have e2 : (φ.hom ×ₘ (λ_ (𝟙 T)).inv) = (φ.hom ×ₘ 𝟙 (𝟙 T)) ≫ (𝟙 (s ≫ y) ×ₘ (λ_ (𝟙 T)).inv) := by simp
  rw [e1, PrelaxFunctor.map₂_comp, e2, PrelaxFunctor.map₂_comp]
  simp only [Category.assoc]
  change ((tensorFun B).mapComp (x ×ₘ 𝟙 T) (𝟙 (Y₀, T))).inv ≫ (tensorFun B).map₂ (ρ_ (x ×ₘ 𝟙 T)).hom ≫ _ = _
  rw [Pseudofunctor.mapComp_id_right_inv]
  simp only [Category.assoc]
  rw [← (tensorFun B).map₂_comp_assoc, Iso.inv_hom_id, (tensorFun B).map₂_id, Category.id_comp]

/-- `whiskerNatLeft (𝟙 T)` of a square whose upper edge is `ρ_ x` followed by a rewriting `φ : x ≅ s ≫ y`: the unit constraint
of `⊗` at `(T, Y)`, `ρ_`, then `tlComp₁₂ T φ` (pseudofunctor unit axiom `mapComp_id_right`). -/
theorem whiskerNatLeft_runitor_trans {X₀ Y₀ Y₀' : B} {x : X₀ ⟶ Y₀} {s : X₀ ⟶ Y₀'} {y : Y₀' ⟶ Y₀} (φ : x ≅ s ≫ y) (T : B) :
    whiskerNatLeft (𝟙 T) (ρ_ x ≪≫ φ) =
      whiskerLeftIso (𝟙 T ⊗ₘ x) ((tensorFun B).mapId (T, Y₀)) ≪≫ ρ_ (𝟙 T ⊗ₘ x) ≪≫ tlComp₁₂ T φ := by
  ext
  simp only [whiskerNatLeft, tlComp₁₂, tlWhisk, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv]
  have e1 : ((ρ_ (𝟙 T)).hom ≫ (λ_ (𝟙 T)).inv ×ₘ (ρ_ x).hom ≫ φ.hom) =
      ((ρ_ (𝟙 T)).hom ×ₘ (ρ_ x).hom) ≫ ((λ_ (𝟙 T)).inv ×ₘ φ.hom) := rfl
  have e2 : ((λ_ (𝟙 T)).inv ×ₘ φ.hom) = (𝟙 (𝟙 T) ×ₘ φ.hom) ≫ ((λ_ (𝟙 T)).inv ×ₘ 𝟙 (s ≫ y)) := by simp
  rw [e1, PrelaxFunctor.map₂_comp, e2, PrelaxFunctor.map₂_comp]
  simp only [Category.assoc]
  change ((tensorFun B).mapComp (𝟙 T ×ₘ x) (𝟙 (T, Y₀))).inv ≫ (tensorFun B).map₂ (ρ_ (𝟙 T ×ₘ x)).hom ≫ _ = _
  rw [Pseudofunctor.mapComp_id_right_inv]
  simp only [Category.assoc]
  rw [← (tensorFun B).map₂_comp_assoc, Iso.inv_hom_id, (tensorFun B).map₂_id, Category.id_comp]

end BraidedMonoidalBicategory

end Cattrace
