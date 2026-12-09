import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# `U_W ⊗ −` on pastings, the pseudofunctor laws of `U_W ⊗ −` as 2-cells, and the unit of the sink's re-nesting

Generic tools shared by the right-identity zsopen core (`ZsOpenR`, G3) and the Γ₁ slot blocks (`Hex25E5`):

* `tlComp₂₂_squarePaste`, `tlComp₂₂_assoc`, `tlComp₂₂_refl` — `tlComp₂₂ W` on a horizontal pasting, an associator, a
  reflexivity (`tensorLeft_paste₂₂`, `tensorLeftComp_assoc`);
* `tlm_assoc`, `tlm_assoc_inv`, `tlm_leftUnitor`, `tlm_leftUnitor_inv`, `tlm_rightUnitor` — the pseudofunctor laws of
  `U_W ⊗ −` solved for `(tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ −)`: the image of a structural 2-cell is the tensorators
  `tensorLeftComp W`, the unit constraint `(tensorFun B).mapId` and the structural 2-cell of the images (the whiskerings
  are `map₂_id_prod_whiskerLeft`, `map₂_id_prod_whiskerRight` of `Jump`);
* `whiskerLeft₂_map₂_inv_hom`, `whiskerLeft₂_hom_inv`, `whiskerLeft_whiskerRight_hom_inv_assoc`,
  `whiskerLeft₂_whiskerRight_hom_inv_assoc` — cancellations of an iso's hom and inverse under two whiskerings;
* `TwoDualizableData.insStar`, `insA`, `sinkRegroupInv_eq` — the unit `𝟙 ≅ a ⊙ (U_{A*} ⊗ a) ⊙ N•` of the re-nesting of
  the sink's strands `(A*, A ⊗ A*)` at the rest `T`, from the units of `a ⊣ a•` at `(A*, A ⊗ A*, T)` and at
  `(A, A*, T)`; the same under `U_A ⊗ −` with the tensorator `tensorLeftComp₃`; and `sinkRegroupInv` as this unit
  inserted before the block sink followed by `sinkRegroup` backwards.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B]
noncomputable section

section Whisker

/-- Two left whiskerings of an iso's hom then inverse cancel. -/
theorem whiskerLeft₂_hom_inv {P Q R S : B} (f : R ⟶ S) (g : S ⟶ P) {x y : P ⟶ Q} (e : x ≅ y) :
    f ◁ g ◁ e.hom ≫ f ◁ g ◁ e.inv = 𝟙 _ := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]

/-- A hom then inverse of an iso, whiskered right then left, cancel (with a continuation). -/
theorem whiskerLeft_whiskerRight_hom_inv_assoc {P Q R S : B} (f : P ⟶ Q) {x y : Q ⟶ R} (e : x ≅ y) (g : R ⟶ S)
    {v : P ⟶ S} {k : f ≫ x ≫ g ⟶ v} : f ◁ (e.hom ▷ g) ≫ f ◁ (e.inv ▷ g) ≫ k = k := by
  rw [← Category.assoc, ← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- A hom then inverse of an iso, whiskered left, right, then left again, cancel (with a continuation). -/
theorem whiskerLeft₂_whiskerRight_hom_inv_assoc {P Q Q' R S : B} (f : P ⟶ Q) (h : Q ⟶ Q') {x y : Q' ⟶ R} (e : x ≅ y)
    (g : R ⟶ S) {v : P ⟶ S} {k : f ≫ (h ≫ x) ≫ g ⟶ v} : f ◁ ((h ◁ e.hom) ▷ g) ≫ f ◁ ((h ◁ e.inv) ▷ g) ≫ k = k := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]

end Whisker

section TensorLeft
variable [MonoidalBicategory B] (W : B)

/-- `U_Z ⊗ −` of a right unitor, as a 2-cell (the unit law of the pseudofunctor `U_W ⊗ −`). -/
theorem tlm_rightUnitor {X Y : B} (f : X ⟶ Y) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) =
      (tensorLeftComp W f (𝟙 Y)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Y)).hom ≫ (ρ_ _).hom := by
  have h := (tensorLeft W).map₂_right_unitor f
  simp only [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map, Iso.symm_hom] at h
  exact h

/-- `U_Z ⊗ −` of an inverse left unitor, as a 2-cell (the unit law of the pseudofunctor `U_W ⊗ −`). -/
theorem tlm_leftUnitor_inv {X Y : B} (f : X ⟶ Y) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).inv) =
      (λ_ _).inv ≫ ((tensorFun B).mapId (W, X)).inv ▷ (𝟙 W ⊗ₘ f) ≫ (tensorLeftComp W (𝟙 X) f).hom := by
  have h := (tensorLeft W).map₂_left_unitor f
  simp only [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map, Iso.symm_hom] at h
  have hI : (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (λ_ f)) =
      (tensorLeftComp W (𝟙 X) f).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W, X)) (𝟙 W ⊗ₘ f) ≪≫ λ_ _ := by
    ext
    simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    exact h
  have h2 := congrArg Iso.inv hI
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
    Category.assoc] at h2
  exact h2

/-- `U_Z ⊗ −` of a left unitor, as a 2-cell (the unit law of the pseudofunctor `U_W ⊗ −`). -/
theorem tlm_leftUnitor {X Y : B} (f : X ⟶ Y) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) =
      (tensorLeftComp W (𝟙 X) f).inv ≫ ((tensorFun B).mapId (W, X)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ _).hom := by
  have h := (tensorLeft W).map₂_left_unitor f
  simp only [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map, Iso.symm_hom] at h
  exact h

/-- Two left whiskerings of `U_W ⊗ −` applied to an iso's inverse then hom cancel. -/
theorem whiskerLeft₂_map₂_inv_hom {W P Q R S : B} (f : R ⟶ S) (g : S ⟶ W ⊗ P) {x y : P ⟶ Q} (e : x ≅ y) :
    f ◁ g ◁ (tensorFun B).map₂ (a := (W, P)) (b := (W, Q)) (𝟙 (𝟙 W) ×ₘ e.inv) ≫
      f ◁ g ◁ (tensorFun B).map₂ (a := (W, P)) (b := (W, Q)) (𝟙 (𝟙 W) ×ₘ e.hom) = 𝟙 _ := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, map₂_id_mkHom_comp, Iso.inv_hom_id, map₂_mkHom_id_id, whiskerLeft_id,
    whiskerLeft_id]

end TensorLeft

section TlComp
variable [MonoidalBicategory B] (W : B)

theorem tlComp₂₂_refl {Y Z V : B} (a : Y ⟶ Z) (b : Z ⟶ V) : tlComp₂₂ W (Iso.refl (a ≫ b)) = Iso.refl _ := by
  ext
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  rw [← prod_id, PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]

/-- `U_W ⊗ −` on an associator: the associativity constraint of the tensorator (`tensorLeftComp_assoc`). -/
theorem tlComp₂₂_assoc {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    tlComp₂₂ W (α_ a b c) =
      whiskerRightIso (tensorLeftComp W a b).symm (𝟙 W ⊗ₘ c) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ a) (tensorLeftComp W b c) := by
  ext
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← cancel_mono (tensorLeftComp W a (b ≫ c)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [tensorLeftComp_assoc, inv_hom_whiskerRight_assoc]

/-- `U_W ⊗ −` on a horizontal pasting: the pasting of the images, with the tensorators of the two events outside
(`tensorLeft_paste₂₂`, `tensorLeftComp_assoc`). -/
theorem tlComp₂₂_squarePaste {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    tlComp₂₂ W (squarePaste σ τ) =
      whiskerRightIso (tensorLeftComp W a b).symm (𝟙 W ⊗ₘ w'') ≪≫ squarePaste (tlComp₂₂ W σ) (tlComp₂₂ W τ) ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ w) (tensorLeftComp W a' b') := by
  ext
  simp only [tlComp₂₂, tlWhisk, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [tensorLeft_paste₂₂]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [← map₂_id_mkHom_comp, reassoc_of% tensorLeftComp_assoc W a b w'', inv_hom_whiskerRight_assoc]
  simp only [Category.assoc]

/-- `U_Z ⊗ −` of an associator, as a 2-cell (`tensorLeftComp_assoc` solved for `map₂`). -/
theorem tlm_assoc {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ a b c).hom) =
      (tensorLeftComp W (a ≫ b) c).inv ≫ (tensorLeftComp W a b).inv ▷ (𝟙 W ⊗ₘ c) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ a) ◁ (tensorLeftComp W b c).hom ≫ (tensorLeftComp W a (b ≫ c)).hom := by
  rw [← cancel_epi ((tensorLeftComp W a b).hom ▷ (𝟙 W ⊗ₘ c) ≫ (tensorLeftComp W (a ≫ b) c).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  exact (tensorLeftComp_assoc W a b c).symm

/-- `U_Z ⊗ −` of an inverse associator, as a 2-cell (`tlm_assoc` inverted). -/
theorem tlm_assoc_inv {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ a b c).inv) =
      (tensorLeftComp W a (b ≫ c)).inv ≫ (𝟙 W ⊗ₘ a) ◁ (tensorLeftComp W b c).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp W a b).hom ▷ (𝟙 W ⊗ₘ c) ≫ (tensorLeftComp W (a ≫ b) c).hom := by
  have hI : (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (α_ a b c)) =
      (tensorLeftComp W (a ≫ b) c).symm ≪≫ whiskerRightIso (tensorLeftComp W a b).symm (𝟙 W ⊗ₘ c) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ a) (tensorLeftComp W b c) ≪≫ tensorLeftComp W a (b ≫ c) := by
    ext
    simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    exact tlm_assoc W a b c
  have h2 := congrArg Iso.inv hI
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
    whiskerLeftIso_inv, Category.assoc] at h2
  exact h2

end TlComp

end
end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The unit of the re-nesting of the sink's strands `(A*, A ⊗ A*)` at the rest `T`: `𝟙 ≅ a ⊙ (U_{A*} ⊗ a) ⊙ N•` from the
unit of `a` at `(A*, A ⊗ A*, T)` and the unit of `a` at `(A, A*, T)` under `U_{A*}`. -/
def insStar (d : TwoDualizableData A) (T : B) :
    𝟙 ((d.dual ⊗ (A ⊗ d.dual)) ⊗ T) ≅
      assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T) ≫
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T) :=
  assocUnit d.dual (A ⊗ d.dual) T ≪≫
    whiskerLeftIso (assoc d.dual (A ⊗ d.dual) T)
      ((λ_ _).symm ≪≫ whiskerRightIso (whiskerLeftEquivUnit d.dual (assocUnit A d.dual T)) (assocInv d.dual (A ⊗ d.dual) T) ≪≫
        α_ _ _ _)

/-- `sinkRegroupInv` is the unit `insStar` inserted before the block sink, then `sinkRegroup` backwards. -/
theorem sinkRegroupInv_eq (d : TwoDualizableData A) (T : B) :
    d.sinkRegroupInv T =
      (λ_ _).symm ≪≫
        whiskerRightIso (insStar d T) ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (assoc d.dual (A ⊗ d.dual) T) (α_ _ _ _) ≪≫
        whiskerLeftIso (assoc d.dual (A ⊗ d.dual) T)
          (whiskerLeftIso (𝟙 d.dual ⊗ₘ assoc A d.dual T) (sinkRegroup d.ev d.dual T).symm) := by
  ext
  simp only [sinkRegroupInv, insStar, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `insStar` under `U_A ⊗ −`, with the unit constraint and the tensorator: `𝟙 ≅ (U_A ⊗ a) ⊙ (U_A ⊗ (U ⊗ a)) ⊙ (U_A ⊗ N•)`. -/
def insA (d : TwoDualizableData A) (T : B) :
    𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ T)) ≅
      (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) :=
  ((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)) ⊗ T)).symm ≪≫ tlWhisk A (insStar d T) ≪≫
    (tensorLeftComp₃ A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T) ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)).symm

end
end TwoDualizableData
end Cattrace
