import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HWAt
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# The junction classes at `wR3`, `wR12` are zero — region B3c, evaluation of (H)'s right side, part 1

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (the lead's split of 2026-11-18 00:50Z). `jR3 β ε₁ = relClass ε₁ (refR3 β) (ρR3α β) 𝟙`
compares two references of the same word `wR3`: the letterwise β-trivialisation `refR3 β` (`Shuffle22Refs`: each braiding letter under
`⊗` then the unit constraint `ι`) and the α-route `ρR3α β` (`Shuffle22HexRefs`: the three letters of `hexSTgt ⊗ U` gathered by the
tensorator `tensorRightComp₃`, then `refSTgt β ⊗ 𝟙`; likewise `U ⊗ hexSTgt` with `tensorLeftComp₃`). The class is zero because the two
references are EQUAL: gathering three letters by the tensorator and trivialising inside is the letterwise trivialisation — the
pseudofunctor axioms of `− ⊗ W` and `W ⊗ −` (`map₂_whisker_right`, `map₂_left_unitor`, `map₂_whisker_left`, `map₂_right_unitor`), a
generic statement about any pseudofunctor (`mapComp_triv₃`), instantiated at `tensorRight W`, `tensorLeft W` (`TensorWith`) and read at
the stock (`refSTgtR_eq`, `refSTgtL_eq`, `refRTgtL_eq`, `refRTgtR_eq`); the rest of the two references is structural glue (`bicategory`).

* **`jR3_eq_refl β ε₁ : jR3 β ε₁ = 𝟙`**, **`jR12_eq_refl β ε₂ : jR12 β ε₂ = 𝟙`** for any chain data, and at the pinned `εW₁`, `εW₂`
  of `Shuffle22HWAt`: **`jR3_at β`**, **`jR12_at β`** (the forms `H_W_at` carries).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22` (generic lemmas in `Cattrace.Bicategory`
and `Cattrace.MonoidalBicategory`).
-/

universe w v u w' v' u'

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- **Trivialising two letters of a three-letter word under a pseudofunctor (hom form):** `F` applied to the letterwise trivialisation
`φx ▷ (y ≫ z) ; λ_ ; y ◁ φz ; ρ_` of `x ≫ y ≫ z` (two letters `x ≅ 𝟙`, `z ≅ 𝟙`), preceded by the composition constraints, is the letterwise
trivialisation of `F x ≫ F y ≫ F z` by `F φx ; ι` and `F φz ; ι` — the pseudofunctor axioms. -/
theorem mapComp_triv₃_hom (F : B ⥤ᵖ C) {X Y : B} {x : X ⟶ X} (φx : x ≅ 𝟙 X) (y : X ⟶ Y) {z : Y ⟶ Y} (φz : z ≅ 𝟙 Y) :
    F.map x ◁ (F.mapComp y z).inv ≫ (F.mapComp x (y ≫ z)).inv ≫
        F.map₂ (φx.hom ▷ (y ≫ z) ≫ (λ_ (y ≫ z)).hom ≫ y ◁ φz.hom ≫ (ρ_ y).hom) =
      (F.map₂ φx.hom ≫ (F.mapId X).hom) ▷ (F.map y ≫ F.map z) ≫ (λ_ (F.map y ≫ F.map z)).hom ≫
        F.map y ◁ (F.map₂ φz.hom ≫ (F.mapId Y).hom) ≫ (ρ_ (F.map y)).hom := by
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_left_unitor,
    F.map₂_whisker_left, F.map₂_right_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- **Trivialising two letters of a three-letter word under a pseudofunctor (iso form).** -/
theorem mapComp_triv₃ (F : B ⥤ᵖ C) {X Y : B} {x : X ⟶ X} (φx : x ≅ 𝟙 X) (y : X ⟶ Y) {z : Y ⟶ Y} (φz : z ≅ 𝟙 Y) :
    whiskerLeftIso (F.map x) (F.mapComp y z).symm ≪≫ (F.mapComp x (y ≫ z)).symm ≪≫
        F.map₂Iso (whiskerRightIso φx (y ≫ z) ≪≫ λ_ (y ≫ z) ≪≫ whiskerLeftIso y φz ≪≫ ρ_ y) =
      whiskerRightIso (F.map₂Iso φx ≪≫ F.mapId X) (F.map y ≫ F.map z) ≪≫ λ_ (F.map y ≫ F.map z) ≪≫
        whiskerLeftIso (F.map y) (F.map₂Iso φz ≪≫ F.mapId Y) ≪≫ ρ_ (F.map y) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  exact mapComp_triv₃_hom F φx y φz

end Cattrace.Bicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **`− ⊗ W`:** the tensorator `tensorRightComp₃` followed by `⊗(letterwise trivialisation, 𝟙)` is the letterwise trivialisation of the
tensored letters by `⊗(φ, 𝟙) ; ι`. -/
theorem tensorRightComp₃_triv {X Y : B} {x : X ⟶ X} (φx : x ≅ 𝟙 X) (y : X ⟶ Y) {z : Y ⟶ Y} (φz : z ≅ 𝟙 Y) (W : B) :
    tensorRightComp₃ x y z W ≪≫
        (tensorFun B).map₂Iso (Iso.prod (whiskerRightIso φx (y ≫ z) ≪≫ λ_ (y ≫ z) ≪≫ whiskerLeftIso y φz ≪≫ ρ_ y) (Iso.refl (𝟙 W))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φx (Iso.refl (𝟙 W))) ≪≫ (tensorFun B).mapId (X, W)) ((y ⊗ₘ 𝟙 W) ≫ (z ⊗ₘ 𝟙 W)) ≪≫
        λ_ ((y ⊗ₘ 𝟙 W) ≫ (z ⊗ₘ 𝟙 W)) ≪≫
        whiskerLeftIso (y ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod φz (Iso.refl (𝟙 W))) ≪≫ (tensorFun B).mapId (Y, W)) ≪≫
        ρ_ (y ⊗ₘ 𝟙 W) := by
  have h := mapComp_triv₃_hom (tensorRight W) φx y φz
  simp only [tensorRight_mapId] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, tensorRightComp₃]
  exact h

/-- **`W ⊗ −`:** the tensorator `tensorLeftComp₃` followed by `⊗(𝟙, letterwise trivialisation)` is the letterwise trivialisation of the
tensored letters by `⊗(𝟙, φ) ; ι`. -/
theorem tensorLeftComp₃_triv (W : B) {X Y : B} {x : X ⟶ X} (φx : x ≅ 𝟙 X) (y : X ⟶ Y) {z : Y ⟶ Y} (φz : z ≅ 𝟙 Y) :
    tensorLeftComp₃ W x y z ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (whiskerRightIso φx (y ≫ z) ≪≫ λ_ (y ≫ z) ≪≫ whiskerLeftIso y φz ≪≫ ρ_ y)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) φx) ≪≫ (tensorFun B).mapId (W, X)) ((𝟙 W ⊗ₘ y) ≫ (𝟙 W ⊗ₘ z)) ≪≫
        λ_ ((𝟙 W ⊗ₘ y) ≫ (𝟙 W ⊗ₘ z)) ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ y) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) φz) ≪≫ (tensorFun B).mapId (W, Y)) ≪≫
        ρ_ (𝟙 W ⊗ₘ y) := by
  have h := mapComp_triv₃_hom (tensorLeft W) φx y φz
  simp only [tensorLeft_mapComp_inv_eq, tensorLeft_mapId] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, tensorLeftComp₃]
  exact h

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-! ### The α-route references read letterwise -/

/-- `refSTgtR β` (`hexSTgt ⊗ U` gathered, then `refSTgt β ⊗ 𝟙`) is the letterwise trivialisation by `trivUbU β`, `trivbUU β`. -/
theorem refSTgtR_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    refSTgtR β =
      whiskerRightIso (trivUbU β) ((Lā B ⊗ₘ 𝟙 I) ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)) ≪≫ λ_ _ ≪≫
        whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (trivbUU β) ≪≫ ρ_ _ :=
  tensorRightComp₃_triv (trivUb β) (Lā B) (trivbU β) I

/-- `refSTgtL β` (`U ⊗ hexSTgt` gathered, then `𝟙 ⊗ refSTgt β`) is the letterwise trivialisation by `trivUUb' β`, `trivUUb β`. -/
theorem refSTgtL_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    refSTgtL β =
      whiskerRightIso (trivUUb' β) ((𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso (𝟙 I ⊗ₘ Lā B) (trivUUb β) ≪≫ ρ_ _ :=
  tensorLeftComp₃_triv I (trivUb β) (Lā B) (trivbU β)

/-- `refRTgtL β` (`U ⊗ hexRTgt` gathered, then `𝟙 ⊗ refRTgt β`) is the letterwise trivialisation by `trivUUb β`, `trivUUb' β`. -/
theorem refRTgtL_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    refRTgtL β =
      whiskerRightIso (trivUUb β) ((𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso (𝟙 I ⊗ₘ La B) (trivUUb' β) ≪≫ ρ_ _ :=
  tensorLeftComp₃_triv I (trivbU β) (La B) (trivUb β)

/-- `refRTgtR β` (`hexRTgt ⊗ U` gathered, then `refRTgt β ⊗ 𝟙`) is the letterwise trivialisation by `trivbUU β`, `trivUbU β`. -/
theorem refRTgtR_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    refRTgtR β =
      whiskerRightIso (trivbUU β) ((La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)) ≪≫ λ_ _ ≪≫
        whiskerLeftIso (La B ⊗ₘ 𝟙 I) (trivUbU β) ≪≫ ρ_ _ :=
  tensorRightComp₃_triv (trivbU β) (La B) (trivUb β) I

/-! ### The two references of `wR3`, of `wR12`, agree -/

/-- **`refR3 β = ρR3α β`**: the letterwise β-reference of `wR3` is the α-route (the same four trivialisations, structural glue apart). -/
theorem refR3_eq_ρR3α (β : Lb B ≅ 𝟙 (I ⊗ I)) : refR3 β = ρR3α β := by
  unfold refR3 ρR3α
  rw [refSTgtR_eq, refSTgtL_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **`refR12 β = ρR12α β`**. -/
theorem refR12_eq_ρR12α (β : Lb B ≅ 𝟙 (I ⊗ I)) : refR12 β = ρR12α β := by
  unfold refR12 ρR12α
  rw [refRTgtL_eq, refRTgtR_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-! ### The junction classes vanish -/

/-- **`jR3 = 0`** for any chain data `ε₁`. -/
theorem jR3_eq_refl (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    jR3 β ε₁ = Iso.refl _ := by
  unfold jR3
  rw [refR3_eq_ρR3α]
  exact relClass_refl ε₁ (ρR3α β)

/-- **`jR12 = 0`** for any chain data `ε₂`. -/
theorem jR12_eq_refl (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    jR12 β ε₂ = Iso.refl _ := by
  unfold jR12
  rw [refR12_eq_ρR12α]
  exact relClass_refl ε₂ (ρR12α β)

/-- `jR3 = 0` at the pinned chain counit `εW₁` (the term of `H_W_at`). -/
theorem jR3_at (β : Lb B ≅ 𝟙 (I ⊗ I)) : jR3 β εW₁ = Iso.refl _ := jR3_eq_refl β εW₁

/-- `jR12 = 0` at the pinned chain counit `εW₂` (the term of `H_W_at`). -/
theorem jR12_at (β : Lb B ≅ 𝟙 (I ⊗ I)) : jR12 β εW₂ = Iso.refl _ := jR12_eq_refl β εW₂

end Cattrace.BraidedMonoidalBicategory.Shuffle22
