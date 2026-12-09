import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares

/-!
# The Boxes identity (H-C), part 5a: bridges between the kit's cells and the modification calculus

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). The cubes of `SortBotLevelsBoxesConvCubes` (and cb's
`SortBotLevelsBoxesPentShift`) are modification axioms (`IsModif`, `ComponentModification`) read as 2-cell equations in the kit's cells.
This module has the readings: the squares `postNat ⊗ (Iso.prod _ _)` of the interchange of `a•` (`assocInvNat_interchange₃_weak`) with
unit squares `idNat` in its slots are the kit's `rightStrandLift`, `blockInterchange`, `k6Gen` with the unit constraints `tensorIdRight`
(`postNat_prod_slot_idNat`, `postNat_prod_idNat_slot`, `postNat_prod_lift_idNat`, `postNat_prod_slot_lift`, `assocInvNat_eq_k6Gen_symm`,
`assocNat_eq_assocNatFirst`), with the generic pull-outs of 2-isomorphisms through product squares and `postNat` that et's
`prodSq_whiskerRight_snd`, `prodSq_whiskerLeft_snd` and Modif's `postNat_whiskerLeft`, `postNat_whiskerRight` leave open
(`prodSq_whiskerLeft_top_snd`, `prodSq_whiskerRight_bot_snd`, `postNat_whiskerLeft_top`).
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- `Iso.prod` and `symm`. -/
theorem prodIso_symm {C₀ : Type*} [Category C₀] {D₀ : Type*} [Category D₀] {X X' : C₀} {Y Y' : D₀} (p : X ≅ X') (q : Y ≅ Y') :
    (Iso.prod p q).symm = Iso.prod p.symm q.symm := Iso.ext rfl

/-- The inverse of `compNat n₁ n₂`, written out. -/
theorem compNat_inv' {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S}
    (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).inv = (α_ _ _ _).hom ≫ t₁ ◁ n₂.inv ≫ (α_ _ _ _).inv ≫ n₁.inv ▷ s₂ ≫ (α_ _ _ _).hom := by
  simp [compNat]

/-- The unit square of an identity is its own inverse (`λ_ (𝟙 A) = ρ_ (𝟙 A)`). -/
theorem idNat_id_symm (A : C) : (idNat (𝟙 A)).symm = idNat (𝟙 A) := by
  ext
  simp only [Iso.symm_hom, idNat_inv, idNat_hom, Bicategory.unitors_equal, Bicategory.unitors_inv_equal]

/-- The unit square of `k` conjugated to the unit square of `k'` along `ψ : k ≅ k'` (the naturality of the unitors). -/
theorem idNat_conj {P Q : C} {k k' : P ⟶ Q} (ψ : k ≅ k') :
    (idNat k).symm = whiskerLeftIso (𝟙 P) ψ ≪≫ (idNat k').symm ≪≫ whiskerRightIso ψ.symm (𝟙 Q) := by
  ext
  simp only [Iso.symm_hom, idNat_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    leftUnitor_naturality_assoc]
  simp

/-- Pull a 2-isomorphism on the top's second letter out of a product square (the `(x₂, ψ)` twin of `prodSq_whiskerRight_snd`). -/
theorem prodSq_whiskerLeft_top_snd {D : Type u₂} [Bicategory.{w₂, v₂} D] {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R}
    {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂₀ s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂}
    (ψ : s₂₀ ≅ s₂) (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) :
    (Iso.prod n (whiskerLeftIso x₂ ψ ≪≫ m) : (x ×ₘ x₂) ≫ (s ×ₘ s₂₀) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) =
      whiskerLeftIso (x ×ₘ x₂) (Iso.prod (Iso.refl s) ψ : (s ×ₘ s₂₀) ≅ (s ×ₘ s₂)) ≪≫
        (Iso.prod n m : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) := by
  ext <;> simp

/-- Pull a 2-isomorphism on the bottom's first letter out of a product square. -/
theorem prodSq_whiskerRight_bot_snd {D : Type u₂} [Bicategory.{w₂, v₂} D] {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R}
    {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ t₂' : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂}
    (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) (φ : t₂ ≅ t₂') :
    (Iso.prod n (m ≪≫ whiskerRightIso φ y₂) : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂') ≫ (y ×ₘ y₂)) =
      (Iso.prod n m : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) ≪≫ whiskerRightIso (Iso.prod (Iso.refl t) φ) (y ×ₘ y₂) := by
  ext <;> simp

/-- A square carried through `H` with a 2-isomorphism on its top's second letter. -/
theorem postNat_whiskerLeft_top {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D) {P Q R S : C} {a : P ⟶ Q}
    {g₀ g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R} (ψ : g₀ ≅ g') (m : a ≫ g' ≅ g ≫ b) :
    postNat H (whiskerLeftIso a ψ ≪≫ m) = whiskerLeftIso (H.map a) (H.map₂Iso ψ) ≪≫ postNat H m := by
  ext
  simp only [postNat, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom]
  rw [H.map₂_comp, H.map₂_whisker_left]
  simp

end Generic

section Bridges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `rightStrandLift n W` is the kit's `whiskerNatRight n (𝟙 W)` (`λ_ (𝟙 W) = ρ_ (𝟙 W)`). -/
theorem rightStrandLift_eq_whiskerNatRight {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (n : f ≫ g ≅ f' ≫ g') (W : B) : rightStrandLift n W = whiskerNatRight n (𝟙 W) := by
  ext
  simp only [rightStrandLift, whiskerNatRight, tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

/-- `blockInterchange g f` as a square carried through `⊗` (the statement of `blockInterchange_eq_postNat`, under the weak class). -/
theorem blockInterchange_eq_postNat_idNat_weak {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y') :
    blockInterchange g f = postNat (tensorFun B) (Iso.prod (idNat g).symm (idNat f)) := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  congr 1
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  rfl

/-- `assocInvNat_interchange₃` under the weak class: `a•` at a triple of squares. -/
theorem assocInvNat_interchange₃_weak {Y Y' Z Z' X X' V V' Q Q' O O' : B} {a₁ : Y ⟶ Y'} {R' : Y' ⟶ Z'} {R : Y ⟶ Z}
    {b₁ : Z ⟶ Z'} (p : a₁ ≫ R' ≅ R ≫ b₁) {a₂ : X ⟶ X'} {W' : X' ⟶ V'} {W : X ⟶ V} {b₂ : V ⟶ V'}
    (q : a₂ ≫ W' ≅ W ≫ b₂) {a₃ : Q ⟶ Q'} {T' : Q' ⟶ O'} {T : Q ⟶ O} {b₃ : O ⟶ O'} (s : a₃ ≫ T' ≅ T ≫ b₃) :
    IsModif (compNat (postNat (tensorFun B) (Iso.prod p (postNat (tensorFun B) (Iso.prod q s)))) (assocInvNat b₁ b₂ b₃))
      (compNat (assocInvNat a₁ a₂ a₃) (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod p q)) s)))
      (assocInvNat R' W' T').hom (assocInvNat R W T).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod p (Iso.prod q s) : (a₁ ×ₘ (a₂ ×ₘ a₃)) ≫ (R' ×ₘ (W' ×ₘ T')) ≅ (R ×ₘ (W ×ₘ T)) ≫ (b₁ ×ₘ (b₂ ×ₘ b₃)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

/-- The slot square of `k8Gen_cube`, read: `postNat ⊗` of the interchange square with the unit strand is the lift of
`blockInterchange u s` inverted. -/
theorem postNat_prod_slot_idNat {Bx Bx' X Y : B} (u : Bx ⟶ Bx') (s : X ⟶ Y) (W : B) :
    postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod (idNat u) (idNat s).symm)) (idNat (𝟙 W))) =
      (rightStrandLift (blockInterchange u s) W).symm := by
  rw [rightStrandLift_eq_whiskerNatRight, whiskerNatRight_eq_postNat, blockInterchange_eq_postNat_idNat_weak, postNat_symm']
  congr 1
  ext
  · simp only [Iso.prod_hom, Iso.symm_hom, Iso.prod_inv, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, postNat, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, idNat_hom, idNat_inv, Category.assoc]
  · simp only [Iso.prod_hom, Iso.symm_hom, Iso.prod_inv, Iso.symm_inv, Iso.trans_inv, idNat_hom]
    rw [Bicategory.unitors_inv_equal, Bicategory.unitors_equal]

/-- The unit square `idNat s` lifted into the strand `(−) ⊗ U_W` is the unit square of `s ⊗ U_W` with the unit constraints of `⊗`
(`map₂_left_unitor`, `map₂_right_unitor` of `⊗`). -/
theorem rightStrandLift_idNat_symm {X Y : B} (s : X ⟶ Y) (W : B) :
    rightStrandLift (idNat s).symm W =
      whiskerRightIso ((tensorFun B).mapId (X, W)) (s ⊗ₘ 𝟙 W) ≪≫ (idNat (s ⊗ₘ 𝟙 W)).symm ≪≫
        whiskerLeftIso (s ⊗ₘ 𝟙 W) ((tensorFun B).mapId (Y, W)).symm := by
  ext
  simp only [rightStrandLift, tensorRightComp, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  have hl : ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 W) (s ×ₘ 𝟙 W)).inv ≫ (tensorFun B).map₂ (λ_ (s ×ₘ 𝟙 W)).hom =
      ((tensorFun B).mapId (X, W)).hom ▷ (tensorFun B).map (s ×ₘ 𝟙 W) ≫ (λ_ ((tensorFun B).map (s ×ₘ 𝟙 W))).hom := by
    show ((tensorFun B).mapComp (𝟙 (X, W)) (s ×ₘ 𝟙 W)).inv ≫ _ = _
    rw [(tensorFun B).map₂_left_unitor, Iso.inv_hom_id_assoc]
  have hr : (tensorFun B).map₂ (ρ_ (s ×ₘ 𝟙 W)).inv ≫ ((tensorFun B).mapComp (s ×ₘ 𝟙 W) (𝟙 Y ×ₘ 𝟙 W)).hom =
      (ρ_ ((tensorFun B).map (s ×ₘ 𝟙 W))).inv ≫ (tensorFun B).map (s ×ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Y, W)).inv := by
    show _ ≫ ((tensorFun B).mapComp (s ×ₘ 𝟙 W) (𝟙 (Y, W))).hom = _
    rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (s ×ₘ 𝟙 W)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id, PrelaxFunctor.map₂_id,
      Category.id_comp, (tensorFun B).map₂_right_unitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hm : (tensorFun B).map₂ (𝟙 (𝟙 X ≫ s) ×ₘ (λ_ (𝟙 W)).hom) ≫ (tensorFun B).map₂ ((λ_ s).hom ≫ (ρ_ s).inv ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorFun B).map₂ (𝟙 (s ≫ 𝟙 Y) ×ₘ (λ_ (𝟙 W)).inv) =
      (tensorFun B).map₂ (λ_ (s ×ₘ 𝟙 W)).hom ≫ (tensorFun B).map₂ (ρ_ (s ×ₘ 𝟙 W)).inv := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])
  rw [reassoc_of% hm, reassoc_of% hl, hr]

/-- `assocInvNat` at `(u, U_A, U_W)` is `k6Gen u A W` inverted, with the unit constraint `tensorIdRight` in front (`k6Gen_symm_eq`). -/
theorem assocInvNat_eq_k6Gen_symm {Bx Bx' : B} (u : Bx ⟶ Bx') (A W : B) :
    assocInvNat u (𝟙 A) (𝟙 W) = whiskerRightIso (tensorIdRight u A W) (assocInv Bx' A W) ≪≫ (k6Gen u A W).symm := by
  ext
  simp only [k6Gen, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv,
    hom_inv_whiskerRight_assoc]

/-- The slot square of `k8Gen_cube` with the block letter, read: the interchange `blockInterchange u (s ⊗ U_W)` inverted, with the
unit constraints `tensorIdRight` at the two ends. -/
theorem postNat_prod_idNat_slot {Bx Bx' X Y : B} (u : Bx ⟶ Bx') (s : X ⟶ Y) (W : B) :
    postNat (tensorFun B) (Iso.prod (idNat u) (postNat (tensorFun B) (Iso.prod (idNat s).symm (idNat (𝟙 W))))) =
      whiskerRightIso (tensorIdRight u X W) (𝟙 Bx' ⊗ₘ (s ⊗ₘ 𝟙 W)) ≪≫ (blockInterchange u (s ⊗ₘ 𝟙 W)).symm ≪≫
        whiskerLeftIso (𝟙 Bx ⊗ₘ (s ⊗ₘ 𝟙 W)) (tensorIdRight u Y W).symm := by
  have e : postNat (tensorFun B) (Iso.prod (idNat s).symm (idNat (𝟙 W))) =
      whiskerRightIso ((tensorFun B).mapId (X, W)) (s ⊗ₘ 𝟙 W) ≪≫ ((idNat (s ⊗ₘ 𝟙 W)).symm ≪≫
        whiskerLeftIso (s ⊗ₘ 𝟙 W) ((tensorFun B).mapId (Y, W)).symm) := by
    rw [← rightStrandLift_idNat_symm, rightStrandLift_eq_whiskerNatRight, whiskerNatRight_eq_postNat]
    rfl
  rw [e, ← prodSq_whiskerRight_snd, ← prodSq_whiskerLeft_snd, ← postNat_whiskerRight, ← postNat_whiskerLeft,
    blockInterchange_eq_postNat_idNat_weak, postNat_symm', prodIso_symm, Iso.symm_symm_eq]
  exact Iso.ext rfl

/-- `(k8Gen Z f W).inv` is the naturality of `a•` at `(U_Z, f, U_W)` (by definition). -/
theorem k8Gen_inv (Z : B) {X Y : B} (f : X ⟶ Y) (W : B) : (k8Gen Z f W).inv = (assocInvNat (𝟙 Z) f (𝟙 W)).hom := rfl

/-- (B2') The lift-of-lift square of `k6Gen_cube`, read: `postNat ⊗` twice with the unit squares is the double lift of `n` inverted. -/
theorem postNat_prod_lift_idNat {X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} {v : X ⟶ X'} {v' : Y ⟶ Y'} (n : g ≫ v' ≅ v ≫ g') (A W : B) :
    postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod n.symm (idNat (𝟙 A)))) (idNat (𝟙 W))) =
      (rightStrandLift (rightStrandLift n A) W).symm := by
  rw [rightStrandLift_symm, rightStrandLift_symm, rightStrandLift_eq_whiskerNatRight, whiskerNatRight_eq_postNat,
    rightStrandLift_eq_whiskerNatRight, whiskerNatRight_eq_postNat]
  rfl

/-- The square `idNat (𝟙 A)` lifted into the strand `(−) ⊗ U_W`: the unit square of `U_{A⊗W}` with the unit constraint `ι_{A,W}` at all
four letters. -/
theorem rightStrandLift_idNat_id (A W : B) :
    rightStrandLift (idNat (𝟙 A)) W =
      whiskerRightIso ((tensorFun B).mapId (A, W)) (𝟙 A ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso (𝟙 (A ⊗ W)) ((tensorFun B).mapId (A, W)) ≪≫ (idNat (𝟙 (A ⊗ W))).symm ≪≫
        whiskerRightIso ((tensorFun B).mapId (A, W)).symm (𝟙 (A ⊗ W)) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 W) ((tensorFun B).mapId (A, W)).symm := by
  rw [← idNat_id_symm, rightStrandLift_idNat_symm, idNat_conj (k := 𝟙 A ⊗ₘ 𝟙 W) (k' := 𝟙 (A ⊗ W)) ((tensorFun B).mapId (A, W))]
  simp only [Iso.trans_assoc]

/-- `postNat ⊗` of a square paired with the unit square of `U_K` is the lift of the square into the strand `(−) ⊗ U_K`
(`rightStrandLift_eq_whiskerNatRight`, `whiskerNatRight_eq_postNat`). -/
theorem postNat_prod_idNat_id {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (K : B) :
    postNat (tensorFun B) (Iso.prod n (idNat (𝟙 K))) = rightStrandLift n K := by
  rw [rightStrandLift_eq_whiskerNatRight, whiskerNatRight_eq_postNat]
  rfl

/-- (B1') The block square of `k6Gen_cube`, read: the lift of `n` into the strand `U_{A⊗W}` inverted, with the unit constraints
`tensorIdRight` at the four letters. -/
theorem postNat_prod_slot_lift {X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} {v : X ⟶ X'} {v' : Y ⟶ Y'} (n : g ≫ v' ≅ v ≫ g') (A W : B) :
    postNat (tensorFun B) (Iso.prod n.symm (postNat (tensorFun B) (Iso.prod (idNat (𝟙 A)) (idNat (𝟙 W))))) =
      whiskerRightIso (tensorIdRight v A W) (g' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≪≫ whiskerLeftIso (v ⊗ₘ 𝟙 (A ⊗ W)) (tensorIdRight g' A W) ≪≫
        (rightStrandLift n (A ⊗ W)).symm ≪≫ whiskerRightIso (tensorIdRight g A W).symm (v' ⊗ₘ 𝟙 (A ⊗ W)) ≪≫
        whiskerLeftIso (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) (tensorIdRight v' A W).symm := by
  have e : postNat (tensorFun B) (Iso.prod (idNat (𝟙 A)) (idNat (𝟙 W))) =
      whiskerRightIso ((tensorFun B).mapId (A, W)) (𝟙 A ⊗ₘ 𝟙 W) ≪≫
        (whiskerLeftIso (𝟙 (A ⊗ W)) ((tensorFun B).mapId (A, W)) ≪≫
        (((idNat (𝟙 (A ⊗ W))).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (A, W)).symm (𝟙 (A ⊗ W))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 W) ((tensorFun B).mapId (A, W)).symm)) := by
    rw [postNat_prod_idNat_id, rightStrandLift_idNat_id]
    simp only [Iso.trans_assoc]
  rw [e, ← prodSq_whiskerRight_snd, prodSq_whiskerLeft_top_snd]
  erw [← prodSq_whiskerLeft_snd]
  rw [prodSq_whiskerRight_bot_snd, ← postNat_whiskerRight, postNat_whiskerLeft_top]
  erw [← postNat_whiskerLeft]
  rw [postNat_trans_whiskerRight, idNat_id_symm, postNat_prod_idNat_id, ← rightStrandLift_symm]
  simp only [Iso.trans_assoc]
  exact Iso.ext rfl

/-- `assocNat` at `(u, U_A, U_S)` is `assocNatFirst u A S` with the unit constraint `tensorIdRight` undone on the right. -/
theorem assocNat_eq_assocNatFirst {Bx Bx' : B} (u : Bx ⟶ Bx') (A S : B) :
    assocNat u (𝟙 A) (𝟙 S) = assocNatFirst u A S ≪≫ whiskerLeftIso (assoc Bx A S) (tensorIdRight u A S).symm := by
  ext
  simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

end Bridges

end Cattrace.MonoidalBicategory
