import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-! # The box across the nested crossing

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `SinkWalk`). G4's step-28 cell `g1eBD28F5`
carries the box `P` on the first strand of the 4-strand bundle `A ⊗ (A* ⊗ (A ⊗ A*))` across the crossing word with the
nesting letters `E_r`, `E'_r`, by `Word.transport` (a `sinkCrossR` chain at the letterwise identities) and two `mapId`
chains. This part writes that cell as `boxOverTNest`: the carry of the box past `U ⊗ E_r` (`blockInterchange`), the
library's `boxOverT` for the pair `(A, A* ⊗ (A ⊗ A*))`, the carry past `U_z ⊗ (U ⊗ E'_r)` under `U_z ⊗ −`.

* the naturality squares of `a•`, `b`, `a` conjugated on their first or second strand (`assocInvNat_conj₁`,
  `assocInvNat_conj₂`, `assocNat_conj₂`, `braidNat_conj₁`), `whiskerNatRight_whiskerRightIso'`;
* `sinkCrossR_conj_g`: the bare crossing word transported along `g` is that along `g'` for `ν : g ≅ g'`, with `ν` absorbed
  into the nesting transports (the twin of `transport_mergeT_bare` for the bundle strand);
* `crossNestEq`, `boxOverTNest` (as in the frozen statement `Step28_x5_stmt.lean`), and `boxOverTNest_eq_transport`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section GenericCompNat

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor on a horizontal pasting `compNat n₁ n₂`: the lift with the composition constraints is the pasting
of the lifts of the two squares. -/
theorem Pseudofunctor.map₂_compNat {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (F.mapComp x (s₁ ≫ s₂)).inv ≫ F.map₂ (compNat n₁ n₂).hom ≫ (F.mapComp (t₁ ≫ t₂) y).hom =
      F.map x ◁ (F.mapComp s₁ s₂).hom ≫ (α_ _ _ _).inv ≫
        ((F.mapComp x s₁).inv ≫ F.map₂ n₁.hom ≫ (F.mapComp t₁ y₁).hom) ▷ F.map s₂ ≫ (α_ _ _ _).hom ≫
        F.map t₁ ◁ ((F.mapComp y₁ s₂).inv ≫ F.map₂ n₂.hom ≫ (F.mapComp t₂ y).hom) ≫ (α_ _ _ _).inv ≫
        (F.mapComp t₁ t₂).inv ▷ F.map y := by
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.inv_hom_id, Category.comp_id]

end GenericCompNat

section TensorLeftCompNat

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `U_X ⊗ −` on a horizontal pasting: `tlComp₂₂ X (compNat n₁ n₂)` is the pasting of `tlComp₂₂ X n₁`, `tlComp₂₂ X n₂`
conjugated by the tensorators of the composite edges. -/
theorem tlComp₂₂_compNat (X : B) {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    tlComp₂₂ X (compNat n₁ n₂) =
      whiskerLeftIso (𝟙 X ⊗ₘ x) (tensorLeftComp X s₁ s₂).symm ≪≫ compNat (tlComp₂₂ X n₁) (tlComp₂₂ X n₂) ≪≫
        whiskerRightIso (tensorLeftComp X t₁ t₂) (𝟙 X ⊗ₘ y) := by
  have h := Pseudofunctor.map₂_compNat (tensorLeft X) n₁ n₂
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  ext
  simp only [tlComp₂₂, tlWhisk, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  exact h

end TensorLeftCompNat

section CompNatConj

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The re-bracketing of the nested crossing word, `((((e ≫ s₁) ≫ s₂) ≫ s₃) ≫ (s₄ ≫ s₅₆))` to
`e ≫ ((((s₁ ≫ s₂) ≫ s₃) ≫ (s₄ ≫ s₅)) ≫ s₆)`, through the split `φ : s₅₆ ≅ s₅ ≫ s₆` of its last letter (the shape of
`crossNestEq`). -/
def nestCoh {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ : C} (e : O₀ ⟶ O₁) (s₁ : O₁ ⟶ O₂) (s₂ : O₂ ⟶ O₃) (s₃ : O₃ ⟶ O₄) (s₄ : O₄ ⟶ O₅)
    {s₅ : O₅ ⟶ O₆} {s₆ : O₆ ⟶ O₇} {s₅₆ : O₅ ⟶ O₇} (φ : s₅₆ ≅ s₅ ≫ s₆) :
    ((((e ≫ s₁) ≫ s₂) ≫ s₃) ≫ (s₄ ≫ s₅₆)) ≅ e ≫ ((((s₁ ≫ s₂) ≫ s₃) ≫ (s₄ ≫ s₅)) ≫ s₆) :=
  whiskerLeftIso (((e ≫ s₁) ≫ s₂) ≫ s₃) (whiskerLeftIso s₄ φ ≪≫ (α_ s₄ s₅ s₆).symm) ≪≫
    (α_ (((e ≫ s₁) ≫ s₂) ≫ s₃) (s₄ ≫ s₅) s₆).symm ≪≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (α_ e s₁ s₂) s₃ ≪≫ α_ e (s₁ ≫ s₂) s₃) (s₄ ≫ s₅) ≪≫
      α_ e ((s₁ ≫ s₂) ≫ s₃) (s₄ ≫ s₅)) s₆ ≪≫
    α_ e (((s₁ ≫ s₂) ≫ s₃) ≫ (s₄ ≫ s₅)) s₆

/-- **The pasting of a nested crossing word, re-bracketed as `boxOverTNest`.** The squares pasted in the shape of
`sinkCrossR` — the first square `BI` conjugated by `M` on its way out, the five middle squares `A, X₁, X₂, X₃, Q₀`, and the
last square `c₀` conjugated by `M'` on its way in, with the last letter split by `φ` and merged by `ψ` — are the first
square whiskered, the five middle squares pasted (whiskered under the first bottom edge), and the last square, between the
re-bracketings `nestCoh`. -/
theorem compNat_nest_eq {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₀' O₁' O₂' O₃' O₄' O₅' O₆' O₇' : C}
    {x₀ : O₀ ⟶ O₀'} {e : O₀' ⟶ O₁'} {e' : O₀ ⟶ O₁} {x₁' x₁ : O₁ ⟶ O₁'} (BI : x₀ ≫ e ≅ e' ≫ x₁') (M : x₁' ≅ x₁)
    {s₁ : O₁' ⟶ O₂'} {t₁ : O₁ ⟶ O₂} {x₂ : O₂ ⟶ O₂'} (A : x₁ ≫ s₁ ≅ t₁ ≫ x₂)
    {s₂ : O₂' ⟶ O₃'} {t₂ : O₂ ⟶ O₃} {x₃ : O₃ ⟶ O₃'} (X₁ : x₂ ≫ s₂ ≅ t₂ ≫ x₃)
    {s₃ : O₃' ⟶ O₄'} {t₃ : O₃ ⟶ O₄} {x₄ : O₄ ⟶ O₄'} (X₂ : x₃ ≫ s₃ ≅ t₃ ≫ x₄)
    {s₄ : O₄' ⟶ O₅'} {t₄ : O₄ ⟶ O₅} {x₅ : O₅ ⟶ O₅'} (X₃ : x₄ ≫ s₄ ≅ t₄ ≫ x₅)
    {s₅ : O₅' ⟶ O₆'} {s₆ : O₆' ⟶ O₇'} {s₅₆ : O₅' ⟶ O₇'} (φ : s₅₆ ≅ s₅ ≫ s₆)
    {t₅ : O₅ ⟶ O₆} {x₆ x₆' : O₆ ⟶ O₆'} (Q₀ : x₅ ≫ s₅ ≅ t₅ ≫ x₆) (M' : x₆ ≅ x₆')
    {t₆ : O₆ ⟶ O₇} {x₇ : O₇ ⟶ O₇'} (c₀ : x₆' ≫ s₆ ≅ t₆ ≫ x₇) {t₅₆ : O₅ ⟶ O₇} (ψ : t₅ ≫ t₆ ≅ t₅₆) :
    compNat (compNat (compNat (compNat (BI ≪≫ whiskerLeftIso e' M) A) X₁) X₂)
        (compNat X₃ (whiskerLeftIso x₅ φ ≪≫ compNat Q₀ (whiskerRightIso M' s₆ ≪≫ c₀) ≪≫ whiskerRightIso ψ x₇)) =
      whiskerLeftIso x₀ (nestCoh e s₁ s₂ s₃ s₄ φ) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso BI _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso e' ((α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso M (((s₁ ≫ s₂) ≫ s₃) ≫ (s₄ ≫ s₅)) ≪≫
            compNat (compNat (compNat A X₁) X₂) (compNat X₃ Q₀) ≪≫
            whiskerLeftIso (((t₁ ≫ t₂) ≫ t₃) ≫ (t₄ ≫ t₅)) M') s₆ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso (((t₁ ≫ t₂) ≫ t₃) ≫ (t₄ ≫ t₅)) c₀ ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (nestCoh e' t₁ t₂ t₃ t₄ ψ.symm).symm x₇ := by
  rw [compNat_sandwich X₃ φ _ ψ, compNat_sandwich]
  ext
  simp only [nestCoh, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end CompNatConj

section Conj

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]


/-- The naturality square of `a•` at `(f, g, h)` conjugated by `φ : f ≅ f'` on its first strand is that at `(f', g, h)`
(`assocInvNat_natural` at `(φ, 1, 1)`). -/
theorem assocInvNat_conj₁ {X X' Y Y' Z Z' : B} {f f' : X ⟶ X'} (φ : f ≅ f') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (g ⊗ₘ h)))) (assocInv X' Y' Z') ≪≫
        assocInvNat f' g h =
      assocInvNat f g h ≪≫
        whiskerLeftIso (assocInv X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl g))) (Iso.refl h))) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  have e := assocInvNat_natural φ.hom (𝟙 g) (𝟙 h)
  rw [map₂_mkHom_id_id] at e
  exact e

/-- The naturality square of `a•` at `(f, g, h)` conjugated by `φ : g ≅ g'` on its second strand is that at `(f, g', h)`. -/
theorem assocInvNat_conj₂ {X X' Y Y' Z Z' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (φ : g ≅ g') (h : Z ⟶ Z') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl h)))))
          (assocInv X' Y' Z') ≪≫ assocInvNat f g' h =
      assocInvNat f g h ≪≫
        whiskerLeftIso (assocInv X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) φ)) (Iso.refl h))) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact assocInvNat_natural (𝟙 f) φ.hom (𝟙 h)

/-- The naturality square of `a` at `(f, g, h)` conjugated by `φ : g ≅ g'` on its second strand is that at `(f, g', h)`. -/
theorem assocNat_conj₂ {X X' Y Y' Z Z' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (φ : g ≅ g') (h : Z ⟶ Z') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) φ)) (Iso.refl h)))
          (assoc X' Y' Z') ≪≫ assocNat f g' h =
      assocNat f g h ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl h))))) := by
  rw [assocNat_conj_snd f φ h]
  simp only [Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.symm_self_id, whiskerLeftIso_refl', Iso.trans_refl]


/-- `whiskerNatRight n k` with the first edge of `n` rewritten by `φ` (the general-`k` form of
`whiskerNatRight_whiskerRightIso`). -/
theorem whiskerNatRight_whiskerRightIso' {X X' Y Y' : B} {x₀ x : X ⟶ X'} (φ : x₀ ≅ x) {s' : X' ⟶ Y'} {s : X ⟶ Y}
    {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) {D D' : B} (k : D ⟶ D') :
    whiskerNatRight (whiskerRightIso φ s' ≪≫ n) k =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl k))) (s' ⊗ₘ 𝟙 D') ≪≫ whiskerNatRight n k := by
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, Iso.refl_hom]
    simp


end Conj

section ConjBraid

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The naturality square of `b` at `(f, g)` conjugated by `φ : f ≅ f'` on its first strand is that at `(f', g)`
(`braidNat_natural` at `(φ, 1)`). -/
theorem braidNat_conj₁ {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ≅ f') (g : Y ⟶ Y') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl g))) (braid X' Y') ≪≫ braidNat f' g =
      braidNat f g ≪≫ whiskerLeftIso (braid X Y) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) φ)) := by
  rw [braidNat_conj_fst φ g]
  simp only [Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.symm_self_id, whiskerLeftIso_refl', Iso.trans_refl]

end ConjBraid

section NestTransport

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The hole-free object `z ⊗ (T₁ ⊗ T₂)` as a word object. -/
abbrev nestObjR (z T₁ T₂ : B) : Obj (Option B) :=
  .tensor (.atom (some z)) (.tensor (.atom (some T₁)) (.atom (some T₂)))

/-- The hole-free object `y₁ ⊗ (y₂ ⊗ w)` (the bundle `Y`) as a word object. -/
abbrev nestObjY (y₁ y₂ w : B) : Obj (Option B) :=
  .tensor (.atom (some y₁)) (.tensor (.atom (some y₂)) (.atom (some w)))

/-- The nesting word `E_r = (U ⊗ a•) ⊙ a•` of the 4-strand crossing, hole-free. -/
abbrev nestWordE (y₁ y₂ w z T₁ T₂ : B) :
    Word (.tensor (.atom (some y₁)) (.tensor (.atom (some y₂)) (.tensor (.atom (some w)) (nestObjR z T₁ T₂))))
      (.tensor (nestObjY y₁ y₂ w) (nestObjR z T₁ T₂)) :=
  Word.comp (Word.whiskerL (.atom (some y₁)) (Word.assocInv (.atom (some y₂)) (.atom (some w)) (nestObjR z T₁ T₂)))
    (Word.assocInv (.atom (some y₁)) (.tensor (.atom (some y₂)) (.atom (some w))) (nestObjR z T₁ T₂))

/-- The re-nesting word `E'_r = a ⊙ (U ⊗ a)`, hole-free. -/
abbrev nestWordE' (y₁ y₂ w T₁ T₂ : B) :
    Word (.tensor (nestObjY y₁ y₂ w) (.tensor (.atom (some T₁)) (.atom (some T₂))))
      (.tensor (.atom (some y₁)) (.tensor (.atom (some y₂)) (.tensor (.atom (some w))
        (.tensor (.atom (some T₁)) (.atom (some T₂)))))) :=
  Word.comp (Word.assoc (.atom (some y₁)) (.tensor (.atom (some y₂)) (.atom (some w)))
      (.tensor (.atom (some T₁)) (.atom (some T₂))))
    (Word.whiskerL (.atom (some y₁)) (Word.assoc (.atom (some y₂)) (.atom (some w))
      (.tensor (.atom (some T₁)) (.atom (some T₂)))))

/-- The identity boxes of the hole-free word objects, explicitly (`Obj.homIdIso` unfolded, by `rfl`). -/
abbrev nestIdIso₆ (y₁ y₂ w z T₁ T₂ : B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 w ⊗ₘ (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))))) ≅ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ (z ⊗ (T₁ ⊗ T₂))))) :=
  ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₂)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 w)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 z)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 T₁)) (Iso.refl (𝟙 T₂))) ≪≫ (tensorFun B).mapId (T₁, T₂))) ≪≫ (tensorFun B).mapId (z, (T₁ ⊗ T₂)))) ≪≫ (tensorFun B).mapId (w, (z ⊗ (T₁ ⊗ T₂))))) ≪≫ (tensorFun B).mapId (y₂, (w ⊗ (z ⊗ (T₁ ⊗ T₂)))))) ≪≫ (tensorFun B).mapId (y₁, (y₂ ⊗ (w ⊗ (z ⊗ (T₁ ⊗ T₂))))))

abbrev nestIdIsoYR (y₁ y₂ w z T₁ T₂ : B) :
    ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) ⊗ₘ (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))) ≅ 𝟙 ((y₁ ⊗ (y₂ ⊗ w)) ⊗ (z ⊗ (T₁ ⊗ T₂))) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₂)) (Iso.refl (𝟙 w))) ≪≫ (tensorFun B).mapId (y₂, w))) ≪≫ (tensorFun B).mapId (y₁, (y₂ ⊗ w))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 z)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 T₁)) (Iso.refl (𝟙 T₂))) ≪≫ (tensorFun B).mapId (T₁, T₂))) ≪≫ (tensorFun B).mapId (z, (T₁ ⊗ T₂)))) ≪≫ (tensorFun B).mapId ((y₁ ⊗ (y₂ ⊗ w)), (z ⊗ (T₁ ⊗ T₂))))

abbrev nestIdIso₅ (y₁ y₂ w T₁ T₂ : B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 w ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂)))) ≅ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ (T₁ ⊗ T₂)))) :=
  ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₂)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 w)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 T₁)) (Iso.refl (𝟙 T₂))) ≪≫ (tensorFun B).mapId (T₁, T₂))) ≪≫ (tensorFun B).mapId (w, (T₁ ⊗ T₂)))) ≪≫ (tensorFun B).mapId (y₂, (w ⊗ (T₁ ⊗ T₂))))) ≪≫ (tensorFun B).mapId (y₁, (y₂ ⊗ (w ⊗ (T₁ ⊗ T₂)))))

abbrev nestIdIsoYT (y₁ y₂ w T₁ T₂ : B) :
    ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂)) ≅ 𝟙 ((y₁ ⊗ (y₂ ⊗ w)) ⊗ (T₁ ⊗ T₂)) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₂)) (Iso.refl (𝟙 w))) ≪≫ (tensorFun B).mapId (y₂, w))) ≪≫ (tensorFun B).mapId (y₁, (y₂ ⊗ w))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 T₁)) (Iso.refl (𝟙 T₂))) ≪≫ (tensorFun B).mapId (T₁, T₂))) ≪≫ (tensorFun B).mapId ((y₁ ⊗ (y₂ ⊗ w)), (T₁ ⊗ T₂)))

abbrev nestIdIsoY (y₁ y₂ w : B) : (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) ≅ 𝟙 (y₁ ⊗ (y₂ ⊗ w)) :=
  ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₂)) (Iso.refl (𝟙 w))) ≪≫ (tensorFun B).mapId (y₂, w))) ≪≫ (tensorFun B).mapId (y₁, (y₂ ⊗ w)))

/-- **The transport of `E_r` at the letterwise identities is a unit swap** (`Word.transport_id`; the identity boxes
`Obj.homIdIso` of the hole-free word objects are `nestIdIso₆`, `nestIdIsoYR` by `rfl`). -/
theorem nestTransportE (y₁ y₂ w z T₁ T₂ : B) :
    compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))))
        (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))) =
      unitSwapIso (nestIdIso₆ y₁ y₂ w z T₁ T₂) (nestIdIsoYR y₁ y₂ w z T₁ T₂)
        ((𝟙 y₁ ⊗ₘ assocInv y₂ w (z ⊗ (T₁ ⊗ T₂))) ≫ assocInv y₁ (y₂ ⊗ w) (z ⊗ (T₁ ⊗ T₂))) := by
  rw [show compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))))
        (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))) =
      Word.transport (𝟙 y₁) (nestWordE y₁ y₂ w z T₁ T₂) from rfl, Word.transport_id]
  rfl

/-- **The transport of `E'_r` at the letterwise identities is a unit swap** (the identity boxes are `nestIdIsoYT`,
`nestIdIso₅` by `rfl`). -/
theorem nestTransportE' (y₁ y₂ w T₁ T₂ : B) :
    compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) (𝟙 T₁ ⊗ₘ 𝟙 T₂))
        (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) (𝟙 w) (𝟙 T₁ ⊗ₘ 𝟙 T₂))) =
      unitSwapIso (nestIdIsoYT y₁ y₂ w T₁ T₂) (nestIdIso₅ y₁ y₂ w T₁ T₂)
        (assoc y₁ (y₂ ⊗ w) (T₁ ⊗ T₂) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w (T₁ ⊗ T₂))) := by
  rw [show compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) (𝟙 T₁ ⊗ₘ 𝟙 T₂))
        (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) (𝟙 w) (𝟙 T₁ ⊗ₘ 𝟙 T₂))) =
      Word.transport (𝟙 y₁) (nestWordE' y₁ y₂ w T₁ T₂) from rfl, Word.transport_id]
  rfl

/-- The identity box of the nested rest is G4's splitting chain, reversed. -/
theorem nestIdIso₆_eq (y₁ y₂ w z T₁ T₂ : B) :
    nestIdIso₆ y₁ y₂ w z T₁ T₂ = (((tensorFun B).mapId (y₁, (y₂ ⊗ (w ⊗ (z ⊗ (T₁ ⊗ T₂)))))).symm ≪≫ tlWhisk y₁ (((tensorFun B).mapId (y₂, (w ⊗ (z ⊗ (T₁ ⊗ T₂))))).symm ≪≫ tlWhisk y₂ (((tensorFun B).mapId (w, (z ⊗ (T₁ ⊗ T₂)))).symm ≪≫ tlWhisk w (((tensorFun B).mapId (z, (T₁ ⊗ T₂))).symm ≪≫ tlWhisk z ((tensorFun B).mapId (T₁, T₂)).symm)))).symm := by
  ext
  simp only [nestIdIso₆, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [map₂_mkHom_id_id, Category.id_comp]

/-- The identity box of the nested rest after the crossing is G4's splitting chain, reversed. -/
theorem nestIdIso₅_eq (y₁ y₂ w T₁ T₂ : B) :
    nestIdIso₅ y₁ y₂ w T₁ T₂ = (((tensorFun B).mapId (y₁, (y₂ ⊗ (w ⊗ (T₁ ⊗ T₂))))).symm ≪≫ tlWhisk y₁ (((tensorFun B).mapId (y₂, (w ⊗ (T₁ ⊗ T₂)))).symm ≪≫ tlWhisk y₂ (((tensorFun B).mapId (w, (T₁ ⊗ T₂))).symm ≪≫ tlWhisk w ((tensorFun B).mapId (T₁, T₂)).symm))).symm := by
  ext
  simp only [nestIdIso₅, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [map₂_mkHom_id_id, Category.id_comp]

/-- The identity box of the nested rest, split, and the bundle's merge: the splitting of the box's rest `U_{Y ⊗ (z ⊗ T)}`
to `U_Y ⊗ (U_z ⊗ (U_{T₁} ⊗ U_{T₂}))` (the merge of `boxOverT_eq_sinkCrossR` on the way in). -/
theorem nestIdIsoYR_symm_merge (y₁ y₂ w z T₁ T₂ : B) :
    (nestIdIsoYR y₁ y₂ w z T₁ T₂).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (nestIdIsoY y₁ y₂ w) (Iso.refl (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂)))) =
      ((tensorFun B).mapId (y₁ ⊗ (y₂ ⊗ w), z ⊗ (T₁ ⊗ T₂))).symm ≪≫
        tlWhisk (y₁ ⊗ (y₂ ⊗ w)) (((tensorFun B).mapId (z, T₁ ⊗ T₂)).symm ≪≫
          tlWhisk z ((tensorFun B).mapId (T₁, T₂)).symm) := by
  ext
  simp only [nestIdIsoYR, nestIdIsoY, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [map₂_mkHom_id_id, map₂_mkHom_id_id]
  simp only [Category.comp_id, Category.id_comp]
  rw [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp [map₂_id_mkHom_comp_assoc]; rw [map₂_mkHom_id_id]; simp) (by simp)

/-- The bundle's split and the identity box of the nested rest after the crossing: the merge of the box's rest
`U_Y ⊗ (U_{T₁} ⊗ U_{T₂})` to `U_{Y ⊗ T}` (the merge of `boxOverT_eq_sinkCrossR` on the way out, reversed). -/
theorem nestIdIsoYT_merge (y₁ y₂ w T₁ T₂ : B) :
    ((tensorFun B).map₂Iso (Iso.prod (nestIdIsoY y₁ y₂ w) (Iso.refl (𝟙 T₁ ⊗ₘ 𝟙 T₂)))).symm ≪≫
        nestIdIsoYT y₁ y₂ w T₁ T₂ =
      (((tensorFun B).mapId (y₁ ⊗ (y₂ ⊗ w), T₁ ⊗ T₂)).symm ≪≫
        tlWhisk (y₁ ⊗ (y₂ ⊗ w)) ((tensorFun B).mapId (T₁, T₂)).symm).symm := by
  ext
  simp only [nestIdIsoYT, nestIdIsoY, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [map₂_mkHom_id_id, map₂_mkHom_id_id]
  simp only [Category.comp_id, Category.id_comp]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp [map₂_id_mkHom_comp_assoc]; rw [map₂_mkHom_id_id]; simp) (by simp)

end NestTransport

section Nest

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The bare crossing word transported along `g` is that along `g'`**, for `ν : g ≅ g'`, with `ν` absorbed into the
nesting transports (the twin of `transport_mergeT_bare` for the bundle strand; `assocInvNat_conj₁`, `braidNat_conj₁`,
`assocNat_conj₂`). -/
theorem sinkCrossR_conj_g {Z Z₂ W T T' Zn Zn₂ Zn' Zn'₂ : B} {g g' : Z ⟶ Z₂} (ν : g ≅ g') (t : T ⟶ T')
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T')} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T' ⟶ Zn'₂} {gn : Zn ⟶ Zn₂}
    {gn' : Zn' ⟶ Zn'₂} (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE' : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gn') :
    sinkCrossR g t nE nE' =
      sinkCrossR g' t (nE ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl (𝟙 W ⊗ₘ t)))))
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))).symm E'₂ ≪≫ nE') := by
  unfold sinkCrossR
  rw [compNat_conj_middle nE ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl (𝟙 W ⊗ₘ t)))) (assocInvNat g' (𝟙 W) t), assocInvNat_conj₁ ν (𝟙 W) t,
    compNat_conj_last nE (assocInvNat g (𝟙 W) t) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl (𝟙 W)))) (Iso.refl t))),
    compNat_conj_middle (compNat nE (assocInvNat g (𝟙 W) t)) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl (𝟙 W)))) (Iso.refl t))) (whiskerNatRight (braidNat g' (𝟙 W)) t),
    ← whiskerNatRight_whiskerRightIso' ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl (𝟙 W)))) (braidNat g' (𝟙 W)) t,
    braidNat_conj₁ ν (𝟙 W),
    whiskerNatRight_whiskerLeftIso (braidNat g (𝟙 W)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) ν)) t,
    compNat_conj_last (compNat nE (assocInvNat g (𝟙 W) t)) (whiskerNatRight (braidNat g (𝟙 W)) t) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) ν)) (Iso.refl t))),
    compNat_conj_middle (compNat (compNat nE (assocInvNat g (𝟙 W) t)) (whiskerNatRight (braidNat g (𝟙 W)) t)) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) ν)) (Iso.refl t)))
      (compNat (assocNat (𝟙 W) g' t) (whiskerNatLeft (𝟙 W) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))).symm E'₂ ≪≫ nE'))),
    ← compNat_conj_first ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) ν)) (Iso.refl t))) (assocNat (𝟙 W) g' t) (whiskerNatLeft (𝟙 W) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))).symm E'₂ ≪≫ nE')), assocNat_conj₂ (𝟙 W) ν t,
    compNat_conj_middle (assocNat (𝟙 W) g t) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))))) (whiskerNatLeft (𝟙 W) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))).symm E'₂ ≪≫ nE')),
    ← whiskerNatLeft_whiskerRightIso (𝟙 W) ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))).symm E'₂ ≪≫ nE'),
    whiskerRightIso_symm_cancel ((tensorFun B).map₂Iso (Iso.prod ν (Iso.refl t))) E'₂ nE']

/-- The 4-strand crossing word with the nesting letters `E_r` (before) and `E'_r` (after, under `U_z`) is the nesting
letter `𝟙 y₁ ⊗ₘ E_r`, the pair crossing `crossOverT y₁ y₂ z T` and the letter `𝟙 z ⊗ₘ (𝟙 y₁ ⊗ₘ E'_r)` (one tensorator). -/
def crossNestEq {y₁ y₂ : B} (z T : B) {Zrn Zrn' : B} (E_r : Zrn ⟶ y₂ ⊗ (z ⊗ T)) (E'_r : y₂ ⊗ T ⟶ Zrn') :
    (((((𝟙 y₁ ⊗ₘ E_r) ≫ assocInv y₁ y₂ (z ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫
        (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ (assoc y₁ y₂ T ≫ (𝟙 y₁ ⊗ₘ E'_r))))) ≅
      (𝟙 y₁ ⊗ₘ E_r) ≫ (crossOverT y₁ y₂ z T ≫ (𝟙 z ⊗ₘ (𝟙 y₁ ⊗ₘ E'_r))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((((𝟙 y₁ ⊗ₘ E_r) ≫ assocInv y₁ y₂ (z ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T))
      (whiskerLeftIso (assoc z (y₁ ⊗ y₂) T) (tensorLeftComp z (assoc y₁ y₂ T) (𝟙 y₁ ⊗ₘ E'_r)).symm) ≪⊗≫ Iso.refl _

/-- **The box across the nested crossing** (the generic form of G4's step-28 cell `g1eBD28F5`): the box `P` on the first
strand of the pair `(y₁, y₂)` passes the 4-strand crossing word — past `𝟙 y₁ ⊗ₘ E_r` (`blockInterchange`), across the pair
crossing (`boxOverT`), past `𝟙 z ⊗ₘ (𝟙 y₁ ⊗ₘ E'_r)` under `U_z ⊗ −` (`tlComp₂₂ z (blockInterchange …)`). -/
def boxOverTNest {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z T : B) {Zrn Zrn' : B} (E_r : Zrn ⟶ y₂ ⊗ (z ⊗ T))
    (E'_r : y₂ ⊗ T ⟶ Zrn') :
    (P ⊗ₘ 𝟙 Zrn) ≫
        (((((𝟙 y₁ ⊗ₘ E_r) ≫ assocInv y₁ y₂ (z ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫
          (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ (assoc y₁ y₂ T ≫ (𝟙 y₁ ⊗ₘ E'_r))))) ≅
      (((((𝟙 y₁ ⊗ₘ E_r) ≫ assocInv y₁ y₂ (z ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫
          (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ (assoc y₁ y₂ T ≫ (𝟙 y₁ ⊗ₘ E'_r))))) ≫
        (𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 Zrn')) :=
  whiskerLeftIso (P ⊗ₘ 𝟙 Zrn) (crossNestEq z T E_r E'_r) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (blockInterchange P E_r).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ E_r)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (boxOverT P z T) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (crossOverT y₁ y₂ z T) (tlComp₂₂ z (blockInterchange P E'_r).symm) ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (crossNestEq z T E_r E'_r).symm (𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 Zrn'))

/-- `crossNestEq` is the generic re-bracketing `nestCoh` at the tensorator splitting the last letter. -/
theorem crossNestEq_eq_nestCoh {y₁ y₂ : B} (z T : B) {Zrn Zrn' : B} (E_r : Zrn ⟶ y₂ ⊗ (z ⊗ T))
    (E'_r : y₂ ⊗ T ⟶ Zrn') :
    crossNestEq z T E_r E'_r =
      nestCoh (𝟙 y₁ ⊗ₘ E_r) (assocInv y₁ y₂ (z ⊗ T)) (assocInv (y₁ ⊗ y₂) z T) (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)
        (assoc z (y₁ ⊗ y₂) T) (tensorLeftComp z (assoc y₁ y₂ T) (𝟙 y₁ ⊗ₘ E'_r)).symm := by
  ext
  simp only [crossNestEq, nestCoh, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Nest

section Transport

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The nesting transport before the crossing: `E_r` at the letterwise identities under `P`, then `a•` at
`(P, U ⊗ (U ⊗ U), U ⊗ (U ⊗ U))` (the head of G4's `Word.transport`). -/
abbrev boxNestNE {x : B} (P : x ⟶ x) (y₁ y₂ w z T₁ T₂ : B) :=
  compNat (whiskerNatLeft P (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))))
      (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂)))))
    (assocInvNat P (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂)))

/-- The nesting transport after the crossing: `a` at `(P, U ⊗ (U ⊗ U), U ⊗ U)`, then `E'_r` at the identities under
`P` (the tail of G4's `Word.transport`). -/
abbrev boxNestNE' {x : B} (P : x ⟶ x) (y₁ y₂ w T₁ T₂ : B) :=
  compNat (assocNat P (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) (𝟙 T₁ ⊗ₘ 𝟙 T₂))
    (whiskerNatLeft P (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) (𝟙 T₁ ⊗ₘ 𝟙 T₂))
      (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) (𝟙 w) (𝟙 T₁ ⊗ₘ 𝟙 T₂)))))

/-- **The box across the nested crossing in G4's shape**: `boxOverTNest` for the pair `(x, y₁ ⊗ (y₂ ⊗ w))`, strand `z`,
rest `T₁ ⊗ T₂`, is the `Word.transport` chain (`sinkCrossR` at the box `P ⊗ (U ⊗ (U ⊗ U))` and the letterwise tail
`U ⊗ U`, with the nesting transports `boxNestNE`, `boxNestNE'`) conjugated by the splittings of the box's rest. -/
theorem boxOverTNest_eq_transport {x : B} (P : x ⟶ x) (y₁ y₂ w z T₁ T₂ : B) :
    boxOverTNest P z (T₁ ⊗ T₂) ((𝟙 y₁ ⊗ₘ assocInv y₂ w (z ⊗ (T₁ ⊗ T₂))) ≫ assocInv y₁ (y₂ ⊗ w) (z ⊗ (T₁ ⊗ T₂))) (assoc y₁ (y₂ ⊗ w) (T₁ ⊗ T₂) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w (T₁ ⊗ T₂))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (y₁, y₂ ⊗ (w ⊗ (z ⊗ (T₁ ⊗ T₂))))).symm ≪≫ tlWhisk y₁ (((tensorFun B).mapId (y₂, w ⊗ (z ⊗ (T₁ ⊗ T₂)))).symm ≪≫ tlWhisk y₂ (((tensorFun B).mapId (w, (z ⊗ (T₁ ⊗ T₂)))).symm ≪≫ tlWhisk w (((tensorFun B).mapId (z, (T₁ ⊗ T₂))).symm ≪≫ tlWhisk z ((tensorFun B).mapId (T₁, T₂)).symm)))))) _ ≪≫
        sinkCrossR (P ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w))) (𝟙 T₁ ⊗ₘ 𝟙 T₂) (boxNestNE P y₁ y₂ w z T₁ T₂)
          (boxNestNE' P y₁ y₂ w T₁ T₂) ≪≫
        whiskerLeftIso _ (tlWhisk z ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (y₁, y₂ ⊗ (w ⊗ (T₁ ⊗ T₂)))).symm ≪≫ tlWhisk y₁ (((tensorFun B).mapId (y₂, w ⊗ (T₁ ⊗ T₂))).symm ≪≫ tlWhisk y₂ (((tensorFun B).mapId (w, (T₁ ⊗ T₂))).symm ≪≫ tlWhisk w ((tensorFun B).mapId (T₁, T₂)).symm)))))).symm := by
  -- the nesting transport before the crossing, with the bundle's merge: `U ⊗ E_r` passed by the box, `a•` at `(P, U_Y, U_z ⊗ t)`
  have hA : boxNestNE P y₁ y₂ w z T₁ T₂ ≪≫
      whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (nestIdIsoY y₁ y₂ w)))
        (Iso.refl (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))))) =
      compNat (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (nestIdIso₆ y₁ y₂ w z T₁ T₂))) _ ≪≫
          (blockInterchange P ((𝟙 y₁ ⊗ₘ assocInv y₂ w (z ⊗ (T₁ ⊗ T₂))) ≫ assocInv y₁ (y₂ ⊗ w) (z ⊗ (T₁ ⊗ T₂)))).symm ≪≫
          whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P)
            (((tensorFun B).mapId (y₁ ⊗ (y₂ ⊗ w), z ⊗ (T₁ ⊗ T₂))).symm ≪≫
              tlWhisk (y₁ ⊗ (y₂ ⊗ w)) (((tensorFun B).mapId (z, T₁ ⊗ T₂)).symm ≪≫
                tlWhisk z ((tensorFun B).mapId (T₁, T₂)).symm)))))
        (assocInvNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂))) := by
    rw [← compNat_conj_last, ← assocInvNat_conj₂ P (nestIdIsoY y₁ y₂ w) (𝟙 z ⊗ₘ (𝟙 T₁ ⊗ₘ 𝟙 T₂)), ← compNat_conj_middle,
      nestTransportE y₁ y₂ w z T₁ T₂, whiskerNatLeft_unitSwapIso']
    simp only [Iso.trans_assoc]
    rw [← whiskerLeftIso_trans', ← map₂Iso_prod_trans_right, nestIdIsoYR_symm_merge]
  -- the nesting transport after the crossing, with the bundle's split: `a` at `(P, U_Y, t)`, `U ⊗ E'_r` passed by the box
  have hB : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (nestIdIsoY y₁ y₂ w)))
        (Iso.refl (𝟙 T₁ ⊗ₘ 𝟙 T₂)))).symm _ ≪≫ boxNestNE' P y₁ y₂ w T₁ T₂ =
      compNat (assocNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 T₁ ⊗ₘ 𝟙 T₂))
        ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P)
            (((tensorFun B).mapId (y₁ ⊗ (y₂ ⊗ w), T₁ ⊗ T₂)).symm ≪≫
              tlWhisk (y₁ ⊗ (y₂ ⊗ w)) ((tensorFun B).mapId (T₁, T₂)).symm))).symm _ ≪≫
            (blockInterchange P (assoc y₁ (y₂ ⊗ w) (T₁ ⊗ T₂) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w (T₁ ⊗ T₂)))).symm) ≪≫
          whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (nestIdIso₅ y₁ y₂ w T₁ T₂).symm))) := by
    rw [← compNat_conj_first, ← assocNat_conj_snd_symm P (nestIdIsoY y₁ y₂ w) (𝟙 T₁ ⊗ₘ 𝟙 T₂), compNat_conj_middle,
      nestTransportE' y₁ y₂ w T₁ T₂, whiskerNatLeft_unitSwapIso',
      whiskerRightIso_trans_assoc, ← map₂Iso_prod_refl_symm, ← map₂Iso_prod_trans_right, nestIdIsoYT_merge,
      map₂Iso_prod_refl_symm]
    simp only [Iso.trans_assoc]
  rw [sinkCrossR_conj_g ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (nestIdIsoY y₁ y₂ w))) (𝟙 T₁ ⊗ₘ 𝟙 T₂)
    (boxNestNE P y₁ y₂ w z T₁ T₂) (boxNestNE' P y₁ y₂ w T₁ T₂), hA, hB]
  unfold sinkCrossR
  -- the splitting of the box's rest cancels the merge on its way in
  rw [compNat_conj_first, compNat_conj_first, compNat_conj_first, compNat_conj_first, Iso.trans_assoc,
    whiskerRightIso_trans_assoc, nestIdIso₆_eq, map₂Iso_prod_refl_symm, Iso.self_symm_id, whiskerRightIso_refl',
    Iso.refl_trans]
  -- the merge of the box's rest on its way out cancels the splitting
  rw [compNat_conj_last (assocNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 T₁ ⊗ₘ 𝟙 T₂)), whiskerNatLeft_id_eq,
    tlComp₂₂_trans_whiskerLeftIso, compNat_conj_last, compNat_conj_last, Iso.trans_assoc, ← whiskerLeftIso_trans',
    nestIdIso₅_eq, Iso.symm_symm_eq, Iso.self_symm_id, whiskerLeftIso_refl', Iso.trans_refl]
  -- the last letter under `U_z ⊗ −`, split; the pasting re-bracketed
  rw [tlComp₂₂_compNat, tlComp₂₂_whiskerRightIso_trans,
    ← whiskerNatLeft_id_eq z (assocNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 T₁ ⊗ₘ 𝟙 T₂)), compNat_nest_eq]
  -- the library's cell, with `boxOverT` in the shape of the bridges
  rw [boxOverTNest, boxOverT_eq_sinkCrossR P z ((tensorFun B).mapId (T₁, T₂)), crossNestEq_eq_nestCoh]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerRightIso_symm_eq, whiskerLeftIso_symm_eq, Iso.trans_assoc]
  rw [← tlWhisk_symm]
  rfl

end Transport

end

end Cattrace
