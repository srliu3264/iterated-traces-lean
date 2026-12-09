import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle

/-!
# The pentagon squares of the bundle jump (statements; G3, for the bundle jump L1)

Squares `a_{u,t,·} ⊙ (tu-word) ≅ (ut-word) ⊙ a_{u,t,·}` compare the letters of `jumpUnderStrand (u ⊗ t) T S` (above)
with those of `U_u ⊗ jumpUnderStrand t T S` and `jumpUnderStrand u (t ⊗ T) S` (below); a move on each side is a
modification between two such squares (`IsModif`, `Cattrace.Bicategory.ComponentModification`). The squares of the
`S`-letters are instances of the pentagon modification axiom (`pentagonator_isModif`) read along the other axis of the
cube, with letters mated through `a`/`a•` (the cell `assocInvNat` where the strand's jump has `a•`). The statements
were delivered unproved; all are proved below.
C1core, assoc_left_triangle_whisk, C2, C3 proved by G2 (text protocol).

Copies (identical to `JumpUnitLetters_stmt.lean`'s, to be dropped when `SlotUnitForms.UnitMates` lands): `pentMate₂`,
`sqLeft`, `pentSq'`. `sqMid` is new here. Frozen 06:00Z (C2); C3 appended 06:30Z (`stageIII_sletter`, with `assocUnitWhisk`, `pentSq''`, `sqC3before`, `sqC3after`); C1core appended 07:05Z
(`stageII_prepAssoc`, with `sqIdLeft`, `assocCounitWhisk`, `sqMidS'`; `assoc_left_triangle_whisk` 07:10Z).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- The square of a middle letter `X : t ⟶ t'` under the bundle `u ⊗ t`, stacking `T`:
`a_{u,t,T} ⊙ (U_u ⊗ (X ⊗ U_T)) ≅ ((U_u ⊗ X) ⊗ U_T) ⊙ a_{u,t',T}` (`a_{(U_u,X,U_T)}` with the associators vertical). -/
abbrev sqMid (u T : B) {t t' : B} (X : t ⟶ t') :
    assoc u t T ≫ (𝟙 u ⊗ₘ (X ⊗ₘ 𝟙 T)) ≅ ((𝟙 u ⊗ₘ X) ⊗ₘ 𝟙 T) ≫ assoc u t' T :=
  (assocNat (𝟙 u) X (𝟙 T)).symm

section G2SletterHelpers

/-! Helpers of the G2 worker for `stageII_sletter` (C2); generic lemmas first. -/

/-- Rearranging the modification axiom of a square `Θ : e ≫ s ≅ e' ≫ s'` between two composite words, whose
naturality squares are pastings `compNat N₁ N₂`, `compNat M₁ M₂` along the letters, into the axiom read along
the first letters `a`: the squares become `compNat Θ' M₂.symm` and `compNat N₁.symm Θ`, and the moves the inverse
inner squares. Pure `compNat` algebra. -/
theorem _root_.Cattrace.IsModif.rotate {C : Type*} [Bicategory C] {P Q P₁ Q₁ P₂ Q₂ R R₁ : C} {x : P ⟶ Q} {e : Q ⟶ Q₁} {a : P ⟶ P₁} {x₁ : P₁ ⟶ Q₁}
    {s : Q₁ ⟶ R} {t : P₁ ⟶ R₁} {y : R₁ ⟶ R} {e' : Q ⟶ Q₂} {a' : P ⟶ P₂} {x₂ : P₂ ⟶ Q₂} {s' : Q₂ ⟶ R}
    {t' : P₂ ⟶ R₁} (N₁ : x ≫ e ≅ a ≫ x₁) (N₂ : x₁ ≫ s ≅ t ≫ y) (M₁ : x ≫ e' ≅ a' ≫ x₂)
    (M₂ : x₂ ≫ s' ≅ t' ≫ y) (Θ : e ≫ s ≅ e' ≫ s') (Θ' : a ≫ t ≅ a' ≫ t')
    (h : IsModif (compNat N₁ N₂) (compNat M₁ M₂) Θ.hom Θ'.hom) :
    IsModif (compNat Θ' M₂.symm) (compNat N₁.symm Θ) N₂.inv M₁.inv := by
  unfold IsModif at *
  simp only [compNat_hom, Iso.symm_hom, Category.assoc] at h ⊢
  have h' : x ◁ Θ.hom =
      (α_ _ _ _).inv ≫ N₁.hom ▷ s ≫ (α_ _ _ _).hom ≫ a ◁ N₂.hom ≫ (α_ _ _ _).inv ≫ Θ'.hom ▷ y ≫
        (α_ _ _ _).hom ≫ a' ◁ M₂.inv ≫ (α_ _ _ _).inv ≫ M₁.inv ▷ s' ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono ((α_ _ _ _).inv ≫ M₁.hom ▷ s' ≫ (α_ _ _ _).hom ≫ a' ◁ M₂.hom ≫ (α_ _ _ _).inv), h]
    simp
  rw [h']
  simp

/-- `pentSq'` is the variation (V2) of `pentMate₂` along `a_{X⊗Y,Z,W}`, by definition. -/
theorem pentSq'_eq_varTgtFirst (X Y Z W : B) :
    pentSq' X Y Z W = varTgtFirst (assocUnit (X ⊗ Y) Z W).symm (pentMate₂ X Y Z W) := rfl

/-- The modification axiom of `pentMate₂` in the direction of the letter `S` (the squares of its source
`a_{u,·,t⊗T} ⊙ (U_u ⊗ a•_{·,t,T})` and of its target `a•_{u⊗·,t,T} ⊙ (a_{u,·,t} ⊗ U_T) ⊙ a_{u,·⊗t,T}`). -/
theorem pentMate₂_isModif_sletter (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (assocNat (𝟙 u) S (𝟙 t ⊗ₘ 𝟙 T)) (whiskerNatLeft (𝟙 u) (assocInvNat S (𝟙 t) (𝟙 T))))
      (compNat (assocInvNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T))
        (compNat (whiskerNatRight (assocNat (𝟙 u) S (𝟙 t)) (𝟙 T)) (assocNat (𝟙 u) (S ⊗ₘ 𝟙 t) (𝟙 T))))
      (pentMate₂ u (z₁ ⊗ z₂) t T).hom (pentMate₂ u (unitObj B) t T).hom := by
  -- the squares
  set eN := assocInvNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T) with heN
  set A5 := assocNat (𝟙 u) S (𝟙 t ⊗ₘ 𝟙 T) with hA5
  set A3' := whiskerNatLeft (𝟙 u) (assocInvNat S (𝟙 t) (𝟙 T)) with hA3'
  set A1 := whiskerNatRight (assocNat (𝟙 u) S (𝟙 t)) (𝟙 T) with hA1
  set A2 := assocNat (𝟙 u) (S ⊗ₘ 𝟙 t) (𝟙 T) with hA2
  set nF := compNat A5 A3' with hnF
  -- the counit of `a_{u⊗·,t,T}`
  have hε := IsModif.symm (θ := assocCounit (u ⊗ (z₁ ⊗ z₂)) t T) (θ' := assocCounit (u ⊗ unitObj B) t T)
    (assocCounit_isModif (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T))
  have p1 := IsModif.leftUnitor_inv nF
  have p2 := hε.whiskerRight nF
  have p4 := IsModif.whiskerLeft eN ((IsModif.symm (θ := pentagonator u (z₁ ⊗ z₂) t T)
    (θ' := pentagonator u (unitObj B) t T) (pentagonator_isModif (𝟙 u) S (𝟙 t) (𝟙 T))).whiskerRight A3')
  have p6 := IsModif.whiskerLeft eN (IsModif.whiskerLeft (compNat A1 A2)
    (BraidedMonoidalBicategory.whiskerLeftEquivCounit_isModif (ε := (assocUnit (unitObj B) t T).symm)
      (ε₁ := (assocUnit (z₁ ⊗ z₂) t T).symm) (n' := assocNat S (𝟙 t) (𝟙 T)) (n := assocInvNat S (𝟙 t) (𝟙 T))
      (IsModif.symm (θ := assocUnit (z₁ ⊗ z₂) t T) (θ' := assocUnit (unitObj B) t T)
        (assocUnit_isModif S (𝟙 t) (𝟙 T))) (𝟙 u)))
  unfold pentMate₂
  refine IsModif.trans p1 (IsModif.bicategoricalIsoComp p2 ?_ (IsModif.bicategoricalIsoComp p4 ?_
    (IsModif.bicategoricalIsoComp p6 ?_ (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [hnF, heN, hA5, hA3', hA1, hA2]
    simp only [compNat_hom, pentSrcNat, pentTgtNat, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory


/-- The modification axiom of `pentSq'` in the direction of the letter `S`: `varTgtFirst` of the axiom of
`pentMate₂` along the counit of `a_{u⊗·,t,T}`. -/
theorem pentSq'_isModif_sletter (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (assocNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T))
        (compNat (assocNat (𝟙 u) S (𝟙 t ⊗ₘ 𝟙 T)) (whiskerNatLeft (𝟙 u) (assocInvNat S (𝟙 t) (𝟙 T)))))
      (compNat (whiskerNatRight (assocNat (𝟙 u) S (𝟙 t)) (𝟙 T)) (assocNat (𝟙 u) (S ⊗ₘ 𝟙 t) (𝟙 T)))
      (pentSq' u (z₁ ⊗ z₂) t T).hom (pentSq' u (unitObj B) t T).hom := by
  rw [pentSq'_eq_varTgtFirst, pentSq'_eq_varTgtFirst]
  exact IsModif.varTgtFirst (ε := (assocUnit (u ⊗ unitObj B) t T).symm)
    (ε₁ := (assocUnit (u ⊗ (z₁ ⊗ z₂)) t T).symm) (eN := assocInvNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T))
    (e'N := assocNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T))
    (IsModif.symm (θ := assocUnit (u ⊗ (z₁ ⊗ z₂)) t T) (θ' := assocUnit (u ⊗ unitObj B) t T)
      (assocUnit_isModif (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T)))
    (pentMate₂_isModif_sletter u t T S)

/-- `− ⊗ 𝟙 W` on the inverse square is the inverse of `− ⊗ 𝟙 W` on the square (the twin of `tlComp₂₂_symm`). -/
theorem trComp₂₂_symm {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') (W : B) : trComp₂₂ h.symm W = (trComp₂₂ h W).symm := by
  ext
  simp only [trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- A 2-cell on the lower-left side of a carried square is carried with it (the twin of `postNat_whiskerLeft`,
`postNat_whiskerRight`). -/
theorem postNat_trans_whiskerRight {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (H : C ⥤ᵖ D) {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g g₁ : P ⟶ S} {b : S ⟶ R} (m : a ≫ g' ≅ g ≫ b)
    (φ : g ≅ g₁) :
    postNat H (m ≪≫ whiskerRightIso φ b) = postNat H m ≪≫ whiskerRightIso (H.map₂Iso φ) (H.map b) := by
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Iso.inv_hom_id, Category.comp_id]

/-- `whiskerNatLeft f` of a square whose lower-left side is rewritten by `φ`: the rewriting passes through `⊗` as
`U ⊗ φ` (the twin of `whiskerNatLeft_whiskerRightIso`). -/
theorem whiskerNatLeft_trans_whiskerRightIso {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'}
    {s s₁ : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) (φ : s ≅ s₁) :
    whiskerNatLeft f (n ≪≫ whiskerRightIso φ y) =
      whiskerNatLeft f n ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) φ)) (f ⊗ₘ y) := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, ← postNat_trans_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom,
      CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_snd]
    simp

/-- The square `a_{(f,g,U_{Z⊗W})}` against `a_{(f,g,U_Z ⊗ U_W)}`: the unit constraint `ι_{Z,W}` of the third strand
passes through `assocNat` (`assocNat_natural₃` at `ι_{Z,W}`). -/
theorem assocNat_tensorIdRight_third {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    whiskerRightIso (tensorIdRight (f ⊗ₘ g) Z W) (assoc X' Y' (Z ⊗ W)) ≪≫ assocNat f g (𝟙 (Z ⊗ W)) =
      assocNat f g (𝟙 Z ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso (assoc X Y (Z ⊗ W)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight g Z W))) := by
  ext
  have h := assocNat_natural₃ f g ((tensorFun B).mapId (Z, W)).hom
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tensorIdRight, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact h

/-- The S-direction squares of C2 with the primed letters (`sqLeft`, `a_{(U_u,S,U_{t⊗T})}`, `tensorIdRight`) are the
unprimed ones of `pentSq'_isModif_sletter`. -/
theorem sletter_squares_eq (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    compNat (sqLeft t T (𝟙 u ⊗ₘ S)).symm
        (compNat (assocNat (𝟙 u) S (𝟙 (t ⊗ T)))
          (tlComp₂₂ u ((assocInvNat S (𝟙 t) (𝟙 T)).symm ≪≫
            whiskerRightIso (tensorIdRight S t T) (assocInv (z₁ ⊗ z₂) t T))).symm) =
      compNat (assocNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T))
        (compNat (assocNat (𝟙 u) S (𝟙 t ⊗ₘ 𝟙 T)) (whiskerNatLeft (𝟙 u) (assocInvNat S (𝟙 t) (𝟙 T)))) := by
  have e₀ : (sqLeft t T (𝟙 u ⊗ₘ S)).symm =
      assocNat (𝟙 u ⊗ₘ S) (𝟙 t) (𝟙 T) ≪≫
        whiskerLeftIso (assoc (u ⊗ unitObj B) t T) (tensorIdRight (𝟙 u ⊗ₘ S) t T) := by
    ext; simp [sqLeft]
  have e₁ : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 u)) (tensorIdRight S t T)))
        (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T) ≪≫
      (tlComp₂₂ u ((assocInvNat S (𝟙 t) (𝟙 T)).symm ≪≫
        whiskerRightIso (tensorIdRight S t T) (assocInv (z₁ ⊗ z₂) t T))).symm =
      whiskerNatLeft (𝟙 u) (assocInvNat S (𝟙 t) (𝟙 T)) := by
    rw [tlComp₂₂_eq_whiskerNatLeft, whiskerNatLeft_trans_whiskerRightIso, Iso.trans_symm, ← Iso.trans_assoc,
      Iso.self_symm_id, Iso.refl_trans, whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat,
      MonoidalBicategory.postNat_symm]
    congr 1
    ext; simp [unitors_equal, unitors_inv_equal]
  rw [e₀, compNat_conj_middle, compNat_whiskerRight, assocNat_tensorIdRight_third, compNat_conj_middle, e₁]

/-! Generic helpers for `stageIII_sletter` (C3). -/

/-- (G2) Whiskering the doubly mated square `varSrcFirst ε (α⁻¹ ≪≫ varTgtLast η Θ) : W ≫ f' ≅ e' ≫ b` by `e` and reading
it through the left triangle of `(η₁, ε)`: `Θ ▷ f'`, `η⁻¹`, then `η₁` inserted. -/
theorem _root_.Cattrace.whiskerLeft_varSrcFirst_varTgtLast {C : Type*} [Bicategory C] {Q₀ Q₁ Q₃ Q₄ : C} {e : Q₀ ⟶ Q₁} {e' : Q₁ ⟶ Q₀} {W : Q₁ ⟶ Q₃}
    {b : Q₀ ⟶ Q₄} {f : Q₄ ⟶ Q₃} {f' : Q₃ ⟶ Q₄} (Θ : e ≫ W ≅ b ≫ f) (η : 𝟙 Q₄ ≅ f ≫ f')
    (η₁ : 𝟙 Q₀ ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Q₁)
    (tri : η₁.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    e ◁ (varSrcFirst ε ((α_ e W f').symm ≪≫ varTgtLast η Θ)).hom =
      (α_ e W f').inv ≫ Θ.hom ▷ f' ≫ (α_ b f f').hom ≫ b ◁ η.inv ≫ (ρ_ b).hom ≫ (λ_ b).inv ≫
        η₁.hom ▷ b ≫ (α_ e e' b).hom := by
  have hε : e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η₁.hom ▷ e ≫ (α_ e e' e).hom := by
    rw [← cancel_mono (e ◁ ε.hom), whiskerLeft_inv_hom]
    simp only [Category.assoc]
    rw [tri]
    simp
  calc e ◁ (varSrcFirst ε ((α_ e W f').symm ≪≫ varTgtLast η Θ)).hom
      = 𝟙 _ ⊗≫ (e ◁ ε.inv) ▷ (W ≫ f') ⊗≫
          (e ≫ e') ◁ ((α_ e W f').inv ≫ Θ.hom ▷ f' ≫ (α_ b f f').hom ≫ b ◁ η.inv ≫ (ρ_ b).hom) ⊗≫ 𝟙 _ := by
        simp only [varSrcFirst, varTgtLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (η₁.hom ▷ (e ≫ (W ≫ f')) ≫
          (e ≫ e') ◁ ((α_ e W f').inv ≫ Θ.hom ▷ f' ≫ (α_ b f f').hom ≫ b ◁ η.inv ≫ (ρ_ b).hom)) ⊗≫ 𝟙 _ := by
        rw [hε]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Q₀ ◁ ((α_ e W f').inv ≫ Θ.hom ▷ f' ≫ (α_ b f f').hom ≫ b ◁ η.inv ≫ (ρ_ b).hom) ≫
          η₁.hom ▷ b) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = (α_ e W f').inv ≫ Θ.hom ▷ f' ≫ (α_ b f f').hom ≫ b ◁ η.inv ≫ (ρ_ b).hom ≫ (λ_ b).inv ≫
        η₁.hom ▷ b ≫ (α_ e e' b).hom := by
        bicategory

/-- A modification whose lower move is whiskered by the first letter `s₁` of the lower sides, read with the connector
extended by `s₁` (the associator absorbed into the squares). -/
theorem _root_.Cattrace.IsModif.ofWhiskerLeft {C : Type*} [Bicategory C] {P Q Q' R S : C} {x : P ⟶ Q} {s₁ : Q ⟶ Q'} {s s' : Q' ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ (s₁ ≫ s) ≅ t ≫ y} {n' : x ≫ (s₁ ≫ s') ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif n n' (s₁ ◁ θ) θ') : IsModif (α_ x s₁ s ≪≫ n) (α_ x s₁ s' ≪≫ n') θ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, Category.assoc]
  rw [associator_naturality_right_assoc, h]

/-- (G) The pentagon cube unfolded along one `S`-square: from the rotated axiom `h` (squares `M₁s ; Θ⁻¹` and
`Θ'⁻¹ ; Ns`, moves `M₂`, `N₁`), the unit axiom `hU` of the mate `M₂'` of `M₂` and the left triangle `tri` of the first
letter `b₁`, the modification between the padded single square `M₁s` and the pasting `Θ'⁻¹ ; Ns ; pentSq''`-shape with
moves `M₂'⁻¹`, `N₁` (the shape of `stageIII_sletter`). -/
theorem _root_.Cattrace.IsModif.cubeUnfold {C : Type*} [Bicategory C] {P₀ P₁ P₃ P₄ Q₀ Q₁ Q₃ Q₄ : C}
    {a₄ : P₀ ⟶ P₄} {a₅ : P₄ ⟶ P₃} {a₅' : P₃ ⟶ P₄} {a₁ : P₀ ⟶ P₁} {V : P₁ ⟶ P₃}
    {b₄ : Q₀ ⟶ Q₄} {b₅ : Q₄ ⟶ Q₃} {b₅' : Q₃ ⟶ Q₄} {b₁ : Q₀ ⟶ Q₁} {b₁' : Q₁ ⟶ Q₀} {W : Q₁ ⟶ Q₃}
    {L : P₀ ⟶ Q₀} {L' : P₄ ⟶ Q₄} {L'' : P₁ ⟶ Q₁} {R : P₃ ⟶ Q₃}
    (M₁s : a₄ ≫ L' ≅ L ≫ b₄) (Θ : b₁ ≫ W ≅ b₄ ≫ b₅) (Θ' : a₁ ≫ V ≅ a₄ ≫ a₅) (Ns : V ≫ R ≅ L'' ≫ W)
    (M₂ : L' ≫ b₅ ≅ a₅ ≫ R) (M₂' : R ≫ b₅' ≅ a₅' ≫ L') (N₁ : L ≫ b₁ ≅ a₁ ≫ L'')
    (η₅ : 𝟙 Q₄ ≅ b₅ ≫ b₅') (η₅' : 𝟙 P₄ ≅ a₅ ≫ a₅') (η₁ : 𝟙 Q₀ ≅ b₁ ≫ b₁') (ε₁ : b₁' ≫ b₁ ≅ 𝟙 Q₁)
    (hU : IsModif (idNat L') (compNat M₂ M₂') η₅.hom η₅'.hom)
    (tri : η₁.hom ▷ b₁ ≫ (α_ b₁ b₁' b₁).hom ≫ b₁ ◁ ε₁.hom = (λ_ b₁).hom ≫ (ρ_ b₁).inv)
    (h : IsModif (compNat M₁s Θ.symm) (compNat Θ'.symm Ns) M₂.hom N₁.hom) :
    IsModif
      (α_ _ _ _ ≪≫ whiskerLeftIso a₄ ((α_ _ _ _).symm ≪≫ whiskerRightIso η₅'.symm _ ≪≫ λ_ _) ≪≫ M₁s ≪≫
        whiskerLeftIso L ((λ_ _).symm ≪≫ whiskerRightIso η₁ _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm)
      (whiskerLeftIso _ (λ_ _).symm ≪≫
        compNat (ρ_ _ ≪≫ Θ'.symm)
          (compNat Ns (Cattrace.varSrcFirst ε₁ ((α_ b₁ W b₅').symm ≪≫ Cattrace.varTgtLast η₅ Θ) ≪≫ (λ_ _).symm)) ≪≫
        whiskerRightIso (whiskerLeftIso _ (ρ_ _)) _)
      M₂'.inv N₁.hom := by
  have hG := whiskerLeft_varSrcFirst_varTgtLast Θ η₅ η₁ ε₁ tri
  set pS := Cattrace.varSrcFirst ε₁ ((α_ b₁ W b₅').symm ≪≫ Cattrace.varTgtLast η₅ Θ) with hpS
  -- the lower move, solved from the unit axiom of the mate
  have hU' := hU
  unfold IsModif at hU'
  simp only [compNat_hom, idNat_hom, Category.assoc] at hU'
  have hmove : (α_ a₅ a₅' L').inv ≫ η₅'.inv ▷ L' ≫ (λ_ L').hom ≫ (ρ_ L').inv ≫ L' ◁ η₅.hom ≫ (α_ L' b₅ b₅').inv ≫
      M₂.hom ▷ b₅' ≫ (α_ a₅ R b₅').hom = a₅ ◁ M₂'.inv := by
    rw [← cancel_mono (a₅ ◁ M₂'.hom ≫ (α_ a₅ a₅' L').inv)]
    simp only [Category.assoc]
    rw [hU']
    simp
  -- (K₁) inserting the units of `a₅` and `b₅`, and un-mating the first letter of the mated pentagon
  have K₁ : IsModif
      (whiskerLeftIso a₄ ((α_ _ _ _).symm ≪≫ whiskerRightIso η₅'.symm _ ≪≫ λ_ _) ≪≫ M₁s ≪≫
        whiskerLeftIso L ((λ_ _).symm ≪≫ whiskerRightIso η₁ _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm)
      (compNat (compNat M₁s Θ.symm) (pS ≪≫ (λ_ _).symm))
      ((α_ a₅ a₅' L').inv ≫ η₅'.inv ▷ L' ≫ (λ_ L').hom ≫ (ρ_ L').inv ≫ L' ◁ η₅.hom ≫ (α_ L' b₅ b₅').inv)
      (ρ_ (L ≫ b₁)).inv := by
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    trans (𝟙 _ ⊗≫ a₄ ◁ (η₅'.inv ▷ L') ⊗≫ M₁s.hom ▷ 𝟙 _ ⊗≫
        L ◁ ((ρ_ b₄).hom ≫ (λ_ b₄).inv ≫ η₁.hom ▷ b₄ ≫ (α_ b₁ b₁' b₄).hom) ⊗≫ 𝟙 _)
    · calc _ = 𝟙 _ ⊗≫ a₄ ◁ (η₅'.inv ▷ L') ⊗≫ ((a₄ ≫ L') ◁ η₅.hom ≫ M₁s.hom ▷ (b₅ ≫ b₅')) ⊗≫
              L ◁ (Θ.inv ▷ b₅') ⊗≫ (L ≫ b₁) ◁ pS.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ a₄ ◁ (η₅'.inv ▷ L') ⊗≫ (M₁s.hom ▷ 𝟙 _ ≫ (L ≫ b₄) ◁ η₅.hom) ⊗≫
              L ◁ (Θ.inv ▷ b₅') ⊗≫ (L ≫ b₁) ◁ pS.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
        _ = 𝟙 _ ⊗≫ a₄ ◁ (η₅'.inv ▷ L') ⊗≫ M₁s.hom ▷ 𝟙 _ ⊗≫
              L ◁ (b₄ ◁ η₅.hom ≫ (α_ b₄ b₅ b₅').inv ≫ Θ.inv ▷ b₅' ≫ (α_ b₁ W b₅').hom ≫ b₁ ◁ pS.hom) ⊗≫ 𝟙 _ := by
            bicategory
        _ = 𝟙 _ ⊗≫ a₄ ◁ (η₅'.inv ▷ L') ⊗≫ M₁s.hom ▷ 𝟙 _ ⊗≫
              L ◁ ((ρ_ b₄).hom ≫ (λ_ b₄).inv ≫ η₁.hom ▷ b₄ ≫ (α_ b₁ b₁' b₄).hom) ⊗≫ 𝟙 _ := by
            rw [hG]
            simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
              whiskerLeft_hom_inv_assoc]
    · bicategory
  -- (K₂) the rotated axiom, whiskered by the mated pentagon
  have K₂ := h.whiskerRight (pS ≪≫ (λ_ _).symm)
  -- (K₃) reassociation into the shape of `sqC3after`
  have K₃ : IsModif (compNat (compNat Θ'.symm Ns) (pS ≪≫ (λ_ _).symm))
      ((α_ a₄ a₅ (R ≫ b₅')).symm ≪≫ (whiskerLeftIso _ (λ_ _).symm ≪≫
        compNat (ρ_ _ ≪≫ Θ'.symm) (compNat Ns (pS ≪≫ (λ_ _).symm)) ≪≫
        whiskerRightIso (whiskerLeftIso _ (ρ_ _)) _))
      (α_ a₅ R b₅').hom (ρ_ (a₁ ≫ L'')).hom := by
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    bicategory
  have K := K₁.comp (K₂.comp K₃)
  simp only [Category.assoc] at K
  rw [hmove] at K
  have hN : (ρ_ (L ≫ b₁)).inv ≫ N₁.hom ▷ 𝟙 Q₁ ≫ (ρ_ (a₁ ≫ L'')).hom = N₁.hom := by simp
  rw [hN] at K
  have K' := IsModif.ofWhiskerLeft K
  rw [Iso.self_symm_id_assoc] at K'
  exact K'

end G2SletterHelpers

/-- **(C2) The `S`-letter between the two pentagon squares: the pentagon modification at `(U_u, S, U_t, U_T)` in
square form.** Below (the strand side): `a•_{I,t,T}` past `(S ⊗ U_t) ⊗ U_T` under `u` (`assocInvNat S U_t U_T`, then
`tensorIdRight S t T`), then `a_{u,I,t⊗T}` past `U_u ⊗ (S ⊗ U_{t⊗T})` (`assocNat U_u S U_{t⊗T}`). Above (the bundle
side): `a_{u,I,t}` past `U_u ⊗ (S ⊗ U_t)` (`assocNat U_u S U_t`), whiskered by `U_T` (`trComp₂₂`). Squares: before,
the pentagon square `pentSq' u I t T` pasted with the square of the letter `S ⊗ U_t` (`sqMid`); after, the square of
the letter `U_u ⊗ S` (`sqLeft`) pasted with `pentSq' u Z t T`.

**Proof route (as proved).** The `S`-direction modification axiom of `pentMate₂` (`pentMate₂_isModif_sletter`: the
`≪⊗≫`-chain of `pentMate₂` through `IsModif.leftUnitor_inv`, `assocCounit_isModif`, `pentagonator_isModif`,
`whiskerLeftEquivCounit_isModif` of `assocUnit_isModif`, junctions by `bicategory`), then `IsModif.varTgtFirst` along
the unit of `a_{u⊗·,t,T}` (`pentSq'_isModif_sletter`, with `pentSq' = varTgtFirst … pentMate₂` by definition). Its squares
are rewritten to `sqLeft`, `a_{(U_u,S,U_{t⊗T})}` and `tlComp₂₂` of the strand's `a•`-square (`sletter_squares_eq`:
`compNat_conj_middle`, `compNat_whiskerRight`, `assocNat_tensorIdRight_third`, `whiskerNatLeft_trans_whiskerRightIso`),
and the axiom is read along the connector `a_{u⊗I,t,T}` by `IsModif.rotate` (pure `compNat` algebra); `trComp₂₂_symm`
and `trComp₂₂_eq_whiskerNatRight` identify the upper move.
-/
theorem stageII_sletter (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (pentSq' u (unitObj B) t T) (sqMid u T (S ⊗ₘ 𝟙 t)))
      (compNat (sqLeft t T (𝟙 u ⊗ₘ S)) (pentSq' u (z₁ ⊗ z₂) t T))
      (α_ _ _ _ ≪≫ whiskerLeftIso (assoc u (unitObj B) (t ⊗ T))
          (tlComp₂₂ u ((assocInvNat S (𝟙 t) (𝟙 T)).symm ≪≫
            whiskerRightIso (tensorIdRight S t T) (assocInv (z₁ ⊗ z₂) t T))) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 u) S (𝟙 (t ⊗ T))).symm (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T) ≪≫
        α_ _ _ _).hom
      (trComp₂₂ (assocNat (𝟙 u) S (𝟙 t)).symm T).hom := by
  have H := pentSq'_isModif_sletter u t T S
  rw [← sletter_squares_eq] at H
  have R := IsModif.rotate (sqLeft t T (𝟙 u ⊗ₘ S)).symm
    (compNat (assocNat (𝟙 u) S (𝟙 (t ⊗ T)))
      (tlComp₂₂ u ((assocInvNat S (𝟙 t) (𝟙 T)).symm ≪≫
        whiskerRightIso (tensorIdRight S t T) (assocInv (z₁ ⊗ z₂) t T))).symm)
    (whiskerNatRight (assocNat (𝟙 u) S (𝟙 t)) (𝟙 T)) (sqMid u T (S ⊗ₘ 𝟙 t)).symm
    (pentSq' u (z₁ ⊗ z₂) t T) (pentSq' u (unitObj B) t T) H
  have hθ' : (trComp₂₂ (assocNat (𝟙 u) S (𝟙 t)).symm T).hom =
      (whiskerNatRight (assocNat (𝟙 u) S (𝟙 t)) (𝟙 T)).inv := by
    rw [trComp₂₂_symm, trComp₂₂_eq_whiskerNatRight, Iso.symm_hom]
  unfold IsModif at R ⊢
  rw [hθ']
  simp only [Iso.symm_symm_eq] at R
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at R ⊢
  exact R

section StageIII

/-- The unit `𝟙 ≅ (a_{X,Y,Z} ⊗ U_W) ⊙ (a•_{X,Y,Z} ⊗ U_W)` (the unit of `a` whiskered by `U_W`). -/
def assocUnitWhisk (X Y Z W : B) :
    𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ≅ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) :=
  ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).symm ≪≫ trWhisk (assocUnit X Y Z) W ≪≫
    (tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).symm

/-- The pentagonator as the square of the letter `a•_{X,Y,Z⊗W}` (below) against `a•_{X,Y,Z} ⊗ U_W` (above):
`(a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})) ⊙ a•_{X,Y,Z⊗W} ≅ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W}` (first and last letters of the
pentagon mated). -/
def pentSq'' (X Y Z W : B) :
    (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W) ≅
      (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W :=
  (λ_ _).symm ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W).symm _ ≪⊗≫
    whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) (whiskerRightIso (pentagonator X Y Z W) (assocInv X Y (Z ⊗ W))) ≪⊗≫
    whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) (whiskerLeftIso (assoc (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)).symm) ≪⊗≫
    Iso.refl _

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The square before C3: the letters `a•_{I,u,t⊗T} ⊙ ((S ⊗ U_u) ⊗ U_{t⊗T})` (below) against
`(((S ⊗ U_u) ⊗ U_t) ⊗ U_T) ⊙ (a_{Z,u,t} ⊗ U_T)` (above); `sqLeft` of the letter `S ⊗ U_u` with the unit of `a_{I,u,t⊗T}`
cancelled on the left and the unit of `a_{Z,u,t} ⊗ U_W` inserted on the right. -/
def sqC3before :
    (assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)) ≫
        (assocInv (unitObj B) u (t ⊗ T) ≫ ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ T))) ≅
      ((((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T)) ≫
        ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T) ≫ assoc ((z₁ ⊗ z₂) ⊗ u) t T) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (assoc (unitObj B ⊗ u) t T)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (assocUnit (unitObj B) u (t ⊗ T)).symm _ ≪≫ λ_ _) ≪≫
    sqLeft t T (S ⊗ₘ 𝟙 u) ≪≫
    whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (assocUnitWhisk (z₁ ⊗ z₂) u t T) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The square after C3: the letters `(S ⊗ U_{u⊗(t⊗T)}) ⊙ a•_{Z,u,t⊗T}` (below) against
`(a_{I,u,t} ⊗ U_T) ⊙ ((S ⊗ (U_u ⊗ U_t)) ⊗ U_T)` (above): the pentagon `π_{I,u,t,T}`, the square of `S` against
`a_{u,t,T}` (`assocNat S U_{u⊗t} U_T`, `tensorIdRight`, `blockInterchange S a_{u,t,T}`), and `pentSq'' Z u t T`. -/
def sqC3after :
    (assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)) ≫
        ((S ⊗ₘ 𝟙 (u ⊗ (t ⊗ T))) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ T)) ≅
      ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 T)) ≫
        ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T) ≫ assoc ((z₁ ⊗ z₂) ⊗ u) t T) :=
  whiskerLeftIso _ (λ_ _).symm ≪≫
    compNat (ρ_ _ ≪≫ (pentagonator (unitObj B) u t T).symm)
      (compNat
        (squarePaste
          (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T) (tensorIdRight S (u ⊗ t) T).symm ≪≫
            (assocNat S (𝟙 (u ⊗ t)) (𝟙 T)).symm ≪≫
            whiskerRightIso (trWhisk (tensorIdRight S u t).symm T) (assoc (z₁ ⊗ z₂) (u ⊗ t) T))
          (blockInterchange S (assoc u t T)))
        (pentSq'' (z₁ ⊗ z₂) u t T ≪≫ (λ_ _).symm)) ≪≫
    whiskerRightIso (whiskerLeftIso _ (ρ_ _)) _

section G2SletterIIIHelpers

/-! Helpers of the G2 worker for `stageIII_sletter` (C3). -/

/-- `pentSq''` is the double variation of the pentagonator: `varSrcFirst` along the whiskered counit of `a_{X,Y,Z} ⊗ U_W`
of `varTgtLast` along the unit of `a_{X,Y,Z⊗W}`. -/
theorem pentSq''_eq (X Y Z W : B) :
    pentSq'' X Y Z W =
      varSrcFirst (whiskerRightEquivCounit (assocCounit X Y Z) W)
        ((α_ _ _ _).symm ≪≫ varTgtLast (assocUnit X Y (Z ⊗ W)) (pentagonator X Y Z W)) := by
  ext
  simp only [pentSq'', varSrcFirst, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, Category.assoc, whiskerLeft_comp]
  bicategory

/-- The left triangle of the whiskered adjoint equivalence `(a_{X,Y,Z} ⊗ U_W, a•_{X,Y,Z} ⊗ U_W)` with the units of
`sqC3before` (`assocUnitWhisk`) and `pentSq''` (`whiskerRightEquivCounit (assocCounit X Y Z) W`). -/
theorem assocUnitWhisk_left_triangle (X Y Z W : B) :
    (assocUnitWhisk X Y Z W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
  whiskerRightEquiv_left_triangle (assocUnit X Y Z) (assocCounit X Y Z)
    (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj.left_triangle_explicit W

/-- The inverse of `sqLeft`: `a_{(X,U_t,U_T)}` then the unit constraint `tensorIdRight` on the lower-right side. -/
theorem sqLeft_symm_eq {u u' : B} (t T : B) (X : u ⟶ u') :
    (sqLeft t T X).symm = assocNat X (𝟙 t) (𝟙 T) ≪≫ whiskerLeftIso (assoc u t T) (tensorIdRight X t T) := by
  ext; simp [sqLeft]

/-- `⊗` on `(U_k, a ≪≫ b)` is the composite of `⊗` on `(U_k, a)` and `(U_k, b)` (the second-slot twin of
`map₂Iso_prod_trans`). -/
theorem map₂Iso_refl_prod_trans {X X' Y Y' : B} (k : X ⟶ X') {f g h : Y ⟶ Y'} (a : f ≅ g) (b : g ≅ h) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl k) (a ≪≫ b) : (k ×ₘ f) ≅ (k ×ₘ h)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl k) a : (k ×ₘ f) ≅ (k ×ₘ g)) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl k) b : (k ×ₘ g) ≅ (k ×ₘ h)) := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- The square `a_{(f,U_{Y⊗Z},h)}` against `a_{(f,U_Y ⊗ U_Z,h)}`: the unit constraint `ι_{Y,Z}` of the middle strand
passes through `assocNat` (`assocNat_natural` at `(𝟙, ι_{Y,Z}, 𝟙)`; the second-slot twin of `assocNat_tensorIdRight_third`). -/
theorem assocNat_tensorIdLeft_second {X X' W W' : B} (f : X ⟶ X') (Y Z : B) (h : W ⟶ W') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Y Z) (Iso.refl h))) (assoc X' (Y ⊗ Z) W') ≪≫
        assocNat f (𝟙 (Y ⊗ Z)) h =
      assocNat f (𝟙 Y ⊗ₘ 𝟙 Z) h ≪≫
        whiskerLeftIso (assoc X (Y ⊗ Z) W) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdLeft Y Z h))) := by
  ext
  have e := assocNat_natural (𝟙 f) ((tensorFun B).mapId (Y, Z)).hom (𝟙 h)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tensorIdRight, tensorIdLeft,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact e

/-- `whiskerNatLeft f` of the unit square `a_{(U_X,U_Y,U_Z)}` is `blockInterchange f a_{X,Y,Z}`⁻¹ between the nested
unit constraints (`assocNat_id_id_id`; the instance of FuseLift's `whiskerNatLeft_unitSwapIso'`). -/
theorem whiskerNatLeft_assocNat_id {X' X'' : B} (f : X' ⟶ X'') (X Y Z : B) :
    whiskerNatLeft f (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)))) (𝟙 X'' ⊗ₘ assoc X Y Z) ≪≫
        (blockInterchange f (assoc X Y Z)).symm ≪≫
        whiskerLeftIso (𝟙 X' ⊗ₘ assoc X Y Z) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)).symm)) := by
  rw [assocNat_id_id_id, whiskerNatLeft_eq_postNat, blockInterchange_eq_postNat, postNat_symm', postNat_whiskerLeft,
    postNat_whiskerRight]
  congr 1
  ext
  all_goals simp [unitSwapIso]

/-- The source pasting of the pentagon axiom at `(S, U_u, U_t, U_T)` with the letters of `sqC3after`: the squares of
`squarePaste` in `sqC3after` (inverted) are `a_{(S,U_u⊗U_t,U_T)}` and `U_S ⊗ a_{(U_u,U_t,U_T)}` with the unit
constraint `S ⊗ ι` moved to the lower-right end. -/
theorem sletterIII_src_eq :
    compNat (whiskerNatRight (assocNat S (𝟙 u) (𝟙 t)) (𝟙 T))
        (compNat (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T) (tensorIdRight S (u ⊗ t) T).symm ≪≫
            (assocNat S (𝟙 (u ⊗ t)) (𝟙 T)).symm ≪≫
            whiskerRightIso (trWhisk (tensorIdRight S u t).symm T) (assoc (z₁ ⊗ z₂) (u ⊗ t) T)).symm
          (blockInterchange S (assoc u t T)).symm) =
      pentSrcNat S (𝟙 u) (𝟙 t) (𝟙 T) ≪≫ whiskerLeftIso (pentSrc (unitObj B) u t T)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl S)
          (tlWhisk u ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (u, t ⊗ T)))) := by
  have eP : (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T) (tensorIdRight S (u ⊗ t) T).symm ≪≫
        (assocNat S (𝟙 (u ⊗ t)) (𝟙 T)).symm ≪≫
        whiskerRightIso (trWhisk (tensorIdRight S u t).symm T) (assoc (z₁ ⊗ z₂) (u ⊗ t) T)).symm =
      assocNat S (𝟙 u ⊗ₘ 𝟙 t) (𝟙 T) ≪≫ whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl S)
          (tensorIdLeft u t (𝟙 T) ≪≫ (tensorFun B).mapId (u ⊗ t, T)))) := by
    rw [map₂Iso_refl_prod_trans, whiskerLeftIso_trans', ← Iso.trans_assoc (assocNat S (𝟙 u ⊗ₘ 𝟙 t) (𝟙 T)),
      ← assocNat_tensorIdLeft_second]
    ext
    simp [trWhisk, tensorIdRight]
  have hsym : (tensorFun B).map₂Iso (Iso.prod (Iso.refl S)
        (tlWhisk u ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (u, t ⊗ T)).symm :
          (S ×ₘ 𝟙 (u ⊗ (t ⊗ T))) ≅ (S ×ₘ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)))) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl S)
        (tlWhisk u ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (u, t ⊗ T)) :
          (S ×ₘ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))) ≅ (S ×ₘ 𝟙 (u ⊗ (t ⊗ T))))).symm := Iso.ext rfl
  rw [eP, compNat_conj_middle, pentSrcNat, compNat_whiskerLeft, compNat_whiskerLeft, whiskerNatLeft_assocNat_id, hsym]
  simp only [Iso.trans_assoc]
  rw [whiskerLeftIso_symm_self, Iso.trans_refl]

/-- The target pasting of the pentagon axiom at `(S, U_u, U_t, U_T)` with the letters of `sqC3before` and of the
move below: `sqLeft` and `a_{(S,U_u,U_{t⊗T})}` with `tensorIdRight S u (t⊗T)`, the unit constraint `S ⊗ ι` moved to
the lower-right end. -/
theorem sletterIII_tgt_eq :
    compNat (sqLeft t T (S ⊗ₘ 𝟙 u)).symm
        (assocNat S (𝟙 u) (𝟙 (t ⊗ T)) ≪≫
          whiskerLeftIso (assoc (unitObj B) u (t ⊗ T)) (tensorIdRight S u (t ⊗ T))) =
      pentTgtNat S (𝟙 u) (𝟙 t) (𝟙 T) ≪≫ whiskerLeftIso (pentTgt (unitObj B) u t T)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl S)
          (tlWhisk u ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (u, t ⊗ T)))) := by
  rw [sqLeft_symm_eq, compNat_conj_middle, ← Iso.trans_assoc, assocNat_tensorIdRight_third, pentTgtNat,
    compNat_whiskerLeft, Iso.trans_assoc, ← whiskerLeftIso_trans']
  simp only [tensorIdRight]
  rw [← map₂Iso_refl_prod_trans]

end G2SletterIIIHelpers

/-- **(C3) The `S`-letter after the jump under `u`: the pentagon modification at `(S, U_u, U_t, U_T)` in square
form.** Below: `a•_{I,u,t⊗T}` past `(S ⊗ U_u) ⊗ U_{t⊗T}` (`assocInvNat S U_u U_{t⊗T}`, then `tensorIdRight S u (t⊗T)`).
Above: `a_{Z,u,t}` past `(S ⊗ U_u) ⊗ U_t`, whiskered by `U_T` (`whiskerNatRight (assocNat S U_u U_t) U_T`, the middle
cell of the whiskered `jumpOf` of `jumpUnderCellSplit`).
**Proof route (as proved).** `pentagonator_isModif S (𝟙 u) (𝟙 t) (𝟙 T)` with its lower-right letter rewritten to
`S ⊗ U_{u⊗(t⊗T)}` (`IsModif.postWhisker`); its pastings are those of `sqLeft`, `squarePaste` (inverted) and the move
below (`sletterIII_src_eq`, `sletterIII_tgt_eq`: `compNat_conj_middle`, `compNat_whiskerLeft`, `assocNat_natural` at
`ι_{u,t}`, `assocNat_tensorIdRight_third`, `assocNat_id_id_id` with `whiskerNatLeft_assocNat_id` for `blockInterchange`).
Read along the connectors by `IsModif.rotate` (of the `.symm`), then `IsModif.cubeUnfold` (generic): the lower move is
mated through the unit axiom `assocUnit_isModif S U_u U_{t⊗T}`, `pentSq''` is `varSrcFirst` of `varTgtLast` of the
pentagonator (`pentSq''_eq`) and is un-mated through the left triangle of `(a_{Z,u,t} ⊗ U_T) ⊣ (a•_{Z,u,t} ⊗ U_T)`
(`assocUnitWhisk_left_triangle`, from `whiskerRightEquiv_left_triangle`); the rest is coherence (`bicategory`) and one
whisker exchange.
-/
theorem stageIII_sletter :
    IsModif (sqC3before u t T S) (sqC3after u t T S)
      ((assocInvNat S (𝟙 u) (𝟙 (t ⊗ T))).symm ≪≫
        whiskerRightIso (tensorIdRight S u (t ⊗ T)) (assocInv (z₁ ⊗ z₂) u (t ⊗ T))).hom
      (whiskerNatRight (assocNat S (𝟙 u) (𝟙 t)) (𝟙 T)).hom := by
  -- the pentagon axiom at `(S, U_u, U_t, U_T)` with the primed letters
  have P := IsModif.postWhisker (pentagonator_isModif S (𝟙 u) (𝟙 t) (𝟙 T))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl S)
      (tlWhisk u ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (u, t ⊗ T))))
  rw [← sletterIII_src_eq, ← sletterIII_tgt_eq] at P
  -- rotated: read along the connectors
  have R := IsModif.symm
    (θ := (assocNat S (𝟙 u) (𝟙 (t ⊗ T)) ≪≫
      whiskerLeftIso (assoc (unitObj B) u (t ⊗ T)) (tensorIdRight S u (t ⊗ T))).symm)
    (θ' := (whiskerNatRight (assocNat S (𝟙 u) (𝟙 t)) (𝟙 T)).symm)
    (IsModif.rotate _ _ _ _ (pentagonator (z₁ ⊗ z₂) u t T).symm (pentagonator (unitObj B) u t T).symm
      (IsModif.symm (θ := pentagonator (z₁ ⊗ z₂) u t T) (θ' := pentagonator (unitObj B) u t T) P))
  simp only [Iso.symm_symm_eq, Iso.symm_inv] at R
  have hsp : squarePaste (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T) (tensorIdRight S (u ⊗ t) T).symm ≪≫
        (assocNat S (𝟙 (u ⊗ t)) (𝟙 T)).symm ≪≫
        whiskerRightIso (trWhisk (tensorIdRight S u t).symm T) (assoc (z₁ ⊗ z₂) (u ⊗ t) T))
      (blockInterchange S (assoc u t T)) =
      (compNat (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T) (tensorIdRight S (u ⊗ t) T).symm ≪≫
          (assocNat S (𝟙 (u ⊗ t)) (𝟙 T)).symm ≪≫
          whiskerRightIso (trWhisk (tensorIdRight S u t).symm T) (assoc (z₁ ⊗ z₂) (u ⊗ t) T)).symm
        (blockInterchange S (assoc u t T)).symm).symm := by
    ext
    simp only [squarePaste, compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rw [← hsp] at R
  -- the unit axiom of the mate of `a_{(S,U_u,U_{t⊗T})}`
  have hU : IsModif (idNat ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ T)))
      (compNat (assocNat S (𝟙 u) (𝟙 (t ⊗ T)) ≪≫
          whiskerLeftIso (assoc (unitObj B) u (t ⊗ T)) (tensorIdRight S u (t ⊗ T)))
        ((assocInvNat S (𝟙 u) (𝟙 (t ⊗ T))).symm ≪≫
          whiskerRightIso (tensorIdRight S u (t ⊗ T)) (assocInv (z₁ ⊗ z₂) u (t ⊗ T))).symm)
      (assocUnit (z₁ ⊗ z₂) u (t ⊗ T)).hom (assocUnit (unitObj B) u (t ⊗ T)).hom := by
    have e : compNat (assocNat S (𝟙 u) (𝟙 (t ⊗ T)) ≪≫
          whiskerLeftIso (assoc (unitObj B) u (t ⊗ T)) (tensorIdRight S u (t ⊗ T)))
        ((assocInvNat S (𝟙 u) (𝟙 (t ⊗ T))).symm ≪≫
          whiskerRightIso (tensorIdRight S u (t ⊗ T)) (assocInv (z₁ ⊗ z₂) u (t ⊗ T))).symm =
        compNat (assocNat S (𝟙 u) (𝟙 (t ⊗ T))) (assocInvNat S (𝟙 u) (𝟙 (t ⊗ T))) := by
      rw [Iso.trans_symm, Iso.symm_symm_eq, compNat_conj_middle, ← Iso.trans_assoc, Iso.self_symm_id,
        Iso.refl_trans]
    rw [e]
    exact assocUnit_isModif S (𝟙 u) (𝟙 (t ⊗ T))
  have C := IsModif.cubeUnfold (sqLeft t T (S ⊗ₘ 𝟙 u)) (pentagonator (z₁ ⊗ z₂) u t T)
    (pentagonator (unitObj B) u t T) _ _ _ _ (assocUnit (z₁ ⊗ z₂) u (t ⊗ T)) (assocUnit (unitObj B) u (t ⊗ T))
    (assocUnitWhisk (z₁ ⊗ z₂) u t T) (whiskerRightEquivCounit (assocCounit (z₁ ⊗ z₂) u t) T) hU
    (assocUnitWhisk_left_triangle (z₁ ⊗ z₂) u t T) R
  unfold sqC3before sqC3after
  rw [pentSq''_eq]
  exact C

end StageIII


section G2Helpers
/-! Helpers delivered by G2 for `stageII_prepAssoc` (C1core): the tensor-form distributors of
`(tensorFun C).map₂ (− ×ₘ 𝟙 (𝟙 W))` (the pseudofunctor axioms of `tensorRight W` with every cell written in
tensor form, under `MonoidalBicategoryStruct` only: the two unitor distributors missing from JumpBundle's `map₂_prod_id_*`, whose other five
(`comp`, `whiskerLeft`, `whiskerRight`, `associator_hom`, `associator_inv`), now under `MonoidalBicategory`, `prepAssoc_core`
uses from the library), the triangle identity of `a ⊣ a•`
solved for the unit, the mate `assocInvNat⁻¹` against the inverse counits, and the unpacking of
`whiskerNatRight`/`trComp₂₂` at an identity. -/

section Distributors

theorem tensorRightComp_map₂_leftUnitor_inv {C : Type u} [Bicategory.{w, v} C] [MonoidalBicategoryStruct C] (W : C)
    {Y Z : C} (f : Y ⟶ Z) :
    (tensorFun C).map₂ ((λ_ f).inv ×ₘ 𝟙 (𝟙 W)) =
      (λ_ (f ⊗ₘ 𝟙 W)).inv ≫ ((tensorFun C).mapId (Y, W)).inv ▷ (f ⊗ₘ 𝟙 W) ≫ (tensorRightComp (𝟙 Y) f W).hom := by
  have h := Cattrace.Pseudofunctor.map₂_left_unitor_inv (tensorRight W) f
  rw [tensorRight_mapId, tensorRight_mapComp_eq] at h
  exact h

theorem tensorRightComp_map₂_rightUnitor_hom {C : Type u} [Bicategory.{w, v} C] [MonoidalBicategoryStruct C] (W : C)
    {Y Z : C} (f : Y ⟶ Z) :
    (tensorFun C).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f (𝟙 Z) W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ ((tensorFun C).mapId (Z, W)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 W)).hom := by
  have h := (tensorRight W).map₂_right_unitor f
  rw [tensorRight_mapId, tensorRight_mapComp_eq] at h
  exact h

end Distributors

/-- The triangle identity of `a ⊣ a•` solved for the unit: `η ▷ a ≫ α = λ ≫ ρ⁻¹ ≫ a ◁ ε⁻¹`. -/
theorem assocUnit_whiskerRight_assoc_eq (X Y Z : B) :
    (assocUnit X Y Z).hom ▷ assoc X Y Z ≫ (α_ _ _ _).hom =
      (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv ≫ assoc X Y Z ◁ (assocCounit X Y Z).inv := by
  rw [← cancel_mono (assoc X Y Z ◁ (assocCounit X Y Z).hom)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  exact (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj.left_triangle_explicit

/-- The mate `(assocInvNat f g h)⁻¹` against the inverse counits of `a ⊣ a•`:
`G' ◁ ε'⁻¹ ≫ α⁻¹ = ρ ≫ λ⁻¹ ≫ ε⁻¹ ▷ G' ≫ α ≫ a• ◁ (assocNat f g h)⁻¹ ≫ α⁻¹ ≫ (assocInvNat f g h)⁻¹ ▷ a'`
(from `assocInvNat_inv_eq` and the triangle identity). -/
theorem assocInvNat_inv_counit_eq {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
        (α_ (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') (assoc X' Y' Z')).inv =
      (ρ_ (f ⊗ₘ (g ⊗ₘ h))).hom ≫ (λ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫
        (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ (assocInv X Y Z) (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫
        assocInv X Y Z ◁ (assocNat f g h).inv ≫
        (α_ (assocInv X Y Z) ((f ⊗ₘ g) ⊗ₘ h) (assoc X' Y' Z')).inv ≫
        (assocInvNat f g h).inv ▷ assoc X' Y' Z' := by
  have hm : (assocInvNat f g h).inv =
      (ρ_ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h))).inv ≫ (α_ _ _ _).hom ≫
        assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom) ≫
        assocInv X Y Z ◁ (α_ ((f ⊗ₘ g) ⊗ₘ h) (assoc X' Y' Z') (assocInv X' Y' Z')).inv ≫
        assocInv X Y Z ◁ ((assocNat f g h).hom ▷ assocInv X' Y' Z') ≫
        assocInv X Y Z ◁ (α_ (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z')).hom ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')).inv ≫
        (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ≫
        (λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')).hom := by
    rw [assocInvNat_inv_eq]
    bicategory
  rw [hm]
  trans (ρ_ (f ⊗ₘ (g ⊗ₘ h))).hom ≫ (λ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫
      (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ (assocInv X Y Z) (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫
      assocInv X Y Z ◁ (assocNat f g h).inv ≫
      assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ ((λ_ (assoc X' Y' Z')).inv ≫
        (assocUnit X' Y' Z').hom ▷ assoc X' Y' Z' ≫ (α_ (assoc X' Y' Z') (assocInv X' Y' Z') (assoc X' Y' Z')).hom)) ≫
      assocInv X Y Z ◁ (α_ ((f ⊗ₘ g) ⊗ₘ h) (assoc X' Y' Z') (assocInv X' Y' Z' ≫ assoc X' Y' Z')).inv ≫
      assocInv X Y Z ◁ ((assocNat f g h).hom ▷ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ≫
      assocInv X Y Z ◁ (α_ (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z' ≫ assoc X' Y' Z')).hom ≫
      (α_ (assocInv X Y Z) (assoc X Y Z) ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).inv ≫
      (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ≫
      (λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).hom ≫
      (α_ (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') (assoc X' Y' Z')).inv
  swap
  · bicategory
  rw [assocUnit_whiskerRight_assoc_eq]
  trans (ρ_ (f ⊗ₘ (g ⊗ₘ h))).hom ≫ (λ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫
      (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ (assocInv X Y Z) (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫
      assocInv X Y Z ◁ (assocNat f g h).inv ≫
      assocInv X Y Z ◁ (ρ_ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z')).inv ≫
      assocInv X Y Z ◁ ((((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ◁ (assocCounit X' Y' Z').inv ≫
        (assocNat f g h).hom ▷ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ≫
      assocInv X Y Z ◁ (α_ (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z' ≫ assoc X' Y' Z')).hom ≫
      (α_ (assocInv X Y Z) (assoc X Y Z) ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).inv ≫
      (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ≫
      (λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).hom ≫
      (α_ (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') (assoc X' Y' Z')).inv
  swap
  · bicategory
  rw [whisker_exchange (assocNat f g h).hom (assocCounit X' Y' Z').inv]
  trans (ρ_ (f ⊗ₘ (g ⊗ₘ h))).hom ≫ (λ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫
      (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ (assocInv X Y Z) (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫
      assocInv X Y Z ◁ ((assocNat f g h).inv ≫ (assocNat f g h).hom) ≫
      assocInv X Y Z ◁ (ρ_ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)))).inv ≫
      assocInv X Y Z ◁ ((assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ◁ (assocCounit X' Y' Z').inv) ≫
      assocInv X Y Z ◁ (α_ (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z' ≫ assoc X' Y' Z')).hom ≫
      (α_ (assocInv X Y Z) (assoc X Y Z) ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).inv ≫
      (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ≫
      (λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).hom ≫
      (α_ (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') (assoc X' Y' Z')).inv
  swap
  · bicategory
  rw [Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  trans (ρ_ (f ⊗ₘ (g ⊗ₘ h))).hom ≫ (λ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫
      ((assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
        (assocInv X Y Z ≫ assoc X Y Z) ◁ ((ρ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫
          (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv)) ≫
      (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ≫
      (λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ (assocInv X' Y' Z' ≫ assoc X' Y' Z'))).hom ≫
      (α_ (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') (assoc X' Y' Z')).inv
  swap
  · bicategory
  rw [← whisker_exchange (assocCounit X Y Z).inv]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  bicategory

/-- `(whiskerNatRight n (𝟙 W)).inv` unpacked: `tensorRightComp ≫ map₂ (n⁻¹ ×ₘ 𝟙) ≫ tensorRightComp⁻¹`. -/
theorem whiskerNatRight_id_inv (W : B) {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatRight n (𝟙 W)).inv =
      (tensorRightComp s y W).hom ≫ (tensorFun B).map₂ (n.inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp x s' W).inv := by
  rw [← trComp₂₂_eq_whiskerNatRight]
  simp only [trComp₂₂, trWhisk, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc]

/-- `(trComp₂₂ h W).hom` unpacked: `tensorRightComp ≫ map₂ (h ×ₘ 𝟙) ≫ tensorRightComp⁻¹`. -/
theorem trComp₂₂_hom {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≫ b ≅ a' ≫ b')
    (W : B) :
    (trComp₂₂ h W).hom =
      (tensorRightComp a b W).hom ≫ (tensorFun B).map₂ (h.hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp a' b' W).inv := by
  simp only [trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

end G2Helpers

section C1core

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The square of a letter present on the bundle side only (no letter below): `y ⊙ 𝟙 ≅ p ⊙ (q ⊙ y)` from a unit
`𝟙 ≅ p ⊙ q` (the connector absorbs the letter). -/
def sqIdLeft {P Q R : B} (y : P ⟶ R) {p : P ⟶ Q} {q : Q ⟶ P} (η : 𝟙 P ≅ p ≫ q) : y ≫ 𝟙 R ≅ p ≫ (q ≫ y) :=
  ρ_ y ≪≫ (λ_ y).symm ≪≫ whiskerRightIso η y ≪≫ α_ _ _ _

/-- The unit `𝟙 ≅ (a•_{u,t,Z} ⊗ U_T) ⊙ (a_{u,t,Z} ⊗ U_T)` (the counit of `a` whiskered by `U_T`). -/
def assocCounitWhisk (u t Z T : B) :
    𝟙 ((u ⊗ (t ⊗ Z)) ⊗ T) ≅ (assocInv u t Z ⊗ₘ 𝟙 T) ≫ (assoc u t Z ⊗ₘ 𝟙 T) :=
  ((tensorFun B).mapId (u ⊗ (t ⊗ Z), T)).symm ≪≫ trWhisk (assocCounit u t Z).symm T ≪≫
    (tensorRightComp (assocInv u t Z) (assoc u t Z) T).symm

/-- The square of the letter `((U_u ⊗ U_t) ⊗ S) ⊗ U_T` under the bundle, between the two pentagon sources: the
`a_{(U_u,U_t,S)}` square whiskered by `U_T`, pasted with `a_{(U_u, U_t ⊗ S, U_T)}`. -/
abbrev sqMidS' (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :=
  squarePaste (whiskerNatRight (assocNat (𝟙 u) (𝟙 t) S) (𝟙 T)).symm (assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)).symm

/-- The core of (C1core), at the level of `−⊗ U_T` before the outer `assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)` square: the
`tensorRight T`-image of `assocInvNat_inv_counit_eq (𝟙 u) (𝟙 t) S`, with every cell in tensor form. -/
theorem prepAssoc_core (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ◁ (assocCounitWhisk u t (z₁ ⊗ z₂) T).hom ≫
        (α_ ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (assocCounitWhisk u t (unitObj B) T).hom ▷ ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ≫
        (α_ _ _ _).hom ≫
        (assocInv u t (unitObj B) ⊗ₘ 𝟙 T) ◁ (whiskerNatRight (assocNat (𝟙 u) (𝟙 t) S) (𝟙 T)).inv ≫
        (α_ _ _ _).inv ≫ (trComp₂₂ (assocInvNat (𝟙 u) (𝟙 t) S).symm T).hom ▷ (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) := by
  -- the B-level identity, whiskered by `U_T` through `map₂ (− ×ₘ 𝟙 (𝟙 T))`
  have key : (tensorFun B).map₂
      ((((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ◁ (assocCounit u t (z₁ ⊗ z₂)).inv ≫
        (α_ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) (assocInv u t (z₁ ⊗ z₂)) (assoc u t (z₁ ⊗ z₂))).inv) ×ₘ 𝟙 (𝟙 T) :
        (((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ 𝟙 (u ⊗ (t ⊗ (z₁ ⊗ z₂)))) ×ₘ 𝟙 T) ⟶
          ((((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ assocInv u t (z₁ ⊗ z₂)) ≫ assoc u t (z₁ ⊗ z₂)) ×ₘ 𝟙 T))) =
      (tensorFun B).map₂
      ((((ρ_ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S))).hom ≫ (λ_ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S))).inv ≫
        (assocCounit u t (unitObj B)).inv ▷ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ≫
        (α_ (assocInv u t (unitObj B)) (assoc u t (unitObj B)) (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S))).hom ≫
        assocInv u t (unitObj B) ◁ (assocNat (𝟙 u) (𝟙 t) S).inv ≫
        (α_ (assocInv u t (unitObj B)) ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) (assoc u t (z₁ ⊗ z₂))).inv ≫
        (assocInvNat (𝟙 u) (𝟙 t) S).inv ▷ assoc u t (z₁ ⊗ z₂)) ×ₘ 𝟙 (𝟙 T) :
        (((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ 𝟙 (u ⊗ (t ⊗ (z₁ ⊗ z₂)))) ×ₘ 𝟙 T) ⟶
          ((((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ assocInv u t (z₁ ⊗ z₂)) ≫ assoc u t (z₁ ⊗ z₂)) ×ₘ 𝟙 T))) := by
    rw [assocInvNat_inv_counit_eq]
  -- distribute `map₂ (− ×ₘ 𝟙 (𝟙 T))` over the cells (tensor form)
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp] at key
  rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft, BraidedMonoidalBicategory.map₂_prod_id_associator_inv,
    tensorRightComp_map₂_rightUnitor_hom, tensorRightComp_map₂_leftUnitor_inv,
    BraidedMonoidalBicategory.map₂_prod_id_whiskerRight, BraidedMonoidalBicategory.map₂_prod_id_associator_hom,
    BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft, BraidedMonoidalBicategory.map₂_prod_id_associator_inv,
    BraidedMonoidalBicategory.map₂_prod_id_whiskerRight] at key
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at key
  -- conjugate by the outer constraint cells and cancel
  have h2 := congrArg (fun x =>
    ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ◁ ((tensorFun B).mapId (u ⊗ (t ⊗ (z₁ ⊗ z₂)), T)).inv ≫
      (tensorRightComp (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) (𝟙 (u ⊗ (t ⊗ (z₁ ⊗ z₂)))) T).hom ≫ x ≫
      (tensorRightComp ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ≫ assocInv u t (z₁ ⊗ z₂)) (assoc u t (z₁ ⊗ z₂)) T).inv ≫
      (tensorRightComp (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) (assocInv u t (z₁ ⊗ z₂)) T).inv ▷ (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) key
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight,
    Category.comp_id] at h2
  -- the goal, unpacked to the same cells
  rw [whiskerNatRight_id_inv, trComp₂₂_hom, Iso.symm_hom]
  simp only [assocCounitWhisk, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  exact h2

/-- **(C1core) The letter `a•_{u,t,I} ⊗ U_T` past `((U_u ⊗ U_t) ⊗ S) ⊗ U_T`** (`assocInvNat (𝟙 u) (𝟙 t) S` whiskered
by `U_T`, as `trComp₂₂`) against the square of the letter `U_t ⊗ S` (`assocNat (𝟙 u) (𝟙 t) S` whiskered, inside
`sqMidS'`): below only the unitors. Before: the connector-only square of `a•_{u,t,I} ⊗ U_T` (unit of `a_{u,t,I}`
whiskered, `assocCounitWhisk u t I T`) pasted with `sqMidS'`; after: `sqMid (U_t ⊗ S)` = `(assocNat (𝟙 u) (U_t ⊗ S) (𝟙 T)).symm`
pasted with the connector-only square of `a•_{u,t,Z} ⊗ U_T`.

**Proof route (as proved).** After unfolding, the two sides are `coherence ≫ M⁻¹ ≫ core ▷ a_{u,t⊗Z,T} ≫ coherence` with
`M = assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)`; the core `prepAssoc_core` is the `tensorRight T`-image of the `B`-level mate
identity `assocInvNat_inv_counit_eq` (from `assocInvNat_inv_eq` and the triangle identity
`assocUnit_whiskerRight_assoc_eq`), distributed by JumpBundle's `map₂_prod_id_*` lemmas and the two unitor
distributors `tensorRightComp_map₂_leftUnitor_inv`, `tensorRightComp_map₂_rightUnitor_hom`; one whisker exchange moves `M⁻¹`
past the `(u, t, I)` unit.
-/
theorem stageII_prepAssoc (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (compNat (sqIdLeft (assoc u (t ⊗ unitObj B) T) (assocCounitWhisk u t (unitObj B) T)) (sqMidS' u t T S))
      (compNat (sqMid u T (𝟙 t ⊗ₘ S))
        (sqIdLeft (assoc u (t ⊗ (z₁ ⊗ z₂)) T) (assocCounitWhisk u t (z₁ ⊗ z₂) T)))
      ((λ_ _).hom ≫ (ρ_ _).inv) (trComp₂₂ (assocInvNat (𝟙 u) (𝟙 t) S).symm T).hom := by
  unfold IsModif
  simp only [compNat_hom, sqMidS', squarePaste_hom, sqMid, sqIdLeft, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  -- isolate the core (the `(u,t,Z)` unit against `a_{u,t,Z} ⊗ U_T`), whiskered by `a_{u,t⊗Z,T}`
  trans (α_ (assoc u (t ⊗ unitObj B) T) (𝟙 (u ⊗ ((t ⊗ unitObj B) ⊗ T))) (𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T))).inv ≫
      (ρ_ (assoc u (t ⊗ unitObj B) T)).hom ▷ (𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)) ≫
      (assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)).inv ≫
      (ρ_ ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T)).inv ▷ assoc u (t ⊗ (z₁ ⊗ z₂)) T ≫
      (((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ◁ (assocCounitWhisk u t (z₁ ⊗ z₂) T).hom ≫
        (α_ ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).inv) ▷
          assoc u (t ⊗ (z₁ ⊗ z₂)) T ≫
      (α_ (((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)
        (assoc u (t ⊗ (z₁ ⊗ z₂)) T)).hom
  · bicategory
  rw [prepAssoc_core]
  -- move the `assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)` square past the `(u,t,I)` unit (interchange)
  trans (α_ (assoc u (t ⊗ unitObj B) T) (𝟙 (u ⊗ ((t ⊗ unitObj B) ⊗ T))) (𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T))).inv ≫
      (ρ_ (assoc u (t ⊗ unitObj B) T)).hom ▷ (𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)) ≫
      (λ_ (assoc u (t ⊗ unitObj B) T ≫ (𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)))).inv ≫
      (𝟙 ((u ⊗ (t ⊗ unitObj B)) ⊗ T) ◁ (assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)).inv ≫
        (assocCounitWhisk u t (unitObj B) T).hom ▷ (((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ≫ assoc u (t ⊗ (z₁ ⊗ z₂)) T)) ≫
      (α_ ((assocInv u t (unitObj B) ⊗ₘ 𝟙 T) ≫ (assoc u t (unitObj B) ⊗ₘ 𝟙 T)) ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T)
        (assoc u (t ⊗ (z₁ ⊗ z₂)) T)).inv ≫
      (α_ (assocInv u t (unitObj B) ⊗ₘ 𝟙 T) (assoc u t (unitObj B) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T)).hom ▷
          assoc u (t ⊗ (z₁ ⊗ z₂)) T ≫
      ((assocInv u t (unitObj B) ⊗ₘ 𝟙 T) ◁ (whiskerNatRight (assocNat (𝟙 u) (𝟙 t) S) (𝟙 T)).inv) ▷
          assoc u (t ⊗ (z₁ ⊗ z₂)) T ≫
      (α_ (assocInv u t (unitObj B) ⊗ₘ 𝟙 T) (((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ⊗ₘ 𝟙 T) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).inv ▷
          assoc u (t ⊗ (z₁ ⊗ z₂)) T ≫
      ((trComp₂₂ (assocInvNat (𝟙 u) (𝟙 t) S).symm T).hom ▷ (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ▷
          assoc u (t ⊗ (z₁ ⊗ z₂)) T ≫
      (α_ (((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)) ⊗ₘ 𝟙 T) ≫ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) (assoc u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)
        (assoc u (t ⊗ (z₁ ⊗ z₂)) T)).hom
  · bicategory
  rw [whisker_exchange (assocCounitWhisk u t (unitObj B) T).hom (assocNat (𝟙 u) (𝟙 t ⊗ₘ S) (𝟙 T)).inv]
  bicategory


/-- The left triangle identity of `a ⊣ a•` whiskered by `U_T`, with the units
`whiskerRightEquivCounit (assocUnit X Y Z).symm T : (a ⊗ U_T) ≫ (a• ⊗ U_T) ≅ 𝟙` and
`whiskerRightEquivCounit (assocCounit X Y Z) T : (a• ⊗ U_T) ≫ (a ⊗ U_T) ≅ 𝟙` (used by C1core).
**Route (as proved).** The triangle identity of `(a ⊗ U_T) ⊣ (a• ⊗ U_T)`, the image of `a ⊣ a•` under
`Pseudofunctor.mapAdjunction (tensorRight T)`, whose unit and counit are the two whiskered cells; closed by
`Adjunction.left_triangle_explicit` (AdjunctionTriangle).
-/
theorem assoc_left_triangle_whisk (X Y Z T : B) :
    (whiskerRightEquivCounit (assocUnit X Y Z).symm T).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 T) ≫ (α_ _ _ _).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 T) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) T).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  -- `(a ⊗ U_T) ⊣ (a• ⊗ U_T)` is the image of `a ⊣ a•` under the pseudofunctor `− ⊗ T`
  -- (`Pseudofunctor.mapAdjunction`), whose unit and counit are exactly the two whiskered cells of the
  -- statement; the triangle identity is `left_triangle_explicit` (AdjunctionTriangle) of that adjunction.
  have hu : (whiskerRightEquivCounit (assocUnit X Y Z).symm T).inv =
      ((tensorRight T).mapAdjunction (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj).unit := by
    rw [Pseudofunctor.mapAdjunction_unit, tensorRight_mapId, tensorRight_mapComp_eq]
    simp only [whiskerRightEquivCounit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.symm_hom, Iso.refl_inv, Category.assoc]
    rfl
  have hc : (whiskerRightEquivCounit (assocCounit X Y Z) T).hom =
      ((tensorRight T).mapAdjunction (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj).counit := by
    rw [Pseudofunctor.mapAdjunction_counit, tensorRight_mapId, tensorRight_mapComp_eq]
    simp only [whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom]
    rfl
  rw [hu, hc]
  exact ((tensorRight T).mapAdjunction (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj).left_triangle_explicit

end C1core

end
end MonoidalBicategory
end Cattrace
