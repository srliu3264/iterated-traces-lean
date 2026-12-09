import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.SlideGen

/-!
# The slide letter: conjugated squares and the telescoping of the station bridges (generic)

Node `lem_xi_core_L_s1_slot_eq`, side (U), letter 1 (the slide), G1 worker.

The five letter lemmas of `SlideGen` read each pasted square of the hole word as G4's piece between two station bridges.
Here: the generic algebra of such *conjugated squares* (`xcLS1_u_conjSq`), their pasting (`xcLS1_u_compNat_conjSq`), the
five letter lemmas restated in that form, and the two generic bookkeeping facts the d-instance needs (`xcLS1_u_headEnd`,
`xcLS1_u_β₄_tSinkBr`). Everything is coherence and the axioms of the pseudofunctor `⊗`; no sorry'd leaf is used.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {C : Type*} [Bicategory C]

/-- A square `n : x ⊙ s ≅ t ⊙ y` conjugated by isomorphisms `a : x' ≅ x`, `b : y' ≅ y` of its vertical edges. -/
abbrev xcLS1_u_conjSq {X X' Y Y' : C} {x x' : X ⟶ X'} {s : X' ⟶ Y'} {t : X ⟶ Y} {y y' : Y ⟶ Y'} (a : x' ≅ x)
    (n : x ≫ s ≅ t ≫ y) (b : y' ≅ y) : x' ≫ s ≅ t ≫ y' :=
  whiskerRightIso a s ≪≫ n ≪≫ whiskerLeftIso t b.symm

/-- Two conjugated squares sharing the middle bridge paste to the conjugated pasting. -/
theorem xcLS1_u_compNat_conjSq {P Q R S T U : C} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {t₂ : T ⟶ U} {y y' : U ⟶ S} (a : x' ≅ x) (n : x ≫ s₁ ≅ t₁ ≫ y₁) (b : y₁' ≅ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (c : y' ≅ y) :
    compNat (xcLS1_u_conjSq a n b) (xcLS1_u_conjSq b m c) = xcLS1_u_conjSq a (compNat n m) c := by
  ext
  simp only [xcLS1_u_conjSq, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight, whiskerLeft_id, Category.id_comp]
  bicategory

/-- A bridge composed with an isomorphism of the last edge moves into the square. -/
theorem xcLS1_u_conjSq_ext {X X' Y Y' : C} {x x' : X ⟶ X'} {s : X' ⟶ Y'} {t : X ⟶ Y} {y y' y'' : Y ⟶ Y'} (a : x' ≅ x)
    (n : x ≫ s ≅ t ≫ y'') (w : y'' ≅ y) (b : y' ≅ y'') :
    xcLS1_u_conjSq a (n ≪≫ whiskerLeftIso t w) (b ≪≫ w) = xcLS1_u_conjSq a n b := by
  ext; simp [xcLS1_u_conjSq]

/-- Conjugating back and forth is the identity. -/
theorem xcLS1_u_conjSq_cancel {X X' Y Y' : C} {x x' : X ⟶ X'} {s : X' ⟶ Y'} {t : X ⟶ Y} {y y' : Y ⟶ Y'} (a : x' ≅ x)
    (N : x' ≫ s ≅ t ≫ y') (b : y' ≅ y) :
    xcLS1_u_conjSq a (xcLS1_u_conjSq a.symm N b.symm) b = N := by
  ext; simp [xcLS1_u_conjSq]

/-- The head and the tail of the slide's inner chain: the sink's form `s` in front with the bookkeeping `E` of the erased
chain after it, the squares conjugated by `s` and the tail bridge `b`, and `b` again at the end, is the chain at the sink
form with `E` in front (`whisker_exchange`, the naturality of `ρ`). -/
theorem xcLS1_u_headEnd {P P' Q₀ : C} {h x₀ : P ⟶ Q₀} (s : h ≅ x₀) {W : Q₀ ⟶ Q₀} (E : 𝟙 Q₀ ≅ W) {M : P ⟶ P'}
    {h₅ x₅ : P' ⟶ Q₀} (N : x₀ ≫ W ≅ M ≫ x₅) (b : h₅ ≅ x₅) :
    s.symm ≪≫ (ρ_ h).symm ≪≫ whiskerLeftIso h E ≪≫ xcLS1_u_conjSq s N b ≪≫ whiskerLeftIso M b =
      (ρ_ x₀).symm ≪≫ whiskerLeftIso x₀ E ≪≫ N := by
  ext
  simp only [xcLS1_u_conjSq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

variable {Z : B} {eZ : Z ⟶ Z} (ιZ : eZ ≅ 𝟙 Z) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T)

/-- The station-4 bridge with the unit constraint `U_Z ⊗ U_T ≅ U_{Z⊗T}` is the sink's bridge `xcLS1_tSinkBr` at the station's
removal. -/
theorem xcLS1_u_β₄_tSinkBr :
    xcLS1_u_β₄ ιZ F ι ≪≫ whiskerRightIso (tensorIdRight F Z T) _ =
      TwoDualizableData.xcLS1_tSinkBr F (eZ ⊗ₘ e)
        ((tensorFun B).map₂Iso (Iso.prod ιZ ι) ≪≫ (tensorFun B).mapId (Z, T)) := by
  ext
  simp only [xcLS1_u_β₄, xcLS1_u_unitL, TwoDualizableData.xcLS1_tSinkBr, tensorIdRight, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Category.id_comp, whisker_exchange]

/-- **Letter 1** as a conjugated square: `xcLS1_u_K₁'` between the head bridge `xcLS1_tSinkD2` and the station-1 bridge. -/
theorem xcLS1_u_K1c (z₁ z₂ : B) :
    squarePaste (assocInvNat (𝟙 z₁) (𝟙 z₂) (F ⊗ₘ e)) (assocInvNat (𝟙 z₁) (𝟙 z₂) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)) =
      xcLS1_u_conjSq (TwoDualizableData.xcLS1_tSinkD2 z₁ z₂ F e ι) (xcLS1_u_K₁' F z₁ z₂)
        (xcLS1_u_β₁ ((tensorFun B).mapId (z₁, z₂)) F ι) := by
  rw [xcLS1_u_K1 F ι z₁ z₂]; simp only [xcLS1_u_conjSq, xcLS1_u_K₁', Iso.trans_assoc]

/-- **Letter 2** as a conjugated square: `xcLS1_u_K₂'` between the station bridges 1 and 2. -/
theorem xcLS1_u_K2c (z₁ z₂ : B) :
    squarePaste (assocInvNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) F e)
        (ρ_ _ ≪≫ Word.eraseTensL (𝟙 z₁ ⊗ₘ 𝟙 z₂) _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriM (z₁ ⊗ z₂) T) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocInvNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 (unitObj B)) e) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (Word.eraseTensR _ _ e).symm) =
      xcLS1_u_conjSq (xcLS1_u_β₁ ((tensorFun B).mapId (z₁, z₂)) F ι) (xcLS1_u_K₂' F z₁ z₂)
        (xcLS1_u_β₂ ((tensorFun B).mapId (z₁, z₂)) F ι) := by
  rw [xcLS1_u_K2 (Z := z₁ ⊗ z₂) (eZ := 𝟙 z₁ ⊗ₘ 𝟙 z₂) ((tensorFun B).mapId (z₁, z₂)) F ι]
  simp only [xcLS1_u_conjSq, xcLS1_u_K₂', Iso.trans_assoc]
  rfl

/-- **Letter 3** as a conjugated square: `xcLS1_u_K₃'` between the station bridges 2 and 3. -/
theorem xcLS1_u_K3c (z₁ z₂ : B) :
    squarePaste (whiskerNatRight (braidNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) F) e)
        (whiskerNatRight (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso (z₁ ⊗ z₂)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (braidNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _) e) =
      xcLS1_u_conjSq (xcLS1_u_β₂ ((tensorFun B).mapId (z₁, z₂)) F ι) (xcLS1_u_K₃' F z₁ z₂)
        (xcLS1_u_β₃ ((tensorFun B).mapId (z₁, z₂)) F ι) := by
  rw [xcLS1_u_K3' (Z := z₁ ⊗ z₂) (eZ := 𝟙 z₁ ⊗ₘ 𝟙 z₂) ((tensorFun B).mapId (z₁, z₂)) F ι]
  simp only [xcLS1_u_conjSq, xcLS1_u_K₃', Iso.trans_assoc]
  rfl

/-- **Letter 4** as a conjugated square: `xcLS1_u_K₄'` between the station-3 bridge and the sink's bridge at station 4. -/
theorem xcLS1_u_K4c (z₁ z₂ : B) :
    squarePaste (assocNat F (𝟙 z₁ ⊗ₘ 𝟙 z₂) e)
        (ρ_ _ ≪≫ Word.eraseTensR _ _ e ≪≫ whiskerLeftIso _ (leftTwoUnitor (z₁ ⊗ z₂) T) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 z₁ ⊗ₘ 𝟙 z₂) e) _ ≪≫ α_ _ _ _) =
      xcLS1_u_conjSq (xcLS1_u_β₃ ((tensorFun B).mapId (z₁, z₂)) F ι) (xcLS1_u_K₄' F z₁ z₂)
        (TwoDualizableData.xcLS1_tSinkBr F ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ e) (xcLS1_u_ι₄ ι z₁ z₂)) := by
  rw [xcLS1_u_K4 (Z := z₁ ⊗ z₂) (eZ := 𝟙 z₁ ⊗ₘ 𝟙 z₂) ((tensorFun B).mapId (z₁, z₂)) F ι]
  simp only [xcLS1_u_ι₄, xcLS1_u_ιZ₀_eq]
  rw [← xcLS1_u_β₄_tSinkBr]
  simp only [xcLS1_u_conjSq, xcLS1_u_K₄', Iso.trans_assoc, Iso.trans_symm, ← whiskerLeftIso_trans', Iso.self_symm_id_assoc]
  rfl

/-- **Letter 5** as a conjugated square: `xcLS1_u_K₅'` between the sink's bridges at stations 4 and 5. -/
theorem xcLS1_u_K5c (z₁ z₂ : B) :
    squarePaste (whiskerNatLeft F (assocNat (𝟙 z₁) (𝟙 z₂) e))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (assoc z₁ z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (assocNat (𝟙 z₁) (𝟙 z₂) e)) _ ≪≫ α_ _ _ _) =
      xcLS1_u_conjSq (TwoDualizableData.xcLS1_tSinkBr F ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ e) (xcLS1_u_ι₄ ι z₁ z₂)) (xcLS1_u_K₅' F ι z₁ z₂)
        (TwoDualizableData.xcLS1_tSinkBr F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ e)) (xcLS1_u_ι₅ ι z₁ z₂)) := by
  rw [xcLS1_u_K5 F ι z₁ z₂]
  exact (xcLS1_u_conjSq_cancel (TwoDualizableData.xcLS1_tSinkBr F ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ e) (xcLS1_u_ι₄ ι z₁ z₂)) _
    (TwoDualizableData.xcLS1_tSinkBr F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ e)) (xcLS1_u_ι₅ ι z₁ z₂))).symm

end

end BraidedMonoidalBicategory

end Cattrace
