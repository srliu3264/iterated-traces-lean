import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ2

/-! # `XiCoreL_S1Transport.ShapeZ4`: framed squares and the joint of two three-row columns

A framed square `xcLS1_tz_fr f n g = f ▷ s ≪≫ n ≪≫ t ◁ g⁻¹` (the square `n` between the vertical conversions `f`, `g`); a three-row column
`xcLS1_tz_K` (a bookkeeping square over a framed `𝕋`-square over a framed `𝔼`-square, framed twice); two columns with matching frames paste
horizontally row by row (`compNat_conj_first/middle/last`, `compNat_squarePaste`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Framed
variable {P Q R S : B}

/-- A square between vertical conversions: `f ▷ s ≪≫ n ≪≫ t ◁ g⁻¹`. -/
abbrev xcLS1_tz_fr {x x' : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y y' : S ⟶ R} (f : x ≅ x') (n : x' ≫ s ≅ t ≫ y') (g : y ≅ y') :
    x ≫ s ≅ t ≫ y :=
  whiskerRightIso f s ≪≫ n ≪≫ whiskerLeftIso t g.symm

omit [SymmetricMonoidalBicategory B] in
/-- `whiskerRightIso (Iso.refl f) h = Iso.refl _`. -/
theorem xcLS1_tz_wr_refl {x : P ⟶ Q} (s : Q ⟶ R) : whiskerRightIso (Iso.refl x) s = Iso.refl (x ≫ s) := by ext; simp
omit [SymmetricMonoidalBicategory B] in
/-- `whiskerLeftIso f (Iso.refl g) = Iso.refl _`. -/
theorem xcLS1_tz_wl_refl (t : P ⟶ S) {y : S ⟶ R} : whiskerLeftIso t (Iso.refl y) = Iso.refl (t ≫ y) := by ext; simp

omit [SymmetricMonoidalBicategory B] in
/-- Two framed squares with the same frame at the joint paste to the framed pasting. -/
theorem xcLS1_tz_compNat_fr {T U : B} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {t₁ : P ⟶ T} {y y' : T ⟶ R} {s₂ : R ⟶ S} {t₂ : T ⟶ U} {z z' : U ⟶ S}
    (f : x ≅ x') (n : x' ≫ s₁ ≅ t₁ ≫ y') (g : y ≅ y') (m : y' ≫ s₂ ≅ t₂ ≫ z') (k : z ≅ z') :
    compNat (xcLS1_tz_fr f n g) (xcLS1_tz_fr g m k) = xcLS1_tz_fr f (compNat n m) k := by
  unfold xcLS1_tz_fr
  rw [compNat_conj_first, compNat_conj_middle, ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, xcLS1_tz_wr_refl,
    Iso.refl_trans, compNat_conj_last]

omit [SymmetricMonoidalBicategory B] in
/-- **The joint of two three-row columns** with matching frames: the bookkeeping, `𝕋` and `𝔼` rows paste separately. -/
theorem xcLS1_tz_join₃ {X Y Z' X₂ Y₂ Z₂ T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {t₁ : P ⟶ T} {y : T ⟶ R} {s₂ : R ⟶ S} {t₂ : T ⟶ U}
    {z : U ⟶ S} {u₁ : X ⟶ Y} {v₁ : X₂ ⟶ Y₂} {u₂ : Y ⟶ Z'} {v₂ : Y₂ ⟶ Z₂}
    {a₀ : P ⟶ X} {m : X ⟶ Q} {a₁ : T ⟶ Y} {n : Y ⟶ R} {a₂ : U ⟶ Z'} {q : Z' ⟶ S}
    {tv₀ tv : X ⟶ X₂} {ev₀ ev : X₂ ⟶ Q} {tv₁₀ tv₁ : Y ⟶ Y₂} {ev₁₀ ev₁ : Y₂ ⟶ R} {tv₂₀ tv₂ : Z' ⟶ Z₂} {ev₂₀ ev₂ : Z₂ ⟶ S}
    (f : x ≅ a₀ ≫ m) (A₁ : a₀ ≫ u₁ ≅ t₁ ≫ a₁) (g : m ≅ tv₀ ≫ ev₀) (a : tv₀ ≅ tv) (T₁ : tv ≫ v₁ ≅ u₁ ≫ tv₁) (b : tv₁₀ ≅ tv₁)
    (c : ev₀ ≅ ev) (E₁ : ev ≫ s₁ ≅ v₁ ≫ ev₁) (d : ev₁₀ ≅ ev₁) (h : n ≅ tv₁₀ ≫ ev₁₀) (i : y ≅ a₁ ≫ n)
    (A₂ : a₁ ≫ u₂ ≅ t₂ ≫ a₂) (T₂ : tv₁ ≫ v₂ ≅ u₂ ≫ tv₂) (e : tv₂₀ ≅ tv₂) (E₂ : ev₁ ≫ s₂ ≅ v₂ ≫ ev₂) (f' : ev₂₀ ≅ ev₂)
    (j : q ≅ tv₂₀ ≫ ev₂₀) (k : z ≅ a₂ ≫ q) :
    compNat (xcLS1_tz_fr f (squarePaste A₁ (xcLS1_tz_fr g (squarePaste (xcLS1_tz_fr a T₁ b) (xcLS1_tz_fr c E₁ d)) h)) i)
        (xcLS1_tz_fr i (squarePaste A₂ (xcLS1_tz_fr h (squarePaste (xcLS1_tz_fr b T₂ e) (xcLS1_tz_fr d E₂ f')) j)) k) =
      xcLS1_tz_fr f (squarePaste (compNat A₁ A₂)
        (xcLS1_tz_fr g (squarePaste (xcLS1_tz_fr a (compNat T₁ T₂) e) (xcLS1_tz_fr c (compNat E₁ E₂) f')) j)) k := by
  rw [xcLS1_tz_compNat_fr, compNat_squarePaste, xcLS1_tz_compNat_fr, compNat_squarePaste, xcLS1_tz_compNat_fr, xcLS1_tz_compNat_fr]

end Framed

end

end TwoDualizableData

end Cattrace
