import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ9
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_RB_Defs

/-! # `XiCoreL_S1Transport.ShapeZ10`: the Z shape, piece A — the brick in three-row normal form, the statement's `𝕋`/`𝔼` split

G1's draft (2026-10-27 11:59Z, `xcLS1_tz_wnl_compNat`, `xcLS1_tz_𝕋_split`, `xcLS1_tz_𝔼_split`), taken over by G3 (2026-10-30): the brick
`sinkAcrossZF`, inverted, is the pasting of the seven columns along the letters (`ShapeZ7.xcLS1_tz_end₁`, `ShapeZ3.xcLS1_tz_col₃₋₅`,
`ShapeZ9.xcLS1_tz_end₇`); the joints `ShapeZ4.xcLS1_tz_join₃` paste the three rows separately, so the brick is
`squarePaste rowB (fr SinkBr⁻¹ (squarePaste 𝕋₇ 𝔼₇) …)` between the conversions of its two ends (`xcLS1_tz_brick₀`), the row `rowB` being
`ShapeZ_RB_Defs.xcLS1_tz_rowB` and `𝕋₇`, `𝔼₇` the statement's `𝕋`, `𝔼` with their letter-6 square split by the tensorators of `U_W ⊗ −`
(`xcLS1_tz_𝕋_split`, `xcLS1_tz_𝔼_split`). Prefix `xcLS1_tz_`. No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Split
variable {P Q R S T U : B}

/-- `U_W ⊗ −` of a vertical pasting is the pasting of the whiskered squares between the tensorators (`tlComp₂₂_compNat`). -/
theorem xcLS1_tz_wnl_compNat (W : B) {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S}
    (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    whiskerNatLeft (𝟙 W) (compNat n₁ n₂) =
      whiskerLeftIso (𝟙 W ⊗ₘ x) (tensorLeftComp W s₁ s₂).symm ≪≫
        compNat (whiskerNatLeft (𝟙 W) n₁) (whiskerNatLeft (𝟙 W) n₂) ≪≫ whiskerRightIso (tensorLeftComp W t₁ t₂) (𝟙 W ⊗ₘ y) := by
  rw [← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_compNat, tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]

end Split

section Rows
variable (W : B) {Z T Zn Zn' : Obj B} (E : Zn.eval ⟶ Z.eval ⊗ (W ⊗ T.eval)) (E' : Z.eval ⊗ T.eval ⟶ Zn'.eval)
  {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval} {en' : Zn'.eval ⟶ Zn'.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- The `𝕋` row of the brick: the statement's seven transport squares, letters 6 and 7 each under their own `whiskerNatLeft (𝟙 W)`
(general nesting 1-cells `E`, `E'`; at `Ew.eval`, `E'w.eval` by `rfl`). -/
abbrev xcLS1_tz_𝕋₇ :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft F (unitSwapIso ιn (xcLS1_tz_ι' W ιZ ιT) E))
    (assocInvNat F eZ (𝟙 W ⊗ₘ eT)))
    (assocInvNat (F ⊗ₘ eZ) (𝟙 W) eT))
    (whiskerNatRight (braidNat (F ⊗ₘ eZ) (𝟙 W)) eT))
    (compNat (assocNat (𝟙 W) (F ⊗ₘ eZ) eT)
      (compNat (whiskerNatLeft (𝟙 W) (assocNat F eZ eT))
        (whiskerNatLeft (𝟙 W) (whiskerNatLeft F (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E')))))

/-- The `𝔼` row of the brick: the statement's seven erase squares at the idle cells, letters 6 and 7 split likewise. -/
abbrev xcLS1_tz_𝔼₇ :=
  compNat (compNat (compNat (compNat
    (xcLS1_tz_eraseSq E ιn (xcLS1_tz_ι' W ιZ ιT))
    (xcLS1_tz_e₂ W eZ eT))
    (assocInvNat (xcLS1_tz_ℓ Z eZ) (𝟙 W) eT))
    (whiskerNatRight (braidNat (xcLS1_tz_ℓ Z eZ) (𝟙 W)) eT))
    (compNat (assocNat (𝟙 W) (xcLS1_tz_ℓ Z eZ) eT)
      (compNat (whiskerNatLeft (𝟙 W) (xcLS1_tz_E₆e eZ eT))
        (whiskerNatLeft (𝟙 W) (xcLS1_tz_eraseSq E' (xcLS1_tιTens ιZ ιT) ιn'))))

/-- The `𝕋`/`𝔼` block of the brick: the two rows pasted, between the sink forms at the two stations (the end one under `U_W ⊗ −`, with the
tensorator). -/
abbrev xcLS1_tz_K :=
  xcLS1_tz_fr (xcLS1_tSinkBr F en ιn).symm
    (squarePaste (xcLS1_tz_fr (Iso.refl _) (xcLS1_tz_𝕋₇ W E E' F ιZ ιT ιn ιn') (Iso.refl _))
      (xcLS1_tz_fr (Iso.refl _) (xcLS1_tz_𝔼₇ W E E' ιZ ιT ιn ιn') (Iso.refl _)))
    (tlWhisk W (xcLS1_tSinkBr F en' ιn').symm ≪≫
      (tensorLeftComp W (F ⊗ₘ en') ((𝟙 (unitObj B) ⊗ₘ en') ≫ lunit Zn'.eval)).symm)

end Rows

section Brick
variable (y₁ y₂ W : B) {Z T Zn Zn' : Obj B} (E : Zn.eval ⟶ Z.eval ⊗ (W ⊗ T.eval)) (E' : Z.eval ⊗ T.eval ⟶ Zn'.eval)

/-- The bookkeeping row `ShapeZ_RB_Defs.xcLS1_tz_rowB` at general nesting 1-cells `E`, `E'` (`xcLS1_tz_rowBg_eq`). -/
abbrev xcLS1_tz_rowBg :=
  compNat (compNat (compNat (compNat
    (slotKappaInv y₁ y₂ E).symm
    (xcLS1_tz_r₂ W (Z := Z) (T := T) y₁ y₂))
    (assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval)))
    (whiskerNatRight (braidNat (assocInv y₁ y₂ Z.eval) (𝟙 W)) (𝟙 T.eval)))
    (compNat (assocNat (𝟙 W) (assocInv y₁ y₂ Z.eval) (𝟙 T.eval))
      (compNat (whiskerNatLeft (𝟙 W) (xcLS1_tz_A₆a (Z := Z) (T := T) y₁ y₂))
        (whiskerNatLeft (𝟙 W) (slotKappaInv y₁ y₂ E').symm)))

/-- The front conversion of the brick's bottom edge at letter 7: `W ◁ E' ↦ (W ◁ 𝟙) ⬝ (W ◁ E')` (G4's `λ_ E'` and the tensorator of `U_W ⊗ −`). -/
abbrev xcLS1_tz_c₁ :=
  whiskerLeftIso ((E ≫ assocInv Z.eval W T.eval) ≫ (braid Z.eval W ⊗ₘ 𝟙 T.eval))
    (whiskerLeftIso (assoc W Z.eval T.eval)
      (tlWhisk W (λ_ E').symm ≪≫ (tensorLeftComp W (𝟙 (Z.eval ⊗ T.eval)) E').symm))

/-- The front conversion at letter 1: `E ↦ E ⬝ 𝟙` (`ρ_ E`). -/
abbrev xcLS1_tz_c₂ :=
  whiskerRightIso (whiskerRightIso (whiskerRightIso (ρ_ E).symm (assocInv Z.eval W T.eval)) (braid Z.eval W ⊗ₘ 𝟙 T.eval))
    (assoc W Z.eval T.eval ≫ ((𝟙 W ⊗ₘ 𝟙 (Z.eval ⊗ T.eval)) ≫ (𝟙 W ⊗ₘ E')))

/-- The back conversion of the brick's top edge, letters 1–2 (`ShapeZ7.xcLS1_tz_top₁`; the first half of `ShapeZ_RB_Defs.xcLS1_tz_cT`). -/
abbrev xcLS1_tz_cT₁ :=
  whiskerRightIso (whiskerRightIso (whiskerRightIso (xcLS1_tz_top₁ W E) (assocInv (y₁ ⊗ (y₂ ⊗ Z.eval)) W T.eval))
      (braid (y₁ ⊗ (y₂ ⊗ Z.eval)) W ⊗ₘ 𝟙 T.eval))
    (assoc W (y₁ ⊗ (y₂ ⊗ Z.eval)) T.eval ≫
      ((𝟙 W ⊗ₘ sinkNestF y₁ y₂ Z.eval T.eval) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E')))))

/-- The back conversion at letters 6–7 (the tensorators of `W ◁ −`, `y₁ ◁ −`; the second half of `xcLS1_tz_cT`). -/
abbrev xcLS1_tz_cT₂ :=
  whiskerLeftIso
    ((((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z.eval (W ⊗ T.eval))) ≫ assocInv y₁ (y₂ ⊗ Z.eval) (W ⊗ T.eval)) ≫
        assocInv (y₁ ⊗ (y₂ ⊗ Z.eval)) W T.eval) ≫ (braid (y₁ ⊗ (y₂ ⊗ Z.eval)) W ⊗ₘ 𝟙 T.eval))
    (whiskerLeftIso (assoc W (y₁ ⊗ (y₂ ⊗ Z.eval)) T.eval)
      (tensorLeftComp W (sinkNestF y₁ y₂ Z.eval T.eval) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E')) ≪≫
        tlWhisk W (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z.eval) T.eval)
          (tensorLeftComp y₁ (assoc y₂ Z.eval T.eval) (𝟙 y₂ ⊗ₘ E')))))

variable {y₁ y₂} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval}
  {en' : Zn'.eval ⟶ Zn'.eval} (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- **The brick in three-row normal form.** `sinkAcrossZF`, inverted, is the bookkeeping row `rowBg` pasted over the `𝕋`/`𝔼` block `K`,
framed by the identity and the tensorator of `U_W ⊗ sinkAtF F Zn'`, between the front conversions `c₁`, `c₂` of its bottom edge and the back
conversions `cT₁`, `cT₂` of its top edge (the seven columns joined by `ShapeZ4.xcLS1_tz_join₃`). -/
theorem xcLS1_tz_brick₀ :
    (sinkAcrossZF F Z.eval W T.eval E E').symm =
      whiskerLeftIso (sinkAtF F Zn.eval) (xcLS1_tz_c₁ W E E') ≪≫
      whiskerLeftIso (sinkAtF F Zn.eval) (xcLS1_tz_c₂ W E E') ≪≫
      xcLS1_tz_fr (Iso.refl (sinkAtF F Zn.eval))
        (squarePaste (xcLS1_tz_rowBg y₁ y₂ W E E') (xcLS1_tz_K W E E' F ιZ ιT ιn ιn'))
        (tensorLeftComp W (assocInv y₁ y₂ Zn'.eval) ((F ⊗ₘ 𝟙 Zn'.eval) ≫ lunit Zn'.eval)).symm ≪≫
      whiskerRightIso (xcLS1_tz_cT₁ y₁ y₂ W E E') (𝟙 W ⊗ₘ sinkAtF F Zn'.eval) ≪≫
      whiskerRightIso (xcLS1_tz_cT₂ y₁ y₂ W E E') (𝟙 W ⊗ₘ sinkAtF F Zn'.eval) := by
  unfold sinkAcrossZF
  rw [Iso.symm_symm_eq, xcLS1_tz_end₁ (W := W) (E := E) (F := F) (ιZ := ιZ) (ιT := ιT) (ιn := ιn),
    xcLS1_tz_col₃ (W := W) (F := F) (ιZ := ιZ) (ιT := ιT), xcLS1_tz_col₄ (W := W) (F := F) (ιZ := ιZ) (ιT := ιT),
    xcLS1_tz_col₅ (W := W) (F := F) (ιZ := ιZ) (ιT := ιT),
    xcLS1_tz_end₇ (W := W) (E' := E') (F := F) (ιZ := ιZ) (ιT := ιT) (ιn' := ιn')]
  simp only [compNat_conj_upper, compNat_conj_lower, compNat_conj_upper₂, compNat_conj_lower₂, Iso.trans_assoc]
  simp only [xcLS1_tz_COL₁, xcLS1_tz_COL₂, xcLS1_tz_COL₆W, xcLS1_tz_COL₇W]
  rw [xcLS1_tz_join₃, xcLS1_tz_join₃, xcLS1_tz_join₃, xcLS1_tz_join₃, xcLS1_tz_join₃, xcLS1_tz_join₃]
  simp only [xcLS1_tz_fr, Iso.trans_assoc]

end Brick

section Words
variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')

/-- `ShapeZ_RB_Defs.xcLS1_tz_rowB` is the general row at the words' 1-cells (by definition). -/
theorem xcLS1_tz_rowBg_eq : xcLS1_tz_rowB y₁ y₂ W Z T Zn Zn' Ew E'w = xcLS1_tz_rowBg y₁ y₂ W Ew.eval E'w.eval := rfl

/-- `ShapeZ_RB_Defs.xcLS1_tz_cT` is the two halves composed (by definition). -/
theorem xcLS1_tz_cT_eq :
    xcLS1_tz_cT y₁ y₂ W Z T Zn Zn' Ew E'w = xcLS1_tz_cT₁ y₁ y₂ W Ew.eval E'w.eval ≪≫ xcLS1_tz_cT₂ y₁ y₂ W Ew.eval E'w.eval := rfl

end Words

section Splits
variable {y₁ y₂ W : B} {Z T Zn Zn' : Obj B} {Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))} {E'w : Word (Z.tensor T) Zn'}
  (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval} {en' : Zn'.eval ⟶ Zn'.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)
include ιZ ιT ιn ιn'

/-- The idle-cell words of the three fills, letters 1–4 and letter 5 (the vertical edges of the first five columns). -/
abbrev xcLS1_tz_vσ := (((𝟙 (y₁ ⊗ y₂) ⊗ₘ Ew.eval) ≫ assocInv (y₁ ⊗ y₂) Z.eval (W ⊗ T.eval)) ≫
    assocInv ((y₁ ⊗ y₂) ⊗ Z.eval) W T.eval) ≫ (braid ((y₁ ⊗ y₂) ⊗ Z.eval) W ⊗ₘ 𝟙 T.eval)
abbrev xcLS1_tz_vI := (((𝟙 (unitObj B) ⊗ₘ Ew.eval) ≫ assocInv (unitObj B) Z.eval (W ⊗ T.eval)) ≫
    assocInv (unitObj B ⊗ Z.eval) W T.eval) ≫ (braid (unitObj B ⊗ Z.eval) W ⊗ₘ 𝟙 T.eval)
abbrev xcLS1_tz_vE := ((Ew.eval ≫ 𝟙 (Z.eval ⊗ (W ⊗ T.eval))) ≫ assocInv Z.eval W T.eval) ≫ (braid Z.eval W ⊗ₘ 𝟙 T.eval)

/-- The statement's `𝕋` with its letter-6 square split by the tensorators of `U_W ⊗ −`: the pasting of the seven squares between the
conversions of its two vertical edges. -/
theorem xcLS1_tz_𝕋_split :
    xcLS1_tZ𝕋 W Ew E'w F eZ eT en en' (unitSwapIso ιn (xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)) Ew.eval)
        (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'w.eval) =
      whiskerLeftIso (F ⊗ₘ en) (whiskerLeftIso (xcLS1_tz_vI (Ew := Ew)) (whiskerLeftIso (assoc W (unitObj B ⊗ Z.eval) T.eval)
          (tensorLeftComp W (assoc (unitObj B) Z.eval T.eval) (𝟙 (unitObj B) ⊗ₘ E'w.eval)).symm)) ≪≫
        xcLS1_tz_𝕋₇ W Ew.eval E'w.eval F ιZ ιT ιn ιn' ≪≫
        whiskerRightIso (whiskerLeftIso (xcLS1_tz_vσ (Ew := Ew)) (whiskerLeftIso (assoc W ((y₁ ⊗ y₂) ⊗ Z.eval) T.eval)
          (tensorLeftComp W (assoc (y₁ ⊗ y₂) Z.eval T.eval) (𝟙 (y₁ ⊗ y₂) ⊗ₘ E'w.eval)))) (𝟙 W ⊗ₘ (F ⊗ₘ en')) := by
  unfold xcLS1_tZ𝕋
  dsimp only [Word.eval, Obj.eval]
  rw [xcLS1_tz_wnl_compNat]
  simp only [compNat_conj_upper₂, compNat_conj_lower₂, Iso.trans_assoc]
  rfl

/-- The statement's `𝔼` with its letter-6 square split by the tensorators of `U_W ⊗ −`. -/
theorem xcLS1_tz_𝔼_split :
    xcLS1_tZ𝔼 W Ew E'w eZ eT en en' (unitSwapIso ιn (xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)) Ew.eval)
        (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'w.eval) =
      whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ en) ≫ lunit Zn.eval) (whiskerLeftIso (xcLS1_tz_vE (Ew := Ew))
          (whiskerLeftIso (assoc W Z.eval T.eval) (tensorLeftComp W (𝟙 (Z.eval ⊗ T.eval)) E'w.eval).symm)) ≪≫
        xcLS1_tz_𝔼₇ W Ew.eval E'w.eval ιZ ιT ιn ιn' ≪≫
        whiskerRightIso (whiskerLeftIso (xcLS1_tz_vI (Ew := Ew)) (whiskerLeftIso (assoc W (unitObj B ⊗ Z.eval) T.eval)
          (tensorLeftComp W (assoc (unitObj B) Z.eval T.eval) (𝟙 (unitObj B) ⊗ₘ E'w.eval)).symm)).symm
          (𝟙 W ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ en') ≫ lunit Zn'.eval)) := by
  unfold xcLS1_tZ𝔼
  dsimp only [Word.eval, Obj.eval]
  erw [xcLS1_tz_wnl_compNat]
  simp only [compNat_conj_upper₂, compNat_conj_lower₂, Iso.trans_assoc, whiskerLeftIso_symm_eq, Iso.symm_symm_eq]
  rfl

end Splits

end

end TwoDualizableData

end Cattrace
