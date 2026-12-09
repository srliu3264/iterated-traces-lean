import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ7

/-! # `XiCoreL_S1Transport.ShapeZ_E7_Defs`: the data of the last end of the Z brick (letters 6 and 7)

The Z shape, piece A (`Shapes_stmt.xcLS1_t_Z_sq`): the last end cell `sinkAcrossZF`'s `sinkAcrossZ7F F Z W T E'` (BrickNatSink) is
`tlComp₂₂ W` of an inner cell on the un-whiskered strands (`xcLS1_tz_Z7inner`, by definition). This module defines the inner cell and the
two three-row columns the assembly reads it as — the a-letter `a(u,Z,T)` (letter 6, `xcLS1_tz_COL₆a`) and the hole-free letter `E'`
(letter 7, `xcLS1_tz_COL₇`) — with the frames of the junction to the middle (`Obj.homComp`, `Obj.homMapIso` on the template `hole ⊗ T`),
the sink forms `xcLS1_tSinkBr`, the bookkeeping square `xcLS1_tz_A₆a` (G4's `sinkNestCounitF`, `pentRev`, `assocCounit`) and the statement's
𝕋/𝔼 squares at the idle cells. The identity itself, `ShapeZ_E7_iface.xcLS1_tz_Z7inner_eq`, is the interface for a second hand. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section E7
variable (W : B) {Z T Zn' : Obj B} (E' : Z.eval ⊗ T.eval ⟶ Zn'.eval) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
  {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en' : Zn'.eval ⟶ Zn'.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- The cell of `sinkAcrossZ7F` inside `U_W ⊗ −` (`xcLS1_tz_sinkAcrossZ7F_eq`): `Φ` cancelled against `Φ•` (`sinkNestCounitF`), the sink
regrouped onto its rest `Z ⊗ T` (`sinkRegroup`) and carried past `E'` (`sinkBottomPast`), G4's bracketing of `Φ ⊙ (U ⊗ (U ⊗ E'))`. -/
abbrev xcLS1_tz_Z7inner :
    (sinkAtF F Z.eval ⊗ₘ 𝟙 T.eval) ≫ E' ≅
      (assoc y₁ (y₂ ⊗ Z.eval) T.eval ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z.eval T.eval ≫ (𝟙 y₂ ⊗ₘ E')))) ≫ sinkAtF F Zn'.eval :=
  (λ_ _).symm ≪≫
    whiskerRightIso (sinkNestCounitF y₁ y₂ Z.eval T.eval).symm _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (sinkNestF y₁ y₂ Z.eval T.eval)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkRegroup F Z.eval T.eval).symm E' ≪≫ (sinkBottomPast F E').symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z.eval) T.eval)
        (tensorLeftComp y₁ (assoc y₂ Z.eval T.eval) (𝟙 y₂ ⊗ₘ E'))) (sinkAtF F Zn'.eval)

/-- `sinkAcrossZ7F` is `tlComp₂₂ W` of the inner cell (by definition). -/
theorem xcLS1_tz_sinkAcrossZ7F_eq : sinkAcrossZ7F F Z.eval W T.eval E' = tlComp₂₂ W (xcLS1_tz_Z7inner E' F) := rfl

/-- The template of the un-whiskered rest at the last end: `hole ⊗ T`. -/
abbrev xcLS1_tz_o₆ : Obj (Option B) := xcLS1_tz_h.tensor (xcLS1_tz_z T.eval)

/-! ### The frames of the junction with the middle (on `hole ⊗ T`; `W ◁ −` of them are the frames `hC₄, hC'₄, tf₄, ef₄` of `ShapeZ3`) -/

/-- The split of the sink `a• ⊙ ((F ⊗ U_Z) ⊙ L_Z)` on the strand `T` (`Obj.homComp`; `homComp_hole_rest`: `(tensorRightComp _ _ T).symm`). -/
abbrev xcLS1_tz_hC₆ : sinkAtF F Z.eval ⊗ₘ 𝟙 T.eval ≅
    (assocInv y₁ y₂ Z.eval ⊗ₘ 𝟙 T.eval) ≫ (((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 T.eval) :=
  Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) (xcLS1_tz_o₆ (T := T))

/-- The split of `(F ⊗ U_Z) ⊙ L_Z` on the strand `T`. -/
abbrev xcLS1_tz_hC'₆ : ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 T.eval ≅
    ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval) ≫ (lunit Z.eval ⊗ₘ 𝟙 T.eval) :=
  Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (xcLS1_tz_o₆ (T := T))

/-- The `𝕋`-frame of the junction: the idle `eZ`, `eT` entering `(F ⊗ U_Z) ⊗ U_T`. -/
abbrev xcLS1_tz_tf₆ : (F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval ≅ (F ⊗ₘ eZ) ⊗ₘ eT :=
  (Obj.homMapIso (xcLS1_tz_κZ F ιZ) (xcLS1_tz_o₆ (T := T))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (F ⊗ₘ eZ)) ιT.symm)

/-- The `𝔼`-frame of the junction: `L_Z ≅ ℓ = (U_I ⊗ eZ) ⊙ L_Z` and the idle `eT` entering `L_Z ⊗ U_T`. -/
abbrev xcLS1_tz_ef₆ : lunit Z.eval ⊗ₘ 𝟙 T.eval ≅ xcLS1_tz_ℓ Z eZ ⊗ₘ eT :=
  (Obj.homMapIso (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_o₆ (T := T))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (xcLS1_tz_ℓ Z eZ)) ιT.symm)

/-! ### The squares of letter 6 -/

/-- `𝔼`'s a-letter square at the idle cells (the statement's `xcLS1_tZ𝔼`, sixth factor, first square). -/
abbrev xcLS1_tz_E₆e (eZ : Z.eval ⟶ Z.eval) (eT : T.eval ⟶ T.eval) :=
  ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ eZ) (lunit Z.eval) eT ≪≫
    whiskerLeftIso _ (leftTwoUnitor Z.eval T.eval) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 (unitObj B)) eZ eT) _ ≪≫ α_ _ _ _

/-- **The bookkeeping square of letter 6**: `(a• ⊗ U_T) ⊙ a_{(y₁y₂),Z,T} ≅ Φ ⊙ a•_{y₁,y₂,Z⊗T}` — G4's `Φ ⊙ Φ•` inserted by `sinkNestCounitF`,
the pentagon `pentRev`, `a• ⊙ a` removed by `assocCounit`. -/
abbrev xcLS1_tz_A₆a (y₁ y₂ : B) :
    (assocInv y₁ y₂ Z.eval ⊗ₘ 𝟙 T.eval) ≫ assoc (y₁ ⊗ y₂) Z.eval T.eval ≅
      sinkNestF y₁ y₂ Z.eval T.eval ≫ assocInv y₁ y₂ (Z.eval ⊗ T.eval) :=
  (λ_ _).symm ≪≫ whiskerRightIso (sinkNestCounitF y₁ y₂ Z.eval T.eval).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (sinkNestF y₁ y₂ Z.eval T.eval)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ pentRev y₁ y₂ Z.eval T.eval) (assoc (y₁ ⊗ y₂) Z.eval T.eval) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (assocInv y₁ y₂ (Z.eval ⊗ T.eval)) (assocCounit (y₁ ⊗ y₂) Z.eval T.eval) ≪≫ ρ_ _)

/-- **Column 6 (the a-letter `a(u,Z,T)`)** in three rows: the bookkeeping `A₆a` over the framed pasting of `𝕋`'s `assocNat F eZ eT` and `𝔼`'s
`E₆e`, the junction frames on the left, the sink form `xcLS1_tSinkBr F (eZ ⊗ eT) _` on the right. -/
abbrev xcLS1_tz_COL₆a :=
  xcLS1_tz_fr (xcLS1_tz_hC₆ F (T := T))
    (squarePaste (xcLS1_tz_A₆a (T := T) y₁ y₂)
      (xcLS1_tz_fr (xcLS1_tz_hC'₆ F (T := T))
        (squarePaste (xcLS1_tz_fr (xcLS1_tz_tf₆ F ιZ ιT) (assocNat F eZ eT) (Iso.refl _))
          (xcLS1_tz_fr (xcLS1_tz_ef₆ ιZ ιT) (xcLS1_tz_E₆e eZ eT) (Iso.refl _)))
        (xcLS1_tSinkBr F (eZ ⊗ₘ eT) (xcLS1_tιTens ιZ ιT)).symm))
    (Iso.refl (sinkAtF F (Z.eval ⊗ T.eval)))

/-- **Column 7 (the hole-free letter `E'`)**: HoleFree's square of `sinkBottomPast F E'` (`xcLS1_tz_holeFree_sP`), framed. -/
abbrev xcLS1_tz_COL₇ :=
  xcLS1_tz_fr (Iso.refl (sinkAtF F (Z.eval ⊗ T.eval)))
    (squarePaste (slotKappaInv y₁ y₂ E').symm
      (xcLS1_tz_fr (xcLS1_tSinkBr F (eZ ⊗ₘ eT) (xcLS1_tιTens ιZ ιT)).symm
        (squarePaste (xcLS1_tz_fr (Iso.refl _) (whiskerNatLeft F (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E')) (Iso.refl _))
          (xcLS1_tz_fr (Iso.refl _) (xcLS1_tz_eraseSq E' (xcLS1_tιTens ιZ ιT) ιn') (Iso.refl _)))
        (xcLS1_tSinkBr F en' ιn').symm))
    (Iso.refl (sinkAtF F Zn'.eval))

/-- Column 7 is `(sinkBottomPast F E')⁻¹` (`xcLS1_tz_holeFree_sP`). -/
theorem xcLS1_tz_col₇ : (sinkBottomPast F E').symm = xcLS1_tz_COL₇ E' F ιZ ιT ιn' := by
  rw [xcLS1_tz_holeFree_sP F E' (xcLS1_tιTens ιZ ιT) ιn']
  simp only [xcLS1_tz_COL₇, xcLS1_tz_fr_refl]

end E7

end

end TwoDualizableData

end Cattrace
