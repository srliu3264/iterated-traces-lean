import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_E7_iface
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Mate

/-! # `XiCoreL_S1Transport.ShapeZ9`: the Z shape, piece A — the last end under `U_W ⊗ −`

`sinkAcrossZ7F = tlComp₂₂ W inner` (`ShapeZ_E7_Defs`); the interface `ShapeZ_E7_iface.xcLS1_tz_Z7inner_eq` gives the inner cell as the
composite of the two un-whiskered columns. Here `tlComp₂₂ W` is distributed over the frames (`tlComp₂₂_conj`), the pastings
(`tlComp₂₂_squarePaste`, `tlComp₂₂_compNat`) and the squares (`tlComp₂₂_eq_whiskerNatLeft`): the result is the two columns
`xcLS1_tz_COL₆W`, `xcLS1_tz_COL₇W` on the strands `W ⊗ (hole ⊗ T)`, whose left frames are the right frames `hC₄ hC'₄ tf₄ ef₄` of column 5
(`ShapeZ3`; `homComp_strand`), and whose squares are the statement's `whiskerNatLeft (𝟙 W) (…)`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Distribute
variable (W : B) {P Q R S : B}

/-- `tlComp₂₂ W` of a framed square frames the whiskered square (`tlComp₂₂_conj`). -/
theorem xcLS1_tz_tlComp₂₂_fr {x x' : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y y' : S ⟶ R} (f : x ≅ x') (n : x' ≫ s ≅ t ≫ y') (g : y ≅ y') :
    tlComp₂₂ W (xcLS1_tz_fr f n g) = xcLS1_tz_fr (tlWhisk W f) (tlComp₂₂ W n) (tlWhisk W g) :=
  tlComp₂₂_conj W f g n

/-- `tlComp₂₂ W` of a framed pasting: the frames take the tensorators of the two composites. -/
theorem xcLS1_tz_tlComp₂₂_frsP {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {x : X ⟶ X''} {y : Y ⟶ Y''}
    (f : x ≅ a ≫ b) (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (g : y ≅ a' ≫ b') :
    tlComp₂₂ W (xcLS1_tz_fr f (squarePaste σ τ) g) =
      xcLS1_tz_fr (tlWhisk W f ≪≫ (tensorLeftComp W a b).symm) (squarePaste (tlComp₂₂ W σ) (tlComp₂₂ W τ))
        (tlWhisk W g ≪≫ (tensorLeftComp W a' b').symm) := by
  rw [xcLS1_tz_tlComp₂₂_fr, tlComp₂₂_squarePaste]
  simp only [xcLS1_tz_fr, Iso.trans_symm, Iso.symm_symm_eq, whiskerRightIso_trans', whiskerLeftIso_trans', Iso.trans_assoc]

end Distribute

section Frames
variable (W : B) {Z T : Obj B} {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval)

/-- The junction frame `hC₄` of `ShapeZ3` is `U_W ⊗ −` of the un-whiskered `hC₆` (`homComp_strand`). -/
theorem xcLS1_tz_hC₄_eq :
    xcLS1_tz_hC₄ W F (T := T) =
      tlWhisk W (xcLS1_tz_hC₆ F (T := T)) ≪≫
        (tensorLeftComp W (assocInv y₁ y₂ Z.eval ⊗ₘ 𝟙 T.eval) (((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 T.eval)).symm :=
  (homComp_strand _ _ W _).symm

theorem xcLS1_tz_hC'₄_eq :
    xcLS1_tz_hC'₄ W F (T := T) =
      tlWhisk W (xcLS1_tz_hC'₆ F (T := T)) ≪≫
        (tensorLeftComp W ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval) (lunit Z.eval ⊗ₘ 𝟙 T.eval)).symm :=
  (homComp_strand _ _ W _).symm

theorem xcLS1_tz_tf₄_eq : xcLS1_tz_tf₄ W F ιZ ιT = tlWhisk W (xcLS1_tz_tf₆ F ιZ ιT) := by
  ext
  exact xcLS1_tw_B7_map₂_idL_comp (𝟙 W) (Obj.homMap (xcLS1_tz_κZ F ιZ).inv (xcLS1_tz_o₆ (T := T)))
    ((tensorFun B).map₂ (𝟙 (F ⊗ₘ eZ) ×ₘ ιT.inv))

theorem xcLS1_tz_ef₄_eq : xcLS1_tz_ef₄ W ιZ ιT = tlWhisk W (xcLS1_tz_ef₆ ιZ ιT) := by
  ext
  exact xcLS1_tw_B7_map₂_idL_comp (𝟙 W) (Obj.homMap (xcLS1_tz_ℓIso Z ιZ).inv (xcLS1_tz_o₆ (T := T)))
    ((tensorFun B).map₂ (𝟙 (xcLS1_tz_ℓ Z eZ) ×ₘ ιT.inv))

end Frames

section End7
variable (W : B) {Z T Zn' : Obj B} (E' : Z.eval ⊗ T.eval ⟶ Zn'.eval) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
  {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en' : Zn'.eval ⟶ Zn'.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- **Column 6 under `W`**: the a-letter `W ◁ a(u,Z,T)`, with the junction frames of column 5 on the left. -/
abbrev xcLS1_tz_COL₆W :=
  xcLS1_tz_fr (xcLS1_tz_hC₄ W F (T := T))
    (squarePaste (whiskerNatLeft (𝟙 W) (xcLS1_tz_A₆a (T := T) y₁ y₂))
      (xcLS1_tz_fr (xcLS1_tz_hC'₄ W F (T := T))
        (squarePaste (xcLS1_tz_fr (xcLS1_tz_tf₄ W F ιZ ιT) (whiskerNatLeft (𝟙 W) (assocNat F eZ eT)) (Iso.refl _))
          (xcLS1_tz_fr (xcLS1_tz_ef₄ W ιZ ιT) (whiskerNatLeft (𝟙 W) (xcLS1_tz_E₆e eZ eT)) (Iso.refl _)))
        (tlWhisk W (xcLS1_tSinkBr F (eZ ⊗ₘ eT) (xcLS1_tιTens ιZ ιT)).symm ≪≫
          (tensorLeftComp W (F ⊗ₘ (eZ ⊗ₘ eT)) ((𝟙 (unitObj B) ⊗ₘ (eZ ⊗ₘ eT)) ≫ lunit (Z.eval ⊗ T.eval))).symm)))
    (tensorLeftComp W (assocInv y₁ y₂ (Z.eval ⊗ T.eval)) ((F ⊗ₘ 𝟙 (Z.eval ⊗ T.eval)) ≫ lunit (Z.eval ⊗ T.eval))).symm

/-- **Column 7 under `W`**: the hole-free letter `W ◁ E'`. -/
abbrev xcLS1_tz_COL₇W :=
  xcLS1_tz_fr (tensorLeftComp W (assocInv y₁ y₂ (Z.eval ⊗ T.eval)) ((F ⊗ₘ 𝟙 (Z.eval ⊗ T.eval)) ≫ lunit (Z.eval ⊗ T.eval))).symm
    (squarePaste (whiskerNatLeft (𝟙 W) (slotKappaInv y₁ y₂ E').symm)
      (xcLS1_tz_fr (tlWhisk W (xcLS1_tSinkBr F (eZ ⊗ₘ eT) (xcLS1_tιTens ιZ ιT)).symm ≪≫
          (tensorLeftComp W (F ⊗ₘ (eZ ⊗ₘ eT)) ((𝟙 (unitObj B) ⊗ₘ (eZ ⊗ₘ eT)) ≫ lunit (Z.eval ⊗ T.eval))).symm)
        (squarePaste
          (xcLS1_tz_fr (Iso.refl _) (whiskerNatLeft (𝟙 W) (whiskerNatLeft F (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'))) (Iso.refl _))
          (xcLS1_tz_fr (Iso.refl _) (whiskerNatLeft (𝟙 W) (xcLS1_tz_eraseSq E' (xcLS1_tιTens ιZ ιT) ιn')) (Iso.refl _)))
        (tlWhisk W (xcLS1_tSinkBr F en' ιn').symm ≪≫
          (tensorLeftComp W (F ⊗ₘ en') ((𝟙 (unitObj B) ⊗ₘ en') ≫ lunit Zn'.eval)).symm)))
    (tensorLeftComp W (assocInv y₁ y₂ Zn'.eval) ((F ⊗ₘ 𝟙 Zn'.eval) ≫ lunit Zn'.eval)).symm

theorem xcLS1_tz_COL₆W_eq : tlComp₂₂ W (xcLS1_tz_COL₆a F ιZ ιT) = xcLS1_tz_COL₆W W F ιZ ιT := by
  simp only [xcLS1_tz_COL₆a, xcLS1_tz_COL₆W]
  rw [xcLS1_tz_tlComp₂₂_frsP, xcLS1_tz_tlComp₂₂_frsP, xcLS1_tz_tlComp₂₂_fr, xcLS1_tz_tlComp₂₂_fr, tlComp₂₂_eq_whiskerNatLeft,
    tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft, tlWhisk_refl, tlWhisk_refl, tlWhisk_refl, Iso.refl_trans, xcLS1_tz_hC₄_eq,
    xcLS1_tz_hC'₄_eq, xcLS1_tz_tf₄_eq, xcLS1_tz_ef₄_eq]

theorem xcLS1_tz_COL₇W_eq : tlComp₂₂ W (xcLS1_tz_COL₇ E' F ιZ ιT ιn') = xcLS1_tz_COL₇W W E' F ιZ ιT ιn' := by
  simp only [xcLS1_tz_COL₇, xcLS1_tz_COL₇W]
  rw [xcLS1_tz_tlComp₂₂_frsP, xcLS1_tz_tlComp₂₂_frsP, xcLS1_tz_tlComp₂₂_fr, xcLS1_tz_tlComp₂₂_fr, tlComp₂₂_eq_whiskerNatLeft,
    tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
  simp only [tlWhisk_refl, Iso.refl_trans]

/-- **The last end under `W`**: two columns on the strands `W ⊗ (hole ⊗ T)`, between conversions of the letters' bracketing
(the left unitor of `E'`, the tensorators of `U_W ⊗ −`, G4's regrouping of `Φ ⊙ (U ⊗ (U ⊗ E'))`). -/
theorem xcLS1_tz_end₇ :
    sinkAcrossZ7F F Z.eval W T.eval E' =
      whiskerLeftIso (𝟙 W ⊗ₘ (sinkAtF F Z.eval ⊗ₘ 𝟙 T.eval))
          (tlWhisk W (λ_ E').symm ≪≫ (tensorLeftComp W (𝟙 (Z.eval ⊗ T.eval)) E').symm) ≪≫
        compNat (xcLS1_tz_COL₆W W F ιZ ιT) (xcLS1_tz_COL₇W W E' F ιZ ιT ιn') ≪≫
        whiskerRightIso (tensorLeftComp W (sinkNestF y₁ y₂ Z.eval T.eval) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E')) ≪≫
          tlWhisk W (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z.eval) T.eval)
            (tensorLeftComp y₁ (assoc y₂ Z.eval T.eval) (𝟙 y₂ ⊗ₘ E')))) (𝟙 W ⊗ₘ sinkAtF F Zn'.eval) := by
  rw [xcLS1_tz_sinkAcrossZ7F_eq, xcLS1_tz_Z7inner_eq, tlComp₂₂_whiskerLeft_first, tlComp₂₂_trans, tlComp₂₂_compNat,
    tlComp₂₂_whiskerRight_only, xcLS1_tz_COL₆W_eq W F ιZ ιT, xcLS1_tz_COL₇W_eq W E' F ιZ ιT ιn']
  simp only [whiskerLeftIso_trans', whiskerRightIso_trans', Iso.trans_assoc]

end End7

end

end TwoDualizableData

end Cattrace
