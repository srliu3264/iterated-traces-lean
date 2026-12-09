import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross

/-! # `XiCoreL_S1Transport.ShapeW_B7_Defs`: the data of the last end of the W brick (the abbreviations of `ShapeW_B7_iface`)

Split of the interface `ShapeW_B7_iface` (G1 worker, W taker, 2026-10-27 10:10Z) into its data and its statement, so that the helper modules of
the proof of `xcLS1_tw_B7_sq` can import the data without importing the statement (G1 worker, B7 taker, 2026-10-27 11:00Z). The text of every
declaration is the interface's; `ShapeW_B7_iface` imports this module and keeps only the theorem. Prefix `xcLS1_tw_B7_`. No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section B7
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- The block's unit removal `ℓ = (U_I ⊗ U_W) ⊙ L_W`. -/
abbrev xcLS1_tw_B7_ℓ : unitObj B ⊗ W ⟶ W := (𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W

/-- `ℓ ≅ L_W`. -/
abbrev xcLS1_tw_B7_ℓIso : xcLS1_tw_B7_ℓ W ≅ lunit W :=
  whiskerRightIso ((tensorFun B).mapId (unitObj B, W)) (lunit W) ≪≫ λ_ (lunit W)

/-- The target of the block template, `h ⊗ ((Z₁ ⊗ Z₂) ⊗ T)` (the hole `h` the bundle). -/
abbrev xcLS1_tw_B7_mt : Obj (Option B) :=
  (Obj.atom none).tensor (((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))).tensor (Obj.atom (some T)))

/-- The idle rest at the bundle station, `e_Y = (U_{Z₁} ⊗ U_{Z₂}) ⊗ U_T`. -/
abbrev xcLS1_tw_B7_eY : (Z₁ ⊗ Z₂) ⊗ T ⟶ (Z₁ ⊗ Z₂) ⊗ T := (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T

/-- The idle rest at the end station, `e_R = U_{Z₁} ⊗ (U_{Z₂} ⊗ U_T)`. -/
abbrev xcLS1_tw_B7_eR : Z₁ ⊗ (Z₂ ⊗ T) ⟶ Z₁ ⊗ (Z₂ ⊗ T) := 𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ 𝟙 T)

/-- The junction with the middle: `sinkAtF F W ⊗ e_Y` split by the composition constraints of the template's target into the `a•`-letter,
the `(F ⊗ U_W)`-sink and the unit removal `ℓ` (both whiskered by `e_Y`). -/
def xcLS1_tw_B7_ξ₆ :
    sinkAtF F W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T ≅
      (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) ≫
        (((F ⊗ₘ 𝟙 W) ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) ≫ (xcLS1_tw_B7_ℓ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)) :=
  Obj.homComp (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) (xcLS1_tw_B7_mt Z₁ Z₂ T) ≪≫
    whiskerLeftIso _ (Obj.homComp (F ⊗ₘ 𝟙 W) (lunit W) (xcLS1_tw_B7_mt Z₁ Z₂ T) ≪≫
      whiskerLeftIso _ (Obj.homMapIso (xcLS1_tw_B7_ℓIso W) (xcLS1_tw_B7_mt Z₁ Z₂ T)).symm)

/-- `T₆`: the transport square of `a(u,W,(Z₁Z₂)T)`. -/
abbrev xcLS1_tw_B7_T₆ := assocNat F (𝟙 W) (xcLS1_tw_B7_eY Z₁ Z₂ T)

/-- `E₆`: the erase square of `a(u,W,(Z₁Z₂)T)` (𝔼's sixth square at `e := U_T`). -/
abbrev xcLS1_tw_B7_E₆ :=
  ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (xcLS1_tw_B7_eY Z₁ Z₂ T) ≪≫
    whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) (xcLS1_tw_B7_eY Z₁ Z₂ T)) _ ≪≫ α_ _ _ _

/-- `T₇`: the transport square of the idle letter `u ◁ W ◁ a(Z₁,Z₂,T)`. -/
abbrev xcLS1_tw_B7_T₇ := whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 T)))

/-- `E₇`: the erase square of the idle letter (𝔼's seventh square at `e := U_T`). -/
abbrev xcLS1_tw_B7_E₇ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 T)))) _ ≪≫ α_ _ _ _

/-- The statement's unit constraint `ι₇` of the end station's idle rest. -/
abbrev xcLS1_tw_B7_ι₇ : 𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T ≅ 𝟙 (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))) :=
  xcLS1_tιCons W (xcLS1_tιCons Z₁ (xcLS1_tιCons Z₂ (Iso.refl (𝟙 T))))

/-- The statement's unit constraint `ι₆` of the bundle station's idle rest. -/
abbrev xcLS1_tw_B7_ι₆ : 𝟙 W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T ≅ 𝟙 (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)) :=
  xcLS1_tιCons W (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T)))

/-- The bookkeeping between the template's last letters and G4's: the idle unit `e_Y ≅ U_Y`, the pentagon `pentVar₁`, the `a•`-square at the idle
letter (`slotKappaInv`, backwards) and the merge of the idle letter into `srcNest` (`tensorLeftComp y₁`). -/
def xcLS1_tw_B7_ψ :
    (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) ≫
        (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))) ≅
      (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T) ≫
          (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))))) ≫
        assocInv y₁ y₂ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W))
      (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T))))) _ ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₁ y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T)) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerLeftIso _ (slotKappaInv y₁ y₂ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T))
      (tensorLeftComp y₁ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T)) (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)))) _

end B7

end

end TwoDualizableData

end Cattrace
