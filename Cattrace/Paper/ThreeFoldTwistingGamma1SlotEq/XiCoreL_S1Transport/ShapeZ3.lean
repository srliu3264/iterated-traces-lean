import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ4

/-! # `XiCoreL_S1Transport.ShapeZ3`: the Z shape (piece A), part 3 — the columns of the brick as three-row pastings (statements)

The brick `sinkAcrossZF F Z W T E E'` is the horizontal pasting of five squares along `cross'`; each is written as a vertical pasting of a
bookkeeping square (the pair-grouping `a•_{y₁,y₂,·}` carried along), a square of `𝕋` and a square of `𝔼`, between the splittings `φᵢ` of the
sink verticals `Vᵢ` into the three rows' verticals `Sᵢ`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Columns
variable (W : B) {Z T Zn Zn' : Obj B} (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval}
  {en' : Zn'.eval ⟶ Zn'.eval} (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-! ### The boundary objects (hole = the bundle) and the frames -/

/-- `h ⊗ (W ⊗ T)`, before `a•`. -/
abbrev xcLS1_tz_o₁ : Obj (Option B) := xcLS1_tz_h.tensor ((xcLS1_tz_z W).tensor (xcLS1_tz_z T.eval))
/-- `(h ⊗ W) ⊗ T`, before `b ▷ T`. -/
abbrev xcLS1_tz_o₂ : Obj (Option B) := (xcLS1_tz_h.tensor (xcLS1_tz_z W)).tensor (xcLS1_tz_z T.eval)
/-- `(W ⊗ h) ⊗ T`, before `a`. -/
abbrev xcLS1_tz_o₃ : Obj (Option B) := ((xcLS1_tz_z W).tensor xcLS1_tz_h).tensor (xcLS1_tz_z T.eval)
/-- `W ⊗ (h ⊗ T)`, after `a`. -/
abbrev xcLS1_tz_o₄ : Obj (Option B) := (xcLS1_tz_z W).tensor (xcLS1_tz_h.tensor (xcLS1_tz_z T.eval))

/-- `F ⊗ eZ ≅ F ⊗ U_Z`. -/
abbrev xcLS1_tz_κZ : F ⊗ₘ eZ ≅ F ⊗ₘ 𝟙 Z.eval := (tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)

/-! ### The frames at the four middle boundaries (the composition constraints and the conjugations of `Word.transport`), with their types
written on the strands; they are kept atomic in every `simp`. -/

/-- The sink `s = a• ⊙ ((F ⊗ U_Z) ⊙ L_Z)` split in two at boundary `i` (`Obj.homComp`). -/
abbrev xcLS1_tz_hC₁ : sinkAtF F Z.eval ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval) ≅
    (assocInv y₁ y₂ Z.eval ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) ≫ (((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) :=
  Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) (xcLS1_tz_o₁ W (T := T))
abbrev xcLS1_tz_hC₂ : (sinkAtF F Z.eval ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval ≅
    ((assocInv y₁ y₂ Z.eval ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval) ≫ ((((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval) :=
  Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) (xcLS1_tz_o₂ W (T := T))
abbrev xcLS1_tz_hC₃ : (𝟙 W ⊗ₘ sinkAtF F Z.eval) ⊗ₘ 𝟙 T.eval ≅
    ((𝟙 W ⊗ₘ assocInv y₁ y₂ Z.eval) ⊗ₘ 𝟙 T.eval) ≫ ((𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval)) ⊗ₘ 𝟙 T.eval) :=
  Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) (xcLS1_tz_o₃ W (T := T))
abbrev xcLS1_tz_hC₄ : 𝟙 W ⊗ₘ (sinkAtF F Z.eval ⊗ₘ 𝟙 T.eval) ≅
    (𝟙 W ⊗ₘ (assocInv y₁ y₂ Z.eval ⊗ₘ 𝟙 T.eval)) ≫ (𝟙 W ⊗ₘ (((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 T.eval)) :=
  Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) (xcLS1_tz_o₄ W (T := T))
/-- `(F ⊗ U_Z) ⊙ L_Z` split at boundary `i`. -/
abbrev xcLS1_tz_hC'₁ : ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval) ≅
    ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) ≫ (lunit Z.eval ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) :=
  Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (xcLS1_tz_o₁ W (T := T))
abbrev xcLS1_tz_hC'₂ : (((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval ≅
    (((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval) ≫ ((lunit Z.eval ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval) :=
  Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (xcLS1_tz_o₂ W (T := T))
abbrev xcLS1_tz_hC'₃ : (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval)) ⊗ₘ 𝟙 T.eval ≅
    ((𝟙 W ⊗ₘ (F ⊗ₘ 𝟙 Z.eval)) ⊗ₘ 𝟙 T.eval) ≫ ((𝟙 W ⊗ₘ lunit Z.eval) ⊗ₘ 𝟙 T.eval) :=
  Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (xcLS1_tz_o₃ W (T := T))
abbrev xcLS1_tz_hC'₄ : 𝟙 W ⊗ₘ (((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 T.eval) ≅
    (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval)) ≫ (𝟙 W ⊗ₘ (lunit Z.eval ⊗ₘ 𝟙 T.eval)) :=
  Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (xcLS1_tz_o₄ W (T := T))
/-- `F ⊗ eZ ≅ F ⊗ U_Z` on the strands at boundary `i` (`Obj.homMapIso`). -/
abbrev xcLS1_tz_hMκ₁ : (F ⊗ₘ eZ) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval) ≅ (F ⊗ₘ 𝟙 Z.eval) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval) :=
  Obj.homMapIso (xcLS1_tz_κZ F ιZ) (xcLS1_tz_o₁ W (T := T))
abbrev xcLS1_tz_hMκ₂ : ((F ⊗ₘ eZ) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval ≅ ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval :=
  Obj.homMapIso (xcLS1_tz_κZ F ιZ) (xcLS1_tz_o₂ W (T := T))
abbrev xcLS1_tz_hMκ₃ : (𝟙 W ⊗ₘ (F ⊗ₘ eZ)) ⊗ₘ 𝟙 T.eval ≅ (𝟙 W ⊗ₘ (F ⊗ₘ 𝟙 Z.eval)) ⊗ₘ 𝟙 T.eval :=
  Obj.homMapIso (xcLS1_tz_κZ F ιZ) (xcLS1_tz_o₃ W (T := T))
abbrev xcLS1_tz_hMκ₄ : 𝟙 W ⊗ₘ ((F ⊗ₘ eZ) ⊗ₘ 𝟙 T.eval) ≅ 𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval) :=
  Obj.homMapIso (xcLS1_tz_κZ F ιZ) (xcLS1_tz_o₄ W (T := T))
/-- `ℓ_Z ≅ L_Z` on the strands at boundary `i`. -/
abbrev xcLS1_tz_hMℓ₁ : xcLS1_tz_ℓ Z eZ ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval) ≅ lunit Z.eval ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval) :=
  Obj.homMapIso (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_o₁ W (T := T))
abbrev xcLS1_tz_hMℓ₂ : (xcLS1_tz_ℓ Z eZ ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval ≅ (lunit Z.eval ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval :=
  Obj.homMapIso (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_o₂ W (T := T))
abbrev xcLS1_tz_hMℓ₃ : (𝟙 W ⊗ₘ xcLS1_tz_ℓ Z eZ) ⊗ₘ 𝟙 T.eval ≅ (𝟙 W ⊗ₘ lunit Z.eval) ⊗ₘ 𝟙 T.eval :=
  Obj.homMapIso (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_o₃ W (T := T))
abbrev xcLS1_tz_hMℓ₄ : 𝟙 W ⊗ₘ (xcLS1_tz_ℓ Z eZ ⊗ₘ 𝟙 T.eval) ≅ 𝟙 W ⊗ₘ (lunit Z.eval ⊗ₘ 𝟙 T.eval) :=
  Obj.homMapIso (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_o₄ W (T := T))
/-- The `𝕋`-row frames: the hole's `F ⊗ U_Z ↦ F ⊗ eZ` and the idle rest `U_T ↦ eT`. -/
abbrev xcLS1_tz_tf₁ := (xcLS1_tz_hMκ₁ W F ιZ).symm ≪≫ xcLS1_tz_ρL (F ⊗ₘ eZ) W ιT
abbrev xcLS1_tz_tf₂ := (xcLS1_tz_hMκ₂ W F ιZ).symm ≪≫ xcLS1_tz_ρR (F ⊗ₘ eZ) W ιT
abbrev xcLS1_tz_tf₃ := (xcLS1_tz_hMκ₃ W F ιZ).symm ≪≫ xcLS1_tz_ρR' (F ⊗ₘ eZ) W ιT
abbrev xcLS1_tz_tf₄ := (xcLS1_tz_hMκ₄ W F ιZ).symm ≪≫ xcLS1_tz_ρL' (F ⊗ₘ eZ) W ιT
/-- The `𝔼`-row frames: `L_Z ↦ ℓ_Z` and the idle rest. -/
abbrev xcLS1_tz_ef₁ := (xcLS1_tz_hMℓ₁ W ιZ).symm ≪≫ xcLS1_tz_ρL (xcLS1_tz_ℓ Z eZ) W ιT
abbrev xcLS1_tz_ef₂ := (xcLS1_tz_hMℓ₂ W ιZ).symm ≪≫ xcLS1_tz_ρR (xcLS1_tz_ℓ Z eZ) W ιT
abbrev xcLS1_tz_ef₃ := (xcLS1_tz_hMℓ₃ W ιZ).symm ≪≫ xcLS1_tz_ρR' (xcLS1_tz_ℓ Z eZ) W ιT
abbrev xcLS1_tz_ef₄ := (xcLS1_tz_hMℓ₄ W ιZ).symm ≪≫ xcLS1_tz_ρL' (xcLS1_tz_ℓ Z eZ) W ιT

/-! ### The three middle columns: each brick square is a framed three-row pasting (`ShapeZ4.xcLS1_tz_fr`) -/

/-- Column ₃. -/
theorem xcLS1_tz_col₃ :
    assocInvNat (sinkAtF F Z.eval) (𝟙 W) (𝟙 T.eval) =
      xcLS1_tz_fr (xcLS1_tz_hC₁ W F) (squarePaste (assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval))
        (xcLS1_tz_fr (xcLS1_tz_hC'₁ W F)
          (squarePaste (xcLS1_tz_fr (xcLS1_tz_tf₁ W F ιZ ιT) (assocInvNat (F ⊗ₘ eZ) (𝟙 W) eT) (xcLS1_tz_tf₂ W F ιZ ιT))
            (xcLS1_tz_fr (xcLS1_tz_ef₁ W ιZ ιT) (assocInvNat (xcLS1_tz_ℓ Z eZ) (𝟙 W) eT) (xcLS1_tz_ef₂ W ιZ ιT)))
          (xcLS1_tz_hC'₂ W F))) (xcLS1_tz_hC₂ W F) := by
  rw [xcLS1_tz_mid₃, xcLS1_tz_transport_sink, xcLS1_tz_transport_conj (xcLS1_tz_κZ F ιZ) (xcLS1_tz_ℓ₃ W T),
    xcLS1_tz_transport_conj (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_ℓ₃ W T)]
  rw [show Word.transport (F ⊗ₘ eZ) (xcLS1_tz_ℓ₃ W T) = assocInvNat (F ⊗ₘ eZ) (𝟙 W) (𝟙 T.eval) from rfl,
    show Word.transport (xcLS1_tz_ℓ Z eZ) (xcLS1_tz_ℓ₃ W T) = assocInvNat (xcLS1_tz_ℓ Z eZ) (𝟙 W) (𝟙 T.eval) from rfl,
    show Word.transport (assocInv y₁ y₂ Z.eval) (xcLS1_tz_ℓ₃ W T) = assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval) from rfl,
    xcLS1_tz_assocInvNat_T (F ⊗ₘ eZ) W ιT, xcLS1_tz_assocInvNat_T (xcLS1_tz_ℓ Z eZ) W ιT]
  dsimp only [Word.fill, Obj.fill, Word.eval, Obj.eval]
  show whiskerRightIso (xcLS1_tz_hC₁ W F) _ ≪≫ squarePaste (assocInvNat (assocInv y₁ y₂ Z.eval) (𝟙 W) (𝟙 T.eval))
      (whiskerRightIso (xcLS1_tz_hC'₁ W F) _ ≪≫
        squarePaste
          (whiskerRightIso (xcLS1_tz_hMκ₁ W F ιZ).symm _ ≪≫
            (whiskerRightIso (xcLS1_tz_ρL (F ⊗ₘ eZ) W ιT) _ ≪≫ assocInvNat (F ⊗ₘ eZ) (𝟙 W) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρR (F ⊗ₘ eZ) W ιT).symm) ≪≫
            whiskerLeftIso _ (xcLS1_tz_hMκ₂ W F ιZ))
          (whiskerRightIso (xcLS1_tz_hMℓ₁ W ιZ).symm _ ≪≫
            (whiskerRightIso (xcLS1_tz_ρL (xcLS1_tz_ℓ Z eZ) W ιT) _ ≪≫ assocInvNat (xcLS1_tz_ℓ Z eZ) (𝟙 W) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρR (xcLS1_tz_ℓ Z eZ) W ιT).symm) ≪≫
            whiskerLeftIso _ (xcLS1_tz_hMℓ₂ W ιZ)) ≪≫
        whiskerLeftIso _ (xcLS1_tz_hC'₂ W F).symm) ≪≫ whiskerLeftIso _ (xcLS1_tz_hC₂ W F).symm = _
  ext
  simp only [xcLS1_tz_fr, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    squarePaste_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- Column ₄. -/
theorem xcLS1_tz_col₄ :
    whiskerNatRight (braidNat (sinkAtF F Z.eval) (𝟙 W)) (𝟙 T.eval) =
      xcLS1_tz_fr (xcLS1_tz_hC₂ W F) (squarePaste (whiskerNatRight (braidNat (assocInv y₁ y₂ Z.eval) (𝟙 W)) (𝟙 T.eval))
        (xcLS1_tz_fr (xcLS1_tz_hC'₂ W F)
          (squarePaste (xcLS1_tz_fr (xcLS1_tz_tf₂ W F ιZ ιT) (whiskerNatRight (braidNat (F ⊗ₘ eZ) (𝟙 W)) eT) (xcLS1_tz_tf₃ W F ιZ ιT))
            (xcLS1_tz_fr (xcLS1_tz_ef₂ W ιZ ιT) (whiskerNatRight (braidNat (xcLS1_tz_ℓ Z eZ) (𝟙 W)) eT) (xcLS1_tz_ef₃ W ιZ ιT)))
          (xcLS1_tz_hC'₃ W F))) (xcLS1_tz_hC₃ W F) := by
  rw [xcLS1_tz_mid₄, xcLS1_tz_transport_sink, xcLS1_tz_transport_conj (xcLS1_tz_κZ F ιZ) (xcLS1_tz_ℓ₄ W T),
    xcLS1_tz_transport_conj (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_ℓ₄ W T)]
  rw [show Word.transport (F ⊗ₘ eZ) (xcLS1_tz_ℓ₄ W T) = whiskerNatRight (braidNat (F ⊗ₘ eZ) (𝟙 W)) (𝟙 T.eval) from rfl,
    show Word.transport (xcLS1_tz_ℓ Z eZ) (xcLS1_tz_ℓ₄ W T) = whiskerNatRight (braidNat (xcLS1_tz_ℓ Z eZ) (𝟙 W)) (𝟙 T.eval) from rfl,
    show Word.transport (assocInv y₁ y₂ Z.eval) (xcLS1_tz_ℓ₄ W T) = whiskerNatRight (braidNat (assocInv y₁ y₂ Z.eval) (𝟙 W)) (𝟙 T.eval) from rfl,
    xcLS1_tz_braidNat_T (F ⊗ₘ eZ) W ιT, xcLS1_tz_braidNat_T (xcLS1_tz_ℓ Z eZ) W ιT]
  dsimp only [Word.fill, Obj.fill, Word.eval, Obj.eval]
  show whiskerRightIso (xcLS1_tz_hC₂ W F) _ ≪≫ squarePaste (whiskerNatRight (braidNat (assocInv y₁ y₂ Z.eval) (𝟙 W)) (𝟙 T.eval))
      (whiskerRightIso (xcLS1_tz_hC'₂ W F) _ ≪≫
        squarePaste
          (whiskerRightIso (xcLS1_tz_hMκ₂ W F ιZ).symm _ ≪≫
            (whiskerRightIso (xcLS1_tz_ρR (F ⊗ₘ eZ) W ιT) _ ≪≫ whiskerNatRight (braidNat (F ⊗ₘ eZ) (𝟙 W)) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρR' (F ⊗ₘ eZ) W ιT).symm) ≪≫
            whiskerLeftIso _ (xcLS1_tz_hMκ₃ W F ιZ))
          (whiskerRightIso (xcLS1_tz_hMℓ₂ W ιZ).symm _ ≪≫
            (whiskerRightIso (xcLS1_tz_ρR (xcLS1_tz_ℓ Z eZ) W ιT) _ ≪≫ whiskerNatRight (braidNat (xcLS1_tz_ℓ Z eZ) (𝟙 W)) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρR' (xcLS1_tz_ℓ Z eZ) W ιT).symm) ≪≫
            whiskerLeftIso _ (xcLS1_tz_hMℓ₃ W ιZ)) ≪≫
        whiskerLeftIso _ (xcLS1_tz_hC'₃ W F).symm) ≪≫ whiskerLeftIso _ (xcLS1_tz_hC₃ W F).symm = _
  ext
  simp only [xcLS1_tz_fr, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    squarePaste_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- Column ₅. -/
theorem xcLS1_tz_col₅ :
    assocNat (𝟙 W) (sinkAtF F Z.eval) (𝟙 T.eval) =
      xcLS1_tz_fr (xcLS1_tz_hC₃ W F) (squarePaste (assocNat (𝟙 W) (assocInv y₁ y₂ Z.eval) (𝟙 T.eval))
        (xcLS1_tz_fr (xcLS1_tz_hC'₃ W F)
          (squarePaste (xcLS1_tz_fr (xcLS1_tz_tf₃ W F ιZ ιT) (assocNat (𝟙 W) (F ⊗ₘ eZ) eT) (xcLS1_tz_tf₄ W F ιZ ιT))
            (xcLS1_tz_fr (xcLS1_tz_ef₃ W ιZ ιT) (assocNat (𝟙 W) (xcLS1_tz_ℓ Z eZ) eT) (xcLS1_tz_ef₄ W ιZ ιT)))
          (xcLS1_tz_hC'₄ W F))) (xcLS1_tz_hC₄ W F) := by
  rw [xcLS1_tz_mid₅, xcLS1_tz_transport_sink, xcLS1_tz_transport_conj (xcLS1_tz_κZ F ιZ) (xcLS1_tz_ℓ₅ W T),
    xcLS1_tz_transport_conj (xcLS1_tz_ℓIso Z ιZ) (xcLS1_tz_ℓ₅ W T)]
  rw [show Word.transport (F ⊗ₘ eZ) (xcLS1_tz_ℓ₅ W T) = assocNat (𝟙 W) (F ⊗ₘ eZ) (𝟙 T.eval) from rfl,
    show Word.transport (xcLS1_tz_ℓ Z eZ) (xcLS1_tz_ℓ₅ W T) = assocNat (𝟙 W) (xcLS1_tz_ℓ Z eZ) (𝟙 T.eval) from rfl,
    show Word.transport (assocInv y₁ y₂ Z.eval) (xcLS1_tz_ℓ₅ W T) = assocNat (𝟙 W) (assocInv y₁ y₂ Z.eval) (𝟙 T.eval) from rfl,
    xcLS1_tz_assocNat_T (F ⊗ₘ eZ) W ιT, xcLS1_tz_assocNat_T (xcLS1_tz_ℓ Z eZ) W ιT]
  dsimp only [Word.fill, Obj.fill, Word.eval, Obj.eval]
  show whiskerRightIso (xcLS1_tz_hC₃ W F) _ ≪≫ squarePaste (assocNat (𝟙 W) (assocInv y₁ y₂ Z.eval) (𝟙 T.eval))
      (whiskerRightIso (xcLS1_tz_hC'₃ W F) _ ≪≫
        squarePaste
          (whiskerRightIso (xcLS1_tz_hMκ₃ W F ιZ).symm _ ≪≫
            (whiskerRightIso (xcLS1_tz_ρR' (F ⊗ₘ eZ) W ιT) _ ≪≫ assocNat (𝟙 W) (F ⊗ₘ eZ) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρL' (F ⊗ₘ eZ) W ιT).symm) ≪≫
            whiskerLeftIso _ (xcLS1_tz_hMκ₄ W F ιZ))
          (whiskerRightIso (xcLS1_tz_hMℓ₃ W ιZ).symm _ ≪≫
            (whiskerRightIso (xcLS1_tz_ρR' (xcLS1_tz_ℓ Z eZ) W ιT) _ ≪≫ assocNat (𝟙 W) (xcLS1_tz_ℓ Z eZ) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρL' (xcLS1_tz_ℓ Z eZ) W ιT).symm) ≪≫
            whiskerLeftIso _ (xcLS1_tz_hMℓ₄ W ιZ)) ≪≫
        whiskerLeftIso _ (xcLS1_tz_hC'₄ W F).symm) ≪≫ whiskerLeftIso _ (xcLS1_tz_hC₄ W F).symm = _
  ext
  simp only [xcLS1_tz_fr, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    squarePaste_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]


end Columns

end

end TwoDualizableData

end Cattrace
