import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.C
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.A
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkBackCore
import Cattrace.Bicategory.Monoidal.BraidingNatLunit

/-!
# Support for the right reading lemmas of block C' (`lem_right_composite_closed_core`, part HandRead.Support.C)

The generic cores of the rungs `hsR_C*` (RIGHT_HAND.md §1.1 row C'), the `κ°`-cells `k1°, k3°, k10°, k11°, k14°, k16°` of the upper
datum typed in the atoms of `d` (`hsRK1`, `hsRK3`, `hsRK10`, `hsRK11`, `hsRK14`, `hsRK16`, continuing `hsRK8`, `hsRK12`, `hsRK5`,
`hsRK6`, `hsRK9`, `hsRK2` of HandRead.A), the frame lemmas by which a rung follows from its core, and the cores read at the datum:

* the diamond of `a`'s naturality around the box interchange (`hsRAf_assocNat_diamond_core`, the mirror of `diamond_core`; row k13⁻¹);
* the merges of the sink's three factors and of the two source factors against the box moves under `U_{A*}`
  (`tensorLeftComp_isModif`, `tensorLeftComp₃_isModif`; rows k10⁻¹, k3⁻¹);
* the seven-fold merge of the triangle against the dictionary's splits and `pentRTStar` (`hsRAf_merge5`, `hsRAfG1_core`; row k1⁻¹);
* the source block against `srcEmptyPast` (`hsRAf_srcBlock`; rows k7⁻¹-k4⁻¹);
* the sink back across the crossing with the bundle shrinking (`hsRAfGen_sinkBackCross`, the mirror of `hsGen_sinkAcrossCross`;
  row k14⁻¹) -- the frozen statement, proved by G2 through SlotUnitForms.SinkBackCore and `braidNat_lunit`.

G4 worker af.
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section AssocDiamond

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (X : B) {Y Z : B} (f : Y ⟶ Y) (g : Z ⟶ Z)

set_option quotPrecheck false

local notation "aX" => assoc X Y Z
local notation "T₁a" => (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ 𝟙 X)) ((tensorFun B).mapComp (𝟙 Y ×ₘ g) (f ×ₘ 𝟙 Z)))
local notation "T₁b" => (tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g)) (𝟙 X ×ₘ (f ⊗ₘ 𝟙 Z))
local notation "T₂a" => (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ 𝟙 X)) ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (𝟙 Y ×ₘ g)))
local notation "T₂b" => (tensorFun B).mapComp (𝟙 X ×ₘ (f ⊗ₘ 𝟙 Z)) (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g))
local notation "S₁a" => (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ f)) (Iso.refl (g ≫ 𝟙 Z)))
local notation "S₁b" => (tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g) ((𝟙 X ⊗ₘ f) ×ₘ 𝟙 Z)
local notation "S₂a" => (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ 𝟙 Y)) (Iso.refl (𝟙 Z ≫ g)))
local notation "S₂b" => (tensorFun B).mapComp ((𝟙 X ⊗ₘ f) ×ₘ 𝟙 Z) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)
local notation "θT" => (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ (tensorFun B).map₂ (((λ_ f).hom ≫ (ρ_ f).inv) ×ₘ ((ρ_ g).hom ≫ (λ_ g).inv)))
local notation "θS" => (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((λ_ f).hom ≫ (ρ_ f).inv)) ×ₘ ((ρ_ g).hom ≫ (λ_ g).inv))
local notation "Wb" => ((𝟙 X ⊗ₘ f) ⊗ₘ 𝟙 Z)
local notation "Gb" => ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g)

/-- **The diamond of `a`'s naturality around the box interchange** (the mirror of `diamond_core`): the two pastings of
`assocNat (U, f, g)` around the interchange of `(U ⊗ f) ⊗ U` and `(U ⊗ U) ⊗ g` (through `tensorIdLeft`) agree — `assocNat_comp` twice,
`assocNat_natural` at the unitors, the tensorator identities `diamond_T`, `diamond_S`. -/
theorem hsRAf_assocNat_diamond_core :
    ((tensorIdLeft X Y g).hom ▷ Wb ≫ (blockInterchange (𝟙 X ⊗ₘ f) g).hom ≫ Wb ◁ (tensorIdLeft X Y g).inv) ▷ aX ≫
        (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (assocNat (𝟙 X) (𝟙 Y) g)).hom =
      (squarePaste (assocNat (𝟙 X) (𝟙 Y) g) (assocNat (𝟙 X) f (𝟙 Z))).hom ≫ aX ◁ (tlComp₂₂ X (blockInterchange f g)).hom := by
  have h1 : (assocNat (𝟙 X ≫ 𝟙 X) (𝟙 Y ≫ f) (g ≫ 𝟙 Z)).hom =
      (S₁a).hom ▷ aX ≫ (S₁b).hom ▷ aX ≫ (squarePaste (assocNat (𝟙 X) (𝟙 Y) g) (assocNat (𝟙 X) f (𝟙 Z))).hom ≫
        aX ◁ (T₁b).inv ≫ aX ◁ (T₁a).inv := by
    rw [assocNat_comp]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
      comp_whiskerRight, whiskerLeft_comp]
  have h2 : (assocNat (𝟙 X ≫ 𝟙 X) (f ≫ 𝟙 Y) (𝟙 Z ≫ g)).hom =
      (S₂a).hom ▷ aX ≫ (S₂b).hom ▷ aX ≫ (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (assocNat (𝟙 X) (𝟙 Y) g)).hom ≫
        aX ◁ (T₂b).inv ≫ aX ◁ (T₂a).inv := by
    rw [assocNat_comp]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
      comp_whiskerRight, whiskerLeft_comp]
  have hn := assocNat_natural (𝟙 (𝟙 X ≫ 𝟙 X)) ((λ_ f).hom ≫ (ρ_ f).inv) ((ρ_ g).hom ≫ (λ_ g).inv)
  have dT := diamond_T X f g
  have dS := diamond_S X f g
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at dT dS
  rw [← cancel_epi ((S₁a).hom ▷ aX ≫ (S₁b).hom ▷ aX), ← cancel_mono (aX ◁ (T₂b).inv ≫ aX ◁ (T₂a).inv)]
  calc _
      = ((S₁a).hom ≫ (S₁b).hom ≫ (tensorIdLeft X Y g).hom ▷ Wb ≫ (blockInterchange (𝟙 X ⊗ₘ f) g).hom ≫
            Wb ◁ (tensorIdLeft X Y g).inv) ▷ aX ≫
          (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (assocNat (𝟙 X) (𝟙 Y) g)).hom ≫ aX ◁ (T₂b).inv ≫ aX ◁ (T₂a).inv := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (θS ≫ (S₂a).hom ≫ (S₂b).hom) ▷ aX ≫
          (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (assocNat (𝟙 X) (𝟙 Y) g)).hom ≫ aX ◁ (T₂b).inv ≫ aX ◁ (T₂a).inv := by
        rw [dS]
    _ = θS ▷ aX ≫ (assocNat (𝟙 X ≫ 𝟙 X) (f ≫ 𝟙 Y) (𝟙 Z ≫ g)).hom := by
        rw [h2]; simp only [comp_whiskerRight, Category.assoc]
    _ = (assocNat (𝟙 X ≫ 𝟙 X) (𝟙 Y ≫ f) (g ≫ 𝟙 Z)).hom ≫ aX ◁ θT := hn
    _ = (S₁a).hom ▷ aX ≫ (S₁b).hom ▷ aX ≫ (squarePaste (assocNat (𝟙 X) (𝟙 Y) g) (assocNat (𝟙 X) f (𝟙 Z))).hom ≫
          aX ◁ ((T₁b).inv ≫ (T₁a).inv ≫ θT) := by
        rw [h1]; simp only [whiskerLeft_comp, Category.assoc]
    _ = (S₁a).hom ▷ aX ≫ (S₁b).hom ▷ aX ≫ (squarePaste (assocNat (𝟙 X) (𝟙 Y) g) (assocNat (𝟙 X) f (𝟙 Z))).hom ≫
          aX ◁ ((tlComp₂₂ X (blockInterchange f g)).hom ≫ (T₂b).inv ≫ (T₂a).inv) := by
        rw [dT]
    _ = _ := by simp only [whiskerLeft_comp, Category.assoc]


/-- `(k12°)⁻¹`-type cell, generic: `(U ⊗ U) ⊗ g` read as `U_{X⊗Y} ⊗ g` (`tensorIdLeft⁻¹`), then past `a` (`assocNat (U, U, g)`). -/
noncomputable def hsRAfK12 : (𝟙 (X ⊗ Y) ⊗ₘ g) ≫ aX ≅ aX ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) :=
  whiskerRightIso (tensorIdLeft X Y g).symm aX ≪≫ assocNat (𝟙 X) (𝟙 Y) g

/-- Two nested right whiskerings of an iso's `hom` and `inv` cancel. -/
theorem hsRAf_wRwR_hom_inv {a b c e : B} {p q : a ⟶ b} (ι : p ≅ q) (W : b ⟶ c) (h : c ⟶ e) {z : a ⟶ e} (k : (p ≫ W) ≫ h ⟶ z) :
    (ι.hom ▷ W) ▷ h ≫ (ι.inv ▷ W) ▷ h ≫ k = k := by
  rw [← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, id_whiskerRight, Category.id_comp]

/-- The diamond in the dictionaries' terms: the interchange of the block `(U ⊗ f) ⊗ U` with `U_{X⊗Y} ⊗ g`, then `f` past `a` and `g`
past `a` (`k12°`), equals `g` past `a`, `f` past `a` and the engine's swap `f` past `g` under `U_X ⊗ −`. -/
theorem hsRAf_assocNat_diamond_K12 :
    (blockInterchange (𝟙 X ⊗ₘ f) g).hom ▷ aX ≫ (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (hsRAfK12 X g)).hom =
      (squarePaste (hsRAfK12 X g) (assocNat (𝟙 X) f (𝟙 Z))).hom ≫ aX ◁ (tlComp₂₂ X (blockInterchange f g)).hom := by
  have D := hsRAf_assocNat_diamond_core X f g
  have e1 : (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (hsRAfK12 X g)).hom =
      (Wb ◁ (tensorIdLeft X Y g).inv) ▷ aX ≫ (squarePaste (assocNat (𝟙 X) f (𝟙 Z)) (assocNat (𝟙 X) (𝟙 Y) g)).hom := by
    simp only [squarePaste_hom, hsRAfK12, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]
    bicategory
  have e2 : (squarePaste (hsRAfK12 X g) (assocNat (𝟙 X) f (𝟙 Z))).hom =
      ((tensorIdLeft X Y g).inv ▷ Wb) ▷ aX ≫ (squarePaste (assocNat (𝟙 X) (𝟙 Y) g) (assocNat (𝟙 X) f (𝟙 Z))).hom := by
    simp only [squarePaste_hom, hsRAfK12, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ ((𝟙 (X ⊗ Y) ⊗ₘ g) ◁ (assocNat (𝟙 X) f (𝟙 Z)).hom ≫ (tensorIdLeft X Y g).inv ▷ (aX ≫ (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)))) ⊗≫
          ((assocNat (𝟙 X) (𝟙 Y) g).hom ▷ (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 _) := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((tensorIdLeft X Y g).inv ▷ (Wb ≫ aX) ≫ Gb ◁ (assocNat (𝟙 X) f (𝟙 Z)).hom) ⊗≫
          ((assocNat (𝟙 X) (𝟙 Y) g).hom ▷ (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 _) := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  rw [e1, e2, ← cancel_epi (((tensorIdLeft X Y g).hom ▷ Wb) ▷ aX), ← Category.assoc, ← Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, Category.assoc, Category.assoc, D, hsRAf_wRwR_hom_inv]


end AssocDiamond

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

section Wrappers

variable (d : TwoDualizableData A)

/-- `(k16°)⁻¹` at the upper datum, in the atoms of `d`: the sink `C*_2` past the associator, the unit constraint. -/
noncomputable def hsRK16 :
    (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (unitObj B) A d.dual ≅
      assocInv (A ⊗ d.dual) A d.dual ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) :=
  (ShadowDatum.k16Mirror d.upperShadowDatum d.upperShadowDatum).symm

/-- `(k14°)⁻¹` at the upper datum, in the atoms of `d`: the sink `C*_2` with its associator and unitor back across `b_{A*, A ⊗ (A* ⊗ A)}`. -/
noncomputable def hsRK14 :
    braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫
        (lunit A ⊗ₘ 𝟙 d.dual) ≅
      (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A :=
  (ShadowDatum.k14Mirror d.upperShadowDatum d.upperShadowDatum).symm

/-- `(k11°)⁻¹` at the upper datum, in the atoms of `d`: a box on the last strand past `a•` under `U_{A*}`. -/
noncomputable def hsRK11 (f : A ⟶ A) :
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ f))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≅
      (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual) ⊗ₘ f)) :=
  (ShadowDatum.k11Mirror d.upperShadowDatum d.upperShadowDatum f).symm

/-- `(k10°)⁻¹` at the upper datum, in the atoms of `d`: a box past the sink `C*_2 ⊗ U_A` under `U_{A*}`. -/
noncomputable def hsRK10 (f : A ⟶ A) :
    (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual) ⊗ₘ f)) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≅
      (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) :=
  (ShadowDatum.k10Mirror d.upperShadowDatum d.upperShadowDatum f).symm

/-- `(k3°)⁻¹` at the upper datum, in the atoms of `d`: the box `f ⊗ U_I` past the source `U_A ⊗ E*` under `U_{A*}`. -/
noncomputable def hsRK3 (f : A ⟶ A) :
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (f ⊗ₘ 𝟙 (d.dual ⊗ A))) ≅
      (𝟙 d.dual ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) :=
  (ShadowDatum.k3Mirror d.upperShadowDatum d.upperShadowDatum f).symm

/-- `(k1°)⁻¹` at the upper datum, in the atoms of `d`: the seven `U_{A*} ⊗ −` factors merged into the box `U ⊗ (f ⊙ T' ⊙ g)`. -/
noncomputable def hsRK1 (f g : A ⟶ A) :
    (𝟙 d.dual ⊗ₘ f) ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ g) ≅
      𝟙 d.dual ⊗ₘ (f ≫ (d.upperShadowDatum.T ≫ g)) :=
  (ShadowDatum.k1Mirror d.upperShadowDatum d.upperShadowDatum f g).symm

/-- `hsRK3` is the interchange of the box with the source under `U_{A*} ⊗ −`. -/
theorem hsRK3_eq (f : A ⟶ A) : hsRK3 d f = tlComp₂₂ d.dual (blockInterchange f d.evDual) := by
  ext
  simp only [hsRK3, ShadowDatum.k3Mirror, tlComp₂₂, tlWhisk, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    Category.assoc]
  rfl

/-- `hsRK10` is the interchange of the box with the sink under `U_{A*} ⊗ −`. -/
theorem hsRK10_eq (f : A ⟶ A) : hsRK10 d f = tlComp₂₂ d.dual (blockInterchange d.coevDual f) := by
  ext
  simp only [hsRK10, ShadowDatum.k10Mirror, tlComp₂₂, tlWhisk, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    Category.assoc]
  rfl

/-- `hsRK11` is the box past `a•` under `U_{A*} ⊗ −` (`assocInvNat (U, U, f)`, the unit constraint). -/
theorem hsRK11_eq (f : A ⟶ A) :
    hsRK11 d f =
      tlComp₂₂ d.dual (assocInvNat (𝟙 A) (𝟙 d.dual) f ≪≫ whiskerLeftIso (assocInv A d.dual A) (tensorIdLeft A d.dual f)) := by
  ext
  simp only [hsRK11, ShadowDatum.k11Mirror, tlComp₂₂, tlWhisk, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom, Category.assoc]
  rfl

/-- `hsRK9` is the box past the left unitor under `U_{A*} ⊗ −`. -/
theorem hsRK9_eq (f : A ⟶ A) : hsRK9 d f = tlComp₂₂ d.dual (lunitNat f) := by
  ext
  simp only [hsRK9, ShadowDatum.k9Mirror, tlComp₂₂, tlWhisk, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    Category.assoc]
  rfl

/-- `hsRK2` is the box past the inverse right unitor under `U_{A*} ⊗ −` (definitionally: the inverse of `k2Mirror`). -/
theorem hsRK2_eq (f : A ⟶ A) : hsRK2 d f = tlComp₂₂ d.dual (runitInvNaturality f).symm :=
  Iso.ext (Category.assoc _ _ _)

/-- `hsRK12` is `assocNat (U, U, U ⊗ f)` with the unit constraint. -/
theorem hsRK12_eq (f : A ⟶ A) :
    hsRK12 d f = whiskerRightIso (tensorIdLeft d.dual A (𝟙 d.dual ⊗ₘ f)).symm _ ≪≫ assocNat (𝟙 d.dual) (𝟙 A) (𝟙 d.dual ⊗ₘ f) := rfl

/-- `hsRK8` is `assocNat (U, f, U)`. -/
theorem hsRK8_eq (f : A ⟶ A) : hsRK8 d f = assocNat (𝟙 d.dual) f (𝟙 (d.dual ⊗ A)) := rfl

/-- `hsRK6` is `assocNat (U, U, E*)` with the unit constraint. -/
theorem hsRK6_eq :
    hsRK6 d = whiskerRightIso (tensorIdLeft d.dual A d.evDual).symm _ ≪≫ assocNat (𝟙 d.dual) (𝟙 A) d.evDual := rfl

/-- `hsRK5` is the naturality of `R•` at `E*`, backwards. -/
theorem hsRK5_eq : hsRK5 d = (runitInvNaturality d.evDual).symm := rfl

end Wrappers

section Frame

/-- **A rung with a fixed prefix and a fixed suffix.** The hand word is `PreH ≫ s ≫ SufH`, the engine word `PreE ≫ t ≫ SufE`;
the dictionaries convert the prefix (`PreIso`), the middle (`C : s ≅ t`, `C' : s' ≅ t'`) and the suffix (`SufIso`); the hand cell `η`
acts on the middle, the engine move `κ` too. The rung follows from the core `η ≫ C'.hom = C.hom ≫ κ` by two interchanges. -/
theorem hsRAf_rung3 {a w w' z : B} {PreH PreE : a ⟶ w} (PreIso : PreH ≅ PreE) {s s' t t' : w ⟶ w'} (η : s ⟶ s')
    (C : s ≅ t) (C' : s' ≅ t') (κ : t ⟶ t') (core : η ≫ C'.hom = C.hom ≫ κ) {SufH SufE : w' ⟶ z} (SufIso : SufH ≅ SufE) :
    PreH ◁ (η ▷ SufH) ≫ PreIso.hom ▷ (s' ≫ SufH) ≫ PreE ◁ (C'.hom ▷ SufH) ≫ PreE ◁ (t' ◁ SufIso.hom) =
      PreIso.hom ▷ (s ≫ SufH) ≫ PreE ◁ (C.hom ▷ SufH) ≫ PreE ◁ (t ◁ SufIso.hom) ≫ PreE ◁ (κ ▷ SufE) := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, core, comp_whiskerRight, whiskerLeft_comp_assoc]
  congr 2
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

end Frame

section C3Core

variable (d : TwoDualizableData A) (P : A ⟶ A)

/-- The engine's cell of `hsRCStep7` (`P` past the top source `U_A ⊗ E*` with the unitor), as `compNat`. -/
theorem hsRAfC3_eng_eq :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm :
        P ≫ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) =
      compNat (runitInvNaturality P) (blockInterchange P d.evDual).symm := rfl

/-- **The core of row k3⁻¹**: the hand's `k3⁻¹` (the interchange under `U_{A*}`), `k2⁻¹` (the unitor naturality under `U_{A*}`) and the
merge of the two source factors is the merge first, then the engine's `P` past the merged top source (`tensorLeftComp_isModif`). -/
theorem hsRAfC3_core :
    (𝟙 d.dual ⊗ₘ runitInv A) ◁ (hsRK3 d P).hom ≫ (α_ _ _ _).inv ≫ (hsRK2 d P).hom ▷ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫
        (α_ _ _ _).hom ≫ (𝟙 d.dual ⊗ₘ P) ◁ (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom =
      (α_ _ _ _).inv ≫ (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)).hom ▷ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (tlComp₂₂ d.dual (compNat (runitInvNaturality P) (blockInterchange P d.evDual).symm)).inv := by
  have h := (tensorLeftComp_isModif d.dual (runitInvNaturality P) (blockInterchange P d.evDual).symm).eq
  simp only [← tlComp₂₂_eq_whiskerNatLeft] at h
  rw [tlComp₂₂_symm, compNat_hom, ← Iso.eq_comp_inv] at h
  rw [hsRK3_eq, hsRK2_eq, tlComp₂₂_symm, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, Iso.symm_hom, Iso.symm_inv]

end C3Core

section C3

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The hand's suffix after the source and the box `P ⊗ U` (rows k3⁻¹): the sink factors, `N`, the crossing, `M`, the end. -/
abbrev hsRAfC3Suf : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫
    (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev
/-- The engine's suffix: the sink as one event, `N`, the crossing, `M`, the end. -/
abbrev hsRAfC3SufE : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
    (braid A d.dual) ≫ d.ev
/-- The suffix pieces of the dictionaries of rows k4⁻¹-k1⁻¹: the three-fold tensorator on the sink and the unit. -/
noncomputable def hsRAfC3SufIso : hsRAfC3Suf d M N ≅ hsRAfC3SufE d M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A))
      ((𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫ Iso.refl _

/-- The hand's middle before row k3⁻¹: `R•_A`, the source `U_A ⊗ E*`, the box `P ⊗ U` (under `U_{A*}`). -/
abbrev hsRAfC3s14 : d.dual ⊗ A ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))
/-- The hand's middle after row k3⁻¹: `R•_A`, the box `P ⊗ U_I`, the source. -/
abbrev hsRAfC3s15 : d.dual ⊗ A ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))
/-- The engine's middle before `hsRCStep7`: the top source as one event, the box `P ⊗ U`. -/
abbrev hsRAfC3t6 : d.dual ⊗ A ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))
/-- The engine's middle after `hsRCStep7`: the box `P`, the top source. -/
abbrev hsRAfC3t7 : d.dual ⊗ A ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)))

/-- The middle piece of `hsRCDict14`: the merge of the two source factors. -/
noncomputable def hsRAfC3C14 : hsRAfC3s14 d P ≅ hsRAfC3t6 d P :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)) _
/-- The middle piece of `hsRCDict15`: `k2°` (the box past `R•_A`), then the merge of the two source factors. -/
noncomputable def hsRAfC3C15 : hsRAfC3s15 d P ≅ hsRAfC3t7 d P :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK2 d P) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual))
/-- The hand cell of row k3⁻¹ on the middle. -/
abbrev hsRAfC3Eta : hsRAfC3s14 d P ⟶ hsRAfC3s15 d P := (𝟙 d.dual ⊗ₘ runitInv A) ◁ (hsRK3 d P).hom
/-- The engine's cell of `hsRCStep7` on the middle. -/
abbrev hsRAfC3Kappa : hsRAfC3t6 d P ⟶ hsRAfC3t7 d P :=
  (tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).inv

/-- The core of row k3⁻¹ in the frame's terms. -/
theorem hsRAfC3_core' : hsRAfC3Eta d P ≫ (hsRAfC3C15 d P).hom = (hsRAfC3C14 d P).hom ≫ hsRAfC3Kappa d P := by
  simp only [hsRAfC3Eta, hsRAfC3Kappa, hsRAfC3C14, hsRAfC3C15, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  exact hsRAfC3_core d P

/-- A rung with a fixed prefix and a fixed suffix, the prefix untouched by the dictionaries. -/
theorem hsRAf_rung2 {a w w' z : B} (Pre : a ⟶ w) {s s' t t' : w ⟶ w'} (η : s ⟶ s')
    (C : s ≅ t) (C' : s' ≅ t') (κ : t ⟶ t') (core : η ≫ C'.hom = C.hom ≫ κ) {SufH SufE : w' ⟶ z} (SufIso : SufH ≅ SufE) :
    Pre ◁ (η ▷ SufH) ≫ Pre ◁ (C'.hom ▷ SufH) ≫ Pre ◁ (t' ◁ SufIso.hom) =
      Pre ◁ (C.hom ▷ SufH) ≫ Pre ◁ (t ◁ SufIso.hom) ≫ Pre ◁ (κ ▷ SufE) := by
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, core, comp_whiskerRight, whiskerLeft_comp_assoc]
  congr 1
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

end C3

section C10Core

variable (d : TwoDualizableData A) (N : A ⟶ A)

/-- The engine's `sinkBottomPast` at `(C*_2, N)` as the pasting of its three squares (`a•`-naturality with the unit constraint, the
interchange with the sink, the unitor naturality). -/
theorem hsRAfC10_sink_eq :
    sinkBottomPast d.coevDual N =
      compNat (assocInvNat (𝟙 A) (𝟙 d.dual) N ≪≫ whiskerLeftIso (assocInv A d.dual A) (tensorIdLeft A d.dual N))
        (compNat (blockInterchange d.coevDual N) (lunitNat N)) := by
  ext
  simp only [sinkBottomPast, compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- **The core of row k10⁻¹** (with the bookkeeping rows k11⁻¹ and k9°): the hand's three box moves under `U_{A*}` (`k11⁻¹`, `k10⁻¹`,
`k9°`) followed by the merge of the sink's three factors is the merge followed by the engine's `sinkBottomPast` under `U_{A*}`
(`tensorLeftComp₃_isModif`). -/
theorem hsRAfC10_core :
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
        (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)).hom =
      (α_ _ _ _).inv ≫ (hsRK11 d N).hom ▷ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ≫ (α_ _ _ _).hom ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁
          ((α_ _ _ _).inv ≫ (hsRK10 d N).hom ▷ (𝟙 d.dual ⊗ₘ lunit A) ≫ (α_ _ _ _).hom ≫
            (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ◁ (hsRK9 d N).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ (𝟙 d.dual ⊗ₘ N) := by
  have h := (tensorLeftComp₃_isModif d.dual
    (assocInvNat (𝟙 A) (𝟙 d.dual) N ≪≫ whiskerLeftIso (assocInv A d.dual A) (tensorIdLeft A d.dual N))
    (blockInterchange d.coevDual N) (lunitNat N)).eq
  simp only [← tlComp₂₂_eq_whiskerNatLeft, compNat_hom, Category.assoc] at h
  rw [hsRK11_eq, hsRK10_eq, hsRK9_eq, hsRAfC10_sink_eq]
  exact h

end C10Core

section C10

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The hand's prefix of block C' (rows k14⁻¹-k8⁻¹): `R•_I`, the source block `E* ⊗ E*`. -/
abbrev hsRAfCPreH : unitObj B ⟶ (d.dual ⊗ A) ⊗ (d.dual ⊗ A) := runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual)
/-- The engine's prefix: `E*`, `L•`, `E* ⊗ U`. -/
abbrev hsRAfCPreE : unitObj B ⟶ (d.dual ⊗ A) ⊗ (d.dual ⊗ A) :=
  d.evDual ≫ lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))
/-- The prefix pieces of the dictionaries of block C' (rows k14⁻¹-k8⁻¹). -/
noncomputable def hsRAfCPreIso : hsRAfCPreH d ≅ hsRAfCPreE d :=
  whiskerLeftIso (runitInv (unitObj B)) (unitBlockMerge d.evDual d.evDual).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫
      DualPair.lunitInvNat d.evDual) (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫ α_ _ _ _

/-- The hand's end after the sink: the crossing, the unit, `M`, the end. -/
abbrev hsRAfC10Suf : d.dual ⊗ A ⟶ unitObj B := (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev
/-- The engine's end: the crossing, `M`, the end. -/
abbrev hsRAfC10SufE : d.dual ⊗ A ⟶ unitObj B := (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev
/-- The unit removed. -/
noncomputable def hsRAfC10SufIso : hsRAfC10Suf d M ≅ hsRAfC10SufE d M := ⊗𝟙

abbrev hsRAfC10Wb : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ (d.dual ⊗ A) ⊗ (d.dual ⊗ A) := (𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)
abbrev hsRAfC10Gb' : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ (d.dual ⊗ A) ⊗ (d.dual ⊗ A) := 𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)
abbrev hsRAfC10aX : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := assoc d.dual A (d.dual ⊗ A)
abbrev hsRAfC10P' : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := 𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))
abbrev hsRAfC10N₃ : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))
abbrev hsRAfC10a : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ d.dual ⊗ ((A ⊗ d.dual) ⊗ A) := 𝟙 d.dual ⊗ₘ assocInv A d.dual A
abbrev hsRAfC10e : d.dual ⊗ ((A ⊗ d.dual) ⊗ A) ⟶ d.dual ⊗ (unitObj B ⊗ A) := 𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)
abbrev hsRAfC10l : d.dual ⊗ (unitObj B ⊗ A) ⟶ d.dual ⊗ A := 𝟙 d.dual ⊗ₘ lunit A
abbrev hsRAfC10Sk : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ d.dual ⊗ A := 𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)
abbrev hsRAfC10Tl : (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≅ hsRAfC10Sk d :=
  tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)

/-- The hand's middle before row k12⁻¹ (`hsRCHand5` after the prefix): the box `P ⊗ U`, the box `U ⊗ (U ⊗ N)`, `a`, the sink's three factors. -/
abbrev hsRAfC10s5 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ A :=
  hsRAfC10Wb d P ≫ hsRAfC10Gb' d N ≫ hsRAfC10aX d ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d
/-- The hand's middle after row k10⁻¹ (`hsRCHand8` after the prefix): `P ⊗ U`, `a`, the sink's first two factors, `U ⊗ (U_I ⊗ N)`, the unitor. -/
abbrev hsRAfC10s8 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ A :=
  hsRAfC10Wb d P ≫ hsRAfC10aX d ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ hsRAfC10l d
/-- The engine's middle before `hsRCStep5` (`hsRCWord4` after the prefix): `a`, `P`, `N` in the comb, the sink. -/
abbrev hsRAfC10t4 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ A :=
  hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10N₃ d N ≫ hsRAfC10Sk d
/-- The engine's middle after `hsRCStep5` (`hsRCWord5` after the prefix): `a`, `P`, the sink, `N`. -/
abbrev hsRAfC10t5 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ A :=
  hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10Sk d ≫ (𝟙 d.dual ⊗ₘ N)

/-- The middle pieces of `hsRCDict5`: `N` past `a` (`k12°`), `P` past `a` (`k8°`), the sink merged. -/
noncomputable def hsRAfC10C5 : hsRAfC10s5 d N P ≅ hsRAfC10t4 d N P :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (hsRAfC10Wb d P) (whiskerRightIso (hsRK12 d N) (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d)) ≪⊗≫
    whiskerRightIso (hsRK8 d P) (hsRAfC10N₃ d N ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d) ≪⊗≫
    whiskerLeftIso (hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10N₃ d N) (hsRAfC10Tl d) ≪⊗≫ Iso.refl _
/-- The middle pieces of `hsRCDict8`: `P` past `a` (`k8°`), `N` past the unitor (`k9°`), the sink merged. -/
noncomputable def hsRAfC10C8 : hsRAfC10s8 d N P ≅ hsRAfC10t5 d N P :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (hsRK8 d P) (hsRAfC10a d ≫ hsRAfC10e d ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ hsRAfC10l d) ≪⊗≫
    whiskerLeftIso (hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d) (hsRK9 d N) ≪⊗≫
    whiskerLeftIso (hsRAfC10aX d ≫ hsRAfC10P' d P) (whiskerRightIso (hsRAfC10Tl d) (𝟙 d.dual ⊗ₘ N)) ≪⊗≫ Iso.refl _
/-- The hand cells of rows k12⁻¹, k11⁻¹, k10⁻¹ on the middle. -/
noncomputable def hsRAfC10Eta : hsRAfC10s5 d N P ⟶ hsRAfC10s8 d N P :=
  𝟙 _ ⊗≫ hsRAfC10Wb d P ◁ ((hsRK12 d N).hom ▷ (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d)) ⊗≫
    (hsRAfC10Wb d P ≫ hsRAfC10aX d) ◁ ((hsRK11 d N).hom ▷ (hsRAfC10e d ≫ hsRAfC10l d)) ⊗≫
    (hsRAfC10Wb d P ≫ hsRAfC10aX d ≫ hsRAfC10a d) ◁ ((hsRK10 d N).hom ▷ hsRAfC10l d) ⊗≫ 𝟙 _
/-- The engine's cell of `hsRCStep5` on the middle. -/
noncomputable def hsRAfC10Kappa : hsRAfC10t4 d N P ⟶ hsRAfC10t5 d N P :=
  𝟙 _ ⊗≫ (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁ (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)).hom ⊗≫ 𝟙 _

/-- The core of rows k12⁻¹-k10⁻¹ in the frame's terms: `k12°` is common, `k8°` exchanges with the box moves on the sink, and the
sink part is `hsRAfC10_core`. -/
theorem hsRAfC10_core' : hsRAfC10Eta d N P ≫ (hsRAfC10C8 d N P).hom = (hsRAfC10C5 d N P).hom ≫ hsRAfC10Kappa d N P := by
  simp only [hsRAfC10Eta, hsRAfC10Kappa, hsRAfC10C5, hsRAfC10C8, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ hsRAfC10Wb d P ◁ ((hsRK12 d N).hom ▷ (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d)) ⊗≫
        ((hsRAfC10Wb d P ≫ hsRAfC10aX d) ◁
            ((α_ _ _ _).inv ≫ (hsRK11 d N).hom ▷ (hsRAfC10e d ≫ hsRAfC10l d) ≫ (α_ _ _ _).hom ≫
              hsRAfC10a d ◁ ((α_ _ _ _).inv ≫ (hsRK10 d N).hom ▷ hsRAfC10l d ≫ (α_ _ _ _).hom)) ≫
          (hsRK8 d P).hom ▷ (hsRAfC10a d ≫ hsRAfC10e d ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ hsRAfC10l d)) ⊗≫
        (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
          (hsRAfC10a d ◁ (hsRAfC10e d ◁ (hsRK9 d N).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
            (hsRAfC10Tl d).hom ▷ (𝟙 d.dual ⊗ₘ N)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ hsRAfC10Wb d P ◁ ((hsRK12 d N).hom ▷ (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d)) ⊗≫
        ((hsRK8 d P).hom ▷ (hsRAfC10N₃ d N ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d) ≫
          (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
            ((α_ _ _ _).inv ≫ (hsRK11 d N).hom ▷ (hsRAfC10e d ≫ hsRAfC10l d) ≫ (α_ _ _ _).hom ≫
              hsRAfC10a d ◁ ((α_ _ _ _).inv ≫ (hsRK10 d N).hom ▷ hsRAfC10l d ≫ (α_ _ _ _).hom))) ⊗≫
        (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
          (hsRAfC10a d ◁ (hsRAfC10e d ◁ (hsRK9 d N).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
            (hsRAfC10Tl d).hom ▷ (𝟙 d.dual ⊗ₘ N)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ hsRAfC10Wb d P ◁ ((hsRK12 d N).hom ▷ (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d)) ⊗≫
        (hsRK8 d P).hom ▷ (hsRAfC10N₃ d N ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d) ⊗≫
        (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
          ((α_ _ _ _).inv ≫ (hsRK11 d N).hom ▷ ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ≫ (α_ _ _ _).hom ≫
            (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁
              ((α_ _ _ _).inv ≫ (hsRK10 d N).hom ▷ (𝟙 d.dual ⊗ₘ lunit A) ≫ (α_ _ _ _).hom ≫
                (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ◁ (hsRK9 d N).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
            (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ (𝟙 d.dual ⊗ₘ N)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ hsRAfC10Wb d P ◁ ((hsRK12 d N).hom ▷ (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d)) ⊗≫
        (hsRK8 d P).hom ▷ (hsRAfC10N₃ d N ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d) ⊗≫
        (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
          ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁
              (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ≫
            (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)).hom) ⊗≫ 𝟙 _ := by
        rw [← hsRAfC10_core]
    _ = _ := by bicategory

end C10

section C1Core

variable (X : B) {P₀ P₁ P₂ P₃ P₄ P₅ : B} (r : P₀ ⟶ P₁) (e' : P₁ ⟶ P₂) (a : P₂ ⟶ P₃) (e : P₃ ⟶ P₄) (l : P₄ ⟶ P₅)

/-- Five `U_X ⊗ −` factors merged into one box, innermost first (the tensorators of `k1Mirror` read backwards). -/
noncomputable def hsRAfM5 :
    (𝟙 X ⊗ₘ r) ≫ (𝟙 X ⊗ₘ e') ≫ (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ e) ≫ (𝟙 X ⊗ₘ l) ≅ 𝟙 X ⊗ₘ (r ≫ (e' ≫ (a ≫ (e ≫ l)))) :=
  whiskerLeftIso (𝟙 X ⊗ₘ r) (whiskerLeftIso (𝟙 X ⊗ₘ e') (tensorLeftComp₃ X a e l)) ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ r) (tensorLeftComp X e' (a ≫ (e ≫ l))) ≪≫ tensorLeftComp X r (e' ≫ (a ≫ (e ≫ l)))

/-- The structural rebracketing from the right-nested five-fold composite to the left-nested one. -/
noncomputable def hsRAfTT : r ≫ (e' ≫ (a ≫ (e ≫ l))) ≅ (((r ≫ e') ≫ a) ≫ e) ≫ l :=
  (α_ r e' (a ≫ (e ≫ l))).symm ≪≫ (α_ ((r ≫ e') ≫ a) e l ≪≫ α_ (r ≫ e') a (e ≫ l)).symm

/-- **Triangle close, generic**: the five factors merged innermost-first and rebracketed is the merge of the first two, the merge of the
last three, and the engine's split of the left-nested composite read backwards (`tensorLeftComp_assoc'`, one interchange). -/
theorem hsRAf_merge5 :
    (hsRAfM5 X r e' a e l).hom ≫ (tlWhisk X (hsRAfTT r e' a e l)).hom =
      (α_ _ _ _).inv ≫ (tensorLeftComp X r e').hom ▷ ((𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ e) ≫ (𝟙 X ⊗ₘ l)) ≫
        (𝟙 X ⊗ₘ (r ≫ e')) ◁ (tensorLeftComp₃ X a e l).hom ≫
        (tlComp₁₂ X (α_ ((r ≫ e') ≫ a) e l ≪≫ α_ (r ≫ e') a (e ≫ l))).inv := by
  simp only [hsRAfM5, hsRAfTT, tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  have hA : (𝟙 X ⊗ₘ r) ◁ (tensorLeftComp X e' (a ≫ (e ≫ l))).hom ≫ (tensorLeftComp X r (e' ≫ (a ≫ (e ≫ l)))).hom =
      (α_ _ _ _).inv ≫ (tensorLeftComp X r e').hom ▷ (𝟙 X ⊗ₘ (a ≫ (e ≫ l))) ≫
        (tensorLeftComp X (r ≫ e') (a ≫ (e ≫ l))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ r e' (a ≫ (e ≫ l))).hom) := by
    rw [← tensorLeftComp_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hA, ← PrelaxFunctor.map₂_comp,
    show (𝟙 (𝟙 X) ×ₘ (α_ r e' (a ≫ (e ≫ l))).hom) ≫
        (𝟙 (𝟙 X) ×ₘ ((α_ r e' (a ≫ (e ≫ l))).inv ≫ (α_ (r ≫ e') a (e ≫ l)).inv ≫ (α_ ((r ≫ e') ≫ a) e l).inv)) =
      (𝟙 (𝟙 X) ×ₘ ((α_ (r ≫ e') a (e ≫ l)).inv ≫ (α_ ((r ≫ e') ≫ a) e l).inv)) from Prod.ext (by simp) (by simp)]
  calc _ = 𝟙 _ ⊗≫ (((𝟙 X ⊗ₘ r) ≫ (𝟙 X ⊗ₘ e')) ◁ (tensorLeftComp₃ X a e l).hom ≫
          (tensorLeftComp X r e').hom ▷ (𝟙 X ⊗ₘ (a ≫ (e ≫ l)))) ⊗≫
        ((tensorLeftComp X (r ≫ e') (a ≫ (e ≫ l))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((α_ (r ≫ e') a (e ≫ l)).inv ≫ (α_ ((r ≫ e') ≫ a) e l).inv))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp X r e').hom ▷ ((𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ e) ≫ (𝟙 X ⊗ₘ l)) ≫
          (𝟙 X ⊗ₘ (r ≫ e')) ◁ (tensorLeftComp₃ X a e l).hom) ⊗≫
        ((tensorLeftComp X (r ≫ e') (a ≫ (e ≫ l))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((α_ (r ≫ e') a (e ≫ l)).inv ≫ (α_ ((r ≫ e') ≫ a) e l).inv))) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end C1Core

section C1Gen

variable (X : B) (co : unitObj B ⟶ X ⊗ A) (ev : A ⊗ X ⟶ unitObj B) (f g : A ⟶ A)

/-- The triangle `T'` of an upper datum with dual `X`, coevaluation `co`, evaluation `ev` (right-nested, as `triangleOneCellDual`). -/
abbrev hsRAfG1T : A ⟶ A := runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))
/-- The same five factors left-nested (the shape of `T*_A`). -/
abbrev hsRAfG1TS : A ⟶ A := (((runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ assocInv A X A) ≫ (ev ⊗ₘ 𝟙 A)) ≫ lunit A

/-- `k2Mirror` in raw atoms (definitionally `ShadowDatum.k2Mirror` at an upper datum with these atoms). -/
noncomputable def hsRAfG1K2 :
    (𝟙 X ⊗ₘ f) ≫ (𝟙 X ⊗ₘ runitInv A) ≅ (𝟙 X ⊗ₘ runitInv A) ≫ (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) :=
  tensorLeftComp X f (runitInv A) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((runitEquiv B).inv.naturality f)) ≪≫
    (tensorLeftComp X (runitInv A) (f ⊗ₘ 𝟙 (unitObj B))).symm

/-- `k1Mirror` in raw atoms (definitionally `ShadowDatum.k1Mirror` at an upper datum with these atoms). -/
noncomputable def hsRAfG1K1 :
    𝟙 X ⊗ₘ (f ≫ ((runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ g)) ≅
      (𝟙 X ⊗ₘ f) ≫ (𝟙 X ⊗ₘ runitInv A) ≫ (𝟙 X ⊗ₘ (𝟙 A ⊗ₘ co)) ≫ (𝟙 X ⊗ₘ assocInv A X A) ≫ (𝟙 X ⊗ₘ (ev ⊗ₘ 𝟙 A)) ≫
        (𝟙 X ⊗ₘ lunit A) ≫ (𝟙 X ⊗ₘ g) :=
  ((tensorLeftComp X f ((runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ g)).symm ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ f)
      ((tensorLeftComp X (runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) g).symm ≪≫
        whiskerRightIso
          ((tensorLeftComp X (runitInv A) ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))).symm ≪≫
            whiskerLeftIso (𝟙 X ⊗ₘ runitInv A)
              ((tensorLeftComp X (𝟙 A ⊗ₘ co) (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A))).symm ≪≫
                whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 A ⊗ₘ co))
                  ((tensorLeftComp X (assocInv A X A) ((ev ⊗ₘ 𝟙 A) ≫ lunit A)).symm ≪≫
                    whiskerLeftIso (𝟙 X ⊗ₘ assocInv A X A) (tensorLeftComp X (ev ⊗ₘ 𝟙 A) (lunit A)).symm)))
          (𝟙 X ⊗ₘ g))) ≪⊗≫
    Iso.refl _

abbrev hsRAfG1rest : X ⊗ (A ⊗ unitObj B) ⟶ X ⊗ A :=
  (𝟙 X ⊗ₘ (𝟙 A ⊗ₘ co)) ≫ (𝟙 X ⊗ₘ assocInv A X A) ≫ (𝟙 X ⊗ₘ (ev ⊗ₘ 𝟙 A)) ≫ (𝟙 X ⊗ₘ lunit A) ≫ (𝟙 X ⊗ₘ g)
abbrev hsRAfG1s15 : X ⊗ A ⟶ X ⊗ A :=
  (𝟙 X ⊗ₘ runitInv A) ≫ (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) ≫ hsRAfG1rest X co ev g
abbrev hsRAfG1s17 : X ⊗ A ⟶ X ⊗ A := 𝟙 X ⊗ₘ (f ≫ ((runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ g))
abbrev hsRAfG1Src : X ⊗ A ⟶ X ⊗ (A ⊗ (X ⊗ A)) := 𝟙 X ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ co))
abbrev hsRAfG1Sk : X ⊗ (A ⊗ (X ⊗ A)) ⟶ X ⊗ A := 𝟙 X ⊗ₘ (assocInv A X A ≫ (ev ⊗ₘ 𝟙 A) ≫ lunit A)
abbrev hsRAfG1t7 : X ⊗ A ⟶ X ⊗ A := (𝟙 X ⊗ₘ f) ≫ hsRAfG1Src X co ≫ hsRAfG1Sk X ev ≫ (𝟙 X ⊗ₘ g)
abbrev hsRAfG1t8 : X ⊗ A ⟶ X ⊗ A := (𝟙 X ⊗ₘ f) ≫ (𝟙 X ⊗ₘ ((((runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ assocInv A X A) ≫ (ev ⊗ₘ 𝟙 A)) ≫ lunit A)) ≫ (𝟙 X ⊗ₘ g)

noncomputable def hsRAfG1C15 : hsRAfG1s15 X co ev f g ≅ hsRAfG1t7 X co ev f g :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hsRAfG1K2 X f).symm (hsRAfG1rest X co ev g) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ f) (whiskerRightIso (tensorLeftComp X (runitInv A) (𝟙 A ⊗ₘ co))
      ((𝟙 X ⊗ₘ assocInv A X A) ≫ (𝟙 X ⊗ₘ (ev ⊗ₘ 𝟙 A)) ≫ (𝟙 X ⊗ₘ lunit A) ≫ (𝟙 X ⊗ₘ g))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ f) ≫ hsRAfG1Src X co)
      (whiskerRightIso (tensorLeftComp₃ X (assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A)) (𝟙 X ⊗ₘ g)) ≪⊗≫ Iso.refl _
noncomputable def hsRAfG1C17 (tt : (runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) ≅ ((((runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ assocInv A X A) ≫ (ev ⊗ₘ 𝟙 A)) ≫ lunit A)) : hsRAfG1s17 X co ev f g ≅ hsRAfG1t8 X co ev f g :=
  (tensorLeftComp X f ((runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ g)).symm ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ f) ((tensorLeftComp X (runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) g).symm ≪≫
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) tt)) (𝟙 X ⊗ₘ g))
noncomputable def hsRAfG1Eta : hsRAfG1s15 X co ev f g ⟶ hsRAfG1s17 X co ev f g :=
  𝟙 _ ⊗≫ (hsRAfG1K2 X f).symm.hom ▷ hsRAfG1rest X co ev g ⊗≫ (hsRAfG1K1 X co ev f g).symm.hom
noncomputable def hsRAfG1Kappa : hsRAfG1t7 X co ev f g ⟶ hsRAfG1t8 X co ev f g :=
  𝟙 _ ⊗≫ (𝟙 X ⊗ₘ f) ◁ ((tlComp₁₂ X ((α_ _ _ _ ≪≫ α_ _ _ _ :
    ((((runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ assocInv A X A) ≫ (ev ⊗ₘ 𝟙 A)) ≫ lunit A) ≅ (runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ (assocInv A X A ≫ (ev ⊗ₘ 𝟙 A) ≫ lunit A)))).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫ 𝟙 _

/-- **The core of rows k2⁻¹-k1⁻¹, generic**: `k2°` is common; the seven-fold merge (`k1Mirror⁻¹`) against the dictionary's splits and the
rebracketing `tt` of `T'` is the merges of the sources and of the sink and the engine's split of `T*` (`hsRAf_merge5`). -/
theorem hsRAfG1_core (tt : (runitInv A ≫ ((𝟙 A ⊗ₘ co) ≫ (assocInv A X A ≫ ((ev ⊗ₘ 𝟙 A) ≫ lunit A)))) ≅ ((((runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ assocInv A X A) ≫ (ev ⊗ₘ 𝟙 A)) ≫ lunit A))
    (htt : tt = hsRAfTT (runitInv A) (𝟙 A ⊗ₘ co) (assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A)) :
    hsRAfG1Eta X co ev f g ≫ (hsRAfG1C17 X co ev f g tt).hom =
      (hsRAfG1C15 X co ev f g).hom ≫ hsRAfG1Kappa X co ev f g := by
  subst htt
  have h5 := hsRAf_merge5 X (runitInv A) (𝟙 A ⊗ₘ co) (assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A)
  simp only [hsRAfG1Eta, hsRAfG1Kappa, hsRAfG1C15, hsRAfG1C17, hsRAfG1K1, bicategoricalComp, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc]
  calc _ = 𝟙 (hsRAfG1s15 X co ev f g) ⊗≫ (hsRAfG1K2 X f).inv ▷ hsRAfG1rest X co ev g ⊗≫
        (𝟙 X ⊗ₘ f) ◁
          (((hsRAfM5 X (runitInv A) (𝟙 A ⊗ₘ co) (assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A)).hom ≫
            (tlWhisk X (hsRAfTT (runitInv A) (𝟙 A ⊗ₘ co) (assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A))).hom) ▷ (𝟙 X ⊗ₘ g)) ⊗≫
        𝟙 (hsRAfG1t8 X co ev f g) := by
        simp only [hsRAfM5, tensorLeftComp₃, tlWhisk, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
          Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (hsRAfG1s15 X co ev f g) ⊗≫ (hsRAfG1K2 X f).inv ▷ hsRAfG1rest X co ev g ⊗≫
        (𝟙 X ⊗ₘ f) ◁
          (((α_ _ _ _).inv ≫ (tensorLeftComp X (runitInv A) (𝟙 A ⊗ₘ co)).hom ▷
              ((𝟙 X ⊗ₘ assocInv A X A) ≫ (𝟙 X ⊗ₘ (ev ⊗ₘ 𝟙 A)) ≫ (𝟙 X ⊗ₘ lunit A)) ≫
            (𝟙 X ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ co))) ◁ (tensorLeftComp₃ X (assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A)).hom ≫
            (tlComp₁₂ X (α_ ((runitInv A ≫ (𝟙 A ⊗ₘ co)) ≫ assocInv A X A) (ev ⊗ₘ 𝟙 A) (lunit A) ≪≫
              α_ (runitInv A ≫ (𝟙 A ⊗ₘ co)) (assocInv A X A) ((ev ⊗ₘ 𝟙 A) ≫ lunit A))).inv) ▷ (𝟙 X ⊗ₘ g)) ⊗≫
        𝟙 (hsRAfG1t8 X co ev f g) := by
        rw [h5]
    _ = _ := by
        simp only [tlComp₁₂, tlWhisk, tensorLeftComp₃, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_inv,
          Iso.prod_inv, Iso.refl_inv, Bicategory.whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
        bicategory

end C1Gen

section C1

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

abbrev hsRAfC1r : d.dual ⊗ A ⟶ d.dual ⊗ (A ⊗ unitObj B) := 𝟙 d.dual ⊗ₘ runitInv A
abbrev hsRAfC1e' : d.dual ⊗ (A ⊗ unitObj B) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)
abbrev hsRAfC1PI : d.dual ⊗ (A ⊗ unitObj B) ⟶ d.dual ⊗ (A ⊗ unitObj B) := 𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (unitObj B))
abbrev hsRAfC1Src : d.dual ⊗ A ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := 𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))
/-- The hand's middle before row k2⁻¹ (`hsRCHand15` after `E*`): `R•`, the box `P ⊗ U_I`, the source, the sink's three factors, `N`. -/
abbrev hsRAfC1s15 : d.dual ⊗ A ⟶ d.dual ⊗ A :=
  hsRAfC1r d ≫ hsRAfC1PI d P ≫ hsRAfC1e' d ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)
/-- The hand's middle after row k1⁻¹ (`hsRCHand17` after `E*`): the box `U ⊗ (P ⊙ T' ⊙ N)`. -/
abbrev hsRAfC1s17 : d.dual ⊗ A ⟶ d.dual ⊗ A := 𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))
/-- The engine's middle before `hsRCStep8` (`hsRCWord7` after `E*`): `P`, the top source, the sink, `N`. -/
abbrev hsRAfC1t7 : d.dual ⊗ A ⟶ d.dual ⊗ A := (𝟙 d.dual ⊗ₘ P) ≫ hsRAfC1Src d ≫ hsRAfC10Sk d ≫ (𝟙 d.dual ⊗ₘ N)
/-- The engine's middle after `hsRCStep8` (`hsRCWord8` after `E*`): `P`, `T*_A`, `N`. -/
abbrev hsRAfC1t8 : d.dual ⊗ A ⟶ d.dual ⊗ A := (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N)

/-- The middle pieces of `hsRCDict15`: `k2°`, the merge of the two source factors, the merge of the sink's three. -/
noncomputable def hsRAfC1C15 : hsRAfC1s15 d N P ≅ hsRAfC1t7 d N P :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hsRK2 d P) (hsRAfC1e' d ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≪⊗≫
    whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerRightIso (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual))
      (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N))) ≪⊗≫
    whiskerLeftIso ((𝟙 d.dual ⊗ₘ P) ≫ hsRAfC1Src d) (whiskerRightIso (hsRAfC10Tl d) (𝟙 d.dual ⊗ₘ N)) ≪⊗≫ Iso.refl _
/-- The middle pieces of `hsRCDict17`: the box split into `P`, `T'`, `N`; `T'` read as `T*_A` (`pentRTStar`). -/
noncomputable def hsRAfC1C17 : hsRAfC1s17 d N P ≅ hsRAfC1t8 d N P :=
  (tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm ≪≫
    whiskerLeftIso (𝟙 d.dual ⊗ₘ P) ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm ≪≫
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) (𝟙 d.dual ⊗ₘ N))
/-- The hand cells of rows k2⁻¹, k1⁻¹ on the middle. -/
noncomputable def hsRAfC1Eta : hsRAfC1s15 d N P ⟶ hsRAfC1s17 d N P :=
  𝟙 _ ⊗≫ (hsRK2 d P).hom ▷ (hsRAfC1e' d ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ⊗≫ (hsRK1 d P N).hom
/-- The engine's cell of `hsRCStep8` on the middle. -/
noncomputable def hsRAfC1Kappa : hsRAfC1t7 d N P ⟶ hsRAfC1t8 d N P :=
  𝟙 _ ⊗≫ (𝟙 d.dual ⊗ₘ P) ◁ ((tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ :
    d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))).inv ▷ (𝟙 d.dual ⊗ₘ N)) ⊗≫ 𝟙 _

/-- `pentRTStar d` is the structural rebracketing of the five factors of the triangle. -/
theorem hsRAfC1_pent :
    pentRTStar d = hsRAfTT (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) :=
  Iso.ext ((Iso.inv_eq_inv _ _).mp (by
    simp only [pentRTStar, hsRAfTT, bicategoricalIso, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom]
    bicategory))

/-- The core of rows k2⁻¹-k1⁻¹ in the frame's terms: `k2°` is common, and the seven-fold merge against the splits is `hsRAf_merge5`. -/
theorem hsRAfC1_core : hsRAfC1Eta d N P ≫ (hsRAfC1C17 d N P).hom = (hsRAfC1C15 d N P).hom ≫ hsRAfC1Kappa d N P :=
  hsRAfG1_core d.dual d.evDual d.coevDual P N (pentRTStar d) (hsRAfC1_pent d)

end C1

section C4Core

variable (z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The hand's head before the source rows: `R•_I`, the source block `S ⊗ S`, `a`. -/
abbrev hsRAfSrcHead0 : unitObj B ⟶ z₁ ⊗ (z₂ ⊗ (z₁ ⊗ z₂)) := runitInv (unitObj B) ≫ (S ⊗ₘ S) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)
/-- The engine's head after `srcEmptyPast`: `S`, the top source `R• ⊙ (U ⊗ S)` under `U_{z₁}`. -/
abbrev hsRAfSrcHeadE : unitObj B ⟶ z₁ ⊗ (z₂ ⊗ (z₁ ⊗ z₂)) := S ≫ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S)))
/-- `(k6°)⁻¹`, generic: the second source past `a` with the unit constraint. -/
noncomputable def hsRAfK6G : (𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ (z₁ ⊗ z₂) ≅ assoc z₁ z₂ (unitObj B) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S)) :=
  whiskerRightIso (tensorIdLeft z₁ z₂ S).symm _ ≪≫ assocNat (𝟙 z₁) (𝟙 z₂) S
/-- The prefix pieces of the dictionaries of block C', generic: the source block split (`unitBlockMerge⁻¹`), `R•_I = L•_I`, the source
past `L•` (`lunitInvNat`). -/
noncomputable def hsRAfPreIsoG : runitInv (unitObj B) ≫ (S ⊗ₘ S) ≅ S ≫ lunitInv (z₁ ⊗ z₂) ≫ (S ⊗ₘ 𝟙 (z₁ ⊗ z₂)) :=
  whiskerLeftIso (runitInv (unitObj B)) (unitBlockMerge S S).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ S) ≪≫
      DualPair.lunitInvNat S) (S ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≪≫ α_ _ _ _
/-- The hand's source rows k7⁻¹-k4⁻¹ and the dictionary's merge of the top source: the block split `S` first (`blockUnitMerge⁻¹`), the
second source past `a` (`k6°`), the first source past `R•` (`k5°`), `R•` of the pair split (`runitInvTensor⁻¹`), the merge. -/
noncomputable def hsRAfSrcHandG : hsRAfSrcHead0 z₁ z₂ S ≅ hsRAfSrcHeadE z₁ z₂ S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge S S).symm (assoc z₁ z₂ (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (S ⊗ₘ 𝟙 (unitObj B))) (hsRAfK6G z₁ z₂ S) ≪⊗≫
    whiskerRightIso (runitInvNaturality S).symm (assoc z₁ z₂ (unitObj B) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ≪⊗≫
    whiskerLeftIso S (whiskerRightIso (runitInvTensor z₁ z₂).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ≪⊗≫
    whiskerLeftIso S (tensorLeftComp z₁ (runitInv z₂) (𝟙 z₂ ⊗ₘ S)) ≪⊗≫ Iso.refl _
/-- The engine's side: the prefix pieces, then `srcEmptyPast`. -/
noncomputable def hsRAfSrcEngG : hsRAfSrcHead0 z₁ z₂ S ≅ hsRAfSrcHeadE z₁ z₂ S :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (hsRAfPreIsoG z₁ z₂ S) (assoc z₁ z₂ (z₁ ⊗ z₂)) ≪⊗≫ srcEmptyPast S S ≪⊗≫ Iso.refl _

/-- The unitor-agreement and `L•`-naturality piece of the prefix, as a composite (definitional). -/
theorem hsRAf_gl_hom :
    (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ S) ≪≫ DualPair.lunitInvNat S).hom =
      Swallowtail.lunitInvIsoRunitInv.inv ▷ (𝟙 (unitObj B) ⊗ₘ S) ≫ (lunitInvNaturality S).inv := rfl

/-- The datum's prefix pieces are the generic ones. -/
theorem hsRAfCPreIso_eq (d : TwoDualizableData A) : hsRAfCPreIso d = hsRAfPreIsoG d.dual A d.evDual := rfl

/-- **The source block, generic** (rows k7⁻¹-k4⁻¹ against `srcEmptyPast`): formal cancellations and two interchanges. -/
theorem hsRAf_srcBlock : hsRAfSrcHandG z₁ z₂ S = hsRAfSrcEngG z₁ z₂ S := by
  have hb : (unitBlockMerge S S).inv ≫ (blockInterchange S S).hom = (blockUnitMerge S S).inv := by simp [blockInterchange]
  ext
  simp only [hsRAfSrcHandG, hsRAfSrcEngG, hsRAfPreIsoG, hsRAfK6G, srcEmptyPast, topInsertUnnest, hsRAf_gl_hom,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  symm
  calc _ = 𝟙 (hsRAfSrcHead0 z₁ z₂ S) ⊗≫
        runitInv (unitObj B) ◁ ((unitBlockMerge S S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        Swallowtail.lunitInvIsoRunitInv.inv ▷ (((𝟙 (unitObj B) ⊗ₘ S) ≫ (S ⊗ₘ 𝟙 (z₁ ⊗ z₂))) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        ((lunitInvNaturality S).inv ≫ (lunitInvNaturality S).hom) ▷
          ((S ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        lunitInv (unitObj B) ◁ ((blockInterchange S S).hom ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        Swallowtail.lunitInvIsoRunitInv.hom ▷ (((S ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S)) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        (runitInvNaturality S).inv ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        S ◁ (runitInv (z₁ ⊗ z₂) ◁ ((tensorIdLeft z₁ z₂ S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂) ≫ (assocNat (𝟙 z₁) (𝟙 z₂) S).hom)) ⊗≫
        S ◁ ((runitInvTensor z₁ z₂).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ⊗≫
        S ◁ (tensorLeftComp z₁ (runitInv z₂) (𝟙 z₂ ⊗ₘ S)).hom ⊗≫ 𝟙 (hsRAfSrcHeadE z₁ z₂ S) := by
        bicategory
    _ = 𝟙 (hsRAfSrcHead0 z₁ z₂ S) ⊗≫
        runitInv (unitObj B) ◁ ((unitBlockMerge S S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        (Swallowtail.lunitInvIsoRunitInv.inv ▷ (((𝟙 (unitObj B) ⊗ₘ S) ≫ (S ⊗ₘ 𝟙 (z₁ ⊗ z₂))) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ≫
          lunitInv (unitObj B) ◁ ((blockInterchange S S).hom ▷ assoc z₁ z₂ (z₁ ⊗ z₂))) ⊗≫
        Swallowtail.lunitInvIsoRunitInv.hom ▷ (((S ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S)) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        (runitInvNaturality S).inv ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        S ◁ (runitInv (z₁ ⊗ z₂) ◁ ((tensorIdLeft z₁ z₂ S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂) ≫ (assocNat (𝟙 z₁) (𝟙 z₂) S).hom)) ⊗≫
        S ◁ ((runitInvTensor z₁ z₂).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ⊗≫
        S ◁ (tensorLeftComp z₁ (runitInv z₂) (𝟙 z₂ ⊗ₘ S)).hom ⊗≫ 𝟙 (hsRAfSrcHeadE z₁ z₂ S) := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = 𝟙 (hsRAfSrcHead0 z₁ z₂ S) ⊗≫
        runitInv (unitObj B) ◁ ((unitBlockMerge S S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        (runitInv (unitObj B) ◁ ((blockInterchange S S).hom ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ≫
          Swallowtail.lunitInvIsoRunitInv.inv ▷ (((S ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S)) ≫ assoc z₁ z₂ (z₁ ⊗ z₂))) ⊗≫
        Swallowtail.lunitInvIsoRunitInv.hom ▷ (((S ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S)) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        (runitInvNaturality S).inv ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        S ◁ (runitInv (z₁ ⊗ z₂) ◁ ((tensorIdLeft z₁ z₂ S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂) ≫ (assocNat (𝟙 z₁) (𝟙 z₂) S).hom)) ⊗≫
        S ◁ ((runitInvTensor z₁ z₂).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ⊗≫
        S ◁ (tensorLeftComp z₁ (runitInv z₂) (𝟙 z₂ ⊗ₘ S)).hom ⊗≫ 𝟙 (hsRAfSrcHeadE z₁ z₂ S) := by
        rw [← whisker_exchange]
    _ = 𝟙 (hsRAfSrcHead0 z₁ z₂ S) ⊗≫
        runitInv (unitObj B) ◁ (((unitBlockMerge S S).inv ≫ (blockInterchange S S).hom) ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        (Swallowtail.lunitInvIsoRunitInv.inv ≫ Swallowtail.lunitInvIsoRunitInv.hom) ▷
          (((S ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S)) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        ((runitInvNaturality S).inv ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) ≫
          (S ≫ runitInv (z₁ ⊗ z₂)) ◁ ((tensorIdLeft z₁ z₂ S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂) ≫ (assocNat (𝟙 z₁) (𝟙 z₂) S).hom)) ⊗≫
        S ◁ ((runitInvTensor z₁ z₂).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ⊗≫
        S ◁ (tensorLeftComp z₁ (runitInv z₂) (𝟙 z₂ ⊗ₘ S)).hom ⊗≫ 𝟙 (hsRAfSrcHeadE z₁ z₂ S) := by
        bicategory
    _ = 𝟙 (hsRAfSrcHead0 z₁ z₂ S) ⊗≫
        runitInv (unitObj B) ◁ ((blockUnitMerge S S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ⊗≫
        ((runitInv (unitObj B) ≫ (S ⊗ₘ 𝟙 (unitObj B))) ◁
            ((tensorIdLeft z₁ z₂ S).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂) ≫ (assocNat (𝟙 z₁) (𝟙 z₂) S).hom) ≫
          (runitInvNaturality S).inv ▷ (assoc z₁ z₂ (unitObj B) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S)))) ⊗≫
        S ◁ ((runitInvTensor z₁ z₂).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ S))) ⊗≫
        S ◁ (tensorLeftComp z₁ (runitInv z₂) (𝟙 z₂ ⊗ₘ S)).hom ⊗≫ 𝟙 (hsRAfSrcHeadE z₁ z₂ S) := by
        rw [hb, Iso.inv_hom_id, id_whiskerRight, whisker_exchange]
        bicategory
    _ = _ := by bicategory

end C4Core

section C4

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The hand's head after the box moves (rows k9⁻¹, k8⁻¹): `R•_I`, the source block, `a`. -/
abbrev hsRAfC4Head10 : unitObj B ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A)
/-- The engine's head of `hsRCWord5`: `E*`, `L•`, `E* ⊗ U`, `a`. -/
abbrev hsRAfC4Head5 : unitObj B ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))
/-- The head after the source rows / `srcEmptyPast`: `E*`, the top source under `U_{A*}`. -/
abbrev hsRAfC4HeadE : unitObj B ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)))
/-- The hand's head after row k4⁻¹: `E*`, `R•_A`, `U_A ⊗ E*` (under `U_{A*}`). -/
abbrev hsRAfC4Head14 : unitObj B ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual))
/-- The hand's tail after `a` (rows k8⁻¹ onwards): `P`, the sink's three factors, `N`, the end. -/
abbrev hsRAfC4Tail10 : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N) ≫ hsRAfC10Suf d M
/-- The engine's tail: `P`, the sink, `N`, the end. -/
abbrev hsRAfC4TailE : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  hsRAfC10P' d P ≫ hsRAfC10Sk d ≫ (𝟙 d.dual ⊗ₘ N) ≫ hsRAfC10SufE d M
/-- The tail pieces of the dictionaries: the sink merged, the unit. -/
noncomputable def hsRAfC4TailIso : hsRAfC4Tail10 d M N P ≅ hsRAfC4TailE d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (hsRAfC10P' d P) (whiskerRightIso (hsRAfC10Tl d) ((𝟙 d.dual ⊗ₘ N) ≫ hsRAfC10Suf d M)) ≪⊗≫
    whiskerLeftIso (hsRAfC10P' d P ≫ hsRAfC10Sk d ≫ (𝟙 d.dual ⊗ₘ N)) (hsRAfC10SufIso d M) ≪⊗≫ Iso.refl _
/-- The hand's source rows and the dictionary's merge of the top source (the generic `hsRAfSrcHandG`). -/
noncomputable def hsRAfC4HandHead : hsRAfC4Head10 d ≅ hsRAfC4HeadE d := hsRAfSrcHandG d.dual A d.evDual
/-- The engine's prefix pieces and `srcEmptyPast` (the generic `hsRAfSrcEngG`). -/
noncomputable def hsRAfC4EngHead : hsRAfC4Head10 d ≅ hsRAfC4HeadE d := hsRAfSrcEngG d.dual A d.evDual
/-- The hand cells of rows k9⁻¹, k8⁻¹ on the middle `hsRAfC10s8 → hsRAfC10s10`, as an iso. -/
noncomputable def hsRAfC4Eta₀ : hsRAfC10s8 d N P ≅ hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (hsRAfC10Wb d P ≫ hsRAfC10aX d ≫ hsRAfC10a d ≫ hsRAfC10e d) (hsRK9 d N) ≪⊗≫
    whiskerRightIso (hsRK8 d P) (hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≪⊗≫ Iso.refl _

end C4

section C13

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The hand's suffix of rows k14⁻¹-k10⁻¹ after `a`: the sink's three factors, the crossing, `M`, the end. -/
abbrev hsRAfC13Suf : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫
    (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev
/-- The engine's suffix: the sink as one event, the crossing, `M`, the end. -/
abbrev hsRAfC13SufE : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev
/-- The suffix pieces: the three-fold tensorator on the sink, the unit. -/
noncomputable def hsRAfC13SufIso : hsRAfC13Suf d M ≅ hsRAfC13SufE d M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A))
      ((braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫ Iso.refl _

abbrev hsRAfC13Wb : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ (d.dual ⊗ A) ⊗ (d.dual ⊗ A) := (𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)
abbrev hsRAfC13Gb' : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ (d.dual ⊗ A) ⊗ (d.dual ⊗ A) := 𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)
abbrev hsRAfC13aX : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := assoc d.dual A (d.dual ⊗ A)
abbrev hsRAfC13P' : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := 𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))
abbrev hsRAfC13N₃ : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) := 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))
/-- The hand's middle before row k13⁻¹: the box block, `a`. -/
abbrev hsRAfC13s4 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ hsRAfC13aX d
/-- The hand's middle after row k13⁻¹: the block split, `P` first, `a`. -/
abbrev hsRAfC13s5 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  (hsRAfC13Wb d P ≫ hsRAfC13Gb' d N) ≫ hsRAfC13aX d
/-- The engine's middle before `hsRCStep4`: `a`, the boxes `N`, `P` in the comb. -/
abbrev hsRAfC13t3 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  hsRAfC13aX d ≫ (hsRAfC13N₃ d N ≫ hsRAfC13P' d P)
/-- The engine's middle after `hsRCStep4`: `a`, the boxes `P`, `N`. -/
abbrev hsRAfC13t4 : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ (d.dual ⊗ A)) :=
  hsRAfC13aX d ≫ (hsRAfC13P' d P ≫ hsRAfC13N₃ d N)

/-- The box pieces of `hsRCDict4`: the block split `N` first (`unitBlockMerge⁻¹`), `P` past `a` (`k8°`), `N` past `a` (`k12°`). -/
noncomputable def hsRAfC13C4 : hsRAfC13s4 d N P ≅ hsRAfC13t3 d N P :=
  whiskerRightIso (unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm (hsRAfC13aX d) ≪≫
    squarePaste (hsRK12 d N) (hsRK8 d P)
/-- The box pieces of `hsRCDict5`: `N` past `a` (`k12°`), `P` past `a` (`k8°`). -/
noncomputable def hsRAfC13C5 : hsRAfC13s5 d N P ≅ hsRAfC13t4 d N P :=
  squarePaste (hsRK8 d P) (hsRK12 d N)
/-- The hand cell of row k13⁻¹ on the middle: the block split, `P` first. -/
abbrev hsRAfC13Eta : hsRAfC13s4 d N P ⟶ hsRAfC13s5 d N P :=
  (blockUnitMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).inv ▷ hsRAfC13aX d
/-- The engine's cell of `hsRCStep4` on the middle: `P` past `N` under `U_{A*}`. -/
abbrev hsRAfC13Kappa : hsRAfC13t3 d N P ⟶ hsRAfC13t4 d N P :=
  hsRAfC13aX d ◁ (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ N))).hom

/-- **The core of row k13⁻¹**: the block split `P` first followed by the two box moves past `a` is the block split `N` first, the two
box moves, and the engine's swap (`hsRAf_assocNat_diamond_K12`). -/
theorem hsRAfC13_core : hsRAfC13Eta d N P ≫ (hsRAfC13C5 d N P).hom = (hsRAfC13C4 d N P).hom ≫ hsRAfC13Kappa d N P := by
  have D := MonoidalBicategory.hsRAf_assocNat_diamond_K12 d.dual P (𝟙 d.dual ⊗ₘ N)
  have hb : (blockUnitMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).inv =
      (unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).inv ≫ (blockInterchange (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).hom := by
    simp [blockInterchange]
  simp only [hsRAfC13Eta, hsRAfC13Kappa, hsRAfC13C4, hsRAfC13C5, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Category.assoc, hb, comp_whiskerRight]
  congr 1

end C13

section C14Gen

variable (Z y₁ y₂ T : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The engine's crossing word after the hexagon split: `(U_Z ⊗ a•) ⊙ a• ⊙ (b_{Z,y₁⊗y₂} ⊗ U_T) ⊙ a ⊙ a`. -/
abbrev hsRAfG14cW : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) :=
  (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
    (assoc (y₁ ⊗ y₂) Z T ≫ assoc y₁ y₂ (Z ⊗ T))
/-- The sink `F` on the pair above `T ⊗ Z`, as one event. -/
abbrev hsRAfG14Sk : y₁ ⊗ (y₂ ⊗ (T ⊗ Z)) ⟶ T ⊗ Z := assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ lunit (T ⊗ Z)
/-- The sink `F` on the pair above `Z ⊗ T`, as one event. -/
abbrev hsRAfG14Sk' : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ T := assocInv y₁ y₂ (Z ⊗ T) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)
/-- The engine's word before the three moves: the crossing `⟦Z ▷ (y₁ y₂ T)⟧` with its associators, then the sink on `T ⊗ Z`. -/
abbrev hsRAfG14W0 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z))) ≫ hsRAfG14Sk Z y₁ y₂ T F
/-- After the hexagon split: the block crossing, `⟦Z ▷ T⟧` under the pair, the sink. -/
abbrev hsRAfG14W1 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  hsRAfG14cW Z y₁ y₂ T ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ braid Z T)) ≫ hsRAfG14Sk Z y₁ y₂ T F)
/-- After the sink past the crossing: the block crossing, the sink on `Z ⊗ T`, `⟦Z ▷ T⟧`. -/
abbrev hsRAfG14W2 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  hsRAfG14cW Z y₁ y₂ T ≫ (hsRAfG14Sk' Z y₁ y₂ T F ≫ braid Z T)
/-- After the slide back under `Z`: the sink under `U_Z`, then `⟦Z ▷ T⟧`. -/
abbrev hsRAfG14W3 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  (𝟙 Z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ braid Z T

/-- The engine's bookkeeping before the hexagon split (`rebr`; `hsRCAux1` at the datum). -/
noncomputable def hsRAfG14Aux1 :
    braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z)) ≅
      (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (braid Z ((y₁ ⊗ y₂) ⊗ T) ≫ (assoc (y₁ ⊗ y₂) T Z ≫ assoc y₁ y₂ (T ⊗ Z))) :=
  rebr (Word.comp (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom T))))
      (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom T)) (Obj.atom Z))
        (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom T) (Obj.atom Z)))))
    (Word.comp (Word.whiskerL (Obj.atom Z) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))
      (Word.comp (Word.braid (Obj.atom Z) (Obj.tensor (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T)))
        (Word.comp (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T) (Obj.atom Z))
          (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.atom T) (Obj.atom Z))))))

/-- The engine's bookkeeping after the hexagon split (`rebr`; `hsRCAux2` at the datum). -/
noncomputable def hsRAfG14Aux2 :
    (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫
        ((assocInv Z (y₁ ⊗ y₂) T ≫ ((braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) Z T ≫
          ((𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ assocInv (y₁ ⊗ y₂) T Z)))) ≫ (assoc (y₁ ⊗ y₂) T Z ≫ assoc y₁ y₂ (T ⊗ Z))) ≅
      hsRAfG14cW Z y₁ y₂ T ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ braid Z T)) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom Z) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))
      (Word.comp (Word.comp (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T))
        (Word.comp (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂))) (Obj.atom T))
          (Word.comp (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom Z) (Obj.atom T))
            (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Word.braid (Obj.atom Z) (Obj.atom T)))
              (Word.assocInv (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T) (Obj.atom Z))))))
        (Word.comp (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T) (Obj.atom Z))
          (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.atom T) (Obj.atom Z))))))
    (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom Z) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))
      (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T)))
        (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂))) (Obj.atom T)))
      (Word.comp (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom Z) (Obj.atom T))
        (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.atom Z) (Obj.atom T)))))
      (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.braid (Obj.atom Z) (Obj.atom T)))))

/-- Engine step 1: the hexagon split `R₁` of the crossing (`hsRCStep1` at the datum). -/
noncomputable def hsRAfG14Eng1 : hsRAfG14W0 Z y₁ y₂ T F ≅ hsRAfG14W1 Z y₁ y₂ T F :=
  whiskerRightIso (hsRAfG14Aux1 Z y₁ y₂ T ≪≫
    whiskerLeftIso (𝟙 Z ⊗ₘ assocInv y₁ y₂ T)
      (whiskerRightIso (hexRVar₁ Z (y₁ ⊗ y₂) T) (assoc (y₁ ⊗ y₂) T Z ≫ assoc y₁ y₂ (T ⊗ Z))) ≪≫
    hsRAfG14Aux2 Z y₁ y₂ T) (hsRAfG14Sk Z y₁ y₂ T F) ≪≫ α_ _ _ _
/-- Engine step 2: the sink `F` past the crossing `⟦Z ▷ T⟧` under the pair (`hsRCStep2`). -/
noncomputable def hsRAfG14Eng2 : hsRAfG14W1 Z y₁ y₂ T F ≅ hsRAfG14W2 Z y₁ y₂ T F :=
  whiskerLeftIso (hsRAfG14cW Z y₁ y₂ T) (sinkBottomPast F (braid Z T))
/-- Engine step 3: the sink slid back under `Z` (`hsRCStep3`). -/
noncomputable def hsRAfG14Eng3 : hsRAfG14W2 Z y₁ y₂ T F ≅ hsRAfG14W3 Z y₁ y₂ T F :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (slideUnderT F Z T).symm (braid Z T)

/-- The hand's word before row k17⁻¹: the crossing `⟦Z ▷ (y₁ y₂ T)⟧`, the two associators, the sink on `T ⊗ Z`. -/
abbrev hsRAfG14H0 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫
    (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ lunit (T ⊗ Z)
/-- After k17⁻¹: the unitor of `T ⊗ Z` split. -/
abbrev hsRAfG14H1 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫
    (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)
/-- After k16⁻¹: the sink past the associator. -/
abbrev hsRAfG14H2 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫
    assocInv (y₁ ⊗ y₂) T Z ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)
/-- After k15⁻¹: the four associators merged into `a• ⊗ U_Z`. -/
abbrev hsRAfG14H3 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 Z) ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)
/-- After k14⁻¹: the sink's three factors under `U_Z`, then `⟦Z ▷ T⟧`. -/
abbrev hsRAfG14H4 : Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ T ⊗ Z :=
  (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T

/-- `(k16°)⁻¹`, generic: the sink past `a•` with the unit constraint (`hsRK16` at the datum). -/
noncomputable def hsRAfK16G :
    (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ assocInv (unitObj B) T Z ≅ assocInv (y₁ ⊗ y₂) T Z ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) :=
  whiskerRightIso (tensorIdRight F T Z).symm _ ≪≫ assocInvNat F (𝟙 T) (𝟙 Z)
/-- `(k14°)⁻¹`, generic: the sink with its associator and unitor back across `⟦Z ▷ (y₁ y₂ T)⟧` (`hsRK14` at the datum). -/
noncomputable def hsRAfK14G :
    braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 Z) ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z) ≅
      (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T :=
  (Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ Z (assocInv y₁ y₂ T) (F ⊗ₘ 𝟙 T) (lunit T)) (braid Z T) ≪⊗≫
    braidNat (𝟙 Z) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≪⊗≫
    whiskerLeftIso (braid Z (y₁ ⊗ (y₂ ⊗ T))) (tensorRightComp₃ (assocInv y₁ y₂ T) (F ⊗ₘ 𝟙 T) (lunit T) Z).symm ≪⊗≫
    Iso.refl _).symm

/-- Row k17⁻¹: `leftTwoUnitorAssocInv⁻¹` on `L_{T⊗Z}`. -/
noncomputable def hsRAfG14Step1 : hsRAfG14H0 Z y₁ y₂ T F ≅ hsRAfG14H1 Z y₁ y₂ T F :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫
      (F ⊗ₘ 𝟙 (T ⊗ Z))) (leftTwoUnitorAssocInv T Z).symm ≪⊗≫ Iso.refl _
/-- Row k16⁻¹: `k16Mirror⁻¹`. -/
noncomputable def hsRAfG14Step2 : hsRAfG14H1 Z y₁ y₂ T F ≅ hsRAfG14H2 Z y₁ y₂ T F :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z))
      (whiskerRightIso (hsRAfK16G Z y₁ y₂ T F) (lunit T ⊗ₘ 𝟙 Z)) ≪⊗≫ Iso.refl _
/-- Row k15⁻¹: `pentagonInvPairMirror⁻¹`. -/
noncomputable def hsRAfG14Step3 : hsRAfG14H2 Z y₁ y₂ T F ≅ hsRAfG14H3 Z y₁ y₂ T F :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid Z (y₁ ⊗ (y₂ ⊗ T)))
      (whiskerRightIso (pentagonInvPairMirror y₁ y₂ T Z).symm (((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≪⊗≫ Iso.refl _
/-- Row k14⁻¹: `k14Mirror⁻¹`. -/
noncomputable def hsRAfG14Step4 : hsRAfG14H3 Z y₁ y₂ T F ≅ hsRAfG14H4 Z y₁ y₂ T F := hsRAfK14G Z y₁ y₂ T F

/-- The dictionary before (bookkeeping only: the regrouping of the same factors). -/
noncomputable def hsRAfG14Dict0 : hsRAfG14H0 Z y₁ y₂ T F ≅ hsRAfG14W0 Z y₁ y₂ T F := ⊗𝟙
/-- The dictionary after: the three-fold tensorator on the sink under `U_Z`. -/
noncomputable def hsRAfG14Dict4 : hsRAfG14H4 Z y₁ y₂ T F ≅ hsRAfG14W3 Z y₁ y₂ T F :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (tensorLeftComp₃ Z (assocInv y₁ y₂ T) (F ⊗ₘ 𝟙 T) (lunit T)) (braid Z T) ≪⊗≫ Iso.refl _

set_option maxHeartbeats 4000000 in
/-- **Sink back across a crossing with bundle shrink** (rung `hsR_Ck14`, RIGHT_HAND.md §1.1 row C' k14⁻¹; the mirror of
`hsGen_sinkAcrossCross`): the hand's rows k17⁻¹-k14⁻¹ (`leftTwoUnitorAssocInv⁻¹`, `k16Mirror⁻¹`, `pentagonInvPairMirror⁻¹`,
`k14Mirror⁻¹`) followed by the dictionary after equal the dictionary before followed by the engine's hexagon split of the crossing
`⟦Z ▷ (y₁ y₂ T)⟧` (`hexRVar₁`, with the bookkeeping `rebr` cells), the sink `F` past `⟦Z ▷ T⟧` under the pair (`sinkBottomPast`) and
the slide back under `Z` (`slideUnderT⁻¹`): `⟦Z ▷ (y₁ y₂ T)⟧` shrinks to `⟦Z ▷ T⟧`.

Proof. Rows k17⁻¹-k15⁻¹ rewrite the sink `(F ⊗ U_{T⊗Z}) ⊙ L_{T⊗Z}` after the two associators into `(a• ⊙ (F ⊗ U_T) ⊙ L_T) ⊗ U_Z`
(`leftTwoUnitorAssocInv`, the `a•`-naturality of `F ⊗ U` with its unit constraint, the pentagon): this is the right-hand unit of the
tensorator `tensorRightComp₃` inside `k14Mirror`. `k14Mirror` itself is the pseudonaturality `braidNat (U_Z) (a• ⊙ (F ⊗ U_T) ⊙ L_T)` of
`b` at the composite sink, conjugated by the tensorators. The pseudonaturality of `b` at a composite is the pasting of its
pseudonaturalities at the factors (`braidNat_two_events'`, as in `hsRGen_mergeBox_core`): at `a•_{y₁,y₂,T}` it is the hexagon `R₁`
of `⟦Z ▷ ((y₁ y₂) T)⟧` against `⟦Z ▷ (y₁ (y₂ T))⟧` (`hexRVar₁ Z (y₁ ⊗ y₂) T` with the `rebr` bookkeeping of the engine's step 1 and the
first piece of `slideUnderT`, the `a•`-naturality of the counit of `a_{Z,I,T}`); at `F ⊗ U_T` it is the interchange of `F` with
`⟦Z ▷ T⟧` under the pair (`blockInterchange F (braid Z T)` inside `sinkBottomPast`, with the `a•`-naturality `assocInvNat (U, U, b)`
and `tensorIdLeft`); at `L_T` it is the pseudonaturality of `b` at the left unitor (`braidNat_lunit`: `b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z)` against
`(U_Z ⊗ L_T) ⊙ b_{Z,T}`, a unit coherence of the braiding — the mirror of G2's `braidNat_runit`, Q1), which is the `lunitNat` piece of
`sinkBottomPast` together with the middle-two-unitor pieces of `sinkSlideDownT`. The remaining tensorators (`tensorLeftComp₃` of the
dictionary after, `tensorRightComp₃` of `k14Mirror`, the unit of `a_{y₁,y₂,Z⊗T}` in `slideUnderT`) cancel by coherence. -/
theorem hsRAfGen_sinkBackCross :
    (hsRAfG14Step1 Z y₁ y₂ T F ≪≫ hsRAfG14Step2 Z y₁ y₂ T F ≪≫ hsRAfG14Step3 Z y₁ y₂ T F ≪≫ hsRAfG14Step4 Z y₁ y₂ T F).hom ≫
        (hsRAfG14Dict4 Z y₁ y₂ T F).hom =
      (hsRAfG14Dict0 Z y₁ y₂ T F).hom ≫ (hsRAfG14Eng1 Z y₁ y₂ T F ≪≫ hsRAfG14Eng2 Z y₁ y₂ T F ≪≫ hsRAfG14Eng3 Z y₁ y₂ T F).hom := by
  -- the generic forms of the engine's bookkeeping cells and of `k14Mirror⁻¹` (definitional)
  have hA1 : hsRAfG14Aux1 Z y₁ y₂ T = sinkBackAux1 Z y₁ y₂ T := rfl
  have hA2 : hsRAfG14Aux2 Z y₁ y₂ T = sinkBackAux2 Z y₁ y₂ T := rfl
  have hK : hsRAfK14G Z y₁ y₂ T F = sinkBackK14 Z y₁ y₂ T F := rfl
  -- the hand to atoms: `k14Mirror⁻¹` as the staircase, the three letters written out
  conv_lhs => rw [hsRAfG14Step4, hK, sinkBackK14_eq, sinkBackStair, braidNat_lunit, sinkBack_braidNat_tensor_eq,
    sinkBack_whiskerNatLeft_eq]
  conv_lhs => simp only [hsRAfG14Step1, hsRAfG14Step2, hsRAfG14Step3, hsRAfG14Dict4, hsRAfK16G, braidNatLunitSplit, compNat,
    trComp₁₂, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  -- the engine to atoms
  conv_rhs => rw [hsRAfG14Eng3, slideUnderT, sinkSlideDownT, sinkBack_trComp₂₃_sinkSlideDown]
  conv_rhs => simp only [hsRAfG14Dict0, hsRAfG14Eng1, hsRAfG14Eng2, sinkBottomPast, varSrcLast, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  conv_rhs => rw [hA1, hA2]
  -- both sides as box chains; the core equates them
  trans (𝟙 _ ⊗≫ ((braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z))) ◁ ((leftTwoUnitorAssocInv T Z).inv)) ⊗≫ 𝟙 _ : (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ lunit (T ⊗ Z)) ⟶ (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ ((braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z)) ◁ (((tensorIdRight F T Z).inv) ▷ (assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ (𝟙 T ⊗ₘ 𝟙 Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ ((braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z)) ◁ (((assocInvNat F (𝟙 T) (𝟙 Z)).hom) ▷ (lunit T ⊗ₘ 𝟙 Z))) ⊗≫ 𝟙 _ : (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ (F ⊗ₘ (𝟙 T ⊗ₘ 𝟙 Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ assocInv (y₁ ⊗ y₂) T Z ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (braid Z (y₁ ⊗ (y₂ ⊗ T)) ◁ (((pentagonInvPairMirror y₁ y₂ T Z).inv) ▷ (((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ assoc y₁ (y₂ ⊗ T) Z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T Z) ≫ assocInv y₁ y₂ (T ⊗ Z) ≫ assocInv (y₁ ⊗ y₂) T Z ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 Z) ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((braidNat (𝟙 Z) (assocInv y₁ y₂ T)).inv) ▷ (((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z))) ⊗≫ 𝟙 _ : (braid Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 Z) ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ braid Z ((y₁ ⊗ y₂) ⊗ T) ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ◁ (((hexRVar₁ Z (y₁ ⊗ y₂) T).hom) ▷ (((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ braid Z ((y₁ ⊗ y₂) ⊗ T) ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ assocInv (y₁ ⊗ y₂) T Z ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T)) ◁ (((assocInvNat F (𝟙 T) (𝟙 Z)).inv) ▷ (lunit T ⊗ₘ 𝟙 Z))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ assocInv (y₁ ⊗ y₂) T Z ≫ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 Z) ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ (F ⊗ₘ (𝟙 T ⊗ₘ 𝟙 Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T)) ◁ (((tensorIdRight F T Z).hom) ▷ (assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ (F ⊗ₘ (𝟙 T ⊗ₘ 𝟙 Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T) ◁ (((blockInterchange F (braid Z T)).hom) ▷ (assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ braid Z T) ≫ (F ⊗ₘ 𝟙 (T ⊗ Z)) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T) ◁ (((tensorIdRight F Z T).inv) ▷ ((𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ◁ (((assocNat F (𝟙 Z) (𝟙 T)).inv) ▷ ((𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ (F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T) ◁ (((whiskerNatRight (braidNat (𝟙 Z) F) (𝟙 T)).inv) ▷ (assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ◁ (((assocInvNat (𝟙 Z) F (𝟙 T)).inv) ▷ ((braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T))) ◁ (((hexRVar₁ Z (unitObj B) T).inv) ▷ (lunit T ⊗ₘ 𝟙 Z))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T))) ◁ (((hexRVar₁ Z (unitObj B) T).hom) ▷ (lunit T ⊗ₘ 𝟙 Z))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T)) ◁ ((leftTwoUnitorAssocInv T Z).hom)) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ assocInv (unitObj B) T Z ≫ (lunit T ⊗ₘ 𝟙 Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ lunit (T ⊗ Z))) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T) ◁ ((lunitNat (braid Z T)).hom)) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T) ≫ lunit (T ⊗ Z)) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ lunit (Z ⊗ T) ≫ braid Z T)) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T)) ◁ (((leftTwoUnitor Z T).inv) ▷ braid Z T)) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ lunit (Z ⊗ T) ≫ braid Z T) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ (lunit Z ⊗ₘ 𝟙 T) ≫ braid Z T)) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T) ◁ (((tensorRightComp (braid Z (unitObj B)) (lunit Z) T).hom) ▷ braid Z T)) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ (lunit Z ⊗ₘ 𝟙 T) ≫ braid Z T) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ ((braid Z (unitObj B) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ braid Z T)) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T) ◁ (((trWhisk (braidUnitZetaIso Z).symm T).inv) ▷ braid Z T)) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ ((braid Z (unitObj B) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ braid Z T) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (runit Z ⊗ₘ 𝟙 T) ≫ braid Z T)) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T) ◁ (((middleTwoUnitor Z T).hom) ▷ braid Z T)) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ (runit Z ⊗ₘ 𝟙 T) ≫ braid Z T) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ assoc Z (unitObj B) T ≫ (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T)) ≫ (𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T))) ◁ (((assocCounit Z (unitObj B) T).hom) ▷ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T))) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ assocInv Z (unitObj B) T ≫ assoc Z (unitObj B) T ≫ (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T) ⟶ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T)) ≫ (𝟙 _ ⊗≫ (((tensorLeftComp₃ Z (assocInv y₁ y₂ T) (F ⊗ₘ 𝟙 T) (lunit T)).hom) ▷ braid Z T) ⊗≫ 𝟙 _ : ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T) ⟶ ((𝟙 Z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ braid Z T))
  · bicategory
  refine (sinkBackCore Z y₁ y₂ T F).trans ?_
  bicategory

end C14Gen

section FrameSuf

/-- **A rung whose hand cell acts on the suffix.** The hand word is `PreH ≫ s ≫ SufH`, the engine word `PreE ≫ t ≫ SufE`; the
dictionaries convert the prefix (`PreIso`), the middle (`C : s ≅ t`, common to both) and the suffix (`SufIso`, `SufIso'`); the hand cell
`η` and the engine move `κ` act on the suffix. The rung follows from the core `η ≫ SufIso'.hom = SufIso.hom ≫ κ` by two interchanges. -/
theorem hsRAf_rungSuf {a w w' z : B} {PreH PreE : a ⟶ w} (PreIso : PreH ≅ PreE) {s t : w ⟶ w'} (C : s ≅ t)
    {SufH SufH' SufE SufE' : w' ⟶ z} (η : SufH ⟶ SufH') (SufIso : SufH ≅ SufE) (SufIso' : SufH' ≅ SufE') (κ : SufE ⟶ SufE')
    (core : η ≫ SufIso'.hom = SufIso.hom ≫ κ) :
    PreH ◁ (s ◁ η) ≫ PreIso.hom ▷ (s ≫ SufH') ≫ PreE ◁ (C.hom ▷ SufH') ≫ PreE ◁ (t ◁ SufIso'.hom) =
      PreIso.hom ▷ (s ≫ SufH) ≫ PreE ◁ (C.hom ▷ SufH) ≫ PreE ◁ (t ◁ SufIso.hom) ≫ PreE ◁ (t ◁ κ) := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp_assoc]
  congr 2
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, core]

end FrameSuf

section C14

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The hand's end after the sink segment: the unit, `M`, the crossing, the end. -/
abbrev hsRAfC14Suf : A ⊗ d.dual ⟶ unitObj B := 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev
/-- The engine's end: `M`, the crossing, the end. -/
abbrev hsRAfC14SufE : A ⊗ d.dual ⟶ unitObj B := (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev
/-- The hand's suffix before row k17⁻¹ (the generic `hsRAfG14H0` then the end). -/
abbrev hsRAfC14SufH0 : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B := hsRAfG14H0 d.dual A d.dual A d.coevDual ≫ hsRAfC14Suf d M
/-- The hand's suffix after row k14⁻¹. -/
abbrev hsRAfC14SufH4 : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B := hsRAfG14H4 d.dual A d.dual A d.coevDual ≫ hsRAfC14Suf d M
/-- The engine's suffix before its steps. -/
abbrev hsRAfC14SufE0 : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B := hsRAfG14W0 d.dual A d.dual A d.coevDual ≫ hsRAfC14SufE d M
/-- The engine's suffix after its steps. -/
abbrev hsRAfC14SufE3 : d.dual ⊗ (A ⊗ (d.dual ⊗ A)) ⟶ unitObj B := hsRAfG14W3 d.dual A d.dual A d.coevDual ≫ hsRAfC14SufE d M
/-- The suffix pieces of `hsRCDict0`: the regrouping, the unit. -/
noncomputable def hsRAfC14SufIso0 : hsRAfC14SufH0 d M ≅ hsRAfC14SufE0 d M :=
  whiskerRightIso (hsRAfG14Dict0 d.dual A d.dual A d.coevDual) (hsRAfC14Suf d M) ≪≫
    whiskerLeftIso (hsRAfG14W0 d.dual A d.dual A d.coevDual) (⊗𝟙 : hsRAfC14Suf d M ≅ hsRAfC14SufE d M)
/-- The suffix pieces of `hsRCDict4`: the three-fold tensorator, the unit. -/
noncomputable def hsRAfC14SufIso4 : hsRAfC14SufH4 d M ≅ hsRAfC14SufE3 d M :=
  whiskerRightIso (hsRAfG14Dict4 d.dual A d.dual A d.coevDual) (hsRAfC14Suf d M) ≪≫
    whiskerLeftIso (hsRAfG14W3 d.dual A d.dual A d.coevDual) (⊗𝟙 : hsRAfC14Suf d M ≅ hsRAfC14SufE d M)
/-- The hand cells of rows k17⁻¹-k14⁻¹ on the suffix. -/
abbrev hsRAfC14Eta : hsRAfC14SufH0 d M ⟶ hsRAfC14SufH4 d M :=
  (hsRAfG14Step1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step2 d.dual A d.dual A d.coevDual ≪≫
    hsRAfG14Step3 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step4 d.dual A d.dual A d.coevDual).hom ▷ hsRAfC14Suf d M
/-- The engine's cells on the suffix. -/
abbrev hsRAfC14Kappa : hsRAfC14SufE0 d M ⟶ hsRAfC14SufE3 d M :=
  (hsRAfG14Eng1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Eng2 d.dual A d.dual A d.coevDual ≪≫
    hsRAfG14Eng3 d.dual A d.dual A d.coevDual).hom ▷ hsRAfC14SufE d M

/-- The core of row k14⁻¹ in the frame's terms, from the generic statement. -/
theorem hsRAfC14_core
    (G : (hsRAfG14Step1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step2 d.dual A d.dual A d.coevDual ≪≫
          hsRAfG14Step3 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step4 d.dual A d.dual A d.coevDual).hom ≫
          (hsRAfG14Dict4 d.dual A d.dual A d.coevDual).hom =
        (hsRAfG14Dict0 d.dual A d.dual A d.coevDual).hom ≫
          (hsRAfG14Eng1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Eng2 d.dual A d.dual A d.coevDual ≪≫
            hsRAfG14Eng3 d.dual A d.dual A d.coevDual).hom) :
    hsRAfC14Eta d M ≫ (hsRAfC14SufIso4 d M).hom = (hsRAfC14SufIso0 d M).hom ≫ hsRAfC14Kappa d M := by
  have G' := congrArg (fun z => z ▷ hsRAfC14Suf d M) G
  simp only [Iso.trans_hom] at G'
  simp only [hsRAfC14Eta, hsRAfC14Kappa, hsRAfC14SufIso0, hsRAfC14SufIso4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Category.assoc]
  rw [← Category.assoc, ← comp_whiskerRight, G', comp_whiskerRight, Category.assoc, ← whisker_exchange]

end C14

end

end TwoDualizableData

end Cattrace
