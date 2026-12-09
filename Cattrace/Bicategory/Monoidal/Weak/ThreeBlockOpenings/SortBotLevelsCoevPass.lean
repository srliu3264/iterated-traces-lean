import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEq

/-!
# `pext` with a free source, and its splitting at a composite prefix (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `pext Φ C` (`SortBotLevelsCoevPext`) passes the front
`(L•_Z ⊗ U_W) ⊙ ((C ⊗ U_Z) ⊗ U_W)` through a prefix `Φ : I ⟶ Z ⊗ W`; its four cells make sense for any source `X`, and the letter bricks of
step (E) need them letter by letter, so: `frontMerge C Z W` reads the two front letters at the block `Z ⊗ W` (`lunitInvTensor`, `k6Gen`),
`passCore C h` passes `L•` and the block through any 1-cell `h` (`L•`-naturality, `blockInterchange`), and `passFront C g` is their
composite — `pext Φ C` when the source is the unit (`pext_hom_eq_passFront`, the cells `k6Gen` and `L•`-nat exchanged). `passCore_comp` and
`passFront_comp` split the pass at a composite `h ⊙ g` into the passes at `g` (under `h`) and at `h`, with the tensorator
`tensorLeftComp (A ⊗ A') h g` closing (`lunitInvNat_comp_hom`, `blockInterchange_comp_right`; the tensorators `tensorLeftComp I h g` cancel).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Defs

variable {A A' : B} (C : unitObj B ⟶ A ⊗ A')

/-- The two front letters `L•_Z ⊗ U_W`, `(C ⊗ U_Z) ⊗ U_W` read at the block `Z ⊗ W`:
`(L•_Z ⊗ U_W) ⊙ ((C ⊗ U_Z) ⊗ U_W) ≅ L•_{Z⊗W} ⊙ (C ⊗ U_{Z⊗W}) ⊙ a•_{A⊗A',Z,W}` (Stay's `λ` for `L•`, `lunitInvTensor Z W`, and `a•` past
`C ⊗ U`, `k6Gen C Z W`). -/
def frontMerge (Z W : B) :
    (lunitInv Z ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≅ lunitInv (Z ⊗ W) ≫ (C ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assocInv (A ⊗ A') Z W :=
  whiskerRightIso (lunitInvTensor Z W) ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≪⊗≫ whiskerLeftIso (lunitInv (Z ⊗ W)) (k6Gen C Z W) ≪⊗≫ Iso.refl _

/-- `L•` and the block `C ⊗ U` passed through a 1-cell `h`: `h ⊙ L•_X ⊙ (C ⊗ U_X) ≅ L•_{X₀} ⊙ (C ⊗ U_{X₀}) ⊙ (U_{A⊗A'} ⊗ h)` (the naturality of
`L•` at `h`, the interchange of `C` with `h`). -/
def passCore {X₀ X : B} (h : X₀ ⟶ X) :
    h ≫ lunitInv X ≫ (C ⊗ₘ 𝟙 X) ≅ lunitInv X₀ ≫ (C ⊗ₘ 𝟙 X₀) ≫ (𝟙 (A ⊗ A') ⊗ₘ h) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak h) (C ⊗ₘ 𝟙 X) ≪⊗≫ whiskerLeftIso (lunitInv X₀) (blockInterchange C h) ≪⊗≫
    Iso.refl _

/-- `pext` with a free source: the front `(L•_Z ⊗ U_W) ⊙ ((C ⊗ U_Z) ⊗ U_W)` passed through `g : X ⟶ Z ⊗ W`, as `frontMerge` under `g` and
`passCore C g` before `a•`. -/
def passFront {X Z W : B} (g : X ⟶ Z ⊗ W) :
    g ≫ (lunitInv Z ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≅
      lunitInv X ≫ (C ⊗ₘ 𝟙 X) ≫ (𝟙 (A ⊗ A') ⊗ₘ g) ≫ assocInv (A ⊗ A') Z W :=
  whiskerLeftIso g (frontMerge C Z W) ≪⊗≫ whiskerRightIso (passCore C g) (assocInv (A ⊗ A') Z W) ≪⊗≫ Iso.refl _

theorem frontMerge_hom (Z W : B) :
    (frontMerge C Z W).hom =
      (lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ lunitInv (Z ⊗ W) ◁ (k6Gen C Z W).hom := by
  simp only [frontMerge, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  bicategory

theorem passCore_hom {X₀ X : B} (h : X₀ ⟶ X) :
    (passCore C h).hom =
      (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak h).hom ▷ (C ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ lunitInv X₀ ◁ (blockInterchange C h).hom := by
  simp only [passCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp,
    Category.comp_id]
  bicategory

theorem passFront_hom {X Z W : B} (g : X ⟶ Z ⊗ W) :
    (passFront C g).hom =
      g ◁ (frontMerge C Z W).hom ≫ g ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (passCore C g).hom ▷ assocInv (A ⊗ A') Z W ≫
        (α_ _ _ _).hom ≫ lunitInv X ◁ (α_ _ _ _).hom := by
  simp only [passFront, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  bicategory

/-- `pext Φ C` is `passFront C Φ`: the same four cells, `k6Gen` and the naturality of `L•` exchanged (disjoint factors). -/
theorem pext_hom_eq_passFront {Z W : B} (Φ : unitObj B ⟶ Z ⊗ W) : (pext Φ C).hom = (passFront C Φ).hom := by
  rw [pext_hom, passFront_hom, frontMerge_hom, passCore_hom]
  calc _ = 𝟙 _ ⊗≫ Φ ◁ ((lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInvNaturalityWeak Φ).hom ▷ (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ Φ)) ◁ (k6Gen C Z W).hom) ⊗≫
        lunitInv (unitObj B) ◁ ((blockInterchange C Φ).hom ▷ assocInv (A ⊗ A') Z W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Φ ◁ ((lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ⊗≫
        ((Φ ≫ lunitInv (Z ⊗ W)) ◁ (k6Gen C Z W).hom ≫
          (lunitInvNaturalityWeak Φ).hom ▷ ((C ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assocInv (A ⊗ A') Z W)) ⊗≫
        lunitInv (unitObj B) ◁ ((blockInterchange C Φ).hom ▷ assocInv (A ⊗ A') Z W) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The pass through a composite `h ⊙ g`: the pass through `g` under `h`, then through `h` before `U ⊗ g`, then the tensorator
`tensorLeftComp (A ⊗ A') h g` (the naturality of `L•` and the interchange split along the composite; the tensorators
`tensorLeftComp I h g` cancel). -/
theorem passCore_comp {X₀ X₁ X : B} (h : X₀ ⟶ X₁) (g : X₁ ⟶ X) :
    (passCore C (h ≫ g)).hom =
      𝟙 _ ⊗≫ h ◁ (passCore C g).hom ⊗≫ (passCore C h).hom ▷ (𝟙 (A ⊗ A') ⊗ₘ g) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ (tensorLeftComp (A ⊗ A') h g).hom) := by
  have hL : (lunitInvNaturalityWeak (h ≫ g)).hom =
      (α_ h g (lunitInv X)).hom ≫ h ◁ (lunitInvNaturalityWeak g).hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak h).hom ▷ (𝟙 (unitObj B) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
        lunitInv X₀ ◁ (tensorLeftComp (unitObj B) h g).hom :=
    lunitInvNat_comp_hom h g
  rw [passCore_hom, passCore_hom, passCore_hom, hL, blockInterchange_comp_right]
  calc _ = 𝟙 _ ⊗≫ h ◁ ((lunitInvNaturalityWeak g).hom ▷ (C ⊗ₘ 𝟙 X)) ⊗≫
        (lunitInvNaturalityWeak h).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (C ⊗ₘ 𝟙 X)) ⊗≫
        lunitInv X₀ ◁ (((tensorLeftComp (unitObj B) h g).hom ≫ (tensorLeftComp (unitObj B) h g).inv) ▷ (C ⊗ₘ 𝟙 X)) ⊗≫
        lunitInv X₀ ◁ ((𝟙 (unitObj B) ⊗ₘ h) ◁ (blockInterchange C g).hom) ⊗≫
        lunitInv X₀ ◁ ((blockInterchange C h).hom ▷ (𝟙 (A ⊗ A') ⊗ₘ g)) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ (tensorLeftComp (A ⊗ A') h g).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ h ◁ ((lunitInvNaturalityWeak g).hom ▷ (C ⊗ₘ 𝟙 X)) ⊗≫
        ((lunitInvNaturalityWeak h).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (C ⊗ₘ 𝟙 X)) ≫
          (lunitInv X₀ ≫ (𝟙 (unitObj B) ⊗ₘ h)) ◁ (blockInterchange C g).hom) ⊗≫
        lunitInv X₀ ◁ ((blockInterchange C h).hom ▷ (𝟙 (A ⊗ A') ⊗ₘ g)) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ (tensorLeftComp (A ⊗ A') h g).hom) := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ h ◁ ((lunitInvNaturalityWeak g).hom ▷ (C ⊗ₘ 𝟙 X)) ⊗≫
        ((h ≫ lunitInv X₁) ◁ (blockInterchange C g).hom ≫
          (lunitInvNaturalityWeak h).hom ▷ ((C ⊗ₘ 𝟙 X₁) ≫ (𝟙 (A ⊗ A') ⊗ₘ g))) ⊗≫
        lunitInv X₀ ◁ ((blockInterchange C h).hom ▷ (𝟙 (A ⊗ A') ⊗ₘ g)) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ (tensorLeftComp (A ⊗ A') h g).hom) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The front passed through a composite `h ⊙ g`: `passFront C g` under `h`, `passCore C h` before `(U ⊗ g) ⊙ a•`, then the tensorator. -/
theorem passFront_comp {X₀ X Z W : B} (h : X₀ ⟶ X) (g : X ⟶ Z ⊗ W) :
    (passFront C (h ≫ g)).hom =
      𝟙 _ ⊗≫ h ◁ (passFront C g).hom ⊗≫ (passCore C h).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ g) ≫ assocInv (A ⊗ A') Z W) ⊗≫
        lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ ((tensorLeftComp (A ⊗ A') h g).hom ▷ assocInv (A ⊗ A') Z W)) ⊗≫ 𝟙 _ := by
  rw [passFront_hom, passFront_hom, passCore_comp]
  bicategory

/-- `passCore` is natural in the 1-cell passed. -/
theorem passCore_natural {X₀ X : B} {h h' : X₀ ⟶ X} (θ : h ⟶ h') :
    θ ▷ (lunitInv X ≫ (C ⊗ₘ 𝟙 X)) ≫ (passCore C h').hom =
      (passCore C h).hom ≫ lunitInv X₀ ◁ ((C ⊗ₘ 𝟙 X₀) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ θ)) := by
  rw [passCore_hom, passCore_hom]
  have h1 : θ ▷ lunitInv X ≫ (lunitInvNaturalityWeak h').hom =
      (lunitInvNaturalityWeak h).hom ≫ lunitInv X₀ ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) :=
    lunitInvNat_natural θ
  have h2 := blockInterchange_natural_right C θ
  calc _ = 𝟙 _ ⊗≫ (θ ▷ lunitInv X ≫ (lunitInvNaturalityWeak h').hom) ▷ (C ⊗ₘ 𝟙 X) ⊗≫
        lunitInv X₀ ◁ (blockInterchange C h').hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInvNaturalityWeak h).hom ▷ (C ⊗ₘ 𝟙 X) ⊗≫
        lunitInv X₀ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) ▷ (C ⊗ₘ 𝟙 X) ≫ (blockInterchange C h').hom) := by
        rw [h1]; bicategory
    _ = _ := by rw [h2]; bicategory

/-- `passFront` is natural in the 1-cell passed. -/
theorem passFront_natural {X Z W : B} {g g' : X ⟶ Z ⊗ W} (θ : g ⟶ g') :
    θ ▷ ((lunitInv Z ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ (passFront C g').hom =
      (passFront C g).hom ≫
        lunitInv X ◁ ((C ⊗ₘ 𝟙 X) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ θ) ▷ assocInv (A ⊗ A') Z W)) := by
  rw [passFront_hom, passFront_hom]
  calc _ = 𝟙 _ ⊗≫ (θ ▷ ((lunitInv Z ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ g' ◁ (frontMerge C Z W).hom) ⊗≫
        (passCore C g').hom ▷ assocInv (A ⊗ A') Z W ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (frontMerge C Z W).hom ⊗≫
        (θ ▷ (lunitInv (Z ⊗ W) ≫ (C ⊗ₘ 𝟙 (Z ⊗ W))) ≫ (passCore C g').hom) ▷ assocInv (A ⊗ A') Z W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [passCore_natural]; bicategory

end Defs

section Slot

variable {A A' : B} (C : unitObj B ⟶ A ⊗ A')

/-- **The pass through a slot letter `x ⊗ U_Q`** (the generic form of `coevExtract_hom_normal`'s (A1)+(A2)): `passFront C (x ⊗ U_Q)` is the
naturality of `L•` at `x` in the slot (`k2Gen Q x`), the interchange of `C` with `x` in the slot (`k3Gen C x Q`), the front read at the block
`X ⊗ Q` (`frontMerge C X Q`) and `a•` past `(U ⊗ x) ⊗ U` (`k8Gen (A ⊗ A') x Q`) — by `lunitInvTensor_natural_left x Q` and
`assocInvNat_pass_interchange C x`, the cells `k8Gen I x Q` cancelling. -/
theorem passFront_tensorRight {X Y : B} (x : X ⟶ Y) (Q : B) :
    (passFront C (x ⊗ₘ 𝟙 Q)).hom =
      𝟙 _ ⊗≫ (k2Gen Q x).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ⊗≫ (lunitInv X ⊗ₘ 𝟙 Q) ◁ (k3Gen C x Q).hom ⊗≫
        (frontMerge C X Q).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ x) ⊗ₘ 𝟙 Q) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((C ⊗ₘ 𝟙 (X ⊗ Q)) ◁ (k8Gen (A ⊗ A') x Q).hom) ⊗≫ 𝟙 _ := by
  -- (A1) solved for the pass form, and (A2)
  have hA1 : (x ⊗ₘ 𝟙 Q) ◁ (lunitInvTensor Y Q).hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (unitObj B) Y Q ≫ (α_ _ _ _).hom =
      (k2Gen Q x).hom ≫ (lunitInvTensor X Q).hom ▷ ((𝟙 (unitObj B) ⊗ₘ x) ⊗ₘ 𝟙 Q) ≫ (α_ _ _ _).hom ≫
        lunitInv (X ⊗ Q) ◁ (k8Gen (unitObj B) x Q).hom := by
    have h : (k2Gen Q x).hom ≫ (lunitInvTensor X Q).hom ▷ ((𝟙 (unitObj B) ⊗ₘ x) ⊗ₘ 𝟙 Q) =
        (x ⊗ₘ 𝟙 Q) ◁ (lunitInvTensor Y Q).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (unitObj B) Y Q ≫
          (α_ (lunitInv (X ⊗ Q)) (𝟙 (unitObj B) ⊗ₘ (x ⊗ₘ 𝟙 Q)) (assocInv (unitObj B) Y Q)).hom ≫
          lunitInv (X ⊗ Q) ◁ (k8Gen (unitObj B) x Q).inv ≫ (α_ _ _ _).inv :=
      lunitInvTensor_natural_left x Q
    conv_rhs => rw [← Category.assoc, h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
  have hA2 := assocInvNat_pass_interchange C x (W := Q)
  rw [passFront_hom, frontMerge_hom, frontMerge_hom, passCore_hom]
  calc _ = 𝟙 _ ⊗≫ (x ⊗ₘ 𝟙 Q) ◁ ((lunitInvTensor Y Q).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q)) ⊗≫
        (((x ⊗ₘ 𝟙 Q) ≫ lunitInv (Y ⊗ Q)) ◁ (k6Gen C Y Q).hom ≫
          (lunitInvNaturalityWeak (x ⊗ₘ 𝟙 Q)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ Q)) ≫ assocInv (A ⊗ A') Y Q)) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((blockInterchange C (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (A ⊗ A') Y Q) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (x ⊗ₘ 𝟙 Q) ◁ ((lunitInvTensor Y Q).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q)) ⊗≫
        ((lunitInvNaturalityWeak (x ⊗ₘ 𝟙 Q)).hom ▷ (assocInv (unitObj B) Y Q ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q)) ≫
          (lunitInv (X ⊗ Q) ≫ (𝟙 (unitObj B) ⊗ₘ (x ⊗ₘ 𝟙 Q))) ◁ (k6Gen C Y Q).hom) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((blockInterchange C (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (A ⊗ A') Y Q) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((x ⊗ₘ 𝟙 Q) ◁ (lunitInvTensor Y Q).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (unitObj B) Y Q ≫ (α_ _ _ _).hom) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (x ⊗ₘ 𝟙 Q)) ◁ (k6Gen C Y Q).hom ≫ (α_ _ _ _).inv ≫
          (blockInterchange C (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (A ⊗ A') Y Q ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k2Gen Q x).hom ≫ (lunitInvTensor X Q).hom ▷ ((𝟙 (unitObj B) ⊗ₘ x) ⊗ₘ 𝟙 Q) ≫ (α_ _ _ _).hom ≫
          lunitInv (X ⊗ Q) ◁ (k8Gen (unitObj B) x Q).hom) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (x ⊗ₘ 𝟙 Q)) ◁ (k6Gen C Y Q).hom ≫ (α_ _ _ _).inv ≫
          (blockInterchange C (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (A ⊗ A') Y Q ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        rw [hA1]
    _ = 𝟙 _ ⊗≫ (k2Gen Q x).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ⊗≫
        (lunitInvTensor X Q).hom ▷ (((𝟙 (unitObj B) ⊗ₘ x) ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q)) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((α_ _ _ _).inv ≫ (k8Gen (unitObj B) x Q).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ≫ (α_ _ _ _).hom ≫
          (𝟙 (unitObj B) ⊗ₘ (x ⊗ₘ 𝟙 Q)) ◁ (k6Gen C Y Q).hom ≫ (α_ _ _ _).inv ≫
          (blockInterchange C (x ⊗ₘ 𝟙 Q)).hom ▷ assocInv (A ⊗ A') Y Q ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k2Gen Q x).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ⊗≫
        ((lunitInvTensor X Q).hom ▷ (((𝟙 (unitObj B) ⊗ₘ x) ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q)) ≫
          (lunitInv (X ⊗ Q) ≫ assocInv (unitObj B) X Q) ◁ (k3Gen C x Q).hom) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((k6Gen C X Q).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ x) ⊗ₘ 𝟙 Q)) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((C ⊗ₘ 𝟙 (X ⊗ Q)) ◁ (k8Gen (A ⊗ A') x Q).hom) ⊗≫ 𝟙 _ := by
        rw [← hA2]
        bicategory
    _ = 𝟙 _ ⊗≫ (k2Gen Q x).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Q) ⊗≫
        ((lunitInv X ⊗ₘ 𝟙 Q) ◁ (k3Gen C x Q).hom ≫
          (lunitInvTensor X Q).hom ▷ (((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Q) ≫ ((𝟙 (A ⊗ A') ⊗ₘ x) ⊗ₘ 𝟙 Q))) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((k6Gen C X Q).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ x) ⊗ₘ 𝟙 Q)) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((C ⊗ₘ 𝟙 (X ⊗ Q)) ◁ (k8Gen (A ⊗ A') x Q).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end Slot

end Cattrace.MonoidalBicategory
