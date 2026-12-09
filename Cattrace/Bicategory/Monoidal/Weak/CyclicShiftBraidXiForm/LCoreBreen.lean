import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LHexFrames
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LSlideZigzag

/-!
# Brick G of the lower swaps residue (Σ), part `LCoreBreen`: the three-object core, definitions and the `Θ_L` side

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part L; G3 hand BN under the
text protocol, 2026-12-02). In brick G the letters are `S`, `T = R'`, `Z = R ⊗ S'`, and the tail `(a•_{R',R,S'} ⊗ S) ⊙ a_{R'⊗R,S',S}` is inert, so the brick
is a statement about three FREE objects `S T Z`, between the word `a•_{S,T,Z} ⊙ b_{S⊗T,Z} ⊙ a•_{Z,S,T} ⊙ b_{Z⊗S,T} ⊙ a•_{T,Z,S}` and `b_{S,T⊗Z}` (the outer
unit `η^a_{S,T,Z}` of both sides stripped):

* `cyclicShiftBraidLCore S T Z`: the steps of `Θ_L` — `S_{S,T|Z}` (L1 without its unit), `S'_1(Z,S,T)` (L2), `R_1(S,Z,T)⁻¹` (L3 with its two cancellations),
  `b_{(U_S,b_{Z,T})}⁻¹` (L4), `S ⊗ ν_{T,Z}` (L5);
* `cyclicShiftXiSyllepsisLCore S T Z`: `Ξ⁻¹_{Z,S,T}`, `ν_{T,Z⊗S}`, the inverse unit of `a` at `(T,Z,S)`;
* `cyclicShiftBraidLCore_hom_eq_mid` (this module) and `cyclicShiftXiSyllepsisLCore_hom_eq_mid` (`LCoreXi`): both equal the MIDDLE FORM
  `S_{Z,S|T}` ; `b_{(b_{S,T},U_Z)}⁻¹` ; `S'_1(T,S,Z)` ; `R_1(S,T,Z)⁻¹` ; `ν_{T,Z} ⊗ S`.

The `Θ_L` side: L4, L5 become `b_{(U_S,b_{T,Z})}` ; `ν_{T,Z} ⊗ S` (`braidNat_inv_whiskerLeft_syllepsis_eq`); the second-slot slide is Breen's equation in
the landed form `braidNat_snd_eq_viaBreen S T Z` (`Weak/SyllepsisYangBaxterMirror.lean`: `R_1(S,Z,T)` ; `breenFramedIsoMirror⁻¹` ; `R_1(S,T,Z)⁻¹`), whose
`R_1(S,Z,T)` cancels L3 and whose `S''_1(S,T,Z)⁻¹` cancels against L1, L2 re-cut by `hexS_hexSVarFirst_eq_hexS_hexSVarLast S T Z`. No interchange in this
module. Local notation for the letters (associators at the six orders, block braidings, strand crossings) is file-local.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section OpenDefs

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- `Θ_L` on three free objects `S T Z`, with the unit of L1 stripped: `S_{S,T|Z}` (L1), the opening `S'_1(Z,S,T)` (L2), `R_1(S,Z,T)⁻¹` (L3 with its two
cancellations), `b_{(U_S,b_{Z,T})}⁻¹` (L4), `S ⊗ ν_{T,Z}` (L5). -/
def cyclicShiftBraidLCore (S T Z : B) :
    assocInv S T Z ≫ braid (S ⊗ T) Z ≫ assocInv Z S T ≫ braid (Z ⊗ S) T ≫ assocInv T Z S ≅ braid S (T ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hexS S T Z) (braid (Z ⊗ S) T ≫ assocInv T Z S) ≪⊗≫
    whiskerLeftIso (hexSTgt S T Z) (hexSVarFirst Z S T) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ braid T Z) (whiskerRightIso (hexRVar₁ S Z T).symm (braid Z T ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ braid T Z) (braidNat (𝟙 S) (braid Z T)).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit S (syllepsis T Z)) (braid S (T ⊗ Z)) ≪⊗≫
    Iso.refl _

/-- The `Ξ`–`ν` composite on three free objects `S T Z`, with the outer unit stripped: `Ξ⁻¹_{Z,S,T}`, `ν_{T,Z⊗S}`, the inverse unit of `a` at `(T,Z,S)`. -/
def cyclicShiftXiSyllepsisLCore (S T Z : B) :
    assocInv S T Z ≫ braid (S ⊗ T) Z ≫ assocInv Z S T ≫ braid (Z ⊗ S) T ≫ assocInv T Z S ≅ braid S (T ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (threeBlockXiIso Z S T).symm (braid (Z ⊗ S) T ≫ assocInv T Z S) ≪⊗≫
    whiskerLeftIso (braid S (T ⊗ Z) ≫ assoc T Z S) (whiskerRightIso (syllepsis T (Z ⊗ S)) (assocInv T Z S)) ≪⊗≫
    whiskerLeftIso (braid S (T ⊗ Z)) (assocUnit T Z S).symm ≪⊗≫
    Iso.refl _

end OpenDefs

section OpenEq

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (S T Z : B)

/-! Local names (file-local notation; `S T Z` are the section's). Associators at the six orders, the six block braidings, the nine strand crossings. -/

set_option hygiene false in
local notation "a₁" => (assoc S T Z)
set_option hygiene false in
local notation "a₁'" => (assocInv S T Z)
set_option hygiene false in
local notation "a₂" => (assoc T Z S)
set_option hygiene false in
local notation "a₂'" => (assocInv T Z S)
set_option hygiene false in
local notation "a₃" => (assoc Z S T)
set_option hygiene false in
local notation "a₃'" => (assocInv Z S T)
set_option hygiene false in
local notation "a₄" => (assoc T S Z)
set_option hygiene false in
local notation "a₅" => (assoc Z T S)
set_option hygiene false in
local notation "a₅'" => (assocInv Z T S)
set_option hygiene false in
local notation "β₁" => (braid (S ⊗ T) Z)
set_option hygiene false in
local notation "β₂" => (braid (Z ⊗ S) T)
set_option hygiene false in
local notation "β₃" => (braid S (T ⊗ Z))
set_option hygiene false in
local notation "β₄" => (braid T (Z ⊗ S))
set_option hygiene false in
local notation "β₅" => (braid (T ⊗ S) Z)
set_option hygiene false in
local notation "β₆" => (braid S (Z ⊗ T))
set_option hygiene false in
local notation "cST" => (braid S T ⊗ₘ 𝟙 Z)
set_option hygiene false in
local notation "cSZ" => (𝟙 T ⊗ₘ braid S Z)
set_option hygiene false in
local notation "cTZ" => (braid T Z ⊗ₘ 𝟙 S)
set_option hygiene false in
local notation "cTS" => (𝟙 Z ⊗ₘ braid T S)
set_option hygiene false in
local notation "dST" => (𝟙 Z ⊗ₘ braid S T)
set_option hygiene false in
local notation "cZT" => (braid Z T ⊗ₘ 𝟙 S)
set_option hygiene false in
local notation "dTZ" => (𝟙 S ⊗ₘ braid T Z)
set_option hygiene false in
local notation "H1" => (hexS S T Z).hom
set_option hygiene false in
local notation "H2" => (hexS Z S T).hom
set_option hygiene false in
local notation "H3" => (hexS T S Z).hom
set_option hygiene false in
local notation "R2" => (hexR T Z S).hom
set_option hygiene false in
local notation "SF₂" => (hexSVarFirst Z S T).hom
set_option hygiene false in
local notation "SF₃" => (hexSVarFirst T S Z).hom
set_option hygiene false in
local notation "SL₁" => (hexSVarLast S T Z)
set_option hygiene false in
local notation "Ra" => (hexRVar₁ S T Z)
set_option hygiene false in
local notation "Rb" => (hexRVar₁ T Z S)
set_option hygiene false in
local notation "Rc" => (hexRVar₁ S Z T)
set_option hygiene false in
local notation "Nx" => (braidNat (braid S T) (𝟙 Z))
set_option hygiene false in
local notation "N4" => (braidNat (𝟙 S) (braid Z T))
set_option hygiene false in
local notation "N4'" => (braidNat (𝟙 S) (braid T Z))
set_option hygiene false in
local notation "νL5" => (whiskerLeftEquivCounit S (syllepsis T Z))
set_option hygiene false in
local notation "νx5" => (whiskerLeftEquivCounit Z (syllepsis S T))
set_option hygiene false in
local notation "νs1" => (whiskerLeftEquivCounit Z (syllepsis T S))
set_option hygiene false in
local notation "νs2" => (whiskerRightEquivCounit (syllepsis T Z) S)
set_option hygiene false in
local notation "νB" => (syllepsis T (Z ⊗ S))
set_option hygiene false in
local notation "MID" => (𝟙 _ ⊗≫ (a₁' ≫ β₁) ◁ H2 ⊗≫ a₁' ◁ (Nx).inv ▷ (a₅' ≫ cZT) ⊗≫ (a₁' ≫ cST) ◁ SF₃ ▷ cZT ⊗≫
  (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)

/-- (B) The `Θ_L` side in the middle form: `S_{Z,S|T}`, the first-slot slide back, the opening `S'_1(T,S,Z)`, `R_1(S,T,Z)⁻¹`, `ν_{T,Z} ⊗ S`.
By the slide conversion `braidNat_inv_whiskerLeft_syllepsis_eq`, Breen's equation in the landed form `braidNat_snd_eq_viaBreen S T Z`, and the
frame `hexS_hexSVarFirst_eq_hexS_hexSVarLast S T Z`. -/
theorem cyclicShiftBraidLCore_hom_eq_mid :
    (cyclicShiftBraidLCore S T Z).hom = MID := by
  have hT1 := braidNat_inv_whiskerLeft_syllepsis_eq S T Z
  have hF := hexS_hexSVarFirst_eq_hexS_hexSVarLast S T Z
  have hN : (N4').hom = 𝟙 _ ⊗≫ dTZ ◁ (Rc).hom ⊗≫ (breenFramedIsoMirror S T Z).inv ⊗≫ (Ra).inv ▷ cTZ ⊗≫ 𝟙 _ := by
    rw [braidNat_snd_eq_viaBreen S T Z]
    simp only [braidNatSndViaBreen, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hBFM : (breenFramedIsoMirror S T Z).inv =
      𝟙 _ ⊗≫ (SL₁).inv ▷ (dST ≫ a₅') ⊗≫ a₁' ◁ ((Nx).inv ▷ a₅') ⊗≫ (a₁' ≫ cST) ◁ SF₃ ⊗≫ 𝟙 _ := by
    simp only [breenFramedIsoMirror, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv]
    bicategory
  simp only [cyclicShiftBraidLCore, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  trans (𝟙 _ ⊗≫ H1 ▷ (β₂ ≫ a₂') ⊗≫ hexSTgt S T Z ◁ SF₂ ⊗≫ dTZ ◁ ((Rc).inv ▷ cZT) ⊗≫
      (𝟙 _ ⊗≫ dTZ ◁ (N4).inv ⊗≫ (νL5).hom ▷ β₃ ⊗≫ 𝟙 _ : dTZ ≫ β₆ ≫ cZT ⟶ β₃) ⊗≫ 𝟙 _)
  · bicategory
  rw [hT1, hN, hBFM]
  trans (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ H1 ▷ (β₂ ≫ a₂') ⊗≫ hexSTgt S T Z ◁ SF₂ ⊗≫ 𝟙 _ :
        a₁' ≫ β₁ ≫ a₃' ≫ β₂ ≫ a₂' ⟶ hexSTgt S T Z ≫ a₃ ≫ hexSTgt Z S T) ⊗≫
      dTZ ◁ (((Rc).inv ≫ (Rc).hom) ▷ cZT) ⊗≫
      (SL₁).inv ▷ (dST ≫ a₅' ≫ cZT) ⊗≫ a₁' ◁ (Nx).inv ▷ (a₅' ≫ cZT) ⊗≫ (a₁' ≫ cST) ◁ SF₃ ▷ cZT ⊗≫
      (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [hF, Iso.inv_hom_id]
  trans (𝟙 _ ⊗≫ (a₁' ≫ β₁) ◁ H2 ⊗≫ ((SL₁).hom ≫ (SL₁).inv) ▷ (dST ≫ a₅' ≫ cZT) ⊗≫
      a₁' ◁ (Nx).inv ▷ (a₅' ≫ cZT) ⊗≫ (a₁' ≫ cST) ◁ SF₃ ▷ cZT ⊗≫
      (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.hom_inv_id]
  bicategory

end OpenEq

end BraidedMonoidalBicategory

end Cattrace
