import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LCoreBreen

/-!
# Brick G of the lower swaps residue (Σ), part `LCoreXi`: the `Ξ`–`ν` side of the three-object core, and the core equality

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part L; G3 hand BN under the
text protocol, 2026-12-02). Definitions and the middle form: `LCoreBreen`.

* `cyclicShiftXiSyllepsisLCore_hom_eq_mid`: `Ξ⁻¹_{Z,S,T}` ; `ν_{T,Z⊗S}` ; `(η^a_{T,Z,S})⁻¹` is the middle form. (1) The sylleptic axiom in counit form at
  `(T, Z, S)` (`syllepsis_hexR_counit_form`, `Weak/SyllepsisCounitForms.lean`) splits `ν_{T,Z⊗S}` into `R_{T|Z,S}`, `S_{Z,S|T}` and the strands
  `Z ⊗ ν_{T,S}`, `(η^a_{Z,T,S})⁻¹`, `ν_{T,Z} ⊗ S`. (2) `R_1(S,T,Z)⁻¹` (the factor (x1)⁻¹ of `Ξ⁻¹`) passes the opened ν-part by one interchange; then
  (x2)⁻¹ `= R_1(T,Z,S)⁻¹` cancels the `R_{T|Z,S}` (`hexRVar₁_hom_eq_counit_unit`). (3) The inserted `a• ⊙ a` and the left block (first-slot slide, opening)
  pass by two interchanges; (x5)⁻¹ `= (Z ⊗ ν_{S,T})⁻¹` and `(ε^a_{Z,T,S})⁻¹` then cancel against the strands around `S_{Z,S|T}` — the symmetry axiom,
  `syllepsis_symmetry_assoc_zigzag_whisker Z S T`.
* `cyclicShiftBraidL_core_eq_xi_syllepsis S T Z`: the core of brick G, `Θ_L`'s steps = `Ξ⁻¹` ; `ν` ; `η⁻¹` on three free objects.

Axioms of the braided structure used, each once: Stay's Breen axiom (through `braidNat_snd_eq_viaBreen`, in `LCoreBreen`), the sylleptic axiom against `R`
(counit form), the symmetry axiom. Over a merely sylleptic `B` the two sides differ by the twist `ν_{S,T}` against `ν_{T,S}`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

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

/-- (A) The `Ξ`–`ν` side in the middle form. The sylleptic axiom in counit form at `(T, Z, S)` splits `ν_{T,Z⊗S}`; its `R_{T|Z,S}` cancels (x2)⁻¹ of
`Ξ⁻¹` (`hexRVar₁_hom_eq_counit_unit`); the symmetry axiom and a triangle of `a` (`syllepsis_symmetry_assoc_zigzag_whisker Z S T`) cancel (x5)⁻¹ and
`ε⁻¹` against the strands; three interchanges. -/
theorem cyclicShiftXiSyllepsisLCore_hom_eq_mid :
    (cyclicShiftXiSyllepsisLCore S T Z).hom = MID := by
  have hk := syllepsis_hexR_counit_form T Z S
  have hB : (syllepsisHexRBundle T Z S).hom =
      𝟙 _ ⊗≫ (a₂ ≫ β₄) ◁ (assocUnit Z S T).inv ▷ (β₂ ≫ a₂') ⊗≫ a₂ ◁ ((νB).hom ▷ a₂') ⊗≫ (assocUnit T Z S).inv ⊗≫ 𝟙 _ := by
    simp only [syllepsisHexRBundle, compCounit₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have hS : (syllepsisHexRStrands T Z S).hom =
      𝟙 _ ⊗≫ (cTZ ≫ a₅) ◁ (νs1).hom ▷ (a₅' ≫ cZT) ⊗≫ cTZ ◁ (assocUnit Z T S).inv ▷ cZT ⊗≫ (νs2).hom ⊗≫ 𝟙 _ := by
    simp only [syllepsisHexRStrands, compCounit₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have hSF3 : SF₃ = 𝟙 _ ⊗≫ (assocUnit T S Z).hom ▷ (β₅ ≫ a₅') ⊗≫ a₄ ◁ H3 ⊗≫ 𝟙 _ := by
    simp only [hexSVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hF2 : (Rb).hom = (𝟙 _ ⊗≫ (assocCounit T Z S).inv ▷ β₄ ⊗≫ (a₂' ≫ a₂ ≫ β₄) ◁ (assocUnit Z S T).hom ⊗≫
      a₂' ◁ R2 ▷ a₃' ⊗≫ 𝟙 _ : β₄ ⟶ a₂' ≫ cTZ ≫ a₅ ≫ cTS ≫ a₃') := hexRVar₁_hom_eq_counit_unit T Z S
  have hZ : (𝟙 _ ⊗≫ (νx5).inv ▷ (a₃' ≫ β₂ ≫ a₂') ⊗≫ dST ◁ (assocCounit Z T S).inv ▷ (cTS ≫ a₃' ≫ β₂ ≫ a₂') ⊗≫
      (dST ≫ a₅' ≫ a₅ ≫ cTS) ◁ H2 ⊗≫ (dST ≫ a₅' ≫ a₅) ◁ (νs1).hom ▷ (a₅' ≫ cZT) ⊗≫
      (dST ≫ a₅') ◁ (assocUnit Z T S).inv ▷ cZT ⊗≫ 𝟙 _ : a₃' ≫ β₂ ≫ a₂' ⟶ dST ≫ a₅' ≫ cZT) = H2 := by
    refine Eq.trans ?_ (syllepsis_symmetry_assoc_zigzag_whisker Z S T H2)
    bicategory
  -- the strands after `S_{Z,S|T}`, as one cell
  obtain ⟨Ψ₂, hΨ₂⟩ : ∃ x : (a₅ ≫ cTS ≫ a₃' ≫ β₂ ≫ a₂' ⟶ cZT), x = 𝟙 _ ⊗≫ (a₅ ≫ cTS) ◁ H2 ⊗≫
      a₅ ◁ (νs1).hom ▷ (a₅' ≫ cZT) ⊗≫ (assocUnit Z T S).inv ▷ cZT ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  -- the ν-part in strands form: everything but the last kill `ν_{T,Z} ⊗ S` is one cell `Ψ`
  have hν : (𝟙 _ ⊗≫ a₂ ◁ ((νB).hom ▷ a₂') ⊗≫ (assocUnit T Z S).inv ⊗≫ 𝟙 _ : a₂ ≫ β₄ ≫ β₂ ≫ a₂' ⟶ 𝟙 ((T ⊗ Z) ⊗ S)) =
      (𝟙 _ ⊗≫ (a₂ ≫ β₄) ◁ (assocUnit Z S T).hom ▷ (β₂ ≫ a₂') ⊗≫ R2 ▷ (a₃' ≫ β₂ ≫ a₂') ⊗≫ cTZ ◁ Ψ₂ ⊗≫ 𝟙 _ :
        a₂ ≫ β₄ ≫ β₂ ≫ a₂' ⟶ cTZ ≫ cZT) ≫ (νs2).hom := by
    subst hΨ₂
    trans (𝟙 _ ⊗≫ (a₂ ≫ β₄) ◁ ((assocUnit Z S T).hom ≫ (assocUnit Z S T).inv) ▷ (β₂ ≫ a₂') ⊗≫ a₂ ◁ ((νB).hom ▷ a₂') ⊗≫
        (assocUnit T Z S).inv ⊗≫ 𝟙 _)
    · rw [Iso.hom_inv_id]; bicategory
    trans (𝟙 _ ⊗≫ (a₂ ≫ β₄) ◁ (assocUnit Z S T).hom ▷ (β₂ ≫ a₂') ⊗≫ (syllepsisHexRBundle T Z S).hom ⊗≫ 𝟙 _)
    · rw [hB]; bicategory
    rw [← hk, hS]
    bicategory
  obtain ⟨Ψ, hΨ⟩ : ∃ x : (a₂ ≫ β₄ ≫ β₂ ≫ a₂' ⟶ cTZ ≫ cZT), x = (𝟙 _ ⊗≫ (a₂ ≫ β₄) ◁ (assocUnit Z S T).hom ▷ (β₂ ≫ a₂') ⊗≫
      R2 ▷ (a₃' ≫ β₂ ≫ a₂') ⊗≫ cTZ ◁ Ψ₂ ⊗≫ 𝟙 _ : a₂ ≫ β₄ ≫ β₂ ≫ a₂' ⟶ cTZ ≫ cZT) := ⟨_, rfl⟩
  rw [← hΨ] at hν
  -- the left half of `Ξ⁻¹`, as one cell
  obtain ⟨XA, hXA⟩ : ∃ x : (a₁' ≫ β₁ ≫ a₃' ⟶ a₁' ≫ cST ≫ a₄ ≫ cSZ ≫ a₂' ≫ cTZ ≫ a₅ ≫ cTS ≫ a₃'), x =
      𝟙 _ ⊗≫ (a₁' ≫ β₁) ◁ (νx5).inv ▷ a₃' ⊗≫ a₁' ◁ (Nx).inv ▷ (cTS ≫ a₃') ⊗≫
        (a₁' ≫ cST ≫ β₅) ◁ (assocCounit Z T S).inv ▷ (cTS ≫ a₃') ⊗≫ (a₁' ≫ cST) ◁ SF₃ ▷ (a₅ ≫ cTS ≫ a₃') ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  have ex1 := whisker_exchange (Ra).inv Ψ
  simp only [cyclicShiftXiSyllepsisLCore, threeBlockXiIso, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  -- 1. the chain of `Ξ⁻¹`, the ν-part grouped
  trans (𝟙 _ ⊗≫ XA ▷ (β₂ ≫ a₂') ⊗≫ (a₁' ≫ cST ≫ a₄ ≫ cSZ) ◁ (Rb).inv ▷ (β₂ ≫ a₂') ⊗≫
      (a₁' ≫ cST ≫ a₄ ≫ cSZ) ◁ (assocCounit T Z S).inv ▷ (β₄ ≫ β₂ ≫ a₂') ⊗≫ (Ra).inv ▷ (a₂ ≫ β₄ ≫ β₂ ≫ a₂') ⊗≫
      β₃ ◁ (𝟙 _ ⊗≫ a₂ ◁ ((νB).hom ▷ a₂') ⊗≫ (assocUnit T Z S).inv ⊗≫ 𝟙 _ : a₂ ≫ β₄ ≫ β₂ ≫ a₂' ⟶ 𝟙 ((T ⊗ Z) ⊗ S)) ⊗≫ 𝟙 _)
  · subst hXA; rw [hSF3]; bicategory
  rw [hν]
  -- 2. `R_1(S,T,Z)⁻¹` past the opened ν-part
  trans (𝟙 _ ⊗≫ XA ▷ (β₂ ≫ a₂') ⊗≫ (a₁' ≫ cST ≫ a₄ ≫ cSZ) ◁ (Rb).inv ▷ (β₂ ≫ a₂') ⊗≫
      (a₁' ≫ cST ≫ a₄ ≫ cSZ) ◁ (assocCounit T Z S).inv ▷ (β₄ ≫ β₂ ≫ a₂') ⊗≫
      ((Ra).inv ▷ (a₂ ≫ β₄ ≫ β₂ ≫ a₂') ≫ β₃ ◁ Ψ) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [← ex1]
  -- 3. (x2)⁻¹ of `Ξ⁻¹` against the `R_{T|Z,S}` of the counit form
  trans (𝟙 _ ⊗≫ XA ▷ (β₂ ≫ a₂') ⊗≫
      (a₁' ≫ cST ≫ a₄ ≫ cSZ) ◁ (((Rb).inv ≫ (𝟙 _ ⊗≫ (assocCounit T Z S).inv ▷ β₄ ⊗≫ (a₂' ≫ a₂ ≫ β₄) ◁ (assocUnit Z S T).hom ⊗≫
        a₂' ◁ R2 ▷ a₃' ⊗≫ 𝟙 _ : β₄ ⟶ a₂' ≫ cTZ ≫ a₅ ≫ cTS ≫ a₃')) ▷ (β₂ ≫ a₂')) ⊗≫
      (a₁' ≫ cST ≫ a₄ ≫ cSZ ≫ a₂' ≫ cTZ) ◁ Ψ₂ ⊗≫ (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · subst hΨ; bicategory
  rw [← hF2, Iso.inv_hom_id]
  -- 4. the inserted `a•_{Z,T,S} ⊙ a_{Z,T,S}` moved in front of the first-slot slide
  have ex2 := whisker_exchange (Nx).inv ((assocCounit Z T S).inv ▷ (cTS ≫ a₃' ≫ β₂ ≫ a₂'))
  trans (𝟙 _ ⊗≫ (a₁' ≫ β₁) ◁ (νx5).inv ▷ (a₃' ≫ β₂ ≫ a₂') ⊗≫
      a₁' ◁ ((Nx).inv ▷ (𝟙 _ ≫ cTS ≫ a₃' ≫ β₂ ≫ a₂') ≫
        (cST ≫ β₅) ◁ ((assocCounit Z T S).inv ▷ (cTS ≫ a₃' ≫ β₂ ≫ a₂'))) ⊗≫
      (a₁' ≫ cST) ◁ SF₃ ▷ (a₅ ≫ cTS ≫ a₃' ≫ β₂ ≫ a₂') ⊗≫
      (a₁' ≫ cST ≫ a₄ ≫ cSZ ≫ a₂' ≫ cTZ) ◁ Ψ₂ ⊗≫ (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · subst hXA; bicategory
  rw [← ex2]
  -- 5. the left block (slide, opening) past the strands
  obtain ⟨Λ, hΛ⟩ : ∃ x : (β₁ ≫ dST ≫ a₅' ⟶ cST ≫ a₄ ≫ cSZ ≫ a₂' ≫ cTZ), x =
      𝟙 _ ⊗≫ (Nx).inv ▷ a₅' ⊗≫ cST ◁ SF₃ ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  have ex3 := whisker_exchange Λ Ψ₂
  trans (𝟙 _ ⊗≫ (a₁' ≫ β₁) ◁ (νx5).inv ▷ (a₃' ≫ β₂ ≫ a₂') ⊗≫
      (a₁' ≫ β₁ ≫ dST) ◁ (assocCounit Z T S).inv ▷ (cTS ≫ a₃' ≫ β₂ ≫ a₂') ⊗≫
      a₁' ◁ (Λ ▷ (a₅ ≫ cTS ≫ a₃' ≫ β₂ ≫ a₂') ≫ (cST ≫ a₄ ≫ cSZ ≫ a₂' ≫ cTZ) ◁ Ψ₂) ⊗≫
      (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · subst hΛ; bicategory
  rw [← ex3]
  -- 6. the double zigzag around `S_{Z,S|T}` (symmetry axiom, triangle of `a`)
  trans (𝟙 _ ⊗≫ (a₁' ≫ β₁) ◁ (𝟙 _ ⊗≫ (νx5).inv ▷ (a₃' ≫ β₂ ≫ a₂') ⊗≫
        dST ◁ (assocCounit Z T S).inv ▷ (cTS ≫ a₃' ≫ β₂ ≫ a₂') ⊗≫
        (dST ≫ a₅' ≫ a₅ ≫ cTS) ◁ H2 ⊗≫ (dST ≫ a₅' ≫ a₅) ◁ (νs1).hom ▷ (a₅' ≫ cZT) ⊗≫
        (dST ≫ a₅') ◁ (assocUnit Z T S).inv ▷ cZT ⊗≫ 𝟙 _ : a₃' ≫ β₂ ≫ a₂' ⟶ dST ≫ a₅' ≫ cZT) ⊗≫
      a₁' ◁ Λ ▷ cZT ⊗≫ (Ra).inv ▷ (cTZ ≫ cZT) ⊗≫ β₃ ◁ (νs2).hom ⊗≫ 𝟙 _)
  · subst hΨ₂; bicategory
  rw [hZ]
  subst hΛ
  bicategory

/-- **The three-object core of brick G**: `Θ_L` and the `Ξ`–`ν` composite agree on three free objects. -/
theorem cyclicShiftBraidL_core_eq_xi_syllepsis :
    cyclicShiftBraidLCore S T Z = cyclicShiftXiSyllepsisLCore S T Z :=
  Iso.ext (by rw [cyclicShiftBraidLCore_hom_eq_mid, cyclicShiftXiSyllepsisLCore_hom_eq_mid])

end OpenEq

end BraidedMonoidalBicategory

end Cattrace
