import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.L
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares

/-! # The source block law (SH): the `a` letter

A part module of the generic source block law (SH) `sh_core` (`SlotUnitForms.SrcBlockLaw`): generic data `(z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)`; `E(X) = L•_X ⊙ (S ⊗ U_X) ⊙ a_{z₁,z₂,X}` is the source event at the rest `X`; (SH) compares the two regroupings of `E` from the rest `r` to the rest `r ⊗ (Y ⊗ T)`, via `r ⊗ Y` on the left and directly on the right. Every statement is an equation of 2-cells in `⊗≫` normal form between pinned endpoints. Statements frozen by G4 (split-statements file 939a44df…); the right side of (SH) is the instance `(A, A*, d.coev, A, A*, R)` for `TwoDualizableData.lowerOpen_srcBlock` (G3, a1c63).

`sh_A z₁ z₂ r Y T`: the `a_{z₁,z₂,•}` letter, the axiom `associahedron z₁ z₂ r Y T` in the `a•`-form. Proved by G1's worker A (delivery SH_split_G1_shA.lean, 8af92c25…, 2026-10-26): `sh_pent` stays opaque in the main chain and is unfolded only in `sh_A_pent_gen` over abstract letters (`sh_A_pent` instantiates it with `pentMate₃_demate`, `assocUnitWhisk` and the triangle identities); the first left block is de-mated as one `tensorRightComp₃ ≫ map₂` atom (`sh_A_demate`); the axiom `associahedron` is used verbatim; the mates of `a_{{z₁,z₂,r}}` through `sh_A_boxMate` (`assocInvNat_inv_eq`). Holder's edits: the delivery's `sh_A_map₂_counit_hom` was word for word `sh_map₂_counit_hom` of `SrcBlockLaw.L`, so it is dropped and `L` imported (import, never restate); nothing else changed. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

section ShPentGen

/-! The de-mating of the interface cell, over abstract letters: `sW ⊣ tW` with unit `U` and counit `C`, `a₂ ⊣ a₂i`, `a₃ ⊣ a₃i`,
`a₄ ⊣ a₄i` with counits `E₂ E₃ E₄`, `gg ⊣ gg'` with unit `Wη` and counit `Wε`, the pentagon `π`, the mate `PM`, the de-mating of
`PM` (`hG`) and the three triangle identities (`hL hL' hW`). Instantiated by `sh_A_pent` below (the specific letters are
`assoc`/`assocInv`, which `bicategory` compares more slowly). -/

variable {O₁ O₂ O₃ O₄ O₅ : B} (sW : O₁ ⟶ O₂) (tW : O₂ ⟶ O₁) (a₂ : O₂ ⟶ O₃) (a₂i : O₃ ⟶ O₂) (gg : O₃ ⟶ O₄) (gg' : O₄ ⟶ O₃)
  (a₃ : O₁ ⟶ O₅) (a₃i : O₅ ⟶ O₁) (a₄ : O₅ ⟶ O₄) (a₄i : O₄ ⟶ O₅)
  (U : 𝟙 O₁ ≅ sW ≫ tW) (C : tW ≫ sW ≅ 𝟙 O₂) (E₂ : a₂i ≫ a₂ ≅ 𝟙 O₃) (E₃ : a₃i ≫ a₃ ≅ 𝟙 O₅) (E₄ : a₄i ≫ a₄ ≅ 𝟙 O₄)
  (Wη : 𝟙 O₃ ≅ gg ≫ gg') (Wε : gg' ≫ gg ≅ 𝟙 O₄) (π : sW ≫ a₂ ≫ gg ≅ a₃ ≫ a₄) (PM : gg ≫ a₄i ≫ a₃i ≫ sW ≅ a₂i)

set_option hygiene false in
local notation "πh" => π.hom
set_option hygiene false in
local notation "πi" => π.inv
set_option hygiene false in
local notation "cW" => C.hom
set_option hygiene false in
local notation "uWi" => U.inv
set_option hygiene false in
local notation "ε₂" => E₂.hom
set_option hygiene false in
local notation "ε₃" => E₃.hom
set_option hygiene false in
local notation "ε₄" => E₄.hom
set_option hygiene false in
local notation "PP" => PM.hom
set_option hygiene false in
local notation "PPi" => PM.inv
set_option hygiene false in
local notation "wU" => Wη.hom
set_option hygiene false in
local notation "wUi" => Wη.inv
set_option hygiene false in
local notation "wC" => Wε.hom
set_option hygiene false in
local notation "W₁" => (gg ≫ a₄i ≫ a₃i)
set_option hygiene false in
local notation "cc₂" => (compCounit₂ E₃ E₄).hom

omit [MonoidalBicategory B] in
/-- **The interface cell de-mated, over abstract letters** (see `sh_A_pent`). -/
theorem sh_A_pent_gen
    (hG : PP ▷ a₂ ≫ ε₂ =
      𝟙 ((gg ≫ a₄i ≫ a₃i ≫ sW) ≫ a₂) ⊗≫ ((gg ≫ a₄i ≫ a₃i ≫ sW) ≫ a₂) ◁ wU ⊗≫
        (gg ≫ (a₄i ≫ a₃i)) ◁ (πh ▷ gg') ⊗≫ gg ◁ (cc₂ ▷ gg') ⊗≫ wUi)
    (hL : wUi ▷ gg = (α_ gg gg' gg).hom ≫ gg ◁ wC ≫ (ρ_ gg).hom ≫ (λ_ gg).inv)
    (hL' : wU ▷ gg ≫ (α_ gg gg' gg).hom ≫ gg ◁ wC = (λ_ gg).hom ≫ (ρ_ gg).inv)
    (hW : sW ◁ cW = (α_ sW tW sW).inv ≫ uWi ▷ sW ≫ (λ_ sW).hom ≫ (ρ_ sW).inv)
    {K : B} (k : O₄ ⟶ K) :
    𝟙 (a₂i ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫
      (whiskerRightIso PM.symm tW ≪⊗≫ whiskerLeftIso W₁ U.symm ≪⊗≫ Iso.refl W₁).hom ▷ (a₃ ≫ a₄ ≫ k) ⊗≫
      (gg ≫ a₄i) ◁ (ε₃ ▷ (a₄ ≫ k)) ⊗≫ gg ◁ (ε₄ ▷ k) ⊗≫ 𝟙 (gg ≫ k) =
    𝟙 (a₂i ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫ (a₂i ≫ tW) ◁ (πi ▷ k) ⊗≫ a₂i ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
      ε₂ ▷ (gg ≫ k) ⊗≫ 𝟙 (gg ≫ k) := by
  -- (SP₁): the identity after `pentMate₃⁻¹ ▷ tW` is cancelled
  have SP₁ : 𝟙 ((gg ≫ a₄i ≫ a₃i ≫ sW) ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫
        ((gg ≫ a₄i ≫ a₃i) ◁ uWi) ▷ (a₃ ≫ a₄ ≫ k) ⊗≫
        (gg ≫ a₄i) ◁ (ε₃ ▷ (a₄ ≫ k)) ⊗≫ gg ◁ (ε₄ ▷ k) ⊗≫ 𝟙 (gg ≫ k) =
      𝟙 ((gg ≫ a₄i ≫ a₃i ≫ sW) ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫
        (gg ≫ a₄i ≫ a₃i ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫
        (gg ≫ a₄i ≫ a₃i ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
        (PP ▷ a₂ ≫ ε₂) ▷ (gg ≫ k) ⊗≫ 𝟙 (gg ≫ k) := by
    rw [hG]
    calc _ = 𝟙 _ ⊗≫ ((gg ≫ a₄i ≫ a₃i) ◁ uWi) ▷ (a₃ ≫ a₄ ≫ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
            simp only [compCounit₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
            bicategory
      _ = _ := by
            symm
            calc _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (wU ▷ (gg ≫ k)) ⊗≫ W₁ ◁ ((πh ▷ gg') ▷ (gg ≫ k)) ⊗≫
                  gg ◁ ((cc₂ ▷ gg') ▷ (gg ≫ k)) ⊗≫ (wUi ▷ gg) ▷ k ⊗≫ 𝟙 _ := by
                  bicategory
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (wU ▷ (gg ≫ k)) ⊗≫ W₁ ◁ ((πh ▷ gg') ▷ (gg ≫ k)) ⊗≫
                  gg ◁ ((cc₂ ▷ gg') ▷ (gg ≫ k)) ⊗≫
                  ((α_ gg gg' gg).hom ≫ gg ◁ wC ≫ (ρ_ gg).hom ≫ (λ_ gg).inv) ▷ k ⊗≫ 𝟙 _ := by
                  rw [hL]
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (wU ▷ (gg ≫ k)) ⊗≫ W₁ ◁ ((πh ▷ gg') ▷ (gg ≫ k)) ⊗≫
                  gg ◁ (cc₂ ▷ ((gg' ≫ gg) ≫ k) ≫ 𝟙 _ ◁ (wC ▷ k)) ⊗≫ 𝟙 _ := by
                  bicategory
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (wU ▷ (gg ≫ k)) ⊗≫ W₁ ◁ ((πh ▷ gg') ▷ (gg ≫ k)) ⊗≫
                  gg ◁ (((a₄i ≫ a₃i) ≫ a₃ ≫ a₄) ◁ (wC ▷ k) ≫ cc₂ ▷ (𝟙 _ ≫ k)) ⊗≫ 𝟙 _ := by
                  rw [← whisker_exchange]
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (wU ▷ (gg ≫ k)) ⊗≫
                  W₁ ◁ (πh ▷ ((gg' ≫ gg) ≫ k) ≫ (a₃ ≫ a₄) ◁ (wC ▷ k)) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  bicategory
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (wU ▷ (gg ≫ k)) ⊗≫
                  W₁ ◁ ((sW ≫ a₂ ≫ gg) ◁ (wC ▷ k) ≫ πh ▷ (𝟙 _ ≫ k)) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  rw [← whisker_exchange]
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ ((wU ▷ gg ≫ (α_ gg gg' gg).hom ≫ gg ◁ wC) ▷ k) ⊗≫
                  W₁ ◁ (πh ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  bicategory
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ (W₁ ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  (W₁ ≫ sW ≫ a₂) ◁ (((λ_ gg).hom ≫ (ρ_ gg).inv) ▷ k) ⊗≫
                  W₁ ◁ (πh ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  rw [hL']
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫ W₁ ◁ ((sW ◁ cW) ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  W₁ ◁ (πh ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  bicategory
              _ = 𝟙 _ ⊗≫ (W₁ ≫ sW ≫ tW) ◁ (πi ▷ k) ⊗≫
                  W₁ ◁ (((α_ sW tW sW).inv ≫ uWi ▷ sW ≫ (λ_ sW).hom ≫ (ρ_ sW).inv) ▷ (a₂ ≫ gg ≫ k)) ⊗≫
                  W₁ ◁ (πh ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  rw [hW]
              _ = 𝟙 _ ⊗≫ W₁ ◁ ((sW ≫ tW) ◁ (πi ▷ k) ≫ uWi ▷ ((sW ≫ a₂ ≫ gg) ≫ k)) ⊗≫
                  W₁ ◁ (πh ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  bicategory
              _ = 𝟙 _ ⊗≫ W₁ ◁ (uWi ▷ ((a₃ ≫ a₄) ≫ k) ≫ 𝟙 _ ◁ (πi ▷ k)) ⊗≫
                  W₁ ◁ (πh ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  rw [whisker_exchange]
              _ = 𝟙 _ ⊗≫ W₁ ◁ (uWi ▷ ((a₃ ≫ a₄) ≫ k)) ⊗≫ W₁ ◁ ((πi ≫ πh) ▷ k) ⊗≫ gg ◁ (cc₂ ▷ k) ⊗≫ 𝟙 _ := by
                  bicategory
              _ = _ := by
                  rw [Iso.inv_hom_id, id_whiskerRight]
                  bicategory
  -- the assembly: `sh_pent = pentMate₃⁻¹ ▷ tW ⊗≫ _ ◁ assocUnitWhisk⁻¹`; (SP₁); then `pentMate₃⁻¹` moves past the
  -- `π⁻¹` and `cW` letters and cancels `pentMate₃`.
  calc _ = 𝟙 _ ⊗≫ (PPi ▷ tW) ▷ (a₃ ≫ a₄ ≫ k) ⊗≫
          (𝟙 ((gg ≫ a₄i ≫ a₃i ≫ sW) ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫
            ((gg ≫ a₄i ≫ a₃i) ◁ uWi) ▷ (a₃ ≫ a₄ ≫ k) ⊗≫
            (gg ≫ a₄i) ◁ (ε₃ ▷ (a₄ ≫ k)) ⊗≫ gg ◁ (ε₄ ▷ k) ⊗≫ 𝟙 (gg ≫ k)) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          Iso.symm_hom, Iso.refl_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (PPi ▷ (tW ≫ (a₃ ≫ a₄) ≫ k) ≫ (gg ≫ a₄i ≫ a₃i ≫ sW) ◁ (tW ◁ (πi ▷ k))) ⊗≫
          (gg ≫ a₄i ≫ a₃i ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫ (PP ▷ a₂ ≫ ε₂) ▷ (gg ≫ k) ⊗≫ 𝟙 _ := by
        rw [SP₁]
        bicategory
    _ = 𝟙 _ ⊗≫ (a₂i ◁ (tW ◁ (πi ▷ k)) ≫ PPi ▷ (tW ≫ (sW ≫ a₂ ≫ gg) ≫ k)) ⊗≫
          (gg ≫ a₄i ≫ a₃i ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫ (PP ▷ a₂ ≫ ε₂) ▷ (gg ≫ k) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a₂i ≫ tW) ◁ (πi ▷ k) ⊗≫
          (PPi ▷ ((tW ≫ sW) ≫ a₂ ≫ gg ≫ k) ≫ (gg ≫ a₄i ≫ a₃i ≫ sW) ◁ (cW ▷ (a₂ ≫ gg ≫ k))) ⊗≫
          (PP ▷ a₂ ≫ ε₂) ▷ (gg ≫ k) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (a₂i ≫ tW) ◁ (πi ▷ k) ⊗≫
          (a₂i ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ≫ PPi ▷ (𝟙 _ ≫ a₂ ≫ gg ≫ k)) ⊗≫
          (PP ▷ a₂ ≫ ε₂) ▷ (gg ≫ k) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a₂i ≫ tW) ◁ (πi ▷ k) ⊗≫ a₂i ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫ (PPi ≫ PP) ▷ (a₂ ≫ gg ≫ k) ⊗≫
          ε₂ ▷ (gg ≫ k) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory

end ShPentGen

section ShPent

variable (X Y Z W : B)

set_option hygiene false in
local notation "a₂" => assoc X (Y ⊗ Z) W
set_option hygiene false in
local notation "a₂i" => assocInv X (Y ⊗ Z) W
set_option hygiene false in
local notation "a₃" => assoc (X ⊗ Y) Z W
set_option hygiene false in
local notation "a₃i" => assocInv (X ⊗ Y) Z W
set_option hygiene false in
local notation "a₄" => assoc X Y (Z ⊗ W)
set_option hygiene false in
local notation "a₄i" => assocInv X Y (Z ⊗ W)
set_option hygiene false in
local notation "gg" => (𝟙 X ⊗ₘ assoc Y Z W)
set_option hygiene false in
local notation "gg'" => (𝟙 X ⊗ₘ assocInv Y Z W)
set_option hygiene false in
local notation "sW" => (assoc X Y Z ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "tW" => (assocInv X Y Z ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "πh" => (pentagonator X Y Z W).hom
set_option hygiene false in
local notation "πi" => (pentagonator X Y Z W).inv
set_option hygiene false in
local notation "cW" => (whiskerRightEquivCounit (assocCounit X Y Z) W).hom
set_option hygiene false in
local notation "uW" => (assocUnitWhisk X Y Z W).hom
set_option hygiene false in
local notation "uWi" => (assocUnitWhisk X Y Z W).inv
set_option hygiene false in
local notation "ε₂" => (assocCounit X (Y ⊗ Z) W).hom
set_option hygiene false in
local notation "ε₃" => (assocCounit (X ⊗ Y) Z W).hom
set_option hygiene false in
local notation "ε₄" => (assocCounit X Y (Z ⊗ W)).hom
set_option hygiene false in
local notation "PP" => (pentMate₃ X Y Z W).hom
set_option hygiene false in
local notation "PPi" => (pentMate₃ X Y Z W).inv
set_option hygiene false in
local notation "wU" => (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom
set_option hygiene false in
local notation "wUi" => (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv
set_option hygiene false in
local notation "wC" => (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom
set_option hygiene false in
local notation "W₁" => ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)
set_option hygiene false in
local notation "cc₂" => (compCounit₂ (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W))).hom

/-- The left triangle of the whiskered pair `a_{X,Y,Z} ⊗ U_W ⊣ a•_{X,Y,Z} ⊗ U_W` (unit `assocUnitWhisk`), solved for `sW ◁ cW`. -/
theorem sh_A_triW : sW ◁ cW = (α_ sW tW sW).inv ≫ uWi ▷ sW ≫ (λ_ sW).hom ≫ (ρ_ sW).inv := by
  have tri : uW ▷ sW ≫ (α_ sW tW sW).hom ≫ sW ◁ cW = (λ_ sW).hom ≫ (ρ_ sW).inv :=
    whiskerRightEquiv_left_triangle (assocUnit X Y Z) (assocCounit X Y Z)
      ((assocEquiv B).app (X, Y, Z)).adj.left_triangle_explicit W
  rw [← tri]
  simp

/-- The left triangle of `U_X ⊗ a_{Y,Z,W} ⊣ U_X ⊗ a•_{Y,Z,W}`, solved for `wUi ▷ gg`. -/
theorem sh_A_triL : wUi ▷ gg = (α_ gg gg' gg).hom ≫ gg ◁ wC ≫ (ρ_ gg).hom ≫ (λ_ gg).inv := by
  have tri := whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W)
    ((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit
  rw [← cancel_epi (wU ▷ gg), hom_inv_whiskerRight, reassoc_of% tri]
  simp

theorem sh_A_triL' : wU ▷ gg ≫ (α_ gg gg' gg).hom ≫ gg ◁ wC = (λ_ gg).hom ≫ (ρ_ gg).inv :=
  whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W)
    ((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit

/-- **The interface cell de-mated**: `sh_pent` followed by the counits of its two target letters is `π⁻¹` followed by the
counits of its two source letters (the whiskered counit `cW` and `ε₂`). -/
theorem sh_A_pent {K : B} (k : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ K) :
    𝟙 (a₂i ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫ (sh_pent X Y Z W).hom ▷ (a₃ ≫ a₄ ≫ k) ⊗≫
      (gg ≫ a₄i) ◁ (ε₃ ▷ (a₄ ≫ k)) ⊗≫ gg ◁ (ε₄ ▷ k) ⊗≫ 𝟙 (gg ≫ k) =
    𝟙 (a₂i ≫ tW ≫ a₃ ≫ a₄ ≫ k) ⊗≫ (a₂i ≫ tW) ◁ (πi ▷ k) ⊗≫ a₂i ◁ (cW ▷ (a₂ ≫ gg ≫ k)) ⊗≫
      ε₂ ▷ (gg ≫ k) ⊗≫ 𝟙 (gg ≫ k) :=
  sh_A_pent_gen sW tW a₂ a₂i gg gg' a₃ a₃i a₄ a₄i (assocUnitWhisk X Y Z W) (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (assocCounit X (Y ⊗ Z) W) (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W)) (whiskerLeftEquivUnit X (assocUnit Y Z W))
    (whiskerLeftEquivCounit X (assocCounit Y Z W)) (pentagonator X Y Z W) (pentMate₃ X Y Z W) (pentMate₃_demate X Y Z W)
    (sh_A_triL X Y Z W) (sh_A_triL' X Y Z W) (sh_A_triW X Y Z W) k

end ShPent

/-- `map₂ (λ ×ₘ 𝟙)` through the tensorator (`tensorRightComp_inv_unit` inverted). -/
theorem sh_A_map₂_leftUnitor_hom {Y' Z : B} (f : Y' ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp (𝟙 Y') f W).inv ≫ ((tensorFun B).mapId (Y', W)).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (λ_ (f ⊗ₘ 𝟙 W)).hom := by
  have h := tensorRightComp_inv_unit f W
  rw [← cancel_mono ((tensorFun B).map₂Iso (Iso.prod (λ_ f) (Iso.refl (𝟙 W)))).inv]
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [← BraidedMonoidalBicategory.map₂_prod_id_comp, Iso.hom_inv_id, ← prod_id, PrelaxFunctor.map₂_id]
  have h' := congrArg (· ≫ (tensorRightComp (𝟙 Y') f W).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [h']
  simp

/-- **(D) over abstract letters**: `tensorRightComp₃ s' u (v₁ ≫ v₂) T` followed by the atom `map₂ ((s' ◁ p ≫ α⁻¹ ≫ ε ▷ w ≫ λ) ×ₘ 𝟙)`
is the split of `(v₁ ≫ v₂) ⊗ U_T`, `tensorRightIso₃₂ p T` and the whiskered counit of `ε` (see `sh_A_demate`). -/
theorem sh_A_demate_gen {X₀ X₁ X₂ X₂' X₃ : B} (s' : X₁ ⟶ X₀) (s : X₀ ⟶ X₁) (ε : s' ≫ s ≅ 𝟙 X₁)
    (u : X₀ ⟶ X₂) (v₁ : X₂ ⟶ X₂') (v₂ : X₂' ⟶ X₃) (w : X₁ ⟶ X₃) (p : u ≫ v₁ ≫ v₂ ⟶ s ≫ w) (T : B) :
    (tensorRightComp₃ s' u (v₁ ≫ v₂) T).hom ≫
        (tensorFun B).map₂ ((s' ◁ p ≫ (α_ _ _ _).inv ≫ ε.hom ▷ w ≫ (λ_ _).hom) ×ₘ 𝟙 (𝟙 T)) =
      (s' ⊗ₘ 𝟙 T) ◁ ((u ⊗ₘ 𝟙 T) ◁ (tensorRightComp v₁ v₂ T).inv) ≫
        (s' ⊗ₘ 𝟙 T) ◁ (((u ⊗ₘ 𝟙 T) ◁ (tensorRightComp v₁ v₂ T).hom ≫ (tensorRightComp u (v₁ ≫ v₂) T).hom) ≫
          (tensorFun B).map₂ (p ×ₘ 𝟙 (𝟙 T)) ≫ (tensorRightComp s w T).inv) ≫
        (α_ (s' ⊗ₘ 𝟙 T) (s ⊗ₘ 𝟙 T) (w ⊗ₘ 𝟙 T)).inv ≫ (whiskerRightEquivCounit ε T).hom ▷ (w ⊗ₘ 𝟙 T) ≫ (λ_ _).hom := by
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  rw [BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_comp,
    BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft,
    BraidedMonoidalBicategory.map₂_prod_id_associator_inv, BraidedMonoidalBicategory.map₂_prod_id_whiskerRight,
    sh_map₂_counit_hom, sh_A_map₂_leftUnitor_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc]
  conv_rhs => rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id,
    Category.id_comp]

/-- **(M4) The box letter `a•_{(f,U,U)}` closed by the counit is the `a`-letter `a_{(f,U,U)}` closed by the counit at the
source** (`assocInvNat_inv_eq`, the left triangle at the target, two interchanges). -/
theorem sh_A_boxMate {X X' : B} (f : X ⟶ X') (Y T : B) {K : B} (k : X' ⊗ (Y ⊗ T) ⟶ K) :
    𝟙 (assocInv X Y T ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc X' Y T ≫ k) ⊗≫
      (assocInvNat f (𝟙 Y) (𝟙 T)).inv ▷ (assoc X' Y T ≫ k) ⊗≫
      (tensorIdRight f Y T).hom ▷ (assocInv X' Y T ≫ assoc X' Y T ≫ k) ⊗≫
      (f ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((assocCounit X' Y T).hom ▷ k) ⊗≫ 𝟙 ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ k) =
    𝟙 (assocInv X Y T ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc X' Y T ≫ k) ⊗≫
      assocInv X Y T ◁ (((assocNat f (𝟙 Y) (𝟙 T)).hom ≫ assoc X Y T ◁ (tensorIdRight f Y T).hom) ▷ k) ⊗≫
      (assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ k) ⊗≫ 𝟙 ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ k) := by
  have tri : (assocUnit X' Y T).hom ▷ assoc X' Y T ≫ (α_ _ _ _).hom ≫ assoc X' Y T ◁ (assocCounit X' Y T).hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (X', Y, T)).adj.left_triangle_explicit
  rw [assocInvNat_inv_eq]
  calc _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit X' Y T).hom ▷ (assoc X' Y T ≫ k))) ⊗≫
        assocInv X Y T ◁ ((assocNat f (𝟙 Y) (𝟙 T)).hom ▷ (assocInv X' Y T ≫ assoc X' Y T ≫ k)) ⊗≫
        ((assocCounit X Y T).hom ▷ ((f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ≫ assocInv X' Y T ≫ assoc X' Y T ≫ k) ≫
          𝟙 _ ◁ ((tensorIdRight f Y T).hom ▷ (assocInv X' Y T ≫ assoc X' Y T ≫ k))) ⊗≫
        (f ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((assocCounit X' Y T).hom ▷ k) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit X' Y T).hom ▷ (assoc X' Y T ≫ k))) ⊗≫
        assocInv X Y T ◁ ((assocNat f (𝟙 Y) (𝟙 T)).hom ▷ (assocInv X' Y T ≫ assoc X' Y T ≫ k)) ⊗≫
        ((assocInv X Y T ≫ assoc X Y T) ◁ ((tensorIdRight f Y T).hom ▷ (assocInv X' Y T ≫ assoc X' Y T ≫ k)) ≫
          (assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assocInv X' Y T ≫ assoc X' Y T ≫ k)) ⊗≫
        (f ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((assocCounit X' Y T).hom ▷ k) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit X' Y T).hom ▷ (assoc X' Y T ≫ k))) ⊗≫
        assocInv X Y T ◁
          (((assocNat f (𝟙 Y) (𝟙 T)).hom ≫ assoc X Y T ◁ (tensorIdRight f Y T).hom) ▷
            ((assocInv X' Y T ≫ assoc X' Y T) ≫ k)) ⊗≫
        ((assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv X' Y T ≫ assoc X' Y T) ≫ k) ≫
          𝟙 _ ◁ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((assocCounit X' Y T).hom ▷ k))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit X' Y T).hom ▷ (assoc X' Y T ≫ k))) ⊗≫
        assocInv X Y T ◁
          (((assocNat f (𝟙 Y) (𝟙 T)).hom ≫ assoc X Y T ◁ (tensorIdRight f Y T).hom) ▷
            ((assocInv X' Y T ≫ assoc X' Y T) ≫ k)) ⊗≫
        ((assocInv X Y T ≫ assoc X Y T) ◁ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ◁ ((assocCounit X' Y T).hom ▷ k)) ≫
          (assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ 𝟙 _ ≫ k)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit X' Y T).hom ▷ (assoc X' Y T ≫ k))) ⊗≫
        assocInv X Y T ◁
          (((assocNat f (𝟙 Y) (𝟙 T)).hom ≫ assoc X Y T ◁ (tensorIdRight f Y T).hom) ▷
              ((assocInv X' Y T ≫ assoc X' Y T) ≫ k) ≫
            (assoc X Y T ≫ (f ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((assocCounit X' Y T).hom ▷ k)) ⊗≫
        (assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ k) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit X' Y T).hom ▷ (assoc X' Y T ≫ k))) ⊗≫
        assocInv X Y T ◁
          ((((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc X' Y T) ◁ ((assocCounit X' Y T).hom ▷ k) ≫
            ((assocNat f (𝟙 Y) (𝟙 T)).hom ≫ assoc X Y T ◁ (tensorIdRight f Y T).hom) ▷ (𝟙 _ ≫ k)) ⊗≫
        (assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ k) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assocInv X Y T ◁ (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁
          (((assocUnit X' Y T).hom ▷ assoc X' Y T ≫ (α_ _ _ _).hom ≫ assoc X' Y T ◁ (assocCounit X' Y T).hom) ▷ k)) ⊗≫
        assocInv X Y T ◁ (((assocNat f (𝟙 Y) (𝟙 T)).hom ≫ assoc X Y T ◁ (tensorIdRight f Y T).hom) ▷ k) ⊗≫
        (assocCounit X Y T).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ T)) ≫ k) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri]
        bicategory

section Letters

variable (z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)

set_option hygiene false in
local notation "I" => unitObj B
set_option hygiene false in
local notation "zz" => (z₁ ⊗ z₂)
set_option hygiene false in
local notation "ai" => assocInv r Y T
set_option hygiene false in
local notation "aa" => assoc r Y T
set_option hygiene false in
local notation "Lr" => lunitInv r
set_option hygiene false in
local notation "Sr" => (S ⊗ₘ 𝟙 r)
set_option hygiene false in
local notation "a1" => assoc z₁ z₂ r
set_option hygiene false in
local notation "ΦY" => srcNest z₁ z₂ r Y
set_option hygiene false in
local notation "ΦYT" => srcNest z₁ z₂ r (Y ⊗ T)
set_option hygiene false in
local notation "Ψ" => (assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc r Y T)))
set_option hygiene false in
local notation "Pl" => ((Lr ≫ Sr) ≫ a1)
set_option hygiene false in
local notation "E1" => (lunitInv (r ⊗ Y) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y)) ≫ assoc z₁ z₂ (r ⊗ Y))
set_option hygiene false in
local notation "E3" => (lunitInv (r ⊗ (Y ⊗ T)) ≫ (S ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ assoc z₁ z₂ (r ⊗ (Y ⊗ T)))
set_option hygiene false in
local notation "brkY" => ((tensorFun B).map₂Iso (Iso.prod (α_ Lr Sr a1).symm (Iso.refl (𝟙 Y))))
set_option hygiene false in
local notation "brkYT" => ((tensorFun B).map₂Iso (Iso.prod (α_ Lr Sr a1).symm (Iso.refl (𝟙 (Y ⊗ T)))))

set_option hygiene false in
local notation "aZ" => assocInv zz (r ⊗ Y) T
set_option hygiene false in
local notation "aZh" => assoc zz (r ⊗ Y) T
set_option hygiene false in
local notation "tT" => (assocInv zz r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "sT" => (assoc zz r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a1Y" => assoc z₁ z₂ (r ⊗ Y)
set_option hygiene false in
local notation "cT" => (whiskerRightEquivCounit (assocCounit zz r Y) T).hom
set_option hygiene false in
local notation "π₁" => (pentagonator z₁ z₂ r Y).hom

/-- **(D) The first pentagon block of (sh_A)'s left side distributed over `− ⊗ U_T`**: the three-fold tensorator and the atom
`map₂ ((a• ◁ π ≫ α⁻¹ ≫ ε ▷ a1Y ≫ λ) ×ₘ 𝟙)` are the split of `Φ_Y ⊗ U_T`, `tensorRightIso₃₂ π T` and the whiskered counit `cT`. -/
theorem sh_A_demate :
    (tensorRightComp₃ (assocInv zz r Y) (a1 ⊗ₘ 𝟙 Y) ΦY T).hom ≫
        (tensorFun B).map₂ ((assocInv zz r Y ◁ π₁ ≫ (α_ _ _ _).inv ≫ (assocCounit zz r Y).hom ▷ a1Y ≫ (λ_ _).hom) ×ₘ
          𝟙 (𝟙 T)) =
      tT ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ≫
        tT ◁ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).hom ≫
            (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ≫
          (tensorFun B).map₂ ((pentagonator z₁ z₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ≫
          (tensorRightComp (assoc zz r Y) a1Y T).inv) ≫
        (α_ tT sT (a1Y ⊗ₘ 𝟙 T)).inv ≫ cT ▷ (a1Y ⊗ₘ 𝟙 T) ≫ (λ_ _).hom :=
  sh_A_demate_gen (assocInv zz r Y) (assoc zz r Y) (assocCounit zz r Y) (a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y)
    (𝟙 z₁ ⊗ₘ assoc z₂ r Y) a1Y π₁ T


set_option hygiene false in
local notation "gT" => (𝟙 zz ⊗ₘ aa)
set_option hygiene false in
local notation "bZ" => assocInv zz r (Y ⊗ T)
set_option hygiene false in
local notation "bZh" => assoc zz r (Y ⊗ T)
set_option hygiene false in
local notation "cZ" => assocInv (zz ⊗ r) Y T
set_option hygiene false in
local notation "cZh" => assoc (zz ⊗ r) Y T
set_option hygiene false in
local notation "a₃'" => assoc z₁ z₂ (r ⊗ (Y ⊗ T))
set_option hygiene false in
local notation "a₃''" => assoc z₁ z₂ ((r ⊗ Y) ⊗ T)
set_option hygiene false in
local notation "aM" => assoc (z₁ ⊗ (z₂ ⊗ r)) Y T
set_option hygiene false in
local notation "aMi" => assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T
set_option hygiene false in
local notation "π₂" => (pentagonator z₁ z₂ (r ⊗ Y) T).hom
set_option hygiene false in
local notation "π₃" => (pentagonator z₁ z₂ r (Y ⊗ T)).hom
set_option hygiene false in
local notation "π₀h" => (pentagonator zz r Y T).hom
set_option hygiene false in
local notation "π₀i" => (pentagonator zz r Y T).inv
set_option hygiene false in
local notation "εZ" => (assocCounit zz (r ⊗ Y) T).hom
set_option hygiene false in
local notation "εC" => (assocCounit (zz ⊗ r) Y T).hom
set_option hygiene false in
local notation "ε₃" => (assocCounit zz r (Y ⊗ T)).hom
set_option hygiene false in
local notation "εM" => (assocCounit (z₁ ⊗ (z₂ ⊗ r)) Y T).hom
set_option hygiene false in
local notation "A₁" => (assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom
set_option hygiene false in
local notation "A₄" => (assocNat a1 (𝟙 Y) (𝟙 T)).hom
set_option hygiene false in
local notation "ιa" => (tensorIdRight a1 Y T).hom
set_option hygiene false in
local notation "Nz" => (assocNat (𝟙 z₁) (𝟙 z₂) aa).inv
set_option hygiene false in
local notation "ιz" => (tensorIdLeft z₁ z₂ aa).hom
set_option hygiene false in
local notation "tRCi" => (tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv
set_option hygiene false in
local notation "C₃" => (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))
set_option hygiene false in
local notation "tRI" => ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).hom ≫
    (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ≫
  (tensorFun B).map₂ ((pentagonator z₁ z₂ r Y).hom ×ₘ 𝟙 (𝟙 T)) ≫ (tensorRightComp (assoc zz r Y) a1Y T).inv)
set_option hygiene false in
local notation "tLI" => ((tensorLeftComp₃ z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom ≫
  (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom) ≫
  (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)

/-- **(sh_A) The `a_{z₁,z₂,•}` letter: the associahedron on `(z₁, z₂, r, Y, T)` in the `a•`-form** (G4 worker). Left: `sh_pent zz r Y T`
backwards, the pentagon at `(z₁, z₂, r, Y)` with its counit under `− ⊗ U_T` (`srcRegroup`'s last letters at the rest `Y`), the pentagon at
`(z₁, z₂, r⊗Y, T)` with its counit (the rest `T`), then `a_{z₁,z₂,(r⊗Y)⊗T}` past `U ⊗ (U ⊗ a_{r,Y,T})` (`assocNat U U a` backwards,
`tensorIdLeft`; `srcBottomPast`'s last letters). Right: the nest coherence `ν` (the body of `nestAssoc z₁ z₂ r Y T`: the tensorator,
`assocNat U_{z₁} a_{z₂,r,Y} U_T`, `U_{z₁} ⊗ π_{z₂,r,Y,T}` through `tensorLeftComp₃`/`tensorLeftComp`, `π_{z₁,z₂⊗r,Y,T}`), the letter
`a_{z₁,z₂,r} ⊗ U_Y ⊗ U_T` past `a_{M,Y,T}` (`assocInvNat a1 U_Y U_T` backwards, `tensorIdRight a1 Y T`, the counit of `a_{M,Y,T}`), the pentagon
at `(z₁, z₂, r, Y⊗T)` with its counit (the rest `Y ⊗ T`). Route: the axiom `associahedron z₁ z₂ r Y T` (Basic; its two sides are these five
pentagonators and two `a`-naturalities with `tensorLeftIso₃₂`, `tensorRightIso₃₂`, `tensorIdLeft`, `tensorIdRight`), each `a•` letter and each
counit mated away (`assocInvNat_inv_eq`, the triangle identities, `pentMate₃_demate` for `sh_pent`). -/
theorem sh_A :
    𝟙 (assocInv zz (r ⊗ Y) T ≫ (assocInv zz r Y ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫
      assocInv zz (r ⊗ Y) T ◁ ((tensorRightComp₃ (assocInv zz r Y) (a1 ⊗ₘ 𝟙 Y) ΦY T).hom ▷ Ψ) ⊗≫
      assocInv zz (r ⊗ Y) T ◁
        ((tensorFun B).map₂ ((assocInv zz r Y ◁ (pentagonator z₁ z₂ r Y).hom ≫ (α_ _ _ _).inv ≫
            (assocCounit zz r Y).hom ▷ assoc z₁ z₂ (r ⊗ Y) ≫ (λ_ _).hom) ×ₘ 𝟙 (𝟙 T)) ▷ Ψ) ⊗≫
      (assocInv zz (r ⊗ Y) T ◁ (pentagonator z₁ z₂ (r ⊗ Y) T).hom ≫ (α_ _ _ _).inv ≫
          (assocCounit zz (r ⊗ Y) T).hom ▷ assoc z₁ z₂ ((r ⊗ Y) ⊗ T) ≫ (λ_ _).hom) ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa)) ⊗≫
      (assocNat (𝟙 z₁) (𝟙 z₂) aa).inv ⊗≫
      (tensorIdLeft z₁ z₂ aa).hom ▷ assoc z₁ z₂ (r ⊗ (Y ⊗ T)) ⊗≫
      𝟙 ((𝟙 zz ⊗ₘ aa) ≫ assoc z₁ z₂ (r ⊗ (Y ⊗ T))) =
    𝟙 (assocInv zz (r ⊗ Y) T ≫ (assocInv zz r Y ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫
      (sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁
        ((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv ▷ Ψ) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁
        ((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫
          assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁
        ((tensorLeftComp₃ z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom) ≫
          (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁
        ((pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T)) ◁
        ((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ▷ (assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ ΦYT)) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T)) ◁
        ((tensorIdRight a1 Y T).hom ▷ (assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ ΦYT)) ⊗≫
      ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((assocCounit (z₁ ⊗ (z₂ ⊗ r)) Y T).hom ▷ ΦYT) ⊗≫
      (𝟙 zz ⊗ₘ aa) ◁ (assocInv zz r (Y ⊗ T) ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom ≫ (α_ _ _ _).inv ≫
        (assocCounit zz r (Y ⊗ T)).hom ▷ assoc z₁ z₂ (r ⊗ (Y ⊗ T)) ≫ (λ_ _).hom) ⊗≫
      𝟙 ((𝟙 zz ⊗ₘ aa) ≫ assoc z₁ z₂ (r ⊗ (Y ⊗ T))) := by
  have AX := associahedron z₁ z₂ r Y T
  simp only [tensorLeftIso₃₂, tensorRightIso₃₂, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at AX
  have hD := sh_A_demate z₁ z₂ r Y T
  have hP := sh_A_pent zz r Y T a₃'
  have hM := sh_A_boxMate a1 Y T ΦYT
  calc _ = 𝟙 _ ⊗≫ aZ ◁ (((tensorRightComp₃ (assocInv zz r Y) (a1 ⊗ₘ 𝟙 Y) ΦY T).hom ≫
            (tensorFun B).map₂ ((assocInv zz r Y ◁ π₁ ≫ (α_ _ _ _).inv ≫ (assocCounit zz r Y).hom ▷ a1Y ≫
              (λ_ _).hom) ×ₘ 𝟙 (𝟙 T))) ▷ Ψ) ⊗≫
          (aZ ◁ π₂ ≫ (α_ _ _ _).inv ≫ εZ ▷ a₃'' ≫ (λ_ _).hom) ▷ C₃ ⊗≫ Nz ⊗≫ ιz ▷ a₃' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫ (aZ ≫ tT) ◁ (tRI ▷ Ψ) ⊗≫
          aZ ◁ (cT ▷ ((a1Y ⊗ₘ 𝟙 T) ≫ Ψ)) ⊗≫ aZ ◁ (π₂ ▷ C₃) ⊗≫
          (εZ ▷ (a₃'' ≫ C₃) ≫ 𝟙 _ ◁ (Nz ≫ ιz ▷ a₃')) ⊗≫ 𝟙 _ := by
        rw [hD]
        bicategory
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫ (aZ ≫ tT) ◁ (tRI ▷ Ψ) ⊗≫
          aZ ◁ (cT ▷ ((a1Y ⊗ₘ 𝟙 T) ≫ Ψ)) ⊗≫ aZ ◁ (π₂ ▷ C₃) ⊗≫
          ((aZ ≫ aZh) ◁ (Nz ≫ ιz ▷ a₃') ≫ εZ ▷ (gT ≫ a₃')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫ (aZ ≫ tT) ◁ (tRI ▷ Ψ) ⊗≫
          aZ ◁ (cT ▷ ((a1Y ⊗ₘ 𝟙 T) ≫ Ψ) ≫
            𝟙 _ ◁ (𝟙 ((a1Y ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ π₂ ▷ C₃ ⊗≫ aZh ◁ (Nz ≫ ιz ▷ a₃') ⊗≫ 𝟙 (aZh ≫ gT ≫ a₃'))) ⊗≫
          εZ ▷ (gT ≫ a₃') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫ (aZ ≫ tT) ◁ (tRI ▷ Ψ) ⊗≫
          aZ ◁ ((tT ≫ sT) ◁ (𝟙 ((a1Y ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ π₂ ▷ C₃ ⊗≫ aZh ◁ (Nz ≫ ιz ▷ a₃') ⊗≫ 𝟙 (aZh ≫ gT ≫ a₃')) ≫
            cT ▷ (aZh ≫ gT ≫ a₃')) ⊗≫
          εZ ▷ (gT ≫ a₃') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫ (aZ ≫ tT) ◁ (tRI ▷ Ψ) ⊗≫
          (aZ ≫ tT ≫ sT) ◁ (π₂ ▷ C₃) ⊗≫ (aZ ≫ tT ≫ sT ≫ aZh) ◁ (Nz ≫ ιz ▷ a₃') ⊗≫
          (aZ ≫ tT) ◁ ((π₀h ≫ π₀i) ▷ a₃') ⊗≫ aZ ◁ (cT ▷ (aZh ≫ gT ≫ a₃')) ⊗≫ εZ ▷ (gT ≫ a₃') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫
          (aZ ≫ tT) ◁ (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ≫
                assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              tRI ▷ (assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              (assoc zz r Y ⊗ₘ 𝟙 T) ◁ (pentagonator z₁ z₂ (r ⊗ Y) T).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa)) ⊗≫
              (assoc zz r Y ⊗ₘ 𝟙 T) ◁ assoc zz (r ⊗ Y) T ◁
                ((assocNat (𝟙 z₁) (𝟙 z₂) aa).inv ≫ (tensorIdLeft z₁ z₂ aa).hom ▷ assoc z₁ z₂ (r ⊗ (Y ⊗ T))) ⊗≫
              (pentagonator zz r Y T).hom ▷ assoc z₁ z₂ (r ⊗ (Y ⊗ T)) ⊗≫
              𝟙 (assoc (zz ⊗ r) Y T ≫ assoc zz r (Y ⊗ T) ≫ assoc z₁ z₂ (r ⊗ (Y ⊗ T)))) ⊗≫
          (𝟙 (aZ ≫ tT ≫ cZh ≫ bZh ≫ a₃') ⊗≫ (aZ ≫ tT) ◁ (π₀i ▷ a₃') ⊗≫ aZ ◁ (cT ▷ (aZh ≫ gT ≫ a₃')) ⊗≫
            εZ ▷ (gT ≫ a₃') ⊗≫ 𝟙 (gT ≫ a₃')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫
          (aZ ≫ tT) ◁ (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ≫
                assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁
                (assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T ◁ tLI ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)) ⊗≫
              ((assocNat a1 (𝟙 Y) (𝟙 T)).hom ≫ assoc (zz ⊗ r) Y T ◁ (tensorIdRight a1 Y T).hom) ▷
                (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
              assoc (zz ⊗ r) Y T ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom) ⊗≫
          (𝟙 (aZ ≫ tT ≫ cZh ≫ bZh ≫ a₃') ⊗≫ (aZ ≫ tT) ◁ (π₀i ▷ a₃') ⊗≫ aZ ◁ (cT ▷ (aZh ≫ gT ≫ a₃')) ⊗≫
            εZ ▷ (gT ≫ a₃') ⊗≫ 𝟙 (gT ≫ a₃')) ⊗≫ 𝟙 _ := by
        rw [AX]
    _ = 𝟙 _ ⊗≫ (aZ ≫ tT) ◁ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ)) ⊗≫
          (aZ ≫ tT) ◁ (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ≫
                assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁
                (assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T ◁ tLI ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)) ⊗≫
              ((assocNat a1 (𝟙 Y) (𝟙 T)).hom ≫ assoc (zz ⊗ r) Y T ◁ (tensorIdRight a1 Y T).hom) ▷
                (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
              assoc (zz ⊗ r) Y T ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom) ⊗≫
          (𝟙 (aZ ≫ tT ≫ cZh ≫ bZh ≫ a₃') ⊗≫ (sh_pent zz r Y T).hom ▷ (cZh ≫ bZh ≫ a₃') ⊗≫
            (gT ≫ bZ) ◁ (εC ▷ (bZh ≫ a₃')) ⊗≫ gT ◁ (ε₃ ▷ a₃') ⊗≫ 𝟙 (gT ≫ a₃')) ⊗≫ 𝟙 _ := by
        rw [← hP]
    _ = 𝟙 _ ⊗≫ ((aZ ≫ tT) ◁ (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ) ⊗≫
            (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ≫
                assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁
                (assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T ◁ tLI ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)) ⊗≫
              ((assocNat a1 (𝟙 Y) (𝟙 T)).hom ≫ assoc (zz ⊗ r) Y T ◁ (tensorIdRight a1 Y T).hom) ▷
                (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
              assoc (zz ⊗ r) Y T ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom) ⊗≫ 𝟙 (cZh ≫ bZh ≫ a₃')) ≫
            (sh_pent zz r Y T).hom ▷ (cZh ≫ bZh ≫ a₃')) ⊗≫
          (gT ≫ bZ) ◁ (εC ▷ (bZh ≫ a₃')) ⊗≫ gT ◁ (ε₃ ▷ a₃') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ≫
            (gT ≫ bZ ≫ cZ) ◁ (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tRCi ▷ Ψ) ⊗≫
            (𝟙 (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ≫
                assoc z₁ (z₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁
                (assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T ◁ tLI ⊗≫
              ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)) ⊗≫
              ((assocNat a1 (𝟙 Y) (𝟙 T)).hom ≫ assoc (zz ⊗ r) Y T ◁ (tensorIdRight a1 Y T).hom) ▷
                (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
              assoc (zz ⊗ r) Y T ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom) ⊗≫ 𝟙 (cZh ≫ bZh ≫ a₃'))) ⊗≫
          (gT ≫ bZ) ◁ (εC ▷ (bZh ≫ a₃')) ⊗≫ gT ◁ (ε₃ ▷ a₃') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ (gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (tRCi ▷ Ψ) ⊗≫
          ((gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (A₁ ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ C₃)) ⊗≫
          ((gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ tLI ⊗≫
          (gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
          (gT ≫ bZ) ◁ (cZ ◁ ((A₄ ≫ cZh ◁ ιa) ▷ ΦYT)) ⊗≫
          (gT ≫ bZ) ◁ ((cZ ≫ cZh) ◁ π₃ ≫ εC ▷ (bZh ≫ a₃')) ⊗≫ gT ◁ (ε₃ ▷ a₃') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ (gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (tRCi ▷ Ψ) ⊗≫
          ((gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (A₁ ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ C₃)) ⊗≫
          ((gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ tLI ⊗≫
          (gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
          (gT ≫ bZ) ◁ (cZ ◁ ((A₄ ≫ cZh ◁ ιa) ▷ ΦYT)) ⊗≫
          (gT ≫ bZ) ◁ (εC ▷ ((a1 ⊗ₘ 𝟙 (Y ⊗ T)) ≫ ΦYT) ≫ 𝟙 _ ◁ π₃) ⊗≫ gT ◁ (ε₃ ▷ a₃') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ (gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (tRCi ▷ Ψ) ⊗≫
          ((gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (A₁ ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ C₃)) ⊗≫
          ((gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ tLI ⊗≫
          (gT ≫ bZ ≫ cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫
          (gT ≫ bZ) ◁ (𝟙 (cZ ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ aM ≫ ΦYT) ⊗≫ cZ ◁ ((A₄ ≫ cZh ◁ ιa) ▷ ΦYT) ⊗≫
            εC ▷ ((a1 ⊗ₘ 𝟙 (Y ⊗ T)) ≫ ΦYT) ⊗≫ 𝟙 ((a1 ⊗ₘ 𝟙 (Y ⊗ T)) ≫ ΦYT)) ⊗≫
          gT ◁ (bZ ◁ π₃ ≫ (α_ _ _ _).inv ≫ ε₃ ▷ a₃' ≫ (λ_ _).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← hM]
        bicategory
end Letters

end

end MonoidalBicategory

end Cattrace
