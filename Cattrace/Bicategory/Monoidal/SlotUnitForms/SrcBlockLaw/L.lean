import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares

/-! # The source block law (SH): the `L` letter

A part module of the generic source block law (SH) `sh_core` (`SlotUnitForms.SrcBlockLaw`): generic data `(z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)`; `E(X) = L•_X ⊙ (S ⊗ U_X) ⊙ a_{z₁,z₂,X}` is the source event at the rest `X`; (SH) compares the two regroupings of `E` from the rest `r` to the rest `r ⊗ (Y ⊗ T)`, via `r ⊗ Y` on the left and directly on the right. Every statement is an equation of 2-cells in `⊗≫` normal form between pinned endpoints. Statements frozen by G4 (split-statements file 939a44df…); the right side of (SH) is the instance `(A, A*, d.coev, A, A*, R)` for `TwoDualizableData.lowerOpen_srcBlock` (G3, a1c63).

`sh_L r Y T`: the `lunitInv` letter, U1 `lunitInvTensor_tensor r Y T` in the `a•`-form. Proved by G1's worker A (delivery SH_split_G1_shL.lean, d5c6973f…, 2026-10-26); the holder's splice edits are mechanical: `sh_unitWhisk` (the delivery's twin of JumpSquares' `assocUnitWhisk`) is `assocUnitWhisk`, and `sh_pent` is unfolded through the abbreviation to `st_pent` (`PentNatSletter`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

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

/-- `map₂ (ρ ×ₘ 𝟙)` through the tensorator (`map₂_prod_id_rightUnitor_inv` inverted). -/
theorem sh_map₂_rightUnitor_hom {Y' Z : B} (f : Y' ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f (𝟙 Z) W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Z, W)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 W)).hom := by
  rw [← cancel_mono ((tensorFun B).map₂Iso (Iso.prod (ρ_ f) (Iso.refl (𝟙 W)))).inv]
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [← BraidedMonoidalBicategory.map₂_prod_id_comp, Iso.hom_inv_id, ← prod_id, PrelaxFunctor.map₂_id,
    BraidedMonoidalBicategory.map₂_prod_id_rightUnitor_inv]
  simp

/-- `map₂ (ε ×ₘ 𝟙)` for a counit, through `whiskerRightEquivCounit` (its definition). -/
theorem sh_map₂_counit_hom {Y' Z : B} {s : Y' ⟶ Z} {s' : Z ⟶ Y'} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp s' s W).inv ≫ (whiskerRightEquivCounit ε W).hom ≫ ((tensorFun B).mapId (Z, W)).inv := by
  simp [whiskerRightEquivCounit]

/-- `trComp₂₁ (λ•'_{r,Y})⁻¹ T` de-mated: `λ•_{r,Y} ⊗ U_T`, the split, then the whiskered counit of `a_{I,r,Y}`. -/
theorem sh_L_demate :
    (trComp₂₁ (lunitInvTensor' r Y).symm T).hom =
      ((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T)) ≫
          (tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ (assoc I r Y ⊗ₘ 𝟙 T) ≫
        (α_ _ _ _).hom ≫ (lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (whiskerRightEquivCounit (assocCounit I r Y) T).hom ≫
        (ρ_ _).hom := by
  simp only [trComp₂₁, trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    lunitInvTensor'_symm_hom]
  rw [BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_comp,
    BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_whiskerRight,
    BraidedMonoidalBicategory.map₂_prod_id_associator_hom, BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft,
    sh_map₂_counit_hom, sh_map₂_rightUnitor_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc]

/-- The left triangle identity of the whiskered equivalence `a_{I,r,Y} ⊗ U_T ⊣ a•_{I,r,Y} ⊗ U_T` with the unit `assocUnitWhisk`. -/
theorem sh_L_tri :
    (assocUnitWhisk I r Y T).hom ▷ (assoc I r Y ⊗ₘ 𝟙 T) ≫ (α_ _ _ _).hom ≫
        (assoc I r Y ⊗ₘ 𝟙 T) ◁ (whiskerRightEquivCounit (assocCounit I r Y) T).hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
  whiskerRightEquiv_left_triangle (assocUnit I r Y) (assocCounit I r Y)
    ((assocEquiv B).app (I, r, Y)).adj.left_triangle_explicit T

theorem sh_L_tri' :
    (assocUnitWhisk I r Y T).inv ▷ (assoc I r Y ⊗ₘ 𝟙 T) =
      (α_ _ _ _).hom ≫ (assoc I r Y ⊗ₘ 𝟙 T) ◁ (whiskerRightEquivCounit (assocCounit I r Y) T).hom ≫
        (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [← cancel_epi ((assocUnitWhisk I r Y T).hom ▷ (assoc I r Y ⊗ₘ 𝟙 T)), hom_inv_whiskerRight,
    reassoc_of% (sh_L_tri r Y T)]
  simp

set_option hygiene false in
local notation "sA" => (assoc I r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tA" => (assocInv I r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "LL" => (lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "W₀" => ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "mt" => ((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T)) ≫
  (tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv)
set_option hygiene false in
local notation "Λ'" => (lunitInvTensor (r ⊗ Y) T).hom
set_option hygiene false in
local notation "Λ''" => (lunitInvTensor r (Y ⊗ T)).hom
set_option hygiene false in
local notation "Lv" => lunitInv ((r ⊗ Y) ⊗ T)
set_option hygiene false in
local notation "Lw" => lunitInv (r ⊗ (Y ⊗ T))
set_option hygiene false in
local notation "aI₁" => assocInv I r (Y ⊗ T)
set_option hygiene false in
local notation "aI₂" => assocInv (I ⊗ r) Y T
set_option hygiene false in
local notation "aI₃" => assocInv I (r ⊗ Y) T
set_option hygiene false in
local notation "QQ" => ((𝟙 I ⊗ₘ aa) ≫ aI₁ ≫ aI₂)
set_option hygiene false in
local notation "PP" => (pentMate₃ I r Y T).hom
set_option hygiene false in
local notation "PPi" => (pentMate₃ I r Y T).inv
set_option hygiene false in
local notation "uu" => (assocUnitWhisk I r Y T).hom
set_option hygiene false in
local notation "uui" => (assocUnitWhisk I r Y T).inv
set_option hygiene false in
local notation "cc" => (whiskerRightEquivCounit (assocCounit I r Y) T).hom
set_option hygiene false in
local notation "NN" => (lunitInvNaturality aa).hom
set_option hygiene false in
local notation "NNi" => (lunitInvNaturality aa).inv
set_option hygiene false in
local notation "AA" => (assocNat Lr (𝟙 Y) (𝟙 T)).hom
set_option hygiene false in
local notation "ηh" => (assocUnit (I ⊗ r) Y T).hom
set_option hygiene false in
local notation "εh" => (assocCounit r Y T).hom
set_option hygiene false in
local notation "ιh" => (tensorIdRight Lr Y T).hom

/-- **(sh_L) The `lunitInv` letter: U1 in the `a•`-form.** Left: `λ•_{r,Y} ⊗ U_T` (the regroup at `Y`, under `− ⊗ U_T`), the split of
`(L•_{r⊗Y} ⊙ a•_{I,r,Y}) ⊗ U_T`, `λ•_{r⊗Y,T}` (the regroup at `T`), the interface cell `sh_pent I r Y T` under `L•_{(r⊗Y)⊗T}`, the
naturality of `L•` at `a_{r,Y,T}` backwards and the counit of `a_{r,Y,T}`. Right: `a•_{r,Y,T}` past `(L•_r ⊗ U_Y) ⊗ U_T`
(`assocInvNat L•_r U_Y U_T` backwards), the unit constraint `tensorIdRight L•_r Y T`, `λ•_{r,Y⊗T}` (the regroup at `Y ⊗ T`).
Route: `lunitInvTensor_tensor r Y T` (U1, LunitTensor), whose left side is `trComp₂₁ (lunitInvTensor' r Y).symm T ≪≫ lunitInvTensor (r⊗Y) T`
(`lunitInvTensor'_symm_hom`: `λ•'⁻¹ = λ• ▷ a_{I,r,Y}` closed by the counit of `a_{I,r,Y}`, so the left side here is U1's left side with
`a_{I,r,Y} ⊙ a•_{I,r,Y}` inserted by `assocUnitWhisk I r Y`-type units), and whose right side has `assocNat L•_r U_Y U_T` (the mate of
`assocInvNat L•_r U_Y U_T` through the unit of `a_{I⊗r,Y,T}` it carries and the counit of `a_{r,Y,T}`: `assocInvNat_inv_eq`),
`tensorIdRight`, `lunitInvTensor r (Y⊗T)`, `lunitInvNaturality a_{r,Y,T}`, `pentMate₃ I r Y T` (= `sh_pent I r Y T` with `a_{I,r,Y} ⊗ U_T`,
`sh_pent`'s definition). -/
theorem sh_L :
    𝟙 (ai ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
      ai ◁ (tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫
      ai ◁ (tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv ⊗≫
      ai ◁ ((lunitInvTensor (r ⊗ Y) T).hom ▷ (assocInv I r Y ⊗ₘ 𝟙 T)) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (sh_pent I r Y T).hom) ⊗≫
      ai ◁ ((lunitInvNaturality aa).inv ▷ (assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T)) ⊗≫
      (assocCounit r Y T).hom ▷ (lunitInv (r ⊗ (Y ⊗ T)) ≫ assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T) ⊗≫
      𝟙 (lunitInv (r ⊗ (Y ⊗ T)) ≫ assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T) =
    𝟙 (ai ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
      (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ⊗≫
      (tensorIdRight Lr Y T).hom ▷ assocInv (I ⊗ r) Y T ⊗≫
      (lunitInvTensor r (Y ⊗ T)).hom ▷ assocInv (I ⊗ r) Y T ⊗≫
      𝟙 (lunitInv (r ⊗ (Y ⊗ T)) ≫ assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T) := by
  -- U1 (`lunitInvTensor_tensor r Y T`) on `hom`, its left side de-mated
  have U1 := congrArg Iso.hom (lunitInvTensor_tensor r Y T)
  rw [Iso.trans_hom, sh_L_demate r Y T] at U1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp,
    Category.assoc] at U1
  -- the two inner cells, with pinned endpoints
  have hs : (𝟙 W₀ ⊗≫ mt ⊗≫ Λ' ▷ tA ⊗≫ Lv ◁ (PPi ▷ tA) ⊗≫ Lv ◁ (QQ ◁ uui) ⊗≫ NNi ▷ (aI₁ ≫ aI₂) ⊗≫
        𝟙 (aa ≫ Lw ≫ aI₁ ≫ aI₂)) ▷ sA =
      (𝟙 W₀ ⊗≫ W₀ ◁ ηh ⊗≫ AA ▷ aI₂ ⊗≫ aa ◁ (ιh ▷ aI₂) ⊗≫ aa ◁ (Λ'' ▷ aI₂) ⊗≫ 𝟙 (aa ≫ Lw ≫ aI₁ ≫ aI₂)) ▷ sA := by
    calc _ = 𝟙 _ ⊗≫ mt ▷ sA ⊗≫ (Λ' ▷ tA) ▷ sA ⊗≫ (Lv ◁ (PPi ▷ tA)) ▷ sA ⊗≫ (Lv ≫ QQ) ◁ (uui ▷ sA) ⊗≫
          (NNi ▷ (aI₁ ≫ aI₂)) ▷ sA ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ mt ▷ sA ⊗≫ (Λ' ▷ tA) ▷ sA ⊗≫ (Lv ◁ (PPi ▷ tA)) ▷ sA ⊗≫
          (Lv ≫ QQ) ◁ ((α_ _ _ _).hom ≫ sA ◁ cc ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫
          (NNi ▷ (aI₁ ≫ aI₂)) ▷ sA ⊗≫ 𝟙 _ := by
          rw [sh_L_tri']
      _ = 𝟙 _ ⊗≫ mt ▷ sA ⊗≫ ((Λ' ≫ Lv ◁ PPi) ▷ (tA ≫ sA) ≫ (Lv ≫ (𝟙 I ⊗ₘ aa) ≫ aI₁ ≫ aI₂ ≫ sA) ◁ cc) ⊗≫
          (NNi ▷ (aI₁ ≫ aI₂)) ▷ sA ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ mt ▷ sA ⊗≫ (LL ◁ cc ≫ (Λ' ≫ Lv ◁ PPi) ▷ 𝟙 _) ⊗≫ (NNi ▷ (aI₁ ≫ aI₂)) ▷ sA ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (mt ▷ sA ≫ (α_ _ _ _).hom ≫ LL ◁ cc ≫ (ρ_ _).hom ≫ Λ') ⊗≫ Lv ◁ PPi ⊗≫
          (NNi ▷ (aI₁ ≫ aI₂)) ▷ sA ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ W₀).inv ≫ W₀ ◁ ηh) ▷ sA ⊗≫ (AA ▷ aI₂) ▷ sA ⊗≫ aa ◁ (ιh ▷ (aI₂ ≫ sA)) ⊗≫
          aa ◁ (Λ'' ▷ (aI₂ ≫ sA)) ⊗≫ NN ▷ (aI₁ ≫ aI₂ ≫ sA) ⊗≫ (Lv ◁ PP ≫ Lv ◁ PPi) ⊗≫
          NNi ▷ (aI₁ ≫ aI₂ ≫ sA) ⊗≫ 𝟙 _ := by
          rw [U1]
          bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ W₀).inv ≫ W₀ ◁ ηh) ▷ sA ⊗≫ (AA ▷ aI₂) ▷ sA ⊗≫ aa ◁ (ιh ▷ (aI₂ ≫ sA)) ⊗≫
          aa ◁ (Λ'' ▷ (aI₂ ≫ sA)) ⊗≫ (NN ▷ (aI₁ ≫ aI₂ ≫ sA) ≫ NNi ▷ (aI₁ ≫ aI₂ ≫ sA)) ⊗≫ 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
          bicategory
      _ = _ := by
          rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
          bicategory
  have key : (𝟙 W₀ ⊗≫ mt ⊗≫ Λ' ▷ tA ⊗≫ Lv ◁ (PPi ▷ tA) ⊗≫ Lv ◁ (QQ ◁ uui) ⊗≫ NNi ▷ (aI₁ ≫ aI₂) ⊗≫
        𝟙 (aa ≫ Lw ≫ aI₁ ≫ aI₂)) =
      (𝟙 W₀ ⊗≫ W₀ ◁ ηh ⊗≫ AA ▷ aI₂ ⊗≫ aa ◁ (ιh ▷ aI₂) ⊗≫ aa ◁ (Λ'' ▷ aI₂) ⊗≫ 𝟙 (aa ≫ Lw ≫ aI₁ ≫ aI₂)) := by
    have h := congrArg (rightCancel (assocUnitWhisk I r Y T)) hs
    rwa [rightCancel_whiskerRight, rightCancel_whiskerRight] at h
  rw [assocInvNat_inv_eq]
  calc _ = 𝟙 _ ⊗≫ ai ◁ (𝟙 W₀ ⊗≫ mt ⊗≫ Λ' ▷ tA ⊗≫ Lv ◁ (PPi ▷ tA) ⊗≫ Lv ◁ (QQ ◁ uui) ⊗≫ NNi ▷ (aI₁ ≫ aI₂) ⊗≫
          𝟙 (aa ≫ Lw ≫ aI₁ ≫ aI₂)) ⊗≫ εh ▷ (Lw ≫ aI₁ ≫ aI₂) ⊗≫ 𝟙 _ := by
        simp only [sh_pent, st_pent, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (𝟙 W₀ ⊗≫ W₀ ◁ ηh ⊗≫ AA ▷ aI₂ ⊗≫ aa ◁ (ιh ▷ aI₂) ⊗≫ aa ◁ (Λ'' ▷ aI₂) ⊗≫
          𝟙 (aa ≫ Lw ≫ aI₁ ≫ aI₂)) ⊗≫ εh ▷ (Lw ≫ aI₁ ≫ aI₂) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = 𝟙 _ ⊗≫ ai ◁ (W₀ ◁ ηh) ⊗≫ ai ◁ (AA ▷ aI₂) ⊗≫
          ((ai ≫ aa) ◁ ((ιh ≫ Λ'') ▷ aI₂) ≫ εh ▷ ((Lw ≫ aI₁) ≫ aI₂)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (W₀ ◁ ηh) ⊗≫ ai ◁ (AA ▷ aI₂) ⊗≫
          (εh ▷ ((Lr ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ≫ aI₂) ≫ 𝟙 _ ◁ ((ιh ≫ Λ'') ▷ aI₂)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory
end Letters

end

end MonoidalBicategory

end Cattrace
