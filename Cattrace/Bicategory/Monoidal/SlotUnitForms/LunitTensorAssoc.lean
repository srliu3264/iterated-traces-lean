import Cattrace.Bicategory.Monoidal.SlotUnitForms.PentNatSletter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The `L` letter of `sinkTop_core`: Stay's unit axiom `unit_IYZW` in the `a•`-form (`st_L`)

`st_L r Y T` is the sink-side unit law that G2's `sinkTop_core` (the upper sink block of `UpperOpenUnnest`) consumes: from
`a•_{I,r⊗Y,T} ⊙ (a•_{I,r,Y} ⊗ U_T) ⊙ ((L_r ⊗ U_Y) ⊗ U_T) ⊙ a_{r,Y,T}` to `(U_I ⊗ a_{r,Y,T}) ⊙ L_{r⊗(Y⊗T)}`, the route through the
two regroups `λ_{r,Y}' ⊗ U_T`, `λ_{r⊗Y,T}'` and the naturality of `L` at `a_{r,Y,T}` equals the route through the interface cell
`st_pent I r Y T` (G2's `PentNatSletter`, the pentagonator with every letter inverted), `L_r` across `a•_{I⊗r,Y,T}`, the counit of
`a_{r,Y,T}` and the regroup `λ_{r,Y⊗T}'`. Its statement is byte-identical to G2's request `ST_L_request.lean` (26 Oct, md5
930ed2f0); the cell `st_pent` is defined only in `PentNatSletter`.

## The proof: de-mating Stay's `unit_IYZW`

The letters `λ'` (`leftTwoUnitorAssocInv`) and `st_pent` are mates of Stay's `λ` (`leftTwoUnitor`) and of the pentagonator through
the adjoint equivalences `a_{I,r,Y} ⊗ U_T` (unit `η₁w = assocUnitWhisk`, counit `ε₁w = whiskerRightEquivCounit`) and `a_{I,r⊗Y,T}`
(unit `η₂`, counit `ε₂`). The injective de-mating `D θ := η₁w ▷ _ ⊗≫ (a ⊗ U_T) ◁ (η₂ ▷ _) ⊗≫ F₀ ◁ θ` (with
`F₀ = (a_{I,r,Y} ⊗ U_T) ⊙ a_{I,r⊗Y,T}`) sends both sides to the two sides of Stay's axiom `unit_IYZW r Y T`, inverted and read
from `((L_r ⊗ U_Y) ⊗ U_T) ⊙ a_{r,Y,T}`:
* `lta_ltuai_whisker`: `λ_{r,Y}'` under `− ⊗ U_T` is `λ_{r,Y} ⊗ U_T` (`tensorRightIso₁₂`) with the whiskered counit `ε₁w`
  (the `map₂_prod_id_*` toolkit of `JumpBundle`, `tensorRightMerge_id_left`; every tensorator cancels);
* `lta_lhs_demate`: `D (left side) = K` — the inserted units meet the counits inside the two `λ'` after three exchanges and
  cancel by the left triangles (`assocUnitWhisk_left_triangle`, the triangle of `a_{I,r⊗Y,T}`);
* `lta_rhs_demate`: `D (right side) = K'` — `st_pent` unfolds to `pentMate₃⁻¹` (`pentMate₁⁻¹`: `π⁻¹`, `ε₁w`, `ε₂`; the units
  `η₃`, `η₄`, the counit `ε₁w⁻¹`) and `η₁w⁻¹`; `a•_{(L_r,U,U)}⁻¹` is `assocInvNat_inv_eq`; `λ_{r,Y⊗T}'` is `λ_{r,Y⊗T}` with `ε₄`;
  the five unit–counit pairs `(η₂,ε₂)`, `(η₁w,ε₁w)` (after `ε₁w⁻¹` is read as a second `η₁w`, cancelled against `η₁w⁻¹`),
  `(η₃,ε₃)`, `(η_a,ε_a)`, `(η₄,ε₄)` meet after exchanges and cancel by their left triangles;
* `lta_K_eq`: `K = K'` is `unit_IYZW r Y T` itself, both sides followed by the axiom's right side and the common
  continuation cancelled;
* `lta_demate_inj`: `D` is injective (`cancel_epi`/`cancel_mono`, `leftCancel_whiskerLeft` twice with `ε₁w`, `ε₂`).

Axioms: `#print axioms st_L` gives `propext`, `Classical.choice`, `Quot.sound`; no `sorry`. Author: a1c63 (G3).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

section StL

variable (r Y T : B)

set_option hygiene false in
local notation "I" => unitObj B
set_option hygiene false in
local notation "aI₁" => assoc (unitObj B) r Y
set_option hygiene false in
local notation "aI₁i" => assocInv (unitObj B) r Y
set_option hygiene false in
local notation "aI₂" => assoc (unitObj B) (r ⊗ Y) T
set_option hygiene false in
local notation "aI₂i" => assocInv (unitObj B) (r ⊗ Y) T
set_option hygiene false in
local notation "aI₃" => assoc (unitObj B ⊗ r) Y T
set_option hygiene false in
local notation "aI₃i" => assocInv (unitObj B ⊗ r) Y T
set_option hygiene false in
local notation "aI₄" => assoc (unitObj B) r (Y ⊗ T)
set_option hygiene false in
local notation "aI₄i" => assocInv (unitObj B) r (Y ⊗ T)
set_option hygiene false in
local notation "aa" => assoc r Y T
set_option hygiene false in
local notation "ai" => assocInv r Y T
set_option hygiene false in
local notation "Lr" => lunit r
set_option hygiene false in
local notation "LrY" => lunit (r ⊗ Y)
set_option hygiene false in
local notation "LrYT" => lunit ((r ⊗ Y) ⊗ T)
set_option hygiene false in
local notation "LW" => lunit (r ⊗ (Y ⊗ T))
set_option hygiene false in
local notation "E" => ((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "X₁" => ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ lunit (r ⊗ (Y ⊗ T)))
set_option hygiene false in
local notation "F₀" => ((assoc (unitObj B) r Y ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (r ⊗ Y) T)
set_option hygiene false in
local notation "η₁w" => assocUnitWhisk (unitObj B) r Y T
set_option hygiene false in
local notation "ε₁w" => whiskerRightEquivCounit (assocCounit (unitObj B) r Y) T
set_option hygiene false in
local notation "η₂" => assocUnit (unitObj B) (r ⊗ Y) T
set_option hygiene false in
local notation "ε₂" => assocCounit (unitObj B) (r ⊗ Y) T
-- the two sides of `st_L`
set_option hygiene false in
local notation "LHS" => (𝟙 (assocInv (unitObj B) (r ⊗ Y) T ≫ (assocInv (unitObj B) r Y ⊗ₘ 𝟙 T) ≫ ((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T) ⊗≫
      assocInv (unitObj B) (r ⊗ Y) T ◁ (tensorRightComp (assocInv (unitObj B) r Y) (lunit r ⊗ₘ 𝟙 Y) T).hom ▷ assoc r Y T ⊗≫
      assocInv (unitObj B) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc r Y T ⊗≫
      (leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ assoc r Y T ⊗≫
      (lunitNat (assoc r Y T)).inv ⊗≫
      𝟙 ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ lunit (r ⊗ (Y ⊗ T))))
set_option hygiene false in
local notation "RHS" => (𝟙 (assocInv (unitObj B) (r ⊗ Y) T ≫ (assocInv (unitObj B) r Y ⊗ₘ 𝟙 T) ≫ ((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T) ⊗≫
      (st_pent (unitObj B) r Y T).hom ▷ (((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T) ⊗≫
      ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ assocInv (unitObj B) r (Y ⊗ T)) ◁
        (assocInvNat (lunit r) (𝟙 Y) (𝟙 T)).inv ▷ assoc r Y T ⊗≫
      ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ assocInv (unitObj B) r (Y ⊗ T)) ◁
        (tensorIdRight (lunit r) Y T).hom ▷ assocInv r Y T ▷ assoc r Y T ⊗≫
      ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ assocInv (unitObj B) r (Y ⊗ T)) ◁
        (lunit r ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
      (𝟙 (unitObj B) ⊗ₘ assoc r Y T) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
      𝟙 ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ lunit (r ⊗ (Y ⊗ T))))
-- the de-mating of a 2-cell `θ : X₀ ⟶ X₁`: the units of `a_{I,r,Y} ⊗ U_T` and `a_{I,r⊗Y,T}` inserted, `F₀ ◁ θ`
set_option hygiene false in
local notation "D" θ => (𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫
  (aI₁ ⊗ₘ 𝟙 T) ◁ ((η₂).hom ▷ ((aI₁i ⊗ₘ 𝟙 T) ≫ E ≫ aa)) ⊗≫ F₀ ◁ θ ⊗≫ 𝟙 (F₀ ≫ X₁))
-- the two sides of Stay's `unit_IYZW r Y T`, inverted and read from `E ⊙ a`
set_option hygiene false in
local notation "K" => (𝟙 (E ≫ aa) ⊗≫ (tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom ▷ aa ⊗≫
  (aI₁ ⊗ₘ 𝟙 T) ◁ ((leftTwoUnitor (r ⊗ Y) T).hom ▷ aa) ⊗≫ (aI₁ ⊗ₘ 𝟙 T) ◁ (aI₂ ◁ (lunitNat aa).inv) ⊗≫ 𝟙 (F₀ ≫ X₁))
set_option hygiene false in
local notation "K'" => (𝟙 (E ≫ aa) ⊗≫ (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
  aI₃ ◁ (leftTwoUnitor r (Y ⊗ T)).hom ⊗≫ (pentagonator (unitObj B) r Y T).inv ▷ LW ⊗≫ 𝟙 (F₀ ≫ X₁))


/-- `leftTwoUnitorAssocInv r Y` under `− ⊗ U_T`: the tensorator with `a•_{I,r,Y} ⊗ U_T`, then `map₂ (λ_{r,Y}' ×ₘ 𝟙)`, is the same
construction with the whiskered pieces: `λ_{r,Y} ⊗ U_T` (`tensorRightIso₁₂`) under `a•_{I,r,Y} ⊗ U_T`, the whiskered counit
`ε₁w`, `λ_`. By the `map₂_prod_id_*` toolkit (`JumpBundle`) and `tensorRightMerge_id_left`; every tensorator cancels. -/
theorem lta_ltuai_whisker :
    (tensorRightComp aI₁i (lunit r ⊗ₘ 𝟙 Y) T).hom ≫ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) =
      (aI₁i ⊗ₘ 𝟙 T) ◁ (tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom ≫ (α_ _ _ _).inv ≫
        (ε₁w).hom ▷ (lunit (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ (λ_ _).hom := by
  have e : (leftTwoUnitorAssocInv r Y).hom =
      aI₁i ◁ (leftTwoUnitor r Y).hom ≫ (α_ _ _ _).inv ≫ (assocCounit (unitObj B) r Y).hom ▷ LrY ≫ (λ_ LrY).hom := by
    simp [leftTwoUnitorAssocInv]
  have h1 : (tensorFun B).map₂ ((leftTwoUnitor r Y).hom ×ₘ 𝟙 (𝟙 T)) =
      (tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom ≫ (tensorRightComp aI₁ LrY T).hom := by
    simp [tensorRightIso₁₂]
  have h2 : (tensorFun B).map₂ ((assocCounit (unitObj B) r Y).hom ×ₘ 𝟙 (𝟙 T)) =
      (tensorRightComp aI₁i aI₁ T).inv ≫ (ε₁w).hom ≫ ((tensorFun B).mapId (unitObj B ⊗ (r ⊗ Y), T)).inv := by
    simp [whiskerRightEquivCounit]
  have h3 : (tensorFun B).map₂ ((λ_ LrY).hom ×ₘ 𝟙 (𝟙 T)) =
      (tensorRightComp (𝟙 _) LrY T).inv ≫ ((tensorFun B).mapId (unitObj B ⊗ (r ⊗ Y), T)).hom ▷ (LrY ⊗ₘ 𝟙 T) ≫
        (λ_ (LrY ⊗ₘ 𝟙 T)).hom := by
    have h := tensorRightMerge_id_left (B := B) LrY T
    rw [tensorRightMerge_eq_tensorRightComp_hom] at h
    rw [← h, Iso.inv_hom_id_assoc]
  rw [e, BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_comp,
    BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft,
    BraidedMonoidalBicategory.map₂_prod_id_associator_inv, BraidedMonoidalBicategory.map₂_prod_id_whiskerRight, h1, h2, h3]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc]

set_option hygiene false in
local notation "A₁" => (assoc (unitObj B) r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "A₁i" => (assocInv (unitObj B) r Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "LY" => (lunit (r ⊗ Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tRI" => (tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom
set_option hygiene false in
local notation "LTU'" => (leftTwoUnitor (r ⊗ Y) T).hom
set_option hygiene false in
local notation "lN" => (lunitNat (assoc r Y T)).inv

set_option maxHeartbeats 1000000 in
/-- **The left side de-mated.** `λ_{r,Y}'` under `⊗ U_T` is `λ_{r,Y} ⊗ U_T` with the whiskered counit `ε₁w` (`lta_ltuai_whisker`),
`λ_{r⊗Y,T}'` is `λ_{r⊗Y,T}` with `ε₂`; the inserted units `η₁w`, `η₂` meet them after three exchanges and cancel by the two
left triangles (`assocUnitWhisk_left_triangle`, the triangle of `a_{I,r⊗Y,T}`); what is left is `K`. -/
theorem lta_lhs_demate : (D LHS) = K := by
  have tri₁ := assocUnitWhisk_left_triangle (unitObj B) r Y T
  have tri₂ : (η₂).hom ▷ aI₂ ≫ (α_ aI₂ aI₂i aI₂).hom ≫ aI₂ ◁ (ε₂).hom = (λ_ aI₂).hom ≫ (ρ_ aI₂).inv :=
    ((assocEquiv B).app (unitObj B, r ⊗ Y, T)).adj.left_triangle_explicit
  have e2 : (leftTwoUnitorAssocInv (r ⊗ Y) T).hom =
      aI₂i ◁ LTU' ≫ (α_ _ _ _).inv ≫ (ε₂).hom ▷ LrYT ≫ (λ_ LrYT).hom := by
    simp [leftTwoUnitorAssocInv]
  calc (D LHS)
      = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫ A₁ ◁ ((η₂).hom ▷ (A₁i ≫ E ≫ aa)) ⊗≫
          F₀ ◁ (aI₂i ◁ (((tensorRightComp aI₁i (lunit r ⊗ₘ 𝟙 Y) T).hom ≫
            (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ aa)) ⊗≫
          F₀ ◁ ((leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ aa) ⊗≫ F₀ ◁ lN ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫ A₁ ◁ ((η₂).hom ▷ (A₁i ≫ E ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ A₁i ◁ (tRI ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [lta_ltuai_whisker, e2]; bicategory
    -- slide `λ_{r,Y} ⊗ U_T` to the front, past `η₂` and `η₁w`
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫
          A₁ ◁ ((η₂).hom ▷ (A₁i ≫ E ≫ aa) ≫ (aI₂ ≫ aI₂i) ◁ (A₁i ◁ (tRI ▷ aa))) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫
          A₁ ◁ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ◁ (A₁i ◁ (tRI ▷ aa)) ≫ (η₂).hom ▷ (A₁i ≫ (A₁ ≫ LY) ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ ((η₁w).hom ▷ (E ≫ aa) ≫ (A₁ ≫ A₁i) ◁ (tRI ▷ aa)) ⊗≫
          A₁ ◁ ((η₂).hom ▷ ((A₁i ≫ A₁) ≫ (LY ≫ aa))) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (𝟙 (((unitObj B ⊗ r) ⊗ Y) ⊗ T) ◁ (tRI ▷ aa) ≫ (η₁w).hom ▷ ((A₁ ≫ LY) ≫ aa)) ⊗≫
          A₁ ◁ ((η₂).hom ▷ ((A₁i ≫ A₁) ≫ (LY ≫ aa))) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [← whisker_exchange]
    -- slide `η₂` past `ε₁w`, then the left triangle of `(a_{I,r,Y} ⊗ U_T, a•_{I,r,Y} ⊗ U_T)`
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫ (η₁w).hom ▷ ((A₁ ≫ LY) ≫ aa) ⊗≫
          A₁ ◁ ((η₂).hom ▷ ((A₁i ≫ A₁) ≫ (LY ≫ aa)) ≫ (aI₂ ≫ aI₂i) ◁ ((ε₁w).hom ▷ (LY ≫ aa))) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫ (η₁w).hom ▷ ((A₁ ≫ LY) ≫ aa) ⊗≫
          A₁ ◁ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ◁ ((ε₁w).hom ▷ (LY ≫ aa)) ≫
            (η₂).hom ▷ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ≫ (LY ≫ aa))) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫
          ((η₁w).hom ▷ A₁ ≫ (α_ A₁ A₁i A₁).hom ≫ A₁ ◁ (ε₁w).hom) ▷ (LY ≫ aa) ⊗≫
          A₁ ◁ ((η₂).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫ ((λ_ A₁).hom ≫ (ρ_ A₁).inv) ▷ (LY ≫ aa) ⊗≫
          A₁ ◁ ((η₂).hom ▷ (LY ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ (LTU' ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [tri₁]
    -- slide `λ_{r⊗Y,T}` past `η₂`, then the left triangle of `(a_{I,r⊗Y,T}, a•_{I,r⊗Y,T})`
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫
          A₁ ◁ ((η₂).hom ▷ (LY ≫ aa) ≫ (aI₂ ≫ aI₂i) ◁ (LTU' ▷ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫
          A₁ ◁ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ◁ (LTU' ▷ aa) ≫ (η₂).hom ▷ ((aI₂ ≫ LrYT) ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫ A₁ ◁ (LTU' ▷ aa) ⊗≫
          A₁ ◁ (((η₂).hom ▷ aI₂ ≫ (α_ aI₂ aI₂i aI₂).hom ≫ aI₂ ◁ (ε₂).hom) ▷ (LrYT ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ lN ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ tRI ▷ aa ⊗≫ A₁ ◁ (LTU' ▷ aa) ⊗≫
          A₁ ◁ (((λ_ aI₂).hom ≫ (ρ_ aI₂).inv) ▷ (LrYT ≫ aa)) ⊗≫ A₁ ◁ aI₂ ◁ lN ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        rw [tri₂]
    _ = K := by bicategory

set_option hygiene false in
local notation "eA" => (𝟙 (unitObj B) ⊗ₘ assoc r Y T)
set_option hygiene false in
local notation "η₃" => assocUnit (unitObj B ⊗ r) Y T
set_option hygiene false in
local notation "ε₃" => assocCounit (unitObj B ⊗ r) Y T
set_option hygiene false in
local notation "η₄" => assocUnit (unitObj B) r (Y ⊗ T)
set_option hygiene false in
local notation "ε₄" => assocCounit (unitObj B) r (Y ⊗ T)
set_option hygiene false in
local notation "ηa" => assocUnit r Y T
set_option hygiene false in
local notation "εa" => assocCounit r Y T
set_option hygiene false in
local notation "πi" => (pentagonator (unitObj B) r Y T).inv
set_option hygiene false in
local notation "aN" => (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom
set_option hygiene false in
local notation "tIRh" => (tensorIdRight (lunit r) Y T).hom
set_option hygiene false in
local notation "LTU4" => (leftTwoUnitor r (Y ⊗ T)).hom
set_option hygiene false in
local notation "Lr1" => (lunit r ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "Lr11" => (lunit r ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))

set_option hygiene false in
local notation "Z₀" => (A₁ ≫ A₁i ≫ E ≫ aa)
set_option hygiene false in
local notation "pS" => pentSrc (unitObj B) r Y T
-- the tail of `F₀ ◁ RHS` after `pentMate₃⁻¹`: `η₁w⁻¹`, `a•_{(L_r,U,U)}⁻¹`, `tensorIdRight`, the counit of `a_{r,Y,T}`, `λ_{r,Y⊗T}'`
set_option hygiene false in
local notation "REST₂" => (A₁ ◁ aI₂ ◁ eA ◁ aI₄i ◁ LTU4 ⊗≫ A₁ ◁ aI₂ ◁ eA ◁ ((ε₄).hom ▷ LW) ⊗≫ 𝟙 (F₀ ≫ X₁))
set_option hygiene false in
local notation "REST" => (A₁ ◁ aI₂ ◁ eA ◁ aI₄i ◁ (tIRh ▷ ai ▷ aa) ⊗≫ A₁ ◁ aI₂ ◁ eA ◁ aI₄i ◁ Lr1 ◁ (εa).hom ⊗≫ REST₂)
set_option hygiene false in
local notation "TAIL'" => (A₁ ◁ aI₂ ◁ eA ◁ aI₄i ◁ ((assocInvNat (lunit r) (𝟙 Y) (𝟙 T)).inv ▷ aa) ⊗≫ REST)
set_option hygiene false in
local notation "TAIL" => (A₁ ◁ aI₂ ◁ eA ◁ aI₄i ◁ aI₃i ◁ ((η₁w).inv ▷ (E ≫ aa)) ⊗≫ TAIL')
-- `pentMate₃⁻¹` without its last letter `ε₂`, under `a_{I,r⊗Y,T} ⊙ a•_{I,r⊗Y,T}` and whiskered by `A₁i ⊙ E ⊙ a`
set_option hygiene false in
local notation "Ψ" => ((ε₁w).inv ▷ (A₁i ≫ E ≫ aa) ⊗≫ A₁i ◁ ((η₃).hom ▷ Z₀) ⊗≫ A₁i ◁ aI₃ ◁ ((η₄).hom ▷ (aI₃i ≫ Z₀)) ⊗≫
  A₁i ◁ (πi ▷ (aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ (ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ Z₀))
-- the same with `ε₁w⁻¹` read as a unit `η₁w` in front (`tri₁'`), unwhiskered
set_option hygiene false in
local notation "Ξ" => ((η₁w).hom ⊗≫ A₁ ◁ A₁i ◁ (η₃).hom ⊗≫ A₁ ◁ A₁i ◁ aI₃ ◁ ((η₄).hom ▷ aI₃i) ⊗≫
  A₁ ◁ A₁i ◁ (πi ▷ (aI₄i ≫ aI₃i)) ⊗≫ A₁ ◁ ((ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i)))
-- the pentagon part: `η₃`, `η₄`, `π⁻¹`
set_option hygiene false in
local notation "ψ" => ((η₃).hom ▷ (E ≫ aa) ⊗≫ aI₃ ◁ ((η₄).hom ▷ (aI₃i ≫ E ≫ aa)) ⊗≫ πi ▷ (aI₄i ≫ aI₃i ≫ E ≫ aa))
set_option hygiene false in
local notation "θπ" => (aI₃ ◁ (η₄).hom ⊗≫ πi ▷ aI₄i)
-- `a•_{(L_r,U,U)}⁻¹` de-mated (`assocInvNat_inv_eq`) without its counit `ε₃`, whiskered by `a`
set_option hygiene false in
local notation "χ₀" => ((E ◁ (ηa).hom) ▷ aa ⊗≫ (aN ▷ ai) ▷ aa)
set_option hygiene false in
local notation "Ω" => (aN ⊗≫ θπ ▷ Lr11 ⊗≫ (pS ≫ aI₄i) ◁ tIRh)

set_option maxHeartbeats 2000000 in
/-- **The right side de-mated.** `st_pent` unfolds to `pentMate₃⁻¹` (`pentMate₁⁻¹`: `π⁻¹`, `ε₁w`, `ε₂`; the units `η₃`, `η₄`, the
counit `ε₁w⁻¹`) and `η₁w⁻¹`; `a•_{(L_r,U,U)}⁻¹` is `assocInvNat_inv_eq`; `λ_{r,Y⊗T}'` is `λ_{r,Y⊗T}` with `ε₄`. The five
unit–counit pairs `(η₂, ε₂)`, `(η₁w, ε₁w)` (after `ε₁w⁻¹` is read as a second `η₁w`, cancelled against `η₁w⁻¹`), `(η₃, ε₃)`,
`(η_a, ε_a)`, `(η₄, ε₄)` meet after exchanges and cancel by their left triangles; what is left is `K'`. -/
theorem lta_rhs_demate : (D RHS) = K' := by
  have tri₁ := assocUnitWhisk_left_triangle (unitObj B) r Y T
  have tri₂ : (η₂).hom ▷ aI₂ ≫ (α_ aI₂ aI₂i aI₂).hom ≫ aI₂ ◁ (ε₂).hom = (λ_ aI₂).hom ≫ (ρ_ aI₂).inv :=
    ((assocEquiv B).app (unitObj B, r ⊗ Y, T)).adj.left_triangle_explicit
  have tri₃ : (η₃).hom ▷ aI₃ ≫ (α_ aI₃ aI₃i aI₃).hom ≫ aI₃ ◁ (ε₃).hom = (λ_ aI₃).hom ≫ (ρ_ aI₃).inv :=
    ((assocEquiv B).app (unitObj B ⊗ r, Y, T)).adj.left_triangle_explicit
  have tri₄ : (η₄).hom ▷ aI₄ ≫ (α_ aI₄ aI₄i aI₄).hom ≫ aI₄ ◁ (ε₄).hom = (λ_ aI₄).hom ≫ (ρ_ aI₄).inv :=
    ((assocEquiv B).app (unitObj B, r, Y ⊗ T)).adj.left_triangle_explicit
  have tria : (ηa).hom ▷ aa ≫ (α_ aa ai aa).hom ≫ aa ◁ (εa).hom = (λ_ aa).hom ≫ (ρ_ aa).inv :=
    ((assocEquiv B).app (r, Y, T)).adj.left_triangle_explicit
  have tri₁' : A₁ ◁ (ε₁w).inv = (ρ_ A₁).hom ≫ (λ_ A₁).inv ≫ (η₁w).hom ▷ A₁ ≫ (α_ A₁ A₁i A₁).hom := by
    rw [← cancel_mono (A₁ ◁ (ε₁w).hom), whiskerLeft_inv_hom, Category.assoc, Category.assoc, Category.assoc, tri₁]
    simp
  calc (D RHS)
      = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫ A₁ ◁ ((η₂).hom ▷ (A₁i ≫ E ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).inv ▷ (A₁i ≫ E ≫ aa)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ A₁i ◁ ((η₃).hom ▷ Z₀) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ A₁i ◁ aI₃ ◁ ((η₄).hom ▷ (aI₃i ≫ Z₀)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ A₁i ◁ (πi ▷ (aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫
          A₁ ◁ aI₂ ◁ aI₂i ◁ ((ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫
          A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        simp only [st_pent, pentMate₃, pentMate₁, leftTwoUnitorAssocInv, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
          Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
          whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
        bicategory
    -- (η₂, ε₂): slide `η₂` past `pentMate₃⁻¹`'s body, then the left triangle of `a_{I,r⊗Y,T}`
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫
          A₁ ◁ ((η₂).hom ▷ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ≫ (A₁i ≫ E ≫ aa)) ≫ (aI₂ ≫ aI₂i) ◁ Ψ) ⊗≫
          A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫
          A₁ ◁ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ◁ Ψ ≫
            (η₂).hom ▷ (𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ≫ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ Z₀))) ⊗≫
          A₁ ◁ aI₂ ◁ ((ε₂).hom ▷ (eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫ A₁ ◁ Ψ ⊗≫
          A₁ ◁ (((η₂).hom ▷ aI₂ ≫ (α_ aI₂ aI₂i aI₂).hom ≫ aI₂ ◁ (ε₂).hom) ▷ (eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫ A₁ ◁ Ψ ⊗≫
          A₁ ◁ (((λ_ aI₂).hom ≫ (ρ_ aI₂).inv) ▷ (eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        rw [tri₂]
    -- `ε₁w⁻¹` is a unit `η₁w` in front (`tri₁'`); that unit slides to the end of `Ξ` and cancels `η₁w⁻¹`
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫ (A₁ ◁ (ε₁w).inv) ▷ (A₁i ≫ E ≫ aa) ⊗≫
          A₁ ◁ A₁i ◁ ((η₃).hom ▷ Z₀) ⊗≫ A₁ ◁ A₁i ◁ aI₃ ◁ ((η₄).hom ▷ (aI₃i ≫ Z₀)) ⊗≫
          A₁ ◁ A₁i ◁ (πi ▷ (aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ A₁ ◁ ((ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₁w).hom ▷ (E ≫ aa) ⊗≫
          ((ρ_ A₁).hom ≫ (λ_ A₁).inv ≫ (η₁w).hom ▷ A₁ ≫ (α_ A₁ A₁i A₁).hom) ▷ (A₁i ≫ E ≫ aa) ⊗≫
          A₁ ◁ A₁i ◁ ((η₃).hom ▷ Z₀) ⊗≫ A₁ ◁ A₁i ◁ aI₃ ◁ ((η₄).hom ▷ (aI₃i ≫ Z₀)) ⊗≫
          A₁ ◁ A₁i ◁ (πi ▷ (aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ A₁ ◁ ((ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ Z₀)) ⊗≫ TAIL := by
        rw [tri₁']
    _ = 𝟙 (E ≫ aa) ⊗≫
          (𝟙 (((unitObj B ⊗ r) ⊗ Y) ⊗ T) ◁ ((η₁w).hom ▷ (E ≫ aa)) ≫ Ξ ▷ ((A₁ ≫ A₁i) ≫ (E ≫ aa))) ⊗≫ TAIL := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫
          (Ξ ▷ (𝟙 (((unitObj B ⊗ r) ⊗ Y) ⊗ T) ≫ (E ≫ aa)) ≫
            (A₁ ≫ 𝟙 ((unitObj B ⊗ (r ⊗ Y)) ⊗ T) ≫ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i)) ◁ ((η₁w).hom ▷ (E ≫ aa))) ⊗≫ TAIL := by
        rw [whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ Ξ ▷ (E ≫ aa) ⊗≫
          (A₁ ≫ aI₂ ≫ eA ≫ aI₄i ≫ aI₃i) ◁ ((η₁w).hom ▷ (E ≫ aa) ≫ (η₁w).inv ▷ (E ≫ aa)) ⊗≫ TAIL' := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ Ξ ▷ (E ≫ aa) ⊗≫ (A₁ ≫ aI₂ ≫ eA ≫ aI₄i ≫ aI₃i) ◁ 𝟙 _ ⊗≫ TAIL' := by
        rw [hom_inv_whiskerRight]
    -- (η₁w, ε₁w): slide `η₁w` past the pentagon part `ψ`, then the left triangle of `a_{I,r,Y} ⊗ U_T`
    _ = 𝟙 (E ≫ aa) ⊗≫ ((η₁w).hom ▷ (𝟙 (((unitObj B ⊗ r) ⊗ Y) ⊗ T) ≫ (E ≫ aa)) ≫ (A₁ ≫ A₁i) ◁ ψ) ⊗≫
          A₁ ◁ ((ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ E ≫ aa)) ⊗≫ TAIL' := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (𝟙 (((unitObj B ⊗ r) ⊗ Y) ⊗ T) ◁ ψ ≫ (η₁w).hom ▷ (pS ≫ (aI₄i ≫ aI₃i ≫ E ≫ aa))) ⊗≫
          A₁ ◁ ((ε₁w).hom ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ E ≫ aa)) ⊗≫ TAIL' := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ ψ ⊗≫
          ((η₁w).hom ▷ A₁ ≫ (α_ A₁ A₁i A₁).hom ≫ A₁ ◁ (ε₁w).hom) ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ E ≫ aa) ⊗≫ TAIL' := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ ψ ⊗≫ ((λ_ A₁).hom ≫ (ρ_ A₁).inv) ▷ (aI₂ ≫ eA ≫ aI₄i ≫ aI₃i ≫ E ≫ aa) ⊗≫ TAIL' := by
        rw [tri₁]
    -- (η₃, ε₃): slide `η₄`, `π⁻¹` past `a•_{(L_r,U,U)}⁻¹`, de-mate it, slide `η₃` past its body, the left triangle of `a_{I⊗r,Y,T}`
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₃).hom ▷ (E ≫ aa) ⊗≫
          (θπ ▷ ((aI₃i ≫ E) ≫ aa) ≫ (pS ≫ aI₄i) ◁ ((assocInvNat (lunit r) (𝟙 Y) (𝟙 T)).inv ▷ aa)) ⊗≫ REST := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (η₃).hom ▷ (E ≫ aa) ⊗≫
          ((aI₃ ≫ 𝟙 ((unitObj B ⊗ r) ⊗ (Y ⊗ T))) ◁ ((assocInvNat (lunit r) (𝟙 Y) (𝟙 T)).inv ▷ aa) ≫
            θπ ▷ ((Lr11 ≫ ai) ≫ aa)) ⊗≫ REST := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ ((η₃).hom ▷ ((E ≫ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ aa) ≫ (aI₃ ≫ aI₃i) ◁ χ₀) ⊗≫
          aI₃ ◁ ((ε₃).hom ▷ ((Lr11 ≫ ai) ≫ aa)) ⊗≫ θπ ▷ ((Lr11 ≫ ai) ≫ aa) ⊗≫ REST := by
        rw [assocInvNat_inv_eq]; bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (𝟙 (((unitObj B ⊗ r) ⊗ Y) ⊗ T) ◁ χ₀ ≫ (η₃).hom ▷ (((aI₃ ≫ Lr11) ≫ ai) ≫ aa)) ⊗≫
          aI₃ ◁ ((ε₃).hom ▷ ((Lr11 ≫ ai) ≫ aa)) ⊗≫ θπ ▷ ((Lr11 ≫ ai) ≫ aa) ⊗≫ REST := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ χ₀ ⊗≫
          ((η₃).hom ▷ aI₃ ≫ (α_ aI₃ aI₃i aI₃).hom ≫ aI₃ ◁ (ε₃).hom) ▷ ((Lr11 ≫ ai) ≫ aa) ⊗≫
          θπ ▷ ((Lr11 ≫ ai) ≫ aa) ⊗≫ REST := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ χ₀ ⊗≫ ((λ_ aI₃).hom ≫ (ρ_ aI₃).inv) ▷ ((Lr11 ≫ ai) ≫ aa) ⊗≫
          θπ ▷ ((Lr11 ≫ ai) ≫ aa) ⊗≫ REST := by
        rw [tri₃]
    -- (η_a, ε_a): slide the counit of `a_{r,Y,T}` back past `Ω`, the left triangle of `a_{r,Y,T}`
    _ = 𝟙 (E ≫ aa) ⊗≫ (E ◁ (ηa).hom) ▷ aa ⊗≫ (Ω ▷ (ai ≫ aa) ≫ ((pS ≫ aI₄i) ≫ Lr1) ◁ (εa).hom) ⊗≫ REST₂ := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ (E ◁ (ηa).hom) ▷ aa ⊗≫ ((E ≫ aa) ◁ (εa).hom ≫ Ω ▷ 𝟙 (r ⊗ (Y ⊗ T))) ⊗≫ REST₂ := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ E ◁ ((ηa).hom ▷ aa ≫ (α_ aa ai aa).hom ≫ aa ◁ (εa).hom) ⊗≫ Ω ⊗≫ REST₂ := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ E ◁ ((λ_ aa).hom ≫ (ρ_ aa).inv) ⊗≫ Ω ⊗≫ REST₂ := by
        rw [tria]
    -- (η₄, ε₄): slide `tensorIdRight ≫ λ_{r,Y⊗T}` past `θπ`, `ε₄` past `π⁻¹`, the left triangle of `a_{I,r,Y⊗T}`
    _ = 𝟙 (E ≫ aa) ⊗≫ aN ⊗≫ (θπ ▷ Lr11 ≫ (pS ≫ aI₄i) ◁ (tIRh ≫ LTU4)) ⊗≫
          A₁ ◁ aI₂ ◁ eA ◁ ((ε₄).hom ▷ LW) ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ aN ⊗≫ ((aI₃ ≫ 𝟙 ((unitObj B ⊗ r) ⊗ (Y ⊗ T))) ◁ (tIRh ≫ LTU4) ≫ θπ ▷ (aI₄ ≫ LW)) ⊗≫
          A₁ ◁ aI₂ ◁ eA ◁ ((ε₄).hom ▷ LW) ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ aN ⊗≫ aI₃ ◁ (tIRh ≫ LTU4) ⊗≫ aI₃ ◁ ((η₄).hom ▷ (aI₄ ≫ LW)) ⊗≫
          (πi ▷ ((aI₄i ≫ aI₄) ≫ LW) ≫ pS ◁ ((ε₄).hom ▷ LW)) ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ aN ⊗≫ aI₃ ◁ (tIRh ≫ LTU4) ⊗≫ aI₃ ◁ ((η₄).hom ▷ (aI₄ ≫ LW)) ⊗≫
          (pentTgt (unitObj B) r Y T ◁ ((ε₄).hom ▷ LW) ≫ πi ▷ (𝟙 (unitObj B ⊗ (r ⊗ (Y ⊗ T))) ≫ LW)) ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [← whisker_exchange]
    _ = 𝟙 (E ≫ aa) ⊗≫ aN ⊗≫ aI₃ ◁ (tIRh ≫ LTU4) ⊗≫
          aI₃ ◁ (((η₄).hom ▷ aI₄ ≫ (α_ aI₄ aI₄i aI₄).hom ≫ aI₄ ◁ (ε₄).hom) ▷ LW) ⊗≫ πi ▷ LW ⊗≫ 𝟙 (F₀ ≫ X₁) := by
        bicategory
    _ = 𝟙 (E ≫ aa) ⊗≫ aN ⊗≫ aI₃ ◁ (tIRh ≫ LTU4) ⊗≫ aI₃ ◁ (((λ_ aI₄).hom ≫ (ρ_ aI₄).inv) ▷ LW) ⊗≫ πi ▷ LW ⊗≫
          𝟙 (F₀ ≫ X₁) := by
        rw [tri₄]
    _ = K' := by bicategory

set_option hygiene false in
local notation "CR" => (𝟙 (F₀ ≫ X₁) ⊗≫ (aI₁ ⊗ₘ 𝟙 T) ◁ aI₂ ◁ (lunitNat aa).hom ⊗≫
  (aI₁ ⊗ₘ 𝟙 T) ◁ ((leftTwoUnitor (r ⊗ Y) T).inv ▷ aa) ⊗≫
  (tensorRightIso₁₂ (leftTwoUnitor r Y) T).inv ▷ aa ⊗≫
  ((assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom))
set_option hygiene false in
local notation "CL" => (𝟙 (F₀ ≫ X₁) ⊗≫ (pentagonator (unitObj B) r Y T).hom ▷ LW ⊗≫
  aI₃ ◁ (leftTwoUnitor r (Y ⊗ T)).inv)
set_option hygiene false in
local notation "Xc" => (𝟙 (E ≫ aa) ⊗≫ (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
  𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))))

set_option maxHeartbeats 1000000 in
/-- Stay's `unit_IYZW r Y T`, inverted and read from `E ⊙ a`: both normal forms, followed by the axiom's right side `CR`,
give `a_{(L_r,U,U)} ⊙ (a ◁ tensorIdRight)`; the axiom identifies the two continuations `CL = CR`. -/
theorem lta_K_eq : K = K' := by
  have ax := unit_IYZW r Y T
  have hK : K ⊗≫ CR = Xc := by
    calc _ = 𝟙 (E ≫ aa) ⊗≫ (tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom ▷ aa ⊗≫
            (aI₁ ⊗ₘ 𝟙 T) ◁ ((leftTwoUnitor (r ⊗ Y) T).hom ▷ aa) ⊗≫
            (aI₁ ⊗ₘ 𝟙 T) ◁ (aI₂ ◁ ((lunitNat aa).inv ≫ (lunitNat aa).hom)) ⊗≫
            (aI₁ ⊗ₘ 𝟙 T) ◁ ((leftTwoUnitor (r ⊗ Y) T).inv ▷ aa) ⊗≫
            (tensorRightIso₁₂ (leftTwoUnitor r Y) T).inv ▷ aa ⊗≫
            (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
            𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by
          bicategory
      _ = 𝟙 (E ≫ aa) ⊗≫ (tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom ▷ aa ⊗≫
            (aI₁ ⊗ₘ 𝟙 T) ◁ (((leftTwoUnitor (r ⊗ Y) T).hom ≫ (leftTwoUnitor (r ⊗ Y) T).inv) ▷ aa) ⊗≫
            (tensorRightIso₁₂ (leftTwoUnitor r Y) T).inv ▷ aa ⊗≫
            (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
            𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by
          rw [Iso.inv_hom_id, whiskerLeft_id]; bicategory
      _ = 𝟙 (E ≫ aa) ⊗≫ ((tensorRightIso₁₂ (leftTwoUnitor r Y) T).hom ≫ (tensorRightIso₁₂ (leftTwoUnitor r Y) T).inv) ▷ aa ⊗≫
            (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
            𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by
          rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
  have hK' : K' ⊗≫ CL = Xc := by
    calc _ = 𝟙 (E ≫ aa) ⊗≫ (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
            aI₃ ◁ (leftTwoUnitor r (Y ⊗ T)).hom ⊗≫
            ((pentagonator (unitObj B) r Y T).inv ≫ (pentagonator (unitObj B) r Y T).hom) ▷ LW ⊗≫
            aI₃ ◁ (leftTwoUnitor r (Y ⊗ T)).inv ⊗≫ 𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by
          bicategory
      _ = 𝟙 (E ≫ aa) ⊗≫ (assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ⊗≫ aI₃ ◁ (tensorIdRight (lunit r) Y T).hom ⊗≫
            aI₃ ◁ ((leftTwoUnitor r (Y ⊗ T)).hom ≫ (leftTwoUnitor r (Y ⊗ T)).inv) ⊗≫
            𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by
          rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, whiskerLeft_id]; bicategory
  have hC : (CL : F₀ ≫ X₁ ⟶ aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) = CR := by
    calc _ = 𝟙 (F₀ ≫ X₁) ⊗≫
          ((pentagonator (unitObj B) r Y T).hom ▷ lunit (r ⊗ (Y ⊗ T)) ⊗≫
            assoc (unitObj B ⊗ r) Y T ◁ (leftTwoUnitor r (Y ⊗ T)).inv) ⊗≫
          𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by bicategory
      _ = 𝟙 (F₀ ≫ X₁) ⊗≫
          (𝟙 (pentSrc (unitObj B) r Y T ≫ lunit (r ⊗ (Y ⊗ T))) ⊗≫
            (assoc (unitObj B) r Y ⊗ₘ 𝟙 T) ◁ assoc (unitObj B) (r ⊗ Y) T ◁ (lunitNat (assoc r Y T)).hom ⊗≫
            (assoc (unitObj B) r Y ⊗ₘ 𝟙 T) ◁ ((leftTwoUnitor (r ⊗ Y) T).inv ▷ assoc r Y T) ⊗≫
            (tensorRightIso₁₂ (leftTwoUnitor r Y) T).inv ▷ assoc r Y T ⊗≫
            ((assocNat (lunit r) (𝟙 Y) (𝟙 T)).hom ≫
              assoc (unitObj B ⊗ r) Y T ◁ (tensorIdRight (lunit r) Y T).hom)) ⊗≫
          𝟙 (aI₃ ≫ (lunit r ⊗ₘ 𝟙 (Y ⊗ T))) := by rw [ax]
      _ = _ := by bicategory
  have h : K ⊗≫ CR = K' ⊗≫ CR := hK.trans (hK'.symm.trans (congrArg (fun C => K' ⊗≫ C) hC))
  -- cancel the continuation: `K ⊗≫ CR` is `K ≫ (coherence ≫ CR)`, a mono
  unfold bicategoricalComp at h ⊢
  exact (cancel_mono _).1 h

/-- The de-mating `D` is injective: its prefix is invertible, and `F₀ ◁ −` is cancelled by `leftCancel_whiskerLeft` with the
counits `ε₁w` of `a_{I,r,Y} ⊗ U_T` and `ε₂` of `a_{I,r⊗Y,T}`. -/
theorem lta_demate_inj {θ θ' : aI₂i ≫ (aI₁i ⊗ₘ 𝟙 T) ≫ E ≫ aa ⟶ X₁} (h : (D θ) = (D θ')) : θ = θ' := by
  have h1 : F₀ ◁ θ = F₀ ◁ θ' := by
    unfold bicategoricalComp at h
    simpa only [Category.id_comp, Category.comp_id, cancel_epi, cancel_mono] using h
  rw [comp_whiskerLeft, comp_whiskerLeft, cancel_epi, cancel_mono] at h1
  have h2 := congrArg (leftCancel (ε₁w)) h1
  rw [leftCancel_whiskerLeft, leftCancel_whiskerLeft] at h2
  have h3 := congrArg (leftCancel (ε₂)) h2
  rwa [leftCancel_whiskerLeft, leftCancel_whiskerLeft] at h3

end StL

/-- **(st_L) The `L` letter of `sinkTop_core`: Stay's unit axiom for `L` in the `a•`-form** (the `L` twin of
`lunitInvTensor_tensor r Y T`). Left: `λ_{r,Y}` (`leftTwoUnitorAssocInv r Y`, the regroup at `Y`) under `− ⊗ U_T`, `λ_{r⊗Y,T}`
(the regroup at `T`), the naturality of `L` at `a_{r,Y,T}` backwards (`sinkBottomPast`). Right: the interface cell `st_pent I r Y T`,
`L_r` across `a•_{I⊗r,Y,T}` (`assocInvNat L_r U_Y U_T` backwards, `tensorIdRight L_r Y T`), the counit of `a_{r,Y,T}`, `λ_{r,Y⊗T}`
(the regroup at `Y ⊗ T`). Both sides: `a•_{I,r⊗Y,T} ⊙ (a•_{I,r,Y} ⊗ U_T) ⊙ ((L_r ⊗ U_Y) ⊗ U_T) ⊙ a_{r,Y,T} ⟶ (U_I ⊗ a_{r,Y,T}) ⊙ L_{r⊗(Y⊗T)}`. -/
theorem st_L (r Y T : B) :
    𝟙 (assocInv (unitObj B) (r ⊗ Y) T ≫ (assocInv (unitObj B) r Y ⊗ₘ 𝟙 T) ≫ ((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T) ⊗≫
      assocInv (unitObj B) (r ⊗ Y) T ◁ (tensorRightComp (assocInv (unitObj B) r Y) (lunit r ⊗ₘ 𝟙 Y) T).hom ▷ assoc r Y T ⊗≫
      assocInv (unitObj B) (r ⊗ Y) T ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc r Y T ⊗≫
      (leftTwoUnitorAssocInv (r ⊗ Y) T).hom ▷ assoc r Y T ⊗≫
      (lunitNat (assoc r Y T)).inv ⊗≫
      𝟙 ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ lunit (r ⊗ (Y ⊗ T))) =
    𝟙 (assocInv (unitObj B) (r ⊗ Y) T ≫ (assocInv (unitObj B) r Y ⊗ₘ 𝟙 T) ≫ ((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T) ⊗≫
      (st_pent (unitObj B) r Y T).hom ▷ (((lunit r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T) ⊗≫
      ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ assocInv (unitObj B) r (Y ⊗ T)) ◁
        (assocInvNat (lunit r) (𝟙 Y) (𝟙 T)).inv ▷ assoc r Y T ⊗≫
      ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ assocInv (unitObj B) r (Y ⊗ T)) ◁
        (tensorIdRight (lunit r) Y T).hom ▷ assocInv r Y T ▷ assoc r Y T ⊗≫
      ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ assocInv (unitObj B) r (Y ⊗ T)) ◁
        (lunit r ⊗ₘ 𝟙 (Y ⊗ T)) ◁ (assocCounit r Y T).hom ⊗≫
      (𝟙 (unitObj B) ⊗ₘ assoc r Y T) ◁ (leftTwoUnitorAssocInv r (Y ⊗ T)).hom ⊗≫
      𝟙 ((𝟙 (unitObj B) ⊗ₘ assoc r Y T) ≫ lunit (r ⊗ (Y ⊗ T))) :=
  lta_demate_inj r Y T ((lta_lhs_demate r Y T).trans ((lta_K_eq r Y T).trans (lta_rhs_demate r Y T).symm))

end

end MonoidalBicategory

end Cattrace
