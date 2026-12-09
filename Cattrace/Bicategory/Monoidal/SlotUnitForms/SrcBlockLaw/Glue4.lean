import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.L
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.S
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.A
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle

/-! # The source block law (SH): the glue, part 4

A part module of the generic source block law (SH) `sh_core` (`SlotUnitForms.SrcBlockLaw`): generic data `(z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)`; `E(X) = L•_X ⊙ (S ⊗ U_X) ⊙ a_{z₁,z₂,X}` is the source event at the rest `X`; (SH) compares the two regroupings of `E` from the rest `r` to the rest `r ⊗ (Y ⊗ T)`, via `r ⊗ Y` on the left and directly on the right. Every statement is an equation of 2-cells in `⊗≫` normal form between pinned endpoints. Statements frozen by G4 (split-statements file 939a44df…); the right side of (SH) is the instance `(A, A*, d.coev, A, A*, R)` for `TwoDualizableData.lowerOpen_srcBlock` (G3, a1c63).

The glue: the left side of (SH) is unfolded and `− ⊗ U_T` distributed over the inside of `trWhisk` into a chain of whiskered atoms; interchanges of 2-cells in disjoint positions (`whisker_exchange`) bring the three letters' moves together; the three letter laws `sh_A`, `sh_S`, `sh_L` are applied in that order (each consumes the interface cell `sh_pent` the previous one produced); the right side is normalized the same way (`slotBoxLower'_comp` twice, the units of `a` against their counits by the right triangle identity); the two normal forms meet. Every step is a `calc` between explicit `⊗≫` chains closed by `bicategory`, with one `rw [whisker_exchange]`, `rw [Iso.hom_inv_id]` or `rw [sh_X]` where the step is not coherence. Chains and forms were generated (G4 hand-stage worker, gen_glue*.py). G4 hand-stage worker, 2026-10-26.

Part 4: steps 8-11, the `S` and `L` letters' laws applied, with the two interchanges between them. -/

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

set_option maxHeartbeats 1000000 in
/-- Step 8: the `S` letter's law `sh_S` applied (its left side: the `S` moves and the interface cell `sh_pent zz` from `sh_A`'s right side). -/
theorem sh_glue8 :
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T))) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorRightComp (S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) (assocInv (z₁ ⊗ z₂) r Y) T).inv) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ (((((tensorFun B).map₂ ((tensorIdRight S r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T)) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv) ▷ ((assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((((tensorIdRight S (r ⊗ Y) T).hom) ▷ (assocInv (z₁ ⊗ z₂) (r ⊗ Y) T)) ▷ ((assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 (assocInv zz (r ⊗ Y) T ≫ (assocInv zz r Y ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ (sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv ▷ Ψ) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa)))) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp₃ z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom) ≫ (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T)) ◁ ((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ▷ (assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ ΦYT)) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T)) ◁ ((tensorIdRight a1 Y T).hom ▷ (assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ ΦYT)) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((assocCounit (z₁ ⊗ (z₂ ⊗ r)) Y T).hom ▷ ΦYT) ⊗≫ (𝟙 zz ⊗ₘ aa) ◁ (assocInv zz r (Y ⊗ T) ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom ≫ (α_ _ _ _).inv ≫ (assocCounit zz r (Y ⊗ T)).hom ▷ assoc z₁ z₂ (r ⊗ (Y ⊗ T)) ≫ (λ_ _).hom) ⊗≫ 𝟙 ((𝟙 zz ⊗ₘ aa) ≫ assoc z₁ z₂ (r ⊗ (Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) =
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (assocInv I (r ⊗ Y) T ≫ (assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ (sh_pent I r Y T).hom ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫ ((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ (assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ⊗≫ ((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ ((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom ▷ assocInv (zz ⊗ r) Y T) ⊗≫ (𝟙 I ⊗ₘ aa) ◁ ((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ assocInv (zz ⊗ r) Y T) ⊗≫ (𝟙 I ⊗ₘ aa) ◁ (((tensorIdRight S r (Y ⊗ T)).hom ▷ assocInv zz r (Y ⊗ T)) ▷ assocInv (zz ⊗ r) Y T) ⊗≫ (blockInterchange S aa).hom ▷ (assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T) ⊗≫ 𝟙 ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) := by
  calc _ = 𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T))) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorRightComp (S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) (assocInv (z₁ ⊗ z₂) r Y) T).inv) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ (((((tensorFun B).map₂ ((tensorIdRight S r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T)) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((assocInv I (r ⊗ Y) T) ◁ ((((tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assocInv (z₁ ⊗ z₂) r Y) T).hom ≫ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assocInv (z₁ ⊗ z₂) r Y) T).inv) ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv) ▷ ((assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((((tensorIdRight S (r ⊗ Y) T).hom) ▷ (assocInv (z₁ ⊗ z₂) (r ⊗ Y) T)) ▷ ((assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (𝟙 (assocInv zz (r ⊗ Y) T ≫ (assocInv zz r Y ⊗ₘ 𝟙 T) ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ (sh_pent zz r Y T).hom ▷ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T) ≫ Ψ) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv ▷ Ψ) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa)))) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp₃ z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom) ≫ (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ ((pentagonator z₁ (z₂ ⊗ r) Y T).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T)) ◁ ((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv ▷ (assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ ΦYT)) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T)) ◁ ((tensorIdRight a1 Y T).hom ▷ (assocInv (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ assoc (z₁ ⊗ (z₂ ⊗ r)) Y T ≫ ΦYT)) ⊗≫ ((𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((assocCounit (z₁ ⊗ (z₂ ⊗ r)) Y T).hom ▷ ΦYT) ⊗≫ (𝟙 zz ⊗ₘ aa) ◁ (assocInv zz r (Y ⊗ T) ◁ (pentagonator z₁ z₂ r (Y ⊗ T)).hom ≫ (α_ _ _ _).inv ≫ (assocCounit zz r (Y ⊗ T)).hom ▷ assoc z₁ z₂ (r ⊗ (Y ⊗ T)) ≫ (λ_ _).hom) ⊗≫ 𝟙 ((𝟙 zz ⊗ₘ aa) ≫ assoc z₁ z₂ (r ⊗ (Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) := by
        conv_rhs => rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (assocInv I (r ⊗ Y) T ≫ (assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ assocInv I (r ⊗ Y) T ◁ (tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ⊗≫ assocInv I (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ⊗≫ assocInv I (r ⊗ Y) T ◁ (tensorFun B).map₂ (((tensorIdRight S r Y).hom ▷ assocInv zz r Y) ×ₘ 𝟙 (𝟙 T)) ⊗≫ assocInv I (r ⊗ Y) T ◁ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assocInv zz r Y) T).inv ⊗≫ (assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (assocInv zz r Y ⊗ₘ 𝟙 T) ⊗≫ (tensorIdRight S (r ⊗ Y) T).hom ▷ (assocInv zz (r ⊗ Y) T ≫ (assocInv zz r Y ⊗ₘ 𝟙 T)) ⊗≫ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (sh_pent zz r Y T).hom ⊗≫ 𝟙 ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) := by
        conv_lhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest, slotBoxLower', nestAssoc, tensorLeftComp₃, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        conv_lhs => repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
        conv_lhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
        conv_rhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest, slotBoxLower', nestAssoc, tensorLeftComp₃, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        conv_rhs => repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
        conv_rhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
        bicategory
    _ = _ := by rw [sh_S z₁ z₂ S r Y T]

set_option maxHeartbeats 1000000 in
/-- Step 9: `blockInterchange⁻¹` (`46`) past the `a` block, next to `blockInterchange` from `sh_S`'s right side. -/
theorem sh_glue9 :
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (assocInv I (r ⊗ Y) T ≫ (assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ (sh_pent I r Y T).hom ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫ ((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ (assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ⊗≫ ((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ ((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom ▷ assocInv (zz ⊗ r) Y T) ⊗≫ (𝟙 I ⊗ₘ aa) ◁ ((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ assocInv (zz ⊗ r) Y T) ⊗≫ (𝟙 I ⊗ₘ aa) ◁ (((tensorIdRight S r (Y ⊗ T)).hom ▷ assocInv zz r (Y ⊗ T)) ▷ assocInv (zz ⊗ r) Y T) ⊗≫ (blockInterchange S aa).hom ▷ (assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T) ⊗≫ 𝟙 ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ≫ assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ aa) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) =
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((sh_pent I r Y T).hom) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).hom ≫ (blockInterchange S aa).inv) ▷ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) := by
  calc _ = 𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((sh_pent I r Y T).hom) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((blockInterchange S aa).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ aa)) ◁ (𝟙 ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))) ⊗≫
          ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)) ⊗≫
          (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
          𝟙 (assoc z₁ z₂ (r ⊗ Y ⊗ T))) ≫ ((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) := by
        conv_lhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest, slotBoxLower', nestAssoc, tensorLeftComp₃, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        conv_lhs => repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
        conv_lhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
        conv_rhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest, slotBoxLower', nestAssoc, tensorLeftComp₃, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        conv_rhs => repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
        conv_rhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
        bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

set_option maxHeartbeats 1000000 in
/-- Step 10: the `blockInterchange` pair cancelled; `lunitInvNaturality⁻¹` and the counit of `a_{{r,Y,T}}` (`47`, `48`) past the `S` and `a` blocks. -/
theorem sh_glue10 :
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((sh_pent I r Y T).hom) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).hom ≫ (blockInterchange S aa).inv) ▷ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((𝟙 I ⊗ₘ aa) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) =
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((sh_pent I r Y T).hom) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      (((assocCounit r Y T).hom) ▷ ((lunitInv (r ⊗ Y ⊗ T)) ≫ ((assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      𝟙 (E3) := by
  calc _ = 𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((sh_pent I r Y T).hom) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai ≫ ((lunitInv ((r ⊗ Y) ⊗ T)) ≫ (𝟙 I ⊗ₘ aa))) ◁ (𝟙 ((assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
          ((assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
          ((assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
          ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
          (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom)))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom)))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom))) ⊗≫
          ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
          𝟙 ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ (assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ≫ (𝟙 (ai ≫ ((lunitInv ((r ⊗ Y) ⊗ T)) ≫ (𝟙 I ⊗ₘ aa))) ⊗≫
          ai ◁ ((lunitInvNaturality aa).inv) ⊗≫
          ((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T)) ⊗≫
          𝟙 (lunitInv (r ⊗ Y ⊗ T))) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ (assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      𝟙 (E3) := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

set_option maxHeartbeats 1000000 in
/-- Step 11: the `L` letter's law `sh_L` applied. -/
theorem sh_glue11 :
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((sh_pent I r Y T).hom) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      (((assocCounit r Y T).hom) ▷ ((lunitInv (r ⊗ Y ⊗ T)) ≫ ((assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      𝟙 (E3) =
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((𝟙 (ai ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ (assocInvNat Lr (𝟙 Y) (𝟙 T)).inv ⊗≫ (tensorIdRight Lr Y T).hom ▷ assocInv (I ⊗ r) Y T ⊗≫ (lunitInvTensor r (Y ⊗ T)).hom ▷ assocInv (I ⊗ r) Y T ⊗≫ 𝟙 (lunitInv (r ⊗ (Y ⊗ T)) ≫ assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T)) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      𝟙 (E3) := by
  calc _ = 𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((𝟙 (ai ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ ai ◁ (tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫ ai ◁ (tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv ⊗≫ ai ◁ ((lunitInvTensor (r ⊗ Y) T).hom ▷ (assocInv I r Y ⊗ₘ 𝟙 T)) ⊗≫ ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (sh_pent I r Y T).hom) ⊗≫ ai ◁ ((lunitInvNaturality aa).inv ▷ (assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T)) ⊗≫ (assocCounit r Y T).hom ▷ (lunitInv (r ⊗ (Y ⊗ T)) ≫ assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T) ⊗≫ 𝟙 (lunitInv (r ⊗ (Y ⊗ T)) ≫ assocInv I r (Y ⊗ T) ≫ assocInv (I ⊗ r) Y T)) ▷ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ (((assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((assocInv I r (Y ⊗ T)) ◁ ((((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ (((((tensorIdRight S r (Y ⊗ T)).hom) ▷ (assocInv (z₁ ⊗ z₂) r (Y ⊗ T))) ▷ (assocInv ((z₁ ⊗ z₂) ⊗ r) Y T)) ▷ ((((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assoc z₁ (z₂ ⊗ r) Y) (𝟙 z₁ ⊗ₘ assoc z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T)) ◁ (((assocNat (𝟙 z₁) (assoc z₂ r Y) (𝟙 T)).hom) ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((𝟙 z₁ ⊗ₘ assoc z₂ r Y ⊗ₘ 𝟙 T) ◁ ((tensorLeftComp z₁ (assoc z₂ (r ⊗ Y) T) (𝟙 z₂ ⊗ₘ aa)).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc z₂ r Y ⊗ₘ 𝟙 T) (assoc z₂ (r ⊗ Y) T ≫ (𝟙 z₂ ⊗ₘ aa))).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (pentagonator z₂ r Y T).hom))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ (z₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ assoc z₁ ((z₂ ⊗ r) ⊗ Y) T) ◁ ((tensorLeftComp z₁ (assoc (z₂ ⊗ r) Y T) (assoc z₂ r (Y ⊗ T))).inv)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ assocInv ((z₁ ⊗ z₂) ⊗ r) Y T ≫ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (((pentagonator z₁ (z₂ ⊗ r) Y T).hom) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T)))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((assocInvNat a1 (𝟙 Y) (𝟙 T)).inv) ▷ (assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ (((tensorIdRight a1 Y T).hom) ▷ (assocInv (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc (z₁ ⊗ z₂ ⊗ r) Y T ≫ assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T) ≫ (a1 ⊗ₘ 𝟙 (Y ⊗ T))) ◁ (((assocCounit (z₁ ⊗ z₂ ⊗ r) Y T).hom) ▷ (assoc z₁ (z₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Y ⊗ T))))))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) r (Y ⊗ T)) ◁ ((pentagonator z₁ z₂ r (Y ⊗ T)).hom)))) ⊗≫
      ((lunitInv (r ⊗ Y ⊗ T)) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ◁ (((assocCounit (z₁ ⊗ z₂) r (Y ⊗ T)).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      𝟙 (E3) := by
        conv_lhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest, slotBoxLower', nestAssoc, tensorLeftComp₃, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        conv_lhs => repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
        conv_lhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
        conv_rhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest, slotBoxLower', nestAssoc, tensorLeftComp₃, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        conv_rhs => repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
        conv_rhs => simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, inv_hom_whiskerRight,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
        bicategory
    _ = _ := by rw [sh_L r Y T]
end Letters

end

end MonoidalBicategory

end Cattrace
