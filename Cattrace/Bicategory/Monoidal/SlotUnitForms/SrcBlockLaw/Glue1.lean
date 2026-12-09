import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle

/-! # The source block law (SH): the glue, part 1

A part module of the generic source block law (SH) `sh_core` (`SlotUnitForms.SrcBlockLaw`): generic data `(z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)`; `E(X) = L•_X ⊙ (S ⊗ U_X) ⊙ a_{z₁,z₂,X}` is the source event at the rest `X`; (SH) compares the two regroupings of `E` from the rest `r` to the rest `r ⊗ (Y ⊗ T)`, via `r ⊗ Y` on the left and directly on the right. Every statement is an equation of 2-cells in `⊗≫` normal form between pinned endpoints. Statements frozen by G4 (split-statements file 939a44df…); the right side of (SH) is the instance `(A, A*, d.coev, A, A*, R)` for `TwoDualizableData.lowerOpen_srcBlock` (G3, a1c63).

The glue: the left side of (SH) is unfolded and `− ⊗ U_T` distributed over the inside of `trWhisk` into a chain of whiskered atoms; interchanges of 2-cells in disjoint positions (`whisker_exchange`) bring the three letters' moves together; the three letter laws `sh_A`, `sh_S`, `sh_L` are applied in that order (each consumes the interface cell `sh_pent` the previous one produced); the right side is normalized the same way (`slotBoxLower'_comp` twice, the units of `a` against their counits by the right triangle identity); the two normal forms meet. Every step is a `calc` between explicit `⊗≫` chains closed by `bicategory`, with one `rw [whisker_exchange]`, `rw [Iso.hom_inv_id]` or `rw [sh_X]` where the step is not coherence. Chains and forms were generated (G4 hand-stage worker, gen_glue*.py). G4 hand-stage worker, 2026-10-26.

Part 1: steps 1-2, the left side unfolded, distributed and its tensorator pairs cancelled. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- `− ⊗ U_W` of an isomorphism and of its inverse cancel. -/
theorem sh_map₂_hom_inv {Y Z : B} {f g : Y ⟶ Z} (e : f ≅ g) (W : B) :
    (tensorFun B).map₂ ((e.hom ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (g ×ₘ 𝟙 W))) ≫
      (tensorFun B).map₂ ((e.inv ×ₘ 𝟙 (𝟙 W) : (g ×ₘ 𝟙 W) ⟶ (f ×ₘ 𝟙 W))) = 𝟙 _ := by
  rw [← BraidedMonoidalBicategory.map₂_prod_id_comp, Iso.hom_inv_id]; exact (tensorFun B).map₂_id _

theorem sh_map₂_inv_hom {Y Z : B} {f g : Y ⟶ Z} (e : f ≅ g) (W : B) :
    (tensorFun B).map₂ ((e.inv ×ₘ 𝟙 (𝟙 W) : (g ×ₘ 𝟙 W) ⟶ (f ×ₘ 𝟙 W))) ≫
      (tensorFun B).map₂ ((e.hom ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (g ×ₘ 𝟙 W))) = 𝟙 _ := by
  rw [← BraidedMonoidalBicategory.map₂_prod_id_comp, Iso.inv_hom_id]; exact (tensorFun B).map₂_id _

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
/-- Step 1: the left side of `sh_core`, `− ⊗ U_T` distributed over the inside of `trWhisk`, with the nine cancelling pairs of tensorators
nested. -/
theorem sh_glue1 :
    (whiskerLeftIso ai
        (whiskerRightIso (tensorRightComp (Pl ⊗ₘ 𝟙 Y) ΦY T ≪≫
          trWhisk (srcRegroup S r Y ≪≫ whiskerRightIso (brkY) ΦY).symm T) Ψ) ≪≫
      (Iso.refl (ai ≫ (E1 ⊗ₘ 𝟙 T) ≫ Ψ) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso (srcRegroup S (r ⊗ Y) T).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ≪⊗≫
        whiskerLeftIso ai (srcBottomPast S aa).symm ≪⊗≫
        whiskerRightIso (assocCounit r Y T) E3 ≪⊗≫ Iso.refl E3)).hom =
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ai ◁ (((tensorRightComp ((Lr ≫ (S ⊗ₘ 𝟙 r)) ≫ a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom ≫ (tensorRightComp ((Lr ≫ (S ⊗ₘ 𝟙 r)) ≫ a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ai ◁ (tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (((((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).hom ≫ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (S ⊗ₘ 𝟙 r) a1 Y).hom ×ₘ 𝟙 (𝟙 T)) ≫ ((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ≫ a1 ⊗ₘ 𝟙 Y) T).hom ≫ ((tensorFun B).map₂ ((tensorRightComp Lr ((S ⊗ₘ 𝟙 r) ≫ a1) Y).hom ×ₘ 𝟙 (𝟙 T)) ≫ (tensorFun B).map₂ ((tensorRightComp Lr ((S ⊗ₘ 𝟙 r) ≫ a1) Y).inv ×ₘ 𝟙 (𝟙 T))) ≫ (tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ≫ a1 ⊗ₘ 𝟙 Y) T).inv) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (S ⊗ₘ 𝟙 r) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ai ◁ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (assocInv I r Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) (assocInv (z₁ ⊗ z₂) r Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorIdRight S r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (assocInv (z₁ ⊗ z₂) r Y ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentSrc z₁ z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((pentagonator z₁ z₂ r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T)) ◁ ((((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentTgt z₁ z₂ r Y) T).hom ≫ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentTgt z₁ z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (assoc (z₁ ⊗ z₂) r Y) T).hom ▷ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y ≫ assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).hom ≫ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y ≫ assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((assocCounit (z₁ ⊗ z₂) r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (𝟙 ((z₁ ⊗ z₂) ⊗ r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((λ_ (assoc z₁ z₂ (r ⊗ Y))).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).hom ≫ ((tensorRightComp (lunitInv (r ⊗ Y)) ((S ⊗ₘ 𝟙 (r ⊗ Y)) ≫ assoc z₁ z₂ (r ⊗ Y)) T).hom ≫ (tensorRightComp (lunitInv (r ⊗ Y)) ((S ⊗ₘ 𝟙 (r ⊗ Y)) ≫ assoc z₁ z₂ (r ⊗ Y)) T).inv) ≫ (lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).inv)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ai ◁ (lunitInvTensor (r ⊗ Y) T).hom ▷ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T)) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ ((assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (tensorIdRight S (r ⊗ Y) T).hom ▷ (assocInv (z₁ ⊗ z₂) (r ⊗ Y) T ≫ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ assocInv (z₁ ⊗ z₂) (r ⊗ Y) T ◁ (pentagonator z₁ z₂ (r ⊗ Y) T).hom) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (assocCounit (z₁ ⊗ z₂) (r ⊗ Y) T).hom ▷ assoc z₁ z₂ ((r ⊗ Y) ⊗ T)) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (assocNat (𝟙 z₁) (𝟙 z₂) aa).inv ⊗≫
      ai ◁ lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (tensorIdLeft z₁ z₂ aa).hom ▷ assoc z₁ z₂ (r ⊗ Y ⊗ T) ⊗≫
      ai ◁ lunitInv ((r ⊗ Y) ⊗ T) ◁ (blockInterchange S aa).inv ▷ assoc z₁ z₂ (r ⊗ Y ⊗ T) ⊗≫
      ai ◁ (lunitInvNaturality aa).inv ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)) ⊗≫
      (assocCounit r Y T).hom ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)) ⊗≫
      𝟙 (E3) := by
  conv_lhs => simp only [srcRegroup, srcBottomPast, tensorRightComp₃, trWhisk, srcNest,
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
  bicategory

set_option maxHeartbeats 1000000 in
/-- Step 2: the nine pairs cancelled (the ninth, `26`/`27`, is a pair up to the abbreviation `pentTgt`): the 31 atoms. -/
theorem sh_glue2 :
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ai ◁ (((tensorRightComp ((Lr ≫ (S ⊗ₘ 𝟙 r)) ≫ a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom ≫ (tensorRightComp ((Lr ≫ (S ⊗ₘ 𝟙 r)) ≫ a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ai ◁ (tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (((((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).hom ≫ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (S ⊗ₘ 𝟙 r) a1 Y).hom ×ₘ 𝟙 (𝟙 T)) ≫ ((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ≫ a1 ⊗ₘ 𝟙 Y) T).hom ≫ ((tensorFun B).map₂ ((tensorRightComp Lr ((S ⊗ₘ 𝟙 r) ≫ a1) Y).hom ×ₘ 𝟙 (𝟙 T)) ≫ (tensorFun B).map₂ ((tensorRightComp Lr ((S ⊗ₘ 𝟙 r) ≫ a1) Y).inv ×ₘ 𝟙 (𝟙 T))) ≫ (tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ≫ a1 ⊗ₘ 𝟙 Y) T).inv) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorRightComp (S ⊗ₘ 𝟙 r) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ≫ ((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ai ◁ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (assocInv I r Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) (assocInv (z₁ ⊗ z₂) r Y) T).inv ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((tensorIdRight S r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (assocInv (z₁ ⊗ z₂) r Y ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentSrc z₁ z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((pentagonator z₁ z₂ r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ (((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T)) ◁ ((((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T)) ◁ (((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentTgt z₁ z₂ r Y) T).hom ≫ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentTgt z₁ z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (assoc (z₁ ⊗ z₂) r Y) T).hom ▷ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y ≫ assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).hom ≫ (tensorRightComp (assocInv (z₁ ⊗ z₂) r Y ≫ assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((assocCounit (z₁ ⊗ z₂) r Y).hom ×ₘ 𝟙 (𝟙 T)) ▷ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (𝟙 ((z₁ ⊗ z₂) ⊗ r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (tensorFun B).map₂ ((λ_ (assoc z₁ z₂ (r ⊗ Y))).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)) ⊗≫
      ai ◁ ((((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).hom ≫ ((tensorRightComp (lunitInv (r ⊗ Y)) ((S ⊗ₘ 𝟙 (r ⊗ Y)) ≫ assoc z₁ z₂ (r ⊗ Y)) T).hom ≫ (tensorRightComp (lunitInv (r ⊗ Y)) ((S ⊗ₘ 𝟙 (r ⊗ Y)) ≫ assoc z₁ z₂ (r ⊗ Y)) T).inv) ≫ (lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).inv)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ai ◁ (lunitInvTensor (r ⊗ Y) T).hom ▷ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T)) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ ((assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (tensorIdRight S (r ⊗ Y) T).hom ▷ (assocInv (z₁ ⊗ z₂) (r ⊗ Y) T ≫ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ assocInv (z₁ ⊗ z₂) (r ⊗ Y) T ◁ (pentagonator z₁ z₂ (r ⊗ Y) T).hom) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ (lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (assocCounit (z₁ ⊗ z₂) (r ⊗ Y) T).hom ▷ assoc z₁ z₂ ((r ⊗ Y) ⊗ T)) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa) ⊗≫
      ai ◁ lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (assocNat (𝟙 z₁) (𝟙 z₂) aa).inv ⊗≫
      ai ◁ lunitInv ((r ⊗ Y) ⊗ T) ◁ (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (tensorIdLeft z₁ z₂ aa).hom ▷ assoc z₁ z₂ (r ⊗ Y ⊗ T) ⊗≫
      ai ◁ lunitInv ((r ⊗ Y) ⊗ T) ◁ (blockInterchange S aa).inv ▷ assoc z₁ z₂ (r ⊗ Y ⊗ T) ⊗≫
      ai ◁ (lunitInvNaturality aa).inv ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)) ⊗≫
      (assocCounit r Y T).hom ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)) ⊗≫
      𝟙 (E3) =
    𝟙 (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) ⊗ₘ 𝟙 T)) ≫ Ψ) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r)) a1 Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (Lr ≫ (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) (a1 ⊗ₘ 𝟙 Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorFun B).map₂ ((tensorRightComp Lr (S ⊗ₘ 𝟙 r) Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((((tensorRightComp (Lr ⊗ₘ 𝟙 Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (a1 ⊗ₘ 𝟙 Y) (assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ (((Lr ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((((tensorFun B).map₂ ((lunitInvTensor r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((((tensorRightComp (lunitInv (r ⊗ Y)) (assocInv I r Y) T).inv) ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((assocInv I r Y ⊗ₘ 𝟙 T) ◁ (((tensorRightComp ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((((tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom) ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((((tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((((tensorRightComp (S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) (assocInv (z₁ ⊗ z₂) r Y) T).inv) ▷ ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) ((a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ ((((tensorFun B).map₂ ((tensorIdRight S r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assocInv (z₁ ⊗ z₂) r Y ≫ (a1 ⊗ₘ 𝟙 Y) ≫ assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (pentSrc z₁ z₂ r Y) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ ((assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ◁ (((tensorFun B).map₂ ((pentagonator z₁ z₂ r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ ((assocInv (z₁ ⊗ z₂) r Y ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (assoc (z₁ ⊗ z₂) r Y) (assoc z₁ z₂ (r ⊗ Y)) T).inv) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ ((((tensorRightComp (assocInv (z₁ ⊗ z₂) r Y) (assoc (z₁ ⊗ z₂) r Y) T).hom) ▷ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ ((((tensorFun B).map₂ ((assocCounit (z₁ ⊗ z₂) r Y).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (((tensorRightComp (𝟙 ((z₁ ⊗ z₂) ⊗ r ⊗ Y)) (assoc z₁ z₂ (r ⊗ Y)) T).hom) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv (r ⊗ Y) ⊗ₘ 𝟙 T) ◁ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (((tensorFun B).map₂ ((λ_ (assoc z₁ z₂ (r ⊗ Y))).hom ×ₘ 𝟙 (𝟙 T))) ▷ (assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T) ≫ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((((lunitInvTensor (r ⊗ Y) T).hom) ▷ (((S ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv) ▷ ((assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((((tensorIdRight S (r ⊗ Y) T).hom) ▷ (assocInv (z₁ ⊗ z₂) (r ⊗ Y) T ≫ (assoc z₁ z₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ r ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Y) T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((assocInv (z₁ ⊗ z₂) (r ⊗ Y) T) ◁ (((pentagonator z₁ z₂ (r ⊗ Y) T).hom) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((((assocCounit (z₁ ⊗ z₂) (r ⊗ Y) T).hom) ▷ (assoc z₁ z₂ ((r ⊗ Y) ⊗ T))) ▷ (𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ aa))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ ((assocNat (𝟙 z₁) (𝟙 z₂) aa).inv)))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (((tensorIdLeft z₁ z₂ aa).hom) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T)))))) ⊗≫
      ((ai) ◁ ((lunitInv ((r ⊗ Y) ⊗ T)) ◁ (((blockInterchange S aa).inv) ▷ (assoc z₁ z₂ (r ⊗ Y ⊗ T))))) ⊗≫
      ((ai) ◁ (((lunitInvNaturality aa).inv) ▷ ((S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T)))) ⊗≫
      (((assocCounit r Y T).hom) ▷ (lunitInv (r ⊗ Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ Y ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ Y ⊗ T))) ⊗≫
      𝟙 (E3) := by
  rw [sh_map₂_hom_inv]
  simp only [Category.id_comp]
  rw [Iso.hom_inv_id, Iso.hom_inv_id, Iso.hom_inv_id, Iso.hom_inv_id, Iso.hom_inv_id]
  simp only [Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight, whiskerLeft_hom_inv]
  rw [← whiskerLeft_comp, sh_map₂_hom_inv, whiskerLeft_id]
  simp only [Category.id_comp, whiskerLeft_hom_inv, whiskerLeft_id, id_whiskerRight]
  bicategory
end Letters

end

end MonoidalBicategory

end Cattrace
