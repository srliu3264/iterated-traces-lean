import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Glue1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Glue2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Glue3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Glue4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Glue5

/-! # The source block law (SH), generic (`sh_core`)

A part module of the generic source block law (SH) `sh_core` (`SlotUnitForms.SrcBlockLaw`): generic data `(z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)`; `E(X) = L•_X ⊙ (S ⊗ U_X) ⊙ a_{z₁,z₂,X}` is the source event at the rest `X`; (SH) compares the two regroupings of `E` from the rest `r` to the rest `r ⊗ (Y ⊗ T)`, via `r ⊗ Y` on the left and directly on the right. Every statement is an equation of 2-cells in `⊗≫` normal form between pinned endpoints. Statements frozen by G4 (split-statements file 939a44df…); the right side of (SH) is the instance `(A, A*, d.coev, A, A*, R)` for `TwoDualizableData.lowerOpen_srcBlock` (G3, a1c63).

Hub: `sh_core` from the letter laws `sh_L` (G1 A), `sh_S` (G2), `sh_A` (G1 A) and the glue `Glue1`-`Glue5` (G4). `TwoDualizableData.lowerOpen_srcBlock d R` (`LowerOpenUnnest`) is `by unfold srcRegroupSplit slotSrcEventUnnest; exact sh_core A d.dual d.coev A d.dual R`. -/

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

/-- The glue of (SH) at the level of `hom`s: the 18 steps of `SrcBlockLaw.Glue1`-`Glue5` chained. -/
theorem sh_glue_core :
    (whiskerLeftIso ai (whiskerRightIso (tensorRightComp (Pl ⊗ₘ 𝟙 Y) ΦY T ≪≫ trWhisk (srcRegroup S r Y ≪≫ whiskerRightIso (brkY) ΦY).symm T) Ψ) ≪≫ (Iso.refl (ai ≫ (E1 ⊗ₘ 𝟙 T) ≫ Ψ) ≪⊗≫ whiskerLeftIso ai (whiskerRightIso (srcRegroup S (r ⊗ Y) T).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ≪⊗≫ whiskerLeftIso ai (srcBottomPast S aa).symm ≪⊗≫ whiskerRightIso (assocCounit r Y T) E3 ≪⊗≫ Iso.refl E3)).hom = (Iso.refl (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T)) ≫ Ψ) ≪⊗≫ whiskerLeftIso (ai ≫ ((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) (nestAssoc z₁ z₂ r Y T) ≪⊗≫ whiskerRightIso (slotBoxLower' (y₂ := Y) Pl T) ΦYT ≪⊗≫ (srcRegroup S r (Y ⊗ T) ≪≫ whiskerRightIso (brkYT) ΦYT).symm ≪⊗≫ Iso.refl E3).hom :=
  (sh_glue1 z₁ z₂ S r Y T).trans ( (sh_glue2 z₁ z₂ S r Y T).trans ( (sh_glue3 z₁ z₂ S r Y T).trans ( (sh_glue4 z₁ z₂ S r Y T).trans ( (sh_glue5 z₁ z₂ S r Y T).trans ( (sh_glue6 z₁ z₂ S r Y T).trans ( (sh_glue7 z₁ z₂ S r Y T).trans ( (sh_glue8 z₁ z₂ S r Y T).trans ( (sh_glue9 z₁ z₂ S r Y T).trans ( (sh_glue10 z₁ z₂ S r Y T).trans ( (sh_glue11 z₁ z₂ S r Y T).trans ( (sh_glue12 z₁ z₂ S r Y T).trans ((sh_glue17 z₁ z₂ S r Y T).trans ((sh_glue16 z₁ z₂ S r Y T).symm.trans ((sh_glue15 z₁ z₂ S r Y T).symm.trans ((sh_glue14 z₁ z₂ S r Y T).symm.trans ((sh_glue13 z₁ z₂ S r Y T).symm.trans (sh_glueK0 z₁ z₂ S r Y T).symm))))))))))))))))

/-- **(SH) for a generic source — the statement the G4 worker assembles from `sh_L`, `sh_S`, `sh_A` (frozen text).**
`lowerOpen_srcBlock d R` is the instance `(z₁, z₂, S, r, Y, T) = (A, A*, d.coev, A, A*, R)` after `unfold srcRegroupSplit slotSrcEventUnnest`:
`srcRegroupSplit X = srcRegroup coev A X ≪≫ whiskerRightIso brkX ΦX` and the second factor of the left side is `slotSrcEventUnnest R`
unfolded. The upper source block at `(A*, A, coevDual)` with the same strand/rest pattern is the instance `(A*, A, d.coevDual, r, Y, T)`. -/
theorem sh_core :
    whiskerLeftIso ai
        (whiskerRightIso (tensorRightComp (Pl ⊗ₘ 𝟙 Y) ΦY T ≪≫
          trWhisk (srcRegroup S r Y ≪≫ whiskerRightIso (brkY) ΦY).symm T) Ψ) ≪≫
      (Iso.refl (ai ≫ (E1 ⊗ₘ 𝟙 T) ≫ Ψ) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso (srcRegroup S (r ⊗ Y) T).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aa))) ≪⊗≫
        whiskerLeftIso ai (srcBottomPast S aa).symm ≪⊗≫
        whiskerRightIso (assocCounit r Y T) E3 ≪⊗≫ Iso.refl E3) =
    Iso.refl (ai ≫ (((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (ΦY ⊗ₘ 𝟙 T)) ≫ Ψ) ≪⊗≫
      whiskerLeftIso (ai ≫ ((Pl ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) (nestAssoc z₁ z₂ r Y T) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := Y) Pl T) ΦYT ≪⊗≫
      (srcRegroup S r (Y ⊗ T) ≪≫ whiskerRightIso (brkYT) ΦYT).symm ≪⊗≫ Iso.refl E3 :=
  Iso.ext (sh_glue_core z₁ z₂ S r Y T)
end Letters

end

end MonoidalBicategory

end Cattrace
