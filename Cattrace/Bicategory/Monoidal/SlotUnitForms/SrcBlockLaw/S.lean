import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw.Defs

/-! # The source block law (SH): the `S` letter

A part module of the generic source block law (SH) `sh_core` (`SlotUnitForms.SrcBlockLaw`): generic data `(z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y T : B)`; `E(X) = L•_X ⊙ (S ⊗ U_X) ⊙ a_{z₁,z₂,X}` is the source event at the rest `X`; (SH) compares the two regroupings of `E` from the rest `r` to the rest `r ⊗ (Y ⊗ T)`, via `r ⊗ Y` on the left and directly on the right. Every statement is an equation of 2-cells in `⊗≫` normal form between pinned endpoints. Statements frozen by G4 (split-statements file 939a44df…); the right side of (SH) is the instance `(A, A*, d.coev, A, A*, R)` for `TwoDualizableData.lowerOpen_srcBlock` (G3, a1c63).

`sh_S z₁ z₂ S r Y T`: the `S` letter, the pentagonator's modification axiom at `(S, U_r, U_Y, U_T)` in the `a•`-form: the instance of G2's `pentNat_sletter_aInv` (`PentNatSletter`, landed 20261026T183934-G2-4130933) at `(I, z₁ ⊗ z₂, S)`; `sh_pent = st_pent` by `rfl`. -/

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

/-- **(sh_S) The `S` letter: the pentagonator's modification axiom at `(S, U_r, U_Y, U_T)` in the `a•`-form.** Left: `S` crosses
`a•_{I,r,Y} ⊗ U_T` (`assocInvNat S U_r U_Y` backwards under `− ⊗ U_T`, the unit constraint `tensorIdRight S r Y`), then `a•_{I,r⊗Y,T}`
(`assocInvNat S U_{r⊗Y} U_T` backwards, `tensorIdRight S (r⊗Y) T`), then the two `a•` it has crossed turn into the three of the
target by `sh_pent zz r Y T`. Right: `sh_pent I r Y T` first, then `S ⊗ U_r` crosses `a•_{I⊗r,Y,T}` (`assocInvNat (S ⊗ U_r) U_Y U_T`
backwards, `tensorIdRight (S ⊗ U_r) Y T`), `S` crosses `a•_{I,r,Y⊗T}` (`assocInvNat S U_r U_{Y⊗T}` backwards, `tensorIdRight S r (Y⊗T)`),
and `S ⊗ U` crosses `U_I ⊗ a_{r,Y,T}` (`blockInterchange S a_{r,Y,T}`). Route: `pentagonator_naturality S (𝟙 r) (𝟙 Y) (𝟙 T)` (Basic) with
`pentSrcNat`/`pentTgtNat` in their square forms (`sletterIII_src_eq`, `sletterIII_tgt_eq`, `stageIII_sletter` of JumpSquares: `assocNat S U U`,
`assocNat S (U⊗U) U`, `whiskerNatLeft S (assocNat U U U)` = `blockInterchange` with the unit constraints by `whiskerNatLeft_assocNat_id`;
`assocNat (S⊗U) U U`, `assocNat S U (U⊗U)`), each `a`-naturality mated to the `a•`-naturality (`assocInvNat_inv_eq`), the pentagonator
mated to `sh_pent` (`pentMate₃_demate`, `sh_pent`'s definition). -/
theorem sh_S :
    𝟙 (assocInv I (r ⊗ Y) T ≫ (assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
      assocInv I (r ⊗ Y) T ◁ (tensorRightComp (assocInv I r Y) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ⊗≫
      assocInv I (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat S (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ⊗≫
      assocInv I (r ⊗ Y) T ◁ (tensorFun B).map₂ (((tensorIdRight S r Y).hom ▷ assocInv zz r Y) ×ₘ 𝟙 (𝟙 T)) ⊗≫
      assocInv I (r ⊗ Y) T ◁ (tensorRightComp (S ⊗ₘ 𝟙 (r ⊗ Y)) (assocInv zz r Y) T).inv ⊗≫
      (assocInvNat S (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (assocInv zz r Y ⊗ₘ 𝟙 T) ⊗≫
      (tensorIdRight S (r ⊗ Y) T).hom ▷ (assocInv zz (r ⊗ Y) T ≫ (assocInv zz r Y ⊗ₘ 𝟙 T)) ⊗≫
      (S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (sh_pent zz r Y T).hom ⊗≫
      𝟙 ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T) =
    𝟙 (assocInv I (r ⊗ Y) T ≫ (assocInv I r Y ⊗ₘ 𝟙 T) ≫ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
      (sh_pent I r Y T).hom ▷ (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
      ((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ (assocInvNat (S ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ⊗≫
      ((𝟙 I ⊗ₘ aa) ≫ assocInv I r (Y ⊗ T)) ◁ ((tensorIdRight (S ⊗ₘ 𝟙 r) Y T).hom ▷ assocInv (zz ⊗ r) Y T) ⊗≫
      (𝟙 I ⊗ₘ aa) ◁ ((assocInvNat S (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ assocInv (zz ⊗ r) Y T) ⊗≫
      (𝟙 I ⊗ₘ aa) ◁ (((tensorIdRight S r (Y ⊗ T)).hom ▷ assocInv zz r (Y ⊗ T)) ▷ assocInv (zz ⊗ r) Y T) ⊗≫
      (blockInterchange S aa).hom ▷ (assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T) ⊗≫
      𝟙 ((S ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 zz ⊗ₘ aa) ≫ assocInv zz r (Y ⊗ T) ≫ assocInv (zz ⊗ r) Y T) := by
  exact pentNat_sletter_aInv S r Y T
end Letters

end

end MonoidalBicategory

end Cattrace
