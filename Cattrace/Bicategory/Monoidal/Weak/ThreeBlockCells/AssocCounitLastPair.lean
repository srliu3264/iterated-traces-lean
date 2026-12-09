import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# A counit pair carried through the two last-slot squares of `a` (brick for R4a, the F2 region)

STATEMENT by G1 hand LA (2026-11-18, 07:4xZ), typechecked with `sorry`; the proof is a text-protocol item (RB). The counit twin of BB's
`k16Gen_unit_pair` (SquareMateBricks): for a letter `E : V ⟶ V'` in the last slot, the counit `ε_{X,Y,V'}` inserted (inverted) BEHIND the letter
`U_X ⊗ (U_Y ⊗ E)`, then the letter carried past `a•_{X,Y,V'}` by the last-slot a•-square `assocInvNatLast X Y E` and past `a_{X,Y,V'}` by the
last-slot a-square `k16Gen X Y E` (= `assocNat⁻¹ (U_X, U_Y, E)` with `tensorIdLeft`), equals the counit `ε_{X,Y,V}` inserted (inverted) IN FRONT
of the letter. Proof in words: the a•-square is the mate of the a-square (`assocInvNat_symm_eq_vmate_weak`, AssocInvNatSymmVmateWeak; the
demate pattern of `assocNat_assocInv_first_demate`): written so, `assocInvNatLast X Y E` is `ε⁻¹_{X,Y,V}` in front, `assocNat (𝟙 X) (𝟙 Y) E`
under `a• ◁ − ▷ a•`, `η⁻¹_{X,Y,V'}` behind (with `tensorIdLeft` passed through the whiskers); then `k16Gen⁻¹ = assocNat` (its own `tensorIdLeft`
cancels the other) and the inner `a ⊙ a•` pair closes by the triangle `assocCounit_inv_assocUnit_inv_right X Y V'` against `ε⁻¹_{X,Y,V'}`,
leaving `ε⁻¹_{X,Y,V}` in front of the letter.
USE in R4a (hand LA): the left side L⁵ (TailPentagonPairY4K atoms 3, 4, 9, 10 — `ε⁻¹_{X',Bx,K}`, `assocInvNatLast X' Bx (assoc Y Z' Z)`,
`tensorIdLeft⁻¹`, `assocNat (𝟙 X') (𝟙 Bx) (assoc Y Z' Z)`) is the single counit `ε⁻¹_{X',Bx,W}` after the letter `U_{X'} ⊗ (U_{Bx} ⊗ a_{Y,Z',Z})`,
with `X := X'`, `Y := X ⊗ Y'`, `E := assoc Y Z' Z` (`V := (Y ⊗ Z') ⊗ Z`, `V' := Y ⊗ (Z' ⊗ Z)`) — the form the right side's `pentRev` borrows take.
Namespace `Cattrace.MonoidalBicategory`, weak class.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **A counit pair through the two last-slot squares of `a`**: for `E : V ⟶ V'`, `ε⁻¹_{X,Y,V'}` inserted behind `U_X ⊗ (U_Y ⊗ E)`, the letter carried
past `a•_{X,Y,V'}` by `assocInvNatLast X Y E` and past `a_{X,Y,V'}` by `k16Gen X Y E`, equals `ε⁻¹_{X,Y,V}` inserted in front of the letter. -/
theorem assocCounit_inv_last_pair (X Y : B) {V V' : B} (E : V ⟶ V') :
    (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv ⊗≫
        (assocInvNatLast X Y E).hom ▷ assoc X Y V' ⊗≫
        assocInv X Y V ◁ (k16Gen X Y E).inv ⊗≫ 𝟙 _ :
        𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E) ⟶ assocInv X Y V ≫ assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) =
      (𝟙 _ ⊗≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗≫ 𝟙 _ :
        𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E) ⟶ assocInv X Y V ≫ assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) := by
  -- the a•-square as the inverse of the vertical mate of the a-square (`assocInvNat_symm_eq_vmate_weak`, `vmate_inv`)
  have hm : (assocInvNat (𝟙 X) (𝟙 Y) E).hom =
      ((λ_ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))).inv ≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ (α_ (assocInv X Y V) (assoc X Y V) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))).hom ≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).inv ≫
          (α_ (assocInv X Y V) ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E) (assoc X Y V')).inv) ▷ assocInv X Y V' ≫
        (α_ (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) (assoc X Y V') (assocInv X Y V')).hom ≫ (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ (assocUnit X Y V').inv ≫ (ρ_ (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E))).hom := by
    rw [← Iso.symm_inv (assocInvNat (𝟙 X) (𝟙 Y) E), assocInvNat_symm_eq_vmate_weak, vmate_inv, Iso.symm_hom]
  calc (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv ⊗≫ (assocInvNatLast X Y E).hom ▷ assoc X Y V' ⊗≫ assocInv X Y V ◁ (k16Gen X Y E).inv ⊗≫ 𝟙 _ :
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⟶ assocInv X Y V ≫ assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)))
      = 𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv ⊗≫ (assocInvNat (𝟙 X) (𝟙 Y) E).hom ▷ assoc X Y V' ⊗≫
          assocInv X Y V ◁ (((tensorIdLeft X Y E).hom ▷ assoc X Y V' ≫ (tensorIdLeft X Y E).inv ▷ assoc X Y V') ≫ (assocNat (𝟙 X) (𝟙 Y) E).hom) ⊗≫ 𝟙 _ := by
        simp only [assocInvNatLast, k16Gen, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv ⊗≫ (assocInvNat (𝟙 X) (𝟙 Y) E).hom ▷ assoc X Y V' ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    -- the mate opened: `ε⁻¹_V` in front, `N⁻¹` under `a• ◁ − ▷ a•`, `η⁻¹_V'` behind
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv) ≫ (assocCounit X Y V).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ (assocInv X Y V' ≫ assoc X Y V'))) ⊗≫
          assocInv X Y V ◁ ((assocNat (𝟙 X) (𝟙 Y) E).inv ▷ (assocInv X Y V' ≫ assoc X Y V')) ⊗≫ (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ ((assocUnit X Y V').inv ▷ assoc X Y V') ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        rw [hm]; bicategory
    -- `ε⁻¹_V'` past `ε⁻¹_V` and past `N⁻¹` (two interchanges)
    _ = 𝟙 _ ⊗≫ ((assocCounit X Y V).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ 𝟙 _) ≫ (assocInv X Y V ≫ assoc X Y V) ◁ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv)) ⊗≫
          assocInv X Y V ◁ ((assocNat (𝟙 X) (𝟙 Y) E).inv ▷ (assocInv X Y V' ≫ assoc X Y V')) ⊗≫ (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ ((assocUnit X Y V').inv ▷ assoc X Y V') ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocCounit X Y V).inv ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (assocCounit X Y V').inv)]
    _ = 𝟙 _ ⊗≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗≫ assocInv X Y V ◁ ((assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ◁ (assocCounit X Y V').inv ≫ (assocNat (𝟙 X) (𝟙 Y) E).inv ▷ (assocInv X Y V' ≫ assoc X Y V')) ⊗≫
          (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ ((assocUnit X Y V').inv ▷ assoc X Y V') ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗≫ assocInv X Y V ◁ ((assocNat (𝟙 X) (𝟙 Y) E).inv ▷ 𝟙 _ ≫ (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E) ≫ assoc X Y V') ◁ (assocCounit X Y V').inv) ⊗≫
          (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ ((assocUnit X Y V').inv ▷ assoc X Y V') ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocNat (𝟙 X) (𝟙 Y) E).inv (assocCounit X Y V').inv]
    -- the right zigzag of `a• ⊣ a` at `V'` closes `a ⊙ a•`
    _ = 𝟙 _ ⊗≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).inv ⊗≫
          (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ (assoc X Y V' ◁ (assocCounit X Y V').inv ≫ (α_ (assoc X Y V') (assocInv X Y V') (assoc X Y V')).inv ≫ (assocUnit X Y V').inv ▷ assoc X Y V') ⊗≫
          assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗≫ assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).inv ⊗≫ (assocInv X Y V ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ E)) ◁ ((ρ_ (assoc X Y V')).hom ≫ (λ_ (assoc X Y V')).inv) ⊗≫
          assocInv X Y V ◁ (assocNat (𝟙 X) (𝟙 Y) E).hom ⊗≫ 𝟙 _ := by
        rw [assocCounit_inv_assocUnit_inv_right]
    _ = 𝟙 _ ⊗≫ (assocCounit X Y V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗≫ assocInv X Y V ◁ ((assocNat (𝟙 X) (𝟙 Y) E).inv ≫ (assocNat (𝟙 X) (𝟙 Y) E).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]; bicategory

end Cattrace.MonoidalBicategory
