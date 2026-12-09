import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsC1B
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR

/-! # XiRT1OpenDefs — the A side of the opening square `xrs_T1_open` (F1_SPEC.md §1 row T1_open; G3 a36fb8 with a3502, 2026-10-27)

Stations: `g1eRAOpen46` (the A word `gamma1SlotRNA Z₁'` with the slot opened into `C5 ⊙ E6` by `g1eRAOp46A`; its braid letters before the slot
are Π₁^A = `beta1 ⊙ s8a` — `xrs_c1W0 d q` lifted, the pair (1 2) created by C5 at the slot instead of idle on the left), then the Compare cells
on the opened word: `xrs_openCmp1` (Compare1A1 ≪≫ (Compare1B1 ≪≫ Compare1B2)⁻¹ on Π₁^A → Π₁^B = G2a ⊙ G2b ⊙ c1, `gamma1SlotRXi`'s first half with
`C5 ⊙ E6 ⊙ Π₂^A ⊙ SINKS` as the right context), `xrs_openCmp2` (Compare2A1 ≪≫ Compare2B1⁻¹ on Π₂^A → Π₂^B = c2 ⊙ G1, the second half with
`C5 ⊙ E6` as one more left context). The words `xrs_openW1`, `xrs_openB₀` are the opened A word after each (the B word's factors G2a G2b c1 and
c2 G1 in `g1rBWord22`'s bracketing, so that the B-side bricks read them). The B end — `c1 ⊙ C5 ⊙ E6 ⊙ c2 → U_{A*} ⊗ (C5 ⊙ E6)`, the opened
conjugated slot (`conjSlotOpen`'s ν(4,3) with c1 against the opened box) — is a3502's `xrs_openConj : xrs_openB₀ ≅ g1eRBOpen16`;
`xrs_openXi := xrs_openCmp1 ≪≫ xrs_openCmp2 ≪≫ xrs_openConj`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

noncomputable section

/-- The opened A word after the Compare1 cells: `Cc E8 C1 Eb M N P, G2a G2b c1, C5 E6, s8b jEb t1 t2 t3, C7 Ed C2 Ca`. -/
abbrev xrs_openW1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫
    (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) ≫
    ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫
    (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫
    d.coevDual

/-- The opened A word after the Compare1 and Compare2 cells: `Cc E8 C1 Eb M N P, G2a G2b c1, C5 E6, c2 G1, C7 Ed C2 Ca`. -/
abbrev xrs_openB₀ (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫
    (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) ≫
    ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫
    (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫
    d.coevDual

/-- Compare1 on the opened A word: `gamma1SlotRXi`'s first half (`slotBraidCompatR1` between the regroupings `gamma1SlotRPiA1_eq`,
`gamma1SlotRPiB1_eq`), the right context `C5 ⊙ E6 ⊙ Π₂^A ⊙ SINKS` inferred. -/
def xrs_openCmp1 (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eRAOpen46 d M N P ≅ xrs_openW1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (((α_ _ _ _).symm ≪≫ whiskerRightIso (gamma1SlotRPiA1_eq d ≪≫ slotBraidCompatR1 d ≪≫ (gamma1SlotRPiB1_eq d).symm) _ ≪≫
      (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))

/-- Compare2 on the opened A word: `gamma1SlotRXi`'s second half under one more left context (the two opened factors `C5`, `E6`). -/
def xrs_openCmp2 (d : TwoDualizableData A) (M N P : A ⟶ A) : xrs_openW1 d M N P ≅ xrs_openB₀ d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (gamma1SlotRPiA2_eq d ≪≫ slotBraidCompatR2 d ≪≫ (gamma1SlotRPiB2_eq d).symm) _ ≪≫ α_ _ _ _)))))))))))))

/-- The Compare cells on the opened A word (A side of `xrs_openXi`): Compare1 then Compare2, `g1eRAOpen46 ≅ xrs_openB₀`. -/
def xrs_openCmp (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eRAOpen46 d M N P ≅ xrs_openB₀ d M N P :=
  xrs_openCmp1 d M N P ≪≫ xrs_openCmp2 d M N P

/-- The slot of the B word `gamma1SlotRNB Z₁'` opened in place into `C5 ⊙ E6` (the same cell as `g1eRAOp46A`'s slot factor, under the ten
factors `SRC' BOXES G2a G2b c1`): `gamma1SlotRNB Z₁' ≅ xrs_openB₀`. -/
def xrs_t1_openB (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1SlotRNB d M N P (gamma1SlotRZ1 d) ≅ xrs_openB₀ d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A
      (slotBoxLower d.T (d.dual ⊗ (d.dual ⊗ A)) ≪≫ d.lowerTriangleOpen (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _)))))))))))

end

end TwoDualizableData
end Cattrace
