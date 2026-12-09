import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.SlotGenericCells

/-!
# `lem_left_composite_core_reduction`, part (R2a): the hand tail `Ψ⁰` as explicit cells

The slot-generic reading of the tail of `θ2` (`lem_compare_3_shadows_pentagon` step 8's `Ψ⁰`; G1's `str0_cells.md` rows A1-C21):
the suffix isomorphisms `lcrKappaTail` (phase A, `(k8) … (k20)`), `lcrSigmaTail` (`s2`, `cyclicShiftBraid`, `s4`), `lcrTailC1`
(`(k6)⁻¹`), `lcrTailC2` (`(k4)⁻¹ … (k1)⁻¹`) — the library's cells re-whiskered without the prefix `L•_I ⊙ (C ⊗ C)` of `kappaLower`,
`sigmaLower` — the tail `lcrTail Λ Z : Λ ⊙ R•_{X'} ⊙ (Z ⊗ C_1) ⊙ W⁰ ⟶ Λ ⊙ Z ⊙ Pi'` at a prefix `Λ` and a slot content `Z` (eight
blocks: the four suffix cells and the four cells at the slot, `R•_{X'} ≅ L•_{X'} ⊙ b_{I,X'}`, `b_{(Z,C_1)}⁻¹`, the tensorator `(k7)⁻¹`,
`L•_{(Z)}`), `str0 = lcrStr0 = lcrTail W₊ (𝟙 X)` on G1's frame `openFrameG1 (𝟙 X)`, `λ_esh`'s `[G2]-[G6]` (`lcrLambdaTail`) and
`lcrHand = str0 ; [G2]-[G6]`, the left-hand side of `lem_left_composite_closed_core`. Phase A as a `SlotCell` (`lcrPsiA`, kind (α)).
All words inside the tail are in the atoms of `lowerDatum d`; the frames of G1 (`openFrameG1`, `pentLWplus`) are met by `≫` (defeq).
PLAN.md §1.2-1.4, §2.1, §7.9, §7.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N : A ⟶ A)

/-- `W⁰(M, N)` in the atoms of `lowerDatum d` (`openW0 d M N` up to `rfl`). -/
abbrev lcrW0 : (A ⊗ (lowerDatum d).dual) ⊗ (A ⊗ (lowerDatum d).dual) ⟶ unitObj B :=
  assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev

/-- The necklace tail `((N ⊗ U) ⊗ (M ⊗ U)) ⊙ P_{A,A} ⊙ (E ⊗ E) ⊙ L_I` (`necklaceLower` without `L•_I ⊙ (C ⊗ C)`). -/
abbrev lcrNeck : (A ⊗ (lowerDatum d).dual) ⊗ (A ⊗ (lowerDatum d).dual) ⟶ unitObj B :=
  ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual)) ≫ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B)

/-- Phase A as a 2-cell on the suffix: `(k8) … (k20)` of `kappaLower (M, N)` without the prefix (G1's rows A1-A13). -/
def lcrKappaTail : lcrW0 d M N ≅ lcrNeck d M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (ShadowDatum.k8 (lowerDatum d) (lowerDatum d) M)
        ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual)
            (whiskerLeftIso ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual)
              (whiskerRightIso (ShadowDatum.k9 (lowerDatum d) N) (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual)
            (whiskerRightIso (ShadowDatum.k10 (lowerDatum d) (lowerDatum d) N)
              ((runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerRightIso (ShadowDatum.k11 (lowerDatum d) (lowerDatum d) N)
            (((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
              braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerRightIso (ShadowDatum.k12 (lowerDatum d) (lowerDatum d) N)
          ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
            (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫
    whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 (lowerDatum d).dual) (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerRightIso (ShadowDatum.k14 (lowerDatum d) (lowerDatum d)) (lowerDatum d).ev)) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (braid ((A ⊗ (lowerDatum d).dual) ⊗ A) (lowerDatum d).dual)
            (whiskerRightIso (pentagonInvPair (lowerDatum d).dual A (lowerDatum d).dual A)
              ((𝟙 (lowerDatum d).dual ⊗ₘ (𝟙 A ⊗ₘ (lowerDatum d).ev)) ≫ (𝟙 (lowerDatum d).dual ⊗ₘ runit A) ≫ (lowerDatum d).ev)))) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (braid ((A ⊗ (lowerDatum d).dual) ⊗ A) (lowerDatum d).dual)
            (whiskerLeftIso (assocInv (lowerDatum d).dual (A ⊗ (lowerDatum d).dual) A)
              (whiskerLeftIso (assocInv (lowerDatum d).dual A (lowerDatum d).dual ⊗ₘ 𝟙 A)
                (whiskerLeftIso (assoc ((lowerDatum d).dual ⊗ A) (lowerDatum d).dual A)
                  (whiskerRightIso (ShadowDatum.k16 (lowerDatum d) (lowerDatum d))
                    ((𝟙 (lowerDatum d).dual ⊗ₘ runit A) ≫ (lowerDatum d).ev))))))) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (braid ((A ⊗ (lowerDatum d).dual) ⊗ A) (lowerDatum d).dual)
            (whiskerLeftIso (assocInv (lowerDatum d).dual (A ⊗ (lowerDatum d).dual) A)
              (whiskerLeftIso (assocInv (lowerDatum d).dual A (lowerDatum d).dual ⊗ₘ 𝟙 A)
                (whiskerLeftIso (assoc ((lowerDatum d).dual ⊗ A) (lowerDatum d).dual A)
                  (whiskerLeftIso (𝟙 ((lowerDatum d).dual ⊗ A) ⊗ₘ (lowerDatum d).ev)
                    (whiskerRightIso (rightTwoUnitor (lowerDatum d).dual A).symm (lowerDatum d).ev))))))) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (braid ((A ⊗ (lowerDatum d).dual) ⊗ A) (lowerDatum d).dual)
            (whiskerLeftIso (assocInv (lowerDatum d).dual (A ⊗ (lowerDatum d).dual) A)
              (whiskerLeftIso (assocInv (lowerDatum d).dual A (lowerDatum d).dual ⊗ₘ 𝟙 A)
                (whiskerLeftIso (assoc ((lowerDatum d).dual ⊗ A) (lowerDatum d).dual A)
                  (whiskerLeftIso (𝟙 ((lowerDatum d).dual ⊗ A) ⊗ₘ (lowerDatum d).ev) (ShadowDatum.k18 (lowerDatum d)))))))) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (braid ((A ⊗ (lowerDatum d).dual) ⊗ A) (lowerDatum d).dual)
            (whiskerLeftIso (assocInv (lowerDatum d).dual (A ⊗ (lowerDatum d).dual) A)
              (whiskerLeftIso (assocInv (lowerDatum d).dual A (lowerDatum d).dual ⊗ₘ 𝟙 A)
                (whiskerLeftIso (assoc ((lowerDatum d).dual ⊗ A) (lowerDatum d).dual A)
                  (whiskerRightIso (unitBlockMerge (lowerDatum d).ev (lowerDatum d).ev) (runit (unitObj B)))))))) ≪⊗≫
    whiskerLeftIso ((N ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (M ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual)
          (whiskerLeftIso (braid ((A ⊗ (lowerDatum d).dual) ⊗ A) (lowerDatum d).dual)
            (whiskerLeftIso (assocInv (lowerDatum d).dual (A ⊗ (lowerDatum d).dual) A)
              (whiskerLeftIso (assocInv (lowerDatum d).dual A (lowerDatum d).dual ⊗ₘ 𝟙 A)
                (whiskerLeftIso (assoc ((lowerDatum d).dual ⊗ A) (lowerDatum d).dual A)
                  (whiskerLeftIso ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) unitorsAgreeIso.symm)))))) ≪⊗≫
    Iso.refl _

/-- Phase B (B2-B4) as a 2-cell on the suffix after the crossed pairs: `s2`, `cyclicShiftBraid`, `s4` (G1's rows B2-B4). -/
def lcrSigmaTail : braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ≫ lcrNeck d M N ≅ lcrNeck d N M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M N)
        (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerRightIso (cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual)
          (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N ⊗ₘ 𝟙 (lowerDatum d).dual))
        (whiskerLeftIso (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual) (ShadowDatum.s4 (lowerDatum d) (lowerDatum d))) ≪⊗≫
    Iso.refl _

/-- Phase C, rows C15: `(k6)⁻¹` of `kappaLower (N, M)` on the suffix after `U_I ⊗ Z`. -/
def lcrTailC1 :
    ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ≫ lcrW0 d N M ≅
      assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev :=
  (Iso.refl _ ≪⊗≫
    whiskerRightIso (ShadowDatum.k6 (lowerDatum d) (lowerDatum d))
        (((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    Iso.refl _).symm

/-- Phase C, rows C17-C20: `(k4)⁻¹ … (k1)⁻¹` of `kappaLower (N, M)` on the suffix after the bare slot. -/
def lcrTailC2 :
    lunitInv (A ⊗ (lowerDatum d).dual) ≫ assocInv (unitObj B) A (lowerDatum d).dual ≫
        (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev ≅
      ((N ≫ ((lowerDatum d).T ≫ M)) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) :=
  (Iso.refl _ ≪⊗≫
    whiskerRightIso (ShadowDatum.k1 (lowerDatum d) (lowerDatum d) N M) (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    whiskerRightIso (ShadowDatum.k2 (lowerDatum d) N)
      ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    whiskerLeftIso (lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual) (whiskerRightIso (ShadowDatum.k3 (lowerDatum d) (lowerDatum d) N)
      ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫
    whiskerRightIso (lunitInvTensor A (lowerDatum d).dual)
      ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    Iso.refl _).symm

/-- Phase A as a slot-generic cell on the frame `slotFrameW C_1 W⁰`: the (α) constructor, the component at `Z` being
the suffix cell under `R•_{X'} ⊙ (Z ⊗ C_1)`. -/
def lcrPsiA :
    SlotCell (slotFrameW (lowerDatum d).coev (lcrW0 d M N)) (slotFrameW (lowerDatum d).coev (lcrNeck d M N)) :=
  (SlotCell.const (SlotContext.tensorRightCtx (lowerDatum d).coev (A ⊗ (lowerDatum d).dual))
    (lcrKappaTail d M N).hom).precompose runitInvPrefix

/-- The component of the phase-A slot cell at `Z` is the suffix cell whiskered under `R•_{X'} ⊙ (Z ⊗ C_1)`, by `rfl`
(the designer's check of PLAN.md §7.5). -/
theorem lcrPsiA_app {X' : B} (Z : X' ⟶ A ⊗ (lowerDatum d).dual) :
    (lcrPsiA d M N).app Z = runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom) := rfl


/-- `Pi' = X_{N ⊙ T ⊙ M} ⊙ b ⊙ E_6` in the atoms of `lowerDatum d`: the fixed suffix of the frame `𝔙(Z) = Λ ⊙ Z ⊙ Pi'`. -/
abbrev lcrPi : A ⊗ (lowerDatum d).dual ⟶ unitObj B :=
  ((N ≫ ((lowerDatum d).T ≫ M)) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)

section Tail
variable {X' : B} (Λ : unitObj B ⟶ X') (Z : X' ⟶ A ⊗ (lowerDatum d).dual)

/-- **The hand tail `Ψ⁰_{Λ,Z}`** (G1's rows A1-C21 read with the slot content `Z` in the frame `Λ ⊙ R•_{X'} ⊙ (Z ⊗ C_1) ⊙ W⁰`):
phase A on the suffix; `s1` at the slot (`R• ≅ L• ⊙ b_{I,X'}`, then `b_{(Z,C_1)}⁻¹`); phases B, C1-C13 on the suffix; `(k7)⁻¹` at the
slot (the tensorator); `(k6)⁻¹` on the suffix; `(k5)⁻¹` at the slot (`L•_{(Z)}`); `(k4)⁻¹ … (k1)⁻¹` on the suffix. -/
noncomputable def lcrTail :
    Λ ≫ runitInv X' ≫ (Z ⊗ₘ (lowerDatum d).coev) ≫ lcrW0 d M N ⟶ Λ ≫ Z ≫ lcrPi d M N :=
  Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)) ⊗≫
  Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N)) ⊗≫
  Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N)) ⊗≫
  Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom)) ⊗≫
  Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N M)) ⊗≫
  Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N).hom)) ⊗≫
  Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ⊗≫
  Λ ◁ (Z ◁ (lcrTailC2 d M N).hom) ⊗≫
  𝟙 (Λ ≫ Z ≫ lcrPi d M N)

end Tail

variable (P : A ⟶ A)

/-- `str0 = Ψ⁰_{W₊, 1_X}`, the hand straightening at the unit slot, on G1's frame `openFrameG1 (𝟙 X)`. -/
noncomputable def lcrStr0 : openFrameG1 d M N P (𝟙 (A ⊗ d.dual)) ⟶ pentLWplus d M N P ≫ 𝟙 (A ⊗ d.dual) ≫ lcrPi d M N :=
  lcrTail d M N (pentLWplus d M N P) (𝟙 (A ⊗ d.dual))

/-- `[G2]-[G6]` of `lambdaEsh f g`: the cells after the cancellation `P_C` (`λ_esh`'s text from its second `⊗≫`). -/
noncomputable def lcrLambdaTail (f g : A ⟶ A) :
    d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (𝟙 (A ⊗ d.dual) ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⟶
      d.esh.obj (f ≫ g) :=
  𝟙 _ ⊗≫
    d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
    d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g)).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
    d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫
    𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ≫ d.ev))

/-- `str0 ; [G2]-[G6]` with the re-bracketing between `𝔙(1)` and `λ_esh`'s word. -/
noncomputable def lcrHand : openFrameG1 d M N P (𝟙 (A ⊗ d.dual)) ⟶ d.esh.obj (P ≫ (N ≫ (d.T ≫ M))) :=
  lcrStr0 d M N P ≫ (α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom) ≫ lcrLambdaTail d P (N ≫ (d.T ≫ M))


end TwoDualizableData

end Cattrace
