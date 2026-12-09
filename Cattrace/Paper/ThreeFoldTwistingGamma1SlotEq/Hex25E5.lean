import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Mid
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnnestTower
import Cattrace.Bicategory.Monoidal.SlotUnitForms.NestCarryUnnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste

/-! # Block 25 of `gamma1Slot_eq`, E5' step 1: the primed regroup end `τ25ρc' = τ25ρ'`

From (C2) `nestCarry_srcAt_unnest_eq` (the slot carry of the right insertion through the nest after the un-nesting at the
top), the un-nesting tower with the nest letter `a` as passenger (`UnnestTower`), and the identification of the
bookkeeping cell `coh25ρ'` by `rebr_eq_cell`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The carry of the nest-letter `a_{A,A*,T}` through the regroup nest (the core of `κfg25`). -/
abbrev κcore25 (d : TwoDualizableData A) :=
  compNat (slotKappa d.dual (A ⊗ d.dual) (assoc A d.dual (d.dual ⊗ A)))
    (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (assoc A d.dual (d.dual ⊗ A))))

theorem κfg25_eq (d : TwoDualizableData A) :
    κfg25 d = tlWhisk A (κcore25 d ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
        (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) := rfl

/-- The pasted slot event of the grown regroup end at the level of `R' = (A* ⊗ (A ⊗ A*)) ⊗ Z`. -/
abbrev τR'25 (d : TwoDualizableData A) :=
  whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) d.evDual).symm)
      ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫
        srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≪≫
    (α_ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ riZ25 d) (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A))
      (srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫
    whiskerRightIso (tlComp₁₂ (d.dual ⊗ (A ⊗ d.dual)) (split25 d)).symm
      (srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≪≫
    compNat (slotKappa d.dual (A ⊗ d.dual) (t25 d)) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (t25 d)))

theorem τ25ρc'_core (d : TwoDualizableData A) :
    τ25ρc' d =
      whiskerLeftIso ((runitInv (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual))) ≫
          (𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
          (assoc A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
            (𝟙 A ⊗ₘ assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)))) (κfg25 d).symm ≪≫
        whiskerRightIso (unnestEdge A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) d.evDual
            (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)))
          (𝟙 A ⊗ₘ ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫
            srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫
        whiskerNatLeft (𝟙 A) (τR'25 d) := rfl

/-- **The level-`R'` identity of the grown regroup end** (from (C2)): the pasted core is the carry of the nest letter `a`
through the nest (`κcore25`), the (C2) right-hand side whiskered by `𝟙 ⊗ 𝟙 ⊗ 𝟙 ⊗ a`, and the bottom un-nesting of `split25`. -/
theorem τR'25_eq (d : TwoDualizableData A) :
    τR'25 d =
      ((runitInv ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ≫ (𝟙 ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc (d.dual ⊗ A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ◁ᵢ compNat (slotKappa d.dual (A ⊗ d.dual) (assoc A d.dual (d.dual ⊗ A))) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (assoc A d.dual (d.dual ⊗ A)))) ≪≫ (α_ ((runitInv ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ≫ (𝟙 ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc (d.dual ⊗ A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual ((A ⊗ d.dual) ⊗ d.dual ⊗ A))) (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))).symm ≪≫ (α_ (runitInv ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ≫ (𝟙 ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) (assoc (d.dual ⊗ A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) (srcNest d.dual A d.dual ((A ⊗ d.dual) ⊗ d.dual ⊗ A)) ≪≫ (runitInv ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ≫ (𝟙 ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ◁ᵢ (nestLettersCoh d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm ≪≫ (α_ (runitInv ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ≫ (𝟙 ((d.dual ⊗ A ⊗ d.dual) ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) (srcNest d.dual A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) (nestL d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A))).symm ≪≫ (srcBottomPastR d.evDual (srcNest d.dual A d.dual (A ⊗ d.dual))).symm ▷ᵢ nestL d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≪≫ α_ (srcNest d.dual A d.dual (A ⊗ d.dual)) (runitInv (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) (nestL d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ srcNest d.dual A d.dual (A ⊗ d.dual) ◁ᵢ (α_ (runitInv (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) (𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual) (nestL d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ (unnestStep d.dual (unnestStep A (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual))).symm)) ▷ᵢ (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ (assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))) (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ d.riZ25) (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≪≫ (assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))) ◁ᵢ (tensorLeftComp d.dual (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ d.riZ25) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≪≫ tlWhisk d.dual (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.riZ25) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≪≫ tlWhisk A (tensorLeftComp d.dual d.riZ25 (assoc A d.dual (d.dual ⊗ A))))) ≪≫ (assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))) ◁ᵢ (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual d.split25))).symm := by
  conv_lhs =>
    unfold τR'25
    rw [slotKappa_conj d.dual (A ⊗ d.dual) (split25 d), slotKappa_conj A d.dual (split25 d),
      ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_conj, compNat_conj_first, compNat_conj_middle]
    simp only [Iso.trans_assoc, whiskerRightIso_symm_self_assoc]
    rw [compNat_conj_last]
    simp only [Iso.trans_assoc, tlComp₁₂, Iso.trans_symm, Iso.symm_symm_eq, whiskerRightIso_trans',
      whiskerRightIso_self_symm_assoc, whiskerRightIso_symm_self_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc]
    rw [slotKappa_comp d.dual (A ⊗ d.dual) (riZ25 d) (assoc A d.dual (d.dual ⊗ A)),
      slotKappa_comp A d.dual (riZ25 d) (assoc A d.dual (d.dual ⊗ A)), tlComp₂₂_whiskerRight, tlComp₂₂_whiskerLeft, tlComp₂₂_squarePaste,
      compNat_conj_first, compNat_conj_middle]
    simp only [Iso.trans_assoc, tlComp₂₁, whiskerRightIso_trans', whiskerRightIso_self_symm_assoc,
      whiskerRightIso_symm_self_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc, tlWhisk_symm]
    rw [← whiskerLeftIso_trans', compNat_conj_last, compNat_squarePaste]
    simp only [tlComp₂₂_eq_whiskerNatLeft, Iso.trans_assoc]
    unfold squarePaste
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
    rw [whiskerRightIso_trans_assoc, ← whiskerLeftIso_whiskerRightIso_exchange_assoc,
      whiskerRightIso_comp_assoc_symm, whiskerRightIso_trans_assoc, nestCarry_srcAt_unnest_eq]

/-- The innermost level of `ref25g`: the un-nesting of `t25` under `A*` is the un-nesting `split25` of `t25` on `Z`, then
the un-nesting of the top insertion on `Z` with the letter `a_{A,A*,T}` as passenger. -/
theorem unnestStep_t25 (d : TwoDualizableData A) :
    unnestStep d.dual (topInsertUnnest' A d.dual d.evDual) =
      tlWhisk d.dual (split25 d) ≪≫
        withPassenger (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual) (assoc A d.dual (d.dual ⊗ A)) := by
  unfold unnestStep withPassenger tlComp₁₂ split25
  simp only [tlWhisk_trans, Iso.trans_assoc]

/-- `ref25g` is the four-level un-nesting tower over the `Z`-level un-nesting of `t25`. -/
theorem ref25g_eq_steps (d : TwoDualizableData A) :
    ref25g d = unnestStep A (unnestStep d.dual (unnestStep A (unnestStep d.dual
      (topInsertUnnest' A d.dual d.evDual)))) := by
  unfold ref25g unnestStep
  simp only [topInsertUnnest_eq]

/-- The nest letters of `nest25g` at `T` with the nest letter `a_{A,A*,T}` inside: the inner word of `nest25g`. -/
abbrev L₃25 (d : TwoDualizableData A) : (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ (d.dual ⊗ A) ⟶
    d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) :=
  assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫
    (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
      (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))

/-- The inner word of `L7g25`: the nest letters at `Z ⊗ T` with `a_{A,A*,T}` inside. -/
abbrev L₇25 (d : TwoDualizableData A) : (d.dual ⊗ (A ⊗ d.dual)) ⊗ ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ⟶
    d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) :=
  assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
    (𝟙 d.dual ⊗ₘ (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))

/-- The nest letters at `T` followed by the passenger `𝟙 ⊗ 𝟙 ⊗ 𝟙 ⊗ a` fuse into the inner word of `nest25g`. -/
def fuseL₃25 (d : TwoDualizableData A) :
    nestL d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫
        (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≅ L₃25 d :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))
    (tensorLeftComp d.dual (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≪≫
      tlWhisk d.dual (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
        (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))

/-- The nest letters at `Z ⊗ T` followed by the passenger fuse into the inner word of `L7g25` (the tail of `κfg25`). -/
def fuseL₇25 (d : TwoDualizableData A) :
    srcNest d.dual A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
        (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≅ L₇25 d :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
    (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))

/-- The explicit coherence of the grown regroup end at the level of `R'`: the nest letters followed by the nest letters at `T`
(with `a` inside) are the association of `T` followed by the nest letters at `Z ⊗ T` (with `a` inside). -/
def cohR'25 (d : TwoDualizableData A) :
    (srcNest d.dual A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ L₃25 d ≅
      assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A) ≫ L₇25 d :=
  whiskerLeftIso _ (fuseL₃25 d).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (nestLettersCoh d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A))
      (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)) (fuseL₇25 d)

/-- The (C2) right-hand side: the top carry of `S` across the nest letters, the three-level un-nesting read backwards
and the coherence `nestLettersCoh`. -/
def nestCarryRef (d : TwoDualizableData A) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) ≫ (𝟙 ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual))
      (nestLettersCoh d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcBottomPastR d.evDual (srcNest d.dual A d.dual (A ⊗ d.dual))).symm
      (nestL d.dual A d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (srcNest d.dual A d.dual (A ⊗ d.dual))
      (α_ _ _ _ ≪≫ (unnestStep d.dual (unnestStep A (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual))).symm)

theorem nestCarryRef_def (d : TwoDualizableData A) :
    whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) d.evDual).symm)
        (srcNest d.dual A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≪≫
      compNat (slotKappa d.dual (A ⊗ d.dual) (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)))
        (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)))) =
      nestCarryRef d :=
  nestCarry_srcAt_unnest_eq d.dual A d.dual (A ⊗ d.dual) d.evDual

/-- The three-level un-nesting of `t25` over the nest letters (the inner tower of `ref25g`). -/
def ref₃25 (d : TwoDualizableData A) :=
  unnestStep d.dual (unnestStep A (unnestStep d.dual (topInsertUnnest' A d.dual d.evDual)))

theorem ref25g_eq_ref₃ (d : TwoDualizableData A) : ref25g d = unnestStep A (ref₃25 d) := ref25g_eq_steps d

/-- The inner tower in closed form (two passenger levels). -/
theorem ref₃25_eq_tower (d : TwoDualizableData A) :
    ref₃25 d =
      tlWhisk d.dual (tlWhisk A (tlWhisk d.dual (split25 d) ≪≫
          (tensorLeftComp d.dual (riZ25 d) (assoc A d.dual (d.dual ⊗ A))).symm)) ≪≫
        tlWhisk d.dual (tensorLeftComp A (𝟙 d.dual ⊗ₘ riZ25 d) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))).symm ≪≫
        withPassenger (unnestStep d.dual (unnestStep A (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual)))
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≪≫
        whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))
          (whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ d.evDual) (fuseL₃25 d)) := by
  unfold ref₃25
  rw [unnestStep_t25, unnestStep_tlWhisk_left, unnestStep_withPassenger', tlWhisk_trans_assoc, unnestStep_tlWhisk_left,
    unnestStep_after, unnestStep_withPassenger']
  simp only [Iso.trans_assoc, ← whiskerLeftIso_trans']
  rfl

/-- The explicit form of the generated coherence `coh25ρ'`: the naturality of the associator in the nest letters, then
the level-`R'` coherence `cohR'25` under `A`. -/
def cohE25 (d : TwoDualizableData A) :=
  compNat (assocNat (𝟙 A) (srcNest d.dual A d.dual (A ⊗ d.dual)) (𝟙 (d.dual ⊗ A))) (whiskerNatLeft (𝟙 A) (cohR'25 d))

/-- The generated regroup event at the level of `R'`: the top carry of `S` across the nest letters pasted with the
coherence `cohR'25`, read backwards, then the inner tower `ref₃25` read backwards. -/
def τR'ρ (d : TwoDualizableData A) :=
  (compNat (srcBottomPastR d.evDual (srcNest d.dual A d.dual (A ⊗ d.dual))) (cohR'25 d)).symm ≪≫
    whiskerLeftIso (srcNest d.dual A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ (ref₃25 d).symm)

/-- The pasted regroup event at the level of `R'` with the nest letter `a` already carried through (`κcore25` removed). -/
def τR'pasted (d : TwoDualizableData A) :=
  whiskerLeftIso ((runitInv ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) ≫
        (𝟙 ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual)) ≫
      assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)) (fuseL₇25 d).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (nestCarryRef d) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (srcNest d.dual A d.dual (A ⊗ d.dual))
      (tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ riZ25 d)) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≪≫
        tlWhisk d.dual (tensorLeftComp A (𝟙 d.dual ⊗ₘ riZ25 d) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≪≫
          tlWhisk A (tensorLeftComp d.dual (riZ25 d) (assoc A d.dual (d.dual ⊗ A))))) ≪≫
    whiskerLeftIso (srcNest d.dual A d.dual (A ⊗ d.dual)) (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual (split25 d)))).symm

set_option maxHeartbeats 1000000 in
/-- **(I) The level-`R'` identity**: the pasted regroup event is the generated one. -/
theorem τR'pasted_eq (d : TwoDualizableData A) : τR'pasted d = τR'ρ d := by
  unfold τR'pasted τR'ρ nestCarryRef cohR'25
  rw [ref₃25_eq_tower]
  unfold withPassenger
  simp only [compNat, Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm'', whiskerRightIso_symm'', Iso.trans_assoc,
    whiskerLeftIso_trans', whiskerRightIso_trans']
  conv_rhs => rw [whiskerLeft_whiskerLeft_assoc_inv, whiskerLeftIso_whiskerRightIso_exchange_assoc, whiskerLeft_assoc_nat]
  rw [whiskerLeft_comp_cancel']
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    tlWhisk_trans, tlWhisk_symm, Category.assoc, whiskerLeft_comp,
    ]
  bicategory

theorem κfg25_eq' (d : TwoDualizableData A) : κfg25 d = tlWhisk A (κcore25 d ≪≫ fuseL₇25 d) := rfl

/-- The pasted core with the carry of the nest letter split off. -/
theorem τR'25_eq_pasted (d : TwoDualizableData A) :
    τR'25 d = whiskerLeftIso _ (κcore25 d ≪≫ fuseL₇25 d) ≪≫ τR'pasted d := by
  rw [τR'25_eq]
  unfold τR'pasted nestCarryRef
  simp only [whiskerLeftIso_trans', Iso.trans_assoc, whiskerLeftIso_self_symm_assoc]

/-- **(III)** The grown regroup event pasted, at level `A`: the un-nesting edge, then the level-`R'` pasted event under `A`. -/
theorem τ25ρc'_eq_pasted (d : TwoDualizableData A) :
    τ25ρc' d =
      whiskerRightIso (unnestEdge A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) d.evDual
          (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A))) (L7g25 d) ≪≫
        tlComp₂₂ A (τR'pasted d) := by
  rw [τ25ρc'_core, τR'25_eq_pasted, κfg25_eq', ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_whiskerLeft_first,
    whiskerLeftIso_exchange_cancel_assoc]

/-- **(II)** The generated grown regroup event at level `A`, given the explicit form of `coh25ρ'`: the un-nesting edge,
then the level-`R'` generated event under `A`. -/
theorem τ25ρ'_eq_ref (d : TwoDualizableData A) (hcoh : coh25ρ' d = cohE25 d) :
    τ25ρ' d =
      whiskerRightIso (unnestEdge A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) d.evDual
          (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A))) (L7g25 d) ≪≫
        tlComp₂₂ A (τR'ρ d) := by
  unfold τ25ρ' τR'ρ
  rw [hcoh, ref25g_eq_ref₃, unnestStep_eq_edge, tlComp₂₂_trans, tlComp₂₂_whiskerLeftIso, tlComp₂₂_symm,
    tlComp₂₂_compNat_srcBottomPastR_eq]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerRightIso_symm'', whiskerLeftIso_symm'', whiskerRightIso_trans',
    whiskerLeftIso_trans', Iso.trans_assoc]
  rw [whiskerRightIso_self_symm_assoc]
  unfold cohE25
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, tlWhisk_trans, tlWhisk_symm, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, hom_inv_whiskerRight_assoc, 
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_whiskerRight_assoc,
    inv_hom_whiskerRight_whiskerRight_assoc]
  bicategory

/-- **The primed regroup end**, given the explicit form of `coh25ρ'`. -/
theorem τ25ρc'_eq_of_coh (d : TwoDualizableData A) (hcoh : coh25ρ' d = cohE25 d) : τ25ρc' d = τ25ρ' d := by
  rw [τ25ρc'_eq_pasted, τR'pasted_eq, τ25ρ'_eq_ref d hcoh]

/-! ### The coherence `coh25ρ'` as a formal bookkeeping cell -/

section CohCell

variable (d : TwoDualizableData A)

local notation "oA" => Obj.atom A
local notation "oD" => Obj.atom d.dual
local notation "oT" => Obj.tensor oD oA
local notation "oZ" => Obj.tensor oA oD
local notation "oW" => Obj.tensor oD oZ
local notation "oZT" => Obj.tensor oZ oT
local notation "Wa₁" => Word.assoc oD oZ oZ
local notation "Wa₂" => Word.whiskerL oD (Word.assoc oA oD oZ)
local notation "WsN" => Word.comp Wa₁ Wa₂
local notation "WsN'" => Word.comp (Word.assoc oD oZ oZT) (Word.whiskerL oD (Word.assoc oA oD oZT))
local notation "WinL" => Word.comp (Word.assoc oA oW oT) (Word.whiskerL oA (Word.assoc oD oZ oT))
local notation "WnL₁" => Word.assoc oD (Obj.tensor oA oW) oT
local notation "WnL" => Word.comp WnL₁ (Word.whiskerL oD WinL)
local notation "Wp₀" => Word.whiskerL oD (Word.assoc oA oD oT)
local notation "Wp" => Word.whiskerL oD (Word.whiskerL oA Wp₀)
local notation "WL₃" => Word.comp WnL₁
  (Word.whiskerL oD (Word.comp (Word.assoc oA oW oT) (Word.whiskerL oA (Word.comp (Word.assoc oD oZ oT) Wp₀))))
local notation "WL₇" => Word.comp (Word.assoc oD oZ oZT)
  (Word.whiskerL oD (Word.comp (Word.assoc oA oD oZT) (Word.whiskerL oA Wp₀)))
local notation "Ws₁" => Word.assoc oA (Obj.tensor oD (Obj.tensor oA oW)) oT
local notation "Wt₁" => Word.assoc oA (Obj.tensor oW oZ) oT
local notation "Wt₂" => Word.whiskerL oA (Word.assoc oW oZ oT)
local notation "WaZZ" => Word.assoc oD (Obj.tensor oZ oZ) oT

/-- `fuseL₃25` as a formal cell. -/
def fuseL₃cell : Cell (Word.comp WnL Wp) WL₃ :=
  .trans (.compAssoc WnL₁ (Word.whiskerL oD WinL) Wp)
    (.compL WnL₁ (.trans (.whiskerLComp oD WinL (Word.whiskerL oA Wp₀))
      (.whiskerL oD (.trans
        (.compAssoc (Word.assoc oA oW oT) (Word.whiskerL oA (Word.assoc oD oZ oT)) (Word.whiskerL oA Wp₀))
        (.compL (Word.assoc oA oW oT) (.whiskerLComp oA (Word.assoc oD oZ oT) Wp₀))))))

/-- `fuseL₇25` as a formal cell. -/
def fuseL₇cell : Cell (Word.comp WsN' Wp) WL₇ :=
  .trans (.compAssoc (Word.assoc oD oZ oZT) (Word.whiskerL oD (Word.assoc oA oD oZT)) Wp)
    (.compL (Word.assoc oD oZ oZT) (.whiskerLComp oD (Word.assoc oA oD oZT) (Word.whiskerL oA Wp₀)))

/-- The pentagon part of `nestLettersCoh` (the inner pentagon under `U_D ⊗ −`) as a formal cell. -/
def nestPentCell : Cell (Word.comp (Word.whiskerL oD (Word.whiskerR (Word.assoc oA oD oZ) oT)) (Word.whiskerL oD WinL))
    (Word.comp (Word.whiskerL oD (Word.assoc oZ oZ oT)) (Word.whiskerL oD (Word.assoc oA oD oZT))) :=
  .trans (.whiskerLComp oD (Word.whiskerR (Word.assoc oA oD oZ) oT) WinL)
    (.trans (.whiskerL oD (.pentagon oA oD oZ oT))
      (.symm (.whiskerLComp oD (Word.assoc oZ oZ oT) (Word.assoc oA oD oZT))))

/-- The inner part of `nestLettersCoh` (the naturality of `a` in the second nest letter, then the inner pentagon). -/
def nestInnerCell : Cell (Word.comp (Word.whiskerR Wa₂ oT) WnL)
    (Word.comp (Word.comp WaZZ (Word.whiskerL oD (Word.assoc oZ oZ oT))) (Word.whiskerL oD (Word.assoc oA oD oZT))) :=
  .trans (.symm (.compAssoc (Word.whiskerR Wa₂ oT) WnL₁ (Word.whiskerL oD WinL)))
    (.trans (.compR (.assocNatM oD (Word.assoc oA oD oZ) oT) (Word.whiskerL oD WinL))
      (.trans (.compAssoc WaZZ (Word.whiskerL oD (Word.whiskerR (Word.assoc oA oD oZ) oT)) (Word.whiskerL oD WinL))
        (.trans (.compL WaZZ (nestPentCell d))
          (.symm (.compAssoc WaZZ (Word.whiskerL oD (Word.assoc oZ oZ oT)) (Word.whiskerL oD (Word.assoc oA oD oZT)))))))

/-- `nestLettersCoh d.dual A d.dual Z T` as a formal cell. -/
def nestLettersCohCell : Cell (Word.comp (Word.whiskerR WsN oT) WnL) (Word.comp (Word.assoc oW oZ oT) WsN') :=
  .trans (.compR (.symm (.whiskerRComp Wa₁ Wa₂ oT)) WnL)
    (.trans (.compAssoc (Word.whiskerR Wa₁ oT) (Word.whiskerR Wa₂ oT) WnL)
      (.trans (.compL (Word.whiskerR Wa₁ oT) (nestInnerCell d))
        (.trans (.symm (.compAssoc (Word.whiskerR Wa₁ oT) (Word.comp WaZZ (Word.whiskerL oD (Word.assoc oZ oZ oT)))
            (Word.whiskerL oD (Word.assoc oA oD oZT))))
          (.trans (.compR (.pentagon oD oZ oZ oT) (Word.whiskerL oD (Word.assoc oA oD oZT)))
            (.compAssoc (Word.assoc oW oZ oT) (Word.assoc oD oZ oZT) (Word.whiskerL oD (Word.assoc oA oD oZT)))))))

/-- `cohR'25` as a formal cell. -/
def cohR'cell : Cell (Word.comp (Word.whiskerR WsN oT) WL₃) (Word.comp (Word.assoc oW oZ oT) WL₇) :=
  .trans (.compL (Word.whiskerR WsN oT) (.symm (fuseL₃cell d)))
    (.trans (.symm (.compAssoc (Word.whiskerR WsN oT) WnL Wp))
      (.trans (.compR (nestLettersCohCell d) Wp)
        (.trans (.compAssoc (Word.assoc oW oZ oT) WsN' Wp)
          (.compL (Word.assoc oW oZ oT) (fuseL₇cell d)))))

/-- `coh25ρ'` as a formal cell: the naturality of `a` in `N25` pasted with `cohR'25` under `U_A ⊗ −`. -/
def cohρ'cell : Cell (Word.comp (Word.whiskerR (Word.whiskerL oA WsN) oT) (Word.comp Ws₁ (Word.whiskerL oA WL₃)))
    (Word.comp (Word.comp Wt₁ Wt₂) (Word.whiskerL oA WL₇)) :=
  .trans (.symm (.compAssoc (Word.whiskerR (Word.whiskerL oA WsN) oT) Ws₁ (Word.whiskerL oA WL₃)))
    (.trans (.compR (.assocNatM oA WsN oT) (Word.whiskerL oA WL₃))
      (.trans (.compAssoc Wt₁ (Word.whiskerL oA (Word.whiskerR WsN oT)) (Word.whiskerL oA WL₃))
        (.trans (.compL Wt₁ (.trans (.whiskerLComp oA (Word.whiskerR WsN oT) WL₃)
            (.trans (.whiskerL oA (cohR'cell d)) (.symm (.whiskerLComp oA (Word.assoc oW oZ oT) WL₇)))))
          (.symm (.compAssoc Wt₁ Wt₂ (Word.whiskerL oA WL₇))))))

/-- **`coh25ρ'` identified** (`rebr_eq_cell`): the bookkeeping cell `coh25ρ'` is the naturality of `a` in `N25` pasted
with the explicit coherence `cohR'25` under `U_A ⊗ −`. -/
theorem coh25ρ'_eq_explicit : coh25ρ' d = cohE25 d := by
  unfold cohE25
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  exact rebr_eq_cell (cohρ'cell d) _

end CohCell

/-- **E5' step 1, the primed regroup end**: `τ25ρc' = τ25ρ'` (from (C2) `nestCarry_srcAt_unnest_eq` and the identification
of `coh25ρ'`). -/
theorem τ25ρc'_eq (d : TwoDualizableData A) : τ25ρc' d = τ25ρ' d := τ25ρc'_eq_of_coh d (coh25ρ'_eq_explicit d)
end

end Cattrace.TwoDualizableData
