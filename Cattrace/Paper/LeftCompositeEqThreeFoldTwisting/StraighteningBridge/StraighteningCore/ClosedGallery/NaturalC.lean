import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural
import Cattrace.Paper.PenumbraMapsBNatural

/-!
# N1a, part C: the hand side's phase-C cell `lcrTailC2` (`(k4)⁻¹ … (k1)⁻¹`) and `λ_esh`'s tail `lcrLambdaTail` are natural in the box

`lcrTailC2 d M N` (SlotCells.lean l. 140–157) is the inverse of the chain `k1 (N, M) ≪⊗≫ k2 N ≪⊗≫ (L• ⊗ 1) ◁ k3 N ≪⊗≫ lunitInvTensor`
(here `lcnC2fwd`, with suffix tails `lcnC2T₁`…`lcnC2T₄`, `lcrTailC2 = lcnC2fwd.symm` by `rfl`); its naturality in the box `N` (the FIRST box of the
library's `k1`, the box of `k2`, `k3`) is `k1_natural`, `k2_natural`, `k3_natural` (ShadowRearrangementKappaNatural.lean) and one
`whisker_exchange` for `lunitInvTensor`, by the same backward induction as `NaturalKappa`; `lcnC2fwd_natural` is the forward form,
`lcnTailC2_natural` the inverted one. `lcrLambdaTail f g` (`[G2]-[G6]` of `λ_esh`, l. 203–210) is natural in `g`: `tensorRightMerge_natural_right`,
`braidNat_natural_inv` (second argument), `whisker_exchange` for the syllepsis (`lcnLambdaTail_natural`). Node `lem_left_composite_hand_natural_box`
(N1a), steps "lcrTailC2", "lcrLambdaTail". G1 hand LC, 2026-11-17.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A)

section C2Tails
variable (M N : A ⟶ A)

/-- `(k4) ≪⊗≫ refl`: the last factor of the forward chain of `lcrTailC2` (`lunitInvTensor` on the suffix). -/
def lcnC2T₄ := whiskerRightIso (lunitInvTensor A (lowerDatum d).dual) ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫ Iso.refl (lunitInv (A ⊗ (lowerDatum d).dual) ≫ assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)
/-- `(k3) ≪⊗≫ …` (`k3 N` under `(L•_A ⊗ 1)`). -/
def lcnC2T₃ := whiskerLeftIso (lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual) (whiskerRightIso (ShadowDatum.k3 (lowerDatum d) (lowerDatum d) N) ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫ lcnC2T₄ d M N
/-- `(k2) ≪⊗≫ …` (`k2 N` on the suffix). -/
def lcnC2T₂ := whiskerRightIso (ShadowDatum.k2 (lowerDatum d) N) ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫ lcnC2T₃ d M N
/-- `(k1) ≪⊗≫ …` (`k1 (N, M)` on the suffix). -/
def lcnC2T₁ := whiskerRightIso (ShadowDatum.k1 (lowerDatum d) (lowerDatum d) N M) (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫ lcnC2T₂ d M N
/-- The forward chain of `lcrTailC2` (`lcrTailC2 = lcnC2fwd.symm`). -/
def lcnC2fwd := Iso.refl (((N ≫ ((lowerDatum d).T ≫ M)) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫ lcnC2T₁ d M N

/-- `lcrTailC2` is the inverse of the forward chain (by definition; `≪⊗≫` is right-associative). -/
theorem lcrTailC2_eq_fwd : lcrTailC2 d M N = (lcnC2fwd d M N).symm := rfl

end C2Tails

section C2Natural
variable (M : A ⟶ A) {N N' : A ⟶ A} (β : N ⟶ N')

/-- Naturality of `lcnC2T₄`: `β` before `lunitInvTensor` passes to the source word (one exchange). -/
theorem lcnC2T₄_natural :
    (lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ≫ (lcnC2T₄ d M N').hom = (lcnC2T₄ d M N).hom ≫ lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by
  unfold lcnC2T₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id]
  rw [whisker_exchange_assoc]
  congr 1
  bicategory

/-- Naturality of `lcnC2T₃`: `β` before `k3` passes (`k3_natural`). -/
theorem lcnC2T₃_natural :
    (lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ (((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≫ (lcnC2T₃ d M N').hom = (lcnC2T₃ d M N).hom ≫ lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by
  unfold lcnC2T₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  simp only [← whiskerLeft_comp_assoc]
  rw [← comp_whiskerRight, ShadowDatum.k3_natural, comp_whiskerRight]
  rw [← lcnC2T₄_natural d M β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `lcnC2T₂`: `β` before `k2` passes (`k2_natural`). -/
theorem lcnC2T₂_natural :
    ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual)) ▷ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≫ (lcnC2T₂ d M N').hom = (lcnC2T₂ d M N).hom ≫ lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by
  unfold lcnC2T₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, ShadowDatum.k2_natural, comp_whiskerRight_assoc]
  rw [← lcnC2T₃_natural d M β]
  dsimp only
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- The cell `k1 (N, M)` is natural in the first box: `k1_natural` at `(β, 𝟙 M)`, the identity whiskers removed. -/
theorem lcnK1_natural_fst :
    (tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ≫ (ShadowDatum.k1 (lowerDatum d) (lowerDatum d) N' M).hom = (ShadowDatum.k1 (lowerDatum d) (lowerDatum d) N M).hom ≫ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual)) := by
  have e : (tensorFun B).map₂ (𝟙 M ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) = 𝟙 (M ⊗ₘ 𝟙 (lowerDatum d).dual) :=
    (tensorFun B).map₂_id _
  have h := ShadowDatum.k1_natural (lowerDatum d) (lowerDatum d) β (𝟙 M)
  rw [e] at h
  simp only [Bicategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- Naturality of `lcnC2T₁`: `β` on the fused box `(N ⊙ T ⊙ M) ⊗ 1` passes `k1` (`lcnK1_natural_fst`). -/
theorem lcnC2T₁_natural :
    (tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≫ (lcnC2T₁ d M N').hom = (lcnC2T₁ d M N).hom ≫ lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by
  unfold lcnC2T₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, lcnK1_natural_fst, comp_whiskerRight_assoc]
  rw [← lcnC2T₂_natural d M β]
  dsimp only
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- **The forward chain of `lcrTailC2` is natural in the box `N`.** -/
theorem lcnC2fwd_natural :
    (tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≫ (lcnC2fwd d M N').hom = (lcnC2fwd d M N).hom ≫ lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by
  unfold lcnC2fwd
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc]
  rw [← lcnC2T₁_natural d M β]
  bicategory

/-- **`lcrTailC2` is natural in the box `N`** (the inverse form of `lcnC2fwd_natural`). -/
theorem lcnTailC2_natural :
    lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) ≫ (lcrTailC2 d M N').hom = (lcrTailC2 d M N).hom ≫ (tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) := by
  rw [lcrTailC2_eq_fwd, lcrTailC2_eq_fwd, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
    lcnC2fwd_natural, Iso.inv_hom_id_assoc]

end C2Natural

section Lambda
variable (f : A ⟶ A) {g g' : A ⟶ A} (γ : g ⟶ g')

/-- **`lcrLambdaTail f g` (`[G2]-[G6]` of `λ_esh`) is natural in the second factor `g`.** -/
theorem lcnLambdaTail_natural :
    d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))) ≫
        lcrLambdaTail d f g' = lcrLambdaTail d f g ≫ d.esh.map (f ◁ γ) := by
  calc (d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))) ≫ lcrLambdaTail d f g' :
        d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (𝟙 (A ⊗ d.dual) ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⟶ d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev))
      = 𝟙 _ ⊗≫ d.evDual ◁ (braid d.dual A ◁ (((f ⊗ₘ 𝟙 d.dual) ◁ (tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 d.dual)) ≫ tensorRightMerge f g' d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g')).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫ 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev)) := by
        simp only [lcrLambdaTail]
        bicategory
    _ = 𝟙 _ ⊗≫ d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge f g d.dual ≫ (tensorFun B).map₂ ((f ◁ γ) ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g')).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫ 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev)) := by
        rw [tensorRightMerge_natural_right]
    _ = 𝟙 _ ⊗≫ d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          d.evDual ◁ ((braid d.dual A ◁ (tensorFun B).map₂ ((f ◁ γ) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (braidNat (𝟙 d.dual) (f ≫ g')).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫ 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          d.evDual ◁ (((braidNat (𝟙 d.dual) (f ≫ g)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ◁ γ)) ▷ braid d.dual A) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫ 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev)) := by
        rw [braidNat_natural_inv]
    _ = 𝟙 _ ⊗≫ d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g)).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.evDual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ◁ γ)) ▷ ((braid d.dual A ≫ braid A d.dual) ≫ d.ev) ≫ (𝟙 d.dual ⊗ₘ (f ≫ g')) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫ 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g)).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ◁ ((syllepsis d.dual A).hom ▷ d.ev) ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ◁ γ)) ▷ (𝟙 (d.dual ⊗ A) ≫ d.ev)) ⊗≫ 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g')) ≫ d.ev)) := by
        rw [whisker_exchange]
    _ = lcrLambdaTail d f g ≫ d.evDual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ◁ γ)) ▷ d.ev) := by
        simp only [lcrLambdaTail]
        bicategory

end Lambda

end TwoDualizableData

end Cattrace
