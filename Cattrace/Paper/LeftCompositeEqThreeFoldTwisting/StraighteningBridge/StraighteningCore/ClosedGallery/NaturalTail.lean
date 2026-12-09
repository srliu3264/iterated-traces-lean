import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.NaturalSigma
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.NaturalC

/-!
# N1a, part T: the hand tail `lcrTail` and the hand side `lcrHand` are natural in the box `N`

`lcrTail d M N Λ Z` (SlotCells.lean l. 183–192) is a chain of nine `⊗≫`-blocks; `lcnT₉ … lcnT₁` are its suffix tails
(`lcrTail = lcnT₁` by `rfl`, `≪⊗≫`/`⊗≫` being right-associative). A 2-cell `β : N ⟶ N'` on the box enters the frame as
`lcnW0MapSnd d M β` on `W⁰(M, N)` (`lcnFrameMap d M P β` of Natural.lean at `Λ = W₊`, `Z = 𝟙`), and leaves as `(β ▷ (T ⊙ M)) ⊗ 1`
on `Pi' = X_{N ⊙ T ⊙ M} ⊙ b ⊙ E_6`; block by block it is carried by: `lcnKappaTail_natural_snd` (phase A; `lcnKT₈_natural` at `α = 𝟙 M`),
`whisker_exchange` for the four cells at the slot (`s1`, `b_{(Z,C_1)}⁻¹`, `(k7)⁻¹`, `L•_{(Z)}`: they do not meet `N`),
`lcnSigmaTail_natural` and `lcnKappaTail_natural_fst` (inverted) for phase B, `lcnTailC1_natural`, `lcnTailC2_natural`.
`lcnHand_natural_box` composes this with the two re-bracketings and `lcnLambdaTail_natural`: it is N1a (`lcrHand_natural_box`,
node `lem_left_composite_hand_natural_box`) with `lcnFrameMap` written out. G1 hand LC, 2026-11-17.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A)

section Kappa
variable (M : A ⟶ A) {N N' : A ⟶ A} (β : N ⟶ N')

/-- `β` on the factor `(N ⊗ U)` of `W⁰(M, N)` (the second argument of `lcrW0`): the inner 2-cell of `lcnFrameMap`. -/
def lcnW0MapSnd : lcrW0 d M N ⟶ lcrW0 d M N' :=
  assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ◁ (((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ (((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁
    ((runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))))

/-- Phase A (`lcrKappaTail d M N`) is natural in the factor `N`: `lcnKT₈_natural` at `(𝟙 M, β)`, the identity pair removed. -/
theorem lcnKappaTail_natural_snd :
    lcnW0MapSnd d M β ≫ (lcrKappaTail d M N').hom = (lcrKappaTail d M N).hom ≫ lcnNeckMap d (𝟙 M) β := by
  have e₁ : (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ 𝟙 M) = 𝟙 (𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) := (tensorFun B).map₂_id _
  have e₂ : (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) = 𝟙 ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) :=
    (tensorFun B).map₂_id _
  have h := lcnKT₈_natural d (𝟙 M) β
  rw [e₁, e₂, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp] at h
  calc lcnW0MapSnd d M β ≫ (lcrKappaTail d M N').hom
      = 𝟙 _ ⊗≫ ((assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ◁
            (((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≫
          (lcnKT₈ d M N').hom) := by
        rw [lcrKappaTail_eq_tail]
        simp only [lcnW0MapSnd, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((lcnKT₈ d M N).hom ≫ lcnNeckMap d (𝟙 M) β) := by rw [h]
    _ = (lcrKappaTail d M N).hom ≫ lcnNeckMap d (𝟙 M) β := by
        rw [lcrKappaTail_eq_tail]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
        bicategory

/-- Phase A (`lcrKappaTail d N M`) is natural in the box `N`: `lcnKT₈_natural` at `(β, 𝟙 M)`, the identity pair removed. -/
theorem lcnKappaTail_natural_fst :
    lcnW0MapFst d β M ≫ (lcrKappaTail d N' M).hom = (lcrKappaTail d N M).hom ≫ lcnNeckMap d β (𝟙 M) := by
  have e : (tensorFun B).map₂ (𝟙 M ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) = 𝟙 (M ⊗ₘ 𝟙 (lowerDatum d).dual) := (tensorFun B).map₂_id _
  have h := lcnKT₈_natural d β (𝟙 M)
  simp only [e, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp] at h
  calc lcnW0MapFst d β M ≫ (lcrKappaTail d N' M).hom
      = 𝟙 _ ⊗≫ ((assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≫ (lcnKT₈ d N' M).hom) := by
        rw [lcrKappaTail_eq_tail]
        simp only [lcnW0MapFst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((lcnKT₈ d N M).hom ≫ lcnNeckMap d β (𝟙 M)) := by rw [h]
    _ = (lcrKappaTail d N M).hom ≫ lcnNeckMap d β (𝟙 M) := by
        rw [lcrKappaTail_eq_tail]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
        bicategory

/-- The inverse form of `lcnKappaTail_natural_fst`. -/
theorem lcnKappaTail_natural_fst_inv :
    lcnNeckMap d β (𝟙 M) ≫ (lcrKappaTail d N' M).inv = (lcrKappaTail d N M).inv ≫ lcnW0MapFst d β M := by
  rw [Iso.comp_inv_eq, Category.assoc, lcnKappaTail_natural_fst, Iso.inv_hom_id_assoc]

/-- Phase B (`σ` then `κ⁻¹` at `(N, M)`) is natural in the box `N`. -/
theorem lcnSigmaKappa_natural :
    braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d (𝟙 M) β ≫ (lcrSigmaTail d M N' ≪≫ (lcrKappaTail d N' M).symm).hom =
      (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom ≫ lcnW0MapFst d β M := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, lcnSigmaTail_natural, Category.assoc, lcnKappaTail_natural_fst_inv, Category.assoc]

end Kappa

section Tails
variable (M N : A ⟶ A) {X' : B} (Λ : unitObj B ⟶ X') (Z : X' ⟶ A ⊗ (lowerDatum d).dual)

/-- The suffix tails of `lcrTail d M N Λ Z` (blocks `j … 9`); `lcnT₉` is the final identity. -/
def lcnT₉ := 𝟙 (Λ ≫ Z ≫ lcrPi d M N)
/-- Blocks `8 … 9` of `lcrTail`. -/
def lcnT₈ := Λ ◁ (Z ◁ (lcrTailC2 d M N).hom) ⊗≫ lcnT₉ d M N Λ Z
/-- Blocks `7 … 9` of `lcrTail`. -/
def lcnT₇ := Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ⊗≫ lcnT₈ d M N Λ Z
/-- Blocks `6 … 9` of `lcrTail`. -/
def lcnT₆ := Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N).hom)) ⊗≫ lcnT₇ d M N Λ Z
/-- Blocks `5 … 9` of `lcrTail`. -/
def lcnT₅ := Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N M)) ⊗≫ lcnT₆ d M N Λ Z
/-- Blocks `4 … 9` of `lcrTail`. -/
def lcnT₄ := Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom)) ⊗≫ lcnT₅ d M N Λ Z
/-- Blocks `3 … 9` of `lcrTail`. -/
def lcnT₃ := Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N)) ⊗≫ lcnT₄ d M N Λ Z
/-- Blocks `2 … 9` of `lcrTail`. -/
def lcnT₂ := Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N)) ⊗≫ lcnT₃ d M N Λ Z
/-- Blocks `1 … 9` of `lcrTail`. -/
def lcnT₁ := Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)) ⊗≫ lcnT₂ d M N Λ Z

/-- `lcrTail` is the chain of its tails (by definition, `⊗≫` being right-associative). -/
theorem lcrTail_eq_tail : lcrTail d M N Λ Z = lcnT₁ d M N Λ Z := rfl

end Tails

section Natural
variable (M : A ⟶ A) {N N' : A ⟶ A} (β : N ⟶ N') {X' : B} (Λ : unitObj B ⟶ X') (Z : X' ⟶ A ⊗ (lowerDatum d).dual)

/-! ### The blocks, one by one -/

/-- Block 1 (phase A on the suffix) passes `β` to the necklace. -/
theorem lcnTailBlock₁_natural : Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnW0MapSnd d M β)) ≫ Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N').hom)) = Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)) ≫ Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) := by
  simp only [← whiskerLeft_comp, lcnKappaTail_natural_snd]

/-- Block 2 (`s1` at the slot) does not meet `N`: `whisker_exchange`. -/
theorem lcnTailBlock₂_natural : Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) ≫ Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N')) = Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N)) ≫ Λ ◁ ((lunitInv X' ≫ braid (unitObj B) X') ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) := by
  simp only [← whiskerLeft_comp]
  rw [whisker_exchange]

/-- Block 3 (`b_{(Z,C_1)}⁻¹` at the slot) does not meet `N`: `whisker_exchange`. -/
theorem lcnTailBlock₃_natural : Λ ◁ (lunitInv X' ◁ ((braid (unitObj B) X' ≫ (Z ⊗ₘ (lowerDatum d).coev)) ◁ lcnNeckMap d (𝟙 M) β)) ≫ Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N')) = Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N)) ≫ Λ ◁ (lunitInv X' ◁ ((((lowerDatum d).coev ⊗ₘ Z) ≫ braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual)) ◁ lcnNeckMap d (𝟙 M) β)) := by
  simp only [← whiskerLeft_comp]
  rw [whisker_exchange]

/-- Block 4 (phase B on the suffix) passes `β` to the box of `W⁰(N, M)`. -/
theorem lcnTailBlock₄_natural : Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d (𝟙 M) β))) ≫ Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N' ≪≫ (lcrKappaTail d N' M).symm).hom)) = Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom)) ≫ Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M)) := by
  simp only [← whiskerLeft_comp, lcnSigmaKappa_natural]

/-- Block 5 (the tensorator `(k7)⁻¹` at the slot) does not meet `N`: `whisker_exchange`. -/
theorem lcnTailBlock₅_natural : Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M)) ≫ Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N' M)) = Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N M)) ≫ Λ ◁ (lunitInv X' ◁ (((𝟙 (unitObj B) ⊗ₘ Z) ≫ ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual))) ◁ lcnW0MapFst d β M)) := by
  simp only [← whiskerLeft_comp]
  rw [whisker_exchange]

/-- Block 6 (`(k6)⁻¹` on the suffix) passes `β` (`lcnTailC1_natural`). -/
theorem lcnTailBlock₆_natural : Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M))) ≫ Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N').hom)) = Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N).hom)) ≫ Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) := by
  simp only [← whiskerLeft_comp]
  rw [lcnTailC1_natural]

/-- Block 7 (`L•_{(Z)}` at the slot) does not meet `N`: `whisker_exchange`, with `β` whiskered to the block's source. -/
theorem lcnTailBlock₇_natural : Λ ◁ ((lunitInv X' ≫ (𝟙 (unitObj B) ⊗ₘ Z)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≫ Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N') ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) = Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≫ Λ ◁ ((Z ≫ lunitInv (A ⊗ (lowerDatum d).dual)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) := by
  simp only [← whiskerLeft_comp]
  rw [whisker_exchange]

/-- Block 8 (`(k4)⁻¹ … (k1)⁻¹` on the suffix) passes `β` to `Pi'` (`lcnTailC2_natural`). -/
theorem lcnTailBlock₈_natural : Λ ◁ (Z ◁ (lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) ≫ Λ ◁ (Z ◁ (lcrTailC2 d M N').hom) = Λ ◁ (Z ◁ (lcrTailC2 d M N).hom) ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  simp only [← whiskerLeft_comp]
  rw [lcnTailC2_natural]

/-! ### The tails, by backward induction -/

/-- Naturality of `lcnT₉` (the identity). -/
theorem lcnT₉_natural : Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ≫ lcnT₉ d M N' Λ Z = lcnT₉ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  unfold lcnT₉
  simp only [Category.comp_id, Category.id_comp]
/-- Naturality of `lcnT₈` (blocks `8 … 9`). -/
theorem lcnT₈_natural : Λ ◁ (Z ◁ (lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) ≫ lcnT₈ d M N' Λ Z = lcnT₈ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (Z ◁ (lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) ≫ lcnT₈ d M N' Λ Z
      = (Λ ◁ (Z ◁ (lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) ≫ Λ ◁ (Z ◁ (lcrTailC2 d M N').hom)) ⊗≫ lcnT₉ d M N' Λ Z := by
        unfold lcnT₈
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ (Z ◁ (lcrTailC2 d M N).hom) ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) ⊗≫ lcnT₉ d M N' Λ Z := by rw [lcnTailBlock₈_natural]
    _ = Λ ◁ (Z ◁ (lcrTailC2 d M N).hom) ⊗≫ (Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ≫ lcnT₉ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ (Z ◁ (lcrTailC2 d M N).hom) ⊗≫ (lcnT₉ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₉_natural]
    _ = lcnT₈ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₈
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₇` (blocks `7 … 9`). -/
theorem lcnT₇_natural : Λ ◁ ((lunitInv X' ≫ (𝟙 (unitObj B) ⊗ₘ Z)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≫ lcnT₇ d M N' Λ Z = lcnT₇ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ ((lunitInv X' ≫ (𝟙 (unitObj B) ⊗ₘ Z)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≫ lcnT₇ d M N' Λ Z
      = (Λ ◁ ((lunitInv X' ≫ (𝟙 (unitObj B) ⊗ₘ Z)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≫ Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N') ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ⊗≫ lcnT₈ d M N' Λ Z := by
        unfold lcnT₇
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≫ Λ ◁ ((Z ≫ lunitInv (A ⊗ (lowerDatum d).dual)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) ⊗≫ lcnT₈ d M N' Λ Z := by rw [lcnTailBlock₇_natural]
    _ = Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ⊗≫ (Λ ◁ (Z ◁ (lunitInv (A ⊗ (lowerDatum d).dual) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))))) ≫ lcnT₈ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ ((lunitInvNatIso Z).inv ▷ (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ⊗≫ (lcnT₈ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₈_natural]
    _ = lcnT₇ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₇
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₆` (blocks `6 … 9`). -/
theorem lcnT₆_natural : Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M))) ≫ lcnT₆ d M N' Λ Z = lcnT₆ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M))) ≫ lcnT₆ d M N' Λ Z
      = (Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M))) ≫ Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N').hom))) ⊗≫ lcnT₇ d M N' Λ Z := by
        unfold lcnT₆
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N).hom)) ≫ Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))))) ⊗≫ lcnT₇ d M N' Λ Z := by rw [lcnTailBlock₆_natural]
    _ = Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N).hom)) ⊗≫ (Λ ◁ ((lunitInv X' ≫ (𝟙 (unitObj B) ⊗ₘ Z)) ◁ (assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))))) ≫ lcnT₇ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (lcrTailC1 d M N).hom)) ⊗≫ (lcnT₇ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₇_natural]
    _ = lcnT₆ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₆
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₅` (blocks `5 … 9`). -/
theorem lcnT₅_natural : Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M)) ≫ lcnT₅ d M N' Λ Z = lcnT₅ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M)) ≫ lcnT₅ d M N' Λ Z
      = (Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M)) ≫ Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N' M))) ⊗≫ lcnT₆ d M N' Λ Z := by
        unfold lcnT₅
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N M)) ≫ Λ ◁ (lunitInv X' ◁ (((𝟙 (unitObj B) ⊗ₘ Z) ≫ ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual))) ◁ lcnW0MapFst d β M))) ⊗≫ lcnT₆ d M N' Λ Z := by rw [lcnTailBlock₅_natural]
    _ = Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N M)) ⊗≫ (Λ ◁ (lunitInv X' ◁ ((𝟙 (unitObj B) ⊗ₘ Z) ◁ (((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M))) ≫ lcnT₆ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ (lunitInv X' ◁ ((unitBlockMerge (lowerDatum d).coev Z).inv ▷ lcrW0 d N M)) ⊗≫ (lcnT₆ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₆_natural]
    _ = lcnT₅ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₅
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₄` (blocks `4 … 9`). -/
theorem lcnT₄_natural : Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d (𝟙 M) β))) ≫ lcnT₄ d M N' Λ Z = lcnT₄ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d (𝟙 M) β))) ≫ lcnT₄ d M N' Λ Z
      = (Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d (𝟙 M) β))) ≫ Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N' ≪≫ (lcrKappaTail d N' M).symm).hom))) ⊗≫ lcnT₅ d M N' Λ Z := by
        unfold lcnT₄
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom)) ≫ Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M))) ⊗≫ lcnT₅ d M N' Λ Z := by rw [lcnTailBlock₄_natural]
    _ = Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom)) ⊗≫ (Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ lcnW0MapFst d β M)) ≫ lcnT₅ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom)) ⊗≫ (lcnT₅ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₅_natural]
    _ = lcnT₄ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₄
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₃` (blocks `3 … 9`). -/
theorem lcnT₃_natural : Λ ◁ (lunitInv X' ◁ ((braid (unitObj B) X' ≫ (Z ⊗ₘ (lowerDatum d).coev)) ◁ lcnNeckMap d (𝟙 M) β)) ≫ lcnT₃ d M N' Λ Z = lcnT₃ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (lunitInv X' ◁ ((braid (unitObj B) X' ≫ (Z ⊗ₘ (lowerDatum d).coev)) ◁ lcnNeckMap d (𝟙 M) β)) ≫ lcnT₃ d M N' Λ Z
      = (Λ ◁ (lunitInv X' ◁ ((braid (unitObj B) X' ≫ (Z ⊗ₘ (lowerDatum d).coev)) ◁ lcnNeckMap d (𝟙 M) β)) ≫ Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N'))) ⊗≫ lcnT₄ d M N' Λ Z := by
        unfold lcnT₃
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N)) ≫ Λ ◁ (lunitInv X' ◁ ((((lowerDatum d).coev ⊗ₘ Z) ≫ braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual)) ◁ lcnNeckMap d (𝟙 M) β))) ⊗≫ lcnT₄ d M N' Λ Z := by rw [lcnTailBlock₃_natural]
    _ = Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N)) ⊗≫ (Λ ◁ (lunitInv X' ◁ (((lowerDatum d).coev ⊗ₘ Z) ◁ (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d (𝟙 M) β))) ≫ lcnT₄ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ (lunitInv X' ◁ ((braidNat (lowerDatum d).coev Z).inv ▷ lcrNeck d M N)) ⊗≫ (lcnT₄ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₄_natural]
    _ = lcnT₃ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₃
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₂` (blocks `2 … 9`). -/
theorem lcnT₂_natural : Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) ≫ lcnT₂ d M N' Λ Z = lcnT₂ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) ≫ lcnT₂ d M N' Λ Z
      = (Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) ≫ Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N'))) ⊗≫ lcnT₃ d M N' Λ Z := by
        unfold lcnT₂
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N)) ≫ Λ ◁ ((lunitInv X' ≫ braid (unitObj B) X') ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β))) ⊗≫ lcnT₃ d M N' Λ Z := by rw [lcnTailBlock₂_natural]
    _ = Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N)) ⊗≫ (Λ ◁ (lunitInv X' ◁ ((braid (unitObj B) X' ≫ (Z ⊗ₘ (lowerDatum d).coev)) ◁ lcnNeckMap d (𝟙 M) β)) ≫ lcnT₃ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ ((runitInv_iso_lunitInv_braidUnit X').hom ▷ ((Z ⊗ₘ (lowerDatum d).coev) ≫ lcrNeck d M N)) ⊗≫ (lcnT₃ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₃_natural]
    _ = lcnT₂ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₂
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Naturality of `lcnT₁` (blocks `1 … 9`). -/
theorem lcnT₁_natural : Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnW0MapSnd d M β)) ≫ lcnT₁ d M N' Λ Z = lcnT₁ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnW0MapSnd d M β)) ≫ lcnT₁ d M N' Λ Z
      = (Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnW0MapSnd d M β)) ≫ Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N').hom))) ⊗≫ lcnT₂ d M N' Λ Z := by
        unfold lcnT₁
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)) ≫ Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β))) ⊗≫ lcnT₂ d M N' Λ Z := by rw [lcnTailBlock₁_natural]
    _ = Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)) ⊗≫ (Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnNeckMap d (𝟙 M) β)) ≫ lcnT₂ d M N' Λ Z) := by
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
    _ = Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)) ⊗≫ (lcnT₂ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)))) := by rw [lcnT₂_natural]
    _ = lcnT₁ d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        unfold lcnT₁
        simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- **The hand tail `Ψ⁰_{Λ,Z}` is natural in the box `N`**: `β` on the factor `(N ⊗ U)` of `W⁰(M, N)` before the tail is
`(β ▷ (T ⊙ M)) ⊗ 1` on `Pi'` after it. -/
theorem lcnTail_natural_box : Λ ◁ (runitInv X' ◁ ((Z ⊗ₘ (lowerDatum d).coev) ◁ lcnW0MapSnd d M β)) ≫ lcrTail d M N' Λ Z = lcrTail d M N Λ Z ≫ Λ ◁ (Z ◁ ((tensorFun B).map₂ ((β ▷ ((lowerDatum d).T ≫ M)) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) :=
  lcnT₁_natural d M β Λ Z

end Natural

section Hand
variable (M P : A ⟶ A) {N N' : A ⟶ A} (β : N ⟶ N')

/-- **N1a with `lcnFrameMap` written out**: the hand side `lcrHand` is natural in the box `N` (node
`lem_left_composite_hand_natural_box`). `lcrStr0 = lcrTail W₊ (𝟙 X)` by `lcnTail_natural_box`; the two re-bracketings are
structural; `[G2]-[G6]` by `lcnLambdaTail_natural`. -/
theorem lcnHand_natural_box :
    lcrHand d M N P ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M))) = pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ lcrHand d M N' P := by
  have h1 : pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ lcrStr0 d M N' P = lcrStr0 d M N P ≫ pentLWplus d M N P ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))) :=
    lcnTail_natural_box d M β (pentLWplus d M N P) (𝟙 (A ⊗ d.dual))
  have h2 : d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M)) =
      lcrLambdaTail d P (N ≫ (d.T ≫ M)) ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M))) :=
    lcnLambdaTail_natural d P (β ▷ (d.T ≫ M))
  have h3 : pentLWplus d M N P ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))) ≫ (α_ _ _ _).hom ≫ d.evDual ◁ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ d.evDual ◁ (α_ _ _ _).hom ≫ d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))) := by
    simp only [pentLWplus, lcrPi]
    bicategory
  -- The chain is assembled by explicit `Eq.trans` (no `calc`, no `rw`): the frame's words meet in two spellings of the datum
  -- (`d.dual` on the frame, `(lowerDatum d).dual` in the tail), equal by `rfl` but not reducibly, which `calc`'s `Trans` and
  -- `simp only [Category.assoc]` do not see through.
  have e₁ : lcrHand d M N P ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M))) = (lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N ≫ (d.T ≫ M))))) ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M))) := rfl
  have e₂ : (lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N ≫ (d.T ≫ M))))) ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M))) = lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ (lcrLambdaTail d P (N ≫ (d.T ≫ M)) ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M)))))) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  have e₃ : lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ (lcrLambdaTail d P (N ≫ (d.T ≫ M)) ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M)))))) = lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ (d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))))) :=
    congrArg (fun z => lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ z))) h2.symm
  have e₄ : lcrStr0 d M N P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ (d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))))) = lcrStr0 d M N P ≫ (((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))))) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))) :=
    congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
  have e₅ : lcrStr0 d M N P ≫ (((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))))) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))) = lcrStr0 d M N P ≫ ((pentLWplus d M N P ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))) ≫ ((α_ _ _ _).hom ≫ d.evDual ◁ (α_ _ _ _).hom)) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))) :=
    congrArg (fun z => lcrStr0 d M N P ≫ (z ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M)))) h3.symm
  have e₆ : lcrStr0 d M N P ≫ ((pentLWplus d M N P ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))) ≫ ((α_ _ _ _).hom ≫ d.evDual ◁ (α_ _ _ _).hom)) ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))) = (lcrStr0 d M N P ≫ pentLWplus d M N P ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)))) ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M)))) :=
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
      (Category.assoc _ _ _).symm
  have e₇ : (lcrStr0 d M N P ≫ pentLWplus d M N P ◁ (𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ ((β ▷ (d.T ≫ M)) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)))) ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M)))) = (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ lcrStr0 d M N' P) ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M)))) :=
    congrArg (· ≫ _) h1.symm
  have e₈ : (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ lcrStr0 d M N' P) ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M)))) = pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ (lcrStr0 d M N' P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))))) :=
    Category.assoc _ _ _
  have e₉ : pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ (lcrStr0 d M N' P ≫ ((α_ _ _ _).hom ≫ (d.evDual ◁ (α_ _ _ _).hom ≫ lcrLambdaTail d P (N' ≫ (d.T ≫ M))))) = pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ lcnW0MapSnd d M β)) ≫ lcrHand d M N' P := rfl
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans (e₇.trans (e₈.trans e₉)))))))

end Hand

end TwoDualizableData

end Cattrace
