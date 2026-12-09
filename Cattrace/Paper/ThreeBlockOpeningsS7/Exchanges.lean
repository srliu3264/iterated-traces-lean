import Cattrace.Paper.ThreeBlockOpeningsS7.Slides
import Cattrace.Paper.PairSwapWordEquationCastsK
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.Exchanges`: the pure exchanges (E moves) of the (O) S7 sorting (G2 hand ac25)

`threeblock_s7/PLAN.md` §6: letters on disjoint segments of the word commute (`whisker_exchange`). Each move is a framed instance of
`CastWord₂.s7_exchange_under`: the two adjacent letters, written over ONE spelling of the word as `u ◁ (f ◁ η)` (the letter acting on the
later segment, first in the word) and `u ◁ (θ ▷ i)` (the letter acting on the earlier segment), become `u ◁ (θ ▷ h)` then `u ◁ (g ◁ η)`.
The spellings of consecutive atoms of the goal differ by the erased cast cells; the FRAME EQUATIONS `s7_frame_*`/`s7_gap_*` that re-spell
one letter's frame into the other's are the `.choose` equations of those cells (`isCast_w1`, `isCast_k2`, `xqs_isCast_lunitInvTensor`,
`isCast_k5/k6/k8`, `isCast_w9/w11/w12`, the cubical `tensorHom_comp_id_tensorHom`, the abbrev `cyclicShift`).

Batch 1 (§6 step 1, 2, 5 — the letter `g = L5*` of a229's `s7_cancel_L4L6` passes the slot letters `h i j k = L7 L8 L9 L10` in the goal's
wrapped form `(tensorFun B).map₂ (𝟙 dP.coev ×ₘ θ)`): `s7_exch_L5_L7`, `s7_exch_L5_L8`, `s7_exch_L5_L9`, `s7_exch_L5_L10`. Each takes the
`CastWord₂` of the two letters in the order of the word and returns the `CastWord₂` of the exchanged letters; the texts of the outputs are
the inputs of the next (`g`'s slot factor `dP.coev ⊗ₘ w` re-spelled by the inner gap equations). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section CastWordGeneric

variable {B : Type u} [Bicategory.{w, v} B]

/-- The two-letter exchange under a common left whisker `u ◁ −`. -/
theorem CastWord₂.s7_exchange_under {W X Y Z : B} (u : W ⟶ X) {φ ψ : W ⟶ Z} {ω : φ ⟶ ψ} {f g : X ⟶ Y} {θ : f ⟶ g} {h i : Y ⟶ Z}
    {η : h ⟶ i} (hw : CastWord₂ ω (u ◁ (f ◁ η)) (u ◁ (θ ▷ i))) : CastWord₂ ω (u ◁ (θ ▷ h)) (u ◁ (g ◁ η)) := by
  obtain ⟨p, q, r, rfl⟩ := hw
  refine ⟨p, rfl, r, ?_⟩
  rw [eqToHom_refl _ q, eqToHom_refl, Category.id_comp, Category.id_comp, ← Category.assoc (u ◁ (f ◁ η)), ← whiskerLeft_comp,
    whisker_exchange, whiskerLeft_comp, Category.assoc]

/-- Two letters with a cast between them form a two-letter word. -/
theorem CastWord₂.s7_of_cast {X Y : B} {a₁ b₁ a₂ b₂ : X ⟶ Y} (L₁ : a₁ ⟶ b₁) (L₂ : a₂ ⟶ b₂) (h : b₁ = a₂) :
    CastWord₂ (L₁ ≫ eqToHom h ≫ L₂) L₁ L₂ := ⟨rfl, h, rfl, by simp⟩

end CastWordGeneric

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Batch1

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Frame equations -/

/-- The slot factor of `L5*`'s frame (the folded box `S4`) in `L7`'s source spelling: `(C'_P ⊗ C'_R) ≫ (U_Z ⊗ (box ⊗ 1)) = C'_P ⊗ w₇⁻`
(`compTensorLeftId` = the cubical `tensorHom_comp_id_tensorHom`, then `w1` and `k2`). -/
theorem s7_frame_L5_slot :
    (dP.coev ⊗ₘ dR.coev) ≫
        ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) =
      (dP.coev ⊗ₘ
          (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
            (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) := by
  rw [← Category.assoc, tensorHom_comp_id_tensorHom, (isCast_w1 dR dS M N).choose, reassoc_of% (isCast_k2 dR M).choose]
  simp only [Category.assoc]

/-- The goal's right frame of `L7` with `g`'s target letter spelled out: `cyclicShift` unfolded, `E'_R ⊗ E'_P` cubically split,
`L_I = R_I`. -/
theorem s7_frame_L5_tail :
    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
      ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫
        assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫
        ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) := by
  simp only [cyclicShift, Category.assoc, tensorHom_eq_comp dR.ev dP.ev, lunit_eqToHom, runit_eqToHom]

/-- Inner gap `L7 → L8` of the slot word (the cells `lunitInvTensor`, `k5`, `k6`): `L7`'s target word is `L8`'s source word. -/
theorem s7_gap_L7_L8 :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) =
      lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) := by
  rw [(xqs_isCast_lunitInvTensor R dR.dual).choose]
  simp only [Category.assoc]
  rw [reassoc_of% (isCast_k5 dR).choose, reassoc_of% (isCast_k6 dR dS).choose]

/-- Inner gap `L8 → L9` (the cells `k8`, `w9`). -/
theorem s7_gap_L8_L9 :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) =
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual) := by
  simp only [Category.assoc]
  rw [reassoc_of% (isCast_k8 dR dS M).choose, (isCast_w9 dR N).choose]

/-- Inner gap `L9 → L10` (the cells `w11`, `w12`). -/
theorem s7_gap_L9_L10 :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual) =
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) := by
  simp only [Category.assoc]
  rw [reassoc_of% (isCast_w11 dR dS N).choose, reassoc_of% (isCast_w12 dR dS N).choose]

/-! ### `g = L5*` passes `h i j k = L7 L8 L9 L10` -/

/-- **E (g,h).** `L5*` (a229's `g` after the cancellation) then the goal's `L7` is `L7'` then `L5*'`: `L7'` carries `g`'s source in its right frame (`cyclicShift` unfolded, `E'_R ⊗ E'_P` split), `L5*'` carries `L7`'s target word in its slot factor. -/
theorem s7_exch_L5_L7 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ dR.coev) ◁
        (((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁
              ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B))))))))))
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) :
    CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))))
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact ((CastWord₁.comp_whiskerLeft' _ _ _).trans ((CastWord₁.whiskerLeft_congr (s7_frame_L5_slot dR dS dP M N Q) _).trans
      (CastWord₁.comp_whiskerLeft _ _ _))).whiskerLeft _
  · exact (CastWord₁.whiskerRight_congr _ (s7_frame_L5_tail dR dP Q)).whiskerLeft _

/-- **E (g,i).** `L5*'` (after `L7`) then the goal's `L8` is `L8'` then `L5*''` (the slot factor through the inner gap `L7 → L8`). -/
theorem s7_exch_L5_L8 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B))))))))))
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) :
    CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))))
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact (CastWord₁.whiskerLeft_congr (congrArg (fun w => dP.coev ⊗ₘ w) (s7_gap_L7_L8 dR dS M N)) _).whiskerLeft _
  · exact (CastWord₁.whiskerRight_congr _ (s7_frame_L5_tail dR dP Q)).whiskerLeft _

/-- **E (g,j).** then `L9`. -/
theorem s7_exch_L5_L9 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B))))))))))
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ assocInv (S ⊗ dS.dual) S dR.dual ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) :
    CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ assocInv (S ⊗ dS.dual) S dR.dual ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))))
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact (CastWord₁.whiskerLeft_congr (congrArg (fun w => dP.coev ⊗ₘ w) (s7_gap_L8_L9 dR dS M N)) _).whiskerLeft _
  · exact (CastWord₁.whiskerRight_congr _ (s7_frame_L5_tail dR dP Q)).whiskerLeft _

/-- **E (g,k).** then `L10`. -/
theorem s7_exch_L5_L10 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B))))))))))
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) :
    CastWord₂ ω
      (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))))
      (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ
            (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact (CastWord₁.whiskerLeft_congr (congrArg (fun w => dP.coev ⊗ₘ w) (s7_gap_L9_L10 dR dS M N)) _).whiskerLeft _
  · exact (CastWord₁.whiskerRight_congr _ (s7_frame_L5_tail dR dP Q)).whiskerLeft _

/-! ### The same four moves as equations (OQ6) -/

/-- The source 1-cells of #7: `g`'s letter before the move and `L7'` start at the same word. -/
theorem s7_exch_L5_L7_src :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  simp only [Category.assoc]
  rw [reassoc_of% (s7_frame_L5_slot dR dS dP M N Q)]

/-- The target 1-cells of #7: `g`'s letter after the move and the goal's `L7` end at the same word. -/
theorem s7_exch_L5_L7_tgt :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) := by
  rw [s7_frame_L5_tail dR dP Q]

/-- **E (g, L7) as an equation (OQ6)**: `g ≫ eqToHom h ≫ L7 = eqToHom _ ≫ L7' ≫ g' ≫ eqToHom _`, `h` any proof of the cast between. -/
theorem s7_exch_L5_L7_eq (h : lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) = lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) :
    (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ dR.coev) ◁
        (((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁
              ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom h ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) =
      eqToHom (s7_exch_L5_L7_src dR dS dP M N Q) ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))) ≫ (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom (s7_exch_L5_L7_tgt dR dS dP M N Q) := by
  obtain ⟨p', q', r', e⟩ := s7_exch_L5_L7 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  rw [e]
  simp only [eqToHom_refl, Category.id_comp]

/-- The source 1-cells of #8: `g`'s letter before the move and `L8'` start at the same word. -/
theorem s7_exch_L5_L8_src :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  rw [s7_gap_L7_L8 dR dS M N]

/-- The target 1-cells of #8: `g`'s letter after the move and the goal's `L8` end at the same word. -/
theorem s7_exch_L5_L8_tgt :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) := by
  rw [s7_frame_L5_tail dR dP Q]

/-- **E (g, L8) as an equation (OQ6)**: `g ≫ eqToHom h ≫ L8 = eqToHom _ ≫ L8' ≫ g' ≫ eqToHom _`, `h` any proof of the cast between. -/
theorem s7_exch_L5_L8_eq (h : lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) = lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) :
    (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom h ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) =
      eqToHom (s7_exch_L5_L8_src dR dS dP M N Q) ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))) ≫ (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom (s7_exch_L5_L8_tgt dR dS dP M N Q) := by
  obtain ⟨p', q', r', e⟩ := s7_exch_L5_L8 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  rw [e]
  simp only [eqToHom_refl, Category.id_comp]

/-- The source 1-cells of #9: `g`'s letter before the move and `L9'` start at the same word. -/
theorem s7_exch_L5_L9_src :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  rw [s7_gap_L8_L9 dR dS M N]

/-- The target 1-cells of #9: `g`'s letter after the move and the goal's `L9` end at the same word. -/
theorem s7_exch_L5_L9_tgt :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) := by
  rw [s7_frame_L5_tail dR dP Q]

/-- **E (g, L9) as an equation (OQ6)**: `g ≫ eqToHom h ≫ L9 = eqToHom _ ≫ L9' ≫ g' ≫ eqToHom _`, `h` any proof of the cast between. -/
theorem s7_exch_L5_L9_eq (h : lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) = lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) :
    (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom h ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ assocInv (S ⊗ dS.dual) S dR.dual ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) =
      eqToHom (s7_exch_L5_L9_src dR dS dP M N Q) ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ assocInv (S ⊗ dS.dual) S dR.dual ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))) ≫ (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom (s7_exch_L5_L9_tgt dR dS dP M N Q) := by
  obtain ⟨p', q', r', e⟩ := s7_exch_L5_L9 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  rw [e]
  simp only [eqToHom_refl, Category.id_comp]

/-- The source 1-cells of #10: `g`'s letter before the move and `L10'` start at the same word. -/
theorem s7_exch_L5_L10_src :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  rw [s7_gap_L9_L10 dR dS M N]

/-- The target 1-cells of #10: `g`'s letter after the move and the goal's `L10` end at the same word. -/
theorem s7_exch_L5_L10_tgt :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) =
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) := by
  rw [s7_frame_L5_tail dR dP Q]

/-- **E (g, L10) as an equation (OQ6)**: `g ≫ eqToHom h ≫ L10 = eqToHom _ ≫ L10' ≫ g' ≫ eqToHom _`, `h` any proof of the cast between. -/
theorem s7_exch_L5_L10_eq (h : lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (unitObj B) ⊗ₘ dP.ev)) ≫ runit (unitObj B) = lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) :
    (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom h ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) =
      eqToHom (s7_exch_L5_L10_src dR dS dP M N Q) ≫ (lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))) ≫ (lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (assocInv (R ⊗ dP.dual) P dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (assocInv dR.dual (R ⊗ dP.dual) P ◁ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ (assoc (dR.dual ⊗ R) dP.dual P ◁ ((interchanger dR.ev dP.ev).inv ▷ runit (unitObj B)))))))))) ≫ eqToHom (s7_exch_L5_L10_tgt dR dS dP M N Q) := by
  obtain ⟨p', q', r', e⟩ := s7_exch_L5_L10 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  rw [e]
  simp only [eqToHom_refl, Category.id_comp]

end Batch1

end ShadowDatum

end Cattrace
