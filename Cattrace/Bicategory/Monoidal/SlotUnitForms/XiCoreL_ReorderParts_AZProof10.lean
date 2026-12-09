import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof7

/-! # `XiCoreL_ReorderParts_AZProof10`: the core's factors in the normal form (G2 aed0, for `xL_reorderParts_AZ`) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u}

/-- the context after the hexagon once `B15` is exchanged before it. -/
abbrev xL_rpAZp_postE1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_mid X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)).comp (xL_rpAZp_ipost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- the station after the exchanged hexagon (`exT1`). -/
abbrev xL_rpAZp_exT1w (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((xL_rpAZp_uLp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((xL_rpAZp_mid X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)).comp (xL_rpAZp_ipost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))))

/-- the station after the normal-form hexagon. -/
abbrev xL_rpAZp_Mp (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_nP0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((Word.whiskerR (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- the station between the two braid interchanges of the normal form. -/
abbrev xL_rpAZp_Mpp (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

theorem xL_rpAZp_r0s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rW0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_ua X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r0t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_ua X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r1s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((Word.whiskerR (xL_rpAZp_ua X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r1t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((Word.whiskerR (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))).braids = (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r3s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r3m (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_Mpp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r3t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_r4s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Words

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option linter.unusedSimpArgs false in
/-- The core's first interchange (`G1` past `G2a^Z`): the re-nesting associators `u_b` into the context (`rebrConj_icW'_post_free`). -/
theorem xL_rpAZp_r0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_iF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = rebrConj (xL_rW0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_ua X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_r0s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_r0t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  dsimp only [xL_rpAZp_iF0]
  rw [rebrConj_icW'_post_free (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_ua X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_ub X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_ipost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The core's hexagon `HR` (whiskered by `G1`'s source block, exchanged before `B15`) as `trW ζ t` in the context of the naturality law
(C7 twice, context aligned). -/
theorem xL_rpAZp_r1' (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (p : (xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((xL_rpAZp_uL X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids)
    (q : ((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((xL_rpAZp_uLp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) :
    rebrConj (xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁ (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) p q =
      rebrConj (xL_rW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (trW (tlW X₁ (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀))) ((Word.whiskerL (X₁.tensor (X₂.tensor ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (xL_rpAZp_r1s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_r1t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.id (((X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assoc X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))))) ((Word.whiskerL X₁ (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _,
    ← rebrConj_tl_tr_swap_under (η := (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇)))) X₁ X₂ (X₈.tensor (X₉.tensor X₁₀)) ((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))))) (Word.id (((X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))) (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))) (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _,
    rebrConj_ctx' (tlW X₁ (trW (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))) ((((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assoc X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀)))) ((Word.whiskerL X₁ ((Word.assoc X₂ ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _,
    ← rebrConj_tl_tr_swap (η := tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇)))) X₁ (X₈.tensor (X₉.tensor X₁₀)) (((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀)))) ((Word.whiskerL X₁ ((Word.assoc X₂ ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (xL_rpAZp_postE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _,
    rebrConj_ctx' (trW (tlW X₁ (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (X₈.tensor (X₉.tensor X₁₀))) (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) ((Word.whiskerL (X₁.tensor (X₂.tensor ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The interchange of the `HR`-split braid (`wR₁Tgt` under `1 2`) with `G1` is the two interchanges of its braid letters, the
associator letters in the contexts (`rebrConj_icW'_congr_left`, `_pre_free`, `icW'_split_left_rebrConj`, `_pre_free`, `_post_free`). -/
theorem xL_rpAZp_r3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (p : (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids)
    (q : ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) :
    rebrConj (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) p q =
      rebrConj (xL_rpAZp_Mp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_Mpp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_r3s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl ≪≫
        rebrConj (xL_rpAZp_Mpp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_exT1w X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_r3m X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_r3t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  rw [rebrConj_icW'_congr_left (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (u' := (xL_rpAZp_wpp X₁ X₂ X₃ X₄ X₅ X₆ X₇)) _ (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) p q _ _,
    rebrConj_icW'_pre_free (xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_d1 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_d2345 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl _,
    icW'_split_left_rebrConj ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerR (xL_rpAZp_d1 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))) (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_d345 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _ (M := (xL_rpAZp_Mpp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) rfl _,
    rebrConj_icW'_pre_free (((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerR (xL_rpAZp_d1 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.whiskerR (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))) (xL_rpAZp_d3 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_d45 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl _,
    rebrConj_icW'_post_free ((((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerR (xL_rpAZp_d1 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.whiskerR (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.whiskerR (xL_rpAZp_d3 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))) (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_d5 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end

end TwoDualizableData

end Cattrace
