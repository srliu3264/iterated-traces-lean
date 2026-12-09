import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof6

/-! # `XiCoreL_ReorderParts_AZProof7`: the words of the IC cluster and the contexts of its normal form (G2 aed0, for `xL_reorderParts_AZ`)

The head of region AZ (slot `B1 B13 B14 B15` against `xL_reorderIC` and the core's `HR`) is brought, on both sides, to one normal form:
the hexagon `HR` of `G2a^Z` after `G1` (as `trW ζ t'`), then the interchanges of `⟦3▷4⟧ ▷ Zb` and of `4 ◁ ⟦3▷Zb⟧` with `G1`, then the
interchange of `G1` past `G2b^Z`, each in the context `xL_rpAZp_P<k>` / `xL_rpAZp_Q<k>` below (the contexts the core's laws produce).
This module names the words and proves the braids facts of the slot's stations against these contexts. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u}

/-- the braid letter of `G2a^Z` under `1 2`. -/
abbrev xL_rpAZp_ua (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))))))

/-- the three re-nesting associators of `G2a^Z` under `1 2`. -/
abbrev xL_rpAZp_ub (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ (X₅.tensor (X₆.tensor X₇)) X₃))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) X₃))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃))))))

/-- the block `G2b^Z` under `1 2`. -/
abbrev xL_rpAZp_u3 (X₁ X₂ X₄ X₅ X₆ X₇ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))))

/-- `G1` under the strand `3`. -/
abbrev xL_rpAZp_v3 (X₃ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₃ (Word.assocInv X₈ X₉ X₁₀)).comp (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))).comp (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))

/-- the twelve letters of `xL_rW1` between the braid letter of `G2a^Z` and the interchange of `G1` past `G2b^Z`. -/
abbrev xL_rpAZp_mid (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₄ (X₅.tensor (X₆.tensor X₇)) X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) X₃)) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.assocInv X₁ (X₂.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))

/-- the braid letter of `G2a^Z` under `1 2`, whiskered by the block `8 9 10`. -/
abbrev xL_rpAZp_uL (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))))

/-- the `HR`-split braid letter (`wR₁Tgt`) under `1 2`, whiskered by the block `8 9 10`. -/
abbrev xL_rpAZp_uLp (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (wR₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))

/-- `wR₁Tgt X₃ X₄ Zb` under `1 2` (the whisker outside the five letters). -/
abbrev xL_rpAZp_wp (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (wR₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇)))))

/-- letter 1 of `wR₁Tgt` under `1 2`. -/
abbrev xL_rpAZp_d1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))))

/-- letter 2 of `wR₁Tgt` under `1 2`: `⟦3▷4⟧ ▷ Zb`. -/
abbrev xL_rpAZp_d2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇)))))

/-- letter 3 of `wR₁Tgt` under `1 2`. -/
abbrev xL_rpAZp_d3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor X₇)))))

/-- letter 4 of `wR₁Tgt` under `1 2`: `4 ◁ ⟦3▷Zb⟧`. -/
abbrev xL_rpAZp_d4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))))

/-- letter 5 of `wR₁Tgt` under `1 2`. -/
abbrev xL_rpAZp_d5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) X₃)))

/-- letters 4 5. -/
abbrev xL_rpAZp_d45 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) X₃))))

/-- letters 3 4 5. -/
abbrev xL_rpAZp_d345 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) X₃)))))

/-- letters 2 3 4 5. -/
abbrev xL_rpAZp_d2345 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) X₃))))))

/-- `wR₁Tgt X₃ X₄ Zb` under `1 2`, letter by letter (the whisker inside). -/
abbrev xL_rpAZp_wpp (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor X₇))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) X₃)))))))

/-- the two re-nesting associators of the slot's `B14` after its braid letter. -/
abbrev xL_rpAZp_e12 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) X₃)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃))))))

/-- context of the hexagon `HR` in the normal form (after `G1`). -/
abbrev xL_rpAZp_nP0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL (X₁.tensor (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))) (xL_rpAZp_g1 X₈ X₉ X₁₀)))

abbrev xL_rpAZp_nQ0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerR (xL_rpAZp_ub X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_ipost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- context of `icW' d2 G1`. -/
abbrev xL_rpAZp_nP1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_ipre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerR (xL_rpAZp_d1 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀))))

abbrev xL_rpAZp_nQ1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerR (xL_rpAZp_d345 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- context of `icW' d4 G1`. -/
abbrev xL_rpAZp_nP2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)).comp (Word.whiskerR (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.whiskerR (xL_rpAZp_d3 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₈.tensor (X₉.tensor X₁₀))))

abbrev xL_rpAZp_nQ2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerR (xL_rpAZp_d5 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- context of `icW' u3 v3` (the exchanged `B15`). -/
abbrev xL_rpAZp_nP3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((xL_rpAZp_cpre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((xL_rpAZp_uLp X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (xL_rpAZp_mid X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

abbrev xL_rpAZp_nQ3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (xL_rpAZp_ipost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)

end Words

section Facts

variable {B : Type u}

theorem xL_rpAZp_l1s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rW0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((Word.whiskerR (xL_rpAZp_ua X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l1t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_nP0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((Word.whiskerR (xL_rpAZp_wp X₁ X₂ X₃ X₄ X₅ X₆ X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rpAZ_S1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l2s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZ_S1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l2t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rpAZ_S2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l3s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZ_S2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l3t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xL_rpAZ_S3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l4s (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZ_S3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((xL_rpAZp_nP3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icSrc (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_rpAZp_l4t (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((xL_rpAZp_nP3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((icTgt (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)).comp (xL_rpAZp_nQ3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))).braids = (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Facts

end TwoDualizableData

end Cattrace
