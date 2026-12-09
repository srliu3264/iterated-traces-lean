import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# The left core `XiCoreL_A`: the helpers of `xcLA_core` (prefix `xcLA_`)

Support for the stage lemmas of `xcLA_core` (`XiCoreL_A/Stage*`): the re-whiskering `xcLA_trW_rewhisker` (the whisker object of `η ⊗ U_T`
changed along a braid-free rebracketing `r : T → T'`, by `icW_natural_left_rebrConj`, the interchange with a braid-free block being
bookkeeping by `Cell.interchange`), and the named braid bookkeeping of the two kills (`xcLA_s1kill_*`, `xcLA_g1kill_*`) and of the
`nu_braidNat_rebrConj` stations (`xcLA_nu_k₁'`, `xcLA_nu_k₂'`): a `by simp` proof inside a transported term carries the normalized
statement as its type and blocks `rw`. The generic kill bridges and the whisker-nest law are `XiKillTools`.
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section XcLARewhiskerWords

variable {B : Type u}

theorem xcLA_braids_icW_free {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hv : ∀ pre, v.braidsAux pre = []) :
    (icTgt u v).braids = (icSrc u v).braids := by
  simp only [Word.braids, Word.braidsAux, hv, List.append_nil, List.nil_append]

theorem xcLA_braids_rewhisker {a b m n T T' : Obj B} (w : Word m n) (r : Word T T') (hr : ∀ pre, r.braidsAux pre = [])
    (pre : Word a (m.tensor T)) (post : Word (n.tensor T') b) :
    (pre.comp ((Word.whiskerR w T).comp ((Word.whiskerL n r).comp post))).braids =
      ((pre.comp (Word.whiskerL m r)).comp ((Word.whiskerR w T').comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, hr, List.append_nil, List.nil_append, List.append_assoc]

end XcLARewhiskerWords

section XcLARewhisker

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The interchange with a braid-free right block is bookkeeping (`Cell.interchange`). -/
theorem xcLA_icW_free_eq_rebr {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hv : ∀ pre, v.braidsAux pre = []) :
    icW u v = rebr (icTgt u v) (icSrc u v) (xcLA_braids_icW_free u v hv) :=
  (rebr_eq_cell (Cell.interchange u v (Or.inr (hv []))) _).symm

/-- **Re-whiskering**: `η ⊗ U_T` followed by the braid-free rebracketing `U_n ⊗ r` is `U_m ⊗ r` followed by `η ⊗ U_{T'}`, in context
(`icW_natural_left_rebrConj` at the block `η`, the interchanges with `r` being bookkeeping). -/
theorem xcLA_trW_rewhisker {a b m n T T' : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (r : Word T T')
    (hr : ∀ pre, r.braidsAux pre = []) (pre : Word a (m.tensor T)) (post : Word (n.tensor T') b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerR ws T).comp ((Word.whiskerL n r).comp post))).braids)
    (h₂ : (pre.comp ((Word.whiskerR wt T).comp ((Word.whiskerL n r).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso pre (trW η T) ((Word.whiskerL n r).comp post)) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL m r)) (trW η T') post) (h₁.trans (xcLA_braids_rewhisker ws r hr pre post))
        ((xcLA_braids_rewhisker wt r hr pre post).symm.trans h₂) := by
  have h := icW_natural_left_rebrConj pre η r post (A := x) (M := (pre.comp (Word.whiskerL m r)).comp ((Word.whiskerR ws T').comp post))
    (C := y) (M' := pre.comp ((Word.whiskerR wt T).comp ((Word.whiskerL n r).comp post)))
    (h₁.trans (braids_nat_src pre r post ws).symm) (braids_nat_tgt pre r post ws) rfl
    ((xcLA_braids_rewhisker wt r hr pre post).symm.trans h₂) rfl (braids_nat_src pre r post wt).symm
  rw [xcLA_icW_free_eq_rebr ws r hr, xcLA_icW_free_eq_rebr wt r hr, ctxIso_rebr, ctxIso_rebr,
    rebrConj_eq_rebr _ _ rfl, rebrConj_eq_rebr _ _ rfl, rebr_trans_rebrConj, rebrConj_trans_rebr] at h
  exact h.symm

end XcLARewhisker

section XcLAKillProofs

variable {B : Type u}

/-- The braid bookkeeping of the kill `η` at `s₁` (the right-slot bridge of `xcLA_core`), as named proofs: a proof written
`by simp` inside a transported term carries the normalized statement as its type and blocks `rw`. -/
theorem xcLA_s1kill_h₁ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((((Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.whiskerL X₇
      (Word.whiskerR (Word.braid X₃ X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₉.tensor (X₈.tensor X₁₀))))).comp (((Word.whiskerL
      X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL
      X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))).braids = (((Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.assocInv X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₇ ((Word.braid X₃ X₄).comp (Word.braid X₄ X₃))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀))))))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLA_s1kill_h₂ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (((Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.assocInv X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₇ (Word.id (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀))))))).braids = (Word.id (X₇.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLA_s1kill_k₁ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor X₆))).tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((icTgt (((Word.assocInv X₁ X₂ (X₅.tensor X₆)).comp (Word.braid (X₁.tensor X₂) (X₅.tensor X₆))).comp (Word.assoc X₅ X₆ (X₁.tensor
      X₂))) (((Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₃ X₄) (X₉.tensor (X₈.tensor
      X₁₀))))).comp (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL (X₅.tensor (X₆.tensor (X₁.tensor X₂))) (((Word.whiskerL
      X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL
      X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.id ((X₅.tensor (X₆.tensor (X₁.tensor X₂))).tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))))).braids = (((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor X₆))).tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (Word.whiskerR (((Word.assocInv X₁ X₂ (X₅.tensor X₆)).comp (Word.braid (X₁.tensor X₂) (X₅.tensor X₆))).comp (Word.assoc X₅ X₆ (X₁.tensor X₂))) (X₇.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL (X₅.tensor (X₆.tensor (X₁.tensor X₂))) ((((Word.whiskerL X₇ (Word.assocInv X₃
      X₄ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₃ X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₇ (Word.assoc
      X₄ X₃ (X₉.tensor (X₈.tensor X₁₀))))).comp (((Word.whiskerL X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid
      X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.id ((X₅.tensor (X₆.tensor (X₁.tensor
      X₂))).tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
/-- The same for the kill at `G₁` (the left-slot bridge `l2a_ic_kill`). -/
theorem xcLA_g1kill_h₁ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      X₃ X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃))))))).braids = (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor X₄)))).comp
      (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor X₆))) (Word.whiskerL X₇ ((Word.braid
      X₃ X₄).comp (Word.braid X₄ X₃)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor
      X₆) (X₇.tensor (X₃.tensor X₄)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ X₆ (X₇.tensor (X₃.tensor X₄))))))))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLA_g1kill_h₂ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor X₄)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor X₆))) (Word.whiskerL X₇ (Word.id (X₃.tensor X₄)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor
      (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor X₄)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
      X₆ (X₇.tensor (X₃.tensor X₄))))))))).braids = (Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLA_g1kill_k₁ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : ((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((icSrc (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₃ X₄)))))) (((Word.assocInv
      X₈ X₉ X₁₀).comp (Word.whiskerR (Word.braid X₈ X₉) X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))).tensor (X₉.tensor (X₈.tensor X₁₀))))))).braids = (((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (((Word.assocInv X₈ X₉ X₁₀).comp
      (Word.whiskerR (Word.braid X₈ X₉) X₁₀)).comp (Word.assoc X₉ X₈ X₁₀)))).comp ((Word.whiskerR ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.braid X₃ X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄
      X₃))))))) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
/-- The station bookkeeping of `nu_braidNat_rebrConj X₃ X₄ Zb` at identity contexts. -/
theorem xcLA_nu_k₁' (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (nbT1 X₃ X₄ (X₅.tensor (X₆.tensor X₇)) (Word.id ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))))
      (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).braids = (nbS2 X₃ X₄ (X₅.tensor (X₆.tensor X₇)) (Word.id ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor
      X₇)))) (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLA_nu_k₂' (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (nbT2 X₃ X₄ (X₅.tensor (X₆.tensor X₇)) (Word.id ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))))
      (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).braids = (nbS3 X₃ X₄ (X₅.tensor (X₆.tensor X₇)) (Word.id ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor
      X₇)))) (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end XcLAKillProofs

end TwoDualizableData
end Cattrace
