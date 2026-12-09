import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_B.Whisk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.NbBetaL2a.Bridge

/-!
# XiCoreL_B, stage 3: the generic core (G1 worker D for G3's af404)

`xcLB_gen`: the slot's three factors — the interchange of the block `u₁` past `v`, the kill `ν_{X,Y}` of the first crossing pair
(under `U_{P₁} ⊗ (U_{P₂} ⊗ (_ ⊗ U_{R ⊗ t}))`), the interchange of `u₂` past `v` — equal the ten's kill `ν_{Y,X}` of the second pair,
for abstract blocks `u₁`, `u₂` (the lifted letters `⟦Y▷X⟧`, `⟦X▷Y⟧` with their regroupings) and abstract contexts given up to their
positioned braidings. Route: `rebrConj_exchange` (the kill past the second interchange), `xcLB_nuSymm_whisk` (first pair ↦ second
pair), `l2a_ic_kill` (the two interchanges and the kill before `v` ↦ the kill after `v`), the kill written on the left strand through
`xcLB_trW_rebrConj_ctx` and `xcLB_nest_whisk`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Gen
variable (P₁ P₂ X Y R t t' : Obj B) (v : Word t t') {s₀ s₁ : Obj B} (u₁ : Word s₀ s₁) (u₂ : Word s₁ s₀)
  (e : Word s₀ (P₁.tensor (P₂.tensor ((Y.tensor X).tensor R)))) (x : Word (P₁.tensor (P₂.tensor ((Y.tensor X).tensor R))) s₀)

/-- The kill of `u₁ ⊙ u₂` on the left strand: `ν_{Y,X}` under the whiskers, between the regroupings `e`, `x`. -/
noncomputable def xcLB_eta (he : e.braids = []) (hx : x.braids = [])
    (hu₁ : u₁.braids = [(P₁.strands ++ P₂.strands, Y.strands, X.strands)])
    (hu₂ : u₂.braids = [(P₁.strands ++ P₂.strands, X.strands, Y.strands)]) : (u₁.comp u₂).eval ≅ (Word.id s₀).eval :=
  rebrConj (u₁.comp u₂) (Word.id s₀) (ctxIso e (tlW P₁ (tlW P₂ (trW (nuW Y X) R))) x)
    (by
      have he' : e.braidsAux [] = [] := he
      have hx' : x.braidsAux [] = [] := hx
      have hu₁' : u₁.braidsAux [] = [(P₁.strands ++ P₂.strands, Y.strands, X.strands)] := hu₁
      have hu₂' : u₂.braidsAux [] = [(P₁.strands ++ P₂.strands, X.strands, Y.strands)] := hu₂
      simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, he', hx', hu₁', hu₂'])
    (by
      have he' : e.braidsAux [] = [] := he
      have hx' : x.braidsAux [] = [] := hx
      simp only [Word.braids, Word.braidsAux, List.append_nil, he', hx'])

/-- **The generic B core.** Stations `W1 … W4`, contexts `pre₁/post₁` (the interchange of `u₁` past `v`), `pre₂/post₂` (the kill
`ν_{X,Y}` of the first pair), `pre₃/post₃` (the interchange of `u₂` past `v`), `pre₄/post₄` (the kill `ν_{Y,X}` of the second pair);
`mid` the regroupings between the first kill and the second interchange, `β` the bracketing after the second pair's crossing. -/
theorem xcLB_gen (he : e.braids = []) (hx : x.braids = [])
    (hu₁ : u₁.braids = [(P₁.strands ++ P₂.strands, Y.strands, X.strands)])
    (hu₂ : u₂.braids = [(P₁.strands ++ P₂.strands, X.strands, Y.strands)])
    {a b : Obj B} {W1 W2 W3 W4 : Word a b}
    (pre₁ : Word a (s₀.tensor t)) (post₁ : Word (s₁.tensor t') b)
    (pre₂ : Word a (P₁.tensor (P₂.tensor ((X.tensor Y).tensor (R.tensor t)))))
    (post₂ : Word (P₁.tensor (P₂.tensor ((X.tensor Y).tensor (R.tensor t)))) b)
    (pre₃ : Word a (s₁.tensor t)) (post₃ : Word (s₀.tensor t') b)
    (pre₄ : Word a (P₁.tensor (P₂.tensor ((Y.tensor X).tensor (R.tensor t')))))
    (post₄ : Word (P₁.tensor (P₂.tensor ((Y.tensor X).tensor (R.tensor t')))) b)
    (mid : Word (P₁.tensor (P₂.tensor ((X.tensor Y).tensor (R.tensor t)))) (s₁.tensor t)) (hmid : mid.braids = [])
    (β : Word (P₁.tensor (P₂.tensor ((Y.tensor X).tensor (R.tensor t)))) (s₀.tensor t)) (hβ : β.braids = [])
    (hq₂ : post₂.braids = (mid.comp ((icSrc u₂ v).comp post₃)).braids)
    (hp₃ : pre₃.braids = (pre₂.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (X.tensor Y)) (R.tensor t)))).comp mid)).braids)
    (hp₁ : pre₁.braids = (pre₂.comp (xcLB_kappa P₁ P₂ X Y (R.tensor t))).braids)
    (hq₁ : post₁.braids = ((Word.whiskerR u₂ t').comp post₃).braids)
    (hp₄ : pre₄.braids = (pre₁.comp (Word.whiskerL s₀ v)).braids)
    (hq₄ : post₄.braids = post₃.braids)
    (h₁ : W1.braids = (pre₁.comp ((icSrc u₁ v).comp post₁)).braids) (h₂ : (pre₁.comp ((icTgt u₁ v).comp post₁)).braids = W2.braids)
    (h₃ : W2.braids = (pre₂.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) (R.tensor t)))).comp post₂)).braids)
    (h₄ : (pre₂.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (X.tensor Y)) (R.tensor t)))).comp post₂)).braids = W3.braids)
    (h₅ : W3.braids = (pre₃.comp ((icSrc u₂ v).comp post₃)).braids) (h₆ : (pre₃.comp ((icTgt u₂ v).comp post₃)).braids = W4.braids)
    (h₇ : W1.braids = (pre₄.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ((Word.braid Y X).comp (Word.braid X Y)) (R.tensor t')))).comp post₄)).braids)
    (h₈ : (pre₄.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (Y.tensor X)) (R.tensor t')))).comp post₄)).braids = W4.braids) :
    rebrConj W1 W2 (ctxIso pre₁ (icW' u₁ v) post₁) h₁ h₂ ≪≫
      (rebrConj W2 W3 (ctxIso pre₂ (tlW P₁ (tlW P₂ (trW (nuW X Y) (R.tensor t)))) post₂) h₃ h₄ ≪≫
        rebrConj W3 W4 (ctxIso pre₃ (icW' u₂ v) post₃) h₅ h₆) =
    rebrConj W1 W4 (ctxIso pre₄ (tlW P₁ (tlW P₂ (trW (nuW Y X) (R.tensor t')))) post₄) h₇ h₈ := by
  -- the braid facts, on `braidsAux`
  have he' : e.braidsAux [] = [] := he
  have hx' : x.braidsAux [] = [] := hx
  have hmid' : mid.braidsAux [] = [] := hmid
  have hβ' : β.braidsAux [] = [] := hβ
  have hu₁' : u₁.braidsAux [] = [(P₁.strands ++ P₂.strands, Y.strands, X.strands)] := hu₁
  have hu₂' : u₂.braidsAux [] = [(P₁.strands ++ P₂.strands, X.strands, Y.strands)] := hu₂
  have hq₂' : post₂.braidsAux [] = mid.braidsAux [] ++ ((v.braidsAux s₁.strands ++ u₂.braidsAux []) ++ post₃.braidsAux []) := by
    simpa only [Word.braids, Word.braidsAux, List.nil_append] using hq₂
  have hp₃' : pre₃.braidsAux [] = pre₂.braidsAux [] ++ mid.braidsAux [] := by
    simpa only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil] using hp₃
  have hp₁' : pre₁.braidsAux [] = pre₂.braidsAux [] ++ [(P₁.strands ++ P₂.strands, X.strands, Y.strands)] := by
    simpa only [Word.braids, Word.braidsAux, List.nil_append] using hp₁
  have hq₁' : post₁.braidsAux [] = u₂.braidsAux [] ++ post₃.braidsAux [] := by
    simpa only [Word.braids, Word.braidsAux] using hq₁
  have hp₄' : pre₄.braidsAux [] = pre₁.braidsAux [] ++ v.braidsAux s₀.strands := by
    simpa only [Word.braids, Word.braidsAux, List.nil_append] using hp₄
  have hq₄' : post₄.braidsAux [] = post₃.braidsAux [] := hq₄
  -- the kill of `u₁ ⊙ u₂` on the left strand, and the interchange/kill bridge with `A := W2`, `M := W1`, `C := W4`
  have k₁ : W2.braids = (pre₁.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post₃))).braids :=
    h₂.symm.trans (braids_compL pre₁ (braids_compL (icTgt u₁ v) hq₁))
  have k₂ : (pre₁.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post₃))).braids = W1.braids :=
    (braids_compL pre₁ (braids_compL (icSrc u₁ v) hq₁)).symm.trans h₁.symm
  have k₃ : W1.braids = ((pre₁.comp (Word.whiskerL s₀ v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post₃)).braids :=
    h₁.trans (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hq₁'])
  have k₄ : ((pre₁.comp (Word.whiskerL s₀ v)).comp ((Word.whiskerR (Word.id s₀) t').comp post₃)).braids = W4.braids :=
    Eq.trans (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₁', hp₃', hmid', hu₂']) h₆
  have hK := l2a_ic_kill pre₁ u₁ u₂ v post₃ (xcLB_eta P₁ P₂ X Y R u₁ u₂ e x he hx hu₁ hu₂) (A := W2) (M := W1) (C := W4) k₁ k₂ k₃ k₄
  -- (A) the ten's kill is the kill after `v` on the left strand
  have hNU2 : rebrConj W1 W4 (ctxIso pre₄ (tlW P₁ (tlW P₂ (trW (nuW Y X) (R.tensor t')))) post₄) h₇ h₈ =
      rebrConj W1 W4 (ctxIso (pre₁.comp (Word.whiskerL s₀ v)) (trW (xcLB_eta P₁ P₂ X Y R u₁ u₂ e x he hx hu₁ hu₂) t') post₃) k₃ k₄ := by
    symm
    unfold xcLB_eta
    erw [xcLB_trW_rebrConj_ctx t' (tlW P₁ (tlW P₂ (trW (nuW Y X) R))) e x (pre₁.comp (Word.whiskerL s₀ v)) post₃]
    rw [rebrConj_ctx' (trW (tlW P₁ (tlW P₂ (trW (nuW Y X) R))) t') ((pre₁.comp (Word.whiskerL s₀ v)).comp (Word.whiskerR e t'))
      ((xcLB_nestA P₁ P₂ R t' (Y.tensor X)).comp ((xcLB_nestAInv P₁ P₂ R t' (Y.tensor X)).comp ((Word.whiskerR x t').comp post₃))) rfl
      (by simp only [Word.braids, Word.braidsAux, List.nil_append])]
    rw [xcLB_nest_whisk P₁ P₂ R t' (nuW Y X) ((pre₁.comp (Word.whiskerL s₀ v)).comp (Word.whiskerR e t'))
      ((xcLB_nestAInv P₁ P₂ R t' (Y.tensor X)).comp ((Word.whiskerR x t').comp post₃))]
    rotate_left
    · refine h₇.trans ?_
      simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₄', hq₄', he', hx']
    · refine Eq.trans ?_ h₈
      simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₄', hq₄', he', hx']
    rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (trW (nuW Y X) (R.tensor t')))) pre₄ post₄
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, hp₄', he'])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, hq₄', hx'])]
  -- (B) the slot's kill and second interchange: exchanged, the kill moved to the second pair, then written on the left strand
  have hL : rebrConj W2 W3 (ctxIso pre₂ (tlW P₁ (tlW P₂ (trW (nuW X Y) (R.tensor t)))) post₂) h₃ h₄ ≪≫
        rebrConj W3 W4 (ctxIso pre₃ (icW' u₂ v) post₃) h₅ h₆ =
      rebrConj W2 (icSrc₁ pre₁ u₁ u₂ v post₃) (ctxIso (pre₁.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post₃)
          (k₁.trans (l2a_br₁ pre₁ u₁ u₂ v post₃)) rfl ≪≫
        rebrConj (icSrc₁ pre₁ u₁ u₂ v post₃) W4
          (ctxIso pre₁ (trW (xcLB_eta P₁ P₂ X Y R u₁ u₂ e x he hx hu₁ hu₂) t) ((Word.whiskerL s₀ v).comp post₃))
          (l2a_br₂ pre₁ u₁ u₂ v post₃) ((l2a_br₃ pre₁ v post₃).trans k₄) := by
    -- the contexts of the exchange, and its middle station
    rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (trW (nuW X Y) (R.tensor t)))) pre₂ (mid.comp ((icSrc u₂ v).comp post₃)) rfl hq₂]
    rw [rebrConj_ctx' (icW' u₂ v)
      (pre₂.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (X.tensor Y)) (R.tensor t)))).comp mid)) post₃ hp₃ rfl]
    rw [rebrConj_trans_rebrConj_mid (b' := exT1 pre₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (X.tensor Y)) (R.tensor t))))
      mid (icSrc u₂ v) post₃) _ _ _ _ _ _ (id rfl)
      (braids_exT1_S2 pre₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (X.tensor Y)) (R.tensor t)))) mid (icSrc u₂ v) post₃)]
    rw [rebrConj_exchange pre₂ (tlW P₁ (tlW P₂ (trW (nuW X Y) (R.tensor t)))) mid (icW' u₂ v) post₃
      (M' := exM pre₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) (R.tensor t)))) mid (icTgt u₂ v) post₃)
      (k₂ := id rfl) (k₂' := braids_exM_S2' _ _ _ _ _)]
    rotate_left
    · refine h₃.trans ?_
      simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hq₂']
    · refine Eq.trans ?_ h₆
      simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hp₃']
    -- the kill moved to the second pair
    rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (trW (nuW X Y) (R.tensor t)))) pre₂
      ((xcLB_kappa P₁ P₂ X Y (R.tensor t)).comp (β.comp ((Word.whiskerL s₀ v).comp post₃))) rfl
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hmid', hu₂', hβ'])]
    rw [xcLB_nuSymm_whisk P₁ P₂ X Y (R.tensor t) pre₂ (β.comp ((Word.whiskerL s₀ v).comp post₃))]
    rotate_left
    · simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hmid', hu₂', hβ']
    · refine Eq.trans ?_ h₆
      simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₃', hmid', hu₂', hβ']
    -- the first interchange in the bridge's context, and the bridge's middle station
    rw [rebrConj_ctx' (icW' u₂ v) (pre₁.comp (Word.whiskerR u₁ t)) post₃
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₁', hu₁', hmid']) rfl]
    rw [rebrConj_trans_rebrConj_mid (b' := icSrc₁ pre₁ u₁ u₂ v post₃) _ _ _ _ _ _ (id rfl)
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hp₁', hu₁', hu₂', hβ'])]
    -- the bridge's kill on the left strand, in the same context
    unfold xcLB_eta
    erw [xcLB_trW_rebrConj_ctx t (tlW P₁ (tlW P₂ (trW (nuW Y X) R))) e x pre₁ ((Word.whiskerL s₀ v).comp post₃)]
    rw [rebrConj_ctx' (trW (tlW P₁ (tlW P₂ (trW (nuW Y X) R))) t) (pre₁.comp (Word.whiskerR e t))
      ((xcLB_nestA P₁ P₂ R t (Y.tensor X)).comp ((xcLB_nestAInv P₁ P₂ R t (Y.tensor X)).comp ((Word.whiskerR x t).comp ((Word.whiskerL s₀ v).comp post₃)))) rfl
      (by simp only [Word.braids, Word.braidsAux, List.nil_append])]
    rw [xcLB_nest_whisk P₁ P₂ R t (nuW Y X) (pre₁.comp (Word.whiskerR e t))
      ((xcLB_nestAInv P₁ P₂ R t (Y.tensor X)).comp ((Word.whiskerR x t).comp ((Word.whiskerL s₀ v).comp post₃)))]
    rotate_left
    · simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₁', hu₁', hu₂', he', hx']
    · refine Eq.trans ?_ h₆
      simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hp₃', hp₁', hmid', hu₂', he', hx']
    rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (trW (nuW Y X) (R.tensor t))))
      (pre := (pre₁.comp (Word.whiskerR e t)).comp (xcLB_nestA P₁ P₂ R t (Y.tensor X)))
      (post := (xcLB_nestAInv P₁ P₂ R t (Y.tensor X)).comp ((Word.whiskerR x t).comp ((Word.whiskerL s₀ v).comp post₃)))
      (pre₂.comp (xcLB_kappa P₁ P₂ X Y (R.tensor t))) (β.comp ((Word.whiskerL s₀ v).comp post₃))
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, hp₁', he'])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, hx', hβ'])]
  -- assembly
  rw [hL, hNU2]
  have hN := (Iso.symm_self_id_assoc (rebrConj W2 W1 (ctxIso pre₁ (icW u₁ v) ((Word.whiskerR u₂ t').comp post₃)) k₁ k₂)
    (rebrConj W1 W4 (ctxIso (pre₁.comp (Word.whiskerL s₀ v)) (trW (xcLB_eta P₁ P₂ X Y R u₁ u₂ e x he hx hu₁ hu₂) t') post₃) k₃ k₄)).symm
  rw [hK] at hN
  rw [hN, rebrConj_trans_rebr, rebrConj_symm, ctxIso_symm, icW_symm]
  rw [rebrConj_ctx' (icW' u₁ v) pre₁ post₁ rfl hq₁.symm]

end Gen

end TwoDualizableData
end Cattrace
