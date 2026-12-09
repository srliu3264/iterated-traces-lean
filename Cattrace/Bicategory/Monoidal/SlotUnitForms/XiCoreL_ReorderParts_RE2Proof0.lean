import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiTlSplitTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcSymmTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiExcursionLaw
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRestationTools

/-! # `XiCoreL_ReorderParts_RE2Proof0`: generic laws for the unmerging of a merged-letter interchange (`xL_reorderParts_RE2`)

Helpers of `xL_reorderParts_RE2` (G4 worker xlRE2, 2026-10-27), all generic in the words and the stations, each a landed law read in the
direction the generated proofs use (`icW` = `(icW' u v).symm` after `simp only [icW'_symm]`), with the right side's braids proofs derived
from the left's so that a single `rw` applies them (the braids proofs of the pattern side implicit, unified from the goal):
* `xL_rpRE2_natR`, `_assoc`: the interchange `icW u v'` preceded by a cell `η : v ≅ v'` on its right block (after `u` in the word) is
  `icW u v` followed by the cell before `u` (`icW_natural_right_rebrConj`, IcBlockShift, read right to left) — the "unmerge";
* `xL_rpRE2_icW_pre_free_right`, `xL_rpRE2_icW_post_free_right`: a braid-free prefix / suffix of the right block moves into the context
  (the `icW` twins of `rebrConj_icW'_pre_free_right` / `_post_free_right`, XiIcCongrTools, by `Iso.symm`);
* `xL_rpRE2_icW_congr_right`: the right block replaced by a braids-equal word of the same ends (`rebrConj_icW_congr_right`, XiIcSymmTools);
* `xL_rpRE2_tl_nest₅/₆`, `xL_rpRE2_tl_flat₅/₆`: a flat whisker `tlW (Q₁ ⊗ (… ⊗ Qₖ)) η` is the `k` nested whiskers `tlW Q₁ (… (tlW Qₖ η))`
  in braids-equal contexts (the pattern of `xLal_tl_nest₇`, XiTlSplitTools), both directions;
* `xL_rpRE2_restation₁₅`: the 15-factor re-stationing (the right side `xL_rpRE2_U ≪≫ xL_rpRE2_F1` has 15 `rebrConj` factors once the
  closing `rebr` is absorbed by `rebrConj_trans_rebr`).
No `sorry`; axioms: the standard three, and `sorryAx` only through `rebr` (the bookkeeping node). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- A chain of 15 `rebrConj` factors re-stationed at braids-equal intermediate stations `b₁' … b₁₄'` (the pattern of
`rebrConj_restation₁₂`, XiRestationTools). -/
theorem xL_rpRE2_restation₁₅ {s t : Obj B} {a c b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃ b₁₄ b₁' b₂' b₃' b₄' b₅' b₆' b₇' b₈' b₉' b₁₀' b₁₁' b₁₂' b₁₃'
    b₁₄' u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆ u₇ v₇ u₈ v₈ u₉ v₉ u₁₀ v₁₀ u₁₁ v₁₁ u₁₂ v₁₂ u₁₃ v₁₃ u₁₄ v₁₄ u₁₅ v₁₅ : Word s t} (η₁ : u₁.eval ≅ v₁.eval)
    (η₂ : u₂.eval ≅ v₂.eval) (η₃ : u₃.eval ≅ v₃.eval) (η₄ : u₄.eval ≅ v₄.eval) (η₅ : u₅.eval ≅ v₅.eval) (η₆ : u₆.eval ≅ v₆.eval) (η₇ : u₇.eval ≅
    v₇.eval) (η₈ : u₈.eval ≅ v₈.eval) (η₉ : u₉.eval ≅ v₉.eval) (η₁₀ : u₁₀.eval ≅ v₁₀.eval) (η₁₁ : u₁₁.eval ≅ v₁₁.eval) (η₁₂ : u₁₂.eval ≅ v₁₂.eval)
    (η₁₃ : u₁₃.eval ≅ v₁₃.eval) (η₁₄ : u₁₄.eval ≅ v₁₄.eval) (η₁₅ : u₁₅.eval ≅ v₁₅.eval) {h₁ : a.braids = u₁.braids} {h₂ : v₁.braids = b₁.braids} {h₃ :
    b₁.braids = u₂.braids} {h₄ : v₂.braids = b₂.braids} {h₅ : b₂.braids = u₃.braids} {h₆ : v₃.braids = b₃.braids} {h₇ : b₃.braids = u₄.braids} {h₈ :
    v₄.braids = b₄.braids} {h₉ : b₄.braids = u₅.braids} {h₁₀ : v₅.braids = b₅.braids} {h₁₁ : b₅.braids = u₆.braids} {h₁₂ : v₆.braids = b₆.braids} {h₁₃
    : b₆.braids = u₇.braids} {h₁₄ : v₇.braids = b₇.braids} {h₁₅ : b₇.braids = u₈.braids} {h₁₆ : v₈.braids = b₈.braids} {h₁₇ : b₈.braids = u₉.braids}
    {h₁₈ : v₉.braids = b₉.braids} {h₁₉ : b₉.braids = u₁₀.braids} {h₂₀ : v₁₀.braids = b₁₀.braids} {h₂₁ : b₁₀.braids = u₁₁.braids} {h₂₂ : v₁₁.braids =
    b₁₁.braids} {h₂₃ : b₁₁.braids = u₁₂.braids} {h₂₄ : v₁₂.braids = b₁₂.braids} {h₂₅ : b₁₂.braids = u₁₃.braids} {h₂₆ : v₁₃.braids = b₁₃.braids} {h₂₇ :
    b₁₃.braids = u₁₄.braids} {h₂₈ : v₁₄.braids = b₁₄.braids} {h₂₉ : b₁₄.braids = u₁₅.braids} {h₃₀ : v₁₅.braids = c.braids} (k₁ : b₁.braids =
    b₁'.braids) (k₂ : b₂.braids = b₂'.braids) (k₃ : b₃.braids = b₃'.braids) (k₄ : b₄.braids = b₄'.braids) (k₅ : b₅.braids = b₅'.braids) (k₆ :
    b₆.braids = b₆'.braids) (k₇ : b₇.braids = b₇'.braids) (k₈ : b₈.braids = b₈'.braids) (k₉ : b₉.braids = b₉'.braids) (k₁₀ : b₁₀.braids = b₁₀'.braids)
    (k₁₁ : b₁₁.braids = b₁₁'.braids) (k₁₂ : b₁₂.braids = b₁₂'.braids) (k₁₃ : b₁₃.braids = b₁₃'.braids) (k₁₄ : b₁₄.braids = b₁₄'.braids) :
    rebrConj a b₁ η₁ h₁ h₂ ≪≫ (rebrConj b₁ b₂ η₂ h₃ h₄ ≪≫ (rebrConj b₂ b₃ η₃ h₅ h₆ ≪≫ (rebrConj b₃ b₄ η₄ h₇ h₈ ≪≫ (rebrConj b₄ b₅ η₅ h₉ h₁₀ ≪≫
        (rebrConj b₅ b₆ η₆ h₁₁ h₁₂ ≪≫ (rebrConj b₆ b₇ η₇ h₁₃ h₁₄ ≪≫ (rebrConj b₇ b₈ η₈ h₁₅ h₁₆ ≪≫ (rebrConj b₈ b₉ η₉ h₁₇ h₁₈ ≪≫ (rebrConj b₉ b₁₀ η₁₀
        h₁₉ h₂₀ ≪≫ (rebrConj b₁₀ b₁₁ η₁₁ h₂₁ h₂₂ ≪≫ (rebrConj b₁₁ b₁₂ η₁₂ h₂₃ h₂₄ ≪≫ (rebrConj b₁₂ b₁₃ η₁₃ h₂₅ h₂₆ ≪≫ (rebrConj b₁₃ b₁₄ η₁₄ h₂₇ h₂₈ ≪≫
        (rebrConj b₁₄ c η₁₅ h₂₉ h₃₀)))))))))))))) =
      rebrConj a b₁' η₁ h₁ (h₂.trans k₁) ≪≫ (rebrConj b₁' b₂' η₂ (k₁.symm.trans h₃) (h₄.trans k₂) ≪≫ (rebrConj b₂' b₃' η₃ (k₂.symm.trans h₅) (h₆.trans
          k₃) ≪≫ (rebrConj b₃' b₄' η₄ (k₃.symm.trans h₇) (h₈.trans k₄) ≪≫ (rebrConj b₄' b₅' η₅ (k₄.symm.trans h₉) (h₁₀.trans k₅) ≪≫ (rebrConj b₅' b₆'
          η₆ (k₅.symm.trans h₁₁) (h₁₂.trans k₆) ≪≫ (rebrConj b₆' b₇' η₇ (k₆.symm.trans h₁₃) (h₁₄.trans k₇) ≪≫ (rebrConj b₇' b₈' η₈ (k₇.symm.trans h₁₅)
          (h₁₆.trans k₈) ≪≫ (rebrConj b₈' b₉' η₉ (k₈.symm.trans h₁₇) (h₁₈.trans k₉) ≪≫ (rebrConj b₉' b₁₀' η₁₀ (k₉.symm.trans h₁₉) (h₂₀.trans k₁₀) ≪≫
          (rebrConj b₁₀' b₁₁' η₁₁ (k₁₀.symm.trans h₂₁) (h₂₂.trans k₁₁) ≪≫ (rebrConj b₁₁' b₁₂' η₁₂ (k₁₁.symm.trans h₂₃) (h₂₄.trans k₁₂) ≪≫ (rebrConj
          b₁₂' b₁₃' η₁₃ (k₁₂.symm.trans h₂₅) (h₂₆.trans k₁₃) ≪≫ (rebrConj b₁₃' b₁₄' η₁₄ (k₁₃.symm.trans h₂₇) (h₂₈.trans k₁₄) ≪≫ (rebrConj b₁₄' c η₁₅
          (k₁₄.symm.trans h₂₉) h₃₀)))))))))))))) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

end BraidedMonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section NaturalRight

variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval) (post : Word (s'.tensor t') b)

/-- **Unmerge**: a cell `η : v ≅ v'` on the right block after `u`, then the interchange `icW u v'`, is the interchange `icW u v` then the
cell before `u` (`icW_natural_right_rebrConj` right to left); `M` is the new intermediate station. -/
theorem xL_rpRE2_natR (M : Word a b) {A M' C : Word a b}
    {k₁ : A.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids}
    {k₂ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = M'.braids}
    {k₃ : M'.braids = (pre.comp ((icTgt u v').comp post)).braids} {k₄ : (pre.comp ((icSrc u v').comp post)).braids = C.braids}
    (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids) :
    rebrConj A M' (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) k₁ k₂ ≪≫ rebrConj M' C (ctxIso pre (icW u v') post) k₃ k₄ =
      rebrConj A M (ctxIso pre (icW u v) post) (k₁.trans (braids_natR_tgt pre u post v).symm) h₂ ≪≫
        rebrConj M C (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) (h₂.symm.trans (braids_natR_src pre u post v))
          ((braids_natR_src pre u post v').symm.trans k₄) :=
  (icW_natural_right_rebrConj pre u η post (k₁.trans (braids_natR_tgt pre u post v).symm) h₂ (h₂.symm.trans (braids_natR_src pre u post v))
    ((braids_natR_src pre u post v').symm.trans k₄) k₁ k₂ k₃ k₄).symm

/-- `xL_rpRE2_natR` under a right-nested continuation `R`. -/
theorem xL_rpRE2_natR_assoc (M : Word a b) {A M' C : Word a b}
    {k₁ : A.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids}
    {k₂ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = M'.braids}
    {k₃ : M'.braids = (pre.comp ((icTgt u v').comp post)).braids} {k₄ : (pre.comp ((icSrc u v').comp post)).braids = C.braids}
    (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids) {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M' (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) k₁ k₂ ≪≫ (rebrConj M' C (ctxIso pre (icW u v') post) k₃ k₄ ≪≫ R) =
      rebrConj A M (ctxIso pre (icW u v) post) (k₁.trans (braids_natR_tgt pre u post v).symm) h₂ ≪≫
        (rebrConj M C (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) (h₂.symm.trans (braids_natR_src pre u post v))
          ((braids_natR_src pre u post v').symm.trans k₄) ≪≫ R) := by
  rw [← Iso.trans_assoc, xL_rpRE2_natR pre u η post M (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) h₂, Iso.trans_assoc]

end NaturalRight

section Free

variable {a b s s' t t' : Obj B}

/-- **A braid-free prefix of the right block moves into the context**, `icW` direction: `icW u (C ⊙ v)` in `(pre, post)` is `icW u v` in
`(pre ⊙ (s ◁ C), post)` (`rebrConj_icW'_pre_free_right` by `Iso.symm`). -/
theorem xL_rpRE2_icW_pre_free_right {t₀ : Obj B} (pre : Word a (s.tensor t₀)) (u : Word s s') (C : Word t₀ t) (v : Word t t')
    (post : Word (s'.tensor t') b) (hC : C.braids = []) (hc : (icSrc u C).braids = (icTgt u C).braids) {X Y : Word a b}
    (h₁ : X.braids = (pre.comp ((icTgt u (C.comp v)).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u (C.comp v)).comp post)).braids = Y.braids) :
    rebrConj X Y (ctxIso pre (icW u (C.comp v)) post) h₁ h₂ =
      rebrConj X Y (ctxIso (pre.comp (Word.whiskerL s C)) (icW u v) post)
        (h₁.trans ((braids_icTgtR₂ pre u C v post).symm.trans ((braids_compL pre (braids_compR hc.symm ((Word.whiskerL s' v).comp post))).trans
          (braids_icTgtR₁ pre u C v post).symm)))
        ((braids_icSrcR₁ pre u C v post).symm.trans h₂) := by
  have e := congrArg Iso.symm (rebrConj_icW'_pre_free_right pre u C v post hC hc (X := Y) (Y := X) h₂.symm h₁.symm)
  simpa only [rebrConj_symm, ctxIso_symm, icW'_symm] using e

/-- **A braid-free suffix of the right block moves into the context**, `icW` direction: `icW u (v ⊙ C')` in `(pre, post)` is `icW u v` in
`(pre, (s' ◁ C') ⊙ post)` (`rebrConj_icW'_post_free_right` by `Iso.symm`). -/
theorem xL_rpRE2_icW_post_free_right {t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v : Word t t') (C' : Word t' t'')
    (post : Word (s'.tensor t'') b) (hC : C'.braids = []) (hc : (icSrc u C').braids = (icTgt u C').braids) {X Y : Word a b}
    (h₁ : X.braids = (pre.comp ((icTgt u (v.comp C')).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u (v.comp C')).comp post)).braids = Y.braids) :
    rebrConj X Y (ctxIso pre (icW u (v.comp C')) post) h₁ h₂ =
      rebrConj X Y (ctxIso pre (icW u v) ((Word.whiskerL s' C').comp post))
        (h₁.trans (braids_icTgtR₂ pre u v C' post).symm)
        (((braids_icTgtR₁ pre u v C' post).symm.trans ((braids_compL (pre.comp (Word.whiskerL s v)) (braids_compR hc.symm post)).trans
          (braids_icSrcR₁ pre u v C' post).symm)).trans h₂) := by
  have e := congrArg Iso.symm (rebrConj_icW'_post_free_right pre u v C' post hC hc (X := Y) (Y := X) h₂.symm h₁.symm)
  simpa only [rebrConj_symm, ctxIso_symm, icW'_symm] using e

/-- The right block of `icW u v` replaced by a braids-equal word `v'` with the same ends (`rebrConj_icW_congr_right`), the new
braids proofs derived from the given ones. -/
theorem xL_rpRE2_icW_congr_right (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (hv : v.braids = v'.braids)
    (post : Word (s'.tensor t') b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW u v) post) h₁ h₂ =
      rebrConj A C (ctxIso pre (icW u v') post)
        (h₁.trans (braids_compL pre (braids_compR (braids_compL (Word.whiskerR u t) (braids_whiskerL s' hv)) post)))
        ((braids_compL pre (braids_compR (braids_compR (braids_whiskerL s hv) (Word.whiskerR u t')) post)).symm.trans h₂) :=
  rebrConj_icW_congr_right pre u hv post h₁ h₂ _ _

end Free

section TlNest

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
/-- The braids of a flat whisker by 5 right-nested strands and of the 5 nested whiskers agree, in braids-equal contexts. -/
theorem xL_rpRE2_braids_tl_nest₅ (Q₁ Q₂ Q₃ Q₄ Q₅ : Obj B) {m n : Obj B} (w : Word m n) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor n) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor m)))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor n))))) b) (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) :
    (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) w).comp post)).braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ w))))).comp post')).braids := by
  have hp' : pre'.braidsAux [] = pre.braidsAux [] := hp
  have hq' : post'.braidsAux [] = post.braidsAux [] := hq
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp', hq']

set_option linter.unusedSimpArgs false in
/-- **A flat whisker by 5 right-nested strands is the 5 nested whiskers**, in any braids-equal contexts (`xLal_tl_split₀ … ₃`, XiCoreL_AlignTools/2, and `rebrConj_ctx'`;
the pattern of `xLal_tl_nest₇`, XiTlSplitTools); the right side's proofs derived from the left's. -/
theorem xL_rpRE2_tl_nest₅ (Q₁ Q₂ Q₃ Q₄ Q₅ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor m))
    (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor n) b) (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor m)))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor n))))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) ws).comp post)).braids) (h₂ : (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) wt).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) η) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ η))))) post') (h₁.trans (xL_rpRE2_braids_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ ws pre post pre' post' hp hq))
        ((xL_rpRE2_braids_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ wt pre post pre' post' hp hq).symm.trans h₂) := by
  rw [xLal_tl_split₀ η Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅))) pre post, xLal_tl_split₁ η Q₁ Q₂ (Q₃.tensor (Q₄.tensor Q₅)), xLal_tl_split₂ η Q₁ Q₂ Q₃ (Q₄.tensor Q₅), xLal_tl_split₃ η Q₁ Q₂ Q₃ Q₄ Q₅,
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ η))))) pre' post'
      (by have := hp; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)
      (by have := hq; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)]

/-- `xL_rpRE2_tl_nest₅` read from the nested side: the 5 nested whiskers are the flat whisker, in any braids-equal contexts. -/
theorem xL_rpRE2_tl_flat₅ (Q₁ Q₂ Q₃ Q₄ Q₅ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B} (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor m))))))
    (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor n))))) b) (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor n) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ ws))))).comp post')).braids) (h₂ : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ wt))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ η))))) post') h₁ h₂ =
      rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) η) post) (h₁.trans (xL_rpRE2_braids_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ ws pre post pre' post' hp hq).symm)
        ((xL_rpRE2_braids_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ wt pre post pre' post' hp hq).trans h₂) :=
  (xL_rpRE2_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ η pre post pre' post' hp hq (h₁.trans (xL_rpRE2_braids_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ ws pre post pre' post' hp hq).symm)
    ((xL_rpRE2_braids_tl_nest₅ Q₁ Q₂ Q₃ Q₄ Q₅ wt pre post pre' post' hp hq).trans h₂)).symm

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
/-- The braids of a flat whisker by 6 right-nested strands and of the 6 nested whiskers agree, in braids-equal contexts. -/
theorem xL_rpRE2_braids_tl_nest₆ (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Obj B) {m n : Obj B} (w : Word m n) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor n) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor m))))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor n)))))) b) (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) :
    (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) w).comp post)).braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ w)))))).comp post')).braids := by
  have hp' : pre'.braidsAux [] = pre.braidsAux [] := hp
  have hq' : post'.braidsAux [] = post.braidsAux [] := hq
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp', hq']

set_option linter.unusedSimpArgs false in
/-- **A flat whisker by 6 right-nested strands is the 6 nested whiskers**, in any braids-equal contexts (`xLal_tl_split₀ … ₄`, XiCoreL_AlignTools/2, and `rebrConj_ctx'`;
the pattern of `xLal_tl_nest₇`, XiTlSplitTools); the right side's proofs derived from the left's. -/
theorem xL_rpRE2_tl_nest₆ (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor m))
    (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor n) b) (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor m))))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor n)))))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) ws).comp post)).braids) (h₂ : (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) wt).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) η) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ η)))))) post') (h₁.trans (xL_rpRE2_braids_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ ws pre post pre' post' hp hq))
        ((xL_rpRE2_braids_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ wt pre post pre' post' hp hq).symm.trans h₂) := by
  rw [xLal_tl_split₀ η Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆)))) pre post, xLal_tl_split₁ η Q₁ Q₂ (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))), xLal_tl_split₂ η Q₁ Q₂ Q₃ (Q₄.tensor (Q₅.tensor Q₆)), xLal_tl_split₃ η Q₁ Q₂ Q₃ Q₄ (Q₅.tensor Q₆), xLal_tl_split₄ η Q₁ Q₂ Q₃ Q₄ Q₅ Q₆,
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ η)))))) pre' post'
      (by have := hp; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)
      (by have := hq; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)]

/-- `xL_rpRE2_tl_nest₆` read from the nested side: the 6 nested whiskers are the flat whisker, in any braids-equal contexts. -/
theorem xL_rpRE2_tl_flat₆ (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B} (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor m)))))))
    (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor n)))))) b) (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor n) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ ws)))))).comp post')).braids) (h₂ : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ wt)))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ η)))))) post') h₁ h₂ =
      rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) η) post) (h₁.trans (xL_rpRE2_braids_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ ws pre post pre' post' hp hq).symm)
        ((xL_rpRE2_braids_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ wt pre post pre' post' hp hq).trans h₂) :=
  (xL_rpRE2_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ η pre post pre' post' hp hq (h₁.trans (xL_rpRE2_braids_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ ws pre post pre' post' hp hq).symm)
    ((xL_rpRE2_braids_tl_nest₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ wt pre post pre' post' hp hq).trans h₂)).symm

end TlNest

end TwoDualizableData

end Cattrace
