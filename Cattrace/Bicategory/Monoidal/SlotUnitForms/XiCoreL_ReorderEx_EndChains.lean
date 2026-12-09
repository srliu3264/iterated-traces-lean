import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc

/-! # `XiCoreL_ReorderEx_EndChains`: framed chain lemmas for the non-canonical End regions of the exchange schedule

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderEx_EndChains` (G2 worker a652, 2026-10-27, for ad64's 3b-B End statements
`xL_rx_end_XE2a`, `_XE2b`, `_XE3a`, `_E3t`). In these regions the stage-67 instances and the parts' chain have the same atoms and the same
`post` contexts factor by factor; only the `pre` contexts are bracketed differently (the stage chain carries the bracketings produced by the
E-region merges, the parts restart canonically at the cut), and the stations differ. `xL_rxEnd_chain₁`, `…₁₃`, `…₁₅` (with the junction
`rebr`s at both ends and the continuation `rest`) and `xL_rxEnd_chainIn₃` (junction `rebr` at the start only) state the equality generically:
`rebrConj_ctx'` (MergeAssoc) moves each context onto the parts' spelling, then the hom-level restation
`ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]` (as the canonical End lemmas and
`XiRestationTools`) collapses the stations and the junction `rebr`s. Every braids proof of both chains is a free variable, so a lemma applies
by `refine … ?_ … ?_ rest` and leaves only the `pre` braids goals, closed by `simp only [Word.braids, …]`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- 1 `ctxIso` factor(s) whose `pre` contexts differ only up to braids (the atoms and `post`s shared), framed by the bookkeeping `rebr`s `x → x'`, `y′ → y` and a continuation `rest`: `rebrConj_ctx'` per factor, then every station collapses (`rebr_hom_trans`). All braids proofs of both chains are free variables, so the lemma applies by unification: `refine xL_rxEnd_chain₁ ?_ … ?_ rest` leaves the `pre` braids goals. -/
theorem xL_rxEnd_chain₁
    {a b : Obj B} {x x' y y' : Word a b}
    {m₀ n₀ : Obj B}
    {ws₀ wt₀ : Word m₀ n₀}
    {η₀ : ws₀.eval ≅ wt₀.eval}
    {pre₀ pre₀' : Word a m₀} {post₀ : Word n₀ b}
    (hp₀ : pre₀.braids = pre₀'.braids)
    {k₁ : x.braids = (pre₀.comp (ws₀.comp post₀)).braids} {k₂ : (pre₀.comp (wt₀.comp post₀)).braids = y.braids}
    {hx : x.braids = x'.braids} {hy : y'.braids = y.braids}
    {l₁ : x'.braids = (pre₀'.comp (ws₀.comp post₀)).braids} {l₂ : (pre₀'.comp (wt₀.comp post₀)).braids = y'.braids}
    {T : a.eval ⟶ b.eval} (rest : y.eval ≅ T) :
    rebrConj x y (ctxIso pre₀ η₀ post₀) k₁ k₂ ≪≫ (rest) =
      rebr x x' hx ≪≫ (rebrConj x' y' (ctxIso pre₀' η₀ post₀) l₁ l₂ ≪≫ (rebr y' y hy ≪≫ rest)) := by
  rw [rebrConj_ctx' η₀ pre₀' post₀ hp₀ rfl]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

/-- 3 `ctxIso` factor(s) whose `pre` contexts differ only up to braids (the atoms and `post`s shared), framed by the bookkeeping `rebr`s `x → x'`: `rebrConj_ctx'` per factor, then every station collapses (`rebr_hom_trans`). All braids proofs of both chains are free variables, so the lemma applies by unification: `refine xL_rxEnd_chainIn₃ ?_ … ?_` leaves the `pre` braids goals. -/
theorem xL_rxEnd_chainIn₃
    {a b : Obj B} {x x' y a₁ a₂ b₁ b₂ : Word a b}
    {m₀ n₀ m₁ n₁ m₂ n₂ : Obj B}
    {ws₀ wt₀ : Word m₀ n₀}
    {ws₁ wt₁ : Word m₁ n₁}
    {ws₂ wt₂ : Word m₂ n₂}
    {η₀ : ws₀.eval ≅ wt₀.eval}
    {η₁ : ws₁.eval ≅ wt₁.eval}
    {η₂ : ws₂.eval ≅ wt₂.eval}
    {pre₀ pre₀' : Word a m₀} {post₀ : Word n₀ b}
    {pre₁ pre₁' : Word a m₁} {post₁ : Word n₁ b}
    {pre₂ pre₂' : Word a m₂} {post₂ : Word n₂ b}
    (hp₀ : pre₀.braids = pre₀'.braids)
    (hp₁ : pre₁.braids = pre₁'.braids)
    (hp₂ : pre₂.braids = pre₂'.braids)
    {k₁ : x.braids = (pre₀.comp (ws₀.comp post₀)).braids} {k₂ : (pre₀.comp (wt₀.comp post₀)).braids = a₁.braids}
    {k₃ : a₁.braids = (pre₁.comp (ws₁.comp post₁)).braids} {k₄ : (pre₁.comp (wt₁.comp post₁)).braids = a₂.braids}
    {k₅ : a₂.braids = (pre₂.comp (ws₂.comp post₂)).braids} {k₆ : (pre₂.comp (wt₂.comp post₂)).braids = y.braids}
    {hx : x.braids = x'.braids}
    {l₁ : x'.braids = (pre₀'.comp (ws₀.comp post₀)).braids} {l₂ : (pre₀'.comp (wt₀.comp post₀)).braids = b₁.braids}
    {l₃ : b₁.braids = (pre₁'.comp (ws₁.comp post₁)).braids} {l₄ : (pre₁'.comp (wt₁.comp post₁)).braids = b₂.braids}
    {l₅ : b₂.braids = (pre₂'.comp (ws₂.comp post₂)).braids} {l₆ : (pre₂'.comp (wt₂.comp post₂)).braids = y.braids} :
    rebrConj x a₁ (ctxIso pre₀ η₀ post₀) k₁ k₂ ≪≫ (rebrConj a₁ a₂ (ctxIso pre₁ η₁ post₁) k₃ k₄ ≪≫ (rebrConj a₂ y (ctxIso pre₂ η₂ post₂) k₅ k₆)) =
      rebr x x' hx ≪≫ (rebrConj x' b₁ (ctxIso pre₀' η₀ post₀) l₁ l₂ ≪≫ (rebrConj b₁ b₂ (ctxIso pre₁' η₁ post₁) l₃ l₄ ≪≫ (rebrConj b₂ y (ctxIso pre₂' η₂ post₂) l₅ l₆))) := by
  rw [rebrConj_ctx' η₀ pre₀' post₀ hp₀ rfl, rebrConj_ctx' η₁ pre₁' post₁ hp₁ rfl, rebrConj_ctx' η₂ pre₂' post₂ hp₂ rfl]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

/-- 13 `ctxIso` factor(s) whose `pre` contexts differ only up to braids (the atoms and `post`s shared), framed by the bookkeeping `rebr`s `x → x'`, `y′ → y` and a continuation `rest`: `rebrConj_ctx'` per factor, then every station collapses (`rebr_hom_trans`). All braids proofs of both chains are free variables, so the lemma applies by unification: `refine xL_rxEnd_chain₁₃ ?_ … ?_ rest` leaves the `pre` braids goals. -/
theorem xL_rxEnd_chain₁₃
    {a b : Obj B} {x x' y y' a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ : Word a b}
    {m₀ n₀ m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ m₅ n₅ m₆ n₆ m₇ n₇ m₈ n₈ m₉ n₉ m₁₀ n₁₀ m₁₁ n₁₁ m₁₂ n₁₂ : Obj B}
    {ws₀ wt₀ : Word m₀ n₀}
    {ws₁ wt₁ : Word m₁ n₁}
    {ws₂ wt₂ : Word m₂ n₂}
    {ws₃ wt₃ : Word m₃ n₃}
    {ws₄ wt₄ : Word m₄ n₄}
    {ws₅ wt₅ : Word m₅ n₅}
    {ws₆ wt₆ : Word m₆ n₆}
    {ws₇ wt₇ : Word m₇ n₇}
    {ws₈ wt₈ : Word m₈ n₈}
    {ws₉ wt₉ : Word m₉ n₉}
    {ws₁₀ wt₁₀ : Word m₁₀ n₁₀}
    {ws₁₁ wt₁₁ : Word m₁₁ n₁₁}
    {ws₁₂ wt₁₂ : Word m₁₂ n₁₂}
    {η₀ : ws₀.eval ≅ wt₀.eval}
    {η₁ : ws₁.eval ≅ wt₁.eval}
    {η₂ : ws₂.eval ≅ wt₂.eval}
    {η₃ : ws₃.eval ≅ wt₃.eval}
    {η₄ : ws₄.eval ≅ wt₄.eval}
    {η₅ : ws₅.eval ≅ wt₅.eval}
    {η₆ : ws₆.eval ≅ wt₆.eval}
    {η₇ : ws₇.eval ≅ wt₇.eval}
    {η₈ : ws₈.eval ≅ wt₈.eval}
    {η₉ : ws₉.eval ≅ wt₉.eval}
    {η₁₀ : ws₁₀.eval ≅ wt₁₀.eval}
    {η₁₁ : ws₁₁.eval ≅ wt₁₁.eval}
    {η₁₂ : ws₁₂.eval ≅ wt₁₂.eval}
    {pre₀ pre₀' : Word a m₀} {post₀ : Word n₀ b}
    {pre₁ pre₁' : Word a m₁} {post₁ : Word n₁ b}
    {pre₂ pre₂' : Word a m₂} {post₂ : Word n₂ b}
    {pre₃ pre₃' : Word a m₃} {post₃ : Word n₃ b}
    {pre₄ pre₄' : Word a m₄} {post₄ : Word n₄ b}
    {pre₅ pre₅' : Word a m₅} {post₅ : Word n₅ b}
    {pre₆ pre₆' : Word a m₆} {post₆ : Word n₆ b}
    {pre₇ pre₇' : Word a m₇} {post₇ : Word n₇ b}
    {pre₈ pre₈' : Word a m₈} {post₈ : Word n₈ b}
    {pre₉ pre₉' : Word a m₉} {post₉ : Word n₉ b}
    {pre₁₀ pre₁₀' : Word a m₁₀} {post₁₀ : Word n₁₀ b}
    {pre₁₁ pre₁₁' : Word a m₁₁} {post₁₁ : Word n₁₁ b}
    {pre₁₂ pre₁₂' : Word a m₁₂} {post₁₂ : Word n₁₂ b}
    (hp₀ : pre₀.braids = pre₀'.braids)
    (hp₁ : pre₁.braids = pre₁'.braids)
    (hp₂ : pre₂.braids = pre₂'.braids)
    (hp₃ : pre₃.braids = pre₃'.braids)
    (hp₄ : pre₄.braids = pre₄'.braids)
    (hp₅ : pre₅.braids = pre₅'.braids)
    (hp₆ : pre₆.braids = pre₆'.braids)
    (hp₇ : pre₇.braids = pre₇'.braids)
    (hp₈ : pre₈.braids = pre₈'.braids)
    (hp₉ : pre₉.braids = pre₉'.braids)
    (hp₁₀ : pre₁₀.braids = pre₁₀'.braids)
    (hp₁₁ : pre₁₁.braids = pre₁₁'.braids)
    (hp₁₂ : pre₁₂.braids = pre₁₂'.braids)
    {k₁ : x.braids = (pre₀.comp (ws₀.comp post₀)).braids} {k₂ : (pre₀.comp (wt₀.comp post₀)).braids = a₁.braids}
    {k₃ : a₁.braids = (pre₁.comp (ws₁.comp post₁)).braids} {k₄ : (pre₁.comp (wt₁.comp post₁)).braids = a₂.braids}
    {k₅ : a₂.braids = (pre₂.comp (ws₂.comp post₂)).braids} {k₆ : (pre₂.comp (wt₂.comp post₂)).braids = a₃.braids}
    {k₇ : a₃.braids = (pre₃.comp (ws₃.comp post₃)).braids} {k₈ : (pre₃.comp (wt₃.comp post₃)).braids = a₄.braids}
    {k₉ : a₄.braids = (pre₄.comp (ws₄.comp post₄)).braids} {k₁₀ : (pre₄.comp (wt₄.comp post₄)).braids = a₅.braids}
    {k₁₁ : a₅.braids = (pre₅.comp (ws₅.comp post₅)).braids} {k₁₂ : (pre₅.comp (wt₅.comp post₅)).braids = a₆.braids}
    {k₁₃ : a₆.braids = (pre₆.comp (ws₆.comp post₆)).braids} {k₁₄ : (pre₆.comp (wt₆.comp post₆)).braids = a₇.braids}
    {k₁₅ : a₇.braids = (pre₇.comp (ws₇.comp post₇)).braids} {k₁₆ : (pre₇.comp (wt₇.comp post₇)).braids = a₈.braids}
    {k₁₇ : a₈.braids = (pre₈.comp (ws₈.comp post₈)).braids} {k₁₈ : (pre₈.comp (wt₈.comp post₈)).braids = a₉.braids}
    {k₁₉ : a₉.braids = (pre₉.comp (ws₉.comp post₉)).braids} {k₂₀ : (pre₉.comp (wt₉.comp post₉)).braids = a₁₀.braids}
    {k₂₁ : a₁₀.braids = (pre₁₀.comp (ws₁₀.comp post₁₀)).braids} {k₂₂ : (pre₁₀.comp (wt₁₀.comp post₁₀)).braids = a₁₁.braids}
    {k₂₃ : a₁₁.braids = (pre₁₁.comp (ws₁₁.comp post₁₁)).braids} {k₂₄ : (pre₁₁.comp (wt₁₁.comp post₁₁)).braids = a₁₂.braids}
    {k₂₅ : a₁₂.braids = (pre₁₂.comp (ws₁₂.comp post₁₂)).braids} {k₂₆ : (pre₁₂.comp (wt₁₂.comp post₁₂)).braids = y.braids}
    {hx : x.braids = x'.braids} {hy : y'.braids = y.braids}
    {l₁ : x'.braids = (pre₀'.comp (ws₀.comp post₀)).braids} {l₂ : (pre₀'.comp (wt₀.comp post₀)).braids = b₁.braids}
    {l₃ : b₁.braids = (pre₁'.comp (ws₁.comp post₁)).braids} {l₄ : (pre₁'.comp (wt₁.comp post₁)).braids = b₂.braids}
    {l₅ : b₂.braids = (pre₂'.comp (ws₂.comp post₂)).braids} {l₆ : (pre₂'.comp (wt₂.comp post₂)).braids = b₃.braids}
    {l₇ : b₃.braids = (pre₃'.comp (ws₃.comp post₃)).braids} {l₈ : (pre₃'.comp (wt₃.comp post₃)).braids = b₄.braids}
    {l₉ : b₄.braids = (pre₄'.comp (ws₄.comp post₄)).braids} {l₁₀ : (pre₄'.comp (wt₄.comp post₄)).braids = b₅.braids}
    {l₁₁ : b₅.braids = (pre₅'.comp (ws₅.comp post₅)).braids} {l₁₂ : (pre₅'.comp (wt₅.comp post₅)).braids = b₆.braids}
    {l₁₃ : b₆.braids = (pre₆'.comp (ws₆.comp post₆)).braids} {l₁₄ : (pre₆'.comp (wt₆.comp post₆)).braids = b₇.braids}
    {l₁₅ : b₇.braids = (pre₇'.comp (ws₇.comp post₇)).braids} {l₁₆ : (pre₇'.comp (wt₇.comp post₇)).braids = b₈.braids}
    {l₁₇ : b₈.braids = (pre₈'.comp (ws₈.comp post₈)).braids} {l₁₈ : (pre₈'.comp (wt₈.comp post₈)).braids = b₉.braids}
    {l₁₉ : b₉.braids = (pre₉'.comp (ws₉.comp post₉)).braids} {l₂₀ : (pre₉'.comp (wt₉.comp post₉)).braids = b₁₀.braids}
    {l₂₁ : b₁₀.braids = (pre₁₀'.comp (ws₁₀.comp post₁₀)).braids} {l₂₂ : (pre₁₀'.comp (wt₁₀.comp post₁₀)).braids = b₁₁.braids}
    {l₂₃ : b₁₁.braids = (pre₁₁'.comp (ws₁₁.comp post₁₁)).braids} {l₂₄ : (pre₁₁'.comp (wt₁₁.comp post₁₁)).braids = b₁₂.braids}
    {l₂₅ : b₁₂.braids = (pre₁₂'.comp (ws₁₂.comp post₁₂)).braids} {l₂₆ : (pre₁₂'.comp (wt₁₂.comp post₁₂)).braids = y'.braids}
    {T : a.eval ⟶ b.eval} (rest : y.eval ≅ T) :
    rebrConj x a₁ (ctxIso pre₀ η₀ post₀) k₁ k₂ ≪≫ (rebrConj a₁ a₂ (ctxIso pre₁ η₁ post₁) k₃ k₄ ≪≫ (rebrConj a₂ a₃ (ctxIso pre₂ η₂ post₂) k₅ k₆ ≪≫ (rebrConj a₃ a₄ (ctxIso pre₃ η₃ post₃) k₇ k₈ ≪≫ (rebrConj a₄ a₅ (ctxIso pre₄ η₄ post₄) k₉ k₁₀ ≪≫ (rebrConj a₅ a₆ (ctxIso pre₅ η₅ post₅) k₁₁ k₁₂ ≪≫ (rebrConj a₆ a₇ (ctxIso pre₆ η₆ post₆) k₁₃ k₁₄ ≪≫ (rebrConj a₇ a₈ (ctxIso pre₇ η₇ post₇) k₁₅ k₁₆ ≪≫ (rebrConj a₈ a₉ (ctxIso pre₈ η₈ post₈) k₁₇ k₁₈ ≪≫ (rebrConj a₉ a₁₀ (ctxIso pre₉ η₉ post₉) k₁₉ k₂₀ ≪≫ (rebrConj a₁₀ a₁₁ (ctxIso pre₁₀ η₁₀ post₁₀) k₂₁ k₂₂ ≪≫ (rebrConj a₁₁ a₁₂ (ctxIso pre₁₁ η₁₁ post₁₁) k₂₃ k₂₄ ≪≫ (rebrConj a₁₂ y (ctxIso pre₁₂ η₁₂ post₁₂) k₂₅ k₂₆ ≪≫ (rest))))))))))))) =
      rebr x x' hx ≪≫ (rebrConj x' b₁ (ctxIso pre₀' η₀ post₀) l₁ l₂ ≪≫ (rebrConj b₁ b₂ (ctxIso pre₁' η₁ post₁) l₃ l₄ ≪≫ (rebrConj b₂ b₃ (ctxIso pre₂' η₂ post₂) l₅ l₆ ≪≫ (rebrConj b₃ b₄ (ctxIso pre₃' η₃ post₃) l₇ l₈ ≪≫ (rebrConj b₄ b₅ (ctxIso pre₄' η₄ post₄) l₉ l₁₀ ≪≫ (rebrConj b₅ b₆ (ctxIso pre₅' η₅ post₅) l₁₁ l₁₂ ≪≫ (rebrConj b₆ b₇ (ctxIso pre₆' η₆ post₆) l₁₃ l₁₄ ≪≫ (rebrConj b₇ b₈ (ctxIso pre₇' η₇ post₇) l₁₅ l₁₆ ≪≫ (rebrConj b₈ b₉ (ctxIso pre₈' η₈ post₈) l₁₇ l₁₈ ≪≫ (rebrConj b₉ b₁₀ (ctxIso pre₉' η₉ post₉) l₁₉ l₂₀ ≪≫ (rebrConj b₁₀ b₁₁ (ctxIso pre₁₀' η₁₀ post₁₀) l₂₁ l₂₂ ≪≫ (rebrConj b₁₁ b₁₂ (ctxIso pre₁₁' η₁₁ post₁₁) l₂₃ l₂₄ ≪≫ (rebrConj b₁₂ y' (ctxIso pre₁₂' η₁₂ post₁₂) l₂₅ l₂₆ ≪≫ (rebr y' y hy ≪≫ rest)))))))))))))) := by
  rw [rebrConj_ctx' η₀ pre₀' post₀ hp₀ rfl, rebrConj_ctx' η₁ pre₁' post₁ hp₁ rfl, rebrConj_ctx' η₂ pre₂' post₂ hp₂ rfl, rebrConj_ctx' η₃ pre₃' post₃ hp₃ rfl, rebrConj_ctx' η₄ pre₄' post₄ hp₄ rfl, rebrConj_ctx' η₅ pre₅' post₅ hp₅ rfl, rebrConj_ctx' η₆ pre₆' post₆ hp₆ rfl, rebrConj_ctx' η₇ pre₇' post₇ hp₇ rfl, rebrConj_ctx' η₈ pre₈' post₈ hp₈ rfl, rebrConj_ctx' η₉ pre₉' post₉ hp₉ rfl, rebrConj_ctx' η₁₀ pre₁₀' post₁₀ hp₁₀ rfl, rebrConj_ctx' η₁₁ pre₁₁' post₁₁ hp₁₁ rfl, rebrConj_ctx' η₁₂ pre₁₂' post₁₂ hp₁₂ rfl]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

/-- 15 `ctxIso` factor(s) whose `pre` contexts differ only up to braids (the atoms and `post`s shared), framed by the bookkeeping `rebr`s `x → x'`, `y′ → y` and a continuation `rest`: `rebrConj_ctx'` per factor, then every station collapses (`rebr_hom_trans`). All braids proofs of both chains are free variables, so the lemma applies by unification: `refine xL_rxEnd_chain₁₅ ?_ … ?_ rest` leaves the `pre` braids goals. -/
theorem xL_rxEnd_chain₁₅
    {a b : Obj B} {x x' y y' a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃ b₁₄ : Word a b}
    {m₀ n₀ m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ m₅ n₅ m₆ n₆ m₇ n₇ m₈ n₈ m₉ n₉ m₁₀ n₁₀ m₁₁ n₁₁ m₁₂ n₁₂ m₁₃ n₁₃ m₁₄ n₁₄ : Obj B}
    {ws₀ wt₀ : Word m₀ n₀}
    {ws₁ wt₁ : Word m₁ n₁}
    {ws₂ wt₂ : Word m₂ n₂}
    {ws₃ wt₃ : Word m₃ n₃}
    {ws₄ wt₄ : Word m₄ n₄}
    {ws₅ wt₅ : Word m₅ n₅}
    {ws₆ wt₆ : Word m₆ n₆}
    {ws₇ wt₇ : Word m₇ n₇}
    {ws₈ wt₈ : Word m₈ n₈}
    {ws₉ wt₉ : Word m₉ n₉}
    {ws₁₀ wt₁₀ : Word m₁₀ n₁₀}
    {ws₁₁ wt₁₁ : Word m₁₁ n₁₁}
    {ws₁₂ wt₁₂ : Word m₁₂ n₁₂}
    {ws₁₃ wt₁₃ : Word m₁₃ n₁₃}
    {ws₁₄ wt₁₄ : Word m₁₄ n₁₄}
    {η₀ : ws₀.eval ≅ wt₀.eval}
    {η₁ : ws₁.eval ≅ wt₁.eval}
    {η₂ : ws₂.eval ≅ wt₂.eval}
    {η₃ : ws₃.eval ≅ wt₃.eval}
    {η₄ : ws₄.eval ≅ wt₄.eval}
    {η₅ : ws₅.eval ≅ wt₅.eval}
    {η₆ : ws₆.eval ≅ wt₆.eval}
    {η₇ : ws₇.eval ≅ wt₇.eval}
    {η₈ : ws₈.eval ≅ wt₈.eval}
    {η₉ : ws₉.eval ≅ wt₉.eval}
    {η₁₀ : ws₁₀.eval ≅ wt₁₀.eval}
    {η₁₁ : ws₁₁.eval ≅ wt₁₁.eval}
    {η₁₂ : ws₁₂.eval ≅ wt₁₂.eval}
    {η₁₃ : ws₁₃.eval ≅ wt₁₃.eval}
    {η₁₄ : ws₁₄.eval ≅ wt₁₄.eval}
    {pre₀ pre₀' : Word a m₀} {post₀ : Word n₀ b}
    {pre₁ pre₁' : Word a m₁} {post₁ : Word n₁ b}
    {pre₂ pre₂' : Word a m₂} {post₂ : Word n₂ b}
    {pre₃ pre₃' : Word a m₃} {post₃ : Word n₃ b}
    {pre₄ pre₄' : Word a m₄} {post₄ : Word n₄ b}
    {pre₅ pre₅' : Word a m₅} {post₅ : Word n₅ b}
    {pre₆ pre₆' : Word a m₆} {post₆ : Word n₆ b}
    {pre₇ pre₇' : Word a m₇} {post₇ : Word n₇ b}
    {pre₈ pre₈' : Word a m₈} {post₈ : Word n₈ b}
    {pre₉ pre₉' : Word a m₉} {post₉ : Word n₉ b}
    {pre₁₀ pre₁₀' : Word a m₁₀} {post₁₀ : Word n₁₀ b}
    {pre₁₁ pre₁₁' : Word a m₁₁} {post₁₁ : Word n₁₁ b}
    {pre₁₂ pre₁₂' : Word a m₁₂} {post₁₂ : Word n₁₂ b}
    {pre₁₃ pre₁₃' : Word a m₁₃} {post₁₃ : Word n₁₃ b}
    {pre₁₄ pre₁₄' : Word a m₁₄} {post₁₄ : Word n₁₄ b}
    (hp₀ : pre₀.braids = pre₀'.braids)
    (hp₁ : pre₁.braids = pre₁'.braids)
    (hp₂ : pre₂.braids = pre₂'.braids)
    (hp₃ : pre₃.braids = pre₃'.braids)
    (hp₄ : pre₄.braids = pre₄'.braids)
    (hp₅ : pre₅.braids = pre₅'.braids)
    (hp₆ : pre₆.braids = pre₆'.braids)
    (hp₇ : pre₇.braids = pre₇'.braids)
    (hp₈ : pre₈.braids = pre₈'.braids)
    (hp₉ : pre₉.braids = pre₉'.braids)
    (hp₁₀ : pre₁₀.braids = pre₁₀'.braids)
    (hp₁₁ : pre₁₁.braids = pre₁₁'.braids)
    (hp₁₂ : pre₁₂.braids = pre₁₂'.braids)
    (hp₁₃ : pre₁₃.braids = pre₁₃'.braids)
    (hp₁₄ : pre₁₄.braids = pre₁₄'.braids)
    {k₁ : x.braids = (pre₀.comp (ws₀.comp post₀)).braids} {k₂ : (pre₀.comp (wt₀.comp post₀)).braids = a₁.braids}
    {k₃ : a₁.braids = (pre₁.comp (ws₁.comp post₁)).braids} {k₄ : (pre₁.comp (wt₁.comp post₁)).braids = a₂.braids}
    {k₅ : a₂.braids = (pre₂.comp (ws₂.comp post₂)).braids} {k₆ : (pre₂.comp (wt₂.comp post₂)).braids = a₃.braids}
    {k₇ : a₃.braids = (pre₃.comp (ws₃.comp post₃)).braids} {k₈ : (pre₃.comp (wt₃.comp post₃)).braids = a₄.braids}
    {k₉ : a₄.braids = (pre₄.comp (ws₄.comp post₄)).braids} {k₁₀ : (pre₄.comp (wt₄.comp post₄)).braids = a₅.braids}
    {k₁₁ : a₅.braids = (pre₅.comp (ws₅.comp post₅)).braids} {k₁₂ : (pre₅.comp (wt₅.comp post₅)).braids = a₆.braids}
    {k₁₃ : a₆.braids = (pre₆.comp (ws₆.comp post₆)).braids} {k₁₄ : (pre₆.comp (wt₆.comp post₆)).braids = a₇.braids}
    {k₁₅ : a₇.braids = (pre₇.comp (ws₇.comp post₇)).braids} {k₁₆ : (pre₇.comp (wt₇.comp post₇)).braids = a₈.braids}
    {k₁₇ : a₈.braids = (pre₈.comp (ws₈.comp post₈)).braids} {k₁₈ : (pre₈.comp (wt₈.comp post₈)).braids = a₉.braids}
    {k₁₉ : a₉.braids = (pre₉.comp (ws₉.comp post₉)).braids} {k₂₀ : (pre₉.comp (wt₉.comp post₉)).braids = a₁₀.braids}
    {k₂₁ : a₁₀.braids = (pre₁₀.comp (ws₁₀.comp post₁₀)).braids} {k₂₂ : (pre₁₀.comp (wt₁₀.comp post₁₀)).braids = a₁₁.braids}
    {k₂₃ : a₁₁.braids = (pre₁₁.comp (ws₁₁.comp post₁₁)).braids} {k₂₄ : (pre₁₁.comp (wt₁₁.comp post₁₁)).braids = a₁₂.braids}
    {k₂₅ : a₁₂.braids = (pre₁₂.comp (ws₁₂.comp post₁₂)).braids} {k₂₆ : (pre₁₂.comp (wt₁₂.comp post₁₂)).braids = a₁₃.braids}
    {k₂₇ : a₁₃.braids = (pre₁₃.comp (ws₁₃.comp post₁₃)).braids} {k₂₈ : (pre₁₃.comp (wt₁₃.comp post₁₃)).braids = a₁₄.braids}
    {k₂₉ : a₁₄.braids = (pre₁₄.comp (ws₁₄.comp post₁₄)).braids} {k₃₀ : (pre₁₄.comp (wt₁₄.comp post₁₄)).braids = y.braids}
    {hx : x.braids = x'.braids} {hy : y'.braids = y.braids}
    {l₁ : x'.braids = (pre₀'.comp (ws₀.comp post₀)).braids} {l₂ : (pre₀'.comp (wt₀.comp post₀)).braids = b₁.braids}
    {l₃ : b₁.braids = (pre₁'.comp (ws₁.comp post₁)).braids} {l₄ : (pre₁'.comp (wt₁.comp post₁)).braids = b₂.braids}
    {l₅ : b₂.braids = (pre₂'.comp (ws₂.comp post₂)).braids} {l₆ : (pre₂'.comp (wt₂.comp post₂)).braids = b₃.braids}
    {l₇ : b₃.braids = (pre₃'.comp (ws₃.comp post₃)).braids} {l₈ : (pre₃'.comp (wt₃.comp post₃)).braids = b₄.braids}
    {l₉ : b₄.braids = (pre₄'.comp (ws₄.comp post₄)).braids} {l₁₀ : (pre₄'.comp (wt₄.comp post₄)).braids = b₅.braids}
    {l₁₁ : b₅.braids = (pre₅'.comp (ws₅.comp post₅)).braids} {l₁₂ : (pre₅'.comp (wt₅.comp post₅)).braids = b₆.braids}
    {l₁₃ : b₆.braids = (pre₆'.comp (ws₆.comp post₆)).braids} {l₁₄ : (pre₆'.comp (wt₆.comp post₆)).braids = b₇.braids}
    {l₁₅ : b₇.braids = (pre₇'.comp (ws₇.comp post₇)).braids} {l₁₆ : (pre₇'.comp (wt₇.comp post₇)).braids = b₈.braids}
    {l₁₇ : b₈.braids = (pre₈'.comp (ws₈.comp post₈)).braids} {l₁₈ : (pre₈'.comp (wt₈.comp post₈)).braids = b₉.braids}
    {l₁₉ : b₉.braids = (pre₉'.comp (ws₉.comp post₉)).braids} {l₂₀ : (pre₉'.comp (wt₉.comp post₉)).braids = b₁₀.braids}
    {l₂₁ : b₁₀.braids = (pre₁₀'.comp (ws₁₀.comp post₁₀)).braids} {l₂₂ : (pre₁₀'.comp (wt₁₀.comp post₁₀)).braids = b₁₁.braids}
    {l₂₃ : b₁₁.braids = (pre₁₁'.comp (ws₁₁.comp post₁₁)).braids} {l₂₄ : (pre₁₁'.comp (wt₁₁.comp post₁₁)).braids = b₁₂.braids}
    {l₂₅ : b₁₂.braids = (pre₁₂'.comp (ws₁₂.comp post₁₂)).braids} {l₂₆ : (pre₁₂'.comp (wt₁₂.comp post₁₂)).braids = b₁₃.braids}
    {l₂₇ : b₁₃.braids = (pre₁₃'.comp (ws₁₃.comp post₁₃)).braids} {l₂₈ : (pre₁₃'.comp (wt₁₃.comp post₁₃)).braids = b₁₄.braids}
    {l₂₉ : b₁₄.braids = (pre₁₄'.comp (ws₁₄.comp post₁₄)).braids} {l₃₀ : (pre₁₄'.comp (wt₁₄.comp post₁₄)).braids = y'.braids}
    {T : a.eval ⟶ b.eval} (rest : y.eval ≅ T) :
    rebrConj x a₁ (ctxIso pre₀ η₀ post₀) k₁ k₂ ≪≫ (rebrConj a₁ a₂ (ctxIso pre₁ η₁ post₁) k₃ k₄ ≪≫ (rebrConj a₂ a₃ (ctxIso pre₂ η₂ post₂) k₅ k₆ ≪≫ (rebrConj a₃ a₄ (ctxIso pre₃ η₃ post₃) k₇ k₈ ≪≫ (rebrConj a₄ a₅ (ctxIso pre₄ η₄ post₄) k₉ k₁₀ ≪≫ (rebrConj a₅ a₆ (ctxIso pre₅ η₅ post₅) k₁₁ k₁₂ ≪≫ (rebrConj a₆ a₇ (ctxIso pre₆ η₆ post₆) k₁₃ k₁₄ ≪≫ (rebrConj a₇ a₈ (ctxIso pre₇ η₇ post₇) k₁₅ k₁₆ ≪≫ (rebrConj a₈ a₉ (ctxIso pre₈ η₈ post₈) k₁₇ k₁₈ ≪≫ (rebrConj a₉ a₁₀ (ctxIso pre₉ η₉ post₉) k₁₉ k₂₀ ≪≫ (rebrConj a₁₀ a₁₁ (ctxIso pre₁₀ η₁₀ post₁₀) k₂₁ k₂₂ ≪≫ (rebrConj a₁₁ a₁₂ (ctxIso pre₁₁ η₁₁ post₁₁) k₂₃ k₂₄ ≪≫ (rebrConj a₁₂ a₁₃ (ctxIso pre₁₂ η₁₂ post₁₂) k₂₅ k₂₆ ≪≫ (rebrConj a₁₃ a₁₄ (ctxIso pre₁₃ η₁₃ post₁₃) k₂₇ k₂₈ ≪≫ (rebrConj a₁₄ y (ctxIso pre₁₄ η₁₄ post₁₄) k₂₉ k₃₀ ≪≫ (rest))))))))))))))) =
      rebr x x' hx ≪≫ (rebrConj x' b₁ (ctxIso pre₀' η₀ post₀) l₁ l₂ ≪≫ (rebrConj b₁ b₂ (ctxIso pre₁' η₁ post₁) l₃ l₄ ≪≫ (rebrConj b₂ b₃ (ctxIso pre₂' η₂ post₂) l₅ l₆ ≪≫ (rebrConj b₃ b₄ (ctxIso pre₃' η₃ post₃) l₇ l₈ ≪≫ (rebrConj b₄ b₅ (ctxIso pre₄' η₄ post₄) l₉ l₁₀ ≪≫ (rebrConj b₅ b₆ (ctxIso pre₅' η₅ post₅) l₁₁ l₁₂ ≪≫ (rebrConj b₆ b₇ (ctxIso pre₆' η₆ post₆) l₁₃ l₁₄ ≪≫ (rebrConj b₇ b₈ (ctxIso pre₇' η₇ post₇) l₁₅ l₁₆ ≪≫ (rebrConj b₈ b₉ (ctxIso pre₈' η₈ post₈) l₁₇ l₁₈ ≪≫ (rebrConj b₉ b₁₀ (ctxIso pre₉' η₉ post₉) l₁₉ l₂₀ ≪≫ (rebrConj b₁₀ b₁₁ (ctxIso pre₁₀' η₁₀ post₁₀) l₂₁ l₂₂ ≪≫ (rebrConj b₁₁ b₁₂ (ctxIso pre₁₁' η₁₁ post₁₁) l₂₃ l₂₄ ≪≫ (rebrConj b₁₂ b₁₃ (ctxIso pre₁₂' η₁₂ post₁₂) l₂₅ l₂₆ ≪≫ (rebrConj b₁₃ b₁₄ (ctxIso pre₁₃' η₁₃ post₁₃) l₂₇ l₂₈ ≪≫ (rebrConj b₁₄ y' (ctxIso pre₁₄' η₁₄ post₁₄) l₂₉ l₃₀ ≪≫ (rebr y' y hy ≪≫ rest)))))))))))))))) := by
  rw [rebrConj_ctx' η₀ pre₀' post₀ hp₀ rfl, rebrConj_ctx' η₁ pre₁' post₁ hp₁ rfl, rebrConj_ctx' η₂ pre₂' post₂ hp₂ rfl, rebrConj_ctx' η₃ pre₃' post₃ hp₃ rfl, rebrConj_ctx' η₄ pre₄' post₄ hp₄ rfl, rebrConj_ctx' η₅ pre₅' post₅ hp₅ rfl, rebrConj_ctx' η₆ pre₆' post₆ hp₆ rfl, rebrConj_ctx' η₇ pre₇' post₇ hp₇ rfl, rebrConj_ctx' η₈ pre₈' post₈ hp₈ rfl, rebrConj_ctx' η₉ pre₉' post₉ hp₉ rfl, rebrConj_ctx' η₁₀ pre₁₀' post₁₀ hp₁₀ rfl, rebrConj_ctx' η₁₁ pre₁₁' post₁₁ hp₁₁ rfl, rebrConj_ctx' η₁₂ pre₁₂' post₁₂ hp₁₂ rfl, rebrConj_ctx' η₁₃ pre₁₃' post₁₃ hp₁₃ rfl, rebrConj_ctx' η₁₄ pre₁₄' post₁₄ hp₁₄ rfl]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

end BraidedMonoidalBicategory

end Cattrace
