import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bNFCanon

/-! # K1b-NF: the normal form of Compare1A1 (`g1rCmp1A1`) as a chain of 16 `rebrConj` atoms

Statement module (G2 worker a9fa, 2026-10-27) for G3's Ξ programme (K1b, slot half): the generated `g1rCmp1A1 d` (Compare1A1.lean,
the rule applications 1–16 of `xt_cmp1G`: HS, HR ×7, IC ×6, NU ×2) written as a chain of sixteen `rebrConj Mᵢ₋₁ Mᵢ (ctxIso preᵢ ηᵢ postᵢ)`
with word-typed atoms `ηᵢ` (`trW`/`tlW` of `hexSVar₁W`, `hexRVar₁W`, `icW'`, `nuW`) in the contexts the generator wrote, and the
stations `Mᵢ := preᵢ ⊙ (wtᵢ ⊙ postᵢ)` (the atom's own target word; `M₀ = g1rCmp1AWord0 d`, `M₁₆ = g1rCmp1AWord16 d`). All the
bookkeeping between consecutive atoms (the generator's `rebr`s and associators) is absorbed into the `rebrConj`s. Extracted
mechanically from the generated definition (`extract_nf.py`); the proof is a16-step `rebr` bookkeeping identification.
Prefix `xcK1b_nf_`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- Atom 1: context before. -/
abbrev xcK1b_nf_pre1 (d : TwoDualizableData A) := (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (gr1p3 d)) (gr1p4 d)) (gr1p5 d))

/-- Atom 1: context after. -/
abbrev xcK1b_nf_post1 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p6 d) (Word.comp (gr1p7 d) (Word.whiskerL (Obj.atom A) (gr1p11 d)))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (gr1p13 d)) (gr1p14 d)) (gr1p21 d)))

/-- Atom 1: the cell. -/
abbrev xcK1b_nf_eta1 (d : TwoDualizableData A) := (trW (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- Station after atom 1: `pre1 ⊙ (target1 ⊙ post1)`. -/
abbrev xcK1b_nf_M1 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre1 d) (Word.comp (Word.whiskerR (wS₁Tgt (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (xcK1b_nf_post1 d)))

/-- Atom 2: context before. -/
abbrev xcK1b_nf_pre2 (d : TwoDualizableData A) := (Word.whiskerL (Obj.atom A) (Word.comp (gr1p3 d) (gr1p29 d)))

/-- Atom 2: context after. -/
abbrev xcK1b_nf_post2 (d : TwoDualizableData A) := (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (gr1p30 d) (gr1p33 d))) (gr1p47 d))

/-- Atom 2: the cell. -/
abbrev xcK1b_nf_eta2 (d : TwoDualizableData A) := (tlW (Obj.atom A) (trW (hexRVar₁W (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- Station after atom 2: `pre2 ⊙ (target2 ⊙ post2)`. -/
abbrev xcK1b_nf_M2 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre2 d) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (wR₁Tgt (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (xcK1b_nf_post2 d)))

/-- Atom 3: context before. -/
abbrev xcK1b_nf_pre3 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p60 d)) (gr1p61 d)))

/-- Atom 3: context after. -/
abbrev xcK1b_nf_post3 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p63 d) (Word.whiskerL (Obj.atom A) (gr1p65 d))) (gr1p47 d))

/-- Atom 3: the cell. -/
abbrev xcK1b_nf_eta3 (d : TwoDualizableData A) := (tlW (Obj.tensor (Obj.atom A) (Obj.atom A)) (trW (hexRVar₁W (Obj.atom d.dual) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- Station after atom 3: `pre3 ⊙ (target3 ⊙ post3)`. -/
abbrev xcK1b_nf_M3 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre3 d) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom A)) (Word.whiskerR (wR₁Tgt (Obj.atom d.dual) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (xcK1b_nf_post3 d)))

/-- Atom 4: context before. -/
abbrev xcK1b_nf_pre4 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p81 d)) (gr1p82 d))))

/-- Atom 4: context after. -/
abbrev xcK1b_nf_post4 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p83 d) (Word.whiskerL (Obj.atom A) (gr1p85 d))) (gr1p47 d))

/-- Atom 4: the cell. -/
abbrev xcK1b_nf_eta4 (d : TwoDualizableData A) := (tlW (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (trW (hexRVar₁W (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- Station after atom 4: `pre4 ⊙ (target4 ⊙ post4)`. -/
abbrev xcK1b_nf_M4 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre4 d) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (wR₁Tgt (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (xcK1b_nf_post4 d)))

/-- Atom 5: context before. -/
abbrev xcK1b_nf_pre5 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.comp (Word.comp (gr1p93 d) (gr1p94 d)) (gr1p99 d)) (Word.comp (gr1p111 d) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p38 d)) (gr1p39 d))))))

/-- Atom 5: context after. -/
abbrev xcK1b_nf_post5 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p40 d) (gr1p44 d)) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (gr1p13 d)) (gr1p14 d)) (gr1p21 d)))

/-- Atom 5: the cell. -/
abbrev xcK1b_nf_eta5 (d : TwoDualizableData A) := (trW (hexRVar₁W (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- Station after atom 5: `pre5 ⊙ (target5 ⊙ post5)`. -/
abbrev xcK1b_nf_M5 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre5 d) (Word.comp (Word.whiskerR (wR₁Tgt (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (xcK1b_nf_post5 d)))

/-- Atom 6: context before. -/
abbrev xcK1b_nf_pre6 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.comp (Word.comp (gr1p93 d) (gr1p94 d)) (gr1p99 d)) (Word.comp (gr1p111 d) (Word.comp (Word.comp (gr1p119 d) (Word.comp (gr1p120 d) (gr1p121 d))) (Word.whiskerL (Obj.atom A) (gr1p38 d)))))))

/-- Atom 6: context after. -/
abbrev xcK1b_nf_post6 (d : TwoDualizableData A) := (Word.comp (gr1p124 d) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (gr1p13 d)) (gr1p14 d)) (gr1p21 d)))

/-- Atom 6: the cell. -/
abbrev xcK1b_nf_eta6 (d : TwoDualizableData A) := (tlW (Obj.atom A) (trW (hexRVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- Station after atom 6: `pre6 ⊙ (target6 ⊙ post6)`. -/
abbrev xcK1b_nf_M6 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre6 d) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (wR₁Tgt (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (xcK1b_nf_post6 d)))

/-- Atom 7: context before. -/
abbrev xcK1b_nf_pre7 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.comp (Word.comp (gr1p93 d) (gr1p94 d)) (gr1p99 d)) (Word.comp (gr1p111 d) (Word.comp (Word.comp (gr1p119 d) (Word.comp (gr1p120 d) (gr1p121 d))) (Word.comp (gr1p134 d) (Word.comp (gr1p136 d) (gr1p137 d))))))))

/-- Atom 7: context after. -/
abbrev xcK1b_nf_post7 (d : TwoDualizableData A) := (Word.comp (gr1p141 d) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (gr1p13 d)) (gr1p14 d)) (gr1p21 d)))

/-- Atom 7: the cell. -/
abbrev xcK1b_nf_eta7 (d : TwoDualizableData A) := (tlW (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (trW (hexRVar₁W (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- Station after atom 7: `pre7 ⊙ (target7 ⊙ post7)`. -/
abbrev xcK1b_nf_M7 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre7 d) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerR (wR₁Tgt (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (xcK1b_nf_post7 d)))

/-- Atom 8: context before. -/
abbrev xcK1b_nf_pre8 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.comp (Word.comp (gr1p93 d) (gr1p94 d)) (gr1p99 d)) (Word.comp (gr1p111 d) (Word.comp (Word.comp (gr1p119 d) (Word.comp (gr1p120 d) (gr1p121 d))) (Word.comp (gr1p134 d) (Word.comp (gr1p153 d) (Word.comp (Word.comp (Word.comp (gr1p155 d) (gr1p156 d)) (gr1p162 d)) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p13 d)) (gr1p14 d))))))))))

/-- Atom 8: context after. -/
abbrev xcK1b_nf_post8 (d : TwoDualizableData A) := (Word.comp (gr1p16 d) (Word.whiskerL (Obj.atom A) (gr1p20 d)))

/-- Atom 8: the cell. -/
abbrev xcK1b_nf_eta8 (d : TwoDualizableData A) := (tlW (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (trW (hexRVar₁W (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- Station after atom 8: `pre8 ⊙ (target8 ⊙ post8)`. -/
abbrev xcK1b_nf_M8 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre8 d) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (wR₁Tgt (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (xcK1b_nf_post8 d)))

/-- Atom 9: context before. -/
abbrev xcK1b_nf_pre9 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.comp (Word.comp (gr1p93 d) (gr1p94 d)) (gr1p99 d)) (gr1p188 d))))

/-- Atom 9: context after. -/
abbrev xcK1b_nf_post9 (d : TwoDualizableData A) := (Word.comp (gr1p194 d) (Word.comp (gr1p134 d) (Word.comp (gr1p153 d) (gr1p184 d))))

/-- Atom 9: the cell. -/
abbrev xcK1b_nf_eta9 (d : TwoDualizableData A) := (icW' (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (gr1p181 d)) (gr1p183 d))

/-- Station after atom 9: `pre9 ⊙ (target9 ⊙ post9)`. -/
abbrev xcK1b_nf_M9 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre9 d) (Word.comp (icTgt (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (gr1p181 d)) (gr1p183 d)) (xcK1b_nf_post9 d)))

/-- Atom 10: context before. -/
abbrev xcK1b_nf_pre10 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (gr1p79 d) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p197 d)) (gr1p198 d))))

/-- Atom 10: context after. -/
abbrev xcK1b_nf_post10 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p201 d) (Word.whiskerL (Obj.atom A) (gr1p202 d))) (Word.comp (gr1p111 d) (Word.comp (gr1p134 d) (Word.comp (gr1p153 d) (gr1p184 d)))))

/-- Atom 10: the cell. -/
abbrev xcK1b_nf_eta10 (d : TwoDualizableData A) := (icW' (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (gr1p195 d)) (Word.comp (gr1p91 d) (Word.comp (gr1p95 d) (gr1p19 d))))

/-- Station after atom 10: `pre10 ⊙ (target10 ⊙ post10)`. -/
abbrev xcK1b_nf_M10 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre10 d) (Word.comp (icTgt (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (gr1p195 d)) (Word.comp (gr1p91 d) (Word.comp (gr1p95 d) (gr1p19 d)))) (xcK1b_nf_post10 d)))

/-- Atom 11: context before. -/
abbrev xcK1b_nf_pre11 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (gr1p206 d))

/-- Atom 11: context after. -/
abbrev xcK1b_nf_post11 (d : TwoDualizableData A) := (Word.comp (gr1p208 d) (gr1p210 d))

/-- Atom 11: the cell. -/
abbrev xcK1b_nf_eta11 (d : TwoDualizableData A) := (icW' (Word.braid (Obj.atom A) (Obj.atom A)) (Word.comp (gr1p73 d) (Word.comp (gr1p75 d) (gr1p77 d))))

/-- Station after atom 11: `pre11 ⊙ (target11 ⊙ post11)`. -/
abbrev xcK1b_nf_M11 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre11 d) (Word.comp (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) (Word.comp (gr1p73 d) (Word.comp (gr1p75 d) (gr1p77 d)))) (xcK1b_nf_post11 d)))

/-- Atom 12: context before. -/
abbrev xcK1b_nf_pre12 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (Word.comp (gr1p206 d) (Word.comp (gr1p207 d) (gr1p208 d))) (Word.comp (gr1p79 d) (Word.comp (Word.comp (Word.comp (gr1p93 d) (gr1p94 d)) (gr1p99 d)) (gr1p188 d)))))

/-- Atom 12: context after. -/
abbrev xcK1b_nf_post12 (d : TwoDualizableData A) := (Word.comp (gr1p217 d) (Word.comp (gr1p153 d) (gr1p184 d)))

/-- Atom 12: the cell. -/
abbrev xcK1b_nf_eta12 (d : TwoDualizableData A) := (icW' (gr1p213 d) (gr1p183 d))

/-- Station after atom 12: `pre12 ⊙ (target12 ⊙ post12)`. -/
abbrev xcK1b_nf_M12 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre12 d) (Word.comp (icTgt (gr1p213 d) (gr1p183 d)) (xcK1b_nf_post12 d)))

/-- Atom 13: context before. -/
abbrev xcK1b_nf_pre13 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (Word.comp (gr1p206 d) (Word.comp (gr1p207 d) (gr1p208 d))) (Word.comp (gr1p79 d) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p197 d)) (gr1p198 d)))))

/-- Atom 13: context after. -/
abbrev xcK1b_nf_post13 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p220 d) (Word.whiskerL (Obj.atom A) (gr1p133 d))) (Word.comp (gr1p180 d) (Word.comp (gr1p153 d) (gr1p184 d))))

/-- Atom 13: the cell. -/
abbrev xcK1b_nf_eta13 (d : TwoDualizableData A) := (icW' (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (gr1p91 d) (Word.comp (gr1p95 d) (gr1p19 d))))

/-- Station after atom 13: `pre13 ⊙ (target13 ⊙ post13)`. -/
abbrev xcK1b_nf_M13 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre13 d) (Word.comp (icTgt (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (gr1p91 d) (Word.comp (gr1p95 d) (gr1p19 d)))) (xcK1b_nf_post13 d)))

/-- Atom 14: context before. -/
abbrev xcK1b_nf_pre14 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (Word.comp (gr1p206 d) (Word.comp (gr1p207 d) (gr1p208 d))) (Word.comp (gr1p79 d) (Word.comp (gr1p227 d) (Word.comp (Word.comp (Word.comp (gr1p165 d) (gr1p166 d)) (gr1p170 d)) (gr1p231 d))))))

/-- Atom 14: context after. -/
abbrev xcK1b_nf_post14 (d : TwoDualizableData A) := (Word.comp (gr1p217 d) (gr1p184 d))

/-- Atom 14: the cell. -/
abbrev xcK1b_nf_eta14 (d : TwoDualizableData A) := (icW' (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom A))) (gr1p228 d)) (gr1p183 d))

/-- Station after atom 14: `pre14 ⊙ (target14 ⊙ post14)`. -/
abbrev xcK1b_nf_M14 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre14 d) (Word.comp (icTgt (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom A))) (gr1p228 d)) (gr1p183 d)) (xcK1b_nf_post14 d)))

/-- Atom 15: context before. -/
abbrev xcK1b_nf_pre15 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (Word.comp (gr1p206 d) (Word.comp (gr1p207 d) (gr1p208 d))) (Word.comp (gr1p79 d) (Word.comp (gr1p227 d) (Word.comp (Word.comp (Word.comp (gr1p165 d) (gr1p166 d)) (gr1p170 d)) (Word.comp (gr1p153 d) (Word.comp (gr1p180 d) (Word.comp (gr1p155 d) (gr1p156 d)))))))))

/-- Atom 15: context after. -/
abbrev xcK1b_nf_post15 (d : TwoDualizableData A) := (Word.comp (Word.comp (gr1p167 d) (gr1p169 d)) (gr1p180 d))

/-- Atom 15: the cell. -/
abbrev xcK1b_nf_eta15 (d : TwoDualizableData A) := (tlW (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (trW (nuW (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- Station after atom 15: `pre15 ⊙ (target15 ⊙ post15)`. -/
abbrev xcK1b_nf_M15 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre15 d) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.id ((Obj.atom A).tensor (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (xcK1b_nf_post15 d)))

/-- Atom 16: context before. -/
abbrev xcK1b_nf_pre16 (d : TwoDualizableData A) := (Word.comp (gr1p58 d) (Word.comp (Word.comp (gr1p206 d) (Word.comp (gr1p207 d) (gr1p208 d))) (Word.comp (gr1p79 d) (Word.comp (gr1p227 d) (Word.comp (Word.comp (Word.comp (gr1p165 d) (gr1p166 d)) (gr1p170 d)) (Word.comp (gr1p153 d) (Word.comp (Word.whiskerL (Obj.atom A) (gr1p173 d)) (gr1p174 d))))))))

/-- Atom 16: context after. -/
abbrev xcK1b_nf_post16 (d : TwoDualizableData A) := (Word.comp (gr1p176 d) (Word.whiskerL (Obj.atom A) (gr1p179 d)))

/-- Atom 16: the cell. -/
abbrev xcK1b_nf_eta16 (d : TwoDualizableData A) := (tlW (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom A)))) (trW (nuW (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- Station after atom 16: `pre16 ⊙ (target16 ⊙ post16)`. -/
abbrev xcK1b_nf_M16 (d : TwoDualizableData A) := (Word.comp (xcK1b_nf_pre16 d) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom A)))) (Word.whiskerR (Word.id ((Obj.atom d.dual).tensor (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (xcK1b_nf_post16 d)))


/-- A whiskered bookkeeping cell is a bookkeeping cell (`rebr_compL`, read as a rewrite). -/
private theorem xcK1b_nf_wl_rebr {r s t : Obj B} (u : Word r s) (x y : Word s t) (h : x.braids = y.braids) :
    whiskerLeftIso u.eval (rebr x y h) = rebr (u.comp x) (u.comp y) (braids_compL u h) :=
  (rebr_compL u x y h _).symm

private theorem xcK1b_nf_wr_rebr {s t r : Obj B} (x y : Word s t) (h : x.braids = y.braids) (u : Word t r) :
    whiskerRightIso (rebr x y h) u.eval = rebr (x.comp u) (y.comp u) (braids_compR h u) :=
  (rebr_compR x y u h _).symm

/-- The associator of three word evaluations is a bookkeeping cell (`assocW_eq_rebr` with the braids proof `braids_compAssoc`;
the proof must have the stated type syntactically, or `simp` cannot instantiate the proof arguments of the merges). -/
private theorem xcK1b_nf_assoc_rebr {s t r q : Obj B} (x : Word s t) (y : Word t r) (z : Word r q) :
    α_ x.eval y.eval z.eval = rebr ((x.comp y).comp z) (x.comp (y.comp z)) (braids_compAssoc x y z) :=
  assocW_eq_rebr x y z _

/-- `rebr_trans` under a following factor. -/
private theorem xcK1b_nf_rebr_trans_assoc {s t : Obj B} (x y z : Word s t) (h₁ : x.braids = y.braids) (h₂ : y.braids = z.braids)
    {f : s.eval ⟶ t.eval} (X : z.eval ≅ f) :
    rebr x y h₁ ≪≫ (rebr y z h₂ ≪≫ X) = rebr x z (h₁.trans h₂) ≪≫ X := by
  rw [← Iso.trans_assoc, rebr_trans]

/-- The context form of an atom behind an opaque wrapper: `simp` must not re-match the whiskerings inside a context while it
absorbs the whiskerings outside it (`ctxIso` is an abbreviation and would be re-matched); the wrapper is unfolded afterwards. -/
private noncomputable def xcK1b_nf_cx {a m n b : Obj B} (pre : Word a m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (post : Word n b) : (pre.comp (ws.comp post)).eval ≅ (pre.comp (wt.comp post)).eval :=
  ctxIso pre η post

/-- The innermost whiskering of an atom is a `rebrConj` of its context form (`rebrConj_self`). -/
private theorem xcK1b_nf_ctx_eq_rebrConj {a m n b : Obj B} (pre : Word a m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (post : Word n b) :
    wlIso pre (wrIso η post) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (xcK1b_nf_cx pre η post) rfl rfl :=
  (rebrConj_self (ctxIso pre η post)).symm

/-- Base cases, one per atom head (`simp` needs the atom's shape to be visible, so that it does not match a wrapped context). -/
private theorem xcK1b_nf_base_HS {a b : Obj B} (X Y Z Q : Obj B) (pre : Word a (((X.tensor Y).tensor Z).tensor Q))
    (post : Word ((Z.tensor (X.tensor Y)).tensor Q) b) :
    wlIso pre (wrIso (trW (hexSVar₁W X Y Z) Q) post) =
      rebrConj (pre.comp ((Word.whiskerR (Word.braid (X.tensor Y) Z) Q).comp post))
        (pre.comp ((Word.whiskerR (wS₁Tgt X Y Z) Q).comp post)) (xcK1b_nf_cx pre (trW (hexSVar₁W X Y Z) Q) post) rfl rfl :=
  xcK1b_nf_ctx_eq_rebrConj pre (trW (hexSVar₁W X Y Z) Q) post

private theorem xcK1b_nf_base_HR {a b : Obj B} (X Y Z Q : Obj B) (pre : Word a ((X.tensor (Y.tensor Z)).tensor Q))
    (post : Word (((Y.tensor Z).tensor X).tensor Q) b) :
    wlIso pre (wrIso (trW (hexRVar₁W X Y Z) Q) post) =
      rebrConj (pre.comp ((Word.whiskerR (Word.braid X (Y.tensor Z)) Q).comp post))
        (pre.comp ((Word.whiskerR (wR₁Tgt X Y Z) Q).comp post)) (xcK1b_nf_cx pre (trW (hexRVar₁W X Y Z) Q) post) rfl rfl :=
  xcK1b_nf_ctx_eq_rebrConj pre (trW (hexRVar₁W X Y Z) Q) post

private theorem xcK1b_nf_base_HRl {a b : Obj B} (P X Y Z Q : Obj B) (pre : Word a (P.tensor ((X.tensor (Y.tensor Z)).tensor Q)))
    (post : Word (P.tensor (((Y.tensor Z).tensor X).tensor Q)) b) :
    wlIso pre (wrIso (tlW P (trW (hexRVar₁W X Y Z) Q)) post) =
      rebrConj (pre.comp ((Word.whiskerL P (Word.whiskerR (Word.braid X (Y.tensor Z)) Q)).comp post))
        (pre.comp ((Word.whiskerL P (Word.whiskerR (wR₁Tgt X Y Z) Q)).comp post))
        (xcK1b_nf_cx pre (tlW P (trW (hexRVar₁W X Y Z) Q)) post) rfl rfl :=
  xcK1b_nf_ctx_eq_rebrConj pre (tlW P (trW (hexRVar₁W X Y Z) Q)) post

private theorem xcK1b_nf_base_IC {a b s s' t t' : Obj B} (u : Word s s') (v : Word t t') (pre : Word a (s.tensor t))
    (post : Word (s'.tensor t') b) :
    wlIso pre (wrIso (icW' u v) post) =
      rebrConj (pre.comp ((icSrc u v).comp post)) (pre.comp ((icTgt u v).comp post)) (xcK1b_nf_cx pre (icW' u v) post) rfl rfl :=
  xcK1b_nf_ctx_eq_rebrConj pre (icW' u v) post

private theorem xcK1b_nf_base_NUl {a b : Obj B} (P X Y Q : Obj B) (pre : Word a (P.tensor ((X.tensor Y).tensor Q)))
    (post : Word (P.tensor ((X.tensor Y).tensor Q)) b) :
    wlIso pre (wrIso (tlW P (trW (nuW X Y) Q)) post) =
      rebrConj (pre.comp ((Word.whiskerL P (Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Q)).comp post))
        (pre.comp ((Word.whiskerL P (Word.whiskerR (Word.id (X.tensor Y)) Q)).comp post))
        (xcK1b_nf_cx pre (tlW P (trW (nuW X Y) Q)) post) rfl rfl :=
  xcK1b_nf_ctx_eq_rebrConj pre (tlW P (trW (nuW X Y) Q)) post


/-- `rebrConj_wl_ctx` for the opaque context: a left whiskering outside the context is absorbed into it. -/
private theorem xcK1b_nf_cx_wl {a a₂ m n b : Obj B} {ws wt : Word m n} {η : ws.eval ≅ wt.eval} (a₁ : Word a a₂) (b₁ : Word a₂ m)
    (c₁ : Word n b) {x y : Word a b} (h₁ : x.braids = (a₁.comp (b₁.comp (ws.comp c₁))).braids)
    (h₂ : (a₁.comp (b₁.comp (wt.comp c₁))).braids = y.braids) :
    rebrConj x y (wlIso a₁ (xcK1b_nf_cx b₁ η c₁)) h₁ h₂ =
      rebrConj x y (xcK1b_nf_cx (a₁.comp b₁) η c₁) (h₁.trans (braids_wl_ctx a₁ b₁ ws c₁))
        ((braids_wl_ctx a₁ b₁ wt c₁).symm.trans h₂) :=
  rebrConj_wl_ctx η a₁ b₁ c₁ h₁ h₂

/-- `rebrConj_ctx_wr` for the opaque context: a right whiskering outside the context is absorbed into it. -/
private theorem xcK1b_nf_cx_wr {a m n b₂ b : Obj B} {ws wt : Word m n} {η : ws.eval ≅ wt.eval} (a₁ : Word a m) (c₁ : Word n b₂)
    (d₁ : Word b₂ b) {x y : Word a b} (h₁ : x.braids = ((a₁.comp (ws.comp c₁)).comp d₁).braids)
    (h₂ : ((a₁.comp (wt.comp c₁)).comp d₁).braids = y.braids) :
    rebrConj x y (wrIso (xcK1b_nf_cx a₁ η c₁) d₁) h₁ h₂ =
      rebrConj x y (xcK1b_nf_cx a₁ η (c₁.comp d₁)) (h₁.trans (braids_ctx_wr a₁ ws c₁ d₁))
        ((braids_ctx_wr a₁ wt c₁ d₁).symm.trans h₂) :=
  rebrConj_ctx_wr η a₁ c₁ d₁ h₁ h₂


set_option linter.unusedSimpArgs false in
/-- **The normal form of Compare1A1**: `g1rCmp1A1 d` is the chain of its sixteen rule applications as `rebrConj` atoms in the
generator's contexts (HS; HR ×7; IC ×6; NU ×2), the bookkeeping between them absorbed. -/
theorem xcK1b_cmp1A1_nf (d : TwoDualizableData A) :
    g1rCmp1A1 d =
    rebrConj (g1rCmp1AWord0 d) (xcK1b_nf_M1 d) (ctxIso (xcK1b_nf_pre1 d) (xcK1b_nf_eta1 d) (xcK1b_nf_post1 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M1 d) (xcK1b_nf_M2 d) (ctxIso (xcK1b_nf_pre2 d) (xcK1b_nf_eta2 d) (xcK1b_nf_post2 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M2 d) (xcK1b_nf_M3 d) (ctxIso (xcK1b_nf_pre3 d) (xcK1b_nf_eta3 d) (xcK1b_nf_post3 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M3 d) (xcK1b_nf_M4 d) (ctxIso (xcK1b_nf_pre4 d) (xcK1b_nf_eta4 d) (xcK1b_nf_post4 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M4 d) (xcK1b_nf_M5 d) (ctxIso (xcK1b_nf_pre5 d) (xcK1b_nf_eta5 d) (xcK1b_nf_post5 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M5 d) (xcK1b_nf_M6 d) (ctxIso (xcK1b_nf_pre6 d) (xcK1b_nf_eta6 d) (xcK1b_nf_post6 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M6 d) (xcK1b_nf_M7 d) (ctxIso (xcK1b_nf_pre7 d) (xcK1b_nf_eta7 d) (xcK1b_nf_post7 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M7 d) (xcK1b_nf_M8 d) (ctxIso (xcK1b_nf_pre8 d) (xcK1b_nf_eta8 d) (xcK1b_nf_post8 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M8 d) (xcK1b_nf_M9 d) (ctxIso (xcK1b_nf_pre9 d) (xcK1b_nf_eta9 d) (xcK1b_nf_post9 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M9 d) (xcK1b_nf_M10 d) (ctxIso (xcK1b_nf_pre10 d) (xcK1b_nf_eta10 d) (xcK1b_nf_post10 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M10 d) (xcK1b_nf_M11 d) (ctxIso (xcK1b_nf_pre11 d) (xcK1b_nf_eta11 d) (xcK1b_nf_post11 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M11 d) (xcK1b_nf_M12 d) (ctxIso (xcK1b_nf_pre12 d) (xcK1b_nf_eta12 d) (xcK1b_nf_post12 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M12 d) (xcK1b_nf_M13 d) (ctxIso (xcK1b_nf_pre13 d) (xcK1b_nf_eta13 d) (xcK1b_nf_post13 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M13 d) (xcK1b_nf_M14 d) (ctxIso (xcK1b_nf_pre14 d) (xcK1b_nf_eta14 d) (xcK1b_nf_post14 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M14 d) (xcK1b_nf_M15 d) (ctxIso (xcK1b_nf_pre15 d) (xcK1b_nf_eta15 d) (xcK1b_nf_post15 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    rebrConj (xcK1b_nf_M15 d) (g1rCmp1AWord16 d) (ctxIso (xcK1b_nf_pre16 d) (xcK1b_nf_eta16 d) (xcK1b_nf_post16 d))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  rw [xcK1b_nf_canon]
  simp only [Iso.trans_assoc, xcK1b_nf_wl_rebr, xcK1b_nf_wr_rebr, xcK1b_nf_assoc_rebr, runit_eq_rebr, lunit_eq_rebr,
    rebr_symm, rebr_trans, xcK1b_nf_rebr_trans_assoc, xcK1b_nf_base_HS, xcK1b_nf_base_HR, xcK1b_nf_base_HRl, xcK1b_nf_base_IC, xcK1b_nf_base_NUl,
    rebrConj_wlIso, rebrConj_wrIso, xcK1b_nf_cx_wl, xcK1b_nf_cx_wr]
  simp only [xcK1b_nf_cx, rebrConj, Iso.trans_assoc, rebr_trans, xcK1b_nf_rebr_trans_assoc]

end

end TwoDualizableData

end Cattrace
