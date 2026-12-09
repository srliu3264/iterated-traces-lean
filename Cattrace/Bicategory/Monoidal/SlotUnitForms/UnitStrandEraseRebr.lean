import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandErase
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandEraseCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `UnitStrandEraseRebr`: the bookkeeping cell commutes with the unit removal (statement)

STATEMENT MODULE (G2 worker a652, 2026-10-27 06:30Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandEraseRebr`; one `sorry`,
`rebr_eraseNat`; its own DAG node `lem_rebr_erase_nat`, blocked on coord/HUMAN.md question 1 like its sibling
`lem_3_fold_braid_compat_assoc_bookkeeping`, the maintainer's ruling 06:20Z).

## What it says
For two coherence words `w₁ w₂ : Word s t` over `Option B` (one hole, proper) with the same braidings, the rebracketing cell `rebr` between
their erased forms `w₁.erase`, `w₂.erase` and the one between their unit fillings `w₁.fill I`, `w₂.fill I` are carried into each other by the
unit-removal pseudonaturality `Word.eraseNat` (`UnitStrandErase`):
`ε_s ◁ (rebr w₁.erase w₂.erase).hom ≫ (eraseNat w₂).hom = (eraseNat w₁).hom ≫ (rebr (w₁.fill I) (w₂.fill I)).hom ▷ ε_t`,
i.e. `IsModif (eraseNat w₁) (eraseNat w₂) (rebr w₁.erase w₂.erase).hom (rebr (w₁.fill I) (w₂.fill I)).hom` — the modification axiom of
`rebr` at the unit removal `ε = Obj.eraseHom`. It is the exact analogue of `rebr_transport` (Words.lean: `rebr` at the transport along a
1-cell on the hole, `s.hom f ◁ (rebr (w₁.fill X') (w₂.fill X')).hom ≫ (transport f w₂).hom = (transport f w₁).hom ≫ (rebr (w₁.fill X)
(w₂.fill X)).hom ▷ t.hom f`) and of `rebr_subst` (at the substitution): the fourth law of the bookkeeping family.

## Why (source)
The proofs of the Tail of the s1 identity — (T) `xcLS1_transport` (XiCoreL_S1Transport), (U) `xcLS1_unitSide` (XiCoreL_S1UnitSide),
(F) `xcLS1_firedErase` (XiCoreL_S1FiredErase) — compare G4's letters, bracketed G4's way, with the hole-word stations `xcLS1_HWZ`,
`xcLS1_HWPi` bracketed the hole-word's way, through `rebr`s on both sides of `Word.eraseNat` (`xcLS1_tCell`, `xcLS1_uCell`: `rebr (HWZ.erase)
tW45`, `rebr tW45 (HWPi.erase)`; (F): `rebr HWZe HWPie` against the fourteen `rebrConj` factors of `xcLS1_cellH d I`). Moving a `rebr`
through `eraseNat` is this law, as moving one through `Word.transport` is `rebr_transport` (used by `xcLS1_ladder_rung`, XiCoreL_S1LadderRungs).

## Proof (natural language; the family's reduction)
`rebr w₁ w₂ h = (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some.eval` is the evaluation of a formal coherence cell `Cell w₁ w₂`
(`rebr_eq_cell`: every cell `c : Cell w₁ w₂` has `c.eval = rebr w₁ w₂ h`; `Cell.eval_unique`). By induction on a cell `c`: every generator of
`Cell` (an associator move — `assocUnit`, `assocCounit`, `pentagon` —, a naturality step of the braiding, an interchange of a braiding-free
block, a unit law of composition or whiskering) commutes with `Word.eraseNat` by the naturality in the 2-cells of the structure cell it
uses, at the unit-removal 1-cells (`assocNat_natural`, `braidNat_natural`, the modification axioms of the 2-unitors `λ`, `μ`, `ρ` and of the
braiding-unit cells `braidUnitUIso`, `braidUnitZetaIso` — the cells `Word.eraseNat` is built from); the closure rules (`trans`, `compL`/`compR`,
`whiskerL`/`whiskerR`) commute by the pasting rules of `compNat` and `whiskerNatLeft`/`whiskerNatRight` (`Word.eraseNat`'s own recursion:
`Word.glueLNat`, `Word.glueRNat`). `Cell.eval_unique` carries the equation from the derivation to the given `rebr`. In the quasistrict
reading of question 1 both sides are the unique coherence 2-cell between the parallel coherence 1-cells `ε_s ≫ (w₂.erase).eval` and
`(w₁.fill I).eval ≫ ε_t` (words in the strand 0-cells and the unit; `ε` consists of unitors and identities), an instance of the coherence
theorem for symmetric monoidal bicategories with generating 1-cells (Gurski–Osorno), exactly as the laws of the sibling node.

## Footprint (expected)
Standard axioms plus `sorryAx` through this theorem (its own node `lem_rebr_erase_nat`), settled by the human's answer to question 1
together with `lem_3_fold_braid_compat_assoc_bookkeeping` (`threeFoldBraid_quasistrictBookkeeping`, `rebr_transport`, `rebr_subst`).
Edge test: well-typed at the station `xcLS1_HWZ` against its rebracketed copy `Word.comp (Word.id _) (xcLS1_HWZ d)` (proper, one hole; braidings equal by `simp`); NOT at `xcLS1_HWZ` against `xcLS1_HWPi`, whose unit fillings are not braid-equal — in (F) the law applies rung by rung, to the `rebr`s of each `rebrConj` factor. -/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The bookkeeping cell commutes with the unit removal** (`lem_rebr_erase_nat`): for proper one-hole words `w₁ w₂ : Word s t` with the
same braidings, `ε_s ◁ (rebr w₁.erase w₂.erase).hom ≫ (eraseNat w₂).hom = (eraseNat w₁).hom ≫ (rebr (w₁.fill I) (w₂.fill I)).hom ▷ ε_t`
— the analogue of `rebr_transport` at the unit removal. Proof and footprint in the module docstring (the bookkeeping family, question 1). -/
theorem rebr_eraseNat {s t : Obj (Option B)} (w₁ w₂ : Word s t) (hp₁ : w₁.Proper) (hp₂ : w₂.Proper) (h : s.holes ≤ 1)
    (hE : (w₁.erase hp₁ h).braids = (w₂.erase hp₂ h).braids)
    (hI : (w₁.fill (unitObj B)).braids = (w₂.fill (unitObj B)).braids) :
    s.eraseHom ◁ (rebr (w₁.erase hp₁ h) (w₂.erase hp₂ h) hE).hom ≫ (Word.eraseNat w₂ hp₂ h).hom =
      (Word.eraseNat w₁ hp₁ h).hom ≫ (rebr (w₁.fill (unitObj B)) (w₂.fill (unitObj B)) hI).hom ▷ t.eraseHom := by
  exact rebr_eraseNat_of (fun w₁ w₂ h => rebr_isCast w₁ w₂ h) w₁ w₂ hp₁ hp₂ h hE hI

end Cattrace.BraidedMonoidalBicategory
