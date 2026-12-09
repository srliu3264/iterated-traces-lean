import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TenStrandE3
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.SixStrand
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-!
# The cells `Ξ`, `Ξ'` of `lem_3_fold_braid_compat` are casts (G1 helper for the node's step 9)

Under the quasistrict ruling of 2026-10-30 (`SETUP.md`, `coord/changes/quasistrict.md`) every structure 2-cell that the
part modules `ThreeFoldBraidCompat.{SixStrand, TenStrandA, …, TenStrandE3}` compose is a cast (`IsCast`, the tool module
`Cattrace.Bicategory.Monoidal.Quasistrict`): the bookkeeping cells `rebr` (`rebr_isCast`, `EvalIsCast`), the hexagon variants
`hexRVar₁`, `hexSVar₁` (`SlotUnitForms.XiUnitLeafCasts`), the syllepsis (`isCast_syllepsis`), the pseudonaturality of `b` at an
identity on one side (QS.2, `isCast_braidNat_id_fst/snd`; the two `braidNat` cells of the chain, in parts A and D2, have the
identity on one side and a braiding on the other), the interchange of two block words (`isCast_blockInterchange_eval`,
`SlotUnitForms.XiRebrConjCastIc`), the associators and unitors of `B` (`Bicategory.Strict`), and `⊗` on 2-cells (`tlIso`, `trIso`).
Casts are closed under `≪≫`, `.symm`, whiskering and `⊗`, so each part is a cast by a closure over its body (the tactic
`tsn_cast_closure`), `Ξ⁻¹` by the closure over the eight parts, and `Ξ = (Ξ⁻¹).symm`, `Ξ' = (Ξ'⁻¹).symm` likewise. The main
module `ThreeFoldBraidCompat` derives the five naturality statements of the node's step 9 from these facts and G2's
`Word.transport_isCast` (module `ThreeFoldBraidCompat.TransportCast`) by `IsCast.ext`: two parallel casts agree. Every public
name is prefixed `tsn_` (G1's convention for this item).

The closure tactic dispatches on the head constant of the iso (as G4's kit does): a failing unification of a cast row against a
deep composite of these bodies unfolds `Word.eval`, `tensorFun` and the braiding and runs into the heartbeat limit (measured
on the six-strand chain, 2026-10-30), so no row is ever tried against a goal it does not fit. -/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace

namespace TsnClosure

open Lean Elab Tactic Meta

/-- The cast row for the head constant of a 2-cell iso of the `ThreeFoldBraidCompat` bodies: the closure steps (`≪≫`, `.symm`,
whiskering, `tlIso`, `trIso`) and the leaves (`rebr`, `hexSVar₁`, `hexRVar₁`, the syllepsis, `braidNat` at an identity,
`blockInterchange` of a block word, `α_`, `λ_`, `ρ_`). -/
def tsn_leafLemma (e : Expr) : MetaM Name := do
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ =>
    if n == ``CategoryTheory.Iso.trans then return ``Cattrace.IsCastIso.trans
    if n == ``CategoryTheory.Iso.symm then return ``Cattrace.IsCastIso.symm
    if n == ``CategoryTheory.Bicategory.whiskerLeftIso then return ``Cattrace.IsCastIso.whiskerLeftIso
    if n == ``CategoryTheory.Bicategory.whiskerRightIso then return ``Cattrace.IsCastIso.whiskerRightIso
    if n == ``CategoryTheory.Bicategory.associator then return ``Cattrace.IsCastIso.associator
    if n == ``CategoryTheory.Bicategory.leftUnitor then return ``Cattrace.IsCastIso.leftUnitor
    if n == ``CategoryTheory.Bicategory.rightUnitor then return ``Cattrace.IsCastIso.rightUnitor
    if n == ``Cattrace.BraidedMonoidalBicategory.tlIso then return ``Cattrace.BraidedMonoidalBicategory.isCast_tlIso
    if n == ``Cattrace.BraidedMonoidalBicategory.trIso then return ``Cattrace.BraidedMonoidalBicategory.isCast_trIso
    if n == ``Cattrace.BraidedMonoidalBicategory.rebr then return ``Cattrace.BraidedMonoidalBicategory.rebr_isCast
    if n == ``Cattrace.BraidedMonoidalBicategory.hexSVar₁ then return ``Cattrace.BraidedMonoidalBicategory.isCast_hexSVar₁
    if n == ``Cattrace.BraidedMonoidalBicategory.hexRVar₁ then return ``Cattrace.BraidedMonoidalBicategory.isCast_hexRVar₁
    if n == ``Cattrace.SyllepticMonoidalBicategory.syllepsis then return ``Cattrace.SyllepticMonoidalBicategory.isCast_syllepsis
    if n == ``Cattrace.MonoidalBicategory.blockInterchange then
      return ``Cattrace.BraidedMonoidalBicategory.isCast_blockInterchange_eval
    if n == ``Cattrace.BraidedMonoidalBicategory.braidNat then
      let args := e.getAppArgs
      let f := args[args.size - 2]!.consumeMData
      let g := args[args.size - 1]!.consumeMData
      if f.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.id then
        return ``Cattrace.BraidedMonoidalBicategory.isCast_braidNat_id_fst
      if g.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.id then
        return ``Cattrace.BraidedMonoidalBicategory.isCast_braidNat_id_snd
      throwError "tsn_cast_closure: braidNat at two non-identity 1-cells"
    throwError "tsn_cast_closure: no cast row for the cell {n}"
  | _ => throwError "tsn_cast_closure: a leaf without a head constant"

/-- Close `IsCastIso e` (or `IsCast e.hom`) by the row of `e`'s head constant and recurse into the goals it leaves; no
unification is ever attempted that does not fit. -/
partial def tsn_close (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let e ← if t.getAppFn.isConstOf ``Cattrace.IsCastIso then pure t.appArg!
    else if t.getAppFn.isConstOf ``Cattrace.IsCast then
      let θ := t.appArg!.consumeMData
      if θ.getAppFn.isConstOf ``CategoryTheory.Iso.hom then pure θ.appArg!
      else throwError "tsn_cast_closure: an IsCast goal that is not the hom of an iso"
    else throwError "tsn_cast_closure: not a cast goal"
  let lem ← tsn_leafLemma e
  let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
  for g' in gs do
    unless ← g'.isAssigned do tsn_close g'

/-- `tsn_cast_closure`: prove `IsCastIso e` (or `IsCast e.hom`) for a composite `e` of the cells of the `ThreeFoldBraidCompat`
bodies, dispatching on the head constant of each sub-iso and applying exactly one row per node. Closure rows: `≪≫`
(`IsCastIso.trans`), `.symm`, `whiskerLeftIso`, `whiskerRightIso`, `tlIso`, `trIso`. Leaf rows: `rebr` (`rebr_isCast`),
`hexSVar₁`, `hexRVar₁` (`isCast_hexSVar₁`, `isCast_hexRVar₁`), `syllepsis` (`isCast_syllepsis`), `braidNat (𝟙 _) g` and
`braidNat f (𝟙 _)` (`isCast_braidNat_id_fst/snd`), `blockInterchange u.eval k` (`isCast_blockInterchange_eval`), `α_`, `λ_`, `ρ_`
(`Bicategory.Strict`, through the scoped instance of `Cattrace.Quasistrict`). A sub-iso with any other head constant, a
`braidNat` at two non-identity 1-cells, or a goal that is not a cast goal is reported by name, and nothing is unfolded. -/
elab "tsn_cast_closure" : tactic => do
  tsn_close (← getMainGoal)
  replaceMainGoal []

end TsnClosure

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

section Six
variable (X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- `Ξ'⁻¹` (the six-strand chain of part (ii), `ThreeFoldBraidCompat.SixStrand`) is a cast. -/
theorem tsn_isCast_sixStrandBraidCompatInv : IsCastIso (sixStrandBraidCompatInv X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta sixStrandBraidCompatInv
  tsn_cast_closure

/-- `Ξ' : Π'_J ≅ Π4'` is a cast. -/
theorem tsn_isCast_sixStrandBraidCompat : IsCastIso (sixStrandBraidCompat X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta sixStrandBraidCompat
  exact IsCastIso.symm (tsn_isCast_sixStrandBraidCompatInv X₅ X₆ X₇ X₈ X₉ X₁₀)

end Six

section Ten
variable (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- Part A of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatA : IsCastIso (tenStrandBraidCompatA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatA
  tsn_cast_closure

/-- Part B of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatB : IsCastIso (tenStrandBraidCompatB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatB
  tsn_cast_closure

/-- Part C of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatC : IsCastIso (tenStrandBraidCompatC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatC
  tsn_cast_closure

/-- Part D1 of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatD1 : IsCastIso (tenStrandBraidCompatD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatD1
  tsn_cast_closure

/-- Part D2 of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatD2 : IsCastIso (tenStrandBraidCompatD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatD2
  tsn_cast_closure

/-- Part E1 of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatE1 : IsCastIso (tenStrandBraidCompatE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatE1
  tsn_cast_closure

/-- Part E2 of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatE2 : IsCastIso (tenStrandBraidCompatE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatE2
  tsn_cast_closure

/-- Part E3 of `Ξ⁻¹` is a cast. -/
theorem tsn_isCast_tenStrandBraidCompatE3 : IsCastIso (tenStrandBraidCompatE3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  delta tenStrandBraidCompatE3
  tsn_cast_closure

/-- The chain `A ≪≫ B ≪≫ C ≪≫ D1 ≪≫ D2 ≪≫ E1 ≪≫ E2 ≪≫ E3` of the eight parts — the body of `tenStrandBraidCompatInv`, the
node's `Ξ⁻¹ : Π' ≅ Π_J` (the main module `ThreeFoldBraidCompat`, which this module cannot import) — is a cast; `Ξ` is its
inverse, so `IsCastIso.symm` of this lemma is the fact `IsCastIso (tenStrandBraidCompat …)` the main module uses. -/
theorem tsn_isCast_tenStrandBraidCompatChain :
    IsCastIso (tenStrandBraidCompatA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) :=
  (tsn_isCast_tenStrandBraidCompatA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
    ((tsn_isCast_tenStrandBraidCompatB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
      ((tsn_isCast_tenStrandBraidCompatC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
        ((tsn_isCast_tenStrandBraidCompatD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
          ((tsn_isCast_tenStrandBraidCompatD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
            ((tsn_isCast_tenStrandBraidCompatE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
              ((tsn_isCast_tenStrandBraidCompatE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).trans
                ((tsn_isCast_tenStrandBraidCompatE3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))))))

end Ten

end BraidedMonoidalBicategory

end Cattrace
