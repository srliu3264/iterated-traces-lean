import Lean

/-!
# `kernel_rfl`: a definitional equation checked by the kernel alone

DAG node `lem_3_fold_braid_compat_weak` (iii), G4 hand P5 (2026-11-14). The naturality proofs of `Ξ_weak`, `Ξ'_weak` need, for each
genuine (E3) cell `e3<part>_<step> X₁ … X₁₀` of hand X1's chains and each hole strand `Xₖ`, the equation
`E3Cell.fill Xₖ (e3<part>_<step> (some X₁) … none … (some X₁₀)) = e3<part>_<step> X₁ … X₁₀` (the cell written for the template, filled
at `Xₖ`, IS the cell): it holds by `rfl` (`E3Cell.fill` and `Word.fill` are structural recursions, `Obj.fill X (atom none) = atom X`,
`Obj.fill X (atom (some Y)) = atom Y`), and the kernel verifies it in time linear in the size of the cell (≈ 2.5 ms per constructor,
measured on `e3s_1`: 541 constructors, 1.35 s). The elaborator's `Meta.isDefEq`, which `theorem … := rfl` runs FIRST on the same two
terms, is 15-20 times slower on them (23 s on `e3s_1`; the cells of the ten-strand chain have up to 8573 constructors), so this
module provides the command

  `kernel_rfl name (binders) : lhs = rhs`

which elaborates the binders and the statement as usual, and adds the theorem `name : ∀ binders, lhs = rhs` with the proof term
`Eq.refl rhs` directly (`addDecl`), so that the definitional equality of the two sides is checked by the kernel ONLY. Nothing is
assumed: the kernel's check is the complete check of the theorem (`#print axioms` shows no axiom), exactly as for `theorem … := rfl`
after its elaboration; the command only skips the elaborator's duplicate of the kernel's work. The section variables in scope are
abstracted; an optional docstring is attached to the theorem.

WHAT IT DOES NOT DO (the maintainer's conditions of 2026-11-14): it adds THEOREMS only, with the statement exactly as written — never a
`def`, an `axiom` or an `opaque`; it uses no trust shortcut — no `Lean.ofReduceBool`, no `native_decide`, no `unsafe`, no
`implemented_by`, no `sorry` — only `addDecl` of a `thmDecl` whose value is `Eq.refl rhs`, which the kernel checks exactly as it checks
the value of any theorem. Hence `#print axioms` of a theorem it produces is a subset of the axioms its statement uses, in this project
`{propext, Classical.choice, Quot.sound}` (the fill theorems of the E3 cells show `[propext]`). WHY: the elaborator's `Meta.isDefEq`
runs 15-20 times slower than the kernel on the cells' fill equations (23 s against 1.3 s on a 541-constructor cell; the 8573-constructor
cells of the ten-strand chain exceed a module's time limit by `rfl`, and are checked by the kernel in 16 s), and on the chains' letter
equations `<chain> = <chain in the letters' form>` of the part modules. USED IN: the `NaturalCells<P><j>S<k>` modules (`e3<p>_<n>_fill<k>`)
and the part modules `Natural<P>S<k>` (`<chain>_fill<k>`) of this set, and nowhere else.

TWO NOTES OF THE REVIEW (G3 hand DC, 2026-11-14 20:30Z, on md5 3b781a40; the code is unchanged since). (N1) If the kernel REJECTS the
equation, `addDecl` throws: the command reports the kernel's error, the file ERRORS (it can neither compile to an .olean nor land), and
Lean's recovery keeps the name as an unchecked constant for the rest of the file (exactly as after a failed `theorem … := rfl`), so the
later commands of the file still run — a red `kernel_rfl` is a red module, never a silently weakened one. (N2) The command abstracts ALL
the section variables in scope (`runTermElabM`'s `vars`), not only the used ones as `theorem` does: a `variable (h : …)` in scope would
change the shape of every `kernel_rfl` statement. RULE for every module using it, kept by the generator: the variable scope of a
`kernel_rfl` holds exactly what its statement needs and nothing of hypothesis type — `{B : Type u}` alone for the cells' fill theorems
(class-free syntax), `{B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]` for the chains' letter-form equations.
-/

open Lean Elab Command Term Meta

namespace Cattrace.KernelRfl

/-- `kernel_rfl name (binders) : lhs = rhs`: the theorem `name : ∀ binders, lhs = rhs` with the proof `Eq.refl rhs`, checked by the kernel
alone (see the module docstring). -/
syntax (name := kernelRfl) (docComment)? "kernel_rfl " ident (ppSpace bracketedBinder)* " : " term : command

elab_rules : command
  | `(command| $[$doc?:docComment]? kernel_rfl $n:ident $bs* : $ty:term) => do
    let declName := (← getCurrNamespace) ++ n.getId
    runTermElabM fun vars => do
      let (type, value) ← Term.elabBinders bs fun xs => do
        let type ← Term.elabType ty
        Term.synthesizeSyntheticMVarsNoPostponing
        let type ← instantiateMVars type
        let some (_, _, rhs) := type.eq? | throwError "kernel_rfl: the statement is not an equation"
        let value ← mkEqRefl rhs
        let type ← mkForallFVars (vars ++ xs) type
        let value ← mkLambdaFVars (vars ++ xs) value
        pure (type, value)
      let type ← instantiateMVars type
      let value ← instantiateMVars value
      if type.hasMVar || value.hasMVar then throwError "kernel_rfl: the statement has unassigned metavariables"
      let lvls := (collectLevelParams {} type).params.toList
      addDecl (Declaration.thmDecl { name := declName, levelParams := lvls, type := type, value := value })
      if let some doc := doc? then addDocString declName doc doc

end Cattrace.KernelRfl
