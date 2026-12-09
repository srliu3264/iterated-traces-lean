import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-! # `XiRebrConjCastIcKit`: the interchange of two braid blocks, under the cast kit's leaf name

G3 (D2 core hand), 2026-10-31; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIcKit` (a tool module, sorry-free).
G4's `kit_closure` (`NecklaceCasts.Tactic`) closes a leaf `IsCastIso (c args)` by a lemma named `isCast_c` resolved in the calling scope,
and for `c = blockInterchange` falls back to a reification of one argument as a `Word` — which does not read the literal `Word.eval w`
arguments of the braidnorm chains (`rcR_betaA`, the Ξ chains `slotBraidCompatR1/R2`, `pentRBraidCompat`, …), whose interchange atoms
are `blockInterchange (Word.eval u) (Word.eval v)` for two braid words `u`, `v`. This module states that leaf shape under the name the
dispatch tries first: `isCast_blockInterchange u v : IsCastIso (blockInterchange u.eval v.eval)`, a corollary of `isCast_blockInterchange_eval`
(`XiRebrConjCastIc`: the interchanger with a coherence word in its first argument is a cast, for every second argument). Nothing here is an
instance or a simp lemma. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The interchange of two braid blocks is a cast**: `blockInterchange u.eval v.eval` for coherence words `u`, `v` — the leaf shape of the
braidnorm chains, under the cast kit's leaf name (`kit_closure` resolves `isCast_blockInterchange` for the cell `blockInterchange`). -/
theorem isCast_blockInterchange {s s' t t' : Obj B} (u : Word s s') (v : Word t t') :
    IsCastIso (blockInterchange u.eval v.eval) :=
  isCast_blockInterchange_eval u v.eval

end BraidedMonoidalBicategory

end Cattrace
