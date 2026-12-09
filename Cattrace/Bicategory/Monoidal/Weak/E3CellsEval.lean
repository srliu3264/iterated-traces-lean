import Cattrace.Bicategory.Monoidal.Weak.E3Cells

/-!
# The genuine (E3) bookkeeping cells, part 2: `E3Cell.eval` over the fully weak braided structure

DAG node `def_e3_bookkeeping_cell` (2): the 2-cell of a genuine (E3) cell in a braided monoidal bicategory in the FULLY WEAK
sense (Campbell–Ponto Definitions 6.3 and 6.10, `iterated_traces.tex` lines 963, 1052; Stay, `ccb.tex` lines 690-1103 and
1119-1121), stated over `Cattrace.BraidedMonoidalBicategoryStructWeak` (the weak monoidal 2-cell data `π`, `λ`, `μ`, `ρ` with
their axioms and the braiding `b` as a pseudonatural adjoint equivalence — all that the 28 generators evaluate to). One clause
per generator, each the GENUINE structure cell it names: the unitors and associator of `B` (`λ_`, `ρ_`, `α_`), the unit
constraint `ι = (tensorFun B).mapId`, the tensorator at identity pairs (`tensorLeftComp`, `tensorRightComp`), the interchanger
`blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), the unit, counit and pentagonator of `a`
(`assocUnit`, `assocCounit`, `pentagonator`), the pseudonaturality 2-cells `assocNat`, `assocInvNat` (with `ι` and the tensorator
at the identity arguments, exactly as the quasistrict clauses write them) and `braidNat` at an identity. The clauses are, byte
for byte, the 28 clauses of the quasistrict `Cell.eval` (`ThreeFoldBraidCompat/Cells.lean` lines 75-108) without the 29th
(`ofBraidsEq ↦ eqToIso …`, the cast): in a quasistrict `B` the two evaluations agree (`E3Cell.toCell_eval`, module
`Weak.E3CellsToCell`). No quasistrict field, no `eqToIso`, no cast kit is used or imported; the import closure is that of
`ThreeFoldBraidCompat.Syntax` (re-bound to the weak struct by row 3 of `coord/changes/later_inplace_set.md`) and `BraidsShape`.

Where the quasistrict chains of `lem_3_fold_braid_compat` wrote the cast `rebr w₁ w₂`, the weak twins
(`lem_3_fold_braid_compat_weak`, `def_3_fold_twisting_gamma1_weak`, `def_3_fold_twisting_gamma2_weak`) write
`(c : E3Cell w₁ w₂).eval` for an explicit cell `c` emitted by the generators' E3 normaliser.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Eval

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **The 2-cell of a genuine (E3) bookkeeping cell** in a fully weak braided monoidal bicategory (DAG node
`def_e3_bookkeeping_cell` (2)): each generator is the structure cell it names (`assocUnit`, `assocCounit`, `pentagonator`,
`assocNat`, `assocInvNat`, `braidNat`, `(tensorFun B).mapId`, `tensorLeftComp`, `tensorRightComp`, `blockInterchange`, the
unitors and associator of `B`), with the unit constraint `ι` where a word writes `U_{t ⊗ r}` for `U_t ⊗ U_r`; the closure
operations are the composition, inversion and whiskerings of 2-cells (`≪≫`, `Iso.symm`, `whiskerLeftIso`,
`whiskerRightIso`, `tlIso`, `trIso`). Byte for byte the first 28 clauses of the quasistrict `Cell.eval`
(`ThreeFoldBraidCompat/Cells.lean`); the cast clause `ofBraidsEq` has no counterpart. Genuine cells only: every cell named here
is a field of the weak classes or built from one by the pseudofunctor structure of `⊗` and the bicategory structure of `B`. -/
noncomputable def E3Cell.eval : ∀ {s t : Obj B} {w₁ w₂ : Word s t}, E3Cell w₁ w₂ → (w₁.eval ≅ w₂.eval)
  | _, _, _, _, .refl _ => Iso.refl _
  | _, _, _, _, .symm c => c.eval.symm
  | _, _, _, _, .trans c c' => c.eval ≪≫ c'.eval
  | _, _, _, _, .compL u c => whiskerLeftIso u.eval c.eval
  | _, _, _, _, .compR c u => whiskerRightIso c.eval u.eval
  | _, _, _, _, .whiskerL p c => tlIso p.eval c.eval
  | _, _, _, _, .whiskerR c q => trIso c.eval q.eval
  | _, _, _, _, .idComp w => λ_ w.eval
  | _, _, _, _, .compId w => ρ_ w.eval
  | _, _, _, _, .compAssoc u v w => α_ u.eval v.eval w.eval
  | _, _, _, _, .whiskerLId p s => (tensorFun B).mapId (p.eval, s.eval)
  | _, _, _, _, .whiskerRId s q => (tensorFun B).mapId (s.eval, q.eval)
  | _, _, _, _, .whiskerLComp p u v => tensorLeftComp p.eval u.eval v.eval
  | _, _, _, _, .whiskerRComp u v q => tensorRightComp u.eval v.eval q.eval
  | _, _, _, _, .interchange u v _ => (blockInterchange u.eval v.eval).symm
  | _, _, _, _, .assocUnit s t r => MonoidalBicategory.assocUnit s.eval t.eval r.eval
  | _, _, _, _, .assocCounit s t r => MonoidalBicategory.assocCounit s.eval t.eval r.eval
  | _, _, _, _, .pentagon s t r q => MonoidalBicategory.pentagonator s.eval t.eval r.eval q.eval
  | _, _, _, _, .assocNatL u t r =>
      assocNat u.eval (𝟙 t.eval) (𝟙 r.eval) ≪≫
        whiskerLeftIso (assoc _ _ _) (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, r.eval)))
  | _, _, _, _, .assocNatM s v r => assocNat (𝟙 s.eval) v.eval (𝟙 r.eval)
  | _, _, _, _, .assocNatR s t w =>
      whiskerRightIso (tensorIsoL ((tensorFun B).mapId (s.eval, t.eval)).symm w.eval) (assoc _ _ _) ≪≫
        assocNat (𝟙 s.eval) (𝟙 t.eval) w.eval
  | _, _, _, _, .assocInvNatL u t r =>
      whiskerRightIso (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, r.eval)).symm) (assocInv _ _ _) ≪≫
        assocInvNat u.eval (𝟙 t.eval) (𝟙 r.eval)
  | _, _, _, _, .assocInvNatM s v r => assocInvNat (𝟙 s.eval) v.eval (𝟙 r.eval)
  | _, _, _, _, .assocInvNatR s t w =>
      assocInvNat (𝟙 s.eval) (𝟙 t.eval) w.eval ≪≫
        whiskerLeftIso (assocInv _ _ _) (tensorIsoL ((tensorFun B).mapId (s.eval, t.eval)) w.eval)
  | _, _, _, _, .braidNatL u _ t => braidNat u.eval (𝟙 t.eval)
  | _, _, _, _, .braidNatR s v _ => braidNat (𝟙 s.eval) v.eval

end Eval

end Cattrace.BraidedMonoidalBicategory
