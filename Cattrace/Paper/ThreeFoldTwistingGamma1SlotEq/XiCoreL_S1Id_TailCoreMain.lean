import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-! # `XiCoreL_S1Id_TailCoreMain`: the braid-level cell is the braid-word cell conjugated by the sink associator's naturality, generically
(G2, for `xcLS1_tail_core`)

For objects `P Q X X'`, words `S T : a ⟶ P ⊗ (Q ⊗ X)`, `tAIn`, stations `HZ HPi : m ⟶ (P ⊗ Q) ⊗ X` with a cell `c` between them and
`Ew : X ⟶ X'`: with `Zw = P ◁ Q ◁ Ew`, `aOut = a•_{P,Q,X}`, `a' = a•_{P,Q,X'}`, `Qw = a_{P,Q,X} ⊙ Zw`, `θ₁ = rebrConj (S ⊙ Zw) (T ⊙ Zw) (ctxIso tAIn c Qw)`,
`Ψ = rebr ≪≫ wlIso tAIn c ≪≫ rebr : S ⊙ aOut ≅ T ⊙ aOut` and `ν = xcLS1_tailCore_ν = assocInvNat (𝟙 P) (𝟙 Q) Ew ≪≫ a• ◁ tensorIdLeft`
(`Cell.assocInvNatR` evaluated, `xcLS1_tailCore_nu_eq_rebr`): `θ₁ ▷ a' ≪≫ α ≪≫ T ◁ ν ≪≫ α⁻¹ = α ≪≫ S ◁ ν ≪≫ α⁻¹ ≪≫ Ψ ▷ ((P ⊗ Q) ◁ Ew)`.
Both sides are `rebrConj`s of `c` in the contexts `(tAIn, Qw ⊙ a')` and `(tAIn, Word.id ⊙ (P ⊗ Q) ◁ Ew)`, whose braids agree
(`xcLS1_tailCore_hq`): the whiskerings by `rebrConj_whiskerRight`, `rebrConj_ctx_wr`, `rebrConj_wl_pad`, the associators and `ν` as `rebr`s
(`assoc_eq_rebr`, `assoc_symm_eq_rebr`, `rebr_compL`), absorbed by `rebr_trans`, `rebrConj_trans_rebr`, `rebr_trans_rebrConj`, then `rebrConj_ctx'`.
The `Iso.trans` implicits are pinned to the words' `eval`s so that every rewrite is syntactic; `xcLS1_tailCore_cells` restates it on the evaluated
cells of `B` with the word equations as hypotheses, so that `xcLS1_tail_core` is an `exact` with `rfl`/`HEq.rfl` hypotheses. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

section Core
variable {a m : Obj B}

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- `P ◁ Q ◁ Ew` then `a•_{P,Q,X'}` and `a•_{P,Q,X}` then `(P ⊗ Q) ◁ Ew` have the same positioned braidings. -/
theorem xcLS1_tailCore_hbr (P Q X X' : Obj B) (Ew : Word X X') :
    ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X')).braids = ((Word.assocInv P Q X).comp (Word.whiskerL (P.tensor Q) Ew)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The contexts `(a_{P,Q,X} ⊙ P ◁ Q ◁ Ew) ⊙ a•_{P,Q,X'}` and `Word.id ⊙ (P ⊗ Q) ◁ Ew` have the same positioned braidings. -/
theorem xcLS1_tailCore_hq (P Q X X' : Obj B) (Ew : Word X X') :
    (((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew))).comp (Word.assocInv P Q X')).braids = ((Word.id ((P.tensor Q).tensor X)).comp (Word.whiskerL (P.tensor Q) Ew)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

/-- The naturality of `a•` at `(𝟙 P, 𝟙 Q, Ew)` followed by the unit constraint `tensorIdLeft`, typed on words:
`P ◁ Q ◁ Ew ⊙ a•_{P,Q,X'} ≅ a•_{P,Q,X} ⊙ (P ⊗ Q) ◁ Ew` (the `assocInv` part of `sinkBottomPast`). -/
def xcLS1_tailCore_ν (P Q X X' : Obj B) (Ew : Word X X') : ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X')).eval ≅ ((Word.assocInv P Q X).comp (Word.whiskerL (P.tensor Q) Ew)).eval :=
  assocInvNat (𝟙 P.eval) (𝟙 Q.eval) Ew.eval ≪≫ whiskerLeftIso (assocInv P.eval Q.eval X.eval) (tensorIdLeft P.eval Q.eval Ew.eval)

/-- `xcLS1_tailCore_ν` is the bookkeeping cell `Cell.assocInvNatR` (`tensorIdLeft` is `tensorIsoL` of `(tensorFun B).mapId` by `rfl`). -/
theorem xcLS1_tailCore_nu_eq_rebr (P Q X X' : Obj B) (Ew : Word X X') :
    xcLS1_tailCore_ν P Q X X' Ew = rebr ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X')) ((Word.assocInv P Q X).comp (Word.whiskerL (P.tensor Q) Ew)) (xcLS1_tailCore_hbr P Q X X' Ew) := by
  rw [rebr_eq_cell (Cell.assocInvNatR P Q Ew) (xcLS1_tailCore_hbr P Q X X' Ew)]
  rfl

/-- **The core, generically**: `θ₁ ▷ a' ≪≫ α ≪≫ T ◁ ν ≪≫ α⁻¹ = α ≪≫ S ◁ ν ≪≫ α⁻¹ ≪≫ Ψ ▷ ((P ⊗ Q) ◁ Ew)` (module docstring). -/
theorem xcLS1_tailCore_main (P Q X X' : Obj B) (S T : Word a (P.tensor (Q.tensor X))) (tAIn : Word a m)
    (HZ HPi : Word m ((P.tensor Q).tensor X)) (c : HZ.eval ≅ HPi.eval) (Ew : Word X X')
    (hθ₁ : (S.comp (Word.whiskerL P (Word.whiskerL Q Ew))).braids = (tAIn.comp (HZ.comp ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew))))).braids)
    (hθ₂ : (tAIn.comp (HPi.comp ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew))))).braids = (T.comp (Word.whiskerL P (Word.whiskerL Q Ew))).braids)
    (hΨ₁ : (S.comp (Word.assocInv P Q X)).braids = (tAIn.comp HZ).braids)
    (hΨ₂ : (tAIn.comp HPi).braids = (T.comp (Word.assocInv P Q X)).braids) :
    Iso.trans (X := ((S.comp (Word.whiskerL P (Word.whiskerL Q Ew))).comp (Word.assocInv P Q X')).eval) (Y := ((T.comp (Word.whiskerL P (Word.whiskerL Q Ew))).comp (Word.assocInv P Q X')).eval) (Z := ((T.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval)
        (whiskerRightIso (rebrConj (S.comp (Word.whiskerL P (Word.whiskerL Q Ew))) (T.comp (Word.whiskerL P (Word.whiskerL Q Ew))) (ctxIso tAIn c ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew)))) hθ₁ hθ₂) (Word.assocInv P Q X').eval)
        (Iso.trans (X := ((T.comp (Word.whiskerL P (Word.whiskerL Q Ew))).comp (Word.assocInv P Q X')).eval) (Y := (T.comp ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X'))).eval) (Z := ((T.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval)
        (α_ T.eval (Word.whiskerL P (Word.whiskerL Q Ew)).eval (Word.assocInv P Q X').eval)
        (Iso.trans (X := (T.comp ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X'))).eval) (Y := (T.comp ((Word.assocInv P Q X).comp (Word.whiskerL (P.tensor Q) Ew))).eval) (Z := ((T.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval)
        (whiskerLeftIso T.eval (xcLS1_tailCore_ν P Q X X' Ew))
        ((α_ T.eval (Word.assocInv P Q X).eval (Word.whiskerL (P.tensor Q) Ew).eval).symm))) =
    Iso.trans (X := ((S.comp (Word.whiskerL P (Word.whiskerL Q Ew))).comp (Word.assocInv P Q X')).eval) (Y := (S.comp ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X'))).eval) (Z := ((T.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval)
        (α_ S.eval (Word.whiskerL P (Word.whiskerL Q Ew)).eval (Word.assocInv P Q X').eval)
        (Iso.trans (X := (S.comp ((Word.whiskerL P (Word.whiskerL Q Ew)).comp (Word.assocInv P Q X'))).eval) (Y := (S.comp ((Word.assocInv P Q X).comp (Word.whiskerL (P.tensor Q) Ew))).eval) (Z := ((T.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval)
        (whiskerLeftIso S.eval (xcLS1_tailCore_ν P Q X X' Ew))
        (Iso.trans (X := (S.comp ((Word.assocInv P Q X).comp (Word.whiskerL (P.tensor Q) Ew))).eval) (Y := ((S.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval) (Z := ((T.comp (Word.assocInv P Q X)).comp (Word.whiskerL (P.tensor Q) Ew)).eval)
        ((α_ S.eval (Word.assocInv P Q X).eval (Word.whiskerL (P.tensor Q) Ew).eval).symm)
        (whiskerRightIso (rebr (S.comp (Word.assocInv P Q X)) (tAIn.comp HZ) hΨ₁ ≪≫ wlIso tAIn c ≪≫ rebr (tAIn.comp HPi) (T.comp (Word.assocInv P Q X)) hΨ₂) (Word.whiskerL (P.tensor Q) Ew).eval))) := by
  have hΨ : (rebr (S.comp (Word.assocInv P Q X)) (tAIn.comp HZ) hΨ₁ ≪≫ wlIso tAIn c ≪≫ rebr (tAIn.comp HPi) (T.comp (Word.assocInv P Q X)) hΨ₂) = rebrConj (S.comp (Word.assocInv P Q X)) (T.comp (Word.assocInv P Q X)) (wlIso tAIn c) hΨ₁ hΨ₂ := rfl
  rw [hΨ, xcLS1_tailCore_nu_eq_rebr, rebrConj_wl_pad c tAIn hΨ₁ hΨ₂,
    rebrConj_whiskerRight (ctxIso tAIn c ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew)))) hθ₁ hθ₂ (Word.assocInv P Q X'), rebrConj_ctx_wr c tAIn ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew))) (Word.assocInv P Q X'),
    rebrConj_whiskerRight (ctxIso tAIn c (Word.id ((P.tensor Q).tensor X))) _ _ (Word.whiskerL (P.tensor Q) Ew),
    rebrConj_ctx_wr c tAIn (Word.id ((P.tensor Q).tensor X)) (Word.whiskerL (P.tensor Q) Ew),
    assoc_eq_rebr T (Word.whiskerL P (Word.whiskerL Q Ew)) (Word.assocInv P Q X'), assoc_eq_rebr S (Word.whiskerL P (Word.whiskerL Q Ew)) (Word.assocInv P Q X'), assoc_symm_eq_rebr T (Word.assocInv P Q X) (Word.whiskerL (P.tensor Q) Ew), assoc_symm_eq_rebr S (Word.assocInv P Q X) (Word.whiskerL (P.tensor Q) Ew),
    ← rebr_compL T _ _ (xcLS1_tailCore_hbr P Q X X' Ew) (braids_compL T (xcLS1_tailCore_hbr P Q X X' Ew)),
    ← rebr_compL S _ _ (xcLS1_tailCore_hbr P Q X X' Ew) (braids_compL S (xcLS1_tailCore_hbr P Q X X' Ew)),
    rebr_trans, rebr_trans, rebrConj_trans_rebr, rebr_trans_rebrConj, rebr_trans_rebrConj, rebr_trans_rebrConj,
    rebrConj_ctx' c tAIn ((Word.id ((P.tensor Q).tensor X)).comp (Word.whiskerL (P.tensor Q) Ew)) rfl (xcLS1_tailCore_hq P Q X X' Ew)]

/-- **The core on the evaluated cells**: the same equation for 1-cells `sE tE zE aE aE' wE` and isos `θ ψ ν` of `B` that are the
evaluations of the words and the cells of `xcLS1_tailCore_main` (hypotheses `hs … hν`, all `rfl`/`HEq.rfl` at the Tail's words). Its
conclusion mentions no `Word.eval`, so it unifies syntactically with a statement written in explicit cells (`xcLS1_tail_core`). -/
theorem xcLS1_tailCore_cells (P Q X X' : Obj B) (S T : Word a (P.tensor (Q.tensor X))) (tAIn : Word a m)
    (HZ HPi : Word m ((P.tensor Q).tensor X)) (c : HZ.eval ≅ HPi.eval) (Ew : Word X X')
    (hθ₁ : (S.comp (Word.whiskerL P (Word.whiskerL Q Ew))).braids = (tAIn.comp (HZ.comp ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew))))).braids)
    (hθ₂ : (tAIn.comp (HPi.comp ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew))))).braids = (T.comp (Word.whiskerL P (Word.whiskerL Q Ew))).braids)
    (hΨ₁ : (S.comp (Word.assocInv P Q X)).braids = (tAIn.comp HZ).braids)
    (hΨ₂ : (tAIn.comp HPi).braids = (T.comp (Word.assocInv P Q X)).braids)
    {sE tE : a.eval ⟶ P.eval ⊗ (Q.eval ⊗ X.eval)} {zE : P.eval ⊗ (Q.eval ⊗ X.eval) ⟶ P.eval ⊗ (Q.eval ⊗ X'.eval)}
    {aE : P.eval ⊗ (Q.eval ⊗ X.eval) ⟶ (P.eval ⊗ Q.eval) ⊗ X.eval} {aE' : P.eval ⊗ (Q.eval ⊗ X'.eval) ⟶ (P.eval ⊗ Q.eval) ⊗ X'.eval}
    {wE : (P.eval ⊗ Q.eval) ⊗ X.eval ⟶ (P.eval ⊗ Q.eval) ⊗ X'.eval}
    (θ : sE ≫ zE ≅ tE ≫ zE) (ψ : sE ≫ aE ≅ tE ≫ aE) (ν : zE ≫ aE' ≅ aE ≫ wE)
    (hs : sE = S.eval) (ht : tE = T.eval) (hz : zE = (Word.whiskerL P (Word.whiskerL Q Ew)).eval) (ha : aE = (Word.assocInv P Q X).eval) (ha' : aE' = (Word.assocInv P Q X').eval)
    (hw : wE = (Word.whiskerL (P.tensor Q) Ew).eval)
    (hθ : HEq θ (rebrConj (S.comp (Word.whiskerL P (Word.whiskerL Q Ew))) (T.comp (Word.whiskerL P (Word.whiskerL Q Ew))) (ctxIso tAIn c ((Word.assoc P Q X).comp (Word.whiskerL P (Word.whiskerL Q Ew)))) hθ₁ hθ₂))
    (hψ : HEq ψ (rebr (S.comp (Word.assocInv P Q X)) (tAIn.comp HZ) hΨ₁ ≪≫ wlIso tAIn c ≪≫ rebr (tAIn.comp HPi) (T.comp (Word.assocInv P Q X)) hΨ₂))
    (hν : HEq ν (xcLS1_tailCore_ν P Q X X' Ew)) :
    whiskerRightIso θ aE' ≪≫ α_ tE zE aE' ≪≫ whiskerLeftIso tE ν ≪≫ (α_ tE aE wE).symm =
      α_ sE zE aE' ≪≫ whiskerLeftIso sE ν ≪≫ (α_ sE aE wE).symm ≪≫ whiskerRightIso ψ wE := by
  subst hs ht hz ha ha' hw
  have hθ' := eq_of_heq hθ
  have hψ' := eq_of_heq hψ
  have hν' := eq_of_heq hν
  subst hθ' hψ' hν'
  exact xcLS1_tailCore_main P Q X X' S T tAIn HZ HPi c Ew hθ₁ hθ₂ hΨ₁ hΨ₂

end Core

end

end TwoDualizableData

end Cattrace
