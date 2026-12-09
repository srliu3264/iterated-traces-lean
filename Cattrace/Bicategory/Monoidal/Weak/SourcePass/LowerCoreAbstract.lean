import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The lower route of the source pass at an identity second source — the formal pasting behind `SourcePassLowerCore c`

One formal lemma, proved, no `sorry` (proved by SHEAF G2 hand fa for G4, 2026-12-02):

`Cattrace.sourcePassLowerCore_pasting`,

stated over an ARBITRARY bicategory: one letter per 1-cell and per 2-isomorphism, every fact about the cells a hypothesis. No tensor
product, no unit object, no braiding occurs in it; it imports Mathlib only. Its one use is the proof of `SourcePassLowerCore c`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerCore`), where every hypothesis is closed by a landed fact or a
lemma of that module.

## What it says

`SourcePassLowerCore c` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`; "(L-c)" in the declaration
docstring) compares two 2-isomorphisms between the same two words, for a 1-cell `c : I ⟶ R' ⊗ A`:

* the LOWER ROUTE of the source pass at the second source `c' = 𝟙 I` (`sourcePassLower c (𝟙 I)`,
  `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`), whose six named cells are, in the numbering of that module and
  of the declaration docstring: (ℓ1) `sourcePassSrcSnk R' c'` — the strand `A` passes the second source, under `− ⊗ U_{R'}`;
  (ℓ2) `lunitInvTensor A R'`; (ℓ3) the pseudonaturality cell of the adjoint inverse `L•` of the left unitor at `c ⊙ b_{R',A}`;
  (ℓ4) the pseudonaturality cell of the adjoint inverse `a•` of the associator at `(c', U_A, U_{R'})` with a unit constraint of `⊗`;
  (ℓ5) the merge `unitBlockMerge c' (c ⊙ b_{R',A})`; (ℓ6) `υ_I` transported to the adjoint inverses and a tensorator;
* the lower route of the event-free unit core behind `c` (`sourcePassCoreLower R' A`,
  `Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`: its own (ℓ1), (ℓ2), (ℓ3) at the crossing `b_{R',A}` alone), between the
  two frames of the statement module (an identity letter removed in front; `υ_I` transported and the pseudonaturality cell of `L•`
  at `c` behind).

The lemma is this comparison with the cells as letters. Its left side is the flat chain of the eight cells of the first route —
`S`, `lt`, `Ncb⁻¹`, `an⁻¹`, `tir`, `ubm`, `κ`, `sp` —, its right side the flat chain of the six cells of the second route with its
frames — `il`, `tz`, `lt`, `Nb⁻¹`, `Nc⁻¹`, `κ`.

| letter | cell at `c : I ⟶ R' ⊗ A` |
|---|---|
| `c`, `b` | `c`, `braid R' A` |
| `ra`, `e`, `bb` | `runitInv A ⊗ₘ 𝟙 R'`, the identity letter `(𝟙 A ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 R'`, `braid A I ⊗ₘ 𝟙 R'` |
| `la`, `e'` | `lunitInv A ⊗ₘ 𝟙 R'`, the identity letter `(𝟙 I ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R'` |
| `Lq`, `Lp`, `ai` | `lunitInv (A ⊗ R')`, `lunitInv (R' ⊗ A)`, `assocInv I A R'` |
| `LI`, `RI` | `lunitInv I`, `runitInv I` |
| `Uc`, `Ub`, `Ucb` | `𝟙 I ⊗ₘ c`, `𝟙 I ⊗ₘ braid R' A`, `𝟙 I ⊗ₘ (c ≫ braid R' A)` |
| `e₂`, `e₃` | the identity letters `𝟙 I ⊗ₘ (𝟙 A ⊗ₘ 𝟙 R')`, `𝟙 I ⊗ₘ 𝟙 (A ⊗ R')` |
| `S` | `sourcePassSrcSnk R' (𝟙 I)` |
| `il`, `il'` | `sourcePassIdLetter R' A`; `tensorIdLeft I A (𝟙 R') ≪≫ (tensorFun B).mapId (I ⊗ A, R')` |
| `tz` | `trComp₂₁ (braidUnitInvZeta A) R'` |
| `lt` | `lunitInvTensor A R'` |
| `Ncb`, `Nb`, `Nc` | `DualPair.lunitInvNat` at `c ≫ braid R' A`, at `braid R' A`, at `c` |
| `an`, `tir` | `assocInvNat (𝟙 I) (𝟙 A) (𝟙 R')`, `tensorIdRight (𝟙 I) A R'` |
| `mi` | `(tensorFun B).mapId (I, A ⊗ R')` |
| `ubm` | `unitBlockMerge (𝟙 I) (c ≫ braid R' A)` |
| `κ` | `Swallowtail.lunitInvIsoRunitInv` |
| `sp`, `tlc` | `sourcePassSplit c (𝟙 I)`, `tensorLeftComp I c (braid R' A)` |

## The five hypotheses

* `hS` — the cell (ℓ1) at the identity second source is: the identity letter `e` removed by `il`, the core's (ℓ1) `tz`, the identity
  letter `e'` inserted by `il'⁻¹`;
* `hN` — the pseudonaturality cell at the composite `c ≫ b` is the pasting of the cells at `b` and at `c` with the tensorator `tlc`
  (the composition axiom of a pseudonatural transformation);
* `hsp` — the split of (ℓ6) is the inverse of that tensorator;
* `han` — the pseudonaturality cell (ℓ4) at three identities is the swap of the identity letters `e₂`, `e'` through their unit
  constraints `tir ≪≫ mi`, `il'` (the unit axiom of a pseudonatural transformation);
* `hubm` — the merge (ℓ5) with an identity block removes the identity letter `e₃` by `mi` and a right unitor (the unit axiom of the
  tensorator).

## The proof

By `han` and `hubm` the cells (ℓ4), (ℓ5) remove the letter `e'` by `il'`: the letters `e₂`, `e₃` are created and removed, and
`tir⁻¹ ; tir`, `mi⁻¹ ; mi` cancel. By `hS` the letter `e'` was inserted by `il'⁻¹` in front of (ℓ2), (ℓ3): one interchange, and
`il'⁻¹ ; il'` cancels. By `hN` the cell (ℓ3) is `Nb⁻¹`, `Nc⁻¹` and the tensorator `tlc`; `κ` passes the tensorator by one
interchange, and `tlc ; sp` cancels by `hsp`. In the text: a tail lemma (the first sentence above) and nine steps of coherence,
interchange and cancellation.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

/-- **The formal pasting of (L-c), the proposition `SourcePassLowerCore c`.** The lower route at the identity second source, its six
cells in the numbering of the module docstring — (ℓ1) `S`, (ℓ2) `lt`, (ℓ3) `Ncb⁻¹`, (ℓ4) `an⁻¹`, `tir`, (ℓ5) `ubm`, (ℓ6) `κ`,
`sp` — is the frame `il`, the core's lower route `tz`, `lt`, `Nb⁻¹` behind `c`, and the frame `Nc⁻¹`, `κ`. If
(`hS`) the cell (ℓ1) at the identity is: remove the identity letter `e`, the core's (ℓ1), insert the identity letter `e'`;
(`hN`) the naturality cell at the composite `c ≫ b` is the pasting of those at `b` and at `c` with the tensorator `tlc` (the
composition axiom); (`hsp`) the split of (ℓ6) is the inverse of that tensorator; (`han`) the naturality cell (ℓ4) at identities
is the unit swap of the identity letters `e₂`, `e'` (the unit axiom); (`hubm`) the merge (ℓ5) with an identity block removes the
identity letter `e₃` (the unit axiom of the tensorator).

Proof (the moves). By `han`, `hubm` the cells (ℓ4), (ℓ5) remove `e'` by `il'` (the letters `e₂`, `e₃` are created and removed:
`tir⁻¹ ; tir`, `mi⁻¹ ; mi` cancel). By `hS` the letter `e'` was inserted by `il'⁻¹` in front of (ℓ2), (ℓ3): one interchange, and
`il'⁻¹ ; il'` cancels. By `hN` the cell (ℓ3) is `Nb⁻¹`, `Nc⁻¹` and the tensorator `tlc`; `κ` passes the tensorator (one
interchange), and `tlc ; sp` cancels by `hsp`. -/
theorem sourcePassLowerCore_pasting {C : Type u} [Bicategory.{w, v} C] {oI op oq os ot oII oIp oIq : C}
    {c : oI ⟶ op} {b : op ⟶ oq} {ra : oq ⟶ os} {e : os ⟶ os} {bb : os ⟶ ot} {la : oq ⟶ ot} {e' : ot ⟶ ot}
    {Lq : oq ⟶ oIq} {Lp : op ⟶ oIp} {ai : oIq ⟶ ot} {LI RI : oI ⟶ oII} {Uc : oII ⟶ oIp} {Ub : oIp ⟶ oIq}
    {Ucb : oII ⟶ oIq} {e₂ e₃ : oIq ⟶ oIq}
    (S : (ra ≫ e) ≫ bb ≅ la ≫ e') (il : e ≅ 𝟙 os) (il' : e' ≅ 𝟙 ot) (tz : ra ≫ bb ≅ la) (lt : la ≅ Lq ≫ ai)
    (Ncb : LI ≫ Ucb ≅ (c ≫ b) ≫ Lq) (Nb : Lp ≫ Ub ≅ b ≫ Lq) (Nc : LI ≫ Uc ≅ c ≫ Lp)
    (an : e₂ ≫ ai ≅ ai ≫ e') (tir : e₂ ≅ e₃) (mi : e₃ ≅ 𝟙 oIq) (ubm : Ucb ≫ e₃ ≅ Ucb) (κ : LI ≅ RI)
    (sp : Ucb ≅ Uc ≫ Ub) (tlc : Uc ≫ Ub ≅ Ucb)
    (hS : S.hom = 𝟙 _ ⊗≫ ra ◁ il.hom ▷ bb ⊗≫ tz.hom ⊗≫ la ◁ il'.inv ⊗≫ 𝟙 _)
    (hN : Ncb.inv = (α_ c b Lq).hom ≫ c ◁ Nb.inv ≫ (α_ c Lp Ub).inv ≫ Nc.inv ▷ Ub ≫ (α_ LI Uc Ub).hom ≫ LI ◁ tlc.hom)
    (hsp : sp.hom = tlc.inv)
    (han : an = whiskerRightIso (tir ≪≫ mi) ai ≪≫ λ_ ai ≪≫ (ρ_ ai).symm ≪≫ whiskerLeftIso ai il'.symm)
    (hubm : ubm.hom = Ucb ◁ mi.hom ≫ (ρ_ Ucb).hom) :
    (𝟙 _ ⊗≫ (c ≫ b) ◁ S.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫ (LI ≫ Ucb) ◁ an.inv ⊗≫
        (LI ≫ Ucb) ◁ tir.hom ▷ ai ⊗≫ LI ◁ ubm.hom ▷ ai ⊗≫ κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ :
      c ≫ b ≫ ra ≫ e ≫ bb ⟶ RI ≫ Uc ≫ Ub ≫ ai) =
    𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ c ◁ b ◁ lt.hom ⊗≫ c ◁ Nb.inv ▷ ai ⊗≫
      Nc.inv ▷ (Ub ≫ ai) ⊗≫ κ.hom ▷ (Uc ≫ Ub ≫ ai) ⊗≫ 𝟙 _ := by
  -- the cells (ℓ4), (ℓ5) remove the identity letter `e'`
  have hT : (𝟙 _ ⊗≫ Ucb ◁ an.inv ⊗≫ Ucb ◁ tir.hom ▷ ai ⊗≫ ubm.hom ▷ ai ⊗≫ 𝟙 _ : Ucb ≫ ai ≫ e' ⟶ Ucb ≫ ai) =
      𝟙 _ ⊗≫ (Ucb ≫ ai) ◁ il'.hom ⊗≫ 𝟙 _ := by
    subst han
    rw [hubm]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    calc _ = 𝟙 _ ⊗≫ (Ucb ≫ ai) ◁ il'.hom ⊗≫ Ucb ◁ (mi.inv ≫ (tir.inv ≫ tir.hom) ≫ mi.hom) ▷ ai ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id, Category.id_comp, Iso.inv_hom_id]; bicategory
  calc (𝟙 _ ⊗≫ (c ≫ b) ◁ S.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫ (LI ≫ Ucb) ◁ an.inv ⊗≫
          (LI ≫ Ucb) ◁ tir.hom ▷ ai ⊗≫ LI ◁ ubm.hom ▷ ai ⊗≫ κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ :
        c ≫ b ≫ ra ≫ e ≫ bb ⟶ RI ≫ Uc ≫ Ub ≫ ai)
      = 𝟙 _ ⊗≫ (c ≫ b) ◁ S.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫
          LI ◁ (𝟙 _ ⊗≫ Ucb ◁ an.inv ⊗≫ Ucb ◁ tir.hom ▷ ai ⊗≫ ubm.hom ▷ ai ⊗≫ 𝟙 _ : Ucb ≫ ai ≫ e' ⟶ Ucb ≫ ai) ⊗≫
          κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b) ◁ S.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫
          LI ◁ (𝟙 _ ⊗≫ (Ucb ≫ ai) ◁ il'.hom ⊗≫ 𝟙 _ : Ucb ≫ ai ≫ e' ⟶ Ucb ≫ ai) ⊗≫
          κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by rw [hT]
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ ((c ≫ b) ≫ la) ◁ il'.inv ⊗≫
          ((𝟙 _ ⊗≫ (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫ 𝟙 _ : (c ≫ b) ≫ la ⟶ LI ≫ Ucb ≫ ai) ▷ e' ≫
            (LI ≫ Ucb ≫ ai) ◁ il'.hom) ⊗≫
          κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by rw [hS]; bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ ((c ≫ b) ≫ la) ◁ il'.inv ⊗≫
          (((c ≫ b) ≫ la) ◁ il'.hom ≫
            (𝟙 _ ⊗≫ (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫ 𝟙 _ : (c ≫ b) ≫ la ⟶ LI ≫ Ucb ≫ ai) ▷ 𝟙 ot) ⊗≫
          κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ ((c ≫ b) ≫ la) ◁ (il'.inv ≫ il'.hom) ⊗≫
          (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫ κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ c ◁ b ◁ lt.hom ⊗≫ c ◁ Nb.inv ▷ ai ⊗≫
          Nc.inv ▷ (Ub ≫ ai) ⊗≫ (LI ◁ (tlc.hom ▷ ai) ≫ κ.hom ▷ (Ucb ≫ ai)) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, hN]; bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ c ◁ b ◁ lt.hom ⊗≫ c ◁ Nb.inv ▷ ai ⊗≫
          Nc.inv ▷ (Ub ≫ ai) ⊗≫ (κ.hom ▷ ((Uc ≫ Ub) ≫ ai) ≫ RI ◁ (tlc.hom ▷ ai)) ⊗≫ RI ◁ sp.hom ▷ ai ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ c ◁ b ◁ lt.hom ⊗≫ c ◁ Nb.inv ▷ ai ⊗≫
          Nc.inv ▷ (Ub ≫ ai) ⊗≫ κ.hom ▷ (Uc ≫ Ub ≫ ai) ⊗≫ RI ◁ (tlc.hom ≫ sp.hom) ▷ ai ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ c ◁ b ◁ tz.hom ⊗≫ c ◁ b ◁ lt.hom ⊗≫ c ◁ Nb.inv ▷ ai ⊗≫
          Nc.inv ▷ (Ub ≫ ai) ⊗≫ κ.hom ▷ (Uc ≫ Ub ≫ ai) ⊗≫ 𝟙 _ := by rw [hsp, Iso.hom_inv_id]; bicategory

end Cattrace
