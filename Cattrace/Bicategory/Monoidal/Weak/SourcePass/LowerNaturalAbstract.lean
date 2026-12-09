import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The lower route of the source pass is natural in the second source, abstractly: a pasting of twenty-one cells

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand t1 for G4,
2026-12-02). One letter per 1-cell and per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses, in the forms in
which they are landed or proved in the applying module. The only application is `sourcePassLowerNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerNatural`). There `I` is the unit 0-cell, `U` an identity 1-cell, `b`
the braiding, `a•` the adjoint inverse of the associator, `L•`, `R•` the adjoint inverses of the unitors, `c : I ⟶ R' ⊗ A` and
`c' : I ⟶ Z` the two sources of the source pass, and the letters are (read off the cells that the application passes; the declaration
docstring calls the statement (L-c′), "the lower route, natural in `c'`", and numbers the steps of the route (ℓ1)–(ℓ6): (ℓ1) `S`,
(ℓ2) `lt`, (ℓ3) `Ncb⁻¹`, (ℓ4) `an⁻¹`, `tir`, (ℓ5) `ubm`, (ℓ6) `κ`, `sp`):

| letter | 1-cell |
|---|---|
| `c`, `b` | `c`, `braid R' A` |
| `ra`, `m`, `bz` | `runitInv A ⊗ₘ 𝟙 R'`, `(𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R'`, `braid A Z ⊗ₘ 𝟙 R'` |
| `e`, `bb` | the identity letter `(𝟙 A ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 R'`, `braid A I ⊗ₘ 𝟙 R'` |
| `la`, `e'`, `bx` | `lunitInv A ⊗ₘ 𝟙 R'`, the identity letter `(𝟙 I ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R'`, the box `(c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R'` |
| `Lq`, `ai`, `az` | `lunitInv (A ⊗ R')`, `assocInv I A R'`, `assocInv Z A R'` |
| `LI`, `RI` | `lunitInv I`, `runitInv I` |
| `Ucb`, `Uc`, `Ub` | `𝟙 I ⊗ₘ (c ≫ braid R' A)`, `𝟙 I ⊗ₘ c`, `𝟙 I ⊗ₘ braid R' A` |
| `e₂`, `e₃` | the identity letters `𝟙 I ⊗ₘ (𝟙 A ⊗ₘ 𝟙 R')`, `𝟙 I ⊗ₘ 𝟙 (A ⊗ R')` |
| `k₂`, `k₃`, `kp` | `c' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 R')`, `c' ⊗ₘ 𝟙 (A ⊗ R')`, `c' ⊗ₘ 𝟙 (R' ⊗ A)` |
| `Cch`, `Cc`, `Zb` | `c' ⊗ₘ (c ≫ braid R' A)`, `c' ⊗ₘ c`, `𝟙 Z ⊗ₘ braid R' A` |

| letter | 2-isomorphism |
|---|---|
| `S`, `S₁` | `sourcePassSrcSnk R' c'`, `sourcePassSrcSnk R' (𝟙 I)` — the strand `A` passes the second source; the same at the identity |
| `W`, `W₁` | `whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')`, the square of the braiding at `(U_A, c')` under `− ⊗ U_{R'}`; the same at `c' = 𝟙 I` |
| `il`, `il'` | `sourcePassIdLetter R' A`; `tensorIdLeft I A (𝟙 R') ≪≫ (tensorFun B).mapId (I ⊗ A, R')` — the two identity letters removed |
| `tz` | `trComp₂₁ (braidUnitInvZeta A) R'` — `R•_A ⊙ b_{A,I} ≅ L•_A` under `− ⊗ U_{R'}` |
| `lt` | `lunitInvTensor A R'` |
| `Ncb` | `DualPair.lunitInvNat (c ≫ braid R' A)` — the pseudonaturality of `L•` at `c ⊙ b_{R',A}` |
| `an`, `tir` | `assocInvNat c' (𝟙 A) (𝟙 R')`, `tensorIdRight c' A R'` |
| `an₁`, `tir₁`, `mi` | `assocInvNat (𝟙 I) (𝟙 A) (𝟙 R')`, `tensorIdRight (𝟙 I) A R'`, `(tensorFun B).mapId (I, A ⊗ R')` |
| `ubm`, `ubm₁` | `unitBlockMerge c' (c ≫ braid R' A)`, `unitBlockMerge (𝟙 I) (c ≫ braid R' A)` |
| `κ` | `Swallowtail.lunitInvIsoRunitInv` — `L•_I ≅ R•_I` |
| `sp`, `sp₁` | `sourcePassSplit c c'`, `sourcePassSplit c (𝟙 I)` |
| `ubc`, `bi` | `unitBlockMerge c' c`, `blockInterchange c' (braid R' A)` |

## The statement, `sourcePassLowerNatural_pasting`

An equation of 2-cells `c ≫ b ≫ ra ≫ m ≫ bz ⟶ RI ≫ Cc ≫ Zb ≫ az`. The two FRAMES compare the source words, resp. the target words, of
the route at the second source and at the identity second source (in the application: `sourcePassFrameP₁ c c'`,
`sourcePassFrameQ₁ c c'`).

* Left side, THE ROUTE AT THE SECOND SOURCE: `S`, `lt`, `Ncb⁻¹`, `an⁻¹`, `tir`, `ubm`, `κ`, `sp`, each whiskered into its place.
* Right side: the first frame, `W`, `il⁻¹`; THE ROUTE AT THE IDENTITY — `S₁`, `lt`, `Ncb⁻¹`, `an₁⁻¹`, `tir₁`, `ubm₁`, `κ`, `sp₁` — whiskered
  behind by the box `bx`; the inverse of the second frame, `an⁻¹`, `tir`, `bi`, `ubc`.

Hypotheses:

* (`hS`, `hS₁`) the cell `S` is the square `W` of the first frame behind `ra`, followed by `tz` in front of the box; the same for
  `S₁`, `W₁` and the identity letter `e'`;
* (`hW₁`) the square of the frame at the identity is the unit swap of the identity letters `e`, `e'`:
  `W₁ = (il ▷ bb) ; l ; r⁻¹ ; (bb ◁ il'⁻¹)` with `l`, `r` the unitors of the bicategory (the unit axiom of a pseudonatural transformation);
* (`han`) the cell `an₁` at identities is the unit swap of the identity letters `e₂`, `e'`, the first removed by `tir₁ ≪≫ mi` (the unit
  axiom again);
* (`hubm`) the merge `ubm₁` with an identity block removes the identity letter `e₃`: `ubm₁ = (Ucb ◁ mi) ; r` (the unit axiom of the
  tensorator);
* (`hsp`) the merge followed by the split, `ubm ; sp`, is the split at the identity `sp₁` in front of `k₃`, the interchange `bi` behind
  `Uc`, and the merge `ubc` in front of `Zb` (the composition axiom of the tensorator).

## Proof (the moves)

At the identity the cells `an₁⁻¹`, `tir₁`, `ubm₁` remove `e'` by `il'` (`han`, `hubm`; `tir₁⁻¹ ; tir₁` and `mi⁻¹ ; mi` cancel). By `hS₁` and
`hW₁` the cell `S₁` removes `e` by `il`, is `tz`, and inserts `e'` by `il'⁻¹`: one interchange, `il'⁻¹ ; il'` cancels, and the route at the
identity is `il`, `tz`, `lt`, `Ncb⁻¹`, `κ`, `sp₁`. Behind the first frame `il⁻¹ ; il` cancels. The cells `an⁻¹`, `tir` of the second frame pass
`sp₁` and `κ` (two interchanges), `hsp` turns `sp₁`, `bi`, `ubc` into `ubm`, `sp`, and `κ` passes `ubm` (one interchange): this is the
route at the second source with `S` read by `hS`. The steps alternate the tactic `bicategory` (a re-bracketing to a focused form of
the composite) and one `rw` (a hypothesis, `whisker_exchange`, or the cancellation of a cell against its inverse).

**Source.** No document states it; it is the bookkeeping of the naturality of the lower route in its second source, separated from
the monoidal bicategory so that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

/-- **(L-c′), the lower route is natural in the second source: the formal pasting.** The lower route at the second source `c'` —
its steps (ℓ1) `S`, (ℓ2) `lt`, (ℓ3) `Ncb⁻¹`, (ℓ4) `an⁻¹`, `tir`, (ℓ5) `ubm`, (ℓ6) `κ`, `sp` — is the `P`-frame `W`, `il⁻¹`, the lower route at
the identity second source behind the box `bx`, and
the inverse `Q`-frame `an⁻¹`, `tir`, `bi`, `ubc`. If (`hS`, `hS₁`) the cell (ℓ1) is the naturality square of the frame followed
by `tz` in front of the box, at `c'` and at the identity; (`hW₁`) the square of the frame at the identity is the unit swap of
the identity letters `e`, `e'` (the unit axiom); (`han`) the naturality cell (ℓ4) at identities is the unit swap of the identity
letters `e₂`, `e'` (the unit axiom); (`hubm`) the merge (ℓ5) with an identity block removes the identity letter `e₃` (the unit
axiom of the tensorator); (`hsp`) the merge (ℓ5) followed by the split of (ℓ6) is the split at the identity, the block
interchange and the merge of the `Q`-frame (the composition axiom of the tensorator).

Proof (the moves). At the identity the cells (ℓ4), (ℓ5) remove `e'` by `il'` (`han`, `hubm`); by `hS₁`, `hW₁` the cell (ℓ1) at the
identity removes `e` by `il`, is `tz`, and inserts `e'` by `il'⁻¹`: one interchange, `il'⁻¹ ; il'` cancels, and the route at the
identity is `il`, `tz`, `lt`, `Ncb⁻¹`, `κ`, `sp₁`. Behind the frame `il⁻¹ ; il` cancels. The cells `an⁻¹`, `tir` of the `Q`-frame pass
`sp₁` and `κ` (two interchanges), `hsp` turns `sp₁`, `bi`, `ubc` into `ubm`, `sp`, and `κ` passes `ubm` (one interchange): this is
the route at `c'` with (ℓ1) read by `hS`. -/
theorem sourcePassLowerNatural_pasting {C : Type u} [Bicategory.{w, v} C]
    {oI op oq os os' ot oz oII oIp oIq oZp oZq : C}
    {c : oI ⟶ op} {b : op ⟶ oq} {ra : oq ⟶ os} {m : os ⟶ os'} {bz : os' ⟶ oz} {e : os ⟶ os} {bb : os ⟶ ot}
    {la : oq ⟶ ot} {e' : ot ⟶ ot} {bx : ot ⟶ oz} {Lq : oq ⟶ oIq} {ai : oIq ⟶ ot} {az : oZq ⟶ oz}
    {LI RI : oI ⟶ oII} {Ucb : oII ⟶ oIq} {Uc : oII ⟶ oIp} {Ub : oIp ⟶ oIq} {e₂ e₃ : oIq ⟶ oIq}
    {k₂ k₃ : oIq ⟶ oZq} {kp : oIp ⟶ oZp} {Cch : oII ⟶ oZq} {Cc : oII ⟶ oZp} {Zb : oZp ⟶ oZq}
    (S : (ra ≫ m) ≫ bz ≅ la ≫ bx) (S₁ : (ra ≫ e) ≫ bb ≅ la ≫ e')
    (W : m ≫ bz ≅ bb ≫ bx) (W₁ : e ≫ bb ≅ bb ≫ e')
    (il : e ≅ 𝟙 os) (il' : e' ≅ 𝟙 ot) (tz : ra ≫ bb ≅ la) (lt : la ≅ Lq ≫ ai)
    (Ncb : LI ≫ Ucb ≅ (c ≫ b) ≫ Lq)
    (an : k₂ ≫ az ≅ ai ≫ bx) (tir : k₂ ≅ k₃) (an₁ : e₂ ≫ ai ≅ ai ≫ e') (tir₁ : e₂ ≅ e₃) (mi : e₃ ≅ 𝟙 oIq)
    (ubm : Ucb ≫ k₃ ≅ Cch) (ubm₁ : Ucb ≫ e₃ ≅ Ucb) (κ : LI ≅ RI)
    (sp : Cch ≅ Cc ≫ Zb) (sp₁ : Ucb ≅ Uc ≫ Ub) (ubc : Uc ≫ kp ≅ Cc) (bi : Ub ≫ k₃ ≅ kp ≫ Zb)
    (hS : S.hom = (α_ ra m bz).hom ≫ ra ◁ W.hom ≫ (α_ ra bb bx).inv ≫ tz.hom ▷ bx)
    (hS₁ : S₁.hom = (α_ ra e bb).hom ≫ ra ◁ W₁.hom ≫ (α_ ra bb e').inv ≫ tz.hom ▷ e')
    (hW₁ : W₁ = whiskerRightIso il bb ≪≫ λ_ bb ≪≫ (ρ_ bb).symm ≪≫ whiskerLeftIso bb il'.symm)
    (han : an₁ = whiskerRightIso (tir₁ ≪≫ mi) ai ≪≫ λ_ ai ≪≫ (ρ_ ai).symm ≪≫ whiskerLeftIso ai il'.symm)
    (hubm : ubm₁.hom = Ucb ◁ mi.hom ≫ (ρ_ Ucb).hom)
    (hsp : ubm.hom ≫ sp.hom =
      sp₁.hom ▷ k₃ ≫ (α_ Uc Ub k₃).hom ≫ Uc ◁ bi.hom ≫ (α_ Uc kp Zb).inv ≫ ubc.hom ▷ Zb) :
    (𝟙 _ ⊗≫ (c ≫ b) ◁ S.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫ (LI ≫ Ucb) ◁ an.inv ⊗≫
        (LI ≫ Ucb) ◁ tir.hom ▷ az ⊗≫ LI ◁ ubm.hom ▷ az ⊗≫ κ.hom ▷ (Cch ≫ az) ⊗≫ RI ◁ sp.hom ▷ az ⊗≫ 𝟙 _ :
      c ≫ b ≫ ra ≫ m ≫ bz ⟶ RI ≫ Cc ≫ Zb ≫ az) =
    𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b ≫ ra) ◁ il.inv ▷ (bb ≫ bx) ⊗≫
      (𝟙 _ ⊗≫ (c ≫ b) ◁ S₁.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫ (LI ≫ Ucb) ◁ an₁.inv ⊗≫
          (LI ≫ Ucb) ◁ tir₁.hom ▷ ai ⊗≫ LI ◁ ubm₁.hom ▷ ai ⊗≫ κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ :
        c ≫ b ≫ ra ≫ e ≫ bb ⟶ RI ≫ Uc ≫ Ub ≫ ai) ▷ bx ⊗≫
      (RI ≫ Uc ≫ Ub) ◁ an.inv ⊗≫ (RI ≫ Uc ≫ Ub) ◁ tir.hom ▷ az ⊗≫ (RI ≫ Uc) ◁ bi.hom ▷ az ⊗≫
      RI ◁ ubc.hom ▷ (Zb ≫ az) ⊗≫ 𝟙 _ := by
  -- at the identity the cells (ℓ4), (ℓ5) remove the identity letter `e'`
  have hT : (𝟙 _ ⊗≫ Ucb ◁ an₁.inv ⊗≫ Ucb ◁ tir₁.hom ▷ ai ⊗≫ ubm₁.hom ▷ ai ⊗≫ 𝟙 _ : Ucb ≫ ai ≫ e' ⟶ Ucb ≫ ai) =
      𝟙 _ ⊗≫ (Ucb ≫ ai) ◁ il'.hom ⊗≫ 𝟙 _ := by
    subst han
    rw [hubm]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    calc _ = 𝟙 _ ⊗≫ (Ucb ≫ ai) ◁ il'.hom ⊗≫ Ucb ◁ (mi.inv ≫ (tir₁.inv ≫ tir₁.hom) ≫ mi.hom) ▷ ai ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [Iso.inv_hom_id, Category.id_comp, Iso.inv_hom_id]; bicategory
  -- at the identity the cell (ℓ1) removes `e`, is `tz`, and inserts `e'`
  have hS₁' : S₁.hom = 𝟙 _ ⊗≫ ra ◁ il.hom ▷ bb ⊗≫ tz.hom ⊗≫ la ◁ il'.inv ⊗≫ 𝟙 _ := by
    rw [hS₁, hW₁]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ ra ◁ il.hom ▷ bb ⊗≫ ((ra ≫ bb) ◁ il'.inv ≫ tz.hom ▷ e') ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ra ◁ il.hom ▷ bb ⊗≫ (tz.hom ▷ 𝟙 ot ≫ la ◁ il'.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by bicategory
  -- the route at the identity without identity letters
  have hL₁ : (𝟙 _ ⊗≫ (c ≫ b) ◁ S₁.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫ (LI ≫ Ucb) ◁ an₁.inv ⊗≫
        (LI ≫ Ucb) ◁ tir₁.hom ▷ ai ⊗≫ LI ◁ ubm₁.hom ▷ ai ⊗≫ κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ :
      c ≫ b ≫ ra ≫ e ≫ bb ⟶ RI ≫ Uc ≫ Ub ≫ ai) =
      𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ (c ≫ b) ◁ tz.hom ⊗≫ (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫
        κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (c ≫ b) ◁ S₁.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫
            LI ◁ (𝟙 _ ⊗≫ Ucb ◁ an₁.inv ⊗≫ Ucb ◁ tir₁.hom ▷ ai ⊗≫ ubm₁.hom ▷ ai ⊗≫ 𝟙 _ : Ucb ≫ ai ≫ e' ⟶ Ucb ≫ ai) ⊗≫
            κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (c ≫ b) ◁ S₁.hom ⊗≫ (c ≫ b) ◁ lt.hom ▷ e' ⊗≫ Ncb.inv ▷ (ai ≫ e') ⊗≫
            LI ◁ (𝟙 _ ⊗≫ (Ucb ≫ ai) ◁ il'.hom ⊗≫ 𝟙 _ : Ucb ≫ ai ≫ e' ⟶ Ucb ≫ ai) ⊗≫
            κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ := by rw [hT]
      _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ (c ≫ b) ◁ tz.hom ⊗≫ ((c ≫ b) ≫ la) ◁ il'.inv ⊗≫
            ((𝟙 _ ⊗≫ (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫ 𝟙 _ : (c ≫ b) ≫ la ⟶ LI ≫ Ucb ≫ ai) ▷ e' ≫
              (LI ≫ Ucb ≫ ai) ◁ il'.hom) ⊗≫
            κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ := by rw [hS₁']; bicategory
      _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ (c ≫ b) ◁ tz.hom ⊗≫ ((c ≫ b) ≫ la) ◁ il'.inv ⊗≫
            (((c ≫ b) ≫ la) ◁ il'.hom ≫
              (𝟙 _ ⊗≫ (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫ 𝟙 _ : (c ≫ b) ≫ la ⟶ LI ≫ Ucb ≫ ai) ▷ 𝟙 ot) ⊗≫
            κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ il.hom ▷ bb ⊗≫ (c ≫ b) ◁ tz.hom ⊗≫ ((c ≫ b) ≫ la) ◁ (il'.inv ≫ il'.hom) ⊗≫
            (c ≫ b) ◁ lt.hom ⊗≫ Ncb.inv ▷ ai ⊗≫ κ.hom ▷ (Ucb ≫ ai) ⊗≫ RI ◁ sp₁.hom ▷ ai ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  rw [hL₁, hS]
  symm
  calc _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b ≫ ra) ◁ (il.inv ≫ il.hom) ▷ (bb ≫ bx) ⊗≫ (c ≫ b) ◁ tz.hom ▷ bx ⊗≫
          (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫ κ.hom ▷ (Ucb ≫ ai ≫ bx) ⊗≫
          RI ◁ (sp₁.hom ▷ (ai ≫ bx) ≫ (Uc ≫ Ub) ◁ (an.inv ≫ tir.hom ▷ az)) ⊗≫
          (RI ≫ Uc) ◁ bi.hom ▷ az ⊗≫ RI ◁ ubc.hom ▷ (Zb ≫ az) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b ≫ ra) ◁ (il.inv ≫ il.hom) ▷ (bb ≫ bx) ⊗≫ (c ≫ b) ◁ tz.hom ▷ bx ⊗≫
          (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫ κ.hom ▷ (Ucb ≫ ai ≫ bx) ⊗≫
          RI ◁ (Ucb ◁ (an.inv ≫ tir.hom ▷ az) ≫ sp₁.hom ▷ (k₃ ≫ az)) ⊗≫
          (RI ≫ Uc) ◁ bi.hom ▷ az ⊗≫ RI ◁ ubc.hom ▷ (Zb ≫ az) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b) ◁ tz.hom ▷ bx ⊗≫
          (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫
          (κ.hom ▷ (Ucb ≫ ai ≫ bx) ≫ RI ◁ (Ucb ◁ (an.inv ≫ tir.hom ▷ az))) ⊗≫
          RI ◁ (sp₁.hom ▷ k₃ ≫ (α_ Uc Ub k₃).hom ≫ Uc ◁ bi.hom ≫ (α_ Uc kp Zb).inv ≫ ubc.hom ▷ Zb) ▷ az ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b) ◁ tz.hom ▷ bx ⊗≫
          (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫
          (LI ◁ (Ucb ◁ (an.inv ≫ tir.hom ▷ az)) ≫ κ.hom ▷ (Ucb ≫ k₃ ≫ az)) ⊗≫
          RI ◁ (ubm.hom ≫ sp.hom) ▷ az ⊗≫ 𝟙 _ := by rw [← whisker_exchange, ← hsp]
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b) ◁ tz.hom ▷ bx ⊗≫
          (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫ (LI ≫ Ucb) ◁ an.inv ⊗≫ (LI ≫ Ucb) ◁ tir.hom ▷ az ⊗≫
          (κ.hom ▷ (Ucb ≫ k₃) ≫ RI ◁ ubm.hom) ▷ az ⊗≫ RI ◁ sp.hom ▷ az ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ b ≫ ra) ◁ W.hom ⊗≫ (c ≫ b) ◁ tz.hom ▷ bx ⊗≫
          (c ≫ b) ◁ lt.hom ▷ bx ⊗≫ Ncb.inv ▷ (ai ≫ bx) ⊗≫ (LI ≫ Ucb) ◁ an.inv ⊗≫ (LI ≫ Ucb) ◁ tir.hom ▷ az ⊗≫
          (LI ◁ ubm.hom ≫ κ.hom ▷ Cch) ▷ az ⊗≫ RI ◁ sp.hom ▷ az ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

end Cattrace
