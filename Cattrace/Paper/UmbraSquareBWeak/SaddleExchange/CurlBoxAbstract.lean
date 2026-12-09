import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SqInv

/-!
# The event-free statement (CURL-BOX) of the corner (CURL) of the saddle exchange, abstractly

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; no monoidal structure (proved by SHEAF G4 hand SXC, 2026-12-02; the
calc lines are generated, by the script `lean/.sandbox/G4/saddle_SX/tools/gen_curlbox.py`). (CURL-BOX) is the proposition
`SXCurlBox d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`: `Ω = a ◁ (θ⁻¹ ▷ a•)` for the cells `sxOmega`,
`sxTheta`. Its proof is cut here into lemmas on letters; the facts of the symmetric monoidal bicategory enter as eight hypotheses.
The application is `sxCurlBox` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBox`), which passes the cells and
discharges the hypotheses. The declarations stand in the namespace `Cattrace.SXCurlBoxAbstract`.

## The letters

1-cells between four objects `o₁`, …, `o₄` (in the application `X ⊗ A`, `W = A ⊗ X`, `X′ ⊗ A`, `A ⊗ X′`, with `X = A* ⊗ A`, `X′ = A ⊗ A*`):
`a`, `ai` (the associator and its adjoint inverse), `p`, `p'`, `q'`, `c`, `bb` (braidings: `b ⊗ U`, `b′ ⊗ U`, `U ⊗ b′`, `b_{A,X′}`, `b_{X,A}`),
the tensor composites `uK`, `kU`; the box `M` on its two places `mW`, `xM`; the box `P` on its six places `p₄`, `pT`, `p₃`, `pP`, `pW`,
`xP`. Nineteen 2-isomorphisms between their composites: the unit and counit `ηa`, `εa` of `a`; the tensorators `τL`, `τR`; `νp`
(the pair `p ⊙ p'` removed) and `Θ : bb ⊙ ai ≅ p' ⊙ a ⊙ q' ⊙ c`; and squares that carry a box through a letter (`wP`, `zPL`, `zMR`, `nbP`,
`ncP`, `zP`, `zMi`, `iPb`, `iP`, `zPi`) or past the other box or a composite (`iMP`, `iXP`, `iKP`). The statement repeats the chain
texts of `sxOmega` and of `sxTheta` in these letters.

## The hypotheses (each the shape of a proved fact; the application names it)

* `h16` — the associator is compatible with the interchange of the box `M` on the first strand and the box `P` on the last
  (`k16Gen_isModif_first`): it turns the crossing `iMP` of the two boxes into the crossing `iXP`;
* `hcomp` — the interchange at the composite block `kU` (`blockInterchange_comp_hom`): it opens `iKP` into `τR⁻¹ ; iXP ; iPb ; τR`;
* `hΘP` — `Θ` is a modification in the box `P` on its third strand (`sxThetaNatBox`);
* `hν` — `νp` is a modification in the box `P` (`sxSyllepsisRightBox`);
* `hεM`, `hεP` — the counit of `a` in the box `M`, in the box `P` (`sxAssocCounitBox`);
* `zig1`, `zig2` — the two triangle identities of `a ⊣ ai`.

## The theorems

* `curlbox_lhs`: the left side (the text of `sxOmega`) in a normal word — `h16`, `hcomp`, the cancellation of `iXP⁻¹` against `iXP`,
  then the box `P` carried round `Θ⁻¹` by `hΘP` and `hν`.
* `curlbox_rhs`: the right side (`a ◁ (θ⁻¹ ▷ ai)`, the text of `sxTheta` inverted) in the same normal word — `hεM` with `zig1` in
  front, `hεP` with `zig2` behind, and interchanges.
* `curlbox_main`: `Ω = a ◁ (θ⁻¹ ▷ ai)`, from the two.

Where a hypothesis is needed with its two cells inverted, `ComponentModificationConj.sq_inv`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SqInv`) turns it round.

Each calc step is the coherence of the bicategory (the tactic `bicategory`), an interchange (`whisker_exchange`), the cancellation
or insertion of a cell against its inverse, or one hypothesis.

**The class.** The three theorems bind a bicategory, nothing else.

**Source.** No document states them; they are the bookkeeping of the proof of (CURL-BOX), a proposition of the proof of the saddle
exchange (SX) — the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`) —, separated from the monoidal bicategory so that each step elaborates on
letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SXCurlBoxAbstract


/-- **The left side** (the text of `sxOmega`) in the normal word. The crossing of the two boxes in `W` (`iMP`) is carried through `a`
by `h16`, the interchange at the composite `kU` is opened by `hcomp`, the two crossings `iXP⁻¹`, `iXP` cancel; then `P` is carried
round `Θ⁻¹` by `hΘP` and `hν`. -/
theorem curlbox_lhs
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ : C}
    {a : o₃ ⟶ o₂} {ai : o₂ ⟶ o₃} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {c : o₄ ⟶ o₃} {bb : o₁ ⟶ o₂}
    {uK : o₂ ⟶ o₄} {kU : o₃ ⟶ o₁} {mW : o₂ ⟶ o₂} {xM : o₃ ⟶ o₃} {p₄ : o₄ ⟶ o₄} {pT : o₂ ⟶ o₂} {p₃ : o₃ ⟶ o₃}
    {pP : o₁ ⟶ o₁} {pW : o₂ ⟶ o₂} {xP : o₃ ⟶ o₃}
    (ηa : 𝟙 o₃ ≅ a ≫ ai) (τL : q' ≫ p₄ ≅ uK) (wP : pT ≫ q' ≅ q' ≫ p₄) (iMP : pT ≫ mW ≅ mW ≫ pT)
    (zPL : p₃ ≫ a ≅ a ≫ pT) (zMR : xM ≫ a ≅ a ≫ mW) (νp : p ≫ p' ≅ 𝟙 o₃) (Θ : bb ≫ ai ≅ p' ≫ a ≫ q' ≫ c)
    (τR : xM ≫ p ≅ kU) (iKP : p₃ ≫ kU ≅ kU ≫ pP) (nbP : pP ≫ bb ≅ bb ≫ pW) (ncP : p₄ ≫ c ≅ c ≫ xP)
    (iXP : p₃ ≫ xM ≅ xM ≫ p₃) (iPb : p₃ ≫ p ≅ p ≫ pP) (iP : pP ≫ p' ≅ p' ≫ p₃) (zPi : pW ≫ ai ≅ ai ≫ xP)
    (h16 : xM ◁ zPL.inv ≫ ((α_ xM p₃ a).inv ≫ iXP.inv ▷ a ≫ (α_ p₃ xM a).hom ≫ p₃ ◁ zMR.hom ≫ (α_ p₃ a mW).inv) = ((α_ xM a pT).inv ≫ zMR.hom ▷ pT ≫ (α_ a mW pT).hom ≫ a ◁ iMP.inv ≫ (α_ a pT mW).inv) ≫ zPL.inv ▷ mW)
    (hcomp : iKP.hom = p₃ ◁ τR.inv ≫ (α_ p₃ xM p).inv ≫ iXP.hom ▷ p ≫ (α_ xM p₃ p).hom ≫ xM ◁ iPb.hom ≫ (α_ xM p pP).inv ≫ τR.hom ▷ pP)
    (hν : p₃ ◁ νp.hom ≫ (ρ_ p₃).hom ≫ (λ_ p₃).inv = ((α_ p₃ p p').inv ≫ iPb.hom ▷ p' ≫ (α_ p pP p').hom ≫ p ◁ iP.hom ≫ (α_ p p' p₃).inv) ≫ νp.hom ▷ p₃)
    (hΘP : pP ◁ Θ.hom ≫ ((α_ pP p' (a ≫ q' ≫ c)).inv ≫ iP.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' p₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ p₃ a (q' ≫ c)).inv ≫ zPL.hom ▷ (q' ≫ c) ≫ (α_ a pT (q' ≫ c)).hom ≫ a ◁ ((α_ pT q' c).inv ≫ wP.hom ▷ c ≫ (α_ q' p₄ c).hom ≫ q' ◁ ncP.hom ≫ (α_ q' c xP).inv) ≫ (α_ a (q' ≫ c) xP).inv) ≫ (α_ p' (a ≫ q' ≫ c) xP).inv) = ((α_ pP bb ai).inv ≫ nbP.hom ▷ ai ≫ (α_ bb pW ai).hom ≫ bb ◁ zPi.hom ≫ (α_ bb ai xP).inv) ≫ Θ.hom ▷ xP) :
    (Iso.refl (a ≫ ((mW ≫ (uK ≫ (c ≫ a))) ≫ ai)) ≪⊗≫
        whiskerLeftIso (a ≫ mW ≫ uK ≫ c) ηa.symm ≪⊗≫
        whiskerLeftIso (a ≫ mW) (whiskerRightIso τL.symm c) ≪⊗≫
        whiskerLeftIso (a ≫ mW) (whiskerRightIso wP.symm c) ≪⊗≫
        whiskerLeftIso a (whiskerRightIso iMP.symm (q' ≫ c)) ≪⊗≫
        whiskerRightIso zPL.symm (mW ≫ q' ≫ c) ≪⊗≫
        whiskerLeftIso p₃ (whiskerRightIso zMR.symm (q' ≫ c)) ≪⊗≫
        whiskerLeftIso (p₃ ≫ xM) (whiskerRightIso νp.symm (a ≫ q' ≫ c)) ≪⊗≫
        whiskerLeftIso (p₃ ≫ xM ≫ p) Θ.symm ≪⊗≫
        whiskerLeftIso p₃ (whiskerRightIso τR (bb ≫ ai)) ≪⊗≫
        whiskerRightIso iKP (bb ≫ ai) ≪⊗≫
        whiskerLeftIso kU (whiskerRightIso nbP ai) ≪⊗≫
        whiskerRightIso ηa (kU ≫ bb ≫ pW ≫ ai) ≪⊗≫
        Iso.refl (a ≫ ((ai ≫ (kU ≫ (bb ≫ pW))) ≫ ai))).hom =
      𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ zMR.inv ▷ (q' ≫ p₄ ≫ c) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ p₄ ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by
  have hΘP' : ((α_ pP p' (a ≫ q' ≫ c)).inv ≫ iP.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' p₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ p₃ a (q' ≫ c)).inv ≫ zPL.hom ▷ (q' ≫ c) ≫ (α_ a pT (q' ≫ c)).hom ≫ a ◁ ((α_ pT q' c).inv ≫ wP.hom ▷ c ≫ (α_ q' p₄ c).hom ≫ q' ◁ ncP.hom ≫ (α_ q' c xP).inv) ≫ (α_ a (q' ≫ c) xP).inv) ≫ (α_ p' (a ≫ q' ≫ c) xP).inv) ≫ Θ.inv ▷ xP = pP ◁ Θ.inv ≫ ((α_ pP bb ai).inv ≫ nbP.hom ▷ ai ≫ (α_ bb pW ai).hom ≫ bb ◁ zPi.hom ≫ (α_ bb ai xP).inv) :=
    ComponentModificationConj.sq_inv (whiskerLeftIso pP Θ) (whiskerRightIso Θ xP) hΘP
  have hν' : p₃ ◁ νp.inv ≫ ((α_ p₃ p p').inv ≫ iPb.hom ▷ p' ≫ (α_ p pP p').hom ≫ p ◁ iP.hom ≫ (α_ p p' p₃).inv) = ((ρ_ p₃).hom ≫ (λ_ p₃).inv) ≫ νp.inv ▷ p₃ :=
    (ComponentModificationConj.sq_inv (whiskerLeftIso p₃ νp) (whiskerRightIso νp p₃) hν).symm
  calc _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ (a) ◁ (iMP.inv ▷ (q' ≫ c)) ⊗≫ zPL.inv ▷ (mW ≫ q' ≫ c) ⊗≫ (p₃) ◁ (zMR.inv ▷ (q' ≫ c)) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ (τR.hom ▷ (bb ≫ ai)) ⊗≫ iKP.hom ▷ (bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
        bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ (zMR.inv ≫ zMR.hom) ▷ (pT ≫ q' ≫ c) ⊗≫ (a) ◁ (iMP.inv ▷ (q' ≫ c)) ⊗≫ zPL.inv ▷ (mW ≫ q' ≫ c) ⊗≫ (p₃) ◁ (zMR.inv ▷ (q' ≫ c)) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ (τR.hom ▷ (bb ≫ ai)) ⊗≫ iKP.hom ▷ (bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (((α_ xM a pT).inv ≫ zMR.hom ▷ pT ≫ (α_ a mW pT).hom ≫ a ◁ iMP.inv ≫ (α_ a pT mW).inv) ≫ zPL.inv ▷ mW) ▷ (q' ≫ c) ⊗≫ (p₃) ◁ (zMR.inv ▷ (q' ≫ c)) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ (τR.hom ▷ (bb ≫ ai)) ⊗≫ iKP.hom ▷ (bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM ◁ zPL.inv ≫ ((α_ xM p₃ a).inv ≫ iXP.inv ▷ a ≫ (α_ p₃ xM a).hom ≫ p₃ ◁ zMR.hom ≫ (α_ p₃ a mW).inv)) ▷ (q' ≫ c) ⊗≫ (p₃) ◁ (zMR.inv ▷ (q' ≫ c)) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ (τR.hom ▷ (bb ≫ ai)) ⊗≫ iKP.hom ▷ (bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [← h16]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ iXP.inv ▷ (a ≫ q' ≫ c) ⊗≫ (p₃) ◁ ((zMR.hom ≫ zMR.inv) ▷ (q' ≫ c)) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ (τR.hom ▷ (bb ≫ ai)) ⊗≫ iKP.hom ▷ (bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ iXP.inv ▷ (a ≫ q' ≫ c) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ (τR.hom ▷ (bb ≫ ai)) ⊗≫ (p₃ ◁ τR.inv ≫ (α_ p₃ xM p).inv ≫ iXP.hom ▷ p ≫ (α_ xM p₃ p).hom ≫ xM ◁ iPb.hom ≫ (α_ xM p pP).inv ≫ τR.hom ▷ pP) ▷ (bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id, hcomp]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ iXP.inv ▷ (a ≫ q' ≫ c) ⊗≫ (p₃ ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (p₃ ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ (p₃) ◁ ((τR.hom ≫ τR.inv) ▷ (bb ≫ ai)) ⊗≫ iXP.hom ▷ (p ≫ bb ≫ ai) ⊗≫ (xM) ◁ (iPb.hom ▷ (bb ≫ ai)) ⊗≫ τR.hom ▷ (pP ≫ bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (iXP.inv ▷ (a ≫ q' ≫ c) ≫ (p₃ ≫ xM) ◁ (𝟙 (a ≫ q' ≫ c) ⊗≫ νp.inv ▷ (a ≫ q' ≫ c) ⊗≫ (p) ◁ (Θ.inv) ⊗≫ 𝟙 (p ≫ bb ≫ ai))) ⊗≫ iXP.hom ▷ (p ≫ bb ≫ ai) ⊗≫ (xM) ◁ (iPb.hom ▷ (bb ≫ ai)) ⊗≫ τR.hom ▷ (pP ≫ bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ ((xM ≫ p₃) ◁ (𝟙 (a ≫ q' ≫ c) ⊗≫ νp.inv ▷ (a ≫ q' ≫ c) ⊗≫ (p) ◁ (Θ.inv) ⊗≫ 𝟙 (p ≫ bb ≫ ai)) ≫ iXP.inv ▷ (p ≫ bb ≫ ai)) ⊗≫ iXP.hom ▷ (p ≫ bb ≫ ai) ⊗≫ (xM) ◁ (iPb.hom ▷ (bb ≫ ai)) ⊗≫ τR.hom ▷ (pP ≫ bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM ≫ p₃ ≫ p) ◁ (Θ.inv) ⊗≫ (iXP.inv ≫ iXP.hom) ▷ (p ≫ bb ≫ ai) ⊗≫ (xM) ◁ (iPb.hom ▷ (bb ≫ ai)) ⊗≫ τR.hom ▷ (pP ≫ bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ (((p₃ ≫ p) ◁ Θ.inv ≫ iPb.hom ▷ (bb ≫ ai))) ⊗≫ τR.hom ▷ (pP ≫ bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ ((iPb.hom ▷ (p' ≫ a ≫ q' ≫ c) ≫ (p ≫ pP) ◁ Θ.inv)) ⊗≫ τR.hom ▷ (pP ≫ bb ≫ ai) ⊗≫ (kU) ◁ (nbP.hom ▷ (ai)) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ (iPb.hom ▷ (p' ≫ a ≫ q' ≫ c)) ⊗≫ (xM ≫ p ≫ pP) ◁ (Θ.inv) ⊗≫ (τR.hom ▷ (pP ≫ bb) ≫ (kU) ◁ nbP.hom) ▷ (ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ (iPb.hom ▷ (p' ≫ a ≫ q' ≫ c)) ⊗≫ (xM ≫ p ≫ pP) ◁ (Θ.inv) ⊗≫ ((xM ≫ p) ◁ nbP.hom ≫ τR.hom ▷ (bb ≫ pW)) ▷ (ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ (iPb.hom ▷ (p' ≫ a ≫ q' ≫ c)) ⊗≫ (xM ≫ p ≫ pP) ◁ (Θ.inv) ⊗≫ (xM ≫ p) ◁ (nbP.hom ▷ (ai)) ⊗≫ (xM ≫ p ≫ bb) ◁ ((zPi.hom ≫ zPi.inv)) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ (iPb.hom ▷ (p' ≫ a ≫ q' ≫ c)) ⊗≫ (xM ≫ p) ◁ ((pP ◁ Θ.inv ≫ ((α_ pP bb ai).inv ≫ nbP.hom ▷ ai ≫ (α_ bb pW ai).hom ≫ bb ◁ zPi.hom ≫ (α_ bb ai xP).inv))) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM ≫ p₃) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (xM) ◁ (iPb.hom ▷ (p' ≫ a ≫ q' ≫ c)) ⊗≫ (xM ≫ p) ◁ ((((α_ pP p' (a ≫ q' ≫ c)).inv ≫ iP.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' p₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ p₃ a (q' ≫ c)).inv ≫ zPL.hom ▷ (q' ≫ c) ≫ (α_ a pT (q' ≫ c)).hom ≫ a ◁ ((α_ pT q' c).inv ≫ wP.hom ▷ c ≫ (α_ q' p₄ c).hom ≫ q' ◁ ncP.hom ≫ (α_ q' c xP).inv) ≫ (α_ a (q' ≫ c) xP).inv) ≫ (α_ p' (a ≫ q' ≫ c) xP).inv) ≫ Θ.inv ▷ xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [← hΘP']
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM) ◁ ((p₃ ◁ νp.inv ≫ ((α_ p₃ p p').inv ≫ iPb.hom ▷ p' ≫ (α_ p pP p').hom ≫ p ◁ iP.hom ≫ (α_ p p' p₃).inv)) ▷ (a ≫ q' ≫ c)) ⊗≫ (xM ≫ p ≫ p') ◁ (zPL.hom ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (zPL.inv ▷ (q' ≫ c)) ⊗≫ (xM) ◁ ((((ρ_ p₃).hom ≫ (λ_ p₃).inv) ≫ νp.inv ▷ p₃) ▷ (a ≫ q' ≫ c)) ⊗≫ (xM ≫ p ≫ p') ◁ (zPL.hom ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [hν']
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (((𝟙 o₃) ◁ zPL.inv ≫ νp.inv ▷ (p₃ ≫ a)) ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p') ◁ (zPL.hom ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ ((νp.inv ▷ (a ≫ pT) ≫ (p ≫ p') ◁ zPL.inv) ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p') ◁ (zPL.hom ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW) ◁ (wP.inv ▷ (c)) ⊗≫ zMR.inv ▷ (pT ≫ q' ≫ c) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ pT ≫ q' ≫ c)) ⊗≫ (xM ≫ p ≫ p') ◁ ((zPL.inv ≫ zPL.hom) ▷ (q' ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ ((a ≫ mW) ◁ wP.inv ≫ (𝟙 (a ≫ mW) ⊗≫ zMR.inv ⊗≫ (xM) ◁ (νp.inv ▷ (a)) ⊗≫ 𝟙 (xM ≫ p ≫ p' ≫ a)) ▷ (pT ≫ q')) ▷ (c) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ ((𝟙 (a ≫ mW) ⊗≫ zMR.inv ⊗≫ (xM) ◁ (νp.inv ▷ (a)) ⊗≫ 𝟙 (xM ≫ p ≫ p' ≫ a)) ▷ (q' ≫ p₄) ≫ (xM ≫ p ≫ p' ≫ a) ◁ wP.inv) ▷ (c) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ (wP.hom ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ zMR.inv ▷ (q' ≫ p₄ ≫ c) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ p₄ ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a) ◁ ((wP.inv ≫ wP.hom) ▷ (c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ zMR.inv ▷ (q' ≫ p₄ ≫ c) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ p₄ ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory

/-- **The right side** (`a ◁ θ⁻¹ ▷ ai`, the text of `sxTheta` inverted) in the normal word. Front: `hεM` and the zigzag `zig1`
turn "`εa⁻¹` behind `mW`, `M` through `ai`" into "`M` back through `a`, `ηa` in front"; back: `hεP` and the zigzag `zig2` turn "`P`
through the last `a`, `εa`" into "`ηa⁻¹`, `P` back through `ai`"; then three interchanges. -/
theorem curlbox_rhs
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ : C}
    {a : o₃ ⟶ o₂} {ai : o₂ ⟶ o₃} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {c : o₄ ⟶ o₃} {bb : o₁ ⟶ o₂}
    {uK : o₂ ⟶ o₄} {kU : o₃ ⟶ o₁} {mW : o₂ ⟶ o₂} {xM : o₃ ⟶ o₃} {p₄ : o₄ ⟶ o₄} {pW : o₂ ⟶ o₂} {xP : o₃ ⟶ o₃}
    (ηa : 𝟙 o₃ ≅ a ≫ ai) (εa : ai ≫ a ≅ 𝟙 o₂) (τL : q' ≫ p₄ ≅ uK) (zMR : xM ≫ a ≅ a ≫ mW)
    (νp : p ≫ p' ≅ 𝟙 o₃) (Θ : bb ≫ ai ≅ p' ≫ a ≫ q' ≫ c) (τR : xM ≫ p ≅ kU) (ncP : p₄ ≫ c ≅ c ≫ xP)
    (zP : xP ≫ a ≅ a ≫ pW) (zMi : mW ≫ ai ≅ ai ≫ xM) (zPi : pW ≫ ai ≅ ai ≫ xP)
    (hεM : mW ◁ εa.hom ≫ (ρ_ mW).hom ≫ (λ_ mW).inv = ((α_ mW ai a).inv ≫ zMi.hom ▷ a ≫ (α_ ai xM a).hom ≫ ai ◁ zMR.hom ≫ (α_ ai a mW).inv) ≫ εa.hom ▷ mW)
    (hεP : pW ◁ εa.hom ≫ (ρ_ pW).hom ≫ (λ_ pW).inv = ((α_ pW ai a).inv ≫ zPi.hom ▷ a ≫ (α_ ai xP a).hom ≫ ai ◁ zP.hom ≫ (α_ ai a pW).inv) ≫ εa.hom ▷ pW)
    (zig1 : ηa.hom ▷ a ≫ (α_ a ai a).hom ≫ a ◁ εa.hom = (λ_ a).hom ≫ (ρ_ a).inv)
    (zig2 : ai ◁ ηa.hom ≫ (α_ ai a ai).inv ≫ εa.hom ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv) :
    a ◁ ((Iso.refl (ai ≫ (kU ≫ (bb ≫ pW))) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso τR.symm (bb ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p ≫ bb) (whiskerRightIso εa.symm pW) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso Θ (a ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerRightIso zMi.symm (a ≫ q' ≫ c ≫ a ≫ pW) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso εa (q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerLeftIso (mW ≫ q' ≫ c) zP.symm ≪⊗≫
        whiskerLeftIso (mW ≫ q') (whiskerRightIso ncP.symm a) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso τL (c ≫ a)) ≪⊗≫
        Iso.refl (mW ≫ (uK ≫ (c ≫ a)))).inv ▷ ai) =
      𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ zMR.inv ▷ (q' ≫ p₄ ≫ c) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ p₄ ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by
  have hεM' : mW ◁ εa.inv ≫ ((α_ mW ai a).inv ≫ zMi.hom ▷ a ≫ (α_ ai xM a).hom ≫ ai ◁ zMR.hom ≫ (α_ ai a mW).inv) = ((ρ_ mW).hom ≫ (λ_ mW).inv) ≫ εa.inv ▷ mW :=
    (ComponentModificationConj.sq_inv (whiskerLeftIso mW εa) (whiskerRightIso εa mW) hεM).symm
  have zig1' : a ◁ εa.inv = ((ρ_ a).hom ≫ (λ_ a).inv) ≫ ηa.hom ▷ a ≫ (α_ a ai a).hom := by
    rw [← cancel_mono (a ◁ εa.hom), whiskerLeft_inv_hom]
    simp only [Category.assoc]
    rw [zig1, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have zig2' : εa.hom ▷ ai = (α_ ai a ai).hom ≫ ai ◁ ηa.inv ≫ (ρ_ ai).hom ≫ (λ_ ai).inv := by
    rw [← zig2, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (a ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_inv, BicategoricalCoherence.iso]
        bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (a ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ ((zMR.hom ≫ zMR.inv) ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (a) ◁ ((mW ◁ εa.inv ≫ ((α_ mW ai a).inv ≫ zMi.hom ▷ a ≫ (α_ ai xM a).hom ≫ ai ◁ zMR.hom ≫ (α_ ai a mW).inv)) ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (zMR.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (a) ◁ ((((ρ_ mW).hom ≫ (λ_ mW).inv) ≫ εa.inv ▷ mW) ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (zMR.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [hεM']
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (a ◁ εa.inv) ▷ (mW ≫ q' ≫ c ≫ a ≫ pW ≫ ai) ⊗≫ (a ≫ ai) ◁ (zMR.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (((ρ_ a).hom ≫ (λ_ a).inv) ≫ ηa.hom ▷ a ≫ (α_ a ai a).hom) ▷ (mW ≫ q' ≫ c ≫ a ≫ pW ≫ ai) ⊗≫ (a ≫ ai) ◁ (zMR.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [zig1']
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ (ηa.hom ▷ (a ≫ mW) ≫ (a ≫ ai) ◁ zMR.inv) ▷ (q' ≫ c ≫ a ≫ pW ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ (a ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (ai)) ⊗≫ ((𝟙 o₃) ◁ zMR.inv ≫ ηa.hom ▷ (xM ≫ a)) ▷ (q' ≫ c ≫ a ≫ pW ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ ((a ≫ mW ≫ q' ≫ c) ◁ zP.hom ≫ (𝟙 (a ≫ mW ≫ q' ≫ c) ⊗≫ zMR.inv ▷ (q' ≫ c) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ 𝟙 (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai)) ▷ (a ≫ pW)) ▷ (ai) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ ((𝟙 (a ≫ mW ≫ q' ≫ c) ⊗≫ zMR.inv ▷ (q' ≫ c) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv) ⊗≫ 𝟙 (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai)) ▷ (xP ≫ a) ≫ (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai) ◁ zP.hom) ▷ (ai) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ ((zPi.inv ≫ zPi.hom) ▷ (a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai) ◁ (zP.hom ▷ (ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (zPi.inv ▷ (a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ ((((α_ pW ai a).inv ≫ zPi.hom ▷ a ≫ (α_ ai xP a).hom ≫ ai ◁ zP.hom ≫ (α_ ai a pW).inv) ≫ εa.hom ▷ pW) ▷ (ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (zPi.inv ▷ (a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ ((pW ◁ εa.hom ≫ (ρ_ pW).hom ≫ (λ_ pW).inv) ▷ (ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [← hεP]
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (zPi.inv ▷ (a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb ≫ pW) ◁ ((εa.hom ▷ ai)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (zPi.inv ▷ (a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb ≫ pW) ◁ (((α_ ai a ai).hom ≫ ai ◁ ηa.inv ≫ (ρ_ ai).hom ≫ (λ_ ai).inv)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [zig2']
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ ((zPi.inv ▷ (a ≫ ai) ≫ (pW ≫ ai) ◁ ηa.inv)) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ ai)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ ai)) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP ≫ a ≫ ai) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP ≫ a ≫ ai)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (((ai ≫ xP) ◁ ηa.inv ≫ zPi.inv ▷ (𝟙 o₃))) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((𝟙 (a ≫ mW ≫ uK ≫ c) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ 𝟙 (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai ≫ xP)) ▷ (a ≫ ai) ≫ (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai ≫ xP) ◁ ηa.inv) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((a ≫ mW ≫ uK ≫ c) ◁ ηa.inv ≫ (𝟙 (a ≫ mW ≫ uK ≫ c) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP) ⊗≫ ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP) ⊗≫ (a ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP)) ⊗≫ (a ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ 𝟙 (a ≫ ai ≫ xM ≫ p ≫ bb ≫ ai ≫ xP)) ▷ (𝟙 o₃)) ⊗≫ (a ≫ ai ≫ xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ (a ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP) ⊗≫ (ηa.hom ▷ (xM ≫ a ≫ q' ≫ c ≫ xP) ≫ (a ≫ ai) ◁ (𝟙 (xM ≫ a ≫ q' ≫ c ≫ xP) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP)) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ 𝟙 (kU ≫ bb ≫ pW ≫ ai))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (a ≫ mW ≫ q') ◁ (ncP.hom) ⊗≫ zMR.inv ▷ (q' ≫ c ≫ xP) ⊗≫ ((𝟙 o₃) ◁ (𝟙 (xM ≫ a ≫ q' ≫ c ≫ xP) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ xP)) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ 𝟙 (kU ≫ bb ≫ pW ≫ ai)) ≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (((a ≫ mW) ≫ q') ◁ ncP.hom ≫ ((𝟙 (a ≫ mW) ⊗≫ zMR.inv ⊗≫ (xM) ◁ (νp.inv ▷ (a)) ⊗≫ 𝟙 (xM ≫ p ≫ p' ≫ a)) ▷ (q')) ▷ (c ≫ xP)) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ (((𝟙 (a ≫ mW) ⊗≫ zMR.inv ⊗≫ (xM) ◁ (νp.inv ▷ (a)) ⊗≫ 𝟙 (xM ≫ p ≫ p' ≫ a)) ▷ (q')) ▷ (p₄ ≫ c) ≫ ((xM ≫ p ≫ p' ≫ a) ≫ q') ◁ ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ mW ≫ uK ≫ c) ◁ (ηa.inv) ⊗≫ (a ≫ mW) ◁ (τL.inv ▷ (c)) ⊗≫ zMR.inv ▷ (q' ≫ p₄ ≫ c) ⊗≫ (xM) ◁ (νp.inv ▷ (a ≫ q' ≫ p₄ ≫ c)) ⊗≫ (xM ≫ p ≫ p' ≫ a ≫ q') ◁ (ncP.hom) ⊗≫ (xM ≫ p) ◁ (Θ.inv ▷ (xP)) ⊗≫ (xM ≫ p ≫ bb) ◁ (zPi.inv) ⊗≫ τR.hom ▷ (bb ≫ pW ≫ ai) ⊗≫ ηa.hom ▷ (kU ≫ bb ≫ pW ≫ ai) ⊗≫ 𝟙 _ := by bicategory

/-- **(CURL-BOX), abstractly**: `Ω = a ◁ θ⁻¹ ▷ ai`, from the eight facts of the module docstring. -/
theorem curlbox_main
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ : C}
    {a : o₃ ⟶ o₂} {ai : o₂ ⟶ o₃} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {c : o₄ ⟶ o₃} {bb : o₁ ⟶ o₂}
    {uK : o₂ ⟶ o₄} {kU : o₃ ⟶ o₁} {mW : o₂ ⟶ o₂} {xM : o₃ ⟶ o₃} {p₄ : o₄ ⟶ o₄} {pT : o₂ ⟶ o₂} {p₃ : o₃ ⟶ o₃}
    {pP : o₁ ⟶ o₁} {pW : o₂ ⟶ o₂} {xP : o₃ ⟶ o₃}
    (ηa : 𝟙 o₃ ≅ a ≫ ai) (εa : ai ≫ a ≅ 𝟙 o₂) (τL : q' ≫ p₄ ≅ uK) (wP : pT ≫ q' ≅ q' ≫ p₄)
    (iMP : pT ≫ mW ≅ mW ≫ pT) (zPL : p₃ ≫ a ≅ a ≫ pT) (zMR : xM ≫ a ≅ a ≫ mW) (νp : p ≫ p' ≅ 𝟙 o₃)
    (Θ : bb ≫ ai ≅ p' ≫ a ≫ q' ≫ c) (τR : xM ≫ p ≅ kU) (iKP : p₃ ≫ kU ≅ kU ≫ pP) (nbP : pP ≫ bb ≅ bb ≫ pW)
    (ncP : p₄ ≫ c ≅ c ≫ xP) (zP : xP ≫ a ≅ a ≫ pW) (zMi : mW ≫ ai ≅ ai ≫ xM) (iXP : p₃ ≫ xM ≅ xM ≫ p₃)
    (iPb : p₃ ≫ p ≅ p ≫ pP) (iP : pP ≫ p' ≅ p' ≫ p₃) (zPi : pW ≫ ai ≅ ai ≫ xP)
    (h16 : xM ◁ zPL.inv ≫ ((α_ xM p₃ a).inv ≫ iXP.inv ▷ a ≫ (α_ p₃ xM a).hom ≫ p₃ ◁ zMR.hom ≫ (α_ p₃ a mW).inv) = ((α_ xM a pT).inv ≫ zMR.hom ▷ pT ≫ (α_ a mW pT).hom ≫ a ◁ iMP.inv ≫ (α_ a pT mW).inv) ≫ zPL.inv ▷ mW)
    (hcomp : iKP.hom = p₃ ◁ τR.inv ≫ (α_ p₃ xM p).inv ≫ iXP.hom ▷ p ≫ (α_ xM p₃ p).hom ≫ xM ◁ iPb.hom ≫ (α_ xM p pP).inv ≫ τR.hom ▷ pP)
    (hν : p₃ ◁ νp.hom ≫ (ρ_ p₃).hom ≫ (λ_ p₃).inv = ((α_ p₃ p p').inv ≫ iPb.hom ▷ p' ≫ (α_ p pP p').hom ≫ p ◁ iP.hom ≫ (α_ p p' p₃).inv) ≫ νp.hom ▷ p₃)
    (hΘP : pP ◁ Θ.hom ≫ ((α_ pP p' (a ≫ q' ≫ c)).inv ≫ iP.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' p₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ p₃ a (q' ≫ c)).inv ≫ zPL.hom ▷ (q' ≫ c) ≫ (α_ a pT (q' ≫ c)).hom ≫ a ◁ ((α_ pT q' c).inv ≫ wP.hom ▷ c ≫ (α_ q' p₄ c).hom ≫ q' ◁ ncP.hom ≫ (α_ q' c xP).inv) ≫ (α_ a (q' ≫ c) xP).inv) ≫ (α_ p' (a ≫ q' ≫ c) xP).inv) = ((α_ pP bb ai).inv ≫ nbP.hom ▷ ai ≫ (α_ bb pW ai).hom ≫ bb ◁ zPi.hom ≫ (α_ bb ai xP).inv) ≫ Θ.hom ▷ xP)
    (hεM : mW ◁ εa.hom ≫ (ρ_ mW).hom ≫ (λ_ mW).inv = ((α_ mW ai a).inv ≫ zMi.hom ▷ a ≫ (α_ ai xM a).hom ≫ ai ◁ zMR.hom ≫ (α_ ai a mW).inv) ≫ εa.hom ▷ mW)
    (hεP : pW ◁ εa.hom ≫ (ρ_ pW).hom ≫ (λ_ pW).inv = ((α_ pW ai a).inv ≫ zPi.hom ▷ a ≫ (α_ ai xP a).hom ≫ ai ◁ zP.hom ≫ (α_ ai a pW).inv) ≫ εa.hom ▷ pW)
    (zig1 : ηa.hom ▷ a ≫ (α_ a ai a).hom ≫ a ◁ εa.hom = (λ_ a).hom ≫ (ρ_ a).inv)
    (zig2 : ai ◁ ηa.hom ≫ (α_ ai a ai).inv ≫ εa.hom ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv) :
    (Iso.refl (a ≫ ((mW ≫ (uK ≫ (c ≫ a))) ≫ ai)) ≪⊗≫
        whiskerLeftIso (a ≫ mW ≫ uK ≫ c) ηa.symm ≪⊗≫
        whiskerLeftIso (a ≫ mW) (whiskerRightIso τL.symm c) ≪⊗≫
        whiskerLeftIso (a ≫ mW) (whiskerRightIso wP.symm c) ≪⊗≫
        whiskerLeftIso a (whiskerRightIso iMP.symm (q' ≫ c)) ≪⊗≫
        whiskerRightIso zPL.symm (mW ≫ q' ≫ c) ≪⊗≫
        whiskerLeftIso p₃ (whiskerRightIso zMR.symm (q' ≫ c)) ≪⊗≫
        whiskerLeftIso (p₃ ≫ xM) (whiskerRightIso νp.symm (a ≫ q' ≫ c)) ≪⊗≫
        whiskerLeftIso (p₃ ≫ xM ≫ p) Θ.symm ≪⊗≫
        whiskerLeftIso p₃ (whiskerRightIso τR (bb ≫ ai)) ≪⊗≫
        whiskerRightIso iKP (bb ≫ ai) ≪⊗≫
        whiskerLeftIso kU (whiskerRightIso nbP ai) ≪⊗≫
        whiskerRightIso ηa (kU ≫ bb ≫ pW ≫ ai) ≪⊗≫
        Iso.refl (a ≫ ((ai ≫ (kU ≫ (bb ≫ pW))) ≫ ai))).hom =
      a ◁ ((Iso.refl (ai ≫ (kU ≫ (bb ≫ pW))) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso τR.symm (bb ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p ≫ bb) (whiskerRightIso εa.symm pW) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso Θ (a ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerRightIso zMi.symm (a ≫ q' ≫ c ≫ a ≫ pW) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso εa (q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerLeftIso (mW ≫ q' ≫ c) zP.symm ≪⊗≫
        whiskerLeftIso (mW ≫ q') (whiskerRightIso ncP.symm a) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso τL (c ≫ a)) ≪⊗≫
        Iso.refl (mW ≫ (uK ≫ (c ≫ a)))).inv ▷ ai) := by
  rw [curlbox_lhs ηa τL wP iMP zPL zMR νp Θ τR iKP nbP ncP iXP iPb iP zPi h16 hcomp hν hΘP, curlbox_rhs ηa εa τL zMR νp Θ τR ncP zP zMi zPi hεM hεP zig1 zig2]

end Cattrace.SXCurlBoxAbstract
