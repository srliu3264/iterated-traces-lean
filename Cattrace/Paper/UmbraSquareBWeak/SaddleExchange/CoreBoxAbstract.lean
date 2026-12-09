import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SqInv

/-!
# The box-carrying core (CORE-BOX) of the saddle exchange, abstractly

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; no monoidal structure (proved by SHEAF G4 hand SXC, 2026-12-02; the
calc lines are generated, by the script `lean/.sandbox/G4/saddle_SX/tools/gen_corebox.py`). (CORE-BOX) is the proposition
`SXCoreBox d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub`:
`ψ_L = regU ▷ b_{A,X} ; b_{X,A} ◁ (θ⁻¹ ▷ b_{A,X}) ; b_{X,A} ◁ regU′` for the cells `sxPsiL`, `sxRegU`, `sxTheta`, `sxRegU'`. Its proof is cut
here into lemmas on letters; the facts of the symmetric monoidal bicategory enter as three hypotheses. The application is `sxCoreBox`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreBox`), which passes the cells and discharges the hypotheses.

## The letters

1-cells between four objects `o₁`, …, `o₄`: the letters `bb`, `ai`, `a`, `p`, `p'`, `q'`, `q`, `c`, `d`, `e` of the pure-braid core
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreAbstract`); endomorphisms `m₁`, `m₃`, `m₂`, `m₄`, `xM`, `mW` — one box on six
places — and `xP`, `pW`, `pP`, `p₄` — a second box on four places; two composites `uK`, `kU`. The cells are isomorphisms: the passes of
the boxes through the letters (`zP : xP ⊙ a ≅ a ⊙ pW`, `nP`, `iM`, `zM`, `wM`, `nM`, `nXP`, `nbM`, `zMi`, `ncP`), the cell
`Θ : bb ⊙ ai ≅ p' ⊙ a ⊙ q' ⊙ c`, the squares `n₁`, `n₂`, the pairings `νq`, `νX`, `νX'`, `νp`, the counit `εa : ai ⊙ a ≅ 𝟙` and two
tensorators `τL : q' ⊙ p₄ ≅ uK`, `τR : xM ⊙ p ≅ kU`.

## The theorems

* `corebox_lhs` (the composite with the text of `sxPsiL`): it is `zP ; nP ; (m₁ ◁ ζ⁻¹ ▷ pP) ; nbM ; zMi`, where `ζ⁻¹ = νq⁻¹ ; n₁ ; Θ⁻¹`, from
  the hypothesis `hΘ` — `Θ` followed by the passes of the box `m₁ … xM` across its target word `p' ⊙ a ⊙ q' ⊙ c` is its passes across the
  source word `bb ⊙ ai` followed by `Θ`.
* `corebox_rhs` (the composite with the texts of `sxRegU`, `sxTheta` inverted, `sxRegU'`): it is `zP ; nP ; (m₁ ◁ φ⁻¹ ▷ pP) ; nbM ; zMi`,
  where `φ⁻¹ = νX'⁻¹ ; n₂ ; εa⁻¹ ; νp⁻¹ ; Θ⁻¹ ; εa ; νX`, from the hypothesis `hP` — `νX'` behind `xP` is the pass of `xP` through `e ⊙ c`
  (`nXP`, `ncP`) followed by `νX'` in front of `xP`; the tensorators `τL`, `τR` cancel against their inverses.
* `corebox_main`: the composite with the text of `sxPsiL` equals the composite with the texts of `sxRegU ▷ d`, `bb ◁ (θ⁻¹ ▷ d)`,
  `bb ◁ sxRegU'`, given `hP`, `hΘ` and `hcore` — the equality of the two isomorphisms of the pure-braid core on these letters (`Θ`, `n₁⁻¹`,
  `νq` against `νX⁻¹`, `εa⁻¹`, `Θ`, `νp`, `εa`, `n₂⁻¹`, `νX'`).

**The class.** Every theorem binds `[Bicategory C]` and nothing else.

**Proof.** `corebox_lhs`, `corebox_rhs`: calc chains whose steps are re-bracketings by the tactic `bicategory`, the interchange law
(`whisker_exchange`, Mathlib), the cancellation of an isomorphism against its inverse, or one hypothesis; `hΘ` and `hP` are used for the
inverse cells through `Cattrace.ComponentModificationConj.sq_inv` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SqInv`). `corebox_main`:
both sides rewritten by the two lemmas, then `hcore` read on inverses.

**Source.** No document states them; they are the bookkeeping of the proof of (CORE-BOX), separated from the monoidal bicategory so
that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SXCoreBoxAbstract


/-- **The left side** (the text of `sxPsiL`): `ψ = zP ; nP ; (m₁ ◁ ζ⁻¹ ▷ pP) ; nbM ; zMi`, where `ζ⁻¹ = νq⁻¹ ; n₁ ; Θ⁻¹` is the route of
`sxCoreZeta` inverted. Two interchanges (`νq⁻¹`, then `n₁`, in front of the passes of `M`), then `hΘ`. -/
theorem corebox_lhs
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {q : o₄ ⟶ o₂}
    {c : o₄ ⟶ o₃} {d : o₂ ⟶ o₁} {m₁ : o₁ ⟶ o₁} {m₃ : o₃ ⟶ o₃} {m₂ : o₂ ⟶ o₂} {m₄ : o₄ ⟶ o₄} {xM : o₃ ⟶ o₃}
    {mW : o₂ ⟶ o₂} {xP : o₃ ⟶ o₃} {pW : o₂ ⟶ o₂} {pP : o₁ ⟶ o₁}
    (zP : xP ≫ a ≅ a ≫ pW) (nP : pW ≫ d ≅ d ≫ pP) (iM : m₁ ≫ p' ≅ p' ≫ m₃) (zM : m₃ ≫ a ≅ a ≫ m₂)
    (νq : q' ≫ q ≅ 𝟙 o₂) (wM : m₂ ≫ q' ≅ q' ≫ m₄) (n₁ : q ≫ d ≅ c ≫ p) (nM : m₄ ≫ c ≅ c ≫ xM)
    (Θ : bb ≫ ai ≅ p' ≫ a ≫ q' ≫ c) (nbM : m₁ ≫ bb ≅ bb ≫ mW) (zMi : mW ≫ ai ≅ ai ≫ xM)
    (hΘ : m₁ ◁ Θ.hom ≫ ((α_ m₁ p' (a ≫ q' ≫ c)).inv ≫ iM.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' m₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ m₃ a (q' ≫ c)).inv ≫ zM.hom ▷ (q' ≫ c) ≫ (α_ a m₂ (q' ≫ c)).hom ≫ a ◁ ((α_ m₂ q' c).inv ≫ wM.hom ▷ c ≫ (α_ q' m₄ c).hom ≫ q' ◁ nM.hom ≫ (α_ q' c xM).inv) ≫ (α_ a (q' ≫ c) xM).inv) ≫ (α_ p' (a ≫ q' ≫ c) xM).inv) = ((α_ m₁ bb ai).inv ≫ nbM.hom ▷ ai ≫ (α_ bb mW ai).hom ≫ bb ◁ zMi.hom ≫ (α_ bb ai xM).inv) ≫ Θ.hom ▷ xM) :
    (Iso.refl ((m₁ ≫ (p' ≫ (xP ≫ a))) ≫ d) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p') (whiskerRightIso zP d) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p' ≫ a) nP ≪⊗≫
        whiskerRightIso iM (a ≫ d ≫ pP) ≪⊗≫
        whiskerLeftIso p' (whiskerRightIso zM (d ≫ pP)) ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ m₂) (whiskerRightIso νq.symm (d ≫ pP)) ≪⊗≫
        whiskerLeftIso (p' ≫ a) (whiskerRightIso wM (q ≫ d ≫ pP)) ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ q' ≫ m₄) (whiskerRightIso n₁ pP) ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ q') (whiskerRightIso nM (p ≫ pP)) ≪⊗≫
        whiskerRightIso Θ.symm (xM ≫ p ≫ pP) ≪⊗≫
        Iso.refl (bb ≫ (ai ≫ (xM ≫ (p ≫ pP))))).hom =
      𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁) ◁ ((𝟙 (p' ≫ a ≫ d) ⊗≫ (p' ≫ a) ◁ (νq.inv ▷ (d)) ⊗≫ (p' ≫ a ≫ q') ◁ (n₁.hom) ⊗≫ Θ.inv ▷ (p) ⊗≫ 𝟙 (bb ≫ ai ≫ p)) ▷ (pP)) ⊗≫ nbM.hom ▷ (ai ≫ p ≫ pP) ⊗≫ (bb) ◁ (zMi.hom ▷ (p ≫ pP)) ⊗≫ 𝟙 _ := by
  have hΘ' : ((α_ m₁ p' (a ≫ q' ≫ c)).inv ≫ iM.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' m₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ m₃ a (q' ≫ c)).inv ≫ zM.hom ▷ (q' ≫ c) ≫ (α_ a m₂ (q' ≫ c)).hom ≫ a ◁ ((α_ m₂ q' c).inv ≫ wM.hom ▷ c ≫ (α_ q' m₄ c).hom ≫ q' ◁ nM.hom ≫ (α_ q' c xM).inv) ≫ (α_ a (q' ≫ c) xM).inv) ≫ (α_ p' (a ≫ q' ≫ c) xM).inv) ≫ Θ.inv ▷ xM = m₁ ◁ Θ.inv ≫ ((α_ m₁ bb ai).inv ≫ nbM.hom ▷ ai ≫ (α_ bb mW ai).hom ≫ bb ◁ zMi.hom ≫ (α_ bb ai xM).inv) :=
    ComponentModificationConj.sq_inv (whiskerLeftIso m₁ Θ) (whiskerRightIso Θ xM) hΘ
  calc _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ iM.hom ▷ (a ≫ d ≫ pP) ⊗≫ (p') ◁ (zM.hom ▷ (d ≫ pP)) ⊗≫ (p' ≫ a ≫ m₂) ◁ (νq.inv ▷ (d ≫ pP)) ⊗≫ (p' ≫ a) ◁ (wM.hom ▷ (q ≫ d ≫ pP)) ⊗≫ (p' ≫ a ≫ q' ≫ m₄) ◁ (n₁.hom ▷ (pP)) ⊗≫ (p' ≫ a ≫ q') ◁ (nM.hom ▷ (p ≫ pP)) ⊗≫ Θ.inv ▷ (xM ≫ p ≫ pP) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
        bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ ((𝟙 (m₁ ≫ p' ≫ a) ⊗≫ iM.hom ▷ (a) ⊗≫ (p') ◁ (zM.hom) ⊗≫ 𝟙 (p' ≫ a ≫ m₂)) ▷ (𝟙 o₂) ≫ (p' ≫ a ≫ m₂) ◁ νq.inv) ▷ (d ≫ pP) ⊗≫ (p' ≫ a) ◁ (wM.hom ▷ (q ≫ d ≫ pP)) ⊗≫ (p' ≫ a ≫ q' ≫ m₄) ◁ (n₁.hom ▷ (pP)) ⊗≫ (p' ≫ a ≫ q') ◁ (nM.hom ▷ (p ≫ pP)) ⊗≫ Θ.inv ▷ (xM ≫ p ≫ pP) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ ((m₁ ≫ p' ≫ a) ◁ νq.inv ≫ (𝟙 (m₁ ≫ p' ≫ a) ⊗≫ iM.hom ▷ (a) ⊗≫ (p') ◁ (zM.hom) ⊗≫ 𝟙 (p' ≫ a ≫ m₂)) ▷ (q' ≫ q)) ▷ (d ≫ pP) ⊗≫ (p' ≫ a) ◁ (wM.hom ▷ (q ≫ d ≫ pP)) ⊗≫ (p' ≫ a ≫ q' ≫ m₄) ◁ (n₁.hom ▷ (pP)) ⊗≫ (p' ≫ a ≫ q') ◁ (nM.hom ▷ (p ≫ pP)) ⊗≫ Θ.inv ▷ (xM ≫ p ≫ pP) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (νq.inv ▷ (d ≫ pP)) ⊗≫ ((𝟙 (m₁ ≫ p' ≫ a ≫ q') ⊗≫ iM.hom ▷ (a ≫ q') ⊗≫ (p') ◁ (zM.hom ▷ (q')) ⊗≫ (p' ≫ a) ◁ (wM.hom) ⊗≫ 𝟙 (p' ≫ a ≫ q' ≫ m₄)) ▷ (q ≫ d) ≫ (p' ≫ a ≫ q' ≫ m₄) ◁ n₁.hom) ▷ (pP) ⊗≫ (p' ≫ a ≫ q') ◁ (nM.hom ▷ (p ≫ pP)) ⊗≫ Θ.inv ▷ (xM ≫ p ≫ pP) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (νq.inv ▷ (d ≫ pP)) ⊗≫ ((m₁ ≫ p' ≫ a ≫ q') ◁ n₁.hom ≫ (𝟙 (m₁ ≫ p' ≫ a ≫ q') ⊗≫ iM.hom ▷ (a ≫ q') ⊗≫ (p') ◁ (zM.hom ▷ (q')) ⊗≫ (p' ≫ a) ◁ (wM.hom) ⊗≫ 𝟙 (p' ≫ a ≫ q' ≫ m₄)) ▷ (c ≫ p)) ▷ (pP) ⊗≫ (p' ≫ a ≫ q') ◁ (nM.hom ▷ (p ≫ pP)) ⊗≫ Θ.inv ▷ (xM ≫ p ≫ pP) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (νq.inv ▷ (d ≫ pP)) ⊗≫ (m₁ ≫ p' ≫ a ≫ q') ◁ (n₁.hom ▷ (pP)) ⊗≫ (((α_ m₁ p' (a ≫ q' ≫ c)).inv ≫ iM.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' m₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ m₃ a (q' ≫ c)).inv ≫ zM.hom ▷ (q' ≫ c) ≫ (α_ a m₂ (q' ≫ c)).hom ≫ a ◁ ((α_ m₂ q' c).inv ≫ wM.hom ▷ c ≫ (α_ q' m₄ c).hom ≫ q' ◁ nM.hom ≫ (α_ q' c xM).inv) ≫ (α_ a (q' ≫ c) xM).inv) ≫ (α_ p' (a ≫ q' ≫ c) xM).inv) ≫ Θ.inv ▷ xM) ▷ (p ≫ pP) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (νq.inv ▷ (d ≫ pP)) ⊗≫ (m₁ ≫ p' ≫ a ≫ q') ◁ (n₁.hom ▷ (pP)) ⊗≫ (m₁ ◁ Θ.inv ≫ ((α_ m₁ bb ai).inv ≫ nbM.hom ▷ ai ≫ (α_ bb mW ai).hom ≫ bb ◁ zMi.hom ≫ (α_ bb ai xM).inv)) ▷ (p ≫ pP) ⊗≫ 𝟙 _ := by rw [hΘ']
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁) ◁ ((𝟙 (p' ≫ a ≫ d) ⊗≫ (p' ≫ a) ◁ (νq.inv ▷ (d)) ⊗≫ (p' ≫ a ≫ q') ◁ (n₁.hom) ⊗≫ Θ.inv ▷ (p) ⊗≫ 𝟙 (bb ≫ ai ≫ p)) ▷ (pP)) ⊗≫ nbM.hom ▷ (ai ≫ p ≫ pP) ⊗≫ (bb) ◁ (zMi.hom ▷ (p ≫ pP)) ⊗≫ 𝟙 _ := by bicategory

/-- **The right side** (the texts of `sxRegU`, `sxTheta` inverted, `sxRegU'`): it is `zP ; nP ; (m₁ ◁ φ⁻¹ ▷ pP) ; nbM ; zMi`, where
`φ⁻¹ = νX'⁻¹ ; n₂ ; εa⁻¹ ; νp⁻¹ ; Θ⁻¹ ; εa ; νX` is the route of `sxCoreFrame` inverted. The tensorators cancel (`τL` at once, `τR` after
one interchange); `ncP` in front of `n₂ ; nbM` (interchange), then `hP`; `zP`, then `nP`, to the front (two interchanges); `zMi`, then
`nbM`, to the end (two interchanges). -/
theorem corebox_rhs
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {c : o₄ ⟶ o₃}
    {d : o₂ ⟶ o₁} {e : o₃ ⟶ o₄} {m₁ : o₁ ⟶ o₁} {xM : o₃ ⟶ o₃} {mW : o₂ ⟶ o₂} {xP : o₃ ⟶ o₃} {pW : o₂ ⟶ o₂}
    {pP : o₁ ⟶ o₁} {p₄ : o₄ ⟶ o₄} {uK : o₂ ⟶ o₄} {kU : o₃ ⟶ o₁}
    (zP : xP ≫ a ≅ a ≫ pW) (nP : pW ≫ d ≅ d ≫ pP) (Θ : bb ≫ ai ≅ p' ≫ a ≫ q' ≫ c) (νX' : e ≫ c ≅ 𝟙 o₃)
    (nXP : xP ≫ e ≅ e ≫ p₄) (n₂ : p' ≫ e ≅ bb ≫ q') (nbM : m₁ ≫ bb ≅ bb ≫ mW) (τL : q' ≫ p₄ ≅ uK)
    (νX : bb ≫ d ≅ 𝟙 o₁) (τR : xM ≫ p ≅ kU) (εa : ai ≫ a ≅ 𝟙 o₂) (νp : p ≫ p' ≅ 𝟙 o₃)
    (zMi : mW ≫ ai ≅ ai ≫ xM) (ncP : p₄ ≫ c ≅ c ≫ xP)
    (hP : xP ◁ νX'.hom ≫ (ρ_ xP).hom ≫ (λ_ xP).inv = ((α_ xP e c).inv ≫ nXP.hom ▷ c ≫ (α_ e p₄ c).hom ≫ e ◁ ncP.hom ≫ (α_ e c xP).inv) ≫ νX'.hom ▷ xP) :
    (Iso.refl (m₁ ≫ (p' ≫ (xP ≫ a))) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p' ≫ xP) (whiskerRightIso νX'.symm a) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p') (whiskerRightIso nXP (c ≫ a)) ≪⊗≫
        whiskerLeftIso m₁ (whiskerRightIso n₂ (p₄ ≫ c ≫ a)) ≪⊗≫
        whiskerRightIso nbM (q' ≫ p₄ ≫ c ≫ a) ≪⊗≫
        whiskerLeftIso (bb ≫ mW) (whiskerRightIso τL (c ≫ a)) ≪⊗≫
        Iso.refl (bb ≫ (mW ≫ (uK ≫ (c ≫ a))))).hom ▷ d ≫
      (α_ bb (mW ≫ (uK ≫ (c ≫ a))) d).hom ≫
      bb ◁ ((Iso.refl (ai ≫ (kU ≫ (bb ≫ pW))) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso τR.symm (bb ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p ≫ bb) (whiskerRightIso εa.symm pW) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso Θ (a ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerRightIso zMi.symm (a ≫ q' ≫ c ≫ a ≫ pW) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso εa (q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerLeftIso (mW ≫ q' ≫ c) zP.symm ≪⊗≫
        whiskerLeftIso (mW ≫ q') (whiskerRightIso ncP.symm a) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso τL (c ≫ a)) ≪⊗≫
        Iso.refl (mW ≫ (uK ≫ (c ≫ a)))).inv ▷ d) ≫
      bb ◁ (Iso.refl ((ai ≫ (kU ≫ (bb ≫ pW))) ≫ d) ≪⊗≫
        whiskerLeftIso (ai ≫ kU ≫ bb) nP ≪⊗≫
        whiskerLeftIso (ai ≫ kU) (whiskerRightIso νX pP) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso τR.symm pP) ≪⊗≫
        Iso.refl (ai ≫ (xM ≫ (p ≫ pP)))).hom =
      𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁) ◁ ((𝟙 (p' ≫ a ≫ d) ⊗≫ (p') ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ n₂.hom ▷ (c ≫ a ≫ d) ⊗≫ (bb) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ d)) ⊗≫ (bb ≫ ai) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νX.hom) ⊗≫ 𝟙 (bb ≫ ai ≫ p)) ▷ (pP)) ⊗≫ nbM.hom ▷ (ai ≫ p ≫ pP) ⊗≫ (bb) ◁ (zMi.hom ▷ (p ≫ pP)) ⊗≫ 𝟙 _ := by
  have hP' : xP ◁ νX'.inv ≫ ((α_ xP e c).inv ≫ nXP.hom ▷ c ≫ (α_ e p₄ c).hom ≫ e ◁ ncP.hom ≫ (α_ e c xP).inv) = ((ρ_ xP).hom ≫ (λ_ xP).inv) ≫ νX'.inv ▷ xP :=
    (ComponentModificationConj.sq_inv (whiskerLeftIso xP νX') (whiskerRightIso νX' xP) hP).symm
  calc _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (p₄ ≫ c ≫ a ≫ d)) ⊗≫ nbM.hom ▷ (q' ≫ p₄ ≫ c ≫ a ≫ d) ⊗≫ (bb ≫ mW) ◁ (τL.hom ▷ (c ≫ a ≫ d)) ⊗≫ (bb ≫ mW) ◁ (τL.inv ▷ (c ≫ a ≫ d)) ⊗≫ (bb ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ kU ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ kU) ◁ (νX.hom ▷ (pP)) ⊗≫ (bb ≫ ai) ◁ (τR.inv ▷ (pP)) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, Iso.refl_inv, BicategoricalCoherence.iso]
        bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (p₄ ≫ c ≫ a ≫ d)) ⊗≫ nbM.hom ▷ (q' ≫ p₄ ≫ c ≫ a ≫ d) ⊗≫ (bb ≫ mW) ◁ ((τL.hom ≫ τL.inv) ▷ (c ≫ a ≫ d)) ⊗≫ (bb ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai) ◁ (τR.hom ▷ (bb ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ kU ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ kU) ◁ (νX.hom ▷ (pP)) ⊗≫ (bb ≫ ai) ◁ (τR.inv ▷ (pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (p₄ ≫ c ≫ a ≫ d)) ⊗≫ nbM.hom ▷ (q' ≫ p₄ ≫ c ≫ a ≫ d) ⊗≫ (bb ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai) ◁ ((τR.hom ▷ (bb ≫ pW ≫ d) ≫ (kU) ◁ (𝟙 (bb ≫ pW ≫ d) ⊗≫ (bb) ◁ (nP.hom) ⊗≫ νX.hom ▷ (pP) ⊗≫ 𝟙 (pP)))) ⊗≫ (bb ≫ ai) ◁ (τR.inv ▷ (pP)) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (p₄ ≫ c ≫ a ≫ d)) ⊗≫ nbM.hom ▷ (q' ≫ p₄ ≫ c ≫ a ≫ d) ⊗≫ (bb ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai) ◁ (((xM ≫ p) ◁ (𝟙 (bb ≫ pW ≫ d) ⊗≫ (bb) ◁ (nP.hom) ⊗≫ νX.hom ▷ (pP) ⊗≫ 𝟙 (pP)) ≫ τR.hom ▷ (pP))) ⊗≫ (bb ≫ ai) ◁ (τR.inv ▷ (pP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (p₄ ≫ c ≫ a ≫ d)) ⊗≫ nbM.hom ▷ (q' ≫ p₄ ≫ c ≫ a ≫ d) ⊗≫ (bb ≫ mW ≫ q') ◁ (ncP.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ (bb ≫ ai) ◁ ((τR.hom ≫ τR.inv) ▷ (pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ ((𝟙 (m₁ ≫ p' ≫ e) ⊗≫ (m₁) ◁ (n₂.hom) ⊗≫ nbM.hom ▷ (q') ⊗≫ 𝟙 (bb ≫ mW ≫ q')) ▷ (p₄ ≫ c) ≫ (bb ≫ mW ≫ q') ◁ ncP.hom) ▷ (a ≫ d) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p' ≫ xP) ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ (m₁ ≫ p') ◁ (nXP.hom ▷ (c ≫ a ≫ d)) ⊗≫ ((m₁ ≫ p' ≫ e) ◁ ncP.hom ≫ (𝟙 (m₁ ≫ p' ≫ e) ⊗≫ (m₁) ◁ (n₂.hom) ⊗≫ nbM.hom ▷ (q') ⊗≫ 𝟙 (bb ≫ mW ≫ q')) ▷ (c ≫ xP)) ▷ (a ≫ d) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ ((xP ◁ νX'.inv ≫ ((α_ xP e c).inv ≫ nXP.hom ▷ c ≫ (α_ e p₄ c).hom ≫ e ◁ ncP.hom ≫ (α_ e c xP).inv)) ▷ (a ≫ d)) ⊗≫ (𝟙 (m₁ ≫ p' ≫ e) ⊗≫ (m₁) ◁ (n₂.hom) ⊗≫ nbM.hom ▷ (q') ⊗≫ 𝟙 (bb ≫ mW ≫ q')) ▷ (c ≫ xP ≫ a ≫ d) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ ((((ρ_ xP).hom ≫ (λ_ xP).inv) ≫ νX'.inv ▷ xP) ▷ (a ≫ d)) ⊗≫ (𝟙 (m₁ ≫ p' ≫ e) ⊗≫ (m₁) ◁ (n₂.hom) ⊗≫ nbM.hom ▷ (q') ⊗≫ 𝟙 (bb ≫ mW ≫ q')) ▷ (c ≫ xP ≫ a ≫ d) ⊗≫ (bb ≫ mW ≫ q' ≫ c) ◁ (zP.hom ▷ (d)) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by rw [hP']
    _ = 𝟙 _ ⊗≫ ((𝟙 (m₁ ≫ p') ⊗≫ (m₁ ≫ p') ◁ (νX'.inv) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c)) ⊗≫ nbM.hom ▷ (q' ≫ c) ⊗≫ 𝟙 (bb ≫ mW ≫ q' ≫ c)) ▷ (xP ≫ a) ≫ (bb ≫ mW ≫ q' ≫ c) ◁ zP.hom) ▷ (d) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((m₁ ≫ p') ◁ zP.hom ≫ (𝟙 (m₁ ≫ p') ⊗≫ (m₁ ≫ p') ◁ (νX'.inv) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c)) ⊗≫ nbM.hom ▷ (q' ≫ c) ⊗≫ 𝟙 (bb ≫ mW ≫ q' ≫ c)) ▷ (a ≫ pW)) ▷ (d) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a ≫ pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom ▷ (pW ≫ d)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ ((𝟙 (m₁ ≫ p' ≫ a) ⊗≫ (m₁ ≫ p') ◁ (νX'.inv ▷ (a)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c ≫ a)) ⊗≫ nbM.hom ▷ (q' ≫ c ≫ a) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom) ⊗≫ 𝟙 (bb ≫ ai ≫ xM ≫ p ≫ bb)) ▷ (pW ≫ d) ≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ nP.hom) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ ((m₁ ≫ p' ≫ a) ◁ nP.hom ≫ (𝟙 (m₁ ≫ p' ≫ a) ⊗≫ (m₁ ≫ p') ◁ (νX'.inv ▷ (a)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c ≫ a)) ⊗≫ nbM.hom ▷ (q' ≫ c ≫ a) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a)) ⊗≫ (bb) ◁ (zMi.hom ▷ (a ≫ q' ≫ c ≫ a)) ⊗≫ (bb ≫ ai ≫ xM) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (Θ.inv ▷ (a)) ⊗≫ (bb ≫ ai ≫ xM ≫ p ≫ bb) ◁ (εa.hom) ⊗≫ 𝟙 (bb ≫ ai ≫ xM ≫ p ≫ bb)) ▷ (d ≫ pP)) ⊗≫ (bb ≫ ai ≫ xM ≫ p) ◁ (νX.hom ▷ (pP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p') ◁ (νX'.inv ▷ (a ≫ d ≫ pP)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c ≫ a ≫ d ≫ pP)) ⊗≫ nbM.hom ▷ (q' ≫ c ≫ a ≫ d ≫ pP) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ d ≫ pP)) ⊗≫ (bb) ◁ ((zMi.hom ▷ (a ≫ q' ≫ c ≫ a ≫ d) ≫ (ai ≫ xM) ◁ (𝟙 (a ≫ q' ≫ c ≫ a ≫ d) ⊗≫ νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d) ⊗≫ (p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (p) ◁ (νX.hom) ⊗≫ 𝟙 (p))) ▷ (pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p') ◁ (νX'.inv ▷ (a ≫ d ≫ pP)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c ≫ a ≫ d ≫ pP)) ⊗≫ nbM.hom ▷ (q' ≫ c ≫ a ≫ d ≫ pP) ⊗≫ (bb ≫ mW) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ d ≫ pP)) ⊗≫ (bb) ◁ (((mW ≫ ai) ◁ (𝟙 (a ≫ q' ≫ c ≫ a ≫ d) ⊗≫ νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d) ⊗≫ (p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (p) ◁ (νX.hom) ⊗≫ 𝟙 (p)) ≫ zMi.hom ▷ (p)) ▷ (pP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p') ◁ (νX'.inv ▷ (a ≫ d ≫ pP)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c ≫ a ≫ d ≫ pP)) ⊗≫ (nbM.hom ▷ (q' ≫ c ≫ a ≫ d) ≫ (bb ≫ mW) ◁ (𝟙 (q' ≫ c ≫ a ≫ d) ⊗≫ εa.inv ▷ (q' ≫ c ≫ a ≫ d) ⊗≫ (ai) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d)) ⊗≫ (ai ≫ p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (ai ≫ p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (ai ≫ p) ◁ (νX.hom) ⊗≫ 𝟙 (ai ≫ p))) ▷ (pP) ⊗≫ (bb) ◁ (zMi.hom ▷ (p ≫ pP)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁ ≫ p') ◁ (νX'.inv ▷ (a ≫ d ≫ pP)) ⊗≫ (m₁) ◁ (n₂.hom ▷ (c ≫ a ≫ d ≫ pP)) ⊗≫ ((m₁ ≫ bb) ◁ (𝟙 (q' ≫ c ≫ a ≫ d) ⊗≫ εa.inv ▷ (q' ≫ c ≫ a ≫ d) ⊗≫ (ai) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d)) ⊗≫ (ai ≫ p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (ai ≫ p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (ai ≫ p) ◁ (νX.hom) ⊗≫ 𝟙 (ai ≫ p)) ≫ nbM.hom ▷ (ai ≫ p)) ▷ (pP) ⊗≫ (bb) ◁ (zMi.hom ▷ (p ≫ pP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m₁ ≫ p') ◁ (zP.hom ▷ (d)) ⊗≫ (m₁ ≫ p' ≫ a) ◁ (nP.hom) ⊗≫ (m₁) ◁ ((𝟙 (p' ≫ a ≫ d) ⊗≫ (p') ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ n₂.hom ▷ (c ≫ a ≫ d) ⊗≫ (bb) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ d)) ⊗≫ (bb ≫ ai) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νX.hom) ⊗≫ 𝟙 (bb ≫ ai ≫ p)) ▷ (pP)) ⊗≫ nbM.hom ▷ (ai ≫ p ≫ pP) ⊗≫ (bb) ◁ (zMi.hom ▷ (p ≫ pP)) ⊗≫ 𝟙 _ := by bicategory

/-- **(CORE-BOX), abstractly**: `ψ = (regU ▷ d) ; (bb ◁ θ⁻¹ ▷ d) ; (bb ◁ regU′)` from `hP`, `hΘ` and the core `hcore`. -/
theorem corebox_main
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {q : o₄ ⟶ o₂}
    {c : o₄ ⟶ o₃} {d : o₂ ⟶ o₁} {e : o₃ ⟶ o₄} {m₁ : o₁ ⟶ o₁} {m₃ : o₃ ⟶ o₃} {m₂ : o₂ ⟶ o₂} {m₄ : o₄ ⟶ o₄}
    {xM : o₃ ⟶ o₃} {mW : o₂ ⟶ o₂} {xP : o₃ ⟶ o₃} {pW : o₂ ⟶ o₂} {pP : o₁ ⟶ o₁} {p₄ : o₄ ⟶ o₄} {uK : o₂ ⟶ o₄}
    {kU : o₃ ⟶ o₁}
    (zP : xP ≫ a ≅ a ≫ pW) (nP : pW ≫ d ≅ d ≫ pP) (iM : m₁ ≫ p' ≅ p' ≫ m₃) (zM : m₃ ≫ a ≅ a ≫ m₂)
    (νq : q' ≫ q ≅ 𝟙 o₂) (wM : m₂ ≫ q' ≅ q' ≫ m₄) (n₁ : q ≫ d ≅ c ≫ p) (nM : m₄ ≫ c ≅ c ≫ xM)
    (Θ : bb ≫ ai ≅ p' ≫ a ≫ q' ≫ c) (νX' : e ≫ c ≅ 𝟙 o₃) (nXP : xP ≫ e ≅ e ≫ p₄) (n₂ : p' ≫ e ≅ bb ≫ q')
    (nbM : m₁ ≫ bb ≅ bb ≫ mW) (τL : q' ≫ p₄ ≅ uK) (νX : bb ≫ d ≅ 𝟙 o₁) (τR : xM ≫ p ≅ kU)
    (εa : ai ≫ a ≅ 𝟙 o₂) (νp : p ≫ p' ≅ 𝟙 o₃) (zMi : mW ≫ ai ≅ ai ≫ xM) (ncP : p₄ ≫ c ≅ c ≫ xP)
    (hP : xP ◁ νX'.hom ≫ (ρ_ xP).hom ≫ (λ_ xP).inv = ((α_ xP e c).inv ≫ nXP.hom ▷ c ≫ (α_ e p₄ c).hom ≫ e ◁ ncP.hom ≫ (α_ e c xP).inv) ≫ νX'.hom ▷ xP)
    (hΘ : m₁ ◁ Θ.hom ≫ ((α_ m₁ p' (a ≫ q' ≫ c)).inv ≫ iM.hom ▷ (a ≫ q' ≫ c) ≫ (α_ p' m₃ (a ≫ q' ≫ c)).hom ≫ p' ◁ ((α_ m₃ a (q' ≫ c)).inv ≫ zM.hom ▷ (q' ≫ c) ≫ (α_ a m₂ (q' ≫ c)).hom ≫ a ◁ ((α_ m₂ q' c).inv ≫ wM.hom ▷ c ≫ (α_ q' m₄ c).hom ≫ q' ◁ nM.hom ≫ (α_ q' c xM).inv) ≫ (α_ a (q' ≫ c) xM).inv) ≫ (α_ p' (a ≫ q' ≫ c) xM).inv) = ((α_ m₁ bb ai).inv ≫ nbM.hom ▷ ai ≫ (α_ bb mW ai).hom ≫ bb ◁ zMi.hom ≫ (α_ bb ai xM).inv) ≫ Θ.hom ▷ xM)
    (hcore : Iso.refl (bb ≫ (ai ≫ p)) ≪⊗≫ whiskerRightIso Θ p ≪⊗≫ whiskerLeftIso (p' ≫ a ≫ q') n₁.symm ≪⊗≫
        whiskerLeftIso (p' ≫ a) (whiskerRightIso νq d) ≪⊗≫ Iso.refl (p' ≫ (a ≫ d)) =
      Iso.refl (bb ≫ (ai ≫ p)) ≪⊗≫ whiskerLeftIso (bb ≫ ai ≫ p) νX.symm ≪⊗≫
        whiskerLeftIso (bb ≫ ai ≫ p ≫ bb) (whiskerRightIso εa.symm d) ≪⊗≫
        whiskerLeftIso (bb ≫ ai ≫ p) (whiskerRightIso Θ (a ≫ d)) ≪⊗≫
        whiskerLeftIso (bb ≫ ai) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ d)) ≪⊗≫
        whiskerLeftIso bb (whiskerRightIso εa (q' ≫ c ≫ a ≫ d)) ≪⊗≫
        whiskerRightIso n₂.symm (c ≫ a ≫ d) ≪⊗≫
        whiskerLeftIso p' (whiskerRightIso νX' (a ≫ d)) ≪⊗≫
        Iso.refl (p' ≫ (a ≫ d))) :
    (Iso.refl ((m₁ ≫ (p' ≫ (xP ≫ a))) ≫ d) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p') (whiskerRightIso zP d) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p' ≫ a) nP ≪⊗≫
        whiskerRightIso iM (a ≫ d ≫ pP) ≪⊗≫
        whiskerLeftIso p' (whiskerRightIso zM (d ≫ pP)) ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ m₂) (whiskerRightIso νq.symm (d ≫ pP)) ≪⊗≫
        whiskerLeftIso (p' ≫ a) (whiskerRightIso wM (q ≫ d ≫ pP)) ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ q' ≫ m₄) (whiskerRightIso n₁ pP) ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ q') (whiskerRightIso nM (p ≫ pP)) ≪⊗≫
        whiskerRightIso Θ.symm (xM ≫ p ≫ pP) ≪⊗≫
        Iso.refl (bb ≫ (ai ≫ (xM ≫ (p ≫ pP))))).hom =
      (Iso.refl (m₁ ≫ (p' ≫ (xP ≫ a))) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p' ≫ xP) (whiskerRightIso νX'.symm a) ≪⊗≫
        whiskerLeftIso (m₁ ≫ p') (whiskerRightIso nXP (c ≫ a)) ≪⊗≫
        whiskerLeftIso m₁ (whiskerRightIso n₂ (p₄ ≫ c ≫ a)) ≪⊗≫
        whiskerRightIso nbM (q' ≫ p₄ ≫ c ≫ a) ≪⊗≫
        whiskerLeftIso (bb ≫ mW) (whiskerRightIso τL (c ≫ a)) ≪⊗≫
        Iso.refl (bb ≫ (mW ≫ (uK ≫ (c ≫ a))))).hom ▷ d ≫
      (α_ bb (mW ≫ (uK ≫ (c ≫ a))) d).hom ≫
      bb ◁ ((Iso.refl (ai ≫ (kU ≫ (bb ≫ pW))) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso τR.symm (bb ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p ≫ bb) (whiskerRightIso εa.symm pW) ≪⊗≫
        whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso Θ (a ≫ pW)) ≪⊗≫
        whiskerLeftIso (ai ≫ xM) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerRightIso zMi.symm (a ≫ q' ≫ c ≫ a ≫ pW) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso εa (q' ≫ c ≫ a ≫ pW)) ≪⊗≫
        whiskerLeftIso (mW ≫ q' ≫ c) zP.symm ≪⊗≫
        whiskerLeftIso (mW ≫ q') (whiskerRightIso ncP.symm a) ≪⊗≫
        whiskerLeftIso mW (whiskerRightIso τL (c ≫ a)) ≪⊗≫
        Iso.refl (mW ≫ (uK ≫ (c ≫ a)))).inv ▷ d) ≫
      bb ◁ (Iso.refl ((ai ≫ (kU ≫ (bb ≫ pW))) ≫ d) ≪⊗≫
        whiskerLeftIso (ai ≫ kU ≫ bb) nP ≪⊗≫
        whiskerLeftIso (ai ≫ kU) (whiskerRightIso νX pP) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso τR.symm pP) ≪⊗≫
        Iso.refl (ai ≫ (xM ≫ (p ≫ pP)))).hom := by
  have hc' : (𝟙 (p' ≫ a ≫ d) ⊗≫ (p' ≫ a) ◁ (νq.inv ▷ (d)) ⊗≫ (p' ≫ a ≫ q') ◁ (n₁.hom) ⊗≫ Θ.inv ▷ (p) ⊗≫ 𝟙 (bb ≫ ai ≫ p)) =
      (𝟙 (p' ≫ a ≫ d) ⊗≫ (p') ◁ (νX'.inv ▷ (a ≫ d)) ⊗≫ n₂.hom ▷ (c ≫ a ≫ d) ⊗≫ (bb) ◁ (εa.inv ▷ (q' ≫ c ≫ a ≫ d)) ⊗≫ (bb ≫ ai) ◁ (νp.inv ▷ (a ≫ q' ≫ c ≫ a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (Θ.inv ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.hom ▷ (d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νX.hom) ⊗≫ 𝟙 (bb ≫ ai ≫ p)) := by
    have h := congrArg Iso.inv hcore
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_inv,
      BicategoricalCoherence.iso] at h
    calc _ = _ := by bicategory
      _ = _ := h
      _ = _ := by bicategory
  rw [corebox_lhs zP nP iM zM νq wM n₁ nM Θ nbM zMi hΘ, corebox_rhs zP nP Θ νX' nXP n₂ nbM τL νX τR εa νp zMi ncP hP, hc']

end Cattrace.SXCoreBoxAbstract
