import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The local squares (σ2), (σ1), (σ4) of the swap square (A-σ), abstractly: three lemmas in an arbitrary bicategory

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD,
2026-12-02). One letter per 1-cell and per 2-isomorphism; each hypothesis is the shape of an instance of the landed composition
axiom of the braiding or of the unfolding of a landed definition. The declarations stand in the namespace
`Cattrace.USigmaAbstract`. Each lemma has one application: `sigma2Square`, `sigma1Square`, `sigma4Square` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma2`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma1`,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma4` — the box square, the head square and the tail square of (A-σ), the square that
compares the mirror swap with the lower swap at the braided events.

* `sigma2_abs` — (σ2). A 2-isomorphism `N : U ⊙ b3 ≅ b1 ⊙ V` whose inverse is given twice: through `A1 : U ≅ X2 ⊙ bbS`,
  `A1' : V ≅ X1 ⊙ bbR` and the squares `n1`, `nbb` (`h1`), and through `A2 : U ≅ DS ⊙ X2'`, `A2' : V ≅ DR ⊙ X1'` and the squares `nDS`,
  `n2'` (`h2`). With `boxS = A1⁻¹ ; A2` and `boxR = A1'⁻¹ ; A2'` (`hboxS`, `hboxR`) the conclusion is
  `n1⁻¹ ▷ bbR ; X2 ◁ nbb⁻¹ ; boxS ▷ b3 = b1 ◁ boxR ; nDS⁻¹ ▷ X1' ; DS ◁ n2'⁻¹`, 2-cells `b1 ⊙ X1 ⊙ bbR ⟹ DS ⊙ X2' ⊙ b3`. No interchange.
  In the application `N` is the pseudonaturality square of the braiding at the two composites `(U_{S'} ⊗ N) ⊙ b_{S',R}`,
  `(U_{R'} ⊗ M) ⊙ b_{R',S}`, the `A` are tensorators (the second pair with the squares of the braiding at the boxes), and `boxS`,
  `boxR` are the two box transports `neckBoxes`.
* `sigma1_abs` — (σ1). Given `βi : β ≅ 𝟙`, `υh : ρ' ≅ lam'`, squares `nC`, `nCh`, `nDS`, merges `srcR : Cc ⊙ DR ≅ Ch`,
  `srcS : Cc' ⊙ DS ≅ Ch'`, and cells `s1m`, `s1h` that are `βi⁻¹` inserted and then `nC⁻¹`, resp. `nCh⁻¹` (`hs1m`, `hs1h`), with `nCh⁻¹`
  split through the merges into `nC⁻¹` and `nDS⁻¹` (`hcomp`): `s1m ▷ DR ; (ρ' ⊙ Cc') ◁ nDS⁻¹ ; ρ' ◁ (srcS ▷ b6) ; υh ▷ (Ch' ⊙ b6) =
  ρ' ◁ srcR ; υh ▷ Ch ; s1h`, 2-cells `ρ' ⊙ Cc ⊙ DR ⟹ lam' ⊙ Ch' ⊙ b6`. Two interchanges. In the application `β = b_{I,I}` with
  `βi = braidUnitBetaIso`, `ρ'`, `lam'` are the inverse unitors `R•_I`, `L•_I`, `Cc`, `Cc'` the pairs of sources and `Ch`, `Ch'` the pairs
  of braided sources, `DR`, `DS` the pairs of pair braidings, `b1`, `b6` block braidings.
* `sigma4_abs` — (σ4), the mirror of (σ1) at the sinks. Given `βi : β ≅ 𝟙`, `υt : l ≅ r`, squares `nDD`, `nE`, `nEh`, merges
  `snkR : DS ⊙ ES ≅ EhS`, `snkS : DR ⊙ ER ≅ EhR`, and cells `s4m`, `s4h` that are `nE⁻¹`, resp. `nEh⁻¹`, and then `βi` removed (`hs4m`,
  `hs4h`), with `nEh⁻¹` split through the merges into `nDD⁻¹` and `nE⁻¹` (`hcomp`): `nDD⁻¹ ▷ (ES ⊙ r) ; DR ◁ s4m ; snkS ▷ r ; EhR ◁ υt⁻¹ =
  b4 ◁ (snkR ▷ r) ; (b4 ⊙ EhS) ◁ υt⁻¹ ; s4h`, 2-cells `b4 ⊙ DS ⊙ ES ⊙ r ⟹ EhR ⊙ l`. Two interchanges. In the application `l`, `r` are the
  unitors `L_I`, `R_I` with `υt = unitorsAgreeIso`, `ES`, `ER` the pairs of sinks and `EhS`, `EhR` the pairs of braided sinks.

**Source.** No document states them; they are the bookkeeping of the three squares, separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.USigmaAbstract

/-- **(σ2), abstractly.** `N : U ⊙ b3 ≅ b1 ⊙ V` decomposed through `(A1, A1')` (`h1`) and through `(A2, A2')` (`h2`). -/
theorem sigma2_abs {C : Type u} [Bicategory.{w, v} C] {q₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ : C}
    {b1 : q₀ ⟶ q₁} {X1 : q₁ ⟶ q₂} {bbR : q₂ ⟶ q₃} {X2 : q₀ ⟶ q₄} {b2 : q₄ ⟶ q₂} {bbS : q₄ ⟶ q₅} {b3 : q₅ ⟶ q₃}
    {DS : q₀ ⟶ q₆} {X2' : q₆ ⟶ q₅} {DR : q₁ ⟶ q₇} {X1' : q₇ ⟶ q₃} {b6 : q₆ ⟶ q₇} {U : q₀ ⟶ q₅} {V : q₁ ⟶ q₃}
    (N : U ≫ b3 ≅ b1 ≫ V) (A1 : U ≅ X2 ≫ bbS) (A1' : V ≅ X1 ≫ bbR) (A2 : U ≅ DS ≫ X2') (A2' : V ≅ DR ≫ X1')
    (n1 : X2 ≫ b2 ≅ b1 ≫ X1) (nbb : bbS ≫ b3 ≅ b2 ≫ bbR) (nDS : DS ≫ b6 ≅ b1 ≫ DR) (n2' : X2' ≫ b3 ≅ b6 ≫ X1')
    (h1 : N.inv = 𝟙 _ ⊗≫ b1 ◁ A1'.hom ⊗≫ n1.inv ▷ bbR ⊗≫ X2 ◁ nbb.inv ⊗≫ A1.inv ▷ b3 ⊗≫ 𝟙 (U ≫ b3))
    (h2 : N.inv = 𝟙 _ ⊗≫ b1 ◁ A2'.hom ⊗≫ nDS.inv ▷ X1' ⊗≫ DS ◁ n2'.inv ⊗≫ A2.inv ▷ b3 ⊗≫ 𝟙 (U ≫ b3))
    (boxS : X2 ≫ bbS ≅ DS ≫ X2') (boxR : X1 ≫ bbR ≅ DR ≫ X1')
    (hboxS : boxS.hom = A1.inv ≫ A2.hom) (hboxR : boxR.hom = A1'.inv ≫ A2'.hom) :
    𝟙 (b1 ≫ X1 ≫ bbR) ⊗≫ n1.inv ▷ bbR ⊗≫ X2 ◁ nbb.inv ⊗≫ boxS.hom ▷ b3 ⊗≫ 𝟙 (DS ≫ X2' ≫ b3) =
      𝟙 (b1 ≫ X1 ≫ bbR) ⊗≫ b1 ◁ boxR.hom ⊗≫ nDS.inv ▷ X1' ⊗≫ DS ◁ n2'.inv ⊗≫
        𝟙 (DS ≫ X2' ≫ b3) := by
  rw [hboxS, hboxR]
  calc _ = 𝟙 (b1 ≫ X1 ≫ bbR) ⊗≫ b1 ◁ (A1'.inv ≫ A1'.hom) ⊗≫ n1.inv ▷ bbR ⊗≫ X2 ◁ nbb.inv ⊗≫
        (A1.inv ≫ A2.hom) ▷ b3 ⊗≫ 𝟙 (DS ≫ X2' ≫ b3) := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = 𝟙 (b1 ≫ X1 ≫ bbR) ⊗≫ b1 ◁ A1'.inv ⊗≫
        (𝟙 (b1 ≫ V) ⊗≫ b1 ◁ A1'.hom ⊗≫ n1.inv ▷ bbR ⊗≫ X2 ◁ nbb.inv ⊗≫ A1.inv ▷ b3 ⊗≫ 𝟙 (U ≫ b3)) ⊗≫
        A2.hom ▷ b3 ⊗≫ 𝟙 (DS ≫ X2' ≫ b3) := by
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (b1 ≫ X1 ≫ bbR) ⊗≫ b1 ◁ A1'.inv ⊗≫
        (𝟙 (b1 ≫ V) ⊗≫ b1 ◁ A2'.hom ⊗≫ nDS.inv ▷ X1' ⊗≫ DS ◁ n2'.inv ⊗≫ A2.inv ▷ b3 ⊗≫ 𝟙 (U ≫ b3)) ⊗≫
        A2.hom ▷ b3 ⊗≫ 𝟙 (DS ≫ X2' ≫ b3) := by
        rw [← h1, h2]
    _ = 𝟙 (b1 ≫ X1 ≫ bbR) ⊗≫ b1 ◁ (A1'.inv ≫ A2'.hom) ⊗≫ nDS.inv ▷ X1' ⊗≫ DS ◁ n2'.inv ⊗≫
        (A2.inv ≫ A2.hom) ▷ b3 ⊗≫ 𝟙 (DS ≫ X2' ≫ b3) := by
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **(σ1), abstractly.** The head square: `s1m` (insert `β`, slide it past the sources), the connecting slide `nDS⁻¹`, the merge
`srcS`, then `υh`, against the merge `srcR`, `υh`, then `s1h`. -/
theorem sigma1_abs {C : Type u} [Bicategory.{w, v} C] {z z₁ q₀ q₁ q₆ q₇ : C}
    {ρ' lam' : z ⟶ z₁} {β : z₁ ⟶ z₁} {Cc : z₁ ⟶ q₁} {Cc' : z₁ ⟶ q₀} {b1 : q₀ ⟶ q₁} {DR : q₁ ⟶ q₇} {DS : q₀ ⟶ q₆}
    {b6 : q₆ ⟶ q₇} {Ch : z₁ ⟶ q₇} {Ch' : z₁ ⟶ q₆}
    (βi : β ≅ 𝟙 z₁) (υh : ρ' ≅ lam') (nC : Cc' ≫ b1 ≅ β ≫ Cc) (nCh : Ch' ≫ b6 ≅ β ≫ Ch) (nDS : DS ≫ b6 ≅ b1 ≫ DR)
    (srcR : Cc ≫ DR ≅ Ch) (srcS : Cc' ≫ DS ≅ Ch')
    (s1m : ρ' ≫ Cc ≅ ρ' ≫ Cc' ≫ b1) (s1h : lam' ≫ Ch ≅ lam' ≫ Ch' ≫ b6)
    (hs1m : s1m.hom = 𝟙 _ ⊗≫ ρ' ◁ (βi.inv ▷ Cc) ⊗≫ ρ' ◁ nC.inv ⊗≫ 𝟙 (ρ' ≫ Cc' ≫ b1))
    (hs1h : s1h.hom = 𝟙 _ ⊗≫ lam' ◁ (βi.inv ▷ Ch) ⊗≫ lam' ◁ nCh.inv ⊗≫ 𝟙 (lam' ≫ Ch' ≫ b6))
    (hcomp : nCh.inv = 𝟙 _ ⊗≫ β ◁ srcR.inv ⊗≫ nC.inv ▷ DR ⊗≫ Cc' ◁ nDS.inv ⊗≫ srcS.hom ▷ b6 ⊗≫ 𝟙 (Ch' ≫ b6)) :
    𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ s1m.hom ▷ DR ⊗≫ (ρ' ≫ Cc') ◁ nDS.inv ⊗≫ ρ' ◁ (srcS.hom ▷ b6) ⊗≫ υh.hom ▷ (Ch' ≫ b6) ⊗≫
        𝟙 (lam' ≫ Ch' ≫ b6) =
      𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ ρ' ◁ srcR.hom ⊗≫ υh.hom ▷ Ch ⊗≫ s1h.hom ⊗≫ 𝟙 (lam' ≫ Ch' ≫ b6) := by
  obtain ⟨W, hW⟩ : ∃ W : Ch ⟶ Ch' ≫ b6, W = 𝟙 _ ⊗≫ βi.inv ▷ Ch ⊗≫ nCh.inv ⊗≫ 𝟙 (Ch' ≫ b6) := ⟨_, rfl⟩
  have hK : 𝟙 (β ≫ Cc ≫ DR) ⊗≫ nC.inv ▷ DR ⊗≫ Cc' ◁ nDS.inv ⊗≫ srcS.hom ▷ b6 ⊗≫ 𝟙 (Ch' ≫ b6) =
      𝟙 (β ≫ Cc ≫ DR) ⊗≫ β ◁ srcR.hom ⊗≫ nCh.inv ⊗≫ 𝟙 (Ch' ≫ b6) := by
    calc _ = 𝟙 (β ≫ Cc ≫ DR) ⊗≫ β ◁ (srcR.hom ≫ srcR.inv) ⊗≫ nC.inv ▷ DR ⊗≫ Cc' ◁ nDS.inv ⊗≫ srcS.hom ▷ b6 ⊗≫
          𝟙 (Ch' ≫ b6) := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = _ := by
          rw [hcomp]
          simp only [whiskerLeft_comp]
          bicategory
  calc _ = 𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ ρ' ◁ (βi.inv ▷ (Cc ≫ DR)) ⊗≫
        ρ' ◁ (𝟙 (β ≫ Cc ≫ DR) ⊗≫ nC.inv ▷ DR ⊗≫ Cc' ◁ nDS.inv ⊗≫ srcS.hom ▷ b6 ⊗≫ 𝟙 (Ch' ≫ b6)) ⊗≫
        υh.hom ▷ (Ch' ≫ b6) ⊗≫ 𝟙 (lam' ≫ Ch' ≫ b6) := by
        rw [hs1m]
        bicategory
    _ = 𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ ρ' ◁ (βi.inv ▷ (Cc ≫ DR) ≫ β ◁ srcR.hom) ⊗≫ ρ' ◁ nCh.inv ⊗≫ υh.hom ▷ (Ch' ≫ b6) ⊗≫
        𝟙 (lam' ≫ Ch' ≫ b6) := by
        rw [hK]
        bicategory
    _ = 𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ ρ' ◁ (𝟙 z₁ ◁ srcR.hom ≫ βi.inv ▷ Ch) ⊗≫ ρ' ◁ nCh.inv ⊗≫ υh.hom ▷ (Ch' ≫ b6) ⊗≫
        𝟙 (lam' ≫ Ch' ≫ b6) := by
        rw [← whisker_exchange]
    _ = 𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ ρ' ◁ srcR.hom ⊗≫ (ρ' ◁ W ≫ υh.hom ▷ (Ch' ≫ b6)) ⊗≫ 𝟙 (lam' ≫ Ch' ≫ b6) := by
        rw [hW]
        bicategory
    _ = 𝟙 (ρ' ≫ Cc ≫ DR) ⊗≫ ρ' ◁ srcR.hom ⊗≫ (υh.hom ▷ Ch ≫ lam' ◁ W) ⊗≫ 𝟙 (lam' ≫ Ch' ≫ b6) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hW, hs1h]
        bicategory

/-- **(σ4), abstractly.** The tail square: the connecting slide `nDD⁻¹`, `s4m` (slide the crossing past the sinks, remove `β`), the
merge `snkS`, then `υt⁻¹`, against the merge `snkR`, `υt⁻¹`, then `s4h`. -/
theorem sigma4_abs {C : Type u} [Bicategory.{w, v} C] {q₀ q₁ q₆ q₇ z₁ z : C}
    {b4 : q₁ ⟶ q₀} {DS : q₀ ⟶ q₆} {ES : q₆ ⟶ z₁} {r l : z₁ ⟶ z} {DR : q₁ ⟶ q₇} {b5 : q₇ ⟶ q₆} {ER : q₇ ⟶ z₁}
    {EhS : q₀ ⟶ z₁} {EhR : q₁ ⟶ z₁} {β : z₁ ⟶ z₁}
    (βi : β ≅ 𝟙 z₁) (υt : l ≅ r) (nDD : DR ≫ b5 ≅ b4 ≫ DS) (nE : ER ≫ β ≅ b5 ≫ ES) (nEh : EhR ≫ β ≅ b4 ≫ EhS)
    (snkR : DS ≫ ES ≅ EhS) (snkS : DR ≫ ER ≅ EhR)
    (s4m : b5 ≫ ES ≫ r ≅ ER ≫ r) (s4h : b4 ≫ EhS ≫ l ≅ EhR ≫ l)
    (hs4m : s4m.hom = 𝟙 _ ⊗≫ nE.inv ▷ r ⊗≫ ER ◁ (βi.hom ▷ r) ⊗≫ 𝟙 (ER ≫ r))
    (hs4h : s4h.hom = 𝟙 _ ⊗≫ nEh.inv ▷ l ⊗≫ EhR ◁ (βi.hom ▷ l) ⊗≫ 𝟙 (EhR ≫ l))
    (hcomp : nEh.inv = 𝟙 _ ⊗≫ b4 ◁ snkR.inv ⊗≫ nDD.inv ▷ ES ⊗≫ DR ◁ nE.inv ⊗≫ snkS.hom ▷ β ⊗≫ 𝟙 (EhR ≫ β)) :
    𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫ nDD.inv ▷ (ES ≫ r) ⊗≫ DR ◁ s4m.hom ⊗≫ snkS.hom ▷ r ⊗≫ EhR ◁ υt.inv ⊗≫
        𝟙 (EhR ≫ l) =
      𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫ b4 ◁ (snkR.hom ▷ r) ⊗≫ (b4 ≫ EhS) ◁ υt.inv ⊗≫ s4h.hom ⊗≫ 𝟙 (EhR ≫ l) := by
  obtain ⟨Wt, hWt⟩ : ∃ Wt : b4 ≫ EhS ⟶ EhR, Wt = 𝟙 _ ⊗≫ nEh.inv ⊗≫ EhR ◁ βi.hom ⊗≫ 𝟙 EhR := ⟨_, rfl⟩
  have hK : 𝟙 (b4 ≫ DS ≫ ES) ⊗≫ nDD.inv ▷ ES ⊗≫ DR ◁ nE.inv ⊗≫ snkS.hom ▷ β ⊗≫ 𝟙 (EhR ≫ β) =
      𝟙 (b4 ≫ DS ≫ ES) ⊗≫ b4 ◁ snkR.hom ⊗≫ nEh.inv ⊗≫ 𝟙 (EhR ≫ β) := by
    calc _ = 𝟙 (b4 ≫ DS ≫ ES) ⊗≫ b4 ◁ (snkR.hom ≫ snkR.inv) ⊗≫ nDD.inv ▷ ES ⊗≫ DR ◁ nE.inv ⊗≫ snkS.hom ▷ β ⊗≫
          𝟙 (EhR ≫ β) := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = _ := by
          rw [hcomp]
          simp only [whiskerLeft_comp]
          bicategory
  calc _ = 𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫ nDD.inv ▷ (ES ≫ r) ⊗≫ DR ◁ (nE.inv ▷ r) ⊗≫
        ((DR ≫ ER) ◁ (βi.hom ▷ r) ≫ snkS.hom ▷ (𝟙 z₁ ≫ r)) ⊗≫ EhR ◁ υt.inv ⊗≫ 𝟙 (EhR ≫ l) := by
        rw [hs4m]
        bicategory
    _ = 𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫ nDD.inv ▷ (ES ≫ r) ⊗≫ DR ◁ (nE.inv ▷ r) ⊗≫
        (snkS.hom ▷ (β ≫ r) ≫ EhR ◁ (βi.hom ▷ r)) ⊗≫ EhR ◁ υt.inv ⊗≫ 𝟙 (EhR ≫ l) := by
        rw [whisker_exchange]
    _ = 𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫
        (𝟙 (b4 ≫ DS ≫ ES) ⊗≫ nDD.inv ▷ ES ⊗≫ DR ◁ nE.inv ⊗≫ snkS.hom ▷ β ⊗≫ 𝟙 (EhR ≫ β)) ▷ r ⊗≫
        EhR ◁ (βi.hom ▷ r) ⊗≫ EhR ◁ υt.inv ⊗≫ 𝟙 (EhR ≫ l) := by
        bicategory
    _ = 𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫ b4 ◁ (snkR.hom ▷ r) ⊗≫ (Wt ▷ r ≫ EhR ◁ υt.inv) ⊗≫ 𝟙 (EhR ≫ l) := by
        rw [hK, hWt]
        bicategory
    _ = 𝟙 (b4 ≫ DS ≫ ES ≫ r) ⊗≫ b4 ◁ (snkR.hom ▷ r) ⊗≫ ((b4 ≫ EhS) ◁ υt.inv ≫ Wt ▷ l) ⊗≫ 𝟙 (EhR ≫ l) := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [hWt, hs4h]
        bicategory

end Cattrace.USigmaAbstract
