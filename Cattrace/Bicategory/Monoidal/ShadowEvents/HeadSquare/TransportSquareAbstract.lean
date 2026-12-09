import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The transport square of the head square, abstractly (any bicategory; Mathlib only)

Three theorems over an ARBITRARY bicategory, proved, no `sorry` (proved by SHEAF G3 hand CA for G4, 2026-12-02). 1-cells are
letters and 2-cells are letters; the hypotheses are equations between pastings; the proofs are interchanges (`whisker_exchange`),
cancellations of inverse pairs and coherence. No monoidal structure enters. The pattern is that of
`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.CutAbstract`.

How the letters are read in the application (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`): `b`, `b'`,
`bm`, `b0`, `b1`, `b3` are braidings `b_{Z,−}` at a fixed 0-cell `Z`; the letters `l…`, `L…` are 1-cells `U_Z ⊗ f` and the letters `r…`,
`R…` are the 1-cells `f ⊗ U_Z`; an isomorphism `β : l ⊙ bm ≅ b ⊙ r` is the pseudonaturality square of the braiding at `(U_Z, f)`, and its
inverse carries the strand `Z` BACK across `f`. A CARRY DATUM of a 1-cell is: a split of its `L`-letter, a split of its `R`-letter and
a cell `Γ`, such that the back-carry followed by the first split is the second split followed by `Γ`.

* `step_abs` — a carry datum extends by one letter in front. HYPOTHESES: `hc` — the back-carry `βY⁻¹` across a composite, followed
  by the split `tL⁻¹`, is the split `tR⁻¹`, the back-carry `β⁻¹` across the first letter and the back-carry `βZ⁻¹` across the rest;
  `hZ` — the back-carry `βZ⁻¹` followed by a further split `SL` is a split `SR` followed by a cell `Γ`. CONCLUSION: `βY⁻¹` followed by
  `tL⁻¹ ; l ◁ SL` is `tR⁻¹ ; r ◁ SR` followed by `β⁻¹` and `l ◁ Γ`. One interchange (`SR` against `β⁻¹`).
* `final_abs` — the transport square. HYPOTHESES: `hN1` — the back-carry `βX⁻¹` is the back-carry `βX'⁻¹` between two isomorphisms
  `trφ` and `tlφ⁻¹`; `hD` — a carry datum of `X'`: `βX'⁻¹` followed by a split `SL` is a split `SR`, the back-carry `β1⁻¹`, a cell `Γ23`
  and the inverse of an isomorphism `k14`; `hC1` — a cell `K` followed by a merge `mN` is `tlφ` followed by `SL`; `hBNeq` — a cell
  `hBN` is `trφ` followed by `SR`. CONCLUSION: `βX⁻¹`, `K`, `k14`, `mN` compose to `hBN`, `β1⁻¹`, `Γ23`. One interchange (`mN` against
  `k14`), two cancellations (`tlφ⁻¹ ; tlφ` and `k14⁻¹ ; k14`).
* `letters_abs` — HYPOTHESES: `hOuter` — a 2-cell `φL` followed by a split `sL` is a split `dA`, a cell `Λπ` and a cell `Ec`; `hP1` —
  `Λπ` between the isomorphisms `uA` and `tA⁻¹` is a cell `ΛT` followed by a cell `Λ11`; `hP2` — `ΛT` between the isomorphisms `uE` and
  `tE⁻¹` is a cell `Λ9` followed by a cell `Λ10`. CONCLUSION: `φL`, `sL` and the two tail splits `tA⁻¹`, `tE⁻¹` compose to `dA`, the two
  splits `uA⁻¹`, `uE⁻¹` and the cells `Λ9`, `Λ10`, `Λ11`, `Ec`, each whiskered by the letters it does not touch. Two interchanges (the
  tail splits pass `Ec` and `Λ11`).

**The class.** `{C : Type u} [Bicategory.{w, v} C]` only; the module imports Mathlib and nothing of the library.

**The consumers.** `step_abs` and `final_abs`: `headTransportSquare_datum` and `headTransportSquare`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`). `letters_abs`: `headTransportSquare_letters`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquareBox`). There the hypotheses are closed by the theorems of
`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareCarry` (the back-carry at a composite and along a 2-cell) and
of `Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareLetters` (a box passing a word under `X ⊗ −`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.HeadTransportSquareAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **A carry datum extends by one letter in front.** -/
theorem step_abs {p q p₁ q₁ p' q' : C} {b : p ⟶ q} {l : p ⟶ p₁} {r : q ⟶ q₁} {bm : p₁ ⟶ q₁} {LZ : p₁ ⟶ p'} {RZ : q₁ ⟶ q'}
    {b' : p' ⟶ q'} {LY : p ⟶ p'} {RY : q ⟶ q'} {LL : p₁ ⟶ p'} {RR : q₁ ⟶ q'}
    (βY : LY ≫ b' ≅ b ≫ RY) (β : l ≫ bm ≅ b ≫ r) (βZ : LZ ≫ b' ≅ bm ≫ RZ) (tL : l ≫ LZ ≅ LY) (tR : r ≫ RZ ≅ RY)
    (SL : LZ ⟶ LL) (SR : RZ ⟶ RR) (Γ : bm ≫ RR ⟶ LL ≫ b')
    (hc : βY.inv ≫ tL.inv ▷ b' = b ◁ tR.inv ⊗≫ β.inv ▷ RZ ⊗≫ l ◁ βZ.inv ⊗≫ 𝟙 ((l ≫ LZ) ≫ b'))
    (hZ : βZ.inv ≫ SL ▷ b' = bm ◁ SR ≫ Γ) :
    βY.inv ≫ (tL.inv ≫ l ◁ SL) ▷ b' =
      b ◁ (tR.inv ≫ r ◁ SR) ≫ (𝟙 (b ≫ r ≫ RR) ⊗≫ β.inv ▷ RR ⊗≫ l ◁ Γ ⊗≫ 𝟙 ((l ≫ LL) ≫ b')) := by
  calc βY.inv ≫ (tL.inv ≫ l ◁ SL) ▷ b'
      = (βY.inv ≫ tL.inv ▷ b') ⊗≫ l ◁ SL ▷ b' ⊗≫ 𝟙 ((l ≫ LL) ≫ b') := by bicategory
    _ = (b ◁ tR.inv ⊗≫ β.inv ▷ RZ ⊗≫ l ◁ βZ.inv ⊗≫ 𝟙 ((l ≫ LZ) ≫ b')) ⊗≫ l ◁ SL ▷ b' ⊗≫ 𝟙 ((l ≫ LL) ≫ b') := by rw [hc]
    _ = b ◁ tR.inv ⊗≫ β.inv ▷ RZ ⊗≫ l ◁ (βZ.inv ≫ SL ▷ b') ⊗≫ 𝟙 ((l ≫ LL) ≫ b') := by bicategory
    _ = b ◁ tR.inv ⊗≫ β.inv ▷ RZ ⊗≫ l ◁ (bm ◁ SR ≫ Γ) ⊗≫ 𝟙 ((l ≫ LL) ≫ b') := by rw [hZ]
    _ = b ◁ tR.inv ⊗≫ (β.inv ▷ RZ ≫ (l ≫ bm) ◁ SR) ⊗≫ l ◁ Γ ⊗≫ 𝟙 ((l ≫ LL) ≫ b') := by bicategory
    _ = b ◁ tR.inv ⊗≫ ((b ≫ r) ◁ SR ≫ β.inv ▷ RR) ⊗≫ l ◁ Γ ⊗≫ 𝟙 ((l ≫ LL) ≫ b') := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **The transport square, abstractly.** -/
theorem final_abs {p q p₁ q₁ p₃ q₃ : C} {b0 : p ⟶ q} {LX LX' : p ⟶ p} {RX RX' : q ⟶ q} {l1 : p ⟶ p₁} {r1 : q ⟶ q₁}
    {b1 : p₁ ⟶ q₁} {l23 : p₁ ⟶ p₃} {r23 : q₁ ⟶ q₃} {b3 : p₃ ⟶ q₃} {lW : p₃ ⟶ p} {rW : q₃ ⟶ q} {F : p ⟶ p₃}
    (βX : LX ≫ b0 ≅ b0 ≫ RX) (βX' : LX' ≫ b0 ≅ b0 ≫ RX') (β1 : l1 ≫ b1 ≅ b0 ≫ r1) (tlφ : LX ≅ LX') (trφ : RX ≅ RX')
    (SL : LX' ⟶ l1 ≫ l23 ≫ lW) (SR : RX' ⟶ r1 ≫ r23 ≫ rW) (Γ23 : b1 ≫ r23 ⟶ l23 ≫ b3) (k14 : lW ≫ b0 ≅ b3 ≫ rW)
    (K : LX ⟶ F ≫ lW) (mN : F ⟶ l1 ≫ l23) (hBN : RX ⟶ r1 ≫ r23 ≫ rW)
    (hN1 : βX.inv = b0 ◁ trφ.hom ≫ βX'.inv ≫ tlφ.inv ▷ b0)
    (hD : βX'.inv ≫ SL ▷ b0 =
      b0 ◁ SR ⊗≫ β1.inv ▷ (r23 ≫ rW) ⊗≫ l1 ◁ Γ23 ▷ rW ⊗≫ (l1 ≫ l23) ◁ k14.inv ⊗≫ 𝟙 ((l1 ≫ l23 ≫ lW) ≫ b0))
    (hC1 : K ⊗≫ mN ▷ lW ⊗≫ 𝟙 (l1 ≫ l23 ≫ lW) = tlφ.hom ≫ SL)
    (hBNeq : hBN = trφ.hom ≫ SR) :
    βX.inv ≫ K ▷ b0 ⊗≫ F ◁ k14.hom ⊗≫ mN ▷ (b3 ≫ rW) ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) =
      b0 ◁ hBN ⊗≫ β1.inv ▷ (r23 ≫ rW) ⊗≫ l1 ◁ Γ23 ▷ rW ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by
  calc βX.inv ≫ K ▷ b0 ⊗≫ F ◁ k14.hom ⊗≫ mN ▷ (b3 ≫ rW) ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW)
      = βX.inv ≫ K ▷ b0 ⊗≫ (F ◁ k14.hom ≫ mN ▷ (b3 ≫ rW)) ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by bicategory
    _ = βX.inv ≫ K ▷ b0 ⊗≫ (mN ▷ (lW ≫ b0) ≫ (l1 ≫ l23) ◁ k14.hom) ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by rw [whisker_exchange]
    _ = βX.inv ≫ (K ⊗≫ mN ▷ lW ⊗≫ 𝟙 (l1 ≫ l23 ≫ lW)) ▷ b0 ⊗≫ (l1 ≫ l23) ◁ k14.hom ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by
        bicategory
    _ = (b0 ◁ trφ.hom ≫ βX'.inv ≫ tlφ.inv ▷ b0) ≫ (tlφ.hom ≫ SL) ▷ b0 ⊗≫ (l1 ≫ l23) ◁ k14.hom ⊗≫
          𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by rw [hC1, hN1]
    _ = b0 ◁ trφ.hom ≫ βX'.inv ≫ (tlφ.inv ≫ tlφ.hom) ▷ b0 ≫ SL ▷ b0 ⊗≫ (l1 ≫ l23) ◁ k14.hom ⊗≫
          𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by bicategory
    _ = b0 ◁ trφ.hom ≫ (βX'.inv ≫ SL ▷ b0) ⊗≫ (l1 ≫ l23) ◁ k14.hom ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = b0 ◁ trφ.hom ≫
          (b0 ◁ SR ⊗≫ β1.inv ▷ (r23 ≫ rW) ⊗≫ l1 ◁ Γ23 ▷ rW ⊗≫ (l1 ≫ l23) ◁ k14.inv ⊗≫ 𝟙 ((l1 ≫ l23 ≫ lW) ≫ b0)) ⊗≫
          (l1 ≫ l23) ◁ k14.hom ⊗≫ 𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by rw [hD]
    _ = b0 ◁ (trφ.hom ≫ SR) ⊗≫ β1.inv ▷ (r23 ≫ rW) ⊗≫ l1 ◁ Γ23 ▷ rW ⊗≫ (l1 ≫ l23) ◁ (k14.inv ≫ k14.hom) ⊗≫
          𝟙 (l1 ≫ l23 ≫ b3 ≫ rW) := by bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, ← hBNeq]
        bicategory

/-- **The L-side identity in letters, abstractly.** -/
theorem letters_abs {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ : C} {Lm : o₀ ⟶ o₁} {Lρ : o₁ ⟶ o₂} {Ls : o₂ ⟶ o₃} {LT₂ : o₃ ⟶ o₄}
    {Ln : o₄ ⟶ o₅} {Ln₃ : o₃ ⟶ o₆} {LW : o₆ ⟶ o₅} {Lσ : o₂ ⟶ o₆} {La : o₃ ⟶ o₇} {LT₃ : o₇ ⟶ o₄} {Ln₂ : o₇ ⟶ o₈} {LG : o₈ ⟶ o₅}
    {La' : o₆ ⟶ o₈} {Le : o₇ ⟶ o₉} {Ll : o₉ ⟶ o₄} {Ln₁ : o₉ ⟶ o₁₀} {Ll' : o₁₀ ⟶ o₅} {Le' : o₈ ⟶ o₁₀} {LX LX' : o₀ ⟶ o₅}
    (φL : LX ⟶ LX') (sL : LX' ⟶ Lm ≫ Lρ ≫ Lσ ≫ LW) (dA : LX ⟶ Lm ≫ (Lρ ≫ Ls ≫ LT₂) ≫ Ln)
    (Λπ : LT₂ ≫ Ln ⟶ Ln₃ ≫ LW) (Ec : Ls ≫ Ln₃ ⟶ Lσ)
    (uA : La ≫ LT₃ ≅ LT₂) (tA : La' ≫ LG ≅ LW) (ΛT : LT₃ ≫ Ln ⟶ Ln₂ ≫ LG) (Λ11 : La ≫ Ln₂ ⟶ Ln₃ ≫ La')
    (uE : Le ≫ Ll ≅ LT₃) (tE : Le' ≫ Ll' ≅ LG) (Λ9 : Ll ≫ Ln ⟶ Ln₁ ≫ Ll') (Λ10 : Le ≫ Ln₁ ⟶ Ln₂ ≫ Le')
    (hOuter : φL ≫ sL = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ Λπ ⊗≫ (Lm ≫ Lρ) ◁ Ec ▷ LW ⊗≫ 𝟙 (Lm ≫ Lρ ≫ Lσ ≫ LW))
    (hP1 : uA.hom ▷ Ln ≫ Λπ ≫ Ln₃ ◁ tA.inv =
      (α_ La LT₃ Ln).hom ≫ La ◁ ΛT ≫ (α_ La Ln₂ LG).inv ≫ Λ11 ▷ LG ≫ (α_ Ln₃ La' LG).hom)
    (hP2 : uE.hom ▷ Ln ≫ ΛT ≫ Ln₂ ◁ tE.inv =
      (α_ Le Ll Ln).hom ≫ Le ◁ Λ9 ≫ (α_ Le Ln₁ Ll').inv ≫ Λ10 ▷ Ll' ≫ (α_ Ln₂ Le' Ll').hom) :
    φL ≫ sL ⊗≫ (Lm ≫ Lρ ≫ Lσ) ◁ (tA.inv ≫ La' ◁ tE.inv) ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') =
      dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ (uA.inv ≫ La ◁ uE.inv) ▷ Ln ⊗≫ (Lm ≫ Lρ ≫ Ls ≫ La ≫ Le) ◁ Λ9 ⊗≫
        (Lm ≫ Lρ ≫ Ls ≫ La) ◁ Λ10 ▷ Ll' ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ Λ11 ▷ (Le' ≫ Ll') ⊗≫ (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫
        𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by
  have hΛπ : Λπ ≫ Ln₃ ◁ tA.inv =
      uA.inv ▷ Ln ≫ (α_ La LT₃ Ln).hom ≫ La ◁ ΛT ≫ (α_ La Ln₂ LG).inv ≫ Λ11 ▷ LG ≫ (α_ Ln₃ La' LG).hom := by
    rw [← hP1, inv_hom_whiskerRight_assoc]
  have hΛT : ΛT ≫ Ln₂ ◁ tE.inv =
      uE.inv ▷ Ln ≫ (α_ Le Ll Ln).hom ≫ Le ◁ Λ9 ≫ (α_ Le Ln₁ Ll').inv ≫ Λ10 ▷ Ll' ≫ (α_ Ln₂ Le' Ll').hom := by
    rw [← hP2, inv_hom_whiskerRight_assoc]
  obtain ⟨V, hV⟩ : ∃ V : LW ⟶ La' ≫ Le' ≫ Ll', V = tA.inv ≫ La' ◁ tE.inv := ⟨_, rfl⟩
  rw [← hV]
  calc φL ≫ sL ⊗≫ (Lm ≫ Lρ ≫ Lσ) ◁ V ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll')
      = (φL ≫ sL) ⊗≫ (Lm ≫ Lρ ≫ Lσ) ◁ V ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by bicategory
    _ = (dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ Λπ ⊗≫ (Lm ≫ Lρ) ◁ Ec ▷ LW ⊗≫ 𝟙 (Lm ≫ Lρ ≫ Lσ ≫ LW)) ⊗≫ (Lm ≫ Lρ ≫ Lσ) ◁ V ⊗≫
          𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by rw [hOuter]
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ Λπ ⊗≫ (Lm ≫ Lρ) ◁ (Ec ▷ LW ≫ Lσ ◁ V) ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by
        bicategory
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ Λπ ⊗≫ (Lm ≫ Lρ) ◁ ((Ls ≫ Ln₃) ◁ V ≫ Ec ▷ (La' ≫ Le' ≫ Ll')) ⊗≫
          𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by rw [← whisker_exchange]
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁ ((Λπ ≫ Ln₃ ◁ tA.inv) ⊗≫ (Ln₃ ≫ La') ◁ tE.inv ⊗≫ 𝟙 (Ln₃ ≫ La' ≫ Le' ≫ Ll')) ⊗≫
          (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by
        rw [hV]
        bicategory
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁
            ((uA.inv ▷ Ln ≫ (α_ La LT₃ Ln).hom ≫ La ◁ ΛT ≫ (α_ La Ln₂ LG).inv ≫ Λ11 ▷ LG ≫ (α_ Ln₃ La' LG).hom) ⊗≫
              (Ln₃ ≫ La') ◁ tE.inv ⊗≫ 𝟙 (Ln₃ ≫ La' ≫ Le' ≫ Ll')) ⊗≫
          (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by rw [hΛπ]
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁
            (uA.inv ▷ Ln ⊗≫ La ◁ ΛT ⊗≫ (Λ11 ▷ LG ≫ (Ln₃ ≫ La') ◁ tE.inv) ⊗≫ 𝟙 (Ln₃ ≫ La' ≫ Le' ≫ Ll')) ⊗≫
          (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by bicategory
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁
            (uA.inv ▷ Ln ⊗≫ La ◁ ΛT ⊗≫ ((La ≫ Ln₂) ◁ tE.inv ≫ Λ11 ▷ (Le' ≫ Ll')) ⊗≫ 𝟙 (Ln₃ ≫ La' ≫ Le' ≫ Ll')) ⊗≫
          (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by rw [← whisker_exchange]
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁
            (uA.inv ▷ Ln ⊗≫ La ◁ (ΛT ≫ Ln₂ ◁ tE.inv) ⊗≫ Λ11 ▷ (Le' ≫ Ll') ⊗≫ 𝟙 (Ln₃ ≫ La' ≫ Le' ≫ Ll')) ⊗≫
          (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by bicategory
    _ = dA ⊗≫ (Lm ≫ Lρ ≫ Ls) ◁
            (uA.inv ▷ Ln ⊗≫
              La ◁ (uE.inv ▷ Ln ≫ (α_ Le Ll Ln).hom ≫ Le ◁ Λ9 ≫ (α_ Le Ln₁ Ll').inv ≫ Λ10 ▷ Ll' ≫ (α_ Ln₂ Le' Ll').hom) ⊗≫
              Λ11 ▷ (Le' ≫ Ll') ⊗≫ 𝟙 (Ln₃ ≫ La' ≫ Le' ≫ Ll')) ⊗≫
          (Lm ≫ Lρ) ◁ Ec ▷ (La' ≫ Le' ≫ Ll') ⊗≫ 𝟙 (Lm ≫ (Lρ ≫ Lσ) ≫ La' ≫ Le' ≫ Ll') := by rw [hΛT]
    _ = _ := by bicategory

end Cattrace.HeadTransportSquareAbstract
