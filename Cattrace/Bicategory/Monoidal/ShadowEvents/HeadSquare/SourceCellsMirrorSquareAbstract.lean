import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The source cells of the mirror opening at composite sources, abstractly

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand fc for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G2/faceC_fc/g4loan_um/gen/gen_lb.py`). One letter per 1-cell and per
2-isomorphism; the facts of the monoidal bicategory enter as hypotheses. The only application is `headSourceCellsMirrorSquare`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsMirrorSquare`). There `a` is the associator, `R•` the adjoint
inverse of the right unitor, `U_W` the identity 1-cell, `I` the unit 0-cell; `c_R`, `c_S` are the two sources, `M`, `N` the two boxes,
`c_M = c_R ⊙ (U_{R'} ⊗ M)` and `c″ = c_S ⊙ g` the sources with the boxes read in, `g = U_{S'} ⊗ N`, and with
`(R', A, Z₀, Z) = (R', S, S' ⊗ S, S' ⊗ R)` the letters are (read off the types of the cells that the application passes):

`cM = c_M`, `wρ = U_{R'} ⊗ R•_A`, `wC = U_{R'} ⊗ (U_A ⊗ c_S)`, `wG = U_{R'} ⊗ (U_A ⊗ g)` (the source word `cM ≫ wρ ≫ wC ≫ wG`),
`wCG = U_{R'} ⊗ (U_A ⊗ c″)`, `rX = R•_{R'⊗A}`, `a00 = a_{R',A,I}`, `a0 = a_{R',A,Z₀}`, `aa = a_{R',A,Z}`, `rI = R•_I`, `cMi = c_M ⊗ U_I`,
`jC = U_{R'⊗A} ⊗ c_S`, `jCG = U_{R'⊗A} ⊗ c″`, `g1 = U_{R'⊗A} ⊗ g`, `iC = U_I ⊗ c_S`, `cMz = c_M ⊗ U_{Z₀}`, `cRz = c_R ⊗ U_{Z₀}`,
`m1 = (U_{R'} ⊗ M) ⊗ U_{Z₀}`, `cc = c_R ⊗ c_S`, `mm = (U_{R'} ⊗ M) ⊗ g`, `cMcS = c_M ⊗ c_S`, `cMG = c_M ⊗ c″` (the target word
`rI ≫ cc ≫ mm ≫ aa`);

`m2` the cell `runitInvTensor R' A`, `m3` the pseudonaturality cell of `R•` at `c_M`, `KC`, `KCG`, `K` the cells of `a` at `c_S`, at `c″` and
at `g` (each with its unit constraint), the tensorators `HM`, `TL`, `T`, `SP`, the merges `BU`, `BUG`, `UBM`, `UB`, `CT`, `CR`, `U13`, and
the interchange `BI` of `c_M` with `c_S`.

* `sourceCellsMirror_abs`: the chain `m2`, `m3`, `KC`, `BI`, `T⁻¹`, `UB`, `K`, `U13` equals the chain `HM`, `m2`, `m3`, `KCG`, `BUG`, `SP`, given
  as hypotheses: `hKCG` (the cell of `a` at the composite `c_S ⊙ g` is the paste of the cells at `c_S` and at `g` between `HM⁻¹` and `TL`),
  `hBUG` (the merge at the composite), `hBU` (the merge of `c_M` and `c_S` is the interchange followed by the other merge), `hUBM` (the
  merge at the composite prefix `c_M`) and `hTC` (the associativity of the tensorator). Twelve steps: five replacements by a
  hypothesis, five interchanges and two inverse pairs (`TL`, `HM`).

Every step replaces a slice of a chain by ONE fact, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states it; it is the bookkeeping of `headSourceCellsMirrorSquare`, separated from the monoidal bicategory so
that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.KappaHeadSourceCellsMirrorAbstract

theorem sourceCellsMirror_abs {C : Type u} [Bicategory.{w, v} C] {I0 II X2 X3 X4 X5 Y1 Y2 Y3 Y4 Y5 : C}
    {cM : I0 ⟶ X2} {wρ : X2 ⟶ X3} {wC : X3 ⟶ X4} {wG : X4 ⟶ X5} {wCG : X3 ⟶ X5} {rX : X2 ⟶ Y5} {a00 : Y5 ⟶ X3} {rI : I0 ⟶ II}
    {cMi : II ⟶ Y5} {jC : Y5 ⟶ Y3} {a0 : Y3 ⟶ X4} {jCG : Y5 ⟶ Y2} {aa : Y2 ⟶ X5} {g1 : Y3 ⟶ Y2} {iC : II ⟶ Y4} {cMz : Y4 ⟶ Y3}
    {cRz : Y4 ⟶ Y1} {m1 : Y1 ⟶ Y3} {cc : II ⟶ Y1} {mm : Y1 ⟶ Y2} {cMcS : II ⟶ Y3} {cMG : II ⟶ Y2}
    (m2 : wρ ≅ rX ≫ a00) (m3 : cM ≫ rX ≅ rI ≫ cMi) (KC : a00 ≫ wC ≅ jC ≫ a0) (KCG : a00 ≫ wCG ≅ jCG ≫ aa) (K : a0 ≫ wG ≅ g1 ≫ aa)
    (HM : wC ≫ wG ≅ wCG) (TL : jC ≫ g1 ≅ jCG) (BI : cMi ≫ jC ≅ iC ≫ cMz) (BU : cMi ≫ jC ≅ cMcS) (BUG : cMi ≫ jCG ≅ cMG)
    (UBM : iC ≫ cMz ≅ cMcS) (CT : cMcS ≫ g1 ≅ cMG) (T : cRz ≫ m1 ≅ cMz) (UB : iC ≫ cRz ≅ cc) (CR : cc ≫ m1 ≅ cMcS) (U13 : m1 ≫ g1 ≅ mm)
    (SP : cMG ≅ cc ≫ mm)
    (hKCG : 𝟙 (a00 ≫ wCG) ⊗≫ KCG.hom ⊗≫ 𝟙 (jCG ≫ aa) = 𝟙 (a00 ≫ wCG) ⊗≫ a00 ◁ HM.inv ⊗≫ KC.hom ▷ wG ⊗≫ jC ◁ K.hom ⊗≫ TL.hom ▷ aa ⊗≫ 𝟙 (jCG ≫ aa))
    (hBUG : 𝟙 (cMi ≫ jCG) ⊗≫ BUG.hom ⊗≫ 𝟙 (cMG) = 𝟙 (cMi ≫ jCG) ⊗≫ cMi ◁ TL.inv ⊗≫ BU.hom ▷ g1 ⊗≫ CT.hom ⊗≫ 𝟙 (cMG))
    (hBU : 𝟙 (cMi ≫ jC) ⊗≫ BU.hom ⊗≫ 𝟙 (cMcS) = 𝟙 (cMi ≫ jC) ⊗≫ BI.hom ⊗≫ UBM.hom ⊗≫ 𝟙 (cMcS))
    (hUBM : 𝟙 (iC ≫ cMz) ⊗≫ UBM.hom ⊗≫ 𝟙 (cMcS) = 𝟙 (iC ≫ cMz) ⊗≫ iC ◁ T.inv ⊗≫ UB.hom ▷ m1 ⊗≫ CR.hom ⊗≫ 𝟙 (cMcS))
    (hTC : 𝟙 (cc ≫ m1 ≫ g1) ⊗≫ CR.hom ▷ g1 ⊗≫ CT.hom ⊗≫ SP.hom ⊗≫ 𝟙 (cc ≫ mm) = 𝟙 (cc ≫ m1 ≫ g1) ⊗≫ cc ◁ U13.hom ⊗≫ 𝟙 (cc ≫ mm)) :
    𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC) ◁ (T.inv ▷ (a0 ≫ wG)) ⊗≫ rI ◁ (UB.hom ▷ (m1 ≫ a0 ≫ wG)) ⊗≫ (rI ≫ cc ≫ m1) ◁ K.hom ⊗≫ (rI ≫ cc) ◁ (U13.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) =
      𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi) ◁ KCG.hom ⊗≫ rI ◁ (BUG.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by
  refine Eq.symm ?_
  calc 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi) ◁ KCG.hom ⊗≫ rI ◁ (BUG.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa)
      = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi) ◁ KCG.hom ⊗≫ rI ◁ (BUG.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := rfl
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ ((rI ≫ cMi) ◁ (𝟙 (a00 ≫ wCG) ⊗≫ KCG.hom ⊗≫ 𝟙 (jCG ≫ aa))) ⊗≫ rI ◁ (BUG.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ ((rI ≫ cMi) ◁ (𝟙 (a00 ≫ wCG) ⊗≫ a00 ◁ HM.inv ⊗≫ KC.hom ▷ wG ⊗≫ jC ◁ K.hom ⊗≫ TL.hom ▷ aa ⊗≫ 𝟙 (jCG ≫ aa))) ⊗≫ rI ◁ (BUG.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [hKCG]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ (rI ≫ cMi) ◁ (TL.hom ▷ aa) ⊗≫ (rI ◁ ((𝟙 (cMi ≫ jCG) ⊗≫ BUG.hom ⊗≫ 𝟙 (cMG)) ▷ aa)) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ (rI ≫ cMi) ◁ (TL.hom ▷ aa) ⊗≫ (rI ◁ ((𝟙 (cMi ≫ jCG) ⊗≫ cMi ◁ TL.inv ⊗≫ BU.hom ▷ g1 ⊗≫ CT.hom ⊗≫ 𝟙 (cMG)) ▷ aa)) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [hBUG]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ ((rI ≫ cMi) ◁ ((TL.hom ≫ TL.inv) ▷ aa)) ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ≫ wρ) ◁ HM.hom ⊗≫ cM ◁ (m2.hom ▷ wCG) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ ((rI ≫ cMi) ◁ (𝟙 (jC ≫ g1) ▷ aa)) ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ◁ ((wρ) ◁ (HM.hom) ≫ (m2.hom) ▷ (wCG))) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ (cM ◁ ((m2.hom) ▷ (wC ≫ wG) ≫ (rX ≫ a00) ◁ (HM.hom))) ⊗≫ m3.hom ▷ (a00 ≫ wCG) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [whisker_exchange]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ ((((cM ≫ rX) ≫ a00) ◁ (HM.hom) ≫ (m3.hom ▷ a00) ▷ (wCG))) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ (((m3.hom ▷ a00) ▷ (wC ≫ wG) ≫ ((rI ≫ cMi) ≫ a00) ◁ (HM.hom))) ⊗≫ (rI ≫ cMi ≫ a00) ◁ HM.inv ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [whisker_exchange]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ ((rI ≫ cMi ≫ a00) ◁ (HM.hom ≫ HM.inv)) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ ((rI ≫ cMi ≫ a00) ◁ 𝟙 (wC ≫ wG)) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ rI ◁ (BU.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ (rI ◁ ((𝟙 (cMi ≫ jC) ⊗≫ BU.hom ⊗≫ 𝟙 (cMcS)) ▷ (g1 ≫ aa))) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ≫ cMi ≫ jC) ◁ K.hom ⊗≫ (rI ◁ ((𝟙 (cMi ≫ jC) ⊗≫ BI.hom ⊗≫ UBM.hom ⊗≫ 𝟙 (cMcS)) ▷ (g1 ≫ aa))) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [hBU]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ◁ ((cMi ≫ jC) ◁ (K.hom) ≫ (BI.hom) ▷ (g1 ≫ aa))) ⊗≫ rI ◁ (UBM.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ (rI ◁ ((BI.hom) ▷ (a0 ≫ wG) ≫ (iC ≫ cMz) ◁ (K.hom))) ⊗≫ rI ◁ (UBM.hom ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [whisker_exchange]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC ≫ cMz) ◁ K.hom ⊗≫ (rI ◁ ((𝟙 (iC ≫ cMz) ⊗≫ UBM.hom ⊗≫ 𝟙 (cMcS)) ▷ (g1 ≫ aa))) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC ≫ cMz) ◁ K.hom ⊗≫ (rI ◁ ((𝟙 (iC ≫ cMz) ⊗≫ iC ◁ T.inv ⊗≫ UB.hom ▷ m1 ⊗≫ CR.hom ⊗≫ 𝟙 (cMcS)) ▷ (g1 ≫ aa))) ⊗≫ rI ◁ (CT.hom ▷ aa) ⊗≫ rI ◁ (SP.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [hUBM]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC ≫ cMz) ◁ K.hom ⊗≫ (rI ≫ iC) ◁ (T.inv ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (UB.hom ▷ (m1 ≫ g1 ≫ aa)) ⊗≫ (rI ◁ ((𝟙 (cc ≫ m1 ≫ g1) ⊗≫ CR.hom ▷ g1 ⊗≫ CT.hom ⊗≫ SP.hom ⊗≫ 𝟙 (cc ≫ mm)) ▷ aa)) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC ≫ cMz) ◁ K.hom ⊗≫ (rI ≫ iC) ◁ (T.inv ▷ (g1 ≫ aa)) ⊗≫ rI ◁ (UB.hom ▷ (m1 ≫ g1 ≫ aa)) ⊗≫ (rI ◁ ((𝟙 (cc ≫ m1 ≫ g1) ⊗≫ cc ◁ U13.hom ⊗≫ 𝟙 (cc ≫ mm)) ▷ aa)) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [hTC]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ ((rI ≫ iC) ◁ ((cMz) ◁ (K.hom) ≫ (T.inv) ▷ (g1 ≫ aa))) ⊗≫ rI ◁ (UB.hom ▷ (m1 ≫ g1 ≫ aa)) ⊗≫ (rI ≫ cc) ◁ (U13.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ ((rI ≫ iC) ◁ ((T.inv) ▷ (a0 ≫ wG) ≫ (cRz ≫ m1) ◁ (K.hom))) ⊗≫ rI ◁ (UB.hom ▷ (m1 ≫ g1 ≫ aa)) ⊗≫ (rI ≫ cc) ◁ (U13.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [whisker_exchange]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC) ◁ (T.inv ▷ (a0 ≫ wG)) ⊗≫ (rI ◁ (((iC ≫ cRz) ≫ m1) ◁ (K.hom) ≫ (UB.hom ▷ m1) ▷ (g1 ≫ aa))) ⊗≫ (rI ≫ cc) ◁ (U13.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC) ◁ (T.inv ▷ (a0 ≫ wG)) ⊗≫ (rI ◁ ((UB.hom ▷ m1) ▷ (a0 ≫ wG) ≫ ((cc) ≫ m1) ◁ (K.hom))) ⊗≫ (rI ≫ cc) ◁ (U13.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by rw [whisker_exchange]
    _ = 𝟙 (cM ≫ wρ ≫ wC ≫ wG) ⊗≫ cM ◁ (m2.hom ▷ (wC ≫ wG)) ⊗≫ m3.hom ▷ (a00 ≫ wC ≫ wG) ⊗≫ (rI ≫ cMi) ◁ (KC.hom ▷ wG) ⊗≫ rI ◁ (BI.hom ▷ (a0 ≫ wG)) ⊗≫ (rI ≫ iC) ◁ (T.inv ▷ (a0 ≫ wG)) ⊗≫ rI ◁ (UB.hom ▷ (m1 ≫ a0 ≫ wG)) ⊗≫ (rI ≫ cc ≫ m1) ◁ K.hom ⊗≫ (rI ≫ cc) ◁ (U13.hom ▷ aa) ⊗≫ 𝟙 (rI ≫ cc ≫ mm ≫ aa) := by bicategory

end Cattrace.KappaHeadSourceCellsMirrorAbstract
