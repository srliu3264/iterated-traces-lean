import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The square of the lower source cells of the head square, abstractly: two sides in one normal form, in any bicategory

Four theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G1 hand HS for G4,
2026-12-02). One letter per 1-cell of the square and one letter per defined cell; the facts of the monoidal bicategory enter as
hypotheses on their windows. The only application is `headSourceCellsLowerSquare`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsLowerSquare`), which proves the proposition
`HeadSourceCellsLowerSquare dR dS M N` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut` (labelled (RB) there and in the declaration
docstrings below). `⊙` is the composition of 1-cells in diagrammatic order.

**The letters** (read off the cells that the application passes). `R`, `S` are 0-cells with raw upper events `dR`, `dS` and boxes
`M : R ⟶ S`, `N : S ⟶ R`; `R' = dR.dual`, `S' = dS.dual`; `I` the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `a•` the adjoint
inverse of the associator, `L•`, `R•` the adjoint inverses of the unitors; `c_R = dR.coev`, `c_S = dS.coev` the sources;
`ĉ_R = c_R ⊙ b_{R',R}`, `ĉ_S = c_S ⊙ b_{S',S}` the braided sources; `c_M = c_R ⊙ (U_{R'} ⊗ M)`, `c″ = c_S ⊙ (U_{S'} ⊗ N)` the sources with the
boxes read in.

The words:
* `x = ĉ_R`, `Mr = M ⊗ U_{R'}`, `x' = c_M ⊙ b_{R',S}`, `LS = L•_S ⊗ U_{R'}`, `C1 = (ĉ_S ⊗ U_S) ⊗ U_{R'}`, `N1 = ((N ⊗ U_{S'}) ⊗ U_S) ⊗ U_{R'}`; the
  source of both sides is `x ⊙ Mr ⊙ LS ⊙ C1 ⊙ N1`;
* `l = L•_I`, `r = R•_I`, `Cx = ĉ_S ⊗ ĉ_R`, `NM = (N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})`, `aT = a•_{R⊗S',S,R'}`; the target of both sides is
  `l ⊙ Cx ⊙ NM ⊙ aT`.

The cells:
* of the left side — `k2`, `k3`, `lamR`, `k5`, `k6`, `ubm`, `k8`, the seven cells of the landed extraction `coevExtract ĉ_R ĉ_S M`;
  `k12 = k6Gen (N ⊗ U_{S'}) S R'` (`a•` past the box `N`); `k13 = unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})` (the merge of the two boxes);
* of the normal form — `φ : x ⊙ Mr ⟹ x'`, the cell `braidNat (𝟙 R') M` inverted behind `c_R`; `lamS`, `Lx'`, `k6C'`, `bi'`, the four cells of
  the prefix extraction `pext x' ĉ_S` (`lunitInvTensor S R'`, the naturality of `L•` at `x'`, `k6Gen ĉ_S S R'`, the interchange of `ĉ_S` with
  `x'`); `CE`, `PX₁`, `PX'`, the extractions `coevExtract ĉ_R ĉ_S M`, `pext (ĉ_R ⊙ Mr) ĉ_S`, `pext x' ĉ_S` as single cells; `bum`, `tlc`, `mφ`,
  tensorators of the left side (`blockUnitMerge ĉ_S ĉ_R`, the tensorator of `U ⊗ −` at `(ĉ_R, Mr)`, and `U ⊗ φ`);
* of the right side — `θi = (headThetaN dR dS N)⁻¹`, `hlc = headLowerCells dR dS M N`, `fin = sourcePassLowerFin c_M c″`,
  `Bf = headFrameB dR dS`, `ss = headSrcSplit dR dS M N`, `nbh = neckBridgeHead dS dR N M`; `rsl`, `rsl2`, the square
  `headBoxCross dS N : c″ ⊙ b_{S',R} ≅ ĉ_S ⊙ (N ⊗ U_{S'})` lifted into the strand `− ⊗ U_{S⊗R'}` and into the strands `(− ⊗ U_S) ⊗ U_{R'}`;
  `k62`, `k6h`, the cells `k6Gen − S R'` at `c″` and at `b_{S',R}`; `ubm2 = unitBlockMerge c″ x'`; `ups : L•_I ≅ R•_I`; `sp`, the tensorator
  of `sourcePassLowerFin`; `B5 = unitBlockMerge b_{S',R} b_{R',S}`; `nB = neckBoxes S' R' N M`; `nS = neckSrc dS dR`.

**The theorems.**
* `left_abs` — the left side (the nine cells `k2`, `k3`, `lamR`, `k5`, `k6`, `ubm`, `k8`, `k12`, `k13`) equals the NORMAL FORM: `φ`; then
  `lamS`, `Lx'`, `k6C'`; then `k12`; then a chain of tensorators — `bi'`, `mφ⁻¹`, `tlc⁻¹`, `bum`, `k13` — behind `l` and before `aT`.
  Hypotheses: the text of the extraction (`hCE`); the extraction as a prefix extraction followed by two tensorators (`hCEP`); the
  naturality of the prefix extraction in its prefix, at `φ` (`hnat`); the text of the prefix extraction (`hPX'`). Two interchanges.
* `right_abs` — the right side (the seven cells `φ`, `θi`, `hlc`, `fin`, `Bf`, `ss`, `nbh`) equals the same normal form with another chain
  of tensorators — `rsl⁻¹`, `ubm2`, `sp`, `B5`, `ss`, `nB`, `nS`. Hypotheses: the texts of its cells (`hθ`, `hhlc`, `hfin`, `hBf`, `hnbh`) and
  the cube `hcube` — `k62`, `k6h` followed by `rsl` are `rsl2` followed by `k6C'`, `k12` (the cell of `a•` past a letter is natural in the
  letter along a square). Three interchanges; the cell `ups` of `fin` cancels its inverse in `nbh`.
* `tensorators_abs` (the declaration docstring calls it the identity (T) of tensorators) — the two chains of tensorators agree. Its
  further letters are the merges and splits of `⊗` on the composites that occur; its hypotheses are composition laws and
  naturalities of the merges (`hcomp₁`, `hnat₁`, `hTA`, `hTC`, `hcl2`, `hclG`, `hnatG`, `hTA2`), the texts of `bi'` and of the lifted
  square (`hbi'`, `hrsl`), the two boxes of `nB` between the tensorators (`hneck`) and the functoriality of `⊗` on 2-cells (`hmap`). Both
  chains are brought to one chain of four cells (`ubmC'`, `cTRI'`, `mφG`, `mc`).
* `square_abs` — the left side equals the right side: `left_abs`, `right_abs`, and the hypothesis `hT` that the two chains of
  tensorators agree (which `tensorators_abs` proves).

Every proof is a chain of equalities whose steps are an interchange (`whisker_exchange`), a hypothesis, a cancellation, or a
re-bracketing proved by the tactic `bicategory`.

**Source.** No document states them; they are the bookkeeping of `headSourceCellsLowerSquare`, separated from the monoidal bicategory so
that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.HeadSourceCellsLowerSquareAbstract

variable {K : Type u} [Bicategory.{w, v} K]

/-- **The identity (T) of tensorators, abstractly.** -/
theorem tensorators_abs {ii iq' zq' z1 zi zq z2q z2p vp : K}
    {ix' : ii ⟶ iq'} {CQ' : iq' ⟶ zq'} {N4 : zq' ⟶ z1} {CI : ii ⟶ zi} {jx' jx₁ : zi ⟶ zq'} {jx : zi ⟶ zq}
    {M4 : zq ⟶ zq'} {Cx : ii ⟶ zq} {NM : zq ⟶ z1} {Cx' Cx₁ : ii ⟶ zq'} {Gx' Gx₁ Hx' : ii ⟶ z1}
    {GQ HQ : iq' ⟶ z1} {c2Q : iq' ⟶ z2q} {hQ : z2q ⟶ z1} {c2x' : ii ⟶ z2q} {c2cM : ii ⟶ z2p} {ib' : z2p ⟶ z2q}
    {hb : z2p ⟶ z1} {cc : ii ⟶ vp} {nm : vp ⟶ z2p} {bb : vp ⟶ zq}
    (ubmC' : ix' ≫ CQ' ⟶ Cx') (bumC' : CI ≫ jx' ≅ Cx') (bi' : ix' ≫ CQ' ≅ CI ≫ jx')
    (mφ : jx₁ ≅ jx') (tlc : jx ≫ M4 ≅ jx₁) (bum : CI ≫ jx ≅ Cx) (k13 : M4 ≫ N4 ⟶ NM)
    (bum₁ : CI ≫ jx₁ ⟶ Cx₁) (cTLI : Cx ≫ M4 ≅ Cx₁) (mφC : Cx' ⟶ Cx₁)
    (cTRI₁ : Cx₁ ≫ N4 ⟶ Gx₁) (mc : Gx₁ ⟶ Cx ≫ NM) (cTRI' : Cx' ≫ N4 ⟶ Gx') (mφG : Gx' ⟶ Gx₁)
    (rsl : c2Q ≫ hQ ≅ CQ' ≫ N4) (tRC : CQ' ≫ N4 ≅ GQ) (tRC2 : c2Q ≫ hQ ≅ HQ) (mn : HQ ≅ GQ)
    (ubm2 : ix' ≫ c2Q ⟶ c2x') (ubmH : ix' ≫ HQ ⟶ Hx') (cTRI2 : c2x' ≫ hQ ⟶ Hx')
    (ubmG : ix' ≫ GQ ⟶ Gx') (mnx : Gx' ⟶ Hx')
    (sp : c2x' ⟶ c2cM ≫ ib') (B5 : ib' ≫ hQ ⟶ hb) (mc2 : Hx' ≅ c2cM ≫ hb)
    (ss : c2cM ⟶ cc ≫ nm) (nB : nm ≫ hb ⟶ bb ≫ NM) (nS : cc ≫ bb ⟶ Cx) (mψφ : Hx' ⟶ Gx₁)
    (hbi' : bi'.hom = ubmC' ≫ bumC'.inv)
    (hcomp₁ : bum₁ = CI ◁ tlc.inv ≫ (α_ _ _ _).inv ≫ bum.hom ▷ M4 ≫ cTLI.hom)
    (hnat₁ : CI ◁ mφ.inv ≫ bum₁ = bumC'.hom ≫ mφC)
    (hTA : cTLI.inv ▷ N4 ≫ (α_ _ _ _).hom ≫ Cx ◁ k13 = cTRI₁ ≫ mc)
    (hTC : mφC ▷ N4 ≫ cTRI₁ = cTRI' ≫ mφG)
    (hrsl : rsl.hom = tRC2.hom ≫ mn.hom ≫ tRC.inv)
    (hcl2 : ubmH = ix' ◁ tRC2.inv ≫ (α_ _ _ _).inv ≫ ubm2 ▷ hQ ≫ cTRI2)
    (hclG : ubmG = ix' ◁ tRC.inv ≫ (α_ _ _ _).inv ≫ ubmC' ▷ N4 ≫ cTRI')
    (hnatG : ix' ◁ mn.inv ≫ ubmH = ubmG ≫ mnx)
    (hTA2 : sp ▷ hQ ≫ (α_ _ _ _).hom ≫ c2cM ◁ B5 = cTRI2 ≫ mc2.hom)
    (hneck : ss ▷ hb ≫ (α_ _ _ _).hom ≫ cc ◁ nB ≫ (α_ _ _ _).inv ≫ nS ▷ NM = mc2.inv ≫ mψφ ≫ mc)
    (hmap : mnx ≫ mψφ = mφG) :
    𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ bi'.hom ▷ N4 ⊗≫ CI ◁ mφ.inv ▷ N4 ⊗≫ CI ◁ tlc.inv ▷ N4 ⊗≫ bum.hom ▷ (M4 ≫ N4) ⊗≫
        Cx ◁ k13 ⊗≫ 𝟙 (Cx ≫ NM) =
      𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ rsl.inv ⊗≫ ubm2 ▷ hQ ⊗≫ sp ▷ hQ ⊗≫ c2cM ◁ B5 ⊗≫ ss ▷ hb ⊗≫ cc ◁ nB ⊗≫
        nS ▷ NM ⊗≫ 𝟙 (Cx ≫ NM) := by
  have hrsl' : rsl.inv = tRC.hom ≫ mn.inv ≫ tRC2.inv := by
    rw [← cancel_epi rsl.hom, Iso.hom_inv_id, hrsl]
    simp
  have hL : 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ bi'.hom ▷ N4 ⊗≫ CI ◁ mφ.inv ▷ N4 ⊗≫ CI ◁ tlc.inv ▷ N4 ⊗≫ bum.hom ▷ (M4 ≫ N4) ⊗≫
        Cx ◁ k13 ⊗≫ 𝟙 (Cx ≫ NM) =
      𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ubmC' ▷ N4 ⊗≫ cTRI' ⊗≫ mφG ⊗≫ mc ⊗≫ 𝟙 (Cx ≫ NM) := by
    calc _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ubmC' ▷ N4 ⊗≫ bumC'.inv ▷ N4 ⊗≫ CI ◁ mφ.inv ▷ N4 ⊗≫ CI ◁ tlc.inv ▷ N4 ⊗≫
            bum.hom ▷ M4 ▷ N4 ⊗≫ (cTLI.hom ≫ cTLI.inv) ▷ N4 ⊗≫ Cx ◁ k13 ⊗≫ 𝟙 (Cx ≫ NM) := by
          rw [hbi', Iso.hom_inv_id]
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ubmC' ▷ N4 ⊗≫ bumC'.inv ▷ N4 ⊗≫ CI ◁ mφ.inv ▷ N4 ⊗≫
            (CI ◁ tlc.inv ≫ (α_ _ _ _).inv ≫ bum.hom ▷ M4 ≫ cTLI.hom) ▷ N4 ⊗≫
            (cTLI.inv ▷ N4 ≫ (α_ _ _ _).hom ≫ Cx ◁ k13) ⊗≫ 𝟙 (Cx ≫ NM) := by
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ubmC' ▷ N4 ⊗≫ bumC'.inv ▷ N4 ⊗≫ (CI ◁ mφ.inv ≫ bum₁) ▷ N4 ⊗≫
            (cTRI₁ ≫ mc) ⊗≫ 𝟙 (Cx ≫ NM) := by
          rw [← hcomp₁, hTA]
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ubmC' ▷ N4 ⊗≫ (bumC'.inv ≫ bumC'.hom) ▷ N4 ⊗≫ (mφC ▷ N4 ≫ cTRI₁) ⊗≫ mc ⊗≫
            𝟙 (Cx ≫ NM) := by
          rw [hnat₁]
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id, hTC]
          bicategory
  have hR : 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ rsl.inv ⊗≫ ubm2 ▷ hQ ⊗≫ sp ▷ hQ ⊗≫ c2cM ◁ B5 ⊗≫ ss ▷ hb ⊗≫ cc ◁ nB ⊗≫
        nS ▷ NM ⊗≫ 𝟙 (Cx ≫ NM) =
      𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ubmC' ▷ N4 ⊗≫ cTRI' ⊗≫ mφG ⊗≫ mc ⊗≫ 𝟙 (Cx ≫ NM) := by
    calc _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ rsl.inv ⊗≫ ubm2 ▷ hQ ⊗≫ (sp ▷ hQ ≫ (α_ _ _ _).hom ≫ c2cM ◁ B5) ⊗≫
            (ss ▷ hb ≫ (α_ _ _ _).hom ≫ cc ◁ nB ≫ (α_ _ _ _).inv ≫ nS ▷ NM) ⊗≫ 𝟙 (Cx ≫ NM) := by
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ rsl.inv ⊗≫ ubm2 ▷ hQ ⊗≫ cTRI2 ⊗≫ (mc2.hom ≫ mc2.inv) ⊗≫ mψφ ⊗≫ mc ⊗≫
            𝟙 (Cx ≫ NM) := by
          rw [hTA2, hneck]
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ tRC.hom ⊗≫ ix' ◁ mn.inv ⊗≫
            (ix' ◁ tRC2.inv ≫ (α_ _ _ _).inv ≫ ubm2 ▷ hQ ≫ cTRI2) ⊗≫ mψφ ⊗≫ mc ⊗≫ 𝟙 (Cx ≫ NM) := by
          rw [Iso.hom_inv_id, hrsl']
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ tRC.hom ⊗≫ (ix' ◁ mn.inv ≫ ubmH) ⊗≫ mψφ ⊗≫ mc ⊗≫ 𝟙 (Cx ≫ NM) := by
          rw [← hcl2]
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ tRC.hom ⊗≫ ubmG ⊗≫ (mnx ≫ mψφ) ⊗≫ mc ⊗≫ 𝟙 (Cx ≫ NM) := by
          rw [hnatG]
          bicategory
      _ = 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ (tRC.hom ≫ tRC.inv) ⊗≫ ubmC' ▷ N4 ⊗≫ cTRI' ⊗≫ mφG ⊗≫ mc ⊗≫
            𝟙 (Cx ≫ NM) := by
          rw [hmap, hclG]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  rw [hL, hR]

/-- **The left side of (RB) in normal form, abstractly**: the cells k2–k8 (`CE`, the landed extraction) with k12, k13 behind. -/
theorem left_abs {o q q' e1 e2 e3 d1 d2 iq iq' ii zq zq' z1 zi : K}
    {x : o ⟶ q} {Mr : q ⟶ q'} {x' : o ⟶ q'} {LS : q' ⟶ e1} {C1 : e1 ⟶ e2} {N1 : e2 ⟶ e3}
    {LR : q ⟶ d1} {M2 : d1 ⟶ e1} {CR1 : d1 ⟶ d2} {M3 : d2 ⟶ e2}
    {LQ : q ⟶ iq} {aI : iq ⟶ d1} {l : o ⟶ ii} {ix : ii ⟶ iq} {CQ : iq ⟶ zq} {aZ : zq ⟶ d2} {Cx : ii ⟶ zq}
    {M4 : zq ⟶ zq'} {aZ' : zq' ⟶ e2} {N4 : zq' ⟶ z1} {aT : z1 ⟶ e3} {NM : zq ⟶ z1}
    {LQ' : q' ⟶ iq'} {aI' : iq' ⟶ e1} {ix' : ii ⟶ iq'} {CQ' : iq' ⟶ zq'}
    {CI : ii ⟶ zi} {jx : zi ⟶ zq} {jx₁ jx' : zi ⟶ zq'}
    (k2 : Mr ≫ LS ⟶ LR ≫ M2) (k3 : M2 ≫ C1 ⟶ CR1 ≫ M3) (lamR : LR ⟶ LQ ≫ aI) (k5 : x ≫ LQ ⟶ l ≫ ix)
    (k6 : aI ≫ CR1 ⟶ CQ ≫ aZ) (ubm : ix ≫ CQ ⟶ Cx) (k8 : aZ ≫ M3 ⟶ M4 ≫ aZ') (k12 : aZ' ≫ N1 ⟶ N4 ≫ aT)
    (k13 : M4 ≫ N4 ⟶ NM)
    (φ : x ≫ Mr ⟶ x') (lamS : LS ⟶ LQ' ≫ aI') (Lx' : x' ≫ LQ' ⟶ l ≫ ix') (k6C' : aI' ≫ C1 ⟶ CQ' ≫ aZ')
    (bum : CI ≫ jx ≅ Cx) (bi' : ix' ≫ CQ' ≅ CI ≫ jx') (tlc : jx ≫ M4 ≅ jx₁) (mφ : jx₁ ≅ jx')
    (CE : x ≫ Mr ≫ LS ≫ C1 ⟶ l ≫ Cx ≫ M4 ≫ aZ') (PX₁ : (x ≫ Mr) ≫ LS ≫ C1 ⟶ l ≫ CI ≫ jx₁ ≫ aZ')
    (PX' : x' ≫ LS ≫ C1 ⟶ l ≫ CI ≫ jx' ≫ aZ')
    (hCE : CE = 𝟙 _ ⊗≫ x ◁ k2 ▷ C1 ⊗≫ x ◁ LR ◁ k3 ⊗≫ x ◁ lamR ▷ (CR1 ≫ M3) ⊗≫ k5 ▷ (aI ≫ CR1 ≫ M3) ⊗≫
      l ◁ ix ◁ k6 ▷ M3 ⊗≫ l ◁ ubm ▷ (aZ ≫ M3) ⊗≫ l ◁ Cx ◁ k8 ⊗≫ 𝟙 _)
    (hCEP : CE = 𝟙 _ ⊗≫ PX₁ ⊗≫ l ◁ CI ◁ tlc.inv ▷ aZ' ⊗≫ l ◁ bum.hom ▷ (M4 ≫ aZ') ⊗≫ 𝟙 _)
    (hnat : φ ▷ (LS ≫ C1) ≫ PX' = PX₁ ≫ l ◁ (CI ◁ (mφ.hom ▷ aZ')))
    (hPX' : PX' = 𝟙 _ ⊗≫ x' ◁ lamS ▷ C1 ⊗≫ Lx' ▷ (aI' ≫ C1) ⊗≫ l ◁ ix' ◁ k6C' ⊗≫ l ◁ bi'.hom ▷ aZ' ⊗≫ 𝟙 _) :
    𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ x ◁ k2 ▷ (C1 ≫ N1) ⊗≫ x ◁ LR ◁ k3 ▷ N1 ⊗≫ x ◁ lamR ▷ (CR1 ≫ M3 ≫ N1) ⊗≫
        k5 ▷ (aI ≫ CR1 ≫ M3 ≫ N1) ⊗≫ l ◁ ix ◁ k6 ▷ (M3 ≫ N1) ⊗≫ l ◁ ubm ▷ (aZ ≫ M3 ≫ N1) ⊗≫ l ◁ Cx ◁ k8 ▷ N1 ⊗≫
        l ◁ Cx ◁ M4 ◁ k12 ⊗≫ l ◁ Cx ◁ k13 ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) =
      𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ x' ◁ lamS ▷ (C1 ≫ N1) ⊗≫ Lx' ▷ (aI' ≫ C1 ≫ N1) ⊗≫
        l ◁ ix' ◁ k6C' ▷ N1 ⊗≫ (l ≫ ix' ≫ CQ') ◁ k12 ⊗≫
        l ◁ (𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ bi'.hom ▷ N4 ⊗≫ CI ◁ mφ.inv ▷ N4 ⊗≫ CI ◁ tlc.inv ▷ N4 ⊗≫ bum.hom ▷ (M4 ≫ N4) ⊗≫
          Cx ◁ k13 ⊗≫ 𝟙 (Cx ≫ NM)) ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
  have hnat' : PX₁ = φ ▷ (LS ≫ C1) ≫ PX' ≫ l ◁ (CI ◁ (mφ.inv ▷ aZ')) := by
    calc PX₁ = PX₁ ≫ l ◁ (CI ◁ ((mφ.hom ≫ mφ.inv) ▷ aZ')) := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = (PX₁ ≫ l ◁ (CI ◁ (mφ.hom ▷ aZ'))) ≫ l ◁ (CI ◁ (mφ.inv ▷ aZ')) := by
          bicategory
      _ = _ := by
          rw [← hnat]
          bicategory
  obtain ⟨V, hV⟩ : ∃ V : CI ≫ jx' ⟶ Cx ≫ M4, V = 𝟙 _ ⊗≫ CI ◁ mφ.inv ⊗≫ CI ◁ tlc.inv ⊗≫ bum.hom ▷ M4 ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  calc _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ CE ▷ N1 ⊗≫ l ◁ Cx ◁ M4 ◁ k12 ⊗≫ l ◁ Cx ◁ k13 ▷ aT ⊗≫
          𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [hCE]
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ PX' ▷ N1 ⊗≫
          l ◁ (V ▷ (aZ' ≫ N1) ≫ (Cx ≫ M4) ◁ k12) ⊗≫ l ◁ Cx ◁ k13 ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [hCEP, hnat', hV]
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ PX' ▷ N1 ⊗≫
          l ◁ ((CI ≫ jx') ◁ k12 ≫ V ▷ (N4 ≫ aT)) ⊗≫ l ◁ Cx ◁ k13 ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [whisker_exchange]
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ x' ◁ lamS ▷ (C1 ≫ N1) ⊗≫ Lx' ▷ (aI' ≫ C1 ≫ N1) ⊗≫
          l ◁ ix' ◁ k6C' ▷ N1 ⊗≫ l ◁ (bi'.hom ▷ (aZ' ≫ N1) ≫ (CI ≫ jx') ◁ k12) ⊗≫ l ◁ V ▷ (N4 ≫ aT) ⊗≫
          l ◁ Cx ◁ k13 ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [hPX']
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ x' ◁ lamS ▷ (C1 ≫ N1) ⊗≫ Lx' ▷ (aI' ≫ C1 ≫ N1) ⊗≫
          l ◁ ix' ◁ k6C' ▷ N1 ⊗≫ l ◁ ((ix' ≫ CQ') ◁ k12 ≫ bi'.hom ▷ (N4 ≫ aT)) ⊗≫ l ◁ V ▷ (N4 ≫ aT) ⊗≫
          l ◁ Cx ◁ k13 ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hV]
        bicategory

/-- **The right side of (RB) in normal form, abstractly**: the texts of its cells, the cube of `a•` past a block along a square
(`hcube`), three interchanges; `υ` cancels. -/
theorem right_abs {o q q' e1 e2 e3 e4 iq' ii zq zq' z1 z2q z2p vp : K}
    {x : o ⟶ q} {Mr : q ⟶ q'} {x' : o ⟶ q'} {LS : q' ⟶ e1} {C1 : e1 ⟶ e2} {N1 : e2 ⟶ e3}
    {l r : o ⟶ ii} {Cx : ii ⟶ zq} {aZ' : zq' ⟶ e2} {N4 : zq' ⟶ z1} {aT : z1 ⟶ e3} {NM : zq ⟶ z1}
    {LQ' : q' ⟶ iq'} {aI' : iq' ⟶ e1} {ix' : ii ⟶ iq'} {CQ' : iq' ⟶ zq'}
    {c21 : e1 ⟶ e4} {h1 : e4 ⟶ e3} {c2Q : iq' ⟶ z2q} {a2 : z2q ⟶ e4} {c2x' : ii ⟶ z2q}
    {c2cM : ii ⟶ z2p} {ib' : z2p ⟶ z2q} {hb : z2p ⟶ z1} {hQ : z2q ⟶ z1} {cc : ii ⟶ vp} {nm : vp ⟶ z2p} {bb : vp ⟶ zq}
    (k12 : aZ' ≫ N1 ⟶ N4 ≫ aT)
    (φ : x ≫ Mr ⟶ x') (lamS : LS ⟶ LQ' ≫ aI') (Lx' : x' ≫ LQ' ⟶ l ≫ ix') (k6C' : aI' ≫ C1 ⟶ CQ' ≫ aZ')
    (θi : LS ≫ C1 ≫ N1 ⟶ (LS ≫ c21) ≫ h1) (hlc : x' ≫ (LS ≫ c21) ⟶ (l ≫ c2x') ≫ a2)
    (fin : l ≫ c2x' ⟶ (r ≫ c2cM) ≫ ib') (Bf : (ib' ≫ a2) ≫ h1 ⟶ hb ≫ aT) (ss : c2cM ⟶ cc ≫ nm)
    (nbh : (r ≫ cc ≫ nm) ≫ hb ⟶ l ≫ Cx ≫ NM)
    (rsl2 : c21 ≫ h1 ≅ C1 ≫ N1) (rsl : c2Q ≫ hQ ≅ CQ' ≫ N4)
    (k62 : aI' ≫ c21 ⟶ c2Q ≫ a2) (ubm2 : ix' ≫ c2Q ⟶ c2x') (ups : l ≅ r) (sp : c2x' ⟶ c2cM ≫ ib')
    (k6h : a2 ≫ h1 ⟶ hQ ≫ aT) (B5 : ib' ≫ hQ ⟶ hb) (nB : nm ≫ hb ⟶ bb ≫ NM) (nS : cc ≫ bb ⟶ Cx)
    (hθ : θi = LS ◁ rsl2.inv ≫ (α_ _ _ _).inv)
    (hhlc : hlc = 𝟙 _ ⊗≫ x' ◁ lamS ▷ c21 ⊗≫ Lx' ▷ (aI' ≫ c21) ⊗≫ l ◁ ix' ◁ k62 ⊗≫ l ◁ ubm2 ▷ a2 ⊗≫ 𝟙 _)
    (hfin : fin = ups.hom ▷ c2x' ≫ r ◁ sp ≫ (α_ _ _ _).inv)
    (hBf : Bf = 𝟙 _ ⊗≫ ib' ◁ k6h ⊗≫ B5 ▷ aT ⊗≫ 𝟙 _)
    (hnbh : nbh = 𝟙 _ ⊗≫ r ◁ cc ◁ nB ⊗≫ r ◁ nS ▷ NM ⊗≫ ups.inv ▷ (Cx ≫ NM) ⊗≫ 𝟙 _)
    (hcube : 𝟙 (aI' ≫ c21 ≫ h1) ⊗≫ k62 ▷ h1 ⊗≫ c2Q ◁ k6h ⊗≫ rsl.hom ▷ aT ⊗≫ 𝟙 (CQ' ≫ N4 ≫ aT) =
      𝟙 (aI' ≫ c21 ≫ h1) ⊗≫ aI' ◁ rsl2.hom ⊗≫ k6C' ▷ N1 ⊗≫ CQ' ◁ k12 ⊗≫ 𝟙 (CQ' ≫ N4 ≫ aT)) :
    𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ x' ◁ θi ⊗≫ hlc ▷ h1 ⊗≫ fin ▷ (a2 ≫ h1) ⊗≫
        (r ≫ c2cM) ◁ Bf ⊗≫ (r ◁ ss) ▷ (hb ≫ aT) ⊗≫ nbh ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) =
      𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ x' ◁ lamS ▷ (C1 ≫ N1) ⊗≫ Lx' ▷ (aI' ≫ C1 ≫ N1) ⊗≫
        l ◁ ix' ◁ k6C' ▷ N1 ⊗≫ (l ≫ ix' ≫ CQ') ◁ k12 ⊗≫
        l ◁ (𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ rsl.inv ⊗≫ ubm2 ▷ hQ ⊗≫ sp ▷ hQ ⊗≫ c2cM ◁ B5 ⊗≫ ss ▷ hb ⊗≫ cc ◁ nB ⊗≫
          nS ▷ NM ⊗≫ 𝟙 (Cx ≫ NM)) ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
  obtain ⟨Lam, hLam⟩ : ∃ Lam : x' ≫ LS ⟶ l ≫ ix' ≫ aI', Lam = 𝟙 _ ⊗≫ x' ◁ lamS ⊗≫ Lx' ▷ aI' ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : l ≫ ix' ≫ c2Q ⟶ r ≫ c2cM ≫ ib',
      U = 𝟙 _ ⊗≫ l ◁ ubm2 ⊗≫ ups.hom ▷ c2x' ⊗≫ r ◁ sp ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Th, hTh⟩ : ∃ Th : c2cM ≫ ib' ≫ hQ ⟶ Cx ≫ NM,
      Th = 𝟙 _ ⊗≫ c2cM ◁ B5 ⊗≫ ss ▷ hb ⊗≫ cc ◁ nB ⊗≫ nS ▷ NM ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Th', hTh'⟩ : ∃ Th' : c2x' ≫ hQ ⟶ Cx ≫ NM, Th' = 𝟙 _ ⊗≫ sp ▷ hQ ⊗≫ Th ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : aI' ≫ c21 ≫ h1 ⟶ CQ' ≫ N4 ≫ aT,
      Cb = 𝟙 (aI' ≫ c21 ≫ h1) ⊗≫ k62 ▷ h1 ⊗≫ c2Q ◁ k6h ⊗≫ rsl.hom ▷ aT ⊗≫ 𝟙 (CQ' ≫ N4 ≫ aT) := ⟨_, rfl⟩
  have hcube' : Cb = 𝟙 (aI' ≫ c21 ≫ h1) ⊗≫ aI' ◁ rsl2.hom ⊗≫ k6C' ▷ N1 ⊗≫ CQ' ◁ k12 ⊗≫ 𝟙 (CQ' ≫ N4 ≫ aT) :=
    hCb.trans hcube
  calc _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ ((x' ≫ LS) ◁ rsl2.inv ≫ Lam ▷ (c21 ≫ h1)) ⊗≫
          (l ≫ ix') ◁ k62 ▷ h1 ⊗≫ (U ▷ (a2 ≫ h1) ≫ (r ≫ c2cM ≫ ib') ◁ k6h) ⊗≫ r ◁ Th ▷ aT ⊗≫
          ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [hθ, hhlc, hfin, hBf, hnbh, hLam, hU, hTh]
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ (Lam ▷ (C1 ≫ N1) ≫ (l ≫ ix' ≫ aI') ◁ rsl2.inv) ⊗≫
          (l ≫ ix') ◁ k62 ▷ h1 ⊗≫ ((l ≫ ix' ≫ c2Q) ◁ k6h ≫ U ▷ (hQ ≫ aT)) ⊗≫ r ◁ Th ▷ aT ⊗≫
          ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ Lam ▷ (C1 ≫ N1) ⊗≫ (l ≫ ix') ◁ aI' ◁ rsl2.inv ⊗≫
          (l ≫ ix') ◁ k62 ▷ h1 ⊗≫ (l ≫ ix' ≫ c2Q) ◁ k6h ⊗≫ (l ≫ ix') ◁ (rsl.hom ≫ rsl.inv) ▷ aT ⊗≫
          U ▷ (hQ ≫ aT) ⊗≫ r ◁ Th ▷ aT ⊗≫ ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ Lam ▷ (C1 ≫ N1) ⊗≫ (l ≫ ix') ◁ aI' ◁ rsl2.inv ⊗≫
          (l ≫ ix') ◁ Cb ⊗≫ (l ≫ ix') ◁ rsl.inv ▷ aT ⊗≫
          U ▷ (hQ ≫ aT) ⊗≫ r ◁ Th ▷ aT ⊗≫ ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [hCb]
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ Lam ▷ (C1 ≫ N1) ⊗≫
          (l ≫ ix') ◁ aI' ◁ (rsl2.inv ≫ rsl2.hom) ⊗≫ (l ≫ ix') ◁ k6C' ▷ N1 ⊗≫ (l ≫ ix' ≫ CQ') ◁ k12 ⊗≫
          (l ≫ ix') ◁ rsl.inv ▷ aT ⊗≫
          U ▷ (hQ ≫ aT) ⊗≫ r ◁ Th ▷ aT ⊗≫ ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [hcube']
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ Lam ▷ (C1 ≫ N1) ⊗≫ (l ≫ ix') ◁ k6C' ▷ N1 ⊗≫
          (l ≫ ix' ≫ CQ') ◁ k12 ⊗≫ (l ≫ ix') ◁ rsl.inv ▷ aT ⊗≫ l ◁ ubm2 ▷ (hQ ≫ aT) ⊗≫
          (ups.hom ▷ ((c2x' ≫ hQ) ≫ aT) ≫ r ◁ (Th' ▷ aT)) ⊗≫ ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫
          𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [Iso.inv_hom_id, hU, hTh']
        bicategory
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ Lam ▷ (C1 ≫ N1) ⊗≫ (l ≫ ix') ◁ k6C' ▷ N1 ⊗≫
          (l ≫ ix' ≫ CQ') ◁ k12 ⊗≫ (l ≫ ix') ◁ rsl.inv ▷ aT ⊗≫ l ◁ ubm2 ▷ (hQ ≫ aT) ⊗≫
          (l ◁ (Th' ▷ aT) ≫ ups.hom ▷ ((Cx ≫ NM) ≫ aT)) ⊗≫ ups.inv ▷ (Cx ≫ NM ≫ aT) ⊗≫
          𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        rw [whisker_exchange]
    _ = 𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ Lam ▷ (C1 ≫ N1) ⊗≫ (l ≫ ix') ◁ k6C' ▷ N1 ⊗≫
          (l ≫ ix' ≫ CQ') ◁ k12 ⊗≫ (l ≫ ix') ◁ rsl.inv ▷ aT ⊗≫ l ◁ ubm2 ▷ (hQ ≫ aT) ⊗≫
          l ◁ Th' ▷ aT ⊗≫ (ups.hom ≫ ups.inv) ▷ (Cx ≫ NM ≫ aT) ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id, hLam, hTh', hTh]
        bicategory

/-- **The square (RB), abstractly**: the left side (k2–k8, k12, k13) equals the right side when the two chains of tensorators
agree (`hT`, proved by `tensorators_abs`). -/
theorem square_abs {o q q' e1 e2 e3 e4 d1 d2 iq iq' ii zq zq' z1 zi z2q z2p vp : K}
    {x : o ⟶ q} {Mr : q ⟶ q'} {x' : o ⟶ q'} {LS : q' ⟶ e1} {C1 : e1 ⟶ e2} {N1 : e2 ⟶ e3}
    {LR : q ⟶ d1} {M2 : d1 ⟶ e1} {CR1 : d1 ⟶ d2} {M3 : d2 ⟶ e2}
    {LQ : q ⟶ iq} {aI : iq ⟶ d1} {l r : o ⟶ ii} {ix : ii ⟶ iq} {CQ : iq ⟶ zq} {aZ : zq ⟶ d2} {Cx : ii ⟶ zq}
    {M4 : zq ⟶ zq'} {aZ' : zq' ⟶ e2} {N4 : zq' ⟶ z1} {aT : z1 ⟶ e3} {NM : zq ⟶ z1}
    {LQ' : q' ⟶ iq'} {aI' : iq' ⟶ e1} {ix' : ii ⟶ iq'} {CQ' : iq' ⟶ zq'}
    {CI : ii ⟶ zi} {jx : zi ⟶ zq} {jx₁ jx' : zi ⟶ zq'}
    {c21 : e1 ⟶ e4} {h1 : e4 ⟶ e3} {c2Q : iq' ⟶ z2q} {a2 : z2q ⟶ e4} {c2x' : ii ⟶ z2q}
    {c2cM : ii ⟶ z2p} {ib' : z2p ⟶ z2q} {hb : z2p ⟶ z1} {hQ : z2q ⟶ z1} {cc : ii ⟶ vp} {nm : vp ⟶ z2p} {bb : vp ⟶ zq}
    (k2 : Mr ≫ LS ⟶ LR ≫ M2) (k3 : M2 ≫ C1 ⟶ CR1 ≫ M3) (lamR : LR ⟶ LQ ≫ aI) (k5 : x ≫ LQ ⟶ l ≫ ix)
    (k6 : aI ≫ CR1 ⟶ CQ ≫ aZ) (ubm : ix ≫ CQ ⟶ Cx) (k8 : aZ ≫ M3 ⟶ M4 ≫ aZ') (k12 : aZ' ≫ N1 ⟶ N4 ≫ aT)
    (k13 : M4 ≫ N4 ⟶ NM)
    (φ : x ≫ Mr ⟶ x') (lamS : LS ⟶ LQ' ≫ aI') (Lx' : x' ≫ LQ' ⟶ l ≫ ix') (k6C' : aI' ≫ C1 ⟶ CQ' ≫ aZ')
    (bum : CI ≫ jx ≅ Cx) (bi' : ix' ≫ CQ' ≅ CI ≫ jx') (tlc : jx ≫ M4 ≅ jx₁) (mφ : jx₁ ≅ jx')
    (CE : x ≫ Mr ≫ LS ≫ C1 ⟶ l ≫ Cx ≫ M4 ≫ aZ') (PX₁ : (x ≫ Mr) ≫ LS ≫ C1 ⟶ l ≫ CI ≫ jx₁ ≫ aZ')
    (PX' : x' ≫ LS ≫ C1 ⟶ l ≫ CI ≫ jx' ≫ aZ')
    (θi : LS ≫ C1 ≫ N1 ⟶ (LS ≫ c21) ≫ h1) (hlc : x' ≫ (LS ≫ c21) ⟶ (l ≫ c2x') ≫ a2)
    (fin : l ≫ c2x' ⟶ (r ≫ c2cM) ≫ ib') (Bf : (ib' ≫ a2) ≫ h1 ⟶ hb ≫ aT) (ss : c2cM ⟶ cc ≫ nm)
    (nbh : (r ≫ cc ≫ nm) ≫ hb ⟶ l ≫ Cx ≫ NM)
    (rsl2 : c21 ≫ h1 ≅ C1 ≫ N1) (rsl : c2Q ≫ hQ ≅ CQ' ≫ N4)
    (k62 : aI' ≫ c21 ⟶ c2Q ≫ a2) (ubm2 : ix' ≫ c2Q ⟶ c2x') (ups : l ≅ r) (sp : c2x' ⟶ c2cM ≫ ib')
    (k6h : a2 ≫ h1 ⟶ hQ ≫ aT) (B5 : ib' ≫ hQ ⟶ hb) (nB : nm ≫ hb ⟶ bb ≫ NM) (nS : cc ≫ bb ⟶ Cx)
    (hCE : CE = 𝟙 _ ⊗≫ x ◁ k2 ▷ C1 ⊗≫ x ◁ LR ◁ k3 ⊗≫ x ◁ lamR ▷ (CR1 ≫ M3) ⊗≫ k5 ▷ (aI ≫ CR1 ≫ M3) ⊗≫
      l ◁ ix ◁ k6 ▷ M3 ⊗≫ l ◁ ubm ▷ (aZ ≫ M3) ⊗≫ l ◁ Cx ◁ k8 ⊗≫ 𝟙 _)
    (hCEP : CE = 𝟙 _ ⊗≫ PX₁ ⊗≫ l ◁ CI ◁ tlc.inv ▷ aZ' ⊗≫ l ◁ bum.hom ▷ (M4 ≫ aZ') ⊗≫ 𝟙 _)
    (hnat : φ ▷ (LS ≫ C1) ≫ PX' = PX₁ ≫ l ◁ (CI ◁ (mφ.hom ▷ aZ')))
    (hPX' : PX' = 𝟙 _ ⊗≫ x' ◁ lamS ▷ C1 ⊗≫ Lx' ▷ (aI' ≫ C1) ⊗≫ l ◁ ix' ◁ k6C' ⊗≫ l ◁ bi'.hom ▷ aZ' ⊗≫ 𝟙 _)
    (hθ : θi = LS ◁ rsl2.inv ≫ (α_ _ _ _).inv)
    (hhlc : hlc = 𝟙 _ ⊗≫ x' ◁ lamS ▷ c21 ⊗≫ Lx' ▷ (aI' ≫ c21) ⊗≫ l ◁ ix' ◁ k62 ⊗≫ l ◁ ubm2 ▷ a2 ⊗≫ 𝟙 _)
    (hfin : fin = ups.hom ▷ c2x' ≫ r ◁ sp ≫ (α_ _ _ _).inv)
    (hBf : Bf = 𝟙 _ ⊗≫ ib' ◁ k6h ⊗≫ B5 ▷ aT ⊗≫ 𝟙 _)
    (hnbh : nbh = 𝟙 _ ⊗≫ r ◁ cc ◁ nB ⊗≫ r ◁ nS ▷ NM ⊗≫ ups.inv ▷ (Cx ≫ NM) ⊗≫ 𝟙 _)
    (hcube : 𝟙 (aI' ≫ c21 ≫ h1) ⊗≫ k62 ▷ h1 ⊗≫ c2Q ◁ k6h ⊗≫ rsl.hom ▷ aT ⊗≫ 𝟙 (CQ' ≫ N4 ≫ aT) =
      𝟙 (aI' ≫ c21 ≫ h1) ⊗≫ aI' ◁ rsl2.hom ⊗≫ k6C' ▷ N1 ⊗≫ CQ' ◁ k12 ⊗≫ 𝟙 (CQ' ≫ N4 ≫ aT))
    (hT : 𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ bi'.hom ▷ N4 ⊗≫ CI ◁ mφ.inv ▷ N4 ⊗≫ CI ◁ tlc.inv ▷ N4 ⊗≫ bum.hom ▷ (M4 ≫ N4) ⊗≫
        Cx ◁ k13 ⊗≫ 𝟙 (Cx ≫ NM) =
      𝟙 (ix' ≫ CQ' ≫ N4) ⊗≫ ix' ◁ rsl.inv ⊗≫ ubm2 ▷ hQ ⊗≫ sp ▷ hQ ⊗≫ c2cM ◁ B5 ⊗≫ ss ▷ hb ⊗≫ cc ◁ nB ⊗≫
        nS ▷ NM ⊗≫ 𝟙 (Cx ≫ NM)) :
    𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ x ◁ k2 ▷ (C1 ≫ N1) ⊗≫ x ◁ LR ◁ k3 ▷ N1 ⊗≫ x ◁ lamR ▷ (CR1 ≫ M3 ≫ N1) ⊗≫
        k5 ▷ (aI ≫ CR1 ≫ M3 ≫ N1) ⊗≫ l ◁ ix ◁ k6 ▷ (M3 ≫ N1) ⊗≫ l ◁ ubm ▷ (aZ ≫ M3 ≫ N1) ⊗≫ l ◁ Cx ◁ k8 ▷ N1 ⊗≫
        l ◁ Cx ◁ M4 ◁ k12 ⊗≫ l ◁ Cx ◁ k13 ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) =
      𝟙 (x ≫ Mr ≫ LS ≫ C1 ≫ N1) ⊗≫ φ ▷ (LS ≫ C1 ≫ N1) ⊗≫ x' ◁ θi ⊗≫ hlc ▷ h1 ⊗≫ fin ▷ (a2 ≫ h1) ⊗≫
        (r ≫ c2cM) ◁ Bf ⊗≫ (r ◁ ss) ▷ (hb ≫ aT) ⊗≫ nbh ▷ aT ⊗≫ 𝟙 (l ≫ Cx ≫ NM ≫ aT) := by
  rw [left_abs k2 k3 lamR k5 k6 ubm k8 k12 k13 φ lamS Lx' k6C' bum bi' tlc mφ CE PX₁ PX' hCE hCEP hnat hPX',
    right_abs k12 φ lamS Lx' k6C' θi hlc fin Bf ss nbh rsl2 rsl k62 ubm2 ups sp k6h B5 nB nS hθ hhlc hfin hBf hnbh hcube,
    hT]

end Cattrace.HeadSourceCellsLowerSquareAbstract
