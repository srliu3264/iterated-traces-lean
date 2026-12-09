import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The sink-back square, abstractly: the slide side of the tail against the lower sink phase, in any bicategory

Five theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G1 hand SK for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G1/direct_plans/SK/tools/gen_abs.py`). One letter per 1-cell, and one
letter per cell or per block of cells that stays together; the facts of the monoidal bicategory enter as hypotheses. The only
application is `sinkBackSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack`), which proves the proposition
`SinkBackSquare dR dS` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly` (labelled (N-ρ) there and in the
declaration docstring of `sinkBack_abs`). `⊙` is the composition of 1-cells in diagrammatic order; `a°`, `l°`, `r°` are the associator and
the unitors of the bicategory.

**The letters** (read off the types of the cells that the application passes). `R`, `S` are 0-cells with raw upper events `dR`, `dS`;
`R' = dR.dual`, `S' = dS.dual`, `V = S ⊗ S'`, `I` the unit 0-cell, `U_X` the identity 1-cell; `b` the braiding, `a`, `a•` the associator and its
adjoint inverse, `R_X`, `L_X` the unitors; `e = dS.ev : V ⟶ I` and `f = dR.ev : R ⊗ R' ⟶ I` the sinks, `β = b_{S',S}`, `c = b_{R',R}`, and
`ê_S = β ⊙ e`, `ê_R = c ⊙ f` the braided sinks.

The 1-cells:
* before the braiding, `A1 = a_{R,S',S} ⊗ U_{R'}`, `B1 = (U_R ⊗ β) ⊗ U_{R'}`, `E1 = (U_R ⊗ e) ⊗ U_{R'}`, `BE1 = (U_R ⊗ ê_S) ⊗ U_{R'}`,
  `P1 = R_R ⊗ U_{R'}`;
* the braidings `br = b_{R,R'}`, `b3 = b_{R⊗I,R'}`, `b2 = b_{R⊗V,R'}`, `b1 = b_{R⊗(S'⊗S),R'}`, `b0 = b_{(R⊗S')⊗S,R'}`;
* behind the braiding, `A2 = U_{R'} ⊗ a_{R,S',S}`, `B2 = U_{R'} ⊗ (U_R ⊗ β)`, `E2 = U_{R'} ⊗ (U_R ⊗ e)`, `BE2 = U_{R'} ⊗ (U_R ⊗ ê_S)`,
  `P2 = U_{R'} ⊗ R_R`;
* the associators `q1 = a•_{R',R⊗S',S}`, `q2 = a•_{R',R,S'} ⊗ U_S`, `q3 = a_{R'⊗R,S',S}`, `s1 = a_{R',R,S'⊗S}`, `s2 = a_{R',R,V}`,
  `g2 = a•_{R',R,V}`, `s3 = a_{R',R,I}`;
* behind the associators, `B3 = U_{R'⊗R} ⊗ β`, `E3 = U_{R'⊗R} ⊗ e`, `BE3 = U_{R'⊗R} ⊗ ê_S`, `r2 = R_{R'⊗R}`, `cV = c ⊗ U_V`, `fe = f ⊗ e`,
  `cb = c ⊗ β`, `cfI = ê_R ⊗ U_I`, `ee = ê_R ⊗ ê_S`, `rI = R_I`, `lI = L_I`;
* in `sinkBack_abs_unit` also `cI = c ⊗ U_I`, `r3 = R_{R⊗R'}`, `E4 = U_{R⊗R'} ⊗ e`, `fI = f ⊗ U_I`, `ce = c ⊗ e`, `cfe = ê_R ⊗ e`.

The cells:
* `Nu`, `Nv`, `Nw`, `Nt`, `Nvw`, the pseudonaturality cells of the braiding at the single letters `a_{R,S',S}`, `U_R ⊗ β`, `U_R ⊗ e`,
  `R_R`, `U_R ⊗ ê_S` (second slot `U_{R'}`);
* `SP1`, `SP2`, the splits of `(U_R ⊗ ê_S) ⊗ U_{R'}` and of `U_{R'} ⊗ (U_R ⊗ ê_S)` into their two letters;
* `SBH`, `BU`, `K14`, the cells of the braiding at the words `(U_R ⊗ e) ⊙ R_R`, `a_{R,S',S} ⊙ (U_R ⊗ β)`, `a_{R,S',S} ⊙ (U_R ⊗ ê_S) ⊙ R_R`,
  each between its two tensorators — the head of `sinkBack e f`, the cell `braidUnsplit`, and the cell k14 of the lower sink phase at
  the braided events;
* `π = pentagonInvPair R' R S' S`; `η = assocUnit R' R V`, `ε = assocCounit R' R V`;
* `K16b`, `K16e`, `K16be`, the cell `k16Gen R' R −` (the associator past `U_{R'} ⊗ (U_R ⊗ −)`) at `β`, `e`, `ê_S`; `M3`, the tensorator
  merging `B3 ⊙ E3` into `BE3`;
* `U2 = (rightTwoUnitor R' R)⁻¹`; `υ : R_I ⟹ L_I` (`unitorsAgreeIso` inverted);
* `DL`, the four cells of `sinkBackTail e f` between `(rightTwoUnitor R' R)⁻¹` and `υ` — `(runitNat c)⁻¹`, the interchange of `e` with `c`,
  `(runitNat f)⁻¹`, `unitBlockMerge f e`;
* `MB = unitBlockMerge c β`; `NS = neckSnk dS dR`;
* `K18 = (runitNat ê_R)⁻¹` and `K19 = unitBlockMerge ê_R ê_S`, the cells k18, k19 of the lower sink phase at the braided sinks;
* in `sinkBack_abs_unit` further `RNc = (runitNat c)⁻¹`, `RNf = (runitNat f)⁻¹`, the merges `UBce = unitBlockMerge c e`,
  `BUce = blockUnitMerge c e`, `UBfe = unitBlockMerge f e`, `UBcfe = unitBlockMerge ê_R e`, and the tensorators
  `TR = tensorRightComp c f I`, `CT = compTensorRightId e c f`, `TRr = tensorIdCompRight e c f`, `TL = tensorIdCompLeft ê_R β e`.

**The theorems.**
* `sinkBack_abs` — an equation of 2-cells from `A1 ⊙ BE1 ⊙ P1 ⊙ br ⊙ c ⊙ f` to `b0 ⊙ q1 ⊙ q2 ⊙ q3 ⊙ ee ⊙ lI`: the thirteen blocks of the slide
  side — `SP1`, `SBH`, `ε⁻¹`, `K16e`, `U2`, `DL`, `υ`, `BU`, `π`, `K16b`, `η⁻¹`, `MB`, `NS`, each whiskered into its place — compose to the
  seven cells `K14`, `π`, `K16be`, `U2`, `K18`, `K19`, `υ` of the lower sink phase. Its hypotheses are three regions and one triangle
  identity:
  - `hA` (the braid region): `SP1`, `SBH`, `BU` compose to `K14` followed by `SP2` behind the braiding;
  - `hC` (the associator region): `SP2`, `K16b`, `K16e` and `M3` compose to `K16be`;
  - `hD` (the unit block): `DL`, `MB`, `NS` compose to `M3`, `K18`, `K19`;
  - `tri`: the left triangle identity `(η ▷ s2) ; a° ; (s2 ◁ ε) = l° ; r°⁻¹` of the adjoint equivalence `s2 ⊣ g2`, which removes the pair
    `ε⁻¹`, `η⁻¹`.
* `sinkBack_abs_left`, `sinkBack_abs_right` — the two sides of `sinkBack_abs` brought to ONE middle chain of ten cells (`K14`, `π`, `SP2`,
  `K16b`, `K16e`, `U2`, `DL`, `υ`, `MB`, `NS`): the left side from `hA` and `tri` (three interchanges), the right side from `hC` and `hD` (two
  interchanges). `sinkBack_abs` is the first followed by the second read backwards.
* `sinkBack_abs_braid` — `hA` from the passes of the single letters: `SBH`, `BU`, `K14` are given as the passes of their letters (`hSBH`,
  `hBU`, `hK14`), and the split `SP1` followed by the passes `Nw`, `Nv` is the pass `Nvw` of the composite letter followed by the split `SP2`
  (`hN`). Two interchanges.
* `sinkBack_abs_unit` — `hD` (with the merge `M3` an isomorphism) from the composition laws of its cells: `DL` is its four cells (`hDL`);
  `K18` is `RNc`, `RNf` and `TR` (`hK18`); `K19` is `M3⁻¹`, `UBcfe` and `TL` (`hK19`); `UBcfe` is `TR⁻¹`, `UBce` and `CT` (`hUB`); `CT` behind
  `BUce` is `UBfe` and `TRr` (`hCT`); `TRr` and `TL` are `MB` and `NS` (`hTL`). Four interchanges, three cancellations of an isomorphism
  against its inverse.

Every proof is a chain of equalities whose steps are an interchange (`whisker_exchange`), a hypothesis, a cancellation, or a
re-bracketing proved by the tactic `bicategory`.

**Source.** No document states them; they are the bookkeeping of `sinkBackSquare`, separated from the monoidal bicategory so that each
step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SinkBackAbstract

/-- **The braid region** (`hA` of `sinkBack_abs`) from the passes of the single letters: `SBH`, `BU`, `K14` are given as the passes
of their letters (`hSBH`, `hBU`, `hK14`: the composition axiom of the braiding with its tensorators cancelled), and the pass `Nvw` of
the composite letter is the passes of its two letters between the splits (`hN`: the 2-naturality of the braiding at the split).
Two interchanges. -/
theorem sinkBack_abs_braid
    {C : Type u} [Bicategory.{w, v} C] {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : C}
    {A1 : x0 ⟶ x1} {BE1 : x1 ⟶ x3} {B1 : x1 ⟶ x2} {E1 : x2 ⟶ x3} {P1 : x3 ⟶ x4} {br : x4 ⟶ y4} {b0 : x0 ⟶ y0} {b2 : x2 ⟶ y2}
    {A2 : y0 ⟶ y1} {B2 : y1 ⟶ y2} {E2 : y2 ⟶ y3} {BE2 : y1 ⟶ y3} {P2 : y3 ⟶ y4} {b1 : x1 ⟶ y1} {b3 : x3 ⟶ y3}
    (SP1 : BE1 ⟶ B1 ≫ E1) (SP2 : BE2 ⟶ B2 ≫ E2)
    (Nu : A1 ≫ b1 ⟶ b0 ≫ A2) (Nv : B1 ≫ b2 ⟶ b1 ≫ B2) (Nw : E1 ≫ b3 ⟶ b2 ≫ E2) (Nt : P1 ≫ br ⟶ b3 ≫ P2)
    (Nvw : BE1 ≫ b3 ⟶ b1 ≫ BE2)
    (SBH : E1 ≫ P1 ≫ br ⟶ b2 ≫ E2 ≫ P2) (BU : A1 ≫ B1 ≫ b2 ⟶ b0 ≫ A2 ≫ B2)
    (K14 : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ BE2 ≫ P2)
    (hSBH : SBH =
        𝟙 (E1 ≫ P1 ≫ br) ⊗≫ E1 ◁ Nt ⊗≫ Nw ▷ P2 ⊗≫ 𝟙 (b2 ≫ E2 ≫ P2))
    (hBU : BU =
        𝟙 (A1 ≫ B1 ≫ b2) ⊗≫ A1 ◁ Nv ⊗≫ Nu ▷ B2 ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2))
    (hK14 : K14 =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ (A1 ≫ BE1) ◁ Nt ⊗≫ A1 ◁ (Nvw ▷ P2) ⊗≫ Nu ▷ (BE2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ BE2 ≫ P2))
    (hN :
      (𝟙 (BE1 ≫ b3) ⊗≫ SP1 ▷ b3 ⊗≫ B1 ◁ Nw ⊗≫ Nv ▷ E2 ⊗≫ 𝟙 (b1 ≫ B2 ≫ E2) : BE1 ≫ b3 ⟶ b1 ≫ B2 ≫ E2) =
        𝟙 (BE1 ≫ b3) ⊗≫ Nvw ⊗≫ b1 ◁ SP2 ⊗≫ 𝟙 (b1 ≫ B2 ≫ E2))
    :
      (𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br)) ⊗≫ (A1 ≫ B1) ◁ SBH ⊗≫ BU ▷ (E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ K14 ⊗≫ (b0 ≫ A2) ◁ (SP2 ▷ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
  obtain ⟨XN, hXN⟩ : ∃ X : BE1 ≫ b3 ⟶ b1 ≫ B2 ≫ E2, X =
        𝟙 (BE1 ≫ b3) ⊗≫ SP1 ▷ b3 ⊗≫ B1 ◁ Nw ⊗≫ Nv ▷ E2 ⊗≫ 𝟙 (b1 ≫ B2 ≫ E2) := ⟨_, rfl⟩
  have hN' := hXN.trans hN
  calc _
      = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br) ≫ (B1 ≫ E1) ◁ Nt) ⊗≫ (A1 ≫ B1) ◁ (Nw ▷ P2) ⊗≫ A1 ◁ (Nv ▷ (E2 ≫ P2)) ⊗≫
          Nu ▷ (B2 ≫ E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
          rw [hSBH, hBU]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ A1 ◁ (BE1 ◁ Nt ≫ SP1 ▷ (b3 ≫ P2)) ⊗≫ (A1 ≫ B1) ◁ (Nw ▷ P2) ⊗≫ A1 ◁ (Nv ▷ (E2 ≫ P2)) ⊗≫
          Nu ▷ (B2 ≫ E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
          rw [← whisker_exchange]
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ (A1 ≫ BE1) ◁ Nt ⊗≫ A1 ◁ (XN ▷ P2) ⊗≫ Nu ▷ (B2 ≫ E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
          rw [hXN]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ (A1 ≫ BE1) ◁ Nt ⊗≫ A1 ◁ (Nvw ▷ P2) ⊗≫ ((A1 ≫ b1) ◁ SP2 ≫ Nu ▷ (B2 ≫ E2)) ▷ P2 ⊗≫
          𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
          rw [hN']
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ (A1 ≫ BE1) ◁ Nt ⊗≫ A1 ◁ (Nvw ▷ P2) ⊗≫ (Nu ▷ BE2 ≫ (b0 ≫ A2) ◁ SP2) ▷ P2 ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
          rw [whisker_exchange]
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ K14 ⊗≫ (b0 ≫ A2) ◁ (SP2 ▷ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := by
          rw [hK14]
          bicategory

/-- **The unit block** (`hD` of `sinkBack_abs`, with the merge `M3` an isomorphism) from the composition laws of its cells: `K18`
is the naturality cells `RNc`, `RNf` of the unitor at the two letters and the tensorator `TR` (`hK18`); `K19` is the split `M3⁻¹`,
the merge `UBcfe` at the composite first block and `TL` (`hK19`), `UBcfe` is `TR⁻¹`, `UBce` and `CT` (`hUB`); `CT` behind the merge
`BUce` is `UBfe` and `TRr` (`hCT`); `TRr` and `TL` are the merge `MB` and the tensorator `NS` (`hTL`). Four interchanges, three
cancellations of an isomorphism against its inverse. -/
theorem sinkBack_abs_unit
    {C : Type u} [Bicategory.{w, v} C] {x4 y4 z1 z2 z3 z2' z3' t i : C}
    {c : y4 ⟶ x4} {f : x4 ⟶ i} {B3 : z1 ⟶ z2} {E3 : z2 ⟶ z3} {BE3 : z1 ⟶ z3} {r2 : z3 ⟶ y4} {cV : z2 ⟶ z2'} {fe : z2' ⟶ t}
    {rI : t ⟶ i} {cb : z1 ⟶ z2'} {cfI : z3 ⟶ t} {ee : z1 ⟶ t} {cI : z3 ⟶ z3'} {r3 : z3' ⟶ x4} {E4 : z2' ⟶ z3'} {fI : z3' ⟶ t}
    {ce : z2 ⟶ z3'} {cfe : z2 ⟶ t}
    (RNc : r2 ≫ c ⟶ cI ≫ r3) (RNf : r3 ≫ f ⟶ fI ≫ rI) (UBce : E3 ≫ cI ⟶ ce) (BUce : cV ≫ E4 ≅ ce) (UBfe : E4 ≫ fI ⟶ fe)
    (MB : B3 ≫ cV ⟶ cb) (NS : cb ≫ fe ⟶ ee) (M3 : B3 ≫ E3 ≅ BE3) (TR : cI ≫ fI ≅ cfI)
    (CT : ce ≫ fI ⟶ cfe) (TL : B3 ≫ cfe ⟶ ee) (TRr : cV ≫ fe ⟶ cfe) (UBcfe : E3 ≫ cfI ⟶ cfe)
    (DL : E3 ≫ r2 ≫ c ≫ f ⟶ cV ≫ fe ≫ rI) (K18 : r2 ≫ c ≫ f ⟶ cfI ≫ rI) (K19 : BE3 ≫ cfI ⟶ ee)
    (hDL : DL =
        𝟙 (E3 ≫ r2 ≫ c ≫ f) ⊗≫ E3 ◁ (RNc ▷ f) ⊗≫ (UBce ≫ BUce.inv) ▷ (r3 ≫ f) ⊗≫ (cV ≫ E4) ◁ RNf ⊗≫ cV ◁ (UBfe ▷ rI) ⊗≫ 𝟙 (cV ≫ fe ≫ rI))
    (hK18 : K18 =
        𝟙 (r2 ≫ c ≫ f) ⊗≫ RNc ▷ f ⊗≫ cI ◁ RNf ⊗≫ TR.hom ▷ rI ⊗≫ 𝟙 (cfI ≫ rI))
    (hK19 : K19 =
        𝟙 (BE3 ≫ cfI) ⊗≫ M3.inv ▷ cfI ⊗≫ B3 ◁ UBcfe ⊗≫ TL ⊗≫ 𝟙 (ee))
    (hUB : UBcfe =
        𝟙 (E3 ≫ cfI) ⊗≫ E3 ◁ TR.inv ⊗≫ UBce ▷ fI ⊗≫ CT ⊗≫ 𝟙 (cfe))
    (hCT :
      (𝟙 (cV ≫ E4 ≫ fI) ⊗≫ BUce.hom ▷ fI ⊗≫ CT ⊗≫ 𝟙 (cfe) : cV ≫ E4 ≫ fI ⟶ cfe) =
        𝟙 (cV ≫ E4 ≫ fI) ⊗≫ cV ◁ UBfe ⊗≫ TRr ⊗≫ 𝟙 (cfe))
    (hTL :
      (𝟙 (B3 ≫ cV ≫ fe) ⊗≫ B3 ◁ TRr ⊗≫ TL ⊗≫ 𝟙 (ee) : B3 ≫ cV ≫ fe ⟶ ee) =
        𝟙 (B3 ≫ cV ≫ fe) ⊗≫ MB ▷ fe ⊗≫ NS ⊗≫ 𝟙 (ee))
    :
      (𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ B3 ◁ DL ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) : B3 ≫ E3 ≫ r2 ≫ c ≫ f ⟶ ee ≫ rI) =
        𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ M3.hom ▷ (r2 ≫ c ≫ f) ⊗≫ BE3 ◁ K18 ⊗≫ K19 ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
  obtain ⟨X, hX⟩ : ∃ X : r2 ≫ c ≫ f ⟶ cI ≫ fI ≫ rI, X =
        𝟙 (r2 ≫ c ≫ f) ⊗≫ RNc ▷ f ⊗≫ cI ◁ RNf ⊗≫ 𝟙 (cI ≫ fI ≫ rI) := ⟨_, rfl⟩
  obtain ⟨XTL, hXTL⟩ : ∃ X : B3 ≫ cV ≫ fe ⟶ ee, X =
        𝟙 (B3 ≫ cV ≫ fe) ⊗≫ MB ▷ fe ⊗≫ NS ⊗≫ 𝟙 (ee) := ⟨_, rfl⟩
  obtain ⟨YCT, hYCT⟩ : ∃ X : cV ≫ E4 ≫ fI ⟶ cfe, X =
        𝟙 (cV ≫ E4 ≫ fI) ⊗≫ cV ◁ UBfe ⊗≫ TRr ⊗≫ 𝟙 (cfe) := ⟨_, rfl⟩
  have hTL' := hXTL.trans hTL.symm
  have hCT' := hYCT.trans hCT.symm
  have hL :
      (𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ B3 ◁ DL ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) : B3 ≫ E3 ≫ r2 ≫ c ≫ f ⟶ ee ≫ rI) =
        𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
    calc _
        = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ (RNc ▷ f) ⊗≫ B3 ◁ (UBce ▷ (r3 ≫ f)) ⊗≫ B3 ◁ (BUce.inv ▷ (r3 ≫ f) ≫ (cV ≫ E4) ◁ RNf) ⊗≫
          (B3 ≫ cV) ◁ (UBfe ▷ rI) ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [hDL]
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ (RNc ▷ f) ⊗≫ B3 ◁ (UBce ▷ (r3 ≫ f)) ⊗≫ B3 ◁ (ce ◁ RNf ≫ BUce.inv ▷ (fI ≫ rI)) ⊗≫
          (B3 ≫ cV) ◁ (UBfe ▷ rI) ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [← whisker_exchange]
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ (RNc ▷ f) ⊗≫ B3 ◁ (UBce ▷ (r3 ≫ f) ≫ ce ◁ RNf) ⊗≫ B3 ◁ (BUce.inv ▷ (fI ≫ rI)) ⊗≫
          (B3 ≫ cV) ◁ (UBfe ▷ rI) ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ (RNc ▷ f) ⊗≫ B3 ◁ ((E3 ≫ cI) ◁ RNf ≫ UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (BUce.inv ▷ (fI ≫ rI)) ⊗≫
          (B3 ≫ cV) ◁ (UBfe ▷ rI) ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [← whisker_exchange]
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (BUce.inv ▷ (fI ≫ rI)) ⊗≫ (B3 ≫ cV) ◁ (UBfe ▷ rI) ⊗≫
          XTL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [hX, hXTL]
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (BUce.inv ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (YCT ▷ rI) ⊗≫
          TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [hTL', hYCT]
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ ((BUce.inv ≫ BUce.hom) ▷ (fI ≫ rI)) ⊗≫
          B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [hCT']
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [Iso.inv_hom_id]
            bicategory
  have hR :
      (𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ M3.hom ▷ (r2 ≫ c ≫ f) ⊗≫ BE3 ◁ K18 ⊗≫ K19 ▷ rI ⊗≫ 𝟙 (ee ≫ rI) : B3 ≫ E3 ≫ r2 ≫ c ≫ f ⟶ ee ≫ rI) =
        𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
    calc _
        = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (M3.hom ▷ (r2 ≫ c ≫ f) ≫ BE3 ◁ X) ⊗≫ BE3 ◁ (TR.hom ▷ rI) ⊗≫ M3.inv ▷ (cfI ≫ rI) ⊗≫
          (B3 ≫ E3) ◁ (TR.inv ▷ rI) ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [hK18, hK19, hUB, hX]
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ ((B3 ≫ E3) ◁ X ≫ M3.hom ▷ (cI ≫ fI ≫ rI)) ⊗≫ BE3 ◁ (TR.hom ▷ rI) ⊗≫ M3.inv ▷ (cfI ≫ rI) ⊗≫
          (B3 ≫ E3) ◁ (TR.inv ▷ rI) ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [← whisker_exchange]
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ M3.hom ▷ (cI ≫ fI ≫ rI) ⊗≫ (BE3 ◁ TR.hom ≫ M3.inv ▷ cfI) ▷ rI ⊗≫
          (B3 ≫ E3) ◁ (TR.inv ▷ rI) ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ M3.hom ▷ (cI ≫ fI ≫ rI) ⊗≫ (M3.inv ▷ (cI ≫ fI) ≫ (B3 ≫ E3) ◁ TR.hom) ▷ rI ⊗≫
          (B3 ≫ E3) ◁ (TR.inv ▷ rI) ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [whisker_exchange]
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ ((M3.hom ≫ M3.inv) ▷ (cI ≫ fI)) ▷ rI ⊗≫ (B3 ≫ E3) ◁ ((TR.hom ≫ TR.inv) ▷ rI) ⊗≫
          B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            bicategory
      _ = 𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ (B3 ≫ E3) ◁ X ⊗≫ B3 ◁ (UBce ▷ (fI ≫ rI)) ⊗≫ B3 ◁ (CT ▷ rI) ⊗≫ TL ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := by
            rw [Iso.hom_inv_id, Iso.hom_inv_id]
            bicategory
  exact hL.trans hR.symm

/-- The slide side brought to the middle chain: the head of `sinkBack` and `braidUnsplit` become `K14` and the split behind the
braiding (`hA`), the pair `ε⁻¹`, `η⁻¹` is removed by the triangle identity; three interchanges. -/
theorem sinkBack_abs_left
    {C : Type u} [Bicategory.{w, v} C] {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z0' z1 z2 z3 z2' t i : C}
    {A1 : x0 ⟶ x1} {BE1 : x1 ⟶ x3} {B1 : x1 ⟶ x2} {E1 : x2 ⟶ x3} {P1 : x3 ⟶ x4} {br : x4 ⟶ y4} {c : y4 ⟶ x4} {f : x4 ⟶ i}
    {b0 : x0 ⟶ y0} {b2 : x2 ⟶ y2} {A2 : y0 ⟶ y1} {B2 : y1 ⟶ y2} {E2 : y2 ⟶ y3} {BE2 : y1 ⟶ y3} {P2 : y3 ⟶ y4} {q1 : y0 ⟶ z0}
    {q2 : z0 ⟶ z0'} {q3 : z0' ⟶ z1} {s1 : z1 ⟶ y1} {s2 : z2 ⟶ y2} {g2 : y2 ⟶ z2} {s3 : z3 ⟶ y3} {B3 : z1 ⟶ z2} {E3 : z2 ⟶ z3}
    {r2 : z3 ⟶ y4} {cV : z2 ⟶ z2'} {fe : z2' ⟶ t} {rI : t ⟶ i} {lI : t ⟶ i} {cb : z1 ⟶ z2'} {ee : z1 ⟶ t}
    (SP1 : BE1 ⟶ B1 ≫ E1) (SBH : E1 ≫ P1 ≫ br ⟶ b2 ≫ E2 ≫ P2) (BU : A1 ≫ B1 ≫ b2 ⟶ b0 ≫ A2 ≫ B2)
    (K14 : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ BE2 ≫ P2) (SP2 : BE2 ⟶ B2 ≫ E2)
    (π : A2 ≅ q1 ≫ q2 ≫ q3 ≫ s1) (η : 𝟙 z2 ≅ s2 ≫ g2) (ε : g2 ≫ s2 ≅ 𝟙 y2)
    (K16b : s1 ≫ B2 ⟶ B3 ≫ s2) (K16e : s2 ≫ E2 ⟶ E3 ≫ s3)
    (U2 : s3 ≫ P2 ⟶ r2) (DL : E3 ≫ r2 ≫ c ≫ f ⟶ cV ≫ fe ≫ rI) (υ : rI ⟶ lI)
    (MB : B3 ≫ cV ⟶ cb) (NS : cb ≫ fe ⟶ ee)
    (hA :
      (𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br)) ⊗≫ (A1 ≫ B1) ◁ SBH ⊗≫ BU ▷ (E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ K14 ⊗≫ (b0 ≫ A2) ◁ (SP2 ▷ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2))
    (tri : η.hom ▷ s2 ≫ (α_ s2 g2 s2).hom ≫ s2 ◁ ε.hom = (λ_ s2).hom ≫ (ρ_ s2).inv)
    :
      (𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br ≫ c ≫ f)) ⊗≫ (A1 ≫ B1) ◁ (SBH ▷ (c ≫ f)) ⊗≫
        (A1 ≫ B1 ≫ b2) ◁ (ε.inv ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (A1 ≫ B1 ≫ b2 ≫ g2) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫
        (A1 ≫ B1 ≫ b2 ≫ g2 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (A1 ≫ B1 ≫ b2 ≫ g2) ◁ DL ⊗≫ (A1 ≫ B1 ≫ b2 ≫ g2 ≫ cV ≫ fe) ◁ υ ⊗≫
        BU ▷ (g2 ≫ cV ≫ fe ≫ lI) ⊗≫ b0 ◁ (π.hom ▷ (B2 ≫ g2 ≫ cV ≫ fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (g2 ≫ cV ≫ fe ≫ lI)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (η.inv ▷ (cV ≫ fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫
        𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) : A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f ⟶ b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
  have tri' : s2 ◁ ε.inv ≫ (α_ s2 g2 s2).inv ≫ η.inv ▷ s2 = (ρ_ s2).hom ≫ (λ_ s2).inv := by
    have h : whiskerRightIso η s2 ≪≫ α_ s2 g2 s2 ≪≫ whiskerLeftIso s2 ε = λ_ s2 ≪≫ (ρ_ s2).symm := Iso.ext tri
    have h' := congrArg Iso.inv h
    simpa only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] using h'
  obtain ⟨Rt', hRt1⟩ : ∃ X : s2 ≫ E2 ≫ P2 ≫ c ≫ f ⟶ cV ≫ fe ≫ lI, X =
        𝟙 (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ⊗≫ K16e ▷ (P2 ≫ c ≫ f) ⊗≫ E3 ◁ (U2 ▷ (c ≫ f)) ⊗≫ DL ⊗≫ (cV ≫ fe) ◁ υ ⊗≫ 𝟙 (cV ≫ fe ≫ lI) := ⟨_, rfl⟩
  obtain ⟨Rt, hRt⟩ : ∃ X : E2 ≫ P2 ≫ c ≫ f ⟶ g2 ≫ cV ≫ fe ≫ lI, X =
        𝟙 (E2 ≫ P2 ≫ c ≫ f) ⊗≫ ε.inv ▷ (E2 ≫ P2 ≫ c ≫ f) ⊗≫ g2 ◁ Rt' ⊗≫ 𝟙 (g2 ≫ cV ≫ fe ≫ lI) := ⟨_, rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ X : A1 ≫ B1 ≫ b2 ⟶ b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ s2, X =
        𝟙 (A1 ≫ B1 ≫ b2) ⊗≫ BU ⊗≫ b0 ◁ (π.hom ▷ B2) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ K16b ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ s2) := ⟨_, rfl⟩
  obtain ⟨XA, hXA⟩ : ∃ X : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2, X =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br)) ⊗≫ (A1 ≫ B1) ◁ SBH ⊗≫ BU ▷ (E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ X : s2 ≫ E2 ≫ P2 ≫ c ≫ f ⟶ cV ≫ fe ≫ lI, X =
        𝟙 (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ⊗≫ s2 ◁ (ε.inv ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (s2 ≫ g2) ◁ Rt' ⊗≫ η.inv ▷ (cV ≫ fe ≫ lI) ⊗≫ 𝟙 (cV ≫ fe ≫ lI) := ⟨_, rfl⟩
  have hA' := hXA.trans hA
  have hT' : T = Rt' := by
    rw [hT]
    calc _
        = 𝟙 (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ⊗≫ s2 ◁ (ε.inv ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ ((s2 ≫ g2) ◁ Rt' ≫ η.inv ▷ (cV ≫ fe ≫ lI)) ⊗≫ 𝟙 (cV ≫ fe ≫ lI) := by
            bicategory
      _ = 𝟙 (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ⊗≫ s2 ◁ (ε.inv ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (η.inv ▷ (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ≫ 𝟙 z2 ◁ Rt') ⊗≫
            𝟙 (cV ≫ fe ≫ lI) := by
            rw [whisker_exchange]
      _ = 𝟙 (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ⊗≫ (s2 ◁ ε.inv ≫ (α_ s2 g2 s2).inv ≫ η.inv ▷ s2) ▷ (E2 ≫ P2 ≫ c ≫ f) ⊗≫ Rt' ⊗≫ 𝟙 (cV ≫ fe ≫ lI) := by
            bicategory
      _ = 𝟙 (s2 ≫ E2 ≫ P2 ≫ c ≫ f) ⊗≫ ((ρ_ s2).hom ≫ (λ_ s2).inv) ▷ (E2 ≫ P2 ≫ c ≫ f) ⊗≫ Rt' ⊗≫ 𝟙 (cV ≫ fe ≫ lI) := by
            rw [tri']
      _ = Rt' := by
            bicategory
  calc _
      = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br ≫ c ≫ f)) ⊗≫ (A1 ≫ B1) ◁ (SBH ▷ (c ≫ f)) ⊗≫
          ((A1 ≫ B1 ≫ b2) ◁ Rt ≫ Lt ▷ (g2 ≫ cV ≫ fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (η.inv ▷ (cV ≫ fe ≫ lI)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hRt, hRt1, hLt]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br ≫ c ≫ f)) ⊗≫ (A1 ≫ B1) ◁ (SBH ▷ (c ≫ f)) ⊗≫
          (Lt ▷ (E2 ≫ P2 ≫ c ≫ f) ≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ s2) ◁ Rt) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (η.inv ▷ (cV ≫ fe ≫ lI)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [whisker_exchange]
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br ≫ c ≫ f)) ⊗≫ (A1 ≫ B1) ◁ (SBH ▷ (c ≫ f)) ⊗≫ Lt ▷ (E2 ≫ P2 ≫ c ≫ f) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ T ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫
          𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hRt, hT]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br ≫ c ≫ f)) ⊗≫ (A1 ≫ B1) ◁ (SBH ▷ (c ≫ f)) ⊗≫ Lt ▷ (E2 ≫ P2 ≫ c ≫ f) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ Rt' ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫
          𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hT']
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ XA ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (B2 ≫ E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hXA, hLt, hRt1]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ ((A2 ◁ SP2 ≫ π.hom ▷ (B2 ≫ E2)) ▷ (P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hA']
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ ((π.hom ▷ BE2 ≫ (q1 ≫ q2 ≫ q3 ≫ s1) ◁ SP2) ▷ (P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [whisker_exchange]
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          bicategory

/-- The lower sink phase brought to the middle chain: `k16` at the composite sink is opened by `hC`, the cells k18, k19 at the
composite sinks by `hD`; two interchanges. -/
theorem sinkBack_abs_right
    {C : Type u} [Bicategory.{w, v} C] {x0 x1 x3 x4 y0 y1 y2 y3 y4 z0 z0' z1 z2 z3 z2' t i : C}
    {A1 : x0 ⟶ x1} {BE1 : x1 ⟶ x3} {P1 : x3 ⟶ x4} {br : x4 ⟶ y4} {c : y4 ⟶ x4} {f : x4 ⟶ i} {b0 : x0 ⟶ y0} {A2 : y0 ⟶ y1}
    {B2 : y1 ⟶ y2} {E2 : y2 ⟶ y3} {BE2 : y1 ⟶ y3} {P2 : y3 ⟶ y4} {q1 : y0 ⟶ z0} {q2 : z0 ⟶ z0'} {q3 : z0' ⟶ z1} {s1 : z1 ⟶ y1}
    {s2 : z2 ⟶ y2} {s3 : z3 ⟶ y3} {B3 : z1 ⟶ z2} {E3 : z2 ⟶ z3} {BE3 : z1 ⟶ z3} {r2 : z3 ⟶ y4} {cV : z2 ⟶ z2'} {fe : z2' ⟶ t}
    {rI : t ⟶ i} {lI : t ⟶ i} {cb : z1 ⟶ z2'} {cfI : z3 ⟶ t} {ee : z1 ⟶ t}
    (K14 : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ BE2 ≫ P2) (SP2 : BE2 ⟶ B2 ≫ E2)
    (π : A2 ≅ q1 ≫ q2 ≫ q3 ≫ s1)
    (K16b : s1 ≫ B2 ⟶ B3 ≫ s2) (K16e : s2 ≫ E2 ⟶ E3 ≫ s3) (K16be : s1 ≫ BE2 ⟶ BE3 ≫ s3) (M3 : B3 ≫ E3 ⟶ BE3)
    (U2 : s3 ≫ P2 ⟶ r2) (DL : E3 ≫ r2 ≫ c ≫ f ⟶ cV ≫ fe ≫ rI) (υ : rI ⟶ lI)
    (MB : B3 ≫ cV ⟶ cb) (NS : cb ≫ fe ⟶ ee) (K18 : r2 ≫ c ≫ f ⟶ cfI ≫ rI) (K19 : BE3 ≫ cfI ⟶ ee)
    (hC :
      (𝟙 (s1 ≫ BE2) ⊗≫ s1 ◁ SP2 ⊗≫ K16b ▷ E2 ⊗≫ B3 ◁ K16e ⊗≫ M3 ▷ s3 ⊗≫ 𝟙 (BE3 ≫ s3) : s1 ≫ BE2 ⟶ BE3 ≫ s3) = K16be)
    (hD :
      (𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ B3 ◁ DL ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) : B3 ≫ E3 ≫ r2 ≫ c ≫ f ⟶ ee ≫ rI) =
        𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ M3 ▷ (r2 ≫ c ≫ f) ⊗≫ BE3 ◁ K18 ⊗≫ K19 ▷ rI ⊗≫ 𝟙 (ee ≫ rI))
    :
      (𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16be ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ K18 ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K19 ▷ rI) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee) ◁ υ ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) : A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f ⟶ b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
  obtain ⟨XC, hXC⟩ : ∃ X : s1 ≫ BE2 ⟶ BE3 ≫ s3, X =
        𝟙 (s1 ≫ BE2) ⊗≫ s1 ◁ SP2 ⊗≫ K16b ▷ E2 ⊗≫ B3 ◁ K16e ⊗≫ M3 ▷ s3 ⊗≫ 𝟙 (BE3 ≫ s3) := ⟨_, rfl⟩
  obtain ⟨XD, hXD⟩ : ∃ X : B3 ≫ E3 ≫ r2 ≫ c ≫ f ⟶ ee ≫ rI, X =
        𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ M3 ▷ (r2 ≫ c ≫ f) ⊗≫ BE3 ◁ K18 ⊗≫ K19 ▷ rI ⊗≫ 𝟙 (ee ≫ rI) := ⟨_, rfl⟩
  obtain ⟨XMN, hXMN⟩ : ∃ X : B3 ≫ cV ≫ fe ⟶ ee, X =
        𝟙 (B3 ≫ cV ≫ fe) ⊗≫ MB ▷ fe ⊗≫ NS ⊗≫ 𝟙 (ee) := ⟨_, rfl⟩
  have hC' : K16be = XC := (hXC.trans hC).symm
  have hD' := hXD.trans hD.symm
  calc _
      = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (XC ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ K18 ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K19 ▷ rI) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee) ◁ υ ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hC']
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ ((M3 ▷ (s3 ≫ P2) ≫ BE3 ◁ U2) ▷ (c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ K18 ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K19 ▷ rI) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee) ◁ υ ⊗≫
          𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hXC]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (((B3 ≫ E3) ◁ U2 ≫ M3 ▷ r2) ▷ (c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ K18 ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K19 ▷ rI) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee) ◁ υ ⊗≫
          𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [← whisker_exchange]
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ XD ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee) ◁ υ ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hXD]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (XMN ▷ rI ≫ ee ◁ υ) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hD', hXMN]
          bicategory
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ ((B3 ≫ cV ≫ fe) ◁ υ ≫ XMN ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [← whisker_exchange]
    _ = 𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ s1) ◁ (SP2 ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ DL ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3 ≫ cV ≫ fe) ◁ υ ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫
          (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) := by
          rw [hXMN]
          bicategory

/-- **(N-ρ), abstractly**: the slide side of the sink square is the lower sink phase (module docstring). -/
theorem sinkBack_abs
    {C : Type u} [Bicategory.{w, v} C] {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z0' z1 z2 z3 z2' t i : C}
    {A1 : x0 ⟶ x1} {BE1 : x1 ⟶ x3} {B1 : x1 ⟶ x2} {E1 : x2 ⟶ x3} {P1 : x3 ⟶ x4} {br : x4 ⟶ y4} {c : y4 ⟶ x4} {f : x4 ⟶ i}
    {b0 : x0 ⟶ y0} {b2 : x2 ⟶ y2} {A2 : y0 ⟶ y1} {B2 : y1 ⟶ y2} {E2 : y2 ⟶ y3} {BE2 : y1 ⟶ y3} {P2 : y3 ⟶ y4} {q1 : y0 ⟶ z0}
    {q2 : z0 ⟶ z0'} {q3 : z0' ⟶ z1} {s1 : z1 ⟶ y1} {s2 : z2 ⟶ y2} {g2 : y2 ⟶ z2} {s3 : z3 ⟶ y3} {B3 : z1 ⟶ z2} {E3 : z2 ⟶ z3}
    {BE3 : z1 ⟶ z3} {r2 : z3 ⟶ y4} {cV : z2 ⟶ z2'} {fe : z2' ⟶ t} {rI : t ⟶ i} {lI : t ⟶ i} {cb : z1 ⟶ z2'} {cfI : z3 ⟶ t}
    {ee : z1 ⟶ t}
    (SP1 : BE1 ⟶ B1 ≫ E1) (SBH : E1 ≫ P1 ≫ br ⟶ b2 ≫ E2 ≫ P2) (BU : A1 ≫ B1 ≫ b2 ⟶ b0 ≫ A2 ≫ B2)
    (K14 : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ BE2 ≫ P2) (SP2 : BE2 ⟶ B2 ≫ E2)
    (π : A2 ≅ q1 ≫ q2 ≫ q3 ≫ s1) (η : 𝟙 z2 ≅ s2 ≫ g2) (ε : g2 ≫ s2 ≅ 𝟙 y2)
    (K16b : s1 ≫ B2 ⟶ B3 ≫ s2) (K16e : s2 ≫ E2 ⟶ E3 ≫ s3) (K16be : s1 ≫ BE2 ⟶ BE3 ≫ s3) (M3 : B3 ≫ E3 ⟶ BE3)
    (U2 : s3 ≫ P2 ⟶ r2) (DL : E3 ≫ r2 ≫ c ≫ f ⟶ cV ≫ fe ≫ rI) (υ : rI ⟶ lI)
    (MB : B3 ≫ cV ⟶ cb) (NS : cb ≫ fe ⟶ ee) (K18 : r2 ≫ c ≫ f ⟶ cfI ≫ rI) (K19 : BE3 ≫ cfI ⟶ ee)
    (hA :
      (𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br)) ⊗≫ (A1 ≫ B1) ◁ SBH ⊗≫ BU ▷ (E2 ≫ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) : A1 ≫ BE1 ≫ P1 ≫ br ⟶ b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2) =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br) ⊗≫ K14 ⊗≫ (b0 ≫ A2) ◁ (SP2 ▷ P2) ⊗≫ 𝟙 (b0 ≫ A2 ≫ B2 ≫ E2 ≫ P2))
    (hC :
      (𝟙 (s1 ≫ BE2) ⊗≫ s1 ◁ SP2 ⊗≫ K16b ▷ E2 ⊗≫ B3 ◁ K16e ⊗≫ M3 ▷ s3 ⊗≫ 𝟙 (BE3 ≫ s3) : s1 ≫ BE2 ⟶ BE3 ≫ s3) = K16be)
    (hD :
      (𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ B3 ◁ DL ⊗≫ MB ▷ (fe ≫ rI) ⊗≫ NS ▷ rI ⊗≫ 𝟙 (ee ≫ rI) : B3 ≫ E3 ≫ r2 ≫ c ≫ f ⟶ ee ≫ rI) =
        𝟙 (B3 ≫ E3 ≫ r2 ≫ c ≫ f) ⊗≫ M3 ▷ (r2 ≫ c ≫ f) ⊗≫ BE3 ◁ K18 ⊗≫ K19 ▷ rI ⊗≫ 𝟙 (ee ≫ rI))
    (tri : η.hom ▷ s2 ≫ (α_ s2 g2 s2).hom ≫ s2 ◁ ε.hom = (λ_ s2).hom ≫ (ρ_ s2).inv)
    :
      (𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ A1 ◁ (SP1 ▷ (P1 ≫ br ≫ c ≫ f)) ⊗≫ (A1 ≫ B1) ◁ (SBH ▷ (c ≫ f)) ⊗≫
        (A1 ≫ B1 ≫ b2) ◁ (ε.inv ▷ (E2 ≫ P2 ≫ c ≫ f)) ⊗≫ (A1 ≫ B1 ≫ b2 ≫ g2) ◁ (K16e ▷ (P2 ≫ c ≫ f)) ⊗≫
        (A1 ≫ B1 ≫ b2 ≫ g2 ≫ E3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (A1 ≫ B1 ≫ b2 ≫ g2) ◁ DL ⊗≫ (A1 ≫ B1 ≫ b2 ≫ g2 ≫ cV ≫ fe) ◁ υ ⊗≫
        BU ▷ (g2 ≫ cV ≫ fe ≫ lI) ⊗≫ b0 ◁ (π.hom ▷ (B2 ≫ g2 ≫ cV ≫ fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16b ▷ (g2 ≫ cV ≫ fe ≫ lI)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3 ≫ B3) ◁ (η.inv ▷ (cV ≫ fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (MB ▷ (fe ≫ lI)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (NS ▷ lI) ⊗≫
        𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) : A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f ⟶ b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) =
        𝟙 (A1 ≫ BE1 ≫ P1 ≫ br ≫ c ≫ f) ⊗≫ K14 ▷ (c ≫ f) ⊗≫ b0 ◁ (π.hom ▷ (BE2 ≫ P2 ≫ c ≫ f)) ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K16be ▷ (P2 ≫ c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ (U2 ▷ (c ≫ f)) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ BE3) ◁ K18 ⊗≫
        (b0 ≫ q1 ≫ q2 ≫ q3) ◁ (K19 ▷ rI) ⊗≫ (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee) ◁ υ ⊗≫ 𝟙 (b0 ≫ q1 ≫ q2 ≫ q3 ≫ ee ≫ lI) :=
  (sinkBack_abs_left SP1 SBH BU K14 SP2 π η ε K16b K16e U2 DL υ MB NS hA tri).trans
    (sinkBack_abs_right K14 SP2 π K16b K16e K16be M3 U2 DL υ MB NS K18 K19 hC hD).symm

end Cattrace.SinkBackAbstract
