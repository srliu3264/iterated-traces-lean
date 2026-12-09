import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Pasting lemma for the slot transport of the `Ξ`–`ν` core (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/CoreTransportPasting`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal
symmetry map"). The statements are the agent's.

A pasting lemma in a bare bicategory `C`: the 1-cells are free letters, the 2-cells free isomorphisms between words, the facts used
are hypotheses. In `TetraLeft/CoreTransport` the letters are instantiated at objects `S T P Q` and a 1-cell `f : P ⟶ Q`
(`bBC = b_{S⊗T,P}`, `e1 = a•_{P,S,T}`, `b2 = b_{P⊗S,T}`, `Fk = U_T ⊗ (f ⊗ U_S)`, `k2Q = a•_{T,Q,S}`, `FF = (f ⊗ U_S) ⊗ U_T`, `bQ2 = b_{Q⊗S,T}`,
`Fz2 = f ⊗ (U_S ⊗ U_T)`, `eQ = a•_{Q,S,T}`, `Fz = f ⊗ U_{S⊗T}`, `zf = U_{S⊗T} ⊗ f`, `bZQ = b_{S⊗T,Q}`, `gQ = a_{S,T,Q}`, `giQ = a•_{S,T,Q}`,
`bBQ = b_{S,T⊗Q}`, `zf2 = (U_S ⊗ U_T) ⊗ f`, `g = a_{S,T,P}`, `gi = a•_{S,T,P}`, `zzf = U_S ⊗ (U_T ⊗ f)`, `bB = b_{S,T⊗P}`, `m = (U_T ⊗ f) ⊗ U_S`,
`k2 = a•_{T,P,S}`; the cells are the pseudonaturality cells of `b`, `a`, `a•` at `f`, the unit constraints `tIL`, `tIR`, the units
`etgQ`, `etg` of `a` and the cores `LcQ`, `LcP` of brick G). The proof is a `calc` chain of `whisker_exchange` moves written by the
generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_level1.py` (every move: `bicategory` to a focused form, then one `rw`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, the core transport** (bare bicategory; generated calc chain, `gen/gen_level1.py`): from the unit constraint of `bnZ` (`hUnit`), the modification axiom of the unit `etgQ`/`etg` (`hEta`) and that of the core `LcQ`/`LcP` (`hMod`), the unit and the core at `Q` between the cells that carry `f` across the word are the unit and the core at `P` after `n5`. -/
theorem xiSyllepsisCore_transport_pasting {pa0 pa1 pa2 pa3 pq3 pq4 pq2 pq1 pq0 phq ph0 pa4 : C}
    {bBC : pa0 ⟶ pa1}
    {e1 : pa1 ⟶ pa2}
    {b2 : pa2 ⟶ pa3}
    {Fk : pa3 ⟶ pq3}
    {k2Q : pq3 ⟶ pq4}
    {FF : pa2 ⟶ pq2}
    {bQ2 : pq2 ⟶ pq3}
    {Fz2 : pa1 ⟶ pq1}
    {eQ : pq1 ⟶ pq2}
    {Fz : pa1 ⟶ pq1}
    {zf : pa0 ⟶ pq0}
    {bZQ : pq0 ⟶ pq1}
    {gQ : pq0 ⟶ phq}
    {giQ : phq ⟶ pq0}
    {bBQ : phq ⟶ pq4}
    {zf2 : pa0 ⟶ pq0}
    {g : pa0 ⟶ ph0}
    {gi : ph0 ⟶ pa0}
    {zzf : ph0 ⟶ phq}
    {bB : ph0 ⟶ pa4}
    {m : pa4 ⟶ pq4}
    {k2 : pa3 ⟶ pa4}
    (bnF : FF ≫ bQ2 ≅ b2 ≫ Fk)
    (n3 : Fz2 ≫ eQ ≅ e1 ≫ FF)
    (tIR : Fz2 ≅ Fz)
    (bnZ : zf ≫ bZQ ≅ bBC ≫ Fz)
    (etgQ : 𝟙 pq0 ≅ gQ ≫ giQ)
    (LcQ : giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q ≅ bBQ)
    (tIL : zf2 ≅ zf)
    (aN : zf2 ≫ gQ ≅ g ≫ zzf)
    (nT : zzf ≫ bBQ ≅ bB ≫ m)
    (n1 : zzf ≫ giQ ≅ gi ≫ zf2)
    (n2 : zf2 ≫ bZQ ≅ bBC ≫ Fz2)
    (n5 : Fk ≫ k2Q ≅ k2 ≫ m)
    (etg : 𝟙 pa0 ≅ g ≫ gi)
    (LcP : gi ≫ bBC ≫ e1 ≫ b2 ≫ k2 ≅ bB)
    (hUnit : (𝟙 (bBC ≫ Fz) ⊗≫ bnZ.inv ⊗≫ 𝟙 (zf ≫ bZQ) : bBC ≫ Fz ⟶ zf ≫ bZQ) = 𝟙 (bBC ≫ Fz) ⊗≫ (bBC) ◁ tIR.inv ⊗≫ n2.inv ⊗≫ tIL.hom ▷ (bZQ) ⊗≫ 𝟙 (zf ≫ bZQ))
    (hEta : (𝟙 (zf2) ⊗≫ (zf2) ◁ etgQ.hom ⊗≫ aN.hom ▷ (giQ) ⊗≫ (g) ◁ n1.hom ⊗≫ 𝟙 (g ≫ gi ≫ zf2) : zf2 ⟶ g ≫ gi ≫ zf2) = 𝟙 (zf2) ⊗≫ etg.hom ▷ (zf2) ⊗≫ 𝟙 (g ≫ gi ≫ zf2))
    (hMod : (𝟙 (zzf ≫ giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zzf) ◁ LcQ.hom ⊗≫ nT.hom ⊗≫ 𝟙 (bB ≫ m) : zzf ≫ giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q ⟶ bB ≫ m) = 𝟙 (zzf ≫ giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ n1.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ LcP.hom ▷ (m) ⊗≫ 𝟙 (bB ≫ m)) :
    (𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) : bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q ⟶ g ≫ bB ≫ m) =
      𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m) ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by
  calc 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m)
      = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (𝟙 (bBC ≫ Fz) ⊗≫ bnZ.inv ⊗≫ 𝟙 (zf ≫ bZQ)) ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (𝟙 (bBC ≫ Fz) ⊗≫ (bBC) ◁ tIR.inv ⊗≫ n2.inv ⊗≫ tIL.hom ▷ (bZQ) ⊗≫ 𝟙 (zf ≫ bZQ)) ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [hUnit]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ ((tIR.hom ≫ tIR.inv) ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ tIL.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ ((𝟙 (Fz2)) ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ tIL.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (tIL.hom ▷ (𝟙 pq0) ≫ (zf) ◁ etgQ.hom) ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ ((zf2) ◁ etgQ.hom ≫ tIL.hom ▷ (gQ ≫ giQ)) ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [← whisker_exchange tIL.hom etgQ.hom]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ ((tIL.hom ▷ (gQ)) ▷ (giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ≫ ((zf) ≫ gQ) ◁ LcQ.hom) ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (((zf2) ≫ gQ) ◁ LcQ.hom ≫ (tIL.hom ▷ (gQ)) ▷ (bBQ)) ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [← whisker_exchange (tIL.hom ▷ (gQ)) LcQ.hom]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf2 ≫ gQ) ◁ LcQ.hom ⊗≫ (tIL.hom ≫ tIL.inv) ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf2 ≫ gQ) ◁ LcQ.hom ⊗≫ (𝟙 (zf2)) ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ ((zf2 ≫ gQ) ◁ LcQ.hom ≫ aN.hom ▷ (bBQ)) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (aN.hom ▷ (giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ≫ (g ≫ zzf) ◁ LcQ.hom) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [whisker_exchange aN.hom LcQ.hom]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ aN.hom ▷ (giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (g) ◁ (𝟙 (zzf ≫ giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zzf) ◁ LcQ.hom ⊗≫ nT.hom ⊗≫ 𝟙 (bB ≫ m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf2) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ aN.hom ▷ (giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (g) ◁ (𝟙 (zzf ≫ giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ n1.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ LcP.hom ▷ (m) ⊗≫ 𝟙 (bB ≫ m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [hMod]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (𝟙 (zf2) ⊗≫ (zf2) ◁ etgQ.hom ⊗≫ aN.hom ▷ (giQ) ⊗≫ (g) ◁ n1.hom ⊗≫ 𝟙 (g ≫ gi ≫ zf2)) ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (𝟙 (zf2) ⊗≫ etg.hom ▷ (zf2) ⊗≫ 𝟙 (g ≫ gi ≫ zf2)) ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [hEta]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ ((𝟙 pa0) ◁ n2.inv ≫ etg.hom ▷ (zf2 ≫ bZQ)) ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (etg.hom ▷ (bBC ≫ Fz2) ≫ (g ≫ gi) ◁ n2.inv) ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [whisker_exchange etg.hom n2.inv]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (((𝟙 pa0) ≫ bBC) ◁ n3.inv ≫ (etg.hom ▷ (bBC)) ▷ (Fz2 ≫ eQ)) ▷ (bQ2 ≫ k2Q) ⊗≫ (g ≫ gi) ◁ (n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ ((etg.hom ▷ (bBC)) ▷ (e1 ≫ FF) ≫ ((g ≫ gi) ≫ bBC) ◁ n3.inv) ▷ (bQ2 ≫ k2Q) ⊗≫ (g ≫ gi) ◁ (n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [whisker_exchange (etg.hom ▷ (bBC)) n3.inv]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (((𝟙 pa0) ≫ bBC ≫ e1) ◁ bnF.inv ≫ (etg.hom ▷ (bBC ≫ e1)) ▷ (FF ≫ bQ2)) ▷ (k2Q) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ (n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ ((etg.hom ▷ (bBC ≫ e1)) ▷ (b2 ≫ Fk) ≫ ((g ≫ gi) ≫ bBC ≫ e1) ◁ bnF.inv) ▷ (k2Q) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ (n2.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ (n2.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [whisker_exchange (etg.hom ▷ (bBC ≫ e1)) bnF.inv]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ ((n2.inv ≫ n2.hom) ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi) ◁ ((𝟙 (bBC ≫ Fz2)) ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ (n3.hom ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ ((n3.inv ≫ n3.hom) ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC) ◁ ((𝟙 (e1 ≫ FF)) ▷ (bQ2 ≫ k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ (bnF.hom ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ ((bnF.inv ≫ bnF.hom) ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (g ≫ gi ≫ bBC ≫ e1) ◁ ((𝟙 (b2 ≫ Fk)) ▷ (k2Q)) ⊗≫ (g ≫ gi ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ ((etg.hom ▷ (bBC ≫ e1 ≫ b2)) ▷ (Fk ≫ k2Q) ≫ ((g ≫ gi) ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom) ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (((𝟙 pa0) ≫ bBC ≫ e1 ≫ b2) ◁ n5.hom ≫ (etg.hom ▷ (bBC ≫ e1 ≫ b2)) ▷ (k2 ≫ m)) ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by rw [← whisker_exchange (etg.hom ▷ (bBC ≫ e1 ≫ b2)) n5.hom]
    _ = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m) ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
