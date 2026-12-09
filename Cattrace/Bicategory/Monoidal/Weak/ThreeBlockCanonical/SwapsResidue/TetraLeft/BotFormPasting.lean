import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Pasting lemma for the lower side of the left tetrahedron T1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/BotFormPasting`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal
symmetry map"). The statements are the agent's.

A pasting lemma in a bare bicategory `C` (free letters, free isomorphisms between words, the facts used as hypotheses). In
`TetraLeft/BotForm` the letters are instantiated at the six strands of the left tetrahedron: the letters of
`TetraLeft/CoreTransportPasting` at `S = Z`, `T = X'`, `f = a•_{Bx,Y,Z'}`, and `bA = b_{By,Bz⊗Bx}`, `aa = a_{Bz,Bx,By}`, `a2 = a_{Bx,By,Bz}`,
`e = a•_{Bx,By,Bz}`, `u = U_{Bx} ⊗ a•_{By,Z,X'}`, `v = a•_{Bx,W,X'}`, `bt = b_{Bx⊗W,X'}`, `w = a•_{Bx,By,Z} ⊗ U_X'`, `ts1 ≫ TSp` the tail of the shift,
`rr = U_X' ⊗ ρ`, `rw_ = ρ ⊗ U_X'`, `kc = U_X' ⊗ a•_{Bx,By,Z}`, `FTp` the closing word of the first-block form, `h1 ≫ h2 ≫ h3 ≫ h4` the word between
the factors of `swapsResidueLinkLeft`; `PAB = rebracketPostA ≪≫ rebracketPostB`, `bnR = b_{(ρ,U_X')}`, `tRC`, `tLC` the tensorators,
`pr = pentRev Bx By Z X'`, `et`, `etW` units of `a`, `bn = b_{(a•_{Bx,By,Z},U_X')}`, `KK1`, `KK2` the cells of `swapsResidueLinkLeft` that
do not involve `f`. The proof is a `calc` chain of `whisker_exchange` moves written by the generator
`lean/.sandbox/G2/tetra_left_t1/gen/gen_level1.py`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, the lower side of the left tetrahedron** (bare bicategory; generated calc chain, `gen/gen_level1.py`): `bnR⁻¹`, `tRC⁻¹` split by the composition axiom `hComp` of `b`; `bnF⁻¹` and `et⁻¹` are exchanged so that the cells carrying `f` are consecutive; `KK1` is exchanged after `nT`; the core transport `hF` replaces the nine cells at `Q` by `n5`, `etg`, `LcP`; `n5` is exchanged to the front. -/
theorem swapsResidue_tetra_left_bot_pasting {o0 o1 pa0 pa1 pa2 pa3 pq3 pq4 pq2 pq1 pq0 phq ph0 pa4 o4 o5 o6 o8 oh1 oh2 oh3 : C}
    {bA : o0 ⟶ o1}
    {aa : o1 ⟶ pa0}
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
    {a2 : pa1 ⟶ o4}
    {e : o4 ⟶ pa1}
    {u : o4 ⟶ o5}
    {v : o5 ⟶ o6}
    {bt : o6 ⟶ o8}
    {w : o6 ⟶ pa2}
    {rr : o8 ⟶ pq3}
    {rw_ : o6 ⟶ pq2}
    {kc : o8 ⟶ pa3}
    {h1 : o0 ⟶ oh1}
    {h2 : oh1 ⟶ oh2}
    {h3 : oh2 ⟶ oh3}
    {h4 : oh3 ⟶ ph0}
    (bnR : rw_ ≫ bQ2 ≅ bt ≫ rr)
    (tRC : w ≫ FF ≅ rw_)
    (tLC : kc ≫ Fk ≅ rr)
    (pr : u ≫ v ≫ w ≅ e ≫ e1)
    (et : 𝟙 pa1 ≅ a2 ≫ e)
    (bn : w ≫ b2 ≅ bt ≫ kc)
    (KK1 : bA ≫ aa ≫ g ≅ h1 ≫ h2 ≫ h3 ≫ h4)
    (bnF : FF ≫ bQ2 ≅ b2 ≫ Fk)
    (n3 : Fz2 ≫ eQ ≅ e1 ≫ FF)
    (tIR : Fz2 ≅ Fz)
    (bnZ : zf ≫ bZQ ≅ bBC ≫ Fz)
    (etgQ : 𝟙 pq0 ≅ gQ ≫ giQ)
    (LcQ : giQ ≫ bZQ ≫ eQ ≫ bQ2 ≫ k2Q ≅ bBQ)
    (tIL : zf2 ≅ zf)
    (aN : zf2 ≫ gQ ≅ g ≫ zzf)
    (nT : zzf ≫ bBQ ≅ bB ≫ m)
    (n5 : Fk ≫ k2Q ≅ k2 ≫ m)
    (etg : 𝟙 pa0 ≅ g ≫ gi)
    (LcP : gi ≫ bBC ≫ e1 ≫ b2 ≫ k2 ≅ bB)
    (hComp : (𝟙 (bt ≫ rr) ⊗≫ bnR.inv ⊗≫ tRC.inv ▷ (bQ2) ⊗≫ 𝟙 (w ≫ FF ≫ bQ2) : bt ≫ rr ⟶ w ≫ FF ≫ bQ2) = 𝟙 (bt ≫ rr) ⊗≫ (bt) ◁ tLC.inv ⊗≫ bn.inv ▷ (Fk) ⊗≫ (w) ◁ bnF.inv ⊗≫ 𝟙 (w ≫ FF ≫ bQ2))
    (hF : (𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m) : bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q ⟶ g ≫ bB ≫ m) = 𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m) ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m)) :
    (𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bnR.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (tRC.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (FF ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (Fz ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) : bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q ⟶ h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) =
      𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc) ◁ n5.hom ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by
  calc 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bnR.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (tRC.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (FF ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (Fz ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m)
      = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ ((𝟙 (bt ≫ rr) ⊗≫ bnR.inv ⊗≫ tRC.inv ▷ (bQ2) ⊗≫ 𝟙 (w ≫ FF ≫ bQ2)) ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (FF ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (Fz ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ ((𝟙 (bt ≫ rr) ⊗≫ (bt) ◁ tLC.inv ⊗≫ bn.inv ▷ (Fk) ⊗≫ (w) ◁ bnF.inv ⊗≫ 𝟙 (w ≫ FF ≫ bQ2)) ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (FF ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (Fz ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [hComp]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (((u ≫ v ≫ w) ◁ bnF.inv ≫ pr.hom ▷ (FF ≫ bQ2)) ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (Fz ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ ((pr.hom ▷ (b2 ≫ Fk) ≫ (e ≫ e1) ◁ bnF.inv) ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (Fz ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [whisker_exchange pr.hom bnF.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (((a2 ≫ e) ◁ tIR.hom ≫ et.inv ▷ (Fz)) ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ ((et.inv ▷ (Fz2) ≫ (𝟙 pa1) ◁ tIR.hom) ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [whisker_exchange et.inv tIR.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (((a2 ≫ e) ◁ n3.inv ≫ et.inv ▷ (Fz2 ≫ eQ)) ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ e ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ ((et.inv ▷ (e1 ≫ FF) ≫ (𝟙 pa1) ◁ n3.inv) ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [whisker_exchange et.inv n3.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ ((((a2 ≫ e) ≫ e1) ◁ bnF.inv ≫ (et.inv ▷ (e1)) ▷ (FF ≫ bQ2)) ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (((et.inv ▷ (e1)) ▷ (b2 ≫ Fk) ≫ ((𝟙 pa1) ≫ e1) ◁ bnF.inv) ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ KK1.hom ▷ (zzf ≫ bBQ) ⊗≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [whisker_exchange (et.inv ▷ (e1)) bnF.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ (KK1.hom ▷ (zzf ≫ bBQ) ≫ (h1 ≫ h2 ≫ h3 ≫ h4) ◁ nT.hom) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ zf ≫ gQ) ◁ LcQ.hom ⊗≫ (bA ≫ aa) ◁ (tIL.inv ▷ (gQ ≫ bBQ)) ⊗≫ (bA ≫ aa) ◁ (aN.hom ▷ (bBQ)) ⊗≫ ((bA ≫ aa ≫ g) ◁ nT.hom ≫ KK1.hom ▷ (bB ≫ m)) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [← whisker_exchange KK1.hom nT.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1) ◁ (bnF.inv ▷ (k2Q)) ⊗≫ (bBC) ◁ (n3.inv ▷ (bQ2 ≫ k2Q)) ⊗≫ (bBC) ◁ (tIR.hom ▷ (eQ ≫ bQ2 ≫ k2Q)) ⊗≫ bnZ.inv ▷ (eQ ≫ bQ2 ≫ k2Q) ⊗≫ (zf) ◁ (etgQ.hom ▷ (bZQ ≫ eQ ≫ bQ2 ≫ k2Q)) ⊗≫ (zf ≫ gQ) ◁ LcQ.hom ⊗≫ tIL.inv ▷ (gQ ≫ bBQ) ⊗≫ aN.hom ▷ (bBQ) ⊗≫ (g) ◁ nT.hom ⊗≫ 𝟙 (g ≫ bB ≫ m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa) ◁ (𝟙 (bBC ≫ e1 ≫ b2 ≫ Fk ≫ k2Q) ⊗≫ (bBC ≫ e1 ≫ b2) ◁ n5.hom ⊗≫ etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m) ⊗≫ (g) ◁ (LcP.hom ▷ (m)) ⊗≫ 𝟙 (g ≫ bB ≫ m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [hF]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ ((et.inv ▷ (e1 ≫ b2)) ▷ (Fk ≫ k2Q) ≫ ((𝟙 pa1) ≫ e1 ≫ b2) ◁ n5.hom) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (((a2 ≫ e) ≫ e1 ≫ b2) ◁ n5.hom ≫ (et.inv ▷ (e1 ≫ b2)) ▷ (k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [← whisker_exchange (et.inv ▷ (e1 ≫ b2)) n5.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ ((pr.hom ▷ (b2)) ▷ (Fk ≫ k2Q) ≫ ((e ≫ e1) ≫ b2) ◁ n5.hom) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (((u ≫ v ≫ w) ≫ b2) ◁ n5.hom ≫ (pr.hom ▷ (b2)) ▷ (k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [← whisker_exchange (pr.hom ▷ (b2)) n5.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (Fk ≫ k2Q) ≫ (w ≫ b2) ◁ n5.hom) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ ((bt ≫ kc) ◁ n5.hom ≫ bn.inv ▷ (k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by rw [← whisker_exchange bn.inv n5.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ rr ≫ k2Q) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt) ◁ (tLC.inv ▷ (k2Q)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc) ◁ n5.hom ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2 ≫ m)) ⊗≫ (bA ≫ aa ≫ g) ◁ (LcP.hom ▷ (m)) ⊗≫ KK1.hom ▷ (bB ≫ m) ⊗≫ 𝟙 (h1 ≫ h2 ≫ h3 ≫ h4 ≫ bB ≫ m) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
