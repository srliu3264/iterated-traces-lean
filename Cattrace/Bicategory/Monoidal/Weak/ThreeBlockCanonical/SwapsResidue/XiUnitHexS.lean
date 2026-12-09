import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitPhi
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnitMain
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualBraidNat
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualConstituents
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualZeros
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualHolonomy

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitHexS`

Region L6: the hexagon modification `S_{I,I,I}` is its stock transport at the canonical `β` (`ŝ = 0`), from L5 and NL's `phiTriv_eq`.

DAG node `lem_three_block_swaps_residue_prefix_units` (G2's node, the unit companion "Prefix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand PX under the text protocol, split `REGIONS.md` of 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the region
decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`; the canonical stock is `β := braidUnitBetaIso`,
`b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **L6.** The hexagon `S_{I,I,I}` is its stock transport at the canonical `β` (`ŝ = 0`). -/
theorem hexS_unit_eq_stock :
    hexS I I I = refSSrc (pxB₂a (B := B)) ≪≫ (refSTgt pxBeta).symm := by
  -- `Φ_I = refPhi₀ β = phiTriv β b₂a` (L5; NL's `phiTriv_eq` at the canonical trivialisation, whose two hypotheses are landed facts)
  have hb : LetterStock.bHatRU (braidUnitBetaIso (B := B)) (Shuffle22.b₂aTriv braidUnitBetaIso) = Iso.refl _ := by
    rw [bHatRU_eq_bHatLU, bHatLU_b₂aTriv]
  have hT := phiTriv_eq (braidUnitBetaIso (B := B)) (Shuffle22.b₂aTriv braidUnitBetaIso) hb (rHatBInv_eq_refl braidUnitBetaIso)
  have h := congrArg Iso.hom ((braidUnitUPhiIso_unit_eq_refPhi₀ (B := B)).trans hT.symm)
  -- the two chains agree letter for letter except Φ3: cancel the common letters on both sides
  simp only [braidUnitUPhiIso, phiTriv, bicategoricalIsoComp, Iso.trans_hom, Iso.cancel_iso_hom_left] at h
  have h' := (cancel_mono _).mp h
  simp only [whiskerRightIso_hom, Iso.symm_hom, Iso.trans_hom] at h'
  -- whiskering by the equivalence `phi3Ctx` is injective
  have h'' := congrArg (Bicategory.rightCancel (phi3CtxCounit (B := B)).symm) h'
  rw [Bicategory.rightCancel_whiskerRight, Bicategory.rightCancel_whiskerRight] at h''
  apply Iso.ext_inv
  simpa only [pxB₂a, pxBeta, Iso.trans_inv, Iso.symm_inv] using h''

end Braided

end Cattrace.BraidedMonoidalBicategory
