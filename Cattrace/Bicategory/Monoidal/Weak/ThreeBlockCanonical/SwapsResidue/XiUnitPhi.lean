import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.LetterStock
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitPhi`

Region L5: Stay's `Φ_I` (the chain of `u_I`, `lem_braiding_unit`) is the direct `β`-trivialisation `refPhi₀ β` at the canonical `β`.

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

/-- **L5.** Stay's `Φ_I` (the chain of `u_I`) is the direct `β`-trivialisation at the canonical `β` (the definition of `β` read through
`Ψ_I`, the cancellation along `L_{I⊗I}`, the naturality of `L` at the 2-cell `u_I` and the ⊗-pseudofunctor axioms). -/
theorem braidUnitUPhiIso_unit_eq_refPhi₀ :
    braidUnitUPhiIso I = LetterStock.refPhi₀ (pxBeta (B := B)) := by
  -- (1) `U ⊗ u_I = χ ; Φ_I`: `L_{I⊗I} ◁ u_I = Ψ_I`, the naturality of `L` at the 2-cell `u_I`, cancel `L_{L_I}` and `▷ L_I`
  have h3 := lunitNat_natural₂ (braidUnitU I)
  rw [lunit_whiskerLeft_braidUnitU, braidUnitUPsi_eq, Iso.hom_inv_id_assoc] at h3
  have h4 : tensorLeftHom₁₁ I (braidUnitU I) ▷ lunit I =
      ((braidUnitUChi I).hom ≫ braidUnitUPhi I) ▷ lunit I := by
    rw [comp_whiskerRight, ← cancel_mono (lunitNat (lunit I)).hom, Category.assoc]
    exact h3
  have h5 : tensorLeftHom₁₁ I (braidUnitU I) = (braidUnitUChi I).hom ≫ braidUnitUPhi I := by
    have h := congrArg (Bicategory.rightCancel (lunitUnitI (B := B))) h4
    rwa [Bicategory.rightCancel_whiskerRight, Bicategory.rightCancel_whiskerRight] at h
  -- (2) `u_I = (β ▷ R_I) ; l° ; υ⁻¹`: the definition of `β` (right cancellation along `R_I`)
  have hβ : braidUnitBeta (B := B) ▷ runit I = braidUnitThetaIso.hom :=
    Bicategory.Equivalence.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.app (runitEquiv B) I) braidUnitThetaIso.hom
  have hu : braidUnitU I = braidUnitBeta (B := B) ▷ runit I ≫ (λ_ (runit I)).hom ≫ unitorsAgreeInv := by
    rw [hβ]
    show _ = (braidUnitU I ≫ unitorsAgree ≫ (λ_ (runit I)).inv) ≫ (λ_ (runit I)).hom ≫ unitorsAgreeInv
    simp
  have h6 : braidUnitUPhi I = (braidUnitUChi I).inv ≫ tensorLeftHom₁₁ I (braidUnitU I) := by
    rw [h5, Iso.inv_hom_id_assoc]
  -- (3) the pseudofunctor axioms of `I ⊗ −`: naturality of `χ` in `β`, the unit axiom
  ext
  show braidUnitUPhi I = _
  rw [h6, hu]
  show ((tensorLeft I).mapComp (braid I I) (runit I)).inv ≫
      (tensorLeft I).map₂ (braidUnitBeta (B := B) ▷ runit I ≫ (λ_ (runit I)).hom ≫ unitorsAgreeInv) = _
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [LetterStock.refPhi₀, LetterStock.refUR, LetterStock.refUL, Shuffle22.trivUb, tensorLeftIso₁₁, pxBeta, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorLeft_map₂, tensorLeft_mapId, tensorLeft_map]
  rfl

end Braided

end Cattrace.BraidedMonoidalBicategory
