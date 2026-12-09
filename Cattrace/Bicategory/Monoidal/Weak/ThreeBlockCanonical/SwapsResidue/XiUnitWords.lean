import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitWords`

The words of `Ξ_{I,I,I}`: the stock references of its four cut words to the base `a• ⊙ a ⊙ a•`, its nine letters in three segments
(verbatim from `threeBlockXiIso`), and the decomposition `threeBlockXiIso I I I = seg₁ ≪≫ seg₂ ≪≫ seg₃`.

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

open MonoidalBicategory SyllepticMonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `Λ_{I,I,I} = b₂' ⊙ a ⊙ b₂' ≅ a• ⊙ a ⊙ a•`: `b₂'ā` twice. -/
def pxXiRef₀ : braid I (I ⊗ I) ≫ assoc I I I ≫ braid I (I ⊗ I) ≅ assocInv I I I ≫ assoc I I I ≫ assocInv I I I :=
  whiskerRightIso pxB₂'ā (assoc I I I ≫ braid I (I ⊗ I)) ≪≫
    whiskerLeftIso (assocInv I I I) (whiskerLeftIso (assoc I I I) pxB₂'ā)

/-- The word after (x1), `ε^a`, (x2): `(a• ⊙ hexRTgt) ⊙ (a• ⊙ (b⊗U) ⊙ a ⊙ (U⊗b) ⊙ a•) ≅ a• ⊙ a ⊙ a•`. -/
def pxXiRef₂ :
    (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ≫
        (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I) ≅
      assocInv I I I ≫ assoc I I I ≫ assocInv I I I :=
  whiskerRightIso (whiskerLeftIso (assocInv I I I) (refRTgt pxBeta)) _ ≪≫
    whiskerLeftIso (assocInv I I I ≫ assoc I I I) pxVarRTriv ≪≫ α_ _ _ _

/-- The word after (x3), `(η^a)⁻¹`, `ε^a`: `a• ⊙ (b⊗U) ⊙ b₂ ⊙ (U⊗b) ⊙ a• ≅ a• ⊙ a ⊙ a•`, letterwise. -/
def pxXiRef₅ :
    assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I ≅
      assocInv I I I ≫ assoc I I I ≫ assocInv I I I :=
  whiskerLeftIso (assocInv I I I)
    (whiskerRightIso (Shuffle22.trivbU pxBeta) (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I) ≪≫ λ_ _ ≪≫
      whiskerRightIso pxB₂a ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I) ≪≫
      whiskerLeftIso (assoc I I I) (whiskerRightIso (Shuffle22.trivUb pxBeta) (assocInv I I I) ≪≫ λ_ _))

/-- `Ρ_{I,I,I} = a• ⊙ b₂ ⊙ a• ≅ a• ⊙ a ⊙ a•`: `b₂a`. -/
def pxXiRef₈ : assocInv I I I ≫ braid (I ⊗ I) I ≫ assocInv I I I ≅ assocInv I I I ≫ assoc I I I ≫ assocInv I I I :=
  whiskerLeftIso (assocInv I I I) (whiskerRightIso pxB₂a (assocInv I I I))

end Braided

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- Letters (x1), `ε^a`, (x2). -/
def pxXiSeg₁ :
    threeBlockSrc I I I ≅
      (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ≫
        (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (hexRVar₁ I I I) (assoc I I I ≫ braid I (I ⊗ I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I))
    (whiskerRightIso (assocCounit I I I) (braid I (I ⊗ I))) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I))
    (hexRVar₁ I I I)

/-- Letters (x3), `(η^a)⁻¹`, `ε^a`. -/
def pxXiSeg₂ :
    (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ≫
        (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I) ≅
      assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I)
    (whiskerRightIso (hexS I I I).symm
      (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I))
    (whiskerRightIso (assocUnit I I I).symm
      (braid (I ⊗ I) I ≫ assocInv I I I ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ braid (I ⊗ I) I)
    (whiskerRightIso (assocCounit I I I) ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ≪⊗≫
  Iso.refl _

/-- Letters (x4), (x5). -/
def pxXiSeg₃ :
    assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I ≅
      threeBlockTgt I I I :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assocInv I I I)
    (whiskerRightIso (braidNat (braid I I) (𝟙 I)) ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I)
    (whiskerRightIso (whiskerLeftEquivCounit I (syllepsis I I)) (assocInv I I I)) ≪⊗≫
  Iso.refl _

/-- `Ξ_{I,I,I}` is the composite of the three segments (bicategory glue only). -/
theorem threeBlockXiIso_unit_eq_segs :
    threeBlockXiIso I I I = pxXiSeg₁ (B := B) ≪≫ pxXiSeg₂ ≪≫ pxXiSeg₃ := by
  ext
  simp only [threeBlockXiIso, pxXiSeg₁, pxXiSeg₂, pxXiSeg₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
