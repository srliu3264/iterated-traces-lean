import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LCoreBreen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.CoreR

/-!
# The lower route of the associativity of `Ξ` against the two cores of the cyclic-shift compatibility cell: the two routes (definitions)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT, part `TetraMid/XiCoreLR`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §11. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Four free letters `A B C D` (in the middle tetrahedron T3: `(A, B, C, D) = (Y, Z', Z, X' ⊗ (X ⊗ Y'))`). In the rotation reading of
`Weak.ThreeBlockXiAssoc` (`ρ_A = b_{A,M}` rotates the cyclic word by its first block, `Ξ` composes two rotations, `ν` cancels a full
turn) the word

  `xiCoreLRSrc A B C D = ρ_{A⊗B} ; ρ_{(C⊗D)⊗A} ; ρ_{B⊗C}`

is the rotation by `A ⊗ B`, a rotation by the other three letters past `B` and the rotation by `B ⊗ C`; the target `xiAssocTgt A B C D` is
`ρ_{A⊗B} ; ρ_C`. Two routes:

* `xiCoreLRLeft`: split `ρ_{A⊗B}` and cancel the full turn `ρ_B ; ρ_{(C⊗D)⊗A}` — the three-object core
  `cyclicShiftXiSyllepsisLCore A B (C ⊗ D)` of brick G (`Ξ⁻¹_{C⊗D,A,B}`, `ν_{B,(C⊗D)⊗A}`) — leaving `ρ_A ; ρ_{B⊗C}`; then the lower route
  `xiAssocBot A B C D` of the associativity square of `Ξ` (`Ξ⁻¹_{D⊗A,B,C}`, `Ξ_{C⊗D,A,B}`);
* `xiCoreLRRight`: split `ρ_{B⊗C}` and cancel the full turn `ρ_{C⊗(D⊗A)} ; ρ_B` — the three-object core
  `cyclicShiftXiSyllepsisRCore C (D ⊗ A) B` of brick G″ (`Ξ⁻¹_{D⊗A,B,C}`, `ν_{C⊗(D⊗A),B}`).

The left route cancels the first `ρ_B` against the full turn and the right route the second: their equality is Stay's symmetry axiom
(`ν_{B,M} ▷ b_{B,M} = b_{B,M} ◁ ν_{M,B}`) once the two `Ξ_{C⊗D,A,B}` of the left route have met. The equality is `threeBlockXi_assocBot_coreLR` (`TetraMid/XiCoreLR`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (A B₁ C D : B)

/-- `ρ_{A⊗B} ; ρ_{(C⊗D)⊗A} ; ρ_{B⊗C}` on the word `A (B C) D`:
`(U_A ⊗ a_{B,C,D}) ⊙ a•_{A,B,C⊗D} ⊙ b_{A⊗B,C⊗D} ⊙ a•_{C⊗D,A,B} ⊙ b_{(C⊗D)⊗A,B} ⊙ a•_{B,C⊗D,A} ⊙ (a•_{B,C,D} ⊗ U_A) ⊙ a_{B⊗C,D,A} ⊙ b_{B⊗C,D⊗A}`;
its second to sixth factors are the source of `cyclicShiftXiSyllepsisLCore A B (C ⊗ D)`. -/
abbrev xiCoreLRSrc : A ⊗ ((B₁ ⊗ C) ⊗ D) ⟶ (D ⊗ A) ⊗ (B₁ ⊗ C) :=
  (𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁ ≫
    braid ((C ⊗ D) ⊗ A) B₁ ≫ assocInv B₁ (C ⊗ D) A ≫ (assocInv B₁ C D ⊗ₘ 𝟙 A) ≫ assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A)

/-- The left route: the core `cyclicShiftXiSyllepsisLCore A B (C ⊗ D)` of brick G (`Ξ⁻¹_{C⊗D,A,B}`, `ν_{B,(C⊗D)⊗A}`, the inverse unit of `a` at
`(B, C⊗D, A)`); the pseudonaturality cell of `b` at `(U_A, a_{B,C,D})`; the inverse of the whiskered unit of `a` at `(B, C, D)` cancelling
`(a_{B,C,D} ⊗ U_A) ⊙ (a•_{B,C,D} ⊗ U_A)`; the lower route `xiAssocBot A B C D` of the associativity square of `Ξ`. -/
def xiCoreLRLeft : xiCoreLRSrc A B₁ C D ≅ xiAssocTgt A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D))
      (whiskerRightIso (cyclicShiftXiSyllepsisLCore A B₁ (C ⊗ D)) ((assocInv B₁ C D ⊗ₘ 𝟙 A) ≫ assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 A) (assoc B₁ C D)) ((assocInv B₁ C D ⊗ₘ 𝟙 A) ≫ assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A)) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D))
      (whiskerRightIso (whiskerRightEquivUnit (assocUnit B₁ C D) A).symm (assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    xiAssocBot A B₁ C D ≪⊗≫
    Iso.refl _

/-- The right route: `pentagonCell B C D A`; the pseudonaturality cell of `b` at `(a_{C,D,A}, U_B)` (inverse); the core
`cyclicShiftXiSyllepsisRCore C (D ⊗ A) B` of brick G″ (the inverse counit of `a` at `(D⊗A, B, C)`, `Ξ⁻¹_{D⊗A,B,C}`, `ν_{C⊗(D⊗A),B}`);
`pentVar₂ C D A B⁻¹`; the pseudonaturality cell of `b` at `(U_C, a•_{D,A,B})`; `pentagonCell A B C D⁻¹`. -/
def xiCoreLRRight : xiCoreLRSrc A B₁ C D ≅ xiAssocTgt A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁ ≫ braid ((C ⊗ D) ⊗ A) B₁)
      (whiskerRightIso (pentagonCell B₁ C D A) (braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁)
      (whiskerRightIso (braidNat (assoc C D A) (𝟙 B₁)).symm (assocInv B₁ C (D ⊗ A) ≫ braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁ ≫ (assoc C D A ⊗ₘ 𝟙 B₁))
      (cyclicShiftXiSyllepsisRCore C (D ⊗ A) B₁) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D))
      (whiskerRightIso (pentVar₂ C D A B₁).symm (braid C ((D ⊗ A) ⊗ B₁) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁))
      (whiskerRightIso (braidNat (𝟙 C) (assocInv D A B₁)) (assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerRightIso (pentagonCell A B₁ C D).symm
      (braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁) ≫ braid C (D ⊗ (A ⊗ B₁)) ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C) ≪⊗≫
    Iso.refl _

end Words

end BraidedMonoidalBicategory

end Cattrace
