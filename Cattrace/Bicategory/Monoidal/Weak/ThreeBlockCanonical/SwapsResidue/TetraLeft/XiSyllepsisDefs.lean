import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LCoreBreen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs

/-!
# The associativity of `Ξ` with one full turn attached: the two routes (definitions)

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/XiSyllepsisDefs`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Four free letters `A B C D` (in the left tetrahedron T1: `(A, B, C, D) = (Y ⊗ Z', Z, X', X ⊗ Y')`). In the rotation reading of
`Weak.ThreeBlockXiAssoc` (`ρ_A = b_{A,M}` rotates the cyclic word by its first block, `Ξ` composes two rotations, `ν` cancels a full
turn) the word

  `xiAssocSrc A B C D ≫ xiAssocSyllepsisMid A B C D = ρ_A ; ρ_{B⊗C} ; ρ_{D⊗(A⊗B)}`

is a rotation by `A ⊗ B` followed by a full turn. The two routes to `ρ_{A⊗B}` (`xiAssocSyllepsisTgt`, with the closing associators
`xiAssocSyllepsisClose` carried along) are the two sides of the left tetrahedron of (Σ) after brick G
(`cyclicShiftBraidL_eq_xi_syllepsis`) and the removal of the slot transports:

* `xiAssocSyllepsisTop`: compose `ρ_A ; ρ_{B⊗C}` by `Ξ_{D,A,B⊗C}`, split the result by `Ξ⁻¹_{D,A⊗B,C}` into `ρ_{A⊗B} ; ρ_C`, cancel
  `ρ_C ; ρ_{D⊗(A⊗B)}` by `ν_{C,D⊗(A⊗B)}`;
* `xiAssocSyllepsisBot`: split `ρ_{B⊗C}` by `Ξ⁻¹_{D⊗A,B,C}` into `ρ_B ; ρ_C`, cancel `ρ_C ; ρ_{(D⊗A)⊗B}` by `ν_{C,(D⊗A)⊗B}` (the two
  together are the three-object core `cyclicShiftXiSyllepsisLCore B C (D ⊗ A)` of brick G), compose `ρ_A ; ρ_B` by `Ξ_{C⊗D,A,B}`.

Their equality is `threeBlockXi_assoc_syllepsis` (`TetraLeft/XiSyllepsisAssoc`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (A B₁ C D : B)

/-- The full turn after `xiAssocSrc A B C D`, up to its last braiding: `a_{D,A,B⊗C} ⊙ (U_D ⊗ a•_{A,B,C}) ⊙ a•_{D,A⊗B,C} ⊙ b_{D⊗(A⊗B),C}`
(in T1: `a_{Bx,By,Bz}` and the first three factors of `cyclicShiftThree X X' Y Y' Z Z'`). -/
abbrev xiAssocSyllepsisMid : (D ⊗ A) ⊗ (B₁ ⊗ C) ⟶ C ⊗ (D ⊗ (A ⊗ B₁)) :=
  assoc D A (B₁ ⊗ C) ≫ (𝟙 D ⊗ₘ assocInv A B₁ C) ≫ assocInv D (A ⊗ B₁) C ≫ braid (D ⊗ (A ⊗ B₁)) C

/-- The rotation by `A ⊗ B` of the word `A (B C) D`, ending at `C ⊗ (D ⊗ (A ⊗ B))`:
`a•_{A,B⊗C,D} ⊙ (a•_{A,B,C} ⊗ U_D) ⊙ a_{A⊗B,C,D} ⊙ b_{A⊗B,C⊗D} ⊙ a_{C,D,A⊗B}` (in T1: the Mid word of the top swap up to
`a_{X',Bx,W}`). -/
abbrev xiAssocSyllepsisTgt : A ⊗ ((B₁ ⊗ C) ⊗ D) ⟶ C ⊗ (D ⊗ (A ⊗ B₁)) :=
  assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁)

/-- The closing associators carried by the lower route: `(U_C ⊗ a•_{D,A,B}) ⊙ a•_{C,D⊗A,B}`. -/
abbrev xiAssocSyllepsisClose : C ⊗ (D ⊗ (A ⊗ B₁)) ⟶ (C ⊗ (D ⊗ A)) ⊗ B₁ :=
  (𝟙 C ⊗ₘ assocInv D A B₁) ≫ assocInv C (D ⊗ A) B₁

/-- The upper route: `Ξ_{D,A,B⊗C}`; the counit of `a` at `(D, A, B⊗C)`; the pseudonaturality cell of `b` at `(a•_{A,B,C}, U_D)`
(inverse); the unit of `a` at `(A⊗B, C, D)`; `Ξ⁻¹_{D,A⊗B,C}`; the syllepsis `ν_{C,D⊗(A⊗B)}`. -/
def xiAssocSyllepsisTop : xiAssocSrc A B₁ C D ≫ xiAssocSyllepsisMid A B₁ C D ≅ xiAssocSyllepsisTgt A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (threeBlockXiIso D A (B₁ ⊗ C)) (xiAssocSyllepsisMid A B₁ C D) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D)
      (whiskerRightIso (assocCounit D A (B₁ ⊗ C))
        ((𝟙 D ⊗ₘ assocInv A B₁ C) ≫ assocInv D (A ⊗ B₁) C ≫ braid (D ⊗ (A ⊗ B₁)) C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D)
      (whiskerRightIso (braidNat (assocInv A B₁ C) (𝟙 D)).symm
        (assocInv D (A ⊗ B₁) C ≫ braid (D ⊗ (A ⊗ B₁)) C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D))
      (whiskerRightIso (assocUnit (A ⊗ B₁) C D)
        (braid ((A ⊗ B₁) ⊗ C) D ≫ assocInv D (A ⊗ B₁) C ≫ braid (D ⊗ (A ⊗ B₁)) C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D)
      (whiskerRightIso (threeBlockXiIso D (A ⊗ B₁) C).symm (braid (D ⊗ (A ⊗ B₁)) C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫
        braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁))
      (syllepsis C (D ⊗ (A ⊗ B₁))) ≪⊗≫
    Iso.refl _

/-- The lower route, on the words closed by `xiAssocSyllepsisClose`: the pseudonaturality cell of `b` at `(a•_{D,A,B}, U_C)` (inverse);
`pentRev D A B C`; the inverse unit of `a` at `(D, A, B⊗C)`; the unit of `a` at `(B, C, D⊗A)`; the three-object core
`cyclicShiftXiSyllepsisLCore B C (D ⊗ A)` of brick G (`Ξ⁻¹_{D⊗A,B,C}`, `ν_{C,(D⊗A)⊗B}`, the inverse unit of `a` at `(C, D⊗A, B)`);
`pentagonator B C D A⁻¹`; the pseudonaturality cells of `b` at `(U_A, a_{B,C,D})` (inverse) and at `(U_B, a_{C,D,A})`; `Ξ_{C⊗D,A,B}`;
`pentagonCell A B C D⁻¹`; the unit of `a` at `(C, D⊗A, B)`; `pentVar₂ C D A B⁻¹`. -/
def xiAssocSyllepsisBot :
    (xiAssocSrc A B₁ C D ≫ xiAssocSyllepsisMid A B₁ C D) ≫ xiAssocSyllepsisClose A B₁ C D ≅
      xiAssocSyllepsisTgt A B₁ C D ≫ xiAssocSyllepsisClose A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (xiAssocSrc A B₁ C D ≫ assoc D A (B₁ ⊗ C) ≫ (𝟙 D ⊗ₘ assocInv A B₁ C) ≫ assocInv D (A ⊗ B₁) C)
      (whiskerRightIso (braidNat (assocInv D A B₁) (𝟙 C)).symm (assocInv C (D ⊗ A) B₁)) ≪⊗≫
    whiskerLeftIso (xiAssocSrc A B₁ C D ≫ assoc D A (B₁ ⊗ C))
      (whiskerRightIso (pentRev D A B₁ C) (braid ((D ⊗ A) ⊗ B₁) C ≫ assocInv C (D ⊗ A) B₁)) ≪⊗≫
    whiskerLeftIso (xiAssocSrc A B₁ C D)
      (whiskerRightIso (assocUnit D A (B₁ ⊗ C)).symm
        (assocInv (D ⊗ A) B₁ C ≫ braid ((D ⊗ A) ⊗ B₁) C ≫ assocInv C (D ⊗ A) B₁)) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A)
      (whiskerRightIso (assocUnit B₁ C (D ⊗ A))
        (braid (B₁ ⊗ C) (D ⊗ A) ≫ assocInv (D ⊗ A) B₁ C ≫ braid ((D ⊗ A) ⊗ B₁) C ≫ assocInv C (D ⊗ A) B₁)) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A ≫ assoc B₁ C (D ⊗ A))
      (cyclicShiftXiSyllepsisLCore B₁ C (D ⊗ A)) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D))
      (whiskerRightIso (pentagonator B₁ C D A).symm (braid B₁ (C ⊗ (D ⊗ A)))) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 A) (assoc B₁ C D)).symm
      (assoc B₁ (C ⊗ D) A ≫ (𝟙 B₁ ⊗ₘ assoc C D A) ≫ braid B₁ (C ⊗ (D ⊗ A))) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ braid A (B₁ ⊗ (C ⊗ D)) ≫ assoc B₁ (C ⊗ D) A)
      (braidNat (𝟙 B₁) (assoc C D A)) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assoc B₁ C D)
      (whiskerRightIso (threeBlockXiIso (C ⊗ D) A B₁) (assoc C D A ⊗ₘ 𝟙 B₁)) ≪⊗≫
    whiskerRightIso (pentagonCell A B₁ C D).symm
      (braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁ ≫ (assoc C D A ⊗ₘ 𝟙 B₁)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫ braid (A ⊗ B₁) (C ⊗ D) ≫
        assocInv (C ⊗ D) A B₁ ≫ (assoc C D A ⊗ₘ 𝟙 B₁))
      (assocUnit C (D ⊗ A) B₁) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫ braid (A ⊗ B₁) (C ⊗ D))
      (whiskerRightIso (pentVar₂ C D A B₁).symm (assocInv C (D ⊗ A) B₁)) ≪⊗≫
    Iso.refl _

end Words

end BraidedMonoidalBicategory

end Cattrace
