import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding

/-!
# The two routes of the associativity square of the three-block braiding cell `Ξ` (definitions)

DAG node `lem_three_block_xi_associativity` (brick TΞ of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`; statement owner
G2 hand sg, 2026-12-02; this part: G2 hand tx). The four definitions `xiAssocSrc`, `xiAssocTgt`, `xiAssocTop`, `xiAssocBot` of the head
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc`, moved here verbatim so that the region parts under
`Weak/ThreeBlockXiAssoc/` import the two routes and never the head. The reading of the square (rotations `ρ_A = b_{A,M}` of the cyclic
word `A B C D`, `Ξ` their composition law) is in the head's module docstring.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (A B₁ C D : B)

/-- `ρ_A ; ρ_{B⊗C}` on the word `A (B C) D`: `b_{A,(B⊗C)⊗D} ⊙ a_{B⊗C,D,A} ⊙ b_{B⊗C,D⊗A} : A ⊗ ((B ⊗ C) ⊗ D) → (D ⊗ A) ⊗ (B ⊗ C)`,
the source `threeBlockSrc D A (B ⊗ C)` of `Ξ_{D,A,B⊗C}`. -/
abbrev xiAssocSrc : A ⊗ ((B₁ ⊗ C) ⊗ D) ⟶ (D ⊗ A) ⊗ (B₁ ⊗ C) :=
  threeBlockSrc D A (B₁ ⊗ C)

/-- `ρ_{A⊗B} ; ρ_C` on the word `(A B) C D`, between the same 0-cells as `xiAssocSrc`: the source
`threeBlockSrc D (A ⊗ B) C = b_{A⊗B,C⊗D} ⊙ a_{C,D,A⊗B} ⊙ b_{C,D⊗(A⊗B)}` of `Ξ_{D,A⊗B,C}` between the rebracketings
`a•_{A,B⊗C,D} ⊙ (a•_{A,B,C} ⊗ U_D) ⊙ a_{A⊗B,C,D}` and `(a•_{D,A,B} ⊗ U_C) ⊙ a_{D⊗A,B,C}`. -/
abbrev xiAssocTgt : A ⊗ ((B₁ ⊗ C) ⊗ D) ⟶ (D ⊗ A) ⊗ (B₁ ⊗ C) :=
  assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫
    threeBlockSrc D (A ⊗ B₁) C ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C

/-- The upper route of the associativity square: `Ξ_{D,A,B⊗C}`; the counit of `a` inserting `a•_{D⊗A,B,C} ⊙ a_{D⊗A,B,C}`;
`pentRev D A B C⁻¹` splitting `a•_{D,A,B⊗C} ⊙ a•_{D⊗A,B,C}`; the pseudonaturality 2-cell of `b` at `(a•_{A,B,C}, U_D)` (inverse) turning
`b_{A⊗(B⊗C),D}` into `b_{(A⊗B)⊗C,D}`; the unit of `a` inserting `a_{A⊗B,C,D} ⊙ a•_{A⊗B,C,D}`; `Ξ⁻¹_{D,A⊗B,C}`. -/
def xiAssocTop : xiAssocSrc A B₁ C D ≅ xiAssocTgt A B₁ C D :=
  Iso.refl _ ≪⊗≫
    threeBlockXiIso D A (B₁ ⊗ C) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D ≫ assocInv D A (B₁ ⊗ C))
      (assocCounit (D ⊗ A) B₁ C).symm ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D)
      (whiskerRightIso (pentRev D A B₁ C).symm (assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D)
      (whiskerRightIso (braidNat (assocInv A B₁ C) (𝟙 D)).symm
        (assocInv D (A ⊗ B₁) C ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D))
      (whiskerRightIso (assocUnit (A ⊗ B₁) C D)
        (braid ((A ⊗ B₁) ⊗ C) D ≫ assocInv D (A ⊗ B₁) C ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫
          assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D)
      (whiskerRightIso (threeBlockXiIso D (A ⊗ B₁) C).symm
        ((assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    Iso.refl _

/-- The lower route of the associativity square: the unit and the counit of `a` framing `b_{B⊗C,D⊗A}` as the target of `Ξ_{D⊗A,B,C}`;
`Ξ⁻¹_{D⊗A,B,C}`; `pentagonator B C D A⁻¹`; the pseudonaturality 2-cells of `b` at `(U_A, a_{B,C,D})` (inverse) and at `(U_B, a_{C,D,A})`;
`Ξ_{C⊗D,A,B}`; `pentVar₂ C D A B⁻¹`; the pseudonaturality 2-cell of `b` at `(U_C, a•_{D,A,B})`; `pentagonCell A B C D⁻¹`. -/
def xiAssocBot : xiAssocSrc A B₁ C D ≅ xiAssocTgt A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A)
      (whiskerRightIso (assocUnit B₁ C (D ⊗ A)) (braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A ≫ assoc B₁ C (D ⊗ A) ≫
        assocInv B₁ C (D ⊗ A) ≫ braid (B₁ ⊗ C) (D ⊗ A))
      (assocCounit (D ⊗ A) B₁ C).symm ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A ≫ assoc B₁ C (D ⊗ A))
      (whiskerRightIso (threeBlockXiIso (D ⊗ A) B₁ C).symm (assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D))
      (whiskerRightIso (pentagonator B₁ C D A).symm
        (braid B₁ (C ⊗ (D ⊗ A)) ≫ assoc C (D ⊗ A) B₁ ≫ braid C ((D ⊗ A) ⊗ B₁) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 A) (assoc B₁ C D)).symm
      (assoc B₁ (C ⊗ D) A ≫ (𝟙 B₁ ⊗ₘ assoc C D A) ≫ braid B₁ (C ⊗ (D ⊗ A)) ≫ assoc C (D ⊗ A) B₁ ≫
        braid C ((D ⊗ A) ⊗ B₁) ≫ assoc (D ⊗ A) B₁ C) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ braid A (B₁ ⊗ (C ⊗ D)) ≫ assoc B₁ (C ⊗ D) A)
      (whiskerRightIso (braidNat (𝟙 B₁) (assoc C D A))
        (assoc C (D ⊗ A) B₁ ≫ braid C ((D ⊗ A) ⊗ B₁) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assoc B₁ C D)
      (whiskerRightIso (threeBlockXiIso (C ⊗ D) A B₁)
        ((assoc C D A ⊗ₘ 𝟙 B₁) ≫ assoc C (D ⊗ A) B₁ ≫ braid C ((D ⊗ A) ⊗ B₁) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D))
      (whiskerRightIso (pentVar₂ C D A B₁).symm (braid C ((D ⊗ A) ⊗ B₁) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫
        assoc C D (A ⊗ B₁))
      (whiskerRightIso (braidNat (𝟙 C) (assocInv D A B₁)) (assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerRightIso (pentagonCell A B₁ C D).symm
      (braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁) ≫ braid C (D ⊗ (A ⊗ B₁)) ≫
        (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C) ≪⊗≫
    Iso.refl _

end Words

end BraidedMonoidalBicategory

end Cattrace
