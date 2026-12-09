import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexRefs

/-!
# Faces R13, R14 of axiom (5) at `I⁴` are `r̂⁻¹` transported — region B3c, part 2c

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). Face R13 is `U_I ⊗ R⁻¹_{I,I,I}` with the tensorators
absorbed (`(tensorLeftIso₃₃ I (hexR I I I)).symm`), after the first letter `a₂` of `wR12`, `wR13`; face R14 is `R⁻¹_{I,I,I} ⊗ U_I`
(`(tensorRightIso₃₃ (hexR I I I) I).symm`) before the last letter `a₂` of `wR13`, `wR14`. Read through the stock references
`ρR12α β`, `ρR13 β b₂'ā`, `ρR14 b₂'ā` (`Shuffle22HexRefs`), their classes are `r̂⁻¹` (`rHat (refRSrc b₂'ā) (refRTgt β)` inverted)
transported along `L_{(I⊗I)⊗I}` resp. `R_{(I⊗I)⊗I}` and then along the head of the word: `relClass_fR13`, `relClass_fR14`.
Proofs as for R2, R3 (`relClass_middle`, `relClass_tensorLeftIso₃₃`/`relClass_tensorRightIso₃₃`, `relClass_symm`; for R14 the head
reference is first exchanged past the tail cells).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- The letters and stretches of `wR12`, `wR13`, `wR14` (local notation). -/
local notation "hL" => ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)
local notation "bUU" => ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "aU" => (La B ⊗ₘ 𝟙 I)
local notation "Ua" => (𝟙 I ⊗ₘ La B)
local notation "Ub₂'" => (𝟙 I ⊗ₘ Lb₂' B)
local notation "b₂'U" => (Lb₂' B ⊗ₘ 𝟙 I)
local notation "C2" => La₂ B
local notation "B3" => Lā₃ B
local notation "B1" => Lā₁ B
local notation "M'" => (B3 ≫ B1)
local notation "Hg" => (Ua ≫ Ub₂' ≫ Ua)
local notation "X₁₃" => (bUU ≫ aU ≫ hL)
local notation "X₁₄" => (aU ≫ b₂'U ≫ aU)
local notation "Q₁₃" => (B3 ≫ B1 ≫ bUU ≫ aU ≫ hL ≫ C2)
local notation "P₁₄" => (C2 ≫ Ua ≫ Ub₂' ≫ Ua ≫ B3 ≫ B1)

/-! ### (Co)unit data of the letters and stretches -/

/-- Counit of `a₂`. -/
def εC2 := (assocUnit I (I ⊗ I) I).symm
/-- Unit of `a₂`. -/
def ηC2 := (assocCounit I (I ⊗ I) I).symm
/-- Counit of `U ⊗ a`. -/
def εUa := whiskerLeftEquivCounit I (assocUnit I I I).symm
/-- Unit of `U ⊗ a`. -/
def ηUa := whiskerLeftEquivUnit I (assocCounit I I I).symm
/-- Counit of `a ⊗ U`. -/
def εaU := whiskerRightEquivCounit (assocUnit I I I).symm I
/-- Unit of `a ⊗ U`. -/
def ηaU := whiskerRightEquivUnit (assocCounit I I I).symm I

/-- Counit of the rest `Q₁₃ = a•₃ ⊙ a•₁ ⊙ ((b⊗U)⊗U) ⊙ (a⊗U) ⊙ ((U⊗b)⊗U) ⊙ a₂` of `wR12`, `wR13`. -/
def εQ₁₃ :=
  compCounit (assocCounit I I (I ⊗ I)) (compCounit (assocCounit (I ⊗ I) I I)
    (compCounit (whiskerRightEquivCounit (whiskerRightEquivCounit (braidUnit I I).symm I) I)
      (compCounit (whiskerRightEquivCounit (assocUnit I I I).symm I)
        (compCounit (whiskerRightEquivCounit (whiskerLeftEquivCounit I (braidUnit I I).symm) I)
          (assocUnit I (I ⊗ I) I).symm))))

/-- Unit of the rest `Q₁₃`. -/
def ηQ₁₃ :=
  compUnit (assocUnit I I (I ⊗ I)) (compUnit (assocUnit (I ⊗ I) I I)
    (compUnit (whiskerRightEquivUnit (whiskerRightEquivUnit (braidCounit I I).symm I) I)
      (compUnit (whiskerRightEquivUnit (assocCounit I I I).symm I)
        (compUnit (whiskerRightEquivUnit (whiskerLeftEquivUnit I (braidCounit I I).symm) I)
          (assocCounit I (I ⊗ I) I).symm))))

/-- Counit of the head `P₁₄ = a₂ ⊙ (U⊗a) ⊙ (U⊗b₂') ⊙ (U⊗a) ⊙ a•₃ ⊙ a•₁` of `wR13`, `wR14`. -/
def εP₁₄ :=
  compCounit (assocUnit I (I ⊗ I) I).symm (compCounit (whiskerLeftEquivCounit I (assocUnit I I I).symm)
    (compCounit (whiskerLeftEquivCounit I (braidUnit I (I ⊗ I)).symm)
      (compCounit (whiskerLeftEquivCounit I (assocUnit I I I).symm)
        (compCounit (assocCounit I I (I ⊗ I)) (assocCounit (I ⊗ I) I I)))))

/-- Unit of the head `P₁₄`. -/
def ηP₁₄ :=
  compUnit (assocCounit I (I ⊗ I) I).symm (compUnit (whiskerLeftEquivUnit I (assocCounit I I I).symm)
    (compUnit (whiskerLeftEquivUnit I (braidCounit I (I ⊗ I)).symm)
      (compUnit (whiskerLeftEquivUnit I (assocCounit I I I).symm)
        (compUnit (assocUnit I I (I ⊗ I)) (assocUnit (I ⊗ I) I I)))))

/-! ### Face R13 -/

/-- The common tail part of `ρR12α β` and `ρR13 β b₂'ā`: `a₂ ⊙ (U⊗a) ⊙ Q₁₃ ≅ W₂ᵗ`, the tail `hexRTgt ⊗ U` trivialised by `refRTgtR β`. -/
def σ₁₃ (β : Lb B ≅ 𝟙 (I ⊗ I)) : C2 ≫ Ua ≫ Q₁₃ ≅ wW₂ B :=
  (⊗𝟙 : C2 ≫ Ua ≫ Q₁₃ ≅ (C2 ≫ Ua ≫ B3 ≫ B1) ≫ X₁₃ ≫ C2) ≪≫
    whiskerLeftIso (C2 ≫ Ua ≫ B3 ≫ B1) (whiskerRightIso (refRTgtR β) C2) ≪≫
    (⊗𝟙 : (C2 ≫ Ua ≫ B3 ≫ B1) ≫ aU ≫ C2 ≅ wW₂ B)

/-- **Shape:** the class of R13 w.r.t. `ρR12α`, `ρR13` is the class of the face `a₂ ◁ ((tensorLeftIso₃₃ I (hexR I I I))⁻¹ ▷ Q₁₃)` w.r.t.
the head-group references followed by the common tail reference `σ₁₃`. -/
theorem relClass_fR13_shape (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρR12α β) (ρR13 β b₂'ā) fR13 =
      relClass ε₂ (whiskerLeftIso C2 (whiskerRightIso (refRTgtL β) Q₁₃) ≪≫ σ₁₃ β)
        (whiskerLeftIso C2 (whiskerRightIso (refRSrcL b₂'ā) Q₁₃) ≪≫ σ₁₃ β)
        (whiskerLeftIso C2 (whiskerRightIso (tensorLeftIso₃₃ I (hexR I I I)).symm Q₁₃)) := by
  unfold relClass
  congr 1
  ext
  simp only [fR13, ρR12α, ρR13, σ₁₃, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The class of face R13 is `r̂⁻¹` transported along `L_{(I⊗I)⊗I}` and then along `a₂`.** -/
theorem relClass_fR13 (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρR12α β) (ρR13 β b₂'ā) fR13 =
      autTransport εC2
        (autTransport (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) ((I ⊗ I) ⊗ I)).symm
          (rHat (refRSrc b₂'ā) (refRTgt β))).symm := by
  rw [relClass_fR13_shape β b₂'ā ε₂, relClass_middle εC2 ηC2 εUa ηUa εQ₁₃ ηQ₁₃ ε₂ (σ₁₃ β), relClass_symm]
  congr 1
  congr 1
  exact relClass_tensorLeftIso₃₃ (assocUnit I I I).symm (assocCounit I I I).symm (refRSrc b₂'ā) (refRTgt β) (hexR I I I)

/-! ### Face R14 -/

/-- The common head part of `ρR13 β b₂'ā` and `ρR14 b₂'ā`, read after the tail: `P₁₄ ⊙ (a⊗U) ⊙ a₂ ≅ W₂ᵗ`, the head group
`U ⊗ hexRSrc` trivialised by `refRSrcL b₂'ā`. -/
def σ₁₄ (b₂'ā : Lb₂' B ≅ Lā B) : P₁₄ ≫ aU ≫ C2 ≅ wW₂ B :=
  (⊗𝟙 : P₁₄ ≫ aU ≫ C2 ≅ C2 ≫ Hg ≫ B3 ≫ B1 ≫ aU ≫ C2) ≪≫
    whiskerLeftIso C2 (whiskerRightIso (refRSrcL b₂'ā) (B3 ≫ B1 ≫ aU ≫ C2))

/-- **Shape:** the class of R14 w.r.t. `ρR13`, `ρR14` is the class of the tail face `P₁₄ ◁ ((tensorRightIso₃₃ (hexR I I I) I)⁻¹ ▷ a₂)`
w.r.t. the tail-group references followed by the common head reference `σ₁₄` (head reference exchanged past the tail cells). -/
theorem relClass_fR14_shape (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρR13 β b₂'ā) (ρR14 b₂'ā) fR14 =
      relClass ε₂ (whiskerLeftIso P₁₄ (whiskerRightIso (refRTgtR β) C2) ≪≫ σ₁₄ b₂'ā)
        (whiskerLeftIso P₁₄ (whiskerRightIso (refRSrcR b₂'ā) C2) ≪≫ σ₁₄ b₂'ā)
        (whiskerLeftIso P₁₄ (whiskerRightIso (tensorRightIso₃₃ (hexR I I I) I).symm C2)) := by
  unfold relClass
  congr 1
  ext
  simp only [fR14, ρR13, ρR14, σ₁₄, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 (wW₂ B) ⊗≫
          C2 ◁ (Ua ◁ (M' ◁ ((refRTgtR β).inv ▷ C2)) ≫ (refRSrcL b₂'ā).inv ▷ (M' ≫ X₁₃ ≫ C2)) ⊗≫
          P₁₄ ◁ ((tensorRightIso₃₃ (hexR I I I) I).inv ▷ C2) ⊗≫
          C2 ◁ ((refRSrcL b₂'ā).hom ▷ (M' ≫ X₁₄ ≫ C2) ≫ Ua ◁ (M' ◁ ((refRSrcR b₂'ā).hom ▷ C2))) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wW₂ B) ⊗≫
          C2 ◁ ((refRSrcL b₂'ā).inv ▷ (M' ≫ aU ≫ C2) ≫ Hg ◁ (M' ◁ ((refRTgtR β).inv ▷ C2))) ⊗≫
          P₁₄ ◁ ((tensorRightIso₃₃ (hexR I I I) I).inv ▷ C2) ⊗≫
          C2 ◁ (Hg ◁ (M' ◁ ((refRSrcR b₂'ā).hom ▷ C2)) ≫ (refRSrcL b₂'ā).hom ▷ (M' ≫ aU ≫ C2)) ⊗≫
          𝟙 (wW₂ B) := by
        rw [whisker_exchange (refRSrcL b₂'ā).inv (M' ◁ ((refRTgtR β).inv ▷ C2)),
          ← whisker_exchange (refRSrcL b₂'ā).hom (M' ◁ ((refRSrcR b₂'ā).hom ▷ C2))]
    _ = _ := by bicategory

/-- **The class of face R14 is `r̂⁻¹` transported along `R_{(I⊗I)⊗I}` and then along the head `P₁₄`.** -/
theorem relClass_fR14 (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρR13 β b₂'ā) (ρR14 b₂'ā) fR14 =
      autTransport εP₁₄
        (autTransport (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) ((I ⊗ I) ⊗ I)).symm
          (rHat (refRSrc b₂'ā) (refRTgt β))).symm := by
  rw [relClass_fR14_shape β b₂'ā ε₂, relClass_middle εP₁₄ ηP₁₄ εaU ηaU εC2 ηC2 ε₂ (σ₁₄ b₂'ā), relClass_symm]
  congr 1
  congr 1
  exact relClass_tensorRightIso₃₃ (assocUnit I I I).symm (assocCounit I I I).symm (refRSrc b₂'ā) (refRTgt β)
    (hexR I I I)

end Cattrace.BraidedMonoidalBicategory.Shuffle22
