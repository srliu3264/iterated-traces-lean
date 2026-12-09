import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexRefs

/-!
# Face R3 of axiom (5) at `I⁴` is `ŝ` transported — region B3c, part 2c

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). Face R3 is `U_I ⊗ S_{I,I,I}` with the tensorators
absorbed (`tensorLeftIso₃₃ I (hexS I I I)`), at the tail of the words `wR2`, `wR3`, after the head
`P₃ = ((U⊗b)⊗U) ⊙ (a•⊗U) ⊙ ((b⊗U)⊗U) ⊙ a₁ ⊙ a₃`. Read through the stock references `ρR2 β b₂a` and `ρR3α β`
(`Shuffle22HexRefs`), which agree on the head (`refSTgtR β`), its class is `ŝ` transported along `L_{I⊗(I⊗I)}` and then along
`P₃`: `relClass_fR3`. Proof: the head reference is exchanged past the tail cells (`whisker_exchange`, twice), the common head
reference is removed by base change (`relClass_tail`), and `relClass_tensorLeftIso₃₃` reads the tensored face.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- The letters and stretches of `wR2`, `wR3` (local notation): head `H₂ = hexSTgt ⊗ U` expanded, middle `M = a₁ ⊙ a₃`,
`P₃ = H₂ ⊙ M`, tails `T₁ = U ⊗ hexSSrc`, `T₃ = U ⊗ hexSTgt` expanded, `Q₀ = M ⊙ (U⊗a•)`. -/
local notation "hL" => ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)
local notation "bUU" => ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "H₂" => (hL ≫ (Lā B ⊗ₘ 𝟙 I) ≫ bUU)
local notation "M" => (La₁ B ≫ La₃ B)
local notation "P₃" => (hL ≫ (Lā B ⊗ₘ 𝟙 I) ≫ bUU ≫ La₁ B ≫ La₃ B)
local notation "T₁" => ((𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B))
local notation "T₃" => ((𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))
local notation "Q₀" => (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B))

/-- The counit of the head `P₃` (letter counits composed by `compCounit`; the braiding letters through `braidUnit`). -/
def εP₃ :=
  compCounit (whiskerRightEquivCounit (whiskerLeftEquivCounit I (braidUnit I I).symm) I)
    (compCounit (whiskerRightEquivCounit (assocCounit I I I) I)
      (compCounit (whiskerRightEquivCounit (whiskerRightEquivCounit (braidUnit I I).symm I) I)
        (compCounit (assocUnit (I ⊗ I) I I).symm (assocUnit I I (I ⊗ I)).symm)))

/-- The unit of the head `P₃` (the inverse data of `εP₃`). -/
def ηP₃ :=
  compUnit (whiskerRightEquivUnit (whiskerLeftEquivUnit I (braidCounit I I).symm) I)
    (compUnit (whiskerRightEquivUnit (assocUnit I I I) I)
      (compUnit (whiskerRightEquivUnit (whiskerRightEquivUnit (braidCounit I I).symm I) I)
        (compUnit (assocCounit (I ⊗ I) I I).symm (assocCounit I I (I ⊗ I)).symm)))

/-- The common head part of `ρR2 β b₂a` and `ρR3α β`, read after the tail: `P₃ ⊙ (U⊗a•) ≅ W₁ᵗ`, the head `hexSTgt ⊗ U` trivialised
by `refSTgtR β` (bicategorical glue by `⊗𝟙`). -/
def σ₃ (β : Lb B ≅ 𝟙 (I ⊗ I)) : P₃ ≫ (𝟙 I ⊗ₘ Lā B) ≅ wW₁ B :=
  (⊗𝟙 : P₃ ≫ (𝟙 I ⊗ₘ Lā B) ≅ H₂ ≫ Q₀) ≪≫ whiskerRightIso (refSTgtR β) Q₀

/-- **Shape:** the class of R3 w.r.t. `ρR2`, `ρR3α` is the class of the tail face `P₃ ◁ tensorLeftIso₃₃ I (hexS I I I)` w.r.t. the tail
references followed by the common head reference `σ₃` (the head reference exchanged past the tail cells, the glue cancelled). -/
theorem relClass_fR3_shape (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B)
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρR2 β b₂a) (ρR3α β) fR3 =
      relClass ε₁ (whiskerLeftIso P₃ (refSSrcL b₂a) ≪≫ σ₃ β) (whiskerLeftIso P₃ (refSTgtL β) ≪≫ σ₃ β)
        (whiskerLeftIso P₃ (tensorLeftIso₃₃ I (hexS I I I))) := by
  unfold relClass
  congr 1
  ext
  simp only [fR3, ρR2, ρR3α, σ₃, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 (wW₁ B) ⊗≫
          ((Lā B ⊗ₘ 𝟙 I) ◁ (M ◁ (refSSrcL b₂a).inv) ≫ (refSTgtR β).inv ▷ (M ≫ T₁)) ⊗≫
          P₃ ◁ (tensorLeftIso₃₃ I (hexS I I I)).hom ⊗≫
          ((refSTgtR β).hom ▷ (M ≫ T₃) ≫ (Lā B ⊗ₘ 𝟙 I) ◁ (M ◁ (refSTgtL β).hom)) ⊗≫
          𝟙 (wW₁ B) := by
        bicategory
    _ = 𝟙 (wW₁ B) ⊗≫
          ((refSTgtR β).inv ▷ (M ≫ (𝟙 I ⊗ₘ Lā B)) ≫ H₂ ◁ (M ◁ (refSSrcL b₂a).inv)) ⊗≫
          P₃ ◁ (tensorLeftIso₃₃ I (hexS I I I)).hom ⊗≫
          (H₂ ◁ (M ◁ (refSTgtL β).hom) ≫ (refSTgtR β).hom ▷ (M ≫ (𝟙 I ⊗ₘ Lā B))) ⊗≫
          𝟙 (wW₁ B) := by
        rw [whisker_exchange (refSTgtR β).inv (M ◁ (refSSrcL b₂a).inv),
          ← whisker_exchange (refSTgtR β).hom (M ◁ (refSTgtL β).hom)]
    _ = _ := by bicategory

/-- **The class of face R3 is `ŝ` transported along `L_{I⊗(I⊗I)}` and then along the head `P₃`:**
`relClass ε₁ (ρR2 β b₂a) (ρR3α β) R3 = autTransport ε_{P₃} (autTransport (η^L_{I⊗(I⊗I)})⁻¹ (sHat (refSSrc b₂a) (refSTgt β)))`. -/
theorem relClass_fR3 (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B)
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρR2 β b₂a) (ρR3α β) fR3 =
      autTransport εP₃
        (autTransport (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (I ⊗ (I ⊗ I))).symm
          (sHat (refSSrc b₂a) (refSTgt β))) := by
  rw [relClass_fR3_shape β b₂a ε₁,
    relClass_tail εP₃ ηP₃ (whiskerLeftEquivCounit I (assocCounit I I I)) (whiskerLeftEquivUnit I (assocUnit I I I)) ε₁
      (σ₃ β)]
  congr 1
  exact relClass_tensorLeftIso₃₃ (assocCounit I I I) (assocUnit I I I) (refSSrc b₂a) (refSTgt β) (hexS I I I)

end Cattrace.BraidedMonoidalBicategory.Shuffle22
