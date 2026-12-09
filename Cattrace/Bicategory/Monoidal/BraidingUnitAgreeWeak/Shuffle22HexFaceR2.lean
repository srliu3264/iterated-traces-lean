import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexRefs

/-!
# Face R2 of axiom (5) at `I⁴` is `ŝ` transported — region B3c, part 2c

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). Face R2 is `S_{I,I,I} ⊗ U_I` with the tensorators
absorbed (`tensorRightIso₃₃ (hexS I I I) I`), at the head of the words `wR1`, `wR2`. Read through the stock references
`ρR1 b₂a`, `ρR2 β b₂a` (`Shuffle22HexRefs`), which agree on the rest of the word, its class is the class `ŝ` of `S_{I,I,I}`
at its own words (`sHat (refSSrc b₂a) (refSTgt β)`, `HexagonClassesAtUnit`) transported along `R_{I⊗(I⊗I)}`:
`relClass_fR2`. Proof: the structural glue of the face and of the references cancels (`bicategory`), the common tail reference
is removed by base change (`relClass_head`), and `relClass_tensorRightIso₃₃` reads the tensored face.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C}

/-- `relClass_conj_refs` with the second glue and its inverse given separately (`κ₂ ≪≫ κ₂' = Iso.refl`). -/
theorem relClass_conj_refs' {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ u₁ u₂ : X ⟶ Y} (κ₁ : w₁ ≅ u₁)
    (κ₂ : u₂ ≅ w₂) (κ₂' : w₂ ≅ u₂) (hκ : κ₂ ≪≫ κ₂' = Iso.refl _) (ρ₁ : u₁ ≅ V) (ρ₂ : u₂ ≅ V) (θ : u₁ ≅ u₂) :
    relClass ε (κ₁ ≪≫ ρ₁) (κ₂' ≪≫ ρ₂) (κ₁ ≪≫ θ ≪≫ κ₂) = relClass ε ρ₁ ρ₂ θ := by
  have h' : κ₂'.hom = κ₂.inv := (Iso.hom_comp_eq_id κ₂).mp (by simpa using congrArg Iso.hom hκ)
  have : κ₂' = κ₂.symm := Iso.ext h'
  rw [this]
  exact relClass_conj_refs ε κ₁ κ₂ ρ₁ ρ₂ θ

end Cattrace.Bicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- The rest of `wR1`, `wR2` after the head: `Q₁ = a₁ ⊙ a₃ ⊙ (U⊗a•) ⊙ (U⊗b₂) ⊙ (U⊗a•)`, and its tail `T₁` (local notation). -/
local notation "T₁" => ((𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B))
local notation "Q₁" => (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B))

/-- The counit of the rest `Q₁` (letter counits composed by `compCounit`). -/
def εQ₁ :=
  compCounit (assocUnit (I ⊗ I) I I).symm (compCounit (assocUnit I I (I ⊗ I)).symm
    (compCounit (whiskerLeftEquivCounit I (assocCounit I I I))
      (compCounit (whiskerLeftEquivCounit I (braidUnit (I ⊗ I) I).symm) (whiskerLeftEquivCounit I (assocCounit I I I)))))

/-- The unit of the rest `Q₁` (letter units composed by `compUnit`; the inverse data of `εQ₁`). -/
def ηQ₁ :=
  compUnit (assocCounit (I ⊗ I) I I).symm (compUnit (assocCounit I I (I ⊗ I)).symm
    (compUnit (whiskerLeftEquivUnit I (assocUnit I I I))
      (compUnit (whiskerLeftEquivUnit I (braidCounit (I ⊗ I) I).symm) (whiskerLeftEquivUnit I (assocUnit I I I)))))

/-- The common tail part of `ρR1 b₂a` and `ρR2 β b₂a`: `(a•⊗U) ⊙ Q₁ ≅ W₁ᵗ`, the tail `U ⊗ hexSSrc` trivialised by `refSSrcL b₂a`,
with the associators written out. -/
def σ₁ (b₂a : Lb₂ B ≅ La B) : (Lā B ⊗ₘ 𝟙 I) ≫ Q₁ ≅ wW₁ B :=
  whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (α_ (La₁ B) (La₃ B) T₁).symm ≪≫ (α_ (Lā B ⊗ₘ 𝟙 I) (La₁ B ≫ La₃ B) T₁).symm ≪≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B) (refSSrcL b₂a) ≪≫
    α_ (Lā B ⊗ₘ 𝟙 I) (La₁ B ≫ La₃ B) (𝟙 I ⊗ₘ Lā B) ≪≫ whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (α_ (La₁ B) (La₃ B) (𝟙 I ⊗ₘ Lā B))

/-- **Shape:** the class of R2 w.r.t. `ρR1`, `ρR2` is the class of the head face `tensorRightIso₃₃ (hexS I I I) I ▷ Q₁` w.r.t. the
head references followed by the common tail reference `σ₁` (the bicategorical glue cancels). -/
theorem relClass_fR2_shape (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B)
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρR1 b₂a) (ρR2 β b₂a) fR2 =
      relClass ε₁ (whiskerRightIso (refSSrcR b₂a) Q₁ ≪≫ σ₁ b₂a) (whiskerRightIso (refSTgtR β) Q₁ ≪≫ σ₁ b₂a)
        (whiskerRightIso (tensorRightIso₃₃ (hexS I I I) I) Q₁) := by
  unfold relClass
  congr 1
  ext
  simp only [fR2, ρR1, ρR2, σ₁, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The class of face R2 is `ŝ` transported along `R_{I⊗(I⊗I)}`:**
`relClass ε₁ (ρR1 b₂a) (ρR2 β b₂a) R2 = autTransport (η^R_{I⊗(I⊗I)})⁻¹ (sHat (refSSrc b₂a) (refSTgt β))`. -/
theorem relClass_fR2 (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B)
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρR1 b₂a) (ρR2 β b₂a) fR2 =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (I ⊗ (I ⊗ I))).symm
        (sHat (refSSrc b₂a) (refSTgt β)) := by
  rw [relClass_fR2_shape β b₂a ε₁,
    relClass_head (whiskerRightEquivCounit (assocCounit I I I) I) (whiskerRightEquivUnit (assocUnit I I I) I) εQ₁ ηQ₁ ε₁
      (σ₁ b₂a)]
  exact relClass_tensorRightIso₃₃ (assocCounit I I I) (assocUnit I I I) (refSSrc b₂a) (refSTgt β) (hexS I I I)

end Cattrace.BraidedMonoidalBicategory.Shuffle22
