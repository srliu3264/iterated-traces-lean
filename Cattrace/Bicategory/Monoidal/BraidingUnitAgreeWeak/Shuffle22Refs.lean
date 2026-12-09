import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Classes
import Mathlib.Tactic.CategoryTheory.Slice

/-!
# The β-references of the braiding-free words and the class of the interchanger — region B3c, part 2a

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c), second part, the pieces that need no brick: for the
words of the chase whose braiding letters are all `b = b_{I,I}` (wR3–wR6 on the left, wR8–wR12 on the right; wL1, wL3 with
`b₂₂` are `tL₁ bb`, `tL₂ bb`), the **reference isos** to the trivialised words `W₁ᵗ`, `W₂ᵗ` are the β-trivialisations of those
letters in place (`trivUb trivbU trivU₂b trivbU₂ trivUbU trivUUb` of `Shuffle22AtUnit`, and here `trivUUb'` for `U⊗(U⊗b)`,
`trivbUU` for `(b⊗U)⊗U`): `refR3 refR4 refR5 : wRk ≅ W₁ᵗ`, `refR9 … refR12 : wRk ≅ W₂ᵗ` (`refR6 = tR₁ β`, `refR8 = tR₂ β`).

With these references the **class of the interchanger face R6 is zero**: `fR6 ≪≫ tR₁ β = refR5 β` (`fR6_trans_tR₁`), hence
`relClass ε₁ (tR₁ β) (refR5 β) fR6.symm = Iso.refl _` (`relClass_fR6`). This is region B2 (`braidInterchange_I_eq_unit_constraints`:
the interchanger is the conjugate of the identity by `β ⊗ U`, `U ⊗ β`) read additively: trivialising the two braiding letters after the
interchanger is trivialising them before it (`braidInterchange_triv`, two whisker exchanges and the cancellation of `β⁻¹ ; β`).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### Two more braiding letters trivialised -/

/-- `U ⊗ (U ⊗ b) ≅ U_{I⊗(I⊗(I⊗I))}`: `⊗(𝟙, trivUb β)` then `ι`. -/
def trivUUb' (β : Lb B ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (trivUb β)) ≪≫ (tensorFun B).mapId (I, I ⊗ (I ⊗ I))
/-- `(b ⊗ U) ⊗ U ≅ U_{((I⊗I)⊗I)⊗I}`: `⊗(trivbU β, 𝟙)` then `ι`. -/
def trivbUU (β : Lb B ≅ 𝟙 (I ⊗ I)) : ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  (tensorFun B).map₂Iso (Iso.prod (trivbU β) (Iso.refl (𝟙 I))) ≪≫ (tensorFun B).mapId ((I ⊗ I) ⊗ I, I)

/-! ### The β-references of the left chain (target `W₁ᵗ = (a^•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a^•)`) -/

/-- `wR5 = h ⊙ (a^•⊗U) ⊙ a₁ ⊙ (b⊗U₂) ⊙ (U₂⊗b) ⊙ a₃ ⊙ (U⊗a^•) ⊙ t ≅ W₁ᵗ`: `h`, `b⊗U₂`, `U₂⊗b`, `t` trivialised (in this order). -/
def refR5 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR5 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trivUbU β)
      ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ La₃ B ≫
        (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B)
      (whiskerRightIso (trivbU₂ β)
        ((𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B)
      (whiskerRightIso (trivU₂b β) (La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) (trivUUb β) ≪⊗≫
    Iso.refl _
/-- `wR4 = h ⊙ (a^•⊗U) ⊙ a₁ ⊙ (b⊗U₂) ⊙ a₃ ⊙ (U⊗(U⊗b)) ⊙ (U⊗a^•) ⊙ t ≅ W₁ᵗ`. -/
def refR4 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR4 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trivUbU β)
      ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫
        (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B)
      (whiskerRightIso (trivbU₂ β)
        (La₃ B ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B)
      (whiskerRightIso (trivUUb' β) ((𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) (trivUUb β) ≪⊗≫
    Iso.refl _
/-- `wR3 = h ⊙ (a^•⊗U) ⊙ ((b⊗U)⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗(U⊗b)) ⊙ (U⊗a^•) ⊙ t ≅ W₁ᵗ`. -/
def refR3 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR3 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trivUbU β)
      ((Lā B ⊗ₘ 𝟙 I) ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫
        (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    whiskerLeftIso (Lā B ⊗ₘ 𝟙 I)
      (whiskerRightIso (trivbUU β)
        (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B)
      (whiskerRightIso (trivUUb' β) ((𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) (trivUUb β) ≪⊗≫
    Iso.refl _

/-! ### The β-references of the right chain (target `W₂ᵗ = a₂ ⊙ (U⊗a) ⊙ a^•₃ ⊙ a^•₁ ⊙ (a⊗U) ⊙ a₂`) -/

/-- `wR9 = a₂ ⊙ (U⊗(b⊗U)) ⊙ (U⊗a) ⊙ a^•₃ ⊙ (U₂⊗b) ⊙ (b⊗U₂) ⊙ a^•₁ ⊙ (a⊗U) ⊙ a₂ ⊙ t ≅ W₂ᵗ`. -/
def refR9 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR9 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (trivUUb β)
        ((𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫
          La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivU₂b β)
        ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivbU₂ β) (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B) (trivUUb β) ≪⊗≫
    Iso.refl _
/-- `wR10 = a₂ ⊙ (U⊗(b⊗U)) ⊙ (U⊗a) ⊙ a^•₃ ⊙ (U₂⊗b) ⊙ (b⊗U₂) ⊙ a^•₁ ⊙ (a⊗U) ⊙ ((U⊗b)⊗U) ⊙ a₂ ≅ W₂ᵗ`. -/
def refR10 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR10 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (trivUUb β)
        ((𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫
          ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivU₂b β)
        ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivbU₂ β) (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I))
      (whiskerRightIso (trivUbU β) (La₂ B)) ≪⊗≫
    Iso.refl _
/-- `wR11 = a₂ ⊙ (U⊗(b⊗U)) ⊙ (U⊗a) ⊙ (U⊗(U⊗b)) ⊙ a^•₃ ⊙ (b⊗U₂) ⊙ a^•₁ ⊙ (a⊗U) ⊙ ((U⊗b)⊗U) ⊙ a₂ ≅ W₂ᵗ`. -/
def refR11 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR11 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (trivUUb β)
        ((𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ Lā₃ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫
          ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B))
      (whiskerRightIso (trivUUb' β)
        (Lā₃ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivbU₂ β) (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I))
      (whiskerRightIso (trivUbU β) (La₂ B)) ≪⊗≫
    Iso.refl _
/-- `wR12 = a₂ ⊙ (U⊗(b⊗U)) ⊙ (U⊗a) ⊙ (U⊗(U⊗b)) ⊙ a^•₃ ⊙ a^•₁ ⊙ ((b⊗U)⊗U) ⊙ (a⊗U) ⊙ ((U⊗b)⊗U) ⊙ a₂ ≅ W₂ᵗ`. -/
def refR12 (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR12 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (trivUUb β)
        ((𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ Lā₃ B ≫ Lā₁ B ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫
          ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B))
      (whiskerRightIso (trivUUb' β)
        (Lā₃ B ≫ Lā₁ B ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B)
      (whiskerRightIso (trivbUU β) ((La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I))
      (whiskerRightIso (trivUbU β) (La₂ B)) ≪⊗≫
    Iso.refl _

/-! ### The interchanger against the β-trivialisations: region B2 read additively -/

/-- `⊗(𝟙, β⁻¹) ; ⊗(𝟙, β) = 𝟙` (functoriality of `⊗` on 2-cells). -/
theorem map₂_prod_inv_hom_right (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (tensorFun B).map₂ (𝟙 (𝟙 (I ⊗ I)) ×ₘ β.inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 (I ⊗ I)) ×ₘ β.hom) =
      𝟙 (𝟙 (I ⊗ I) ⊗ₘ 𝟙 (I ⊗ I)) := by
  rw [← PrelaxFunctor.map₂_comp]
  have h : (𝟙 (𝟙 (I ⊗ I)) ×ₘ β.inv) ≫ (𝟙 (𝟙 (I ⊗ I)) ×ₘ β.hom) = 𝟙 (𝟙 (I ⊗ I) ×ₘ 𝟙 (I ⊗ I)) :=
    Prod.ext (by simp) (by simp)
  rw [h, PrelaxFunctor.map₂_id]
/-- `⊗(β⁻¹, 𝟙) ; ⊗(β, 𝟙) = 𝟙`. -/
theorem map₂_prod_inv_hom_left (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (tensorFun B).map₂ (β.inv ×ₘ 𝟙 (𝟙 (I ⊗ I))) ≫ (tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 (I ⊗ I))) =
      𝟙 (𝟙 (I ⊗ I) ⊗ₘ 𝟙 (I ⊗ I)) := by
  rw [← PrelaxFunctor.map₂_comp]
  have h : (β.inv ×ₘ 𝟙 (𝟙 (I ⊗ I))) ≫ (β.hom ×ₘ 𝟙 (𝟙 (I ⊗ I))) = 𝟙 (𝟙 (I ⊗ I) ×ₘ 𝟙 (I ⊗ I)) :=
    Prod.ext (by simp) (by simp)
  rw [h, PrelaxFunctor.map₂_id]

/-- **Trivialising the two braiding letters after the interchanger is trivialising them before it:**
`R6 ; (trivU₂b ▷ (b⊗U₂)) ; (U ◁ trivbU₂) = (trivbU₂ ▷ (U₂⊗b)) ; (U ◁ trivU₂b)` as 2-cells `(b⊗U₂) ⊙ (U₂⊗b) ⇒ U ⊙ U`. By region B2
(`braidInterchange_I_eq_unit_constraints`): the interchanger is `(β⊗U ▷ _) ; (_ ◁ U⊗β) ; (_ ◁ β⁻¹⊗U) ; (U⊗β⁻¹ ▷ _)`; the `β⁻¹ ; β` pairs cancel
after one whisker exchange of the unit constraint `ι` with `β ⊗ U`, and one more exchange matches the right side. -/
theorem braidInterchange_triv (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (braidInterchange I I I I).hom ≫ (trivU₂b β).hom ▷ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
        𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (trivbU₂ β).hom =
      (trivbU₂ β).hom ▷ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (trivU₂b β).hom := by
  rw [braidInterchange_I_eq_unit_constraints β]
  simp only [trivU₂b, trivbU₂, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  slice_lhs 4 5 => rw [← comp_whiskerRight, map₂_prod_inv_hom_right, id_whiskerRight]
  simp only [Category.id_comp, Category.assoc]
  slice_lhs 4 5 => rw [← whisker_exchange]
  slice_lhs 3 4 => rw [← whiskerLeft_comp, map₂_prod_inv_hom_left, whiskerLeft_id]
  simp only [Category.id_comp]
  slice_rhs 2 3 => rw [← whisker_exchange]
  simp only [Category.assoc]

/-- The letters of `wR5`, `wR6` for the interchanger computation (local notation). -/
local notation "hL" => ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)
local notation "A1" => (Lā B ⊗ₘ 𝟙 I)
local notation "A2" => La₁ B
local notation "mb" => (Lb B ⊗ₘ 𝟙 (I ⊗ I))
local notation "mu" => (𝟙 (I ⊗ I) ⊗ₘ Lb B)
local notation "S0" => (La₃ B ≫ (𝟙 I ⊗ₘ Lā B))
local notation "tt0" => (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
local notation "Uq" => 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))

/-- **The class of the interchanger face is zero:** `R6 ; tR₁ = refR5` — after `R6`, trivialising the four braiding letters of `wR6`
equals trivialising those of `wR5`. By `braidInterchange_triv` in the slot of the two middle letters, with the head/tail letters carried
through by `headTail_exchange` (the interchanger commutes with the trivialisation of `h`) and the coherence of `B`. -/
theorem fR6_trans_tR₁ (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR6 ≪≫ tR₁ β = refR5 β := by
  ext
  simp only [fR6, tR₁, refR5, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  have hM : (A1 ◁ (A2 ◁ ((α_ mb mu S0).inv ≫ (braidInterchange I I I I).hom ▷ S0 ≫ (α_ mu mb S0).hom))) ≫
      (A1 ◁ (A2 ◁ ((trivU₂b β).hom ▷ (mb ≫ S0) ≫ Uq ◁ ((trivbU₂ β).hom ▷ S0))))
      = (A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ (mu ≫ S0) ≫ Uq ◁ ((trivU₂b β).hom ▷ S0)))) ≫
          𝟙 (A1 ≫ A2 ≫ Uq ≫ Uq ≫ S0) := by
    rw [Category.comp_id, ← whiskerLeft_comp, ← whiskerLeft_comp]
    congr 2
    calc _ = (α_ mb mu S0).inv ≫
          ((braidInterchange I I I I).hom ≫ (trivU₂b β).hom ▷ mb ≫ Uq ◁ (trivbU₂ β).hom) ▷ S0 ≫
          (α_ Uq Uq S0).hom := by
            bicategory
      _ = _ := by
            rw [braidInterchange_triv]
            bicategory
  have key := Cattrace.Bicategory.headTail_exchange (trivUbU β).hom _ _ _ (𝟙 (A1 ≫ A2 ≫ Uq ≫ Uq ≫ S0))
    (trivUUb β).hom hM
  calc _ = 𝟙 (wR5 B) ⊗≫
          (hL ◁ ((A1 ◁ (A2 ◁ ((α_ mb mu S0).inv ≫ (braidInterchange I I I I).hom ▷ S0 ≫
                (α_ mu mb S0).hom))) ▷ tt0) ≫
            (trivUbU β).hom ▷ ((A1 ≫ A2 ≫ mu ≫ mb ≫ S0) ≫ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ (A2 ◁ ((trivU₂b β).hom ▷ (mb ≫ S0) ≫ Uq ◁ ((trivbU₂ β).hom ▷ S0)))) ▷ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ ((A1 ≫ A2 ≫ Uq ≫ Uq ≫ S0) ◁ (trivUUb β).hom)) ⊗≫
          𝟙 (wW₁ B) := by
        bicategory
    _ = 𝟙 (wR5 B) ⊗≫
          ((trivUbU β).hom ▷ ((A1 ≫ A2 ≫ mb ≫ mu ≫ S0) ≫ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ (mu ≫ S0) ≫ Uq ◁ ((trivU₂b β).hom ▷ S0)))) ▷ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ ((A1 ≫ A2 ≫ Uq ≫ Uq ≫ S0) ◁ (trivUUb β).hom) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ (𝟙 (A1 ≫ A2 ≫ Uq ≫ Uq ≫ S0) ▷ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)))) ⊗≫
          𝟙 (wW₁ B) := by
        rw [key]
    _ = _ := by bicategory

/-- **The class of the face R6 is zero** with respect to the β-references `tR₁ β : wR6 ≅ W₁ᵗ`, `refR5 β : wR5 ≅ W₁ᵗ`:
`relClass ε₁ (tR₁ β) (refR5 β) R6⁻¹ = 𝟙`. -/
theorem relClass_fR6 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (tR₁ β) (refR5 β) fR6.symm = Iso.refl _ := by
  unfold relClass
  rw [← fR6_trans_tR₁ β, Iso.symm_self_id_assoc, Iso.symm_self_id, autClass_refl]

end Cattrace.BraidedMonoidalBicategory.Shuffle22
