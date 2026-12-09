import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.HexagonClassesAtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassTransportRel
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnitMain

/-!
# References of the hexagon words of axiom (5) at `I⁴`, and the class of a letter in a word — region B3c, part 2c

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). Convention (A) (hand NL, 2026-11-17): every letter's class
is defined once at its own words (`rHat`, `sHat`, `HexagonClassesAtUnit`), and an occurrence of the letter inside a bigger word is
read by the transport bricks. This module provides

* the generic reading lemmas: `relClass_conj_refs` (structural glue around a face and its references cancels),
  `relClass_counit_indep` (the class does not depend on the inverse data of the base), `relClass_head`, `relClass_tail`,
  `relClass_middle` (a face `θ` on a stretch of a word, read through references that agree on the rest of the word, is the
  class of `θ` at its own words transported along the head of the word), and `relClass_tensorRightIso₃₃`,
  `relClass_tensorLeftIso₃₃` (a face `e ⊗ U_I`, `U_I ⊗ e` with the tensorators absorbed, read through the tensored references, is
  the class of `e` transported along `R`, `L`);
* the references of the hexagon words of the two chains to `W₁ᵗ`, `W₂ᵗ` through the tensorators and the letter-level references
  `refSSrc b₂a`, `refSTgt β`, `refRSrc b₂'ā`, `refRTgt β`: `ρR1 b₂a`, `ρR2 β b₂a`, `ρR3α β` (left; the last is the α-route
  twin of `Shuffle22Refs.refR3 β`, which trivialises the braiding letters one by one), `ρR12α β`, `ρR13 β b₂'ā`, `ρR14 b₂'ā`
  (right), and the routed references `ρP b₂a := fR1 ≪≫ ρR1 b₂a`, `ρQ b₂'ā := fR15.symm ≪≫ ρR14 b₂'ā` of the pentagonator faces.

Hypotheses (until the instantiation module): `β : b_{I,I} ≅ U`, `b₂a : b_{I⊗I,I} ≅ a`, `b₂'ā : b_{I,I⊗I} ≅ a•` (BU's
`lem_braiding_unit_agree_weak_braid_unit_word_trivialization`). Conventions as in `Shuffle22AtUnit`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C}

/-- **Structural glue around a face cancels against the same glue in the references.** -/
theorem relClass_conj_refs {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ u₁ u₂ : X ⟶ Y} (κ₁ : w₁ ≅ u₁)
    (κ₂ : u₂ ≅ w₂) (ρ₁ : u₁ ≅ V) (ρ₂ : u₂ ≅ V) (θ : u₁ ≅ u₂) :
    relClass ε (κ₁ ≪≫ ρ₁) (κ₂.symm ≪≫ ρ₂) (κ₁ ≪≫ θ ≪≫ κ₂) = relClass ε ρ₁ ρ₂ θ := by
  unfold relClass
  congr 1
  ext
  simp

/-- **The relative class does not depend on the inverse data of the base** (base change along `Iso.refl`). -/
theorem relClass_counit_indep {V : X ⟶ Y} {V' V'' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) (ε' : V ≫ V'' ≅ 𝟙 X)
    (η : 𝟙 Y ≅ V' ≫ V) {w₁ w₂ : X ⟶ Y} (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε' ρ₁ ρ₂ θ = relClass ε ρ₁ ρ₂ θ := by
  have h := Cattrace.BraidedMonoidalBicategory.relClass_base_change ε ε' η (Iso.refl V) ρ₁ ρ₂ θ
  simpa only [Iso.trans_refl] using h

/-- **A face at the head of a word**, read through references that agree on the rest `Q` of the word (`σ`), is the class of the
face at its own words. -/
theorem relClass_head {Z : C} {V : X ⟶ Y} {V' : Y ⟶ X} (εV : V ≫ V' ≅ 𝟙 X) (ηV : 𝟙 Y ≅ V' ≫ V)
    {Q : Y ⟶ Z} {Q' : Z ⟶ Y} (εQ : Q ≫ Q' ≅ 𝟙 Y) (ηQ : 𝟙 Z ≅ Q' ≫ Q)
    {W : X ⟶ Z} {W' : Z ⟶ X} (εW : W ≫ W' ≅ 𝟙 X) (σ : V ≫ Q ≅ W)
    {f g : X ⟶ Y} (ρ₁ : f ≅ V) (ρ₂ : g ≅ V) (θ : f ≅ g) :
    relClass εW (whiskerRightIso ρ₁ Q ≪≫ σ) (whiskerRightIso ρ₂ Q ≪≫ σ) (whiskerRightIso θ Q) =
      relClass εV ρ₁ ρ₂ θ := by
  rw [Cattrace.BraidedMonoidalBicategory.relClass_base_change (compCounit εV εQ) εW (compUnit ηV ηQ) σ, relClass_whiskerRight]

/-- **A face at the tail of a word**, read through references that agree on the head `P` (`σ`), is the class of the face at its
own words transported along `P`. -/
theorem relClass_tail {Z : C} {P : X ⟶ Y} {P' : Y ⟶ X} (εP : P ≫ P' ≅ 𝟙 X) (ηP : 𝟙 Y ≅ P' ≫ P)
    {V : Y ⟶ Z} {V' : Z ⟶ Y} (εV : V ≫ V' ≅ 𝟙 Y) (ηV : 𝟙 Z ≅ V' ≫ V)
    {W : X ⟶ Z} {W' : Z ⟶ X} (εW : W ≫ W' ≅ 𝟙 X) (σ : P ≫ V ≅ W)
    {f g : Y ⟶ Z} (ρ₁ : f ≅ V) (ρ₂ : g ≅ V) (θ : f ≅ g) :
    relClass εW (whiskerLeftIso P ρ₁ ≪≫ σ) (whiskerLeftIso P ρ₂ ≪≫ σ) (whiskerLeftIso P θ) =
      autTransport εP (relClass εV ρ₁ ρ₂ θ) := by
  rw [Cattrace.BraidedMonoidalBicategory.relClass_base_change (compCounit εP εV) εW (compUnit ηP ηV) σ, relClass_whiskerLeft]

/-- **A face in the middle of a word**, read through references that agree on the head `P` and the rest `Q` (`σ`), is the class of
the face at its own words transported along `P`. -/
theorem relClass_middle {Y₂ Z : C} {P : X ⟶ Y} {P' : Y ⟶ X} (εP : P ≫ P' ≅ 𝟙 X) (ηP : 𝟙 Y ≅ P' ≫ P)
    {V : Y ⟶ Y₂} {V' : Y₂ ⟶ Y} (εV : V ≫ V' ≅ 𝟙 Y) (ηV : 𝟙 Y₂ ≅ V' ≫ V)
    {Q : Y₂ ⟶ Z} {Q' : Z ⟶ Y₂} (εQ : Q ≫ Q' ≅ 𝟙 Y₂) (ηQ : 𝟙 Z ≅ Q' ≫ Q)
    {W : X ⟶ Z} {W' : Z ⟶ X} (εW : W ≫ W' ≅ 𝟙 X) (σ : P ≫ V ≫ Q ≅ W)
    {f g : Y ⟶ Y₂} (ρ₁ : f ≅ V) (ρ₂ : g ≅ V) (θ : f ≅ g) :
    relClass εW (whiskerLeftIso P (whiskerRightIso ρ₁ Q) ≪≫ σ) (whiskerLeftIso P (whiskerRightIso ρ₂ Q) ≪≫ σ)
        (whiskerLeftIso P (whiskerRightIso θ Q)) =
      autTransport εP (relClass εV ρ₁ ρ₂ θ) := by
  rw [Cattrace.BraidedMonoidalBicategory.relClass_base_change (compCounit εP (compCounit εV εQ)) εW (compUnit ηP (compUnit ηV ηQ)) σ,
    relClass_whiskerLeft, relClass_whiskerRight]

end Cattrace.Bicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **`e ⊗ U_I` with the tensorators absorbed (`tensorRightIso₃₃ e I`), read through the tensored references, is the class of `e`
transported along `R_X`** (`relClass_tensorRightUnit`, the tensorators cancelling against the references). -/
theorem relClass_tensorRightIso₃₃ {X Y Z W : B} {V : X ⟶ W} {V' : W ⟶ X} (εV : V ≫ V' ≅ 𝟙 X) (ηV : 𝟙 W ≅ V' ≫ V)
    {Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W} {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W}
    (ρ₁ : s₁ ≫ s₂ ≫ s₃ ≅ V) (ρ₂ : t₁ ≫ t₂ ≫ t₃ ≅ V) (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    relClass (whiskerRightEquivCounit εV (unitObj B))
        (tensorRightComp₃ s₁ s₂ s₃ (unitObj B) ≪≫ (tensorFun B).map₂Iso (Iso.prod ρ₁ (Iso.refl (𝟙 (unitObj B)))))
        (tensorRightComp₃ t₁ t₂ t₃ (unitObj B) ≪≫ (tensorFun B).map₂Iso (Iso.prod ρ₂ (Iso.refl (𝟙 (unitObj B)))))
        (tensorRightIso₃₃ e (unitObj B)) =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).symm (relClass εV ρ₁ ρ₂ e) := by
  unfold tensorRightIso₃₃
  rw [← relClass_tensorRightUnit εV ηV ρ₁ ρ₂ e]
  exact relClass_conj_refs _ (tensorRightComp₃ s₁ s₂ s₃ (unitObj B)) (tensorRightComp₃ t₁ t₂ t₃ (unitObj B)).symm _ _ _

/-- **`U_I ⊗ e` with the tensorators absorbed (`tensorLeftIso₃₃ I e`), read through the tensored references, is the class of `e`
transported along `L_X`.** -/
theorem relClass_tensorLeftIso₃₃ {X Y Z W : B} {V : X ⟶ W} {V' : W ⟶ X} (εV : V ≫ V' ≅ 𝟙 X) (ηV : 𝟙 W ≅ V' ≫ V)
    {Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W} {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W}
    (ρ₁ : s₁ ≫ s₂ ≫ s₃ ≅ V) (ρ₂ : t₁ ≫ t₂ ≫ t₃ ≅ V) (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    relClass (whiskerLeftEquivCounit (unitObj B) εV)
        (tensorLeftComp₃ (unitObj B) s₁ s₂ s₃ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ρ₁))
        (tensorLeftComp₃ (unitObj B) t₁ t₂ t₃ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ρ₂))
        (tensorLeftIso₃₃ (unitObj B) e) =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).symm (relClass εV ρ₁ ρ₂ e) := by
  unfold tensorLeftIso₃₃
  rw [← relClass_tensorLeftUnit εV ηV ρ₁ ρ₂ e]
  exact relClass_conj_refs _ (tensorLeftComp₃ (unitObj B) s₁ s₂ s₃) (tensorLeftComp₃ (unitObj B) t₁ t₂ t₃).symm _ _ _

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### The hexagon words tensored with `U_I`, trivialised through the tensorators and the letter-level references -/

/-- `(a•⊗U) ⊙ (b₂⊗U) ⊙ (a•⊗U) = hexSSrc ⊗ U ≅ a•⊗U` (tensorator, then `refSSrc b₂a ⊗ 𝟙`). -/
def refSSrcR (b₂a : Lb₂ B ≅ La B) : (Lā B ⊗ₘ 𝟙 I) ≫ (Lb₂ B ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≅ Lā B ⊗ₘ 𝟙 I :=
  tensorRightComp₃ (Lā B) (Lb₂ B) (Lā B) I ≪≫ (tensorFun B).map₂Iso (Iso.prod (refSSrc b₂a) (Iso.refl (𝟙 I)))

/-- `((U⊗b)⊗U) ⊙ (a•⊗U) ⊙ ((b⊗U)⊗U) = hexSTgt ⊗ U ≅ a•⊗U` (tensorator, then `refSTgt β ⊗ 𝟙`). -/
def refSTgtR (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≅ Lā B ⊗ₘ 𝟙 I :=
  tensorRightComp₃ (𝟙 I ⊗ₘ Lb B) (Lā B) (Lb B ⊗ₘ 𝟙 I) I ≪≫
    (tensorFun B).map₂Iso (Iso.prod (refSTgt β) (Iso.refl (𝟙 I)))

/-- `(U⊗a•) ⊙ (U⊗b₂) ⊙ (U⊗a•) = U ⊗ hexSSrc ≅ U⊗a•`. -/
def refSSrcL (b₂a : Lb₂ B ≅ La B) : (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B) ≅ 𝟙 I ⊗ₘ Lā B :=
  tensorLeftComp₃ I (Lā B) (Lb₂ B) (Lā B) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (refSSrc b₂a))

/-- `(U⊗(U⊗b)) ⊙ (U⊗a•) ⊙ (U⊗(b⊗U)) = U ⊗ hexSTgt ≅ U⊗a•`. -/
def refSTgtL (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≅ 𝟙 I ⊗ₘ Lā B :=
  tensorLeftComp₃ I (𝟙 I ⊗ₘ Lb B) (Lā B) (Lb B ⊗ₘ 𝟙 I) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (refSTgt β))

/-- `(U⊗a) ⊙ (U⊗b₂') ⊙ (U⊗a) = U ⊗ hexRSrc ≅ U⊗a`. -/
def refRSrcL (b₂'ā : Lb₂' B ≅ Lā B) : (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ Lb₂' B) ≫ (𝟙 I ⊗ₘ La B) ≅ 𝟙 I ⊗ₘ La B :=
  tensorLeftComp₃ I (La B) (Lb₂' B) (La B) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (refRSrc b₂'ā))

/-- `(U⊗(b⊗U)) ⊙ (U⊗a) ⊙ (U⊗(U⊗b)) = U ⊗ hexRTgt ≅ U⊗a`. -/
def refRTgtL (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≅ 𝟙 I ⊗ₘ La B :=
  tensorLeftComp₃ I (Lb B ⊗ₘ 𝟙 I) (La B) (𝟙 I ⊗ₘ Lb B) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (refRTgt β))

/-- `(a⊗U) ⊙ (b₂'⊗U) ⊙ (a⊗U) = hexRSrc ⊗ U ≅ a⊗U`. -/
def refRSrcR (b₂'ā : Lb₂' B ≅ Lā B) : (La B ⊗ₘ 𝟙 I) ≫ (Lb₂' B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≅ La B ⊗ₘ 𝟙 I :=
  tensorRightComp₃ (La B) (Lb₂' B) (La B) I ≪≫ (tensorFun B).map₂Iso (Iso.prod (refRSrc b₂'ā) (Iso.refl (𝟙 I)))

/-- `((b⊗U)⊗U) ⊙ (a⊗U) ⊙ ((U⊗b)⊗U) = hexRTgt ⊗ U ≅ a⊗U`. -/
def refRTgtR (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≅ La B ⊗ₘ 𝟙 I :=
  tensorRightComp₃ (Lb B ⊗ₘ 𝟙 I) (La B) (𝟙 I ⊗ₘ Lb B) I ≪≫
    (tensorFun B).map₂Iso (Iso.prod (refRTgt β) (Iso.refl (𝟙 I)))

/-! ### The references of the hexagon words (left chain, target `W₁ᵗ = (a•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a•)`) -/

/-- `wR1 = [(a•⊗U) ⊙ (b₂⊗U) ⊙ (a•⊗U)] ⊙ a₁ ⊙ a₃ ⊙ [(U⊗a•) ⊙ (U⊗b₂) ⊙ (U⊗a•)] ≅ W₁ᵗ`: head `hexSSrc ⊗ U` and tail `U ⊗ hexSSrc`
through `refSSrc b₂a`. -/
def ρR1 (b₂a : Lb₂ B ≅ La B) : wR1 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (refSSrcR b₂a)
      (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B)) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B) (refSSrcL b₂a) ≪⊗≫
    Iso.refl _

/-- `wR2 = [((U⊗b)⊗U) ⊙ (a•⊗U) ⊙ ((b⊗U)⊗U)] ⊙ a₁ ⊙ a₃ ⊙ [(U⊗a•) ⊙ (U⊗b₂) ⊙ (U⊗a•)] ≅ W₁ᵗ`: head `hexSTgt ⊗ U` through
`refSTgt β`, tail `U ⊗ hexSSrc` through `refSSrc b₂a`. -/
def ρR2 (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B) : wR2 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (refSTgtR β)
      (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B)) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B) (refSSrcL b₂a) ≪⊗≫
    Iso.refl _

/-- `wR3 = [((U⊗b)⊗U) ⊙ (a•⊗U) ⊙ ((b⊗U)⊗U)] ⊙ a₁ ⊙ a₃ ⊙ [(U⊗(U⊗b)) ⊙ (U⊗a•) ⊙ (U⊗(b⊗U))] ≅ W₁ᵗ`, the α-route: head
`hexSTgt ⊗ U` and tail `U ⊗ hexSTgt` through `refSTgt β` (the landed `refR3 β` trivialises the four braiding letters one by one;
the two differ by the junction class `relClass ε₁ (refR3 β) (ρR3α β) (Iso.refl _)`). -/
def ρR3α (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR3 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (refSTgtR β)
      (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B) (refSTgtL β) ≪⊗≫
    Iso.refl _

/-- `wP ≅ W₁ᵗ`, routed through the pentagonator face R1: `ρP := R1 ; ρR1` (so that R1 has class zero and `π₃` sits in the class
of L1). -/
def ρP (b₂a : Lb₂ B ≅ La B) : wP B ≅ wW₁ B :=
  fR1 ≪≫ ρR1 b₂a

/-! ### The references of the hexagon words (right chain, target `W₂ᵗ = a₂ ⊙ (U⊗a) ⊙ a•₃ ⊙ a•₁ ⊙ (a⊗U) ⊙ a₂`) -/

/-- `wR14 = a₂ ⊙ [(U⊗a) ⊙ (U⊗b₂') ⊙ (U⊗a)] ⊙ a•₃ ⊙ a•₁ ⊙ [(a⊗U) ⊙ (b₂'⊗U) ⊙ (a⊗U)] ⊙ a₂ ≅ W₂ᵗ`: `U ⊗ hexRSrc` and `hexRSrc ⊗ U`
through `refRSrc b₂'ā`. -/
def ρR14 (b₂'ā : Lb₂' B ≅ Lā B) : wR14 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (refRSrcL b₂'ā)
        (Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ (Lb₂' B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B) (whiskerRightIso (refRSrcR b₂'ā) (La₂ B)) ≪⊗≫
    Iso.refl _

/-- `wR13 = a₂ ⊙ [(U⊗a) ⊙ (U⊗b₂') ⊙ (U⊗a)] ⊙ a•₃ ⊙ a•₁ ⊙ [((b⊗U)⊗U) ⊙ (a⊗U) ⊙ ((U⊗b)⊗U)] ⊙ a₂ ≅ W₂ᵗ`: `U ⊗ hexRSrc` through
`refRSrc b₂'ā`, `hexRTgt ⊗ U` through `refRTgt β`. -/
def ρR13 (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B) : wR13 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (refRSrcL b₂'ā)
        (Lā₃ B ≫ Lā₁ B ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B) (whiskerRightIso (refRTgtR β) (La₂ B)) ≪⊗≫
    Iso.refl _

/-- `wR12 = a₂ ⊙ [(U⊗(b⊗U)) ⊙ (U⊗a) ⊙ (U⊗(U⊗b))] ⊙ a•₃ ⊙ a•₁ ⊙ [((b⊗U)⊗U) ⊙ (a⊗U) ⊙ ((U⊗b)⊗U)] ⊙ a₂ ≅ W₂ᵗ`, the α-route:
`U ⊗ hexRTgt` and `hexRTgt ⊗ U` through `refRTgt β` (the landed `refR12 β` is the one-by-one route; junction class
`relClass ε₂ (refR12 β) (ρR12α β) (Iso.refl _)`). -/
def ρR12α (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR12 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (refRTgtL β)
        (Lā₃ B ≫ Lā₁ B ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B) (whiskerRightIso (refRTgtR β) (La₂ B)) ≪⊗≫
    Iso.refl _

/-- `wQ ≅ W₂ᵗ`, routed through the pentagonator face R15: `ρQ := R15⁻¹ ; ρR14` (so that R15 has class zero and `π₄` sits in the
class of L4). -/
def ρQ (b₂'ā : Lb₂' B ≅ Lā B) : wQ B ≅ wW₂ B :=
  fR15.symm ≪≫ ρR14 b₂'ā

/-! ### The pentagonator faces have class zero w.r.t. the routed references -/

/-- `relClass ε₁ ρR1 ρP R1⁻¹ = 𝟙`. -/
theorem relClass_fR1_symm (b₂a : Lb₂ B ≅ La B) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρR1 b₂a) (ρP b₂a) fR1.symm = Iso.refl _ := by
  unfold relClass ρP
  rw [← autClass_refl ε₁]
  congr 1
  ext
  simp

/-- `relClass ε₂ ρR14 ρQ R15 = 𝟙`. -/
theorem relClass_fR15 (b₂'ā : Lb₂' B ≅ Lā B) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρR14 b₂'ā) (ρQ b₂'ā) fR15 = Iso.refl _ := by
  unfold relClass ρQ
  rw [← autClass_refl ε₂]
  congr 1
  ext
  simp

end Cattrace.BraidedMonoidalBicategory.Shuffle22
