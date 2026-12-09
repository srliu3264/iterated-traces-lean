import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ATrivMore

/-!
# The `a`-naturality faces of the right chain have class zero — region B3c, part 2b (faces R9–R12)

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). The faces R9, R10 (`a_{(U,b,U)}` and its inverse), R11
(`a•_{(U,U,b)}⁻¹` with `tensorIdLeft`) and R12 (`a•_{(b,U,U)}` with `tensorIdRight`) of Stay's axiom (5) at `I⁴`, read between
the β-references of `Shuffle22AtUnit` / `Shuffle22Refs` (`tR₂ β : wR8 ≅ W₂ᵗ`, `refR9 β`, …, `refR12 β`): each is the unitor glue of
its associator letter (`assocNat_triv_snd`, `assocInvNat_triv_thd`, `assocInvNat_triv_fst` of `Shuffle22ATrivMore`), so the face
followed by the reference of its target word is the reference of its source word, and its relative class is `𝟙`
(`relClass_fR9`, …, `relClass_fR12`; as `relClass_fR6`, `relClass_fR4`, `relClass_fR5`).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### The cores: the generic shapes at `β` -/

/-- **The cell of face R9 between its β-references** (`assocNat_triv_snd` at `β`):
`a_{(U,b,U)} ; (a₂ ◁ trivUUb β) = (trivUbU β ▷ a₂) ; l° ; r°⁻¹`. -/
theorem fR9_core (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (assocNat (𝟙 I) (Lb B) (𝟙 I)).hom ≫ La₂ B ◁ (trivUUb β).hom =
      (trivUbU β).hom ▷ La₂ B ≫ (λ_ (La₂ B)).hom ≫ (ρ_ (La₂ B)).inv :=
  assocNat_triv_snd β

/-- **The cell of face R10 between its β-references** (`fR9_core` inverted):
`a_{(U,b,U)}⁻¹ ; (trivUbU β ▷ a₂) = (a₂ ◁ trivUUb β) ; r° ; l°⁻¹`. -/
theorem fR10_core (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (assocNat (𝟙 I) (Lb B) (𝟙 I)).inv ≫ (trivUbU β).hom ▷ La₂ B =
      La₂ B ◁ (trivUUb β).hom ≫ (ρ_ (La₂ B)).hom ≫ (λ_ (La₂ B)).inv := by
  rw [Iso.inv_comp_eq]
  simp only [← Category.assoc]
  rw [fR9_core]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The cell of face R11 between its β-references** (`assocInvNat_triv_thd` at `β`):
`((a•₃ ◁ tensorIdLeft⁻¹) ; a•_{(U,U,b)}⁻¹) ; (trivUUb' β ▷ a•₃) = (a•₃ ◁ trivU₂b β) ; r° ; l°⁻¹`. -/
theorem fR11_core (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (Lā₃ B ◁ (tensorIdLeft I I (Lb B)).inv ≫ (assocInvNat (𝟙 I) (𝟙 I) (Lb B)).inv) ≫ (trivUUb' β).hom ▷ Lā₃ B =
      Lā₃ B ◁ (trivU₂b β).hom ≫ (ρ_ (Lā₃ B)).hom ≫ (λ_ (Lā₃ B)).inv :=
  assocInvNat_triv_thd β

/-- **The cell of face R12 between its β-references** (`assocInvNat_triv_fst` at `β`):
`((tensorIdRight⁻¹ ▷ a•₁) ; a•_{(b,U,U)}) ; (a•₁ ◁ trivbUU β) = (trivbU₂ β ▷ a•₁) ; l° ; r°⁻¹`. -/
theorem fR12_core (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    ((tensorIdRight (Lb B) I I).inv ▷ Lā₁ B ≫ (assocInvNat (Lb B) (𝟙 I) (𝟙 I)).hom) ≫ Lā₁ B ◁ (trivbUU β).hom =
      (trivbU₂ β).hom ▷ Lā₁ B ≫ (λ_ (Lā₁ B)).hom ≫ (ρ_ (Lā₁ B)).inv :=
  assocInvNat_triv_fst β

/-! ### The glue: face ; reference of the target word = reference of the source word -/

section Glue

/-- The letters of the right chain (local notation). -/
local notation "hL" => ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)
local notation "C2" => La₂ B
local notation "Ua" => (𝟙 I ⊗ₘ La B)
local notation "B3" => Lā₃ B
local notation "mu" => (𝟙 (I ⊗ I) ⊗ₘ Lb B)
local notation "mb" => (Lb B ⊗ₘ 𝟙 (I ⊗ I))
local notation "B1" => Lā₁ B
local notation "aU" => (La B ⊗ₘ 𝟙 I)
local notation "tt0" => (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
local notation "UUb" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B))
local notation "bUU" => ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "Uq" => 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))
local notation "Uh" => 𝟙 (I ⊗ ((I ⊗ I) ⊗ I))
local notation "Uh4" => 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I)
local notation "U3" => 𝟙 (I ⊗ (I ⊗ (I ⊗ I)))
local notation "U4" => 𝟙 (((I ⊗ I) ⊗ I) ⊗ I)

/-- **Face R9 followed by the β-reference of `wR9` is the β-reference of `wR8`:** `R9 ; refR9 β = tR₂ β`. The face acts on the
head `((U⊗b)⊗U) ⊙ a₂`, where `fR9_core` turns it into the head trivialisation; the remaining cells of the two references are the
same, and the coherence of `B` does the rest. -/
theorem fR9_trans_refR9 (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR9 ≪≫ refR9 β = tR₂ β := by
  ext
  simp only [fR9, refR9, tR₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 (wR8 B) ⊗≫
          ((((assocNat (𝟙 I) (Lb B) (𝟙 I)).hom ≫ C2 ◁ (trivUUb β).hom) ▷
              (Ua ≫ B3 ≫ mu ≫ mb ≫ B1 ≫ aU ≫ C2 ≫ tt0)) ≫
            (C2 ≫ Uh) ◁ (Ua ◁ (B3 ◁ ((trivU₂b β).hom ▷ (mb ≫ B1 ≫ aU ≫ C2 ≫ tt0)))) ≫
            (C2 ≫ Uh) ◁ (Ua ◁ (B3 ◁ (Uq ◁ ((trivbU₂ β).hom ▷ (B1 ≫ aU ≫ C2 ≫ tt0))))) ≫
            (C2 ≫ Uh) ◁ (Ua ◁ (B3 ◁ (Uq ◁ (Uq ◁ (B1 ◁ (aU ◁ (C2 ◁ (trivUUb β).hom)))))))) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wR8 B) ⊗≫
          ((((trivUbU β).hom ▷ C2 ≫ (λ_ C2).hom ≫ (ρ_ C2).inv) ▷
              (Ua ≫ B3 ≫ mu ≫ mb ≫ B1 ≫ aU ≫ C2 ≫ tt0)) ≫
            (C2 ≫ Uh) ◁ (Ua ◁ (B3 ◁ ((trivU₂b β).hom ▷ (mb ≫ B1 ≫ aU ≫ C2 ≫ tt0)))) ≫
            (C2 ≫ Uh) ◁ (Ua ◁ (B3 ◁ (Uq ◁ ((trivbU₂ β).hom ▷ (B1 ≫ aU ≫ C2 ≫ tt0))))) ≫
            (C2 ≫ Uh) ◁ (Ua ◁ (B3 ◁ (Uq ◁ (Uq ◁ (B1 ◁ (aU ◁ (C2 ◁ (trivUUb β).hom)))))))) ⊗≫
          𝟙 (wW₂ B) := by
        rw [fR9_core]
    _ = _ := by bicategory

/-- **Face R10 followed by the β-reference of `wR10` is the β-reference of `wR9`:** `R10 ; refR10 β = refR9 β`. The face acts
on the tail `a₂ ⊙ (U⊗(b⊗U))`; it is exchanged past the cells of the reference on the other letters (`whisker_exchange`) and
`fR10_core` turns it, with the tail trivialisation `trivUbU β ▷ a₂`, into `a₂ ◁ trivUUb β` up to unitors. -/
theorem fR10_trans_refR10 (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR10 ≪≫ refR10 β = refR9 β := by
  ext
  simp only [fR10, refR10, refR9, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 (wR9 B) ⊗≫
          ((C2 ≫ tt0 ≫ Ua ≫ B3 ≫ mu ≫ mb ≫ B1 ≫ aU) ◁ (assocNat (𝟙 I) (Lb B) (𝟙 I)).inv ≫
            (C2 ◁ ((trivUUb β).hom ▷ (Ua ≫ B3 ≫ mu ≫ mb ≫ B1 ≫ aU)) ≫
              C2 ◁ (Uh ◁ (Ua ◁ (B3 ◁ ((trivU₂b β).hom ▷ (mb ≫ B1 ≫ aU))))) ≫
              C2 ◁ (Uh ◁ (Ua ◁ (B3 ◁ (Uq ◁ ((trivbU₂ β).hom ▷ (B1 ≫ aU))))))) ▷ (hL ≫ C2) ≫
            (C2 ≫ Uh ≫ Ua ≫ B3 ≫ Uq ≫ Uq ≫ B1 ≫ aU) ◁ ((trivUbU β).hom ▷ C2)) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wR9 B) ⊗≫
          ((C2 ◁ ((trivUUb β).hom ▷ (Ua ≫ B3 ≫ mu ≫ mb ≫ B1 ≫ aU)) ≫
              C2 ◁ (Uh ◁ (Ua ◁ (B3 ◁ ((trivU₂b β).hom ▷ (mb ≫ B1 ≫ aU))))) ≫
              C2 ◁ (Uh ◁ (Ua ◁ (B3 ◁ (Uq ◁ ((trivbU₂ β).hom ▷ (B1 ≫ aU))))))) ▷ (C2 ≫ tt0) ≫
            (C2 ≫ Uh ≫ Ua ≫ B3 ≫ Uq ≫ Uq ≫ B1 ≫ aU) ◁
              ((assocNat (𝟙 I) (Lb B) (𝟙 I)).inv ≫ (trivUbU β).hom ▷ C2)) ⊗≫
          𝟙 (wW₂ B) := by
        rw [whisker_exchange_assoc, whiskerLeft_comp]
    _ = 𝟙 (wR9 B) ⊗≫
          ((C2 ◁ ((trivUUb β).hom ▷ (Ua ≫ B3 ≫ mu ≫ mb ≫ B1 ≫ aU)) ≫
              C2 ◁ (Uh ◁ (Ua ◁ (B3 ◁ ((trivU₂b β).hom ▷ (mb ≫ B1 ≫ aU))))) ≫
              C2 ◁ (Uh ◁ (Ua ◁ (B3 ◁ (Uq ◁ ((trivbU₂ β).hom ▷ (B1 ≫ aU))))))) ▷ (C2 ≫ tt0) ≫
            (C2 ≫ Uh ≫ Ua ≫ B3 ≫ Uq ≫ Uq ≫ B1 ≫ aU) ◁
              (C2 ◁ (trivUUb β).hom ≫ (ρ_ C2).hom ≫ (λ_ C2).inv)) ⊗≫
          𝟙 (wW₂ B) := by
        rw [fR10_core]
    _ = _ := by bicategory

/-! Face R11's cell on `a•₃ ⊙ (U₂⊗b)` and the middle cells of the two references on `R = (U⊗(b⊗U)) ⊙ (U⊗a) ⊙ a•₃ ⊙ (U₂⊗b) ⊙ (b⊗U₂)`
(local notation; `Z11 ; Z12 = Z11' ; Z12'` is the middle identity of `headTail_exchange`). -/
set_option quotPrecheck false in
local notation "F11" => (B3 ◁ (tensorIdLeft I I (Lb B)).inv ≫ (assocInvNat (𝟙 I) (𝟙 I) (Lb B)).inv)
set_option quotPrecheck false in
local notation "Z11" => tt0 ◁ (Ua ◁ ((α_ B3 mu mb).inv ≫ (F11 ▷ mb) ≫ (α_ UUb B3 mb).hom))
set_option quotPrecheck false in
local notation "Z12⟦" β "⟧" => ((trivUUb β).hom ▷ (Ua ≫ UUb ≫ B3 ≫ mb) ≫ Uh ◁ (Ua ◁ ((trivUUb' β).hom ▷ (B3 ≫ mb))) ≫
  Uh ◁ (Ua ◁ (U3 ◁ (B3 ◁ (trivbU₂ β).hom))))
set_option quotPrecheck false in
local notation "Z11'⟦" β "⟧" => ((trivUUb β).hom ▷ (Ua ≫ B3 ≫ mu ≫ mb) ≫ Uh ◁ (Ua ◁ (B3 ◁ ((trivU₂b β).hom ▷ mb))) ≫
  Uh ◁ (Ua ◁ (B3 ◁ (Uq ◁ (trivbU₂ β).hom))))
set_option quotPrecheck false in
local notation "Z12'" => Uh ◁ (Ua ◁ ((α_ B3 Uq Uq).inv ≫ (((ρ_ B3).hom ≫ (λ_ B3).inv) ▷ Uq) ≫ (α_ U3 B3 Uq).hom))
local notation "T11" => (B1 ≫ aU ≫ hL ≫ C2)
local notation "T11'" => (B1 ≫ aU ≫ Uh4 ≫ C2)
set_option quotPrecheck false in
local notation "TT11⟦" β "⟧" => B1 ◁ (aU ◁ ((trivUbU β).hom ▷ C2))

/-- **Face R11 followed by the β-reference of `wR11` is the β-reference of `wR10`:** `R11 ; refR11 β = refR10 β`. By
`fR11_core` in the slot `a•₃ ⊙ (U₂⊗b)` / `(U⊗(U⊗b)) ⊙ a•₃`, the letter `b⊗U₂` and the head trivialisation exchanged past it
(`whisker_exchange`), the tail `a•₁ ⊙ (a⊗U) ⊙ ((U⊗b)⊗U) ⊙ a₂` carried through by `headTail_exchange`, and coherence. -/
theorem fR11_trans_refR11 (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR11 ≪≫ refR11 β = refR10 β := by
  ext
  simp only [fR11, refR11, refR10, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  have hM : Z11 ≫ Z12⟦β⟧ = Z11'⟦β⟧ ≫ Z12' := by
    simp only [Category.assoc]
    rw [whisker_exchange_assoc]
    congr 1
    simp only [← whiskerLeft_comp]
    congr 1
    congr 1
    calc _ = (α_ B3 mu mb).inv ≫ ((F11 ≫ (trivUUb' β).hom ▷ B3) ▷ mb) ≫ (α_ U3 B3 mb).hom ≫
            U3 ◁ (B3 ◁ (trivbU₂ β).hom) := by
          bicategory
      _ = (α_ B3 mu mb).inv ≫ ((B3 ◁ (trivU₂b β).hom ≫ (ρ_ B3).hom ≫ (λ_ B3).inv) ▷ mb) ≫ (α_ U3 B3 mb).hom ≫
            U3 ◁ (B3 ◁ (trivbU₂ β).hom) := by
          rw [fR11_core]
      _ = B3 ◁ ((trivU₂b β).hom ▷ mb) ≫ (α_ B3 Uq mb).inv ≫
            (((ρ_ B3).hom ≫ (λ_ B3).inv) ▷ mb ≫ (U3 ≫ B3) ◁ (trivbU₂ β).hom ≫ (α_ U3 B3 Uq).hom) := by
          bicategory
      _ = B3 ◁ ((trivU₂b β).hom ▷ mb) ≫ (α_ B3 Uq mb).inv ≫
            ((B3 ≫ Uq) ◁ (trivbU₂ β).hom ≫ ((ρ_ B3).hom ≫ (λ_ B3).inv) ▷ Uq ≫ (α_ U3 B3 Uq).hom) := by
          rw [← whisker_exchange_assoc]
      _ = _ := by bicategory
  have key := Cattrace.Bicategory.headTail_exchange (𝟙 C2) _ _ _ _ TT11⟦β⟧ hM
  calc _ = 𝟙 (wR10 B) ⊗≫
          (C2 ◁ (Z11 ▷ T11) ≫ 𝟙 C2 ▷ ((tt0 ≫ Ua ≫ UUb ≫ B3 ≫ mb) ≫ T11) ≫ C2 ◁ (Z12⟦β⟧ ▷ T11) ≫
            C2 ◁ ((Uh ≫ Ua ≫ U3 ≫ B3 ≫ Uq) ◁ TT11⟦β⟧)) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wR10 B) ⊗≫
          (𝟙 C2 ▷ ((tt0 ≫ Ua ≫ B3 ≫ mu ≫ mb) ≫ T11) ≫ C2 ◁ (Z11'⟦β⟧ ▷ T11) ≫
            C2 ◁ ((Uh ≫ Ua ≫ B3 ≫ Uq ≫ Uq) ◁ TT11⟦β⟧) ≫ C2 ◁ (Z12' ▷ T11')) ⊗≫
          𝟙 (wW₂ B) := by
        rw [key]
    _ = _ := by bicategory

/-! Face R12's cell on `(b⊗U₂) ⊙ a•₁` and the middle cells of the two references on
`R = (U⊗(b⊗U)) ⊙ (U⊗a) ⊙ (U⊗(U⊗b)) ⊙ a•₃ ⊙ (b⊗U₂) ⊙ a•₁` (local notation). -/
set_option quotPrecheck false in
local notation "F12" => ((tensorIdRight (Lb B) I I).inv ▷ B1 ≫ (assocInvNat (Lb B) (𝟙 I) (𝟙 I)).hom)
set_option quotPrecheck false in
local notation "Z21" => tt0 ◁ (Ua ◁ (UUb ◁ (B3 ◁ F12)))
set_option quotPrecheck false in
local notation "Z22⟦" β "⟧" => ((trivUUb β).hom ▷ (Ua ≫ UUb ≫ B3 ≫ B1 ≫ bUU) ≫
  Uh ◁ (Ua ◁ ((trivUUb' β).hom ▷ (B3 ≫ B1 ≫ bUU))) ≫ Uh ◁ (Ua ◁ (U3 ◁ (B3 ◁ (B1 ◁ (trivbUU β).hom)))))
set_option quotPrecheck false in
local notation "Z21'⟦" β "⟧" => ((trivUUb β).hom ▷ (Ua ≫ UUb ≫ B3 ≫ mb ≫ B1) ≫
  Uh ◁ (Ua ◁ ((trivUUb' β).hom ▷ (B3 ≫ mb ≫ B1))) ≫ Uh ◁ (Ua ◁ (U3 ◁ (B3 ◁ ((trivbU₂ β).hom ▷ B1)))))
set_option quotPrecheck false in
local notation "Z22'" => Uh ◁ (Ua ◁ (U3 ◁ (B3 ◁ ((λ_ B1).hom ≫ (ρ_ B1).inv))))
local notation "T12" => (aU ≫ hL ≫ C2)
local notation "T12'" => (aU ≫ Uh4 ≫ C2)
set_option quotPrecheck false in
local notation "TT12⟦" β "⟧" => aU ◁ ((trivUbU β).hom ▷ C2)

/-- **Face R12 followed by the β-reference of `wR12` is the β-reference of `wR11`:** `R12 ; refR12 β = refR11 β`. By
`fR12_core` in the slot `(b⊗U₂) ⊙ a•₁` / `a•₁ ⊙ ((b⊗U)⊗U)`, the head trivialisations exchanged past it (`whisker_exchange`), the
tail `(a⊗U) ⊙ ((U⊗b)⊗U) ⊙ a₂` carried through by `headTail_exchange`, and coherence. -/
theorem fR12_trans_refR12 (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR12 ≪≫ refR12 β = refR11 β := by
  ext
  simp only [fR12, refR12, refR11, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  have hM : Z21 ≫ Z22⟦β⟧ = Z21'⟦β⟧ ≫ Z22' := by
    simp only [Category.assoc]
    rw [whisker_exchange_assoc]
    congr 1
    simp only [← whiskerLeft_comp]
    congr 1
    congr 1
    rw [whisker_exchange_assoc]
    congr 1
    simp only [← whiskerLeft_comp]
    rw [fR12_core]
  have key := Cattrace.Bicategory.headTail_exchange (𝟙 C2) _ _ _ _ TT12⟦β⟧ hM
  calc _ = 𝟙 (wR11 B) ⊗≫
          (C2 ◁ (Z21 ▷ T12) ≫ 𝟙 C2 ▷ ((tt0 ≫ Ua ≫ UUb ≫ B3 ≫ B1 ≫ bUU) ≫ T12) ≫ C2 ◁ (Z22⟦β⟧ ▷ T12) ≫
            C2 ◁ ((Uh ≫ Ua ≫ U3 ≫ B3 ≫ B1 ≫ U4) ◁ TT12⟦β⟧)) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wR11 B) ⊗≫
          (𝟙 C2 ▷ ((tt0 ≫ Ua ≫ UUb ≫ B3 ≫ mb ≫ B1) ≫ T12) ≫ C2 ◁ (Z21'⟦β⟧ ▷ T12) ≫
            C2 ◁ ((Uh ≫ Ua ≫ U3 ≫ B3 ≫ Uq ≫ B1) ◁ TT12⟦β⟧) ≫ C2 ◁ (Z22' ▷ T12')) ⊗≫
          𝟙 (wW₂ B) := by
        rw [key]
    _ = _ := by bicategory

/-! ### The classes -/

/-- **The class of the face R9 is zero** w.r.t. the β-references `tR₂ β : wR8 ≅ W₂ᵗ`, `refR9 β : wR9 ≅ W₂ᵗ`. -/
theorem relClass_fR9 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (tR₂ β) (refR9 β) fR9 = Iso.refl _ := by
  unfold relClass
  rw [← fR9_trans_refR9 β, Iso.symm_self_id, autClass_refl]

/-- **The class of the face R10 is zero** w.r.t. the β-references `refR9 β`, `refR10 β`. -/
theorem relClass_fR10 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (refR9 β) (refR10 β) fR10 = Iso.refl _ := by
  unfold relClass
  rw [← fR10_trans_refR10 β, Iso.symm_self_id, autClass_refl]

/-- **The class of the face R11 is zero** w.r.t. the β-references `refR10 β`, `refR11 β`. -/
theorem relClass_fR11 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (refR10 β) (refR11 β) fR11 = Iso.refl _ := by
  unfold relClass
  rw [← fR11_trans_refR11 β, Iso.symm_self_id, autClass_refl]

/-- **The class of the face R12 is zero** w.r.t. the β-references `refR11 β`, `refR12 β`. -/
theorem relClass_fR12 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (refR11 β) (refR12 β) fR12 = Iso.refl _ := by
  unfold relClass
  rw [← fR12_trans_refR12 β, Iso.symm_self_id, autClass_refl]

end Glue

end Cattrace.BraidedMonoidalBicategory.Shuffle22
