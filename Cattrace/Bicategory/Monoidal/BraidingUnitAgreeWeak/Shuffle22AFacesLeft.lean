import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ATrivMore

/-!
# The `a`-naturality faces of the left chain have class zero — region B3c, part 2b (faces R4, R5)

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). The faces R4 and R5 of Stay's axiom (5) at `I⁴` are
pseudonaturality cells of the associator at a braiding letter `b = b_{I,I}` and two identities, with the unit constraint
`tensorIdRight`/`tensorIdLeft` of `⊗`. Read between the β-references of `Shuffle22Refs` (the braiding letters trivialised in place
along `β : b ≅ U`), each is the unitor glue `l° ; r°⁻¹` of the associator letter (`assocNat_triv_fst`, `Shuffle22ATriv`), so the
face followed by the reference of its target word is the reference of its source word, and its relative class is `𝟙`
(`relClass_fR4`, `relClass_fR5`, as `relClass_fR6`). The second shape, `assocNat_triv_thd`, is in `Shuffle22ATrivMore`.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### The trivialisations of the composite braiding letters as the unit constraints of `⊗` -/

/-- `trivbU₂ β` unfolded: `⊗(β, 𝟙) ; ι_{I⊗I,I⊗I}`. -/
theorem trivbU₂_hom (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (trivbU₂ β).hom = (tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 (I ⊗ I))) ≫ ((tensorFun B).mapId (I ⊗ I, I ⊗ I)).hom :=
  rfl

/-- `trivbUU β = ⊗(⊗(β,𝟙) ; ι, 𝟙) ; ι` is `⊗(⊗(β,𝟙),𝟙) ; tensorIdLeft ; ι` (functoriality of `⊗` on 2-cells). -/
theorem trivbUU_hom (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    (trivbUU β).hom =
      (tensorFun B).map₂ ((tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 I)) ×ₘ 𝟙 (𝟙 I)) ≫ (tensorIdLeft (I ⊗ I) I (𝟙 I)).hom ≫
        ((tensorFun B).mapId ((I ⊗ I) ⊗ I, I)).hom := by
  simp only [trivbUU, trivbU, tensorIdLeft, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-! ### Face R4 -/

/-- **The cell of face R4 between its β-references** (`assocNat_triv_fst` at `β`):
`a_{(b,U,U)} ; (a₁ ◁ tensorIdRight) ; (a₁ ◁ trivbU₂ β) = (trivbUU β ▷ a₁) ; l° ; r°⁻¹`. -/
theorem fR4_core (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    ((assocNat (Lb B) (𝟙 I) (𝟙 I)).hom ≫ La₁ B ◁ (tensorIdRight (Lb B) I I).hom) ≫ La₁ B ◁ (trivbU₂ β).hom =
      (trivbUU β).hom ▷ La₁ B ≫ (λ_ (La₁ B)).hom ≫ (ρ_ (La₁ B)).inv := by
  rw [trivbUU_hom, trivbU₂_hom]
  exact assocNat_triv_fst β

/-- The letters of `wR3`, `wR4` (local notation). -/
local notation "hL" => ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)
local notation "A1" => (Lā B ⊗ₘ 𝟙 I)
local notation "A2" => La₁ B
local notation "bUU" => ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "mb" => (Lb B ⊗ₘ 𝟙 (I ⊗ I))
local notation "A3" => La₃ B
local notation "UUb" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B))
local notation "A4" => (𝟙 I ⊗ₘ Lā B)
local notation "tt0" => (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
local notation "M0" => (A3 ≫ UUb ≫ A4)
local notation "M1" => (A3 ≫ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≫ A4)
local notation "Uq" => 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))
local notation "U4" => 𝟙 (((I ⊗ I) ⊗ I) ⊗ I)

/-- **Face R4 followed by the β-reference of `wR4` is the β-reference of `wR3`:** `R4 ; refR4 β = refR3 β`. By `fR4_core` in the
slot of the letters `(b⊗U)⊗U`, `a₁` / `a₁`, `b⊗U₂`, with the head, tail and the untouched letter `U⊗(U⊗b)` carried through by
`headTail_exchange`, `whisker_exchange` and the coherence of `B`. -/
theorem fR4_trans_refR4 (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR4 ≪≫ refR4 β = refR3 β := by
  ext
  simp only [fR4, refR4, refR3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  have hX : (U4 ≫ A2) ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4)) ≫ ((λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M1 =
      ((λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M0 ≫ (A2 ≫ Uq) ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4)) :=
    whisker_exchange _ _
  have hM : (A1 ◁ ((α_ bUU A2 M0).inv ≫
        (((assocNat (Lb B) (𝟙 I) (𝟙 I)).hom ≫ A2 ◁ (tensorIdRight (Lb B) I I).hom) ▷ M0) ≫
        (α_ A2 mb M0).hom)) ≫
      (A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ M0)) ≫ A1 ◁ (A2 ◁ (Uq ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))))) =
      (A1 ◁ ((trivbUU β).hom ▷ (A2 ≫ M0)) ≫ A1 ◁ (U4 ◁ (A2 ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))))) ≫
        A1 ◁ ((α_ U4 A2 M1).inv ≫ ((λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M1 ≫ (α_ A2 Uq M1).hom) := by
    simp only [← whiskerLeft_comp]
    congr 1
    calc _ = (α_ bUU A2 M0).inv ≫
            ((((assocNat (Lb B) (𝟙 I) (𝟙 I)).hom ≫ A2 ◁ (tensorIdRight (Lb B) I I).hom) ≫
              A2 ◁ (trivbU₂ β).hom) ▷ M0) ≫
            (α_ A2 Uq M0).hom ≫ A2 ◁ (Uq ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))) := by
          bicategory
      _ = (α_ bUU A2 M0).inv ≫ (((trivbUU β).hom ▷ A2 ≫ (λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M0) ≫
            (α_ A2 Uq M0).hom ≫ A2 ◁ (Uq ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))) := by
          rw [fR4_core]
      _ = (α_ bUU A2 M0).inv ≫ (((trivbUU β).hom ▷ A2) ▷ M0) ≫
            (((λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M0 ≫ (A2 ≫ Uq) ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))) ≫
            (α_ A2 Uq M1).hom := by
          bicategory
      _ = (α_ bUU A2 M0).inv ≫ (((trivbUU β).hom ▷ A2) ▷ M0) ≫
            ((U4 ≫ A2) ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4)) ≫ ((λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M1) ≫
            (α_ A2 Uq M1).hom := by
          rw [← hX]
      _ = _ := by bicategory
  have key := Cattrace.Bicategory.headTail_exchange (trivUbU β).hom _ _ _ _ (trivUUb β).hom hM
  calc _ = 𝟙 (wR3 B) ⊗≫
          (hL ◁ ((A1 ◁ ((α_ bUU A2 M0).inv ≫
              (((assocNat (Lb B) (𝟙 I) (𝟙 I)).hom ≫ A2 ◁ (tensorIdRight (Lb B) I I).hom) ▷ M0) ≫
              (α_ A2 mb M0).hom)) ▷ tt0) ≫
            (trivUbU β).hom ▷ ((A1 ≫ A2 ≫ mb ≫ M0) ≫ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ M0)) ≫ A1 ◁ (A2 ◁ (Uq ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))))) ▷ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ ((A1 ≫ A2 ≫ Uq ≫ M1) ◁ (trivUUb β).hom)) ⊗≫
          𝟙 (wW₁ B) := by
        bicategory
    _ = 𝟙 (wR3 B) ⊗≫
          ((trivUbU β).hom ▷ ((A1 ≫ bUU ≫ A2 ≫ M0) ≫ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ ((trivbUU β).hom ▷ (A2 ≫ M0)) ≫ A1 ◁ (U4 ◁ (A2 ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))))) ▷ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ ((A1 ≫ U4 ≫ A2 ≫ M1) ◁ (trivUUb β).hom) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ ((α_ U4 A2 M1).inv ≫ ((λ_ A2).hom ≫ (ρ_ A2).inv) ▷ M1 ≫ (α_ A2 Uq M1).hom)) ▷
                𝟙 (I ⊗ ((I ⊗ I) ⊗ I)))) ⊗≫
          𝟙 (wW₁ B) := by
        rw [key]
    _ = _ := by bicategory

/-- **The class of the face R4 is zero** with respect to the β-references `refR3 β : wR3 ≅ W₁ᵗ`, `refR4 β : wR4 ≅ W₁ᵗ`:
`relClass ε₁ (refR3 β) (refR4 β) R4 = 𝟙`. -/
theorem relClass_fR4 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (refR3 β) (refR4 β) fR4 = Iso.refl _ := by
  unfold relClass
  rw [← fR4_trans_refR4 β, Iso.symm_self_id, autClass_refl]

/-! ### Face R5 -/

/-- The two further letters of `wR5` (local notation). -/
local notation "mu" => (𝟙 (I ⊗ I) ⊗ₘ Lb B)
local notation "U3" => 𝟙 (I ⊗ (I ⊗ (I ⊗ I)))

/-- **The cell of face R5 between its β-references** (`assocNat_triv_thd` at `β`):
`(a_{(U,U,b)}⁻¹ ; (tensorIdLeft ▷ a₃)) ; (trivU₂b β ▷ a₃) = (a₃ ◁ trivUUb' β) ; r° ; l°⁻¹`. -/
theorem fR5_core (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    ((assocNat (𝟙 I) (𝟙 I) (Lb B)).inv ≫ (tensorIdLeft I I (Lb B)).hom ▷ La₃ B) ≫ (trivU₂b β).hom ▷ La₃ B =
      La₃ B ◁ (trivUUb' β).hom ≫ (ρ_ (La₃ B)).hom ≫ (λ_ (La₃ B)).inv :=
  assocNat_triv_thd β

/-- **Face R5 followed by the β-reference of `wR5` is the β-reference of `wR4`:** `R5 ; refR5 β = refR4 β`. By `fR5_core` in the
slot of the letters `a₃`, `U⊗(U⊗b)` / `U₂⊗b`, `a₃`, with the letter `b⊗U₂` exchanged past it (`whisker_exchange`), the head and
tail carried through by `headTail_exchange`, and the coherence of `B`. -/
theorem fR5_trans_refR5 (β : Lb B ≅ 𝟙 (I ⊗ I)) : fR5 ≪≫ refR5 β = refR4 β := by
  ext
  simp only [fR5, refR5, refR4, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  have hM : (A1 ◁ (A2 ◁ (mb ◁ ((α_ A3 UUb A4).inv ≫
        (((assocNat (𝟙 I) (𝟙 I) (Lb B)).inv ≫ (tensorIdLeft I I (Lb B)).hom ▷ A3) ▷ A4) ≫
        (α_ mu A3 A4).hom)))) ≫
      (A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ (mu ≫ A3 ≫ A4))) ≫ A1 ◁ (A2 ◁ (Uq ◁ ((trivU₂b β).hom ▷ (A3 ≫ A4))))) =
      (A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ (A3 ≫ UUb ≫ A4))) ≫ A1 ◁ (A2 ◁ (Uq ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))))) ≫
        A1 ◁ (A2 ◁ (Uq ◁ ((α_ A3 U3 A4).inv ≫ ((ρ_ A3).hom ≫ (λ_ A3).inv) ▷ A4 ≫ (α_ Uq A3 A4).hom))) := by
    simp only [← whiskerLeft_comp]
    congr 1
    congr 1
    calc _ = (trivbU₂ β).hom ▷ (A3 ≫ UUb ≫ A4) ≫
            Uq ◁ ((α_ A3 UUb A4).inv ≫
              (((assocNat (𝟙 I) (𝟙 I) (Lb B)).inv ≫ (tensorIdLeft I I (Lb B)).hom ▷ A3) ▷ A4) ≫
              (α_ mu A3 A4).hom) ≫
            Uq ◁ ((trivU₂b β).hom ▷ (A3 ≫ A4)) := by
          rw [whisker_exchange_assoc]
      _ = (trivbU₂ β).hom ▷ (A3 ≫ UUb ≫ A4) ≫
            Uq ◁ ((α_ A3 UUb A4).inv ≫
              ((((assocNat (𝟙 I) (𝟙 I) (Lb B)).inv ≫ (tensorIdLeft I I (Lb B)).hom ▷ A3) ≫
                (trivU₂b β).hom ▷ A3) ▷ A4) ≫
              (α_ Uq A3 A4).hom) := by
          bicategory
      _ = (trivbU₂ β).hom ▷ (A3 ≫ UUb ≫ A4) ≫
            Uq ◁ ((α_ A3 UUb A4).inv ≫
              ((A3 ◁ (trivUUb' β).hom ≫ (ρ_ A3).hom ≫ (λ_ A3).inv) ▷ A4) ≫
              (α_ Uq A3 A4).hom) := by
          rw [fR5_core]
      _ = _ := by bicategory
  have key := Cattrace.Bicategory.headTail_exchange (trivUbU β).hom _ _ _ _ (trivUUb β).hom hM
  calc _ = 𝟙 (wR4 B) ⊗≫
          (hL ◁ ((A1 ◁ (A2 ◁ (mb ◁ ((α_ A3 UUb A4).inv ≫
              (((assocNat (𝟙 I) (𝟙 I) (Lb B)).inv ≫ (tensorIdLeft I I (Lb B)).hom ▷ A3) ▷ A4) ≫
              (α_ mu A3 A4).hom)))) ▷ tt0) ≫
            (trivUbU β).hom ▷ ((A1 ≫ A2 ≫ mb ≫ mu ≫ A3 ≫ A4) ≫ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ (mu ≫ A3 ≫ A4))) ≫
                A1 ◁ (A2 ◁ (Uq ◁ ((trivU₂b β).hom ▷ (A3 ≫ A4))))) ▷ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ ((A1 ≫ A2 ≫ Uq ≫ Uq ≫ A3 ≫ A4) ◁ (trivUUb β).hom)) ⊗≫
          𝟙 (wW₁ B) := by
        bicategory
    _ = 𝟙 (wR4 B) ⊗≫
          ((trivUbU β).hom ▷ ((A1 ≫ A2 ≫ mb ≫ A3 ≫ UUb ≫ A4) ≫ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ (A2 ◁ ((trivbU₂ β).hom ▷ (A3 ≫ UUb ≫ A4))) ≫
                A1 ◁ (A2 ◁ (Uq ◁ (A3 ◁ ((trivUUb' β).hom ▷ A4))))) ▷ tt0) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁ ((A1 ≫ A2 ≫ Uq ≫ A3 ≫ U3 ≫ A4) ◁ (trivUUb β).hom) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((A1 ◁ (A2 ◁ (Uq ◁ ((α_ A3 U3 A4).inv ≫ ((ρ_ A3).hom ≫ (λ_ A3).inv) ▷ A4 ≫
                (α_ Uq A3 A4).hom)))) ▷ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)))) ⊗≫
          𝟙 (wW₁ B) := by
        rw [key]
    _ = _ := by bicategory

/-- **The class of the face R5 is zero** with respect to the β-references `refR4 β : wR4 ≅ W₁ᵗ`, `refR5 β : wR5 ≅ W₁ᵗ`:
`relClass ε₁ (refR4 β) (refR5 β) R5 = 𝟙`. -/
theorem relClass_fR5 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (refR4 β) (refR5 β) fR5 = Iso.refl _ := by
  unfold relClass
  rw [← fR5_trans_refR5 β, Iso.symm_self_id, autClass_refl]

end Cattrace.BraidedMonoidalBicategory.Shuffle22
