import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22JunctionQ
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22JunctionsR

/-!
# The unit letters `n̂_{R,src}`, `n̂_{S,src}` decomposed into stock loops — region B3c, evaluation of (H)'s right side, part 4

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (the lead's split of 2026-11-18 00:50Z). The letters `nRSrc b₂'ā bb σ₁L` and
`nSSrc b₂a bb σ₂L` (`Shuffle22Identify`) are the classes of the hexagon source words' naturality cells `hexRSrcNat (L_I,U,U)`,
`hexSSrcNat (U,U,L_I)` at the stock. Each is a `compNat` of three letter-naturality cells; splitting the class along them
(`relClass_trans`; the structural glue has class 0 by `relClass_glue` / `relClass_self_src`; the first letter is read by `relClass_head` after
commuting the collapse of the tail past the head's reference, `collapse_comm`; the rest by `relClass_tail`) gives:

* **`nRSrc_eq : n̂_{R,src} = â_{(L_I,U,U)} + tr_{a₁}(b̂_{(L_I,U⊗U)})`** with the two NEW stock loops
  `aHatLUU σ₁L` (the class of `assocNat (lunit I) (𝟙 I) (𝟙 I)` between BU's `σ₁L` and the route `refLUUa = a₁ ◁ τ` with
  `τ = τLUU : L_I ⊗ (U⊗U) ≅ a₃ ⊙ (U⊗(U⊗L_I))` by `tensorIdRight`, the 2-unitor `λ_{I,I⊗I}`, `κ₅⁻¹`) and
  `bHatLU₂ b₂'ā bb` (the class of `braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I) ▷ a` at `b₂'ā` (source, through `τ`) and `bb` (target, through
  `assocNat (U,U,L_I)`), base `a₃ ⊙ (U⊗(U⊗L_I))`); the third letter `assocNat (U,U,L_I)` has class 0 (it is the target reference's own cell);
* **`nSSrc_eq : n̂_{S,src} = â•_{(U,U,L_I)} + tr_{a•₃}(b̂_{(U⊗U,L_I)})`** for any context iso `σ₂L`, with `aHatInvUUL σ₂L` (the class of
  `assocInvNat (𝟙 I) (𝟙 I) (lunit I)` between `σ₂L` and `refU2La = a•₃ ◁ τ'`, `τ' = τU2L` BU's route `tensorIdLeft ; unitTensorLunitMate ;
  (refLU⊗U)⁻¹`) and `bHatU₂L b₂a bb` (the mirror letter, base `a•₁ ⊙ ((L_I⊗U)⊗U)`); at BU's `σ₂L`, which IS `assocInvNat (U,U,L_I) ≪≫ refU2La`
  (`σ₂L_eq`, by `rfl`), the first loop vanishes: **`aHatInvUUL_σ₂L`**, **`nSSrc_at : n̂_{S,src} = tr_{a•₃}(b̂_{(U⊗U,L_I)})`**;
* **`H_W_at_junctions β`**: `H_W_at` with the four junction classes removed (`jR3_at`, `jR12_at`, `jP_at`, `jQ_at`):
  `r̂ − trA ŝ = tr4R(n̂_{R,tgt} − n̂_{R,src}) − tr4Y₂(n̂_{S,tgt} − n̂_{S,src})` at the pinned data — the line (M) cites.

The asymmetry between the two decompositions is BU's: `σ₁L` routes through `refLU⊗U ; μ_{I⊗I,I} ; tensorIdLeft ; assocNat (U,U,L_I)` and
does not pass through the word `a₁ ⊙ (L_I⊗(U⊗U))`, so `â_{(L_I,U,U)}` is a genuine loop of unit 2-cells, while `σ₂L` starts with the
naturality cell itself. The target pair `n̂_{R,tgt}`, `n̂_{S,tgt}` follows in the next module.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22` (the generic lemma in `Cattrace.Bicategory`).
Parent-clean (imports Shuffle22JunctionQ, Shuffle22JunctionsR; NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- **A collapse of the tail commutes with a reference of the head:** `X ◁ c ; ρ_ ; ρX = ρX ▷ Q ; V ◁ c ; ρ_` for `c : Q ≅ 𝟙`,
`ρX : X ≅ V` (whisker exchange and the naturality of `ρ_`). -/
theorem collapse_comm {P Y : C} {X V : P ⟶ Y} (ρX : X ≅ V) {Q : Y ⟶ Y} (c : Q ≅ 𝟙 Y) :
    whiskerLeftIso X c ≪≫ ρ_ X ≪≫ ρX = whiskerRightIso ρX Q ≪≫ whiskerLeftIso V c ≪≫ ρ_ V := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

end Cattrace.Bicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))
local notation "L2" => (lunit I ⊗ₘ (𝟙 I ⊗ₘ 𝟙 I))
local notation "U2L" => ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ lunit I)

/-! ### The context iso `τ`, the base `a₃ ⊙ (U⊗(U⊗L_I))`, the collapse `b₂' ⊙ a ≅ 𝟙` -/

/-- **`τ : L_I ⊗ (U⊗U) ≅ a₃ ⊙ (U⊗(U⊗L_I))`**: `tensorIdRight`, the 2-unitor `λ_{I,I⊗I}` (`leftTwoUnitor I (I ⊗ I)`), then BU's `κ₅⁻¹`. -/
def τLUU : L2 ≅ La₃ B ≫ UUL :=
  tensorIdRight (lunit I) I I ≪≫ leftTwoUnitor I (I ⊗ I) ≪≫ whiskerLeftIso (La₃ B) κ₅.symm

/-- The reference of `a₁ ⊙ (L_I ⊗ (U⊗U))`, the target word of `assocNat (L_I,U,U)`: `a₁ ◁ τ`, then the associator to
`V = (a₁ ⊙ a₃) ⊙ (U⊗(U⊗L_I))`. -/
def refLUUa : La₁ B ≫ L2 ≅ (La₁ B ≫ La₃ B) ≫ UUL :=
  whiskerLeftIso (La₁ B) τLUU ≪≫ (α_ (La₁ B) (La₃ B) UUL).symm

/-- Counit of the base `a₃ ⊙ (U⊗(U⊗L_I))` of `b̂_{(L_I,U⊗U)}`. -/
def εA₃UUL : (La₃ B ≫ UUL) ≫ ((𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunitInv I)) ≫ Lā₃ B) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  compCounit (assocUnit I I (I ⊗ I)).symm εUUL
/-- Its unit. -/
def ηA₃UUL : 𝟙 (I ⊗ (I ⊗ I)) ≅ ((𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunitInv I)) ≫ Lā₃ B) ≫ (La₃ B ≫ UUL) :=
  compUnit (assocCounit I I (I ⊗ I)).symm ηUUL

/-- The collapse `b₂' ⊙ a ≅ 𝟙` through `b₂'ā` and the counit of `a` (the inner cell of `refRSrc b₂'ā`). -/
def cRS (b₂'ā : Lb₂' B ≅ Lā B) : Lb₂' B ≫ La B ≅ 𝟙 (I ⊗ (I ⊗ I)) := whiskerRightIso b₂'ā (La B) ≪≫ assocCounit I I I

/-! ### The two new stock loops of `n̂_{R,src}` -/

/-- **`â_{(L_I,U,U)}`: the class of `assocNat (lunit I) (𝟙 I) (𝟙 I) : ((L_I⊗U)⊗U) ⊙ a ≅ a₁ ⊙ (L_I⊗(U⊗U))`** between BU's `σ₁L` (route
`refLU⊗U ; μ_{I⊗I,I} ; tensorIdLeft ; assocNat (U,U,L_I)`) and `refLUUa` (route `a₁ ◁ τ`), in `Aut(𝟙 (((I⊗I)⊗I)⊗I))`. -/
def aHatLUU (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  relClass (compCounit εV₁ εUUL) σ₁L refLUUa (assocNat (lunit I) (𝟙 I) (𝟙 I))

/-- Source reference of `b̂_{(L_I,U⊗U)}`: `((L_I⊗(U⊗U)) ⊙ b₂') ⊙ a ≅ L_I⊗(U⊗U) ≅ a₃ ⊙ (U⊗(U⊗L_I))` (reassociate, collapse `b₂' ⊙ a`, `τ`). -/
def ρbS (b₂'ā : Lb₂' B ≅ Lā B) : (L2 ≫ Lb₂' B) ≫ La B ≅ La₃ B ≫ UUL :=
  α_ L2 (Lb₂' B) (La B) ≪≫ whiskerLeftIso L2 (cRS b₂'ā) ≪≫ ρ_ L2 ≪≫ τLUU

/-- Target reference of `b̂_{(L_I,U⊗U)}`: `(b₂₂ ⊙ ((U⊗U)⊗L_I)) ⊙ a ≅ ((U⊗U)⊗L_I) ⊙ a ≅ a₃ ⊙ (U⊗(U⊗L_I))` (`bb`, then `assocNat (U,U,L_I)`). -/
def ρbT (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : (Lb₂₂ B ≫ U2L) ≫ La B ≅ La₃ B ≫ UUL :=
  whiskerRightIso (whiskerRightIso bb U2L ≪≫ λ_ U2L) (La B) ≪≫ assocNat (𝟙 I) (𝟙 I) (lunit I)

/-- **`b̂_{(L_I,U⊗U)}`: the class of `braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I) ▷ a : ((L_I⊗(U⊗U)) ⊙ b₂') ⊙ a ≅ (b₂₂ ⊙ ((U⊗U)⊗L_I)) ⊙ a`** at `b₂'ā`
(source) and `bb` (target), base `a₃ ⊙ (U⊗(U⊗L_I))`, in `Aut(𝟙 ((I⊗I)⊗(I⊗I)))`. -/
def bHatLU₂ (b₂'ā : Lb₂' B ≅ Lā B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  relClass εA₃UUL (ρbS b₂'ā) (ρbT bb) (whiskerRightIso (braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I)) (La B))

/-! ### `n̂_{R,src}` decomposed -/

/-- **`n̂_{R,src} = â_{(L_I,U,U)} + tr_{a₁}(b̂_{(L_I,U⊗U)})`**: the three letters of `hexRSrcNat (L_I,U,U)` — `assocNat (L_I,U,U)` is `â`,
`braidNat (L_I,U⊗U)` under `a₁` is `b̂` transported along `a₁`, and `assocNat (U,U,L_I)` has class 0 (the same cell sits in BU's `σ₁L`
and in the target reference). -/
theorem nRSrc_eq (b₂'ā : Lb₂' B ≅ Lā B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) :
    nRSrc b₂'ā bb σ₁L = aHatLUU σ₁L + autTransport (assocUnit (I ⊗ I) I I).symm (bHatLU₂ b₂'ā bb) := by
  -- the reshaped references
  have e₁ : (α_ LUU (La B) (Lb₂' B ≫ La B)).symm.symm ≪≫ (whiskerLeftIso LUU (refRSrc b₂'ā) ≪≫ σ₁L) =
      whiskerRightIso σ₁L (Lb₂' B ≫ La B) ≪≫ (whiskerLeftIso ((La₁ B ≫ La₃ B) ≫ UUL) (cRS b₂'ā) ≪≫ ρ_ _) := by
    rw [← collapse_comm]
    ext
    simp only [refRSrc, cRS, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have e₂ : whiskerLeftIso (La₁ B ≫ L2) (cRS b₂'ā) ≪≫ ρ_ (La₁ B ≫ L2) ≪≫ refLUUa =
      whiskerRightIso refLUUa (Lb₂' B ≫ La B) ≪≫ (whiskerLeftIso ((La₁ B ≫ La₃ B) ≫ UUL) (cRS b₂'ā) ≪≫ ρ_ _) :=
    collapse_comm refLUUa (cRS b₂'ā)
  have e₃ : (α_ (La₁ B) L2 (Lb₂' B ≫ La B)).symm ≪≫ (whiskerLeftIso (La₁ B ≫ L2) (cRS b₂'ā) ≪≫ ρ_ (La₁ B ≫ L2) ≪≫ refLUUa) =
      whiskerLeftIso (La₁ B) (whiskerLeftIso L2 (cRS b₂'ā) ≪≫ ρ_ L2 ≪≫ τLUU) ≪≫ (α_ (La₁ B) (La₃ B) UUL).symm := by
    ext
    simp only [refLUUa, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory
  have e₄ : (α_ (La₁ B) (Lb₂₂ B ≫ La₃ B) UUL).symm ≪≫ whiskerRightIso (refR₂Src bb) UUL =
      whiskerLeftIso (La₁ B) (whiskerRightIso (whiskerRightIso bb (La₃ B) ≪≫ λ_ (La₃ B)) UUL) ≪≫
        (α_ (La₁ B) (La₃ B) UUL).symm := by
    ext
    simp only [refR₂Src, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have eS : ρbS b₂'ā = (α_ L2 (Lb₂' B) (La B)).symm.symm ≪≫ (whiskerLeftIso L2 (cRS b₂'ā) ≪≫ ρ_ L2 ≪≫ τLUU) := by
    ext
    simp only [ρbS, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  have e₅ : (α_ (Lb₂₂ B) U2L (La B)).symm ≪≫ ρbT bb =
      whiskerLeftIso (Lb₂₂ B) (assocNat (𝟙 I) (𝟙 I) (lunit I)) ≪≫
        ((α_ (Lb₂₂ B) (La₃ B) UUL).symm ≪≫ whiskerRightIso (whiskerRightIso bb (La₃ B) ≪≫ λ_ (La₃ B)) UUL) := by
    ext
    simp only [ρbT, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = bb.hom ▷ (U2L ≫ La B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ≫
            (λ_ (La₃ B ≫ UUL)).hom := by
          bicategory
      _ = Lb₂₂ B ◁ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ≫ bb.hom ▷ (La₃ B ≫ UUL) ≫ (λ_ (La₃ B ≫ UUL)).hom := by
          rw [← whisker_exchange_assoc]
      _ = _ := by bicategory
  -- the A-term: `assocNat (L_I,U,U)` at the head, the collapse of `b₂' ⊙ a` shared
  have hA : relClass (compCounit εV₁ εUUL)
      ((α_ LUU (La B) (Lb₂' B ≫ La B)).symm.symm ≪≫ (whiskerLeftIso LUU (refRSrc b₂'ā) ≪≫ σ₁L))
      (whiskerLeftIso (La₁ B ≫ L2) (cRS b₂'ā) ≪≫ ρ_ (La₁ B ≫ L2) ≪≫ refLUUa)
      (whiskerRightIso (assocNat (lunit I) (𝟙 I) (𝟙 I)) (Lb₂' B ≫ La B)) = aHatLUU σ₁L := by
    rw [e₁, e₂, relClass_head (compCounit εV₁ εUUL) (compUnit ηV₁ ηUUL) (ρ_ (Lb₂' B ≫ La B) ≪≫ cRS b₂'ā)
      (λ_ (Lb₂' B ≫ La B) ≪≫ cRS b₂'ā).symm (compCounit εV₁ εUUL) (whiskerLeftIso _ (cRS b₂'ā) ≪≫ ρ_ _) σ₁L refLUUa
      (assocNat (lunit I) (𝟙 I) (𝟙 I))]
    rfl
  -- the B-term: the rest under `a₁`, transported along `a₁`; inside, `braidNat` is `b̂` and `assocNat (U,U,L_I)` has class 0
  have hB : relClass (compCounit εV₁ εUUL)
      ((α_ (La₁ B) L2 (Lb₂' B ≫ La B)).symm ≪≫
        (whiskerLeftIso (La₁ B ≫ L2) (cRS b₂'ā) ≪≫ ρ_ (La₁ B ≫ L2) ≪≫ refLUUa))
      ((α_ (La₁ B) (Lb₂₂ B ≫ La₃ B) UUL).symm ≪≫ whiskerRightIso (refR₂Src bb) UUL)
      (whiskerLeftIso (La₁ B) ((α_ L2 (Lb₂' B) (La B)).symm ≪≫ whiskerRightIso (braidNat (lunit I) (𝟙 I ⊗ₘ 𝟙 I)) (La B) ≪≫
        α_ (Lb₂₂ B) U2L (La B) ≪≫ whiskerLeftIso (Lb₂₂ B) (assocNat (𝟙 I) (𝟙 I) (lunit I)) ≪≫
        (α_ (Lb₂₂ B) (La₃ B) UUL).symm)) =
      autTransport (assocUnit (I ⊗ I) I I).symm (bHatLU₂ b₂'ā bb) := by
    have t₁ : relClass εA₃UUL (whiskerLeftIso L2 (cRS b₂'ā) ≪≫ ρ_ L2 ≪≫ τLUU) (ρbS b₂'ā)
        (α_ L2 (Lb₂' B) (La B)).symm = Iso.refl _ := by
      rw [eS]; exact relClass_glue _ _ _
    rw [e₃, e₄, relClass_tail (assocUnit (I ⊗ I) I I).symm (assocCounit (I ⊗ I) I I).symm εA₃UUL ηA₃UUL
      (compCounit εV₁ εUUL) (α_ (La₁ B) (La₃ B) UUL).symm (whiskerLeftIso L2 (cRS b₂'ā) ≪≫ ρ_ L2 ≪≫ τLUU)
      (whiskerRightIso (whiskerRightIso bb (La₃ B) ≪≫ λ_ (La₃ B)) UUL) _,
      relClass_trans _ _ (ρbS b₂'ā) _ _ _, t₁,
      relClass_trans _ _ (ρbT bb) _ _ _,
      relClass_trans _ _ ((α_ (Lb₂₂ B) U2L (La B)).symm ≪≫ ρbT bb) _ _ _, relClass_glue,
      relClass_trans _ _ ((α_ (Lb₂₂ B) (La₃ B) UUL).symm ≪≫
        whiskerRightIso (whiskerRightIso bb (La₃ B) ≪≫ λ_ (La₃ B)) UUL) _ _ _,
      relClass_self_src, e₅, relClass_self_src]
    unfold bHatLU₂
    simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero]
  -- the decomposition of `hexRSrcNat`: glue, A, glue, B, glue
  unfold nRSrc hexRSrcNat compNat
  rw [relClass_trans _ _ ((α_ LUU (La B) (Lb₂' B ≫ La B)).symm.symm ≪≫ (whiskerLeftIso LUU (refRSrc b₂'ā) ≪≫ σ₁L)) _ _ _,
    relClass_glue,
    relClass_trans _ _ (whiskerLeftIso (La₁ B ≫ L2) (cRS b₂'ā) ≪≫ ρ_ (La₁ B ≫ L2) ≪≫ refLUUa) _ _ _,
    relClass_trans _ _ ((α_ (La₁ B) L2 (Lb₂' B ≫ La B)).symm ≪≫
      (whiskerLeftIso (La₁ B ≫ L2) (cRS b₂'ā) ≪≫ ρ_ (La₁ B ≫ L2) ≪≫ refLUUa)) _ _ _,
    relClass_glue,
    relClass_trans _ _ ((α_ (La₁ B) (Lb₂₂ B ≫ La₃ B) UUL).symm ≪≫ whiskerRightIso (refR₂Src bb) UUL) _ _ _,
    relClass_self_src, hA, hB]
  simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero]

/-! ### The mirror: `n̂_{S,src}` -/

/-- **`τ' : (U⊗U) ⊗ L_I ≅ a•₁ ⊙ ((L_I⊗U)⊗U)`**, BU's route inside `σ₂L`: `tensorIdLeft`, the mate form `unitTensorLunitMate` of `μ_{I⊗I,I}`, then
`(refLU ⊗ U)⁻¹`. -/
def τU2L : U2L ≅ Lā₁ B ≫ LUU :=
  tensorIdLeft I I (lunit I) ≪≫ unitTensorLunitMate ≪≫ whiskerLeftIso (Lā₁ B) (tensorRightIso₁₁ refLU I).symm

/-- The reference of `a•₃ ⊙ ((U⊗U)⊗L_I)`, the target word of `assocInvNat (U,U,L_I)`: `a•₃ ◁ τ'`, then the associator to
`V = (a•₃ ⊙ a•₁) ⊙ ((L_I⊗U)⊗U)`; BU's `σ₂L` is `assocInvNat (U,U,L_I) ≪≫ refU2La` (`σ₂L_eq`). -/
def refU2La : Lā₃ B ≫ U2L ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU :=
  whiskerLeftIso (Lā₃ B) τU2L ≪≫ (α_ (Lā₃ B) (Lā₁ B) LUU).symm

/-- BU's `σ₂L` is the naturality of `a•` at `(U,U,L_I)` followed by `refU2La`. -/
theorem σ₂L_eq : (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) = assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫ refU2La := rfl

/-- Counit of the base `a•₁ ⊙ ((L_I⊗U)⊗U)` of `b̂_{(U⊗U,L_I)}`. -/
def εĀ₁LUU : (Lā₁ B ≫ LUU) ≫ (((lunitInv I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ La₁ B) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  compCounit (assocCounit (I ⊗ I) I I) εLUU
/-- Its unit. -/
def ηĀ₁LUU : 𝟙 ((I ⊗ I) ⊗ I) ≅ (((lunitInv I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ La₁ B) ≫ (Lā₁ B ≫ LUU) :=
  compUnit (assocUnit (I ⊗ I) I I) ηLUU

/-- The collapse `b₂ ⊙ a• ≅ 𝟙` through `b₂a` and the unit of `a` (the inner cell of `refSSrc b₂a`). -/
def cSS (b₂a : Lb₂ B ≅ La B) : Lb₂ B ≫ Lā B ≅ 𝟙 ((I ⊗ I) ⊗ I) := whiskerRightIso b₂a (Lā B) ≪≫ (assocUnit I I I).symm

/-- **`â•_{(U,U,L_I)}`: the class of `assocInvNat (𝟙 I) (𝟙 I) (lunit I) : (U⊗(U⊗L_I)) ⊙ a• ≅ a•₃ ⊙ ((U⊗U)⊗L_I)`** between the context iso
`σ₂L` and `refU2La`; zero at BU's `σ₂L` (`aHatInvUUL_σ₂L`). -/
def aHatInvUUL (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  relClass (compCounit εV₂ εLUU) σ₂L refU2La (assocInvNat (𝟙 I) (𝟙 I) (lunit I))

/-- At BU's `σ₂L` the letter `â•_{(U,U,L_I)}` is zero: `σ₂L` IS the naturality cell followed by the reference. -/
theorem aHatInvUUL_σ₂L : aHatInvUUL (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) = 0 := by
  unfold aHatInvUUL
  rw [σ₂L_eq, relClass_self_src, AutId.refl_eq_zero]

/-- Source reference of `b̂_{(U⊗U,L_I)}`: `(((U⊗U)⊗L_I) ⊙ b₂) ⊙ a• ≅ (U⊗U)⊗L_I ≅ a•₁ ⊙ ((L_I⊗U)⊗U)` (reassociate, collapse `b₂ ⊙ a•`, `τ'`). -/
def ρcS (b₂a : Lb₂ B ≅ La B) : (U2L ≫ Lb₂ B) ≫ Lā B ≅ Lā₁ B ≫ LUU :=
  α_ U2L (Lb₂ B) (Lā B) ≪≫ whiskerLeftIso U2L (cSS b₂a) ≪≫ ρ_ U2L ≪≫ τU2L

/-- Target reference of `b̂_{(U⊗U,L_I)}`: `(b₂₂ ⊙ (L_I⊗(U⊗U))) ⊙ a• ≅ (L_I⊗(U⊗U)) ⊙ a• ≅ a•₁ ⊙ ((L_I⊗U)⊗U)` (`bb`, then `assocInvNat (L_I,U,U)`). -/
def ρcT (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : (Lb₂₂ B ≫ L2) ≫ Lā B ≅ Lā₁ B ≫ LUU :=
  whiskerRightIso (whiskerRightIso bb L2 ≪≫ λ_ L2) (Lā B) ≪≫ assocInvNat (lunit I) (𝟙 I) (𝟙 I)

/-- **`b̂_{(U⊗U,L_I)}`: the class of `braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I) ▷ a• : (((U⊗U)⊗L_I) ⊙ b₂) ⊙ a• ≅ (b₂₂ ⊙ (L_I⊗(U⊗U))) ⊙ a•`** at `b₂a`
(source) and `bb` (target), base `a•₁ ⊙ ((L_I⊗U)⊗U)`, in `Aut(𝟙 ((I⊗I)⊗(I⊗I)))`. -/
def bHatU₂L (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  relClass εĀ₁LUU (ρcS b₂a) (ρcT bb) (whiskerRightIso (braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I)) (Lā B))

/-- **`n̂_{S,src} = â•_{(U,U,L_I)} + tr_{a•₃}(b̂_{(U⊗U,L_I)})`** (for any context iso `σ₂L`): the three letters of `hexSSrcNat (U,U,L_I)` —
`assocInvNat (U,U,L_I)` is `â•`, `braidNat (U⊗U,L_I)` under `a•₃` is `b̂` transported along `a•₃`, and `assocInvNat (L_I,U,U)` has class 0
(it is the target reference's own cell). -/
theorem nSSrc_eq (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) :
    nSSrc b₂a bb σ₂L = aHatInvUUL σ₂L + autTransport (assocCounit I I (I ⊗ I)) (bHatU₂L b₂a bb) := by
  have e₁ : (α_ UUL (Lā B) (Lb₂ B ≫ Lā B)).symm.symm ≪≫ (whiskerLeftIso UUL (refSSrc b₂a) ≪≫ σ₂L) =
      whiskerRightIso σ₂L (Lb₂ B ≫ Lā B) ≪≫ (whiskerLeftIso ((Lā₃ B ≫ Lā₁ B) ≫ LUU) (cSS b₂a) ≪≫ ρ_ _) := by
    rw [← collapse_comm]
    ext
    simp only [refSSrc, cSS, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have e₂ : whiskerLeftIso (Lā₃ B ≫ U2L) (cSS b₂a) ≪≫ ρ_ (Lā₃ B ≫ U2L) ≪≫ refU2La =
      whiskerRightIso refU2La (Lb₂ B ≫ Lā B) ≪≫ (whiskerLeftIso ((Lā₃ B ≫ Lā₁ B) ≫ LUU) (cSS b₂a) ≪≫ ρ_ _) :=
    collapse_comm refU2La (cSS b₂a)
  have e₃ : (α_ (Lā₃ B) U2L (Lb₂ B ≫ Lā B)).symm ≪≫ (whiskerLeftIso (Lā₃ B ≫ U2L) (cSS b₂a) ≪≫ ρ_ (Lā₃ B ≫ U2L) ≪≫ refU2La) =
      whiskerLeftIso (Lā₃ B) (whiskerLeftIso U2L (cSS b₂a) ≪≫ ρ_ U2L ≪≫ τU2L) ≪≫ (α_ (Lā₃ B) (Lā₁ B) LUU).symm := by
    ext
    simp only [refU2La, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory
  have e₄ : (α_ (Lā₃ B) (Lb₂₂ B ≫ Lā₁ B) LUU).symm ≪≫ whiskerRightIso (refS₂Src bb) LUU =
      whiskerLeftIso (Lā₃ B) (whiskerRightIso (whiskerRightIso bb (Lā₁ B) ≪≫ λ_ (Lā₁ B)) LUU) ≪≫
        (α_ (Lā₃ B) (Lā₁ B) LUU).symm := by
    ext
    simp only [refS₂Src, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have eS : ρcS b₂a = (α_ U2L (Lb₂ B) (Lā B)).symm.symm ≪≫ (whiskerLeftIso U2L (cSS b₂a) ≪≫ ρ_ U2L ≪≫ τU2L) := by
    ext
    simp only [ρcS, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  have e₅ : (α_ (Lb₂₂ B) L2 (Lā B)).symm ≪≫ ρcT bb =
      whiskerLeftIso (Lb₂₂ B) (assocInvNat (lunit I) (𝟙 I) (𝟙 I)) ≪≫
        ((α_ (Lb₂₂ B) (Lā₁ B) LUU).symm ≪≫ whiskerRightIso (whiskerRightIso bb (Lā₁ B) ≪≫ λ_ (Lā₁ B)) LUU) := by
    ext
    simp only [ρcT, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = bb.hom ▷ (L2 ≫ Lā B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ≫
            (λ_ (Lā₁ B ≫ LUU)).hom := by
          bicategory
      _ = Lb₂₂ B ◁ (assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ≫ bb.hom ▷ (Lā₁ B ≫ LUU) ≫ (λ_ (Lā₁ B ≫ LUU)).hom := by
          rw [← whisker_exchange_assoc]
      _ = _ := by bicategory
  have hA : relClass (compCounit εV₂ εLUU)
      ((α_ UUL (Lā B) (Lb₂ B ≫ Lā B)).symm.symm ≪≫ (whiskerLeftIso UUL (refSSrc b₂a) ≪≫ σ₂L))
      (whiskerLeftIso (Lā₃ B ≫ U2L) (cSS b₂a) ≪≫ ρ_ (Lā₃ B ≫ U2L) ≪≫ refU2La)
      (whiskerRightIso (assocInvNat (𝟙 I) (𝟙 I) (lunit I)) (Lb₂ B ≫ Lā B)) = aHatInvUUL σ₂L := by
    rw [e₁, e₂, relClass_head (compCounit εV₂ εLUU) (compUnit ηV₂ ηLUU) (ρ_ (Lb₂ B ≫ Lā B) ≪≫ cSS b₂a)
      (λ_ (Lb₂ B ≫ Lā B) ≪≫ cSS b₂a).symm (compCounit εV₂ εLUU) (whiskerLeftIso _ (cSS b₂a) ≪≫ ρ_ _) σ₂L refU2La
      (assocInvNat (𝟙 I) (𝟙 I) (lunit I))]
    rfl
  have hB : relClass (compCounit εV₂ εLUU)
      ((α_ (Lā₃ B) U2L (Lb₂ B ≫ Lā B)).symm ≪≫
        (whiskerLeftIso (Lā₃ B ≫ U2L) (cSS b₂a) ≪≫ ρ_ (Lā₃ B ≫ U2L) ≪≫ refU2La))
      ((α_ (Lā₃ B) (Lb₂₂ B ≫ Lā₁ B) LUU).symm ≪≫ whiskerRightIso (refS₂Src bb) LUU)
      (whiskerLeftIso (Lā₃ B) ((α_ U2L (Lb₂ B) (Lā B)).symm ≪≫ whiskerRightIso (braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I)) (Lā B) ≪≫
        α_ (Lb₂₂ B) L2 (Lā B) ≪≫ whiskerLeftIso (Lb₂₂ B) (assocInvNat (lunit I) (𝟙 I) (𝟙 I)) ≪≫
        (α_ (Lb₂₂ B) (Lā₁ B) LUU).symm)) =
      autTransport (assocCounit I I (I ⊗ I)) (bHatU₂L b₂a bb) := by
    have t₁ : relClass εĀ₁LUU (whiskerLeftIso U2L (cSS b₂a) ≪≫ ρ_ U2L ≪≫ τU2L) (ρcS b₂a)
        (α_ U2L (Lb₂ B) (Lā B)).symm = Iso.refl _ := by
      rw [eS]; exact relClass_glue _ _ _
    rw [e₃, e₄, relClass_tail (assocCounit I I (I ⊗ I)) (assocUnit I I (I ⊗ I)) εĀ₁LUU ηĀ₁LUU
      (compCounit εV₂ εLUU) (α_ (Lā₃ B) (Lā₁ B) LUU).symm (whiskerLeftIso U2L (cSS b₂a) ≪≫ ρ_ U2L ≪≫ τU2L)
      (whiskerRightIso (whiskerRightIso bb (Lā₁ B) ≪≫ λ_ (Lā₁ B)) LUU) _,
      relClass_trans _ _ (ρcS b₂a) _ _ _, t₁,
      relClass_trans _ _ (ρcT bb) _ _ _,
      relClass_trans _ _ ((α_ (Lb₂₂ B) L2 (Lā B)).symm ≪≫ ρcT bb) _ _ _, relClass_glue,
      relClass_trans _ _ ((α_ (Lb₂₂ B) (Lā₁ B) LUU).symm ≪≫
        whiskerRightIso (whiskerRightIso bb (Lā₁ B) ≪≫ λ_ (Lā₁ B)) LUU) _ _ _,
      relClass_self_src, e₅, relClass_self_src]
    unfold bHatU₂L
    simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero]
  unfold nSSrc hexSSrcNat compNat
  rw [relClass_trans _ _ ((α_ UUL (Lā B) (Lb₂ B ≫ Lā B)).symm.symm ≪≫ (whiskerLeftIso UUL (refSSrc b₂a) ≪≫ σ₂L)) _ _ _,
    relClass_glue,
    relClass_trans _ _ (whiskerLeftIso (Lā₃ B ≫ U2L) (cSS b₂a) ≪≫ ρ_ (Lā₃ B ≫ U2L) ≪≫ refU2La) _ _ _,
    relClass_trans _ _ ((α_ (Lā₃ B) U2L (Lb₂ B ≫ Lā B)).symm ≪≫
      (whiskerLeftIso (Lā₃ B ≫ U2L) (cSS b₂a) ≪≫ ρ_ (Lā₃ B ≫ U2L) ≪≫ refU2La)) _ _ _,
    relClass_glue,
    relClass_trans _ _ ((α_ (Lā₃ B) (Lb₂₂ B ≫ Lā₁ B) LUU).symm ≪≫ whiskerRightIso (refS₂Src bb) LUU) _ _ _,
    relClass_self_src, hA, hB]
  simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero]

/-- At BU's `σ₂L`: **`n̂_{S,src} = tr_{a•₃}(b̂_{(U⊗U,L_I)})`**. -/
theorem nSSrc_at (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    nSSrc b₂a bb σ₂L = autTransport (assocCounit I I (I ⊗ I)) (bHatU₂L b₂a bb) := by
  rw [nSSrc_eq, aHatInvUUL_σ₂L, zero_add]

/-! ### `H_W_at` with the junction classes gone -/

/-- **`H_W_at` after the four junction classes** (`jR3_at`, `jR12_at`, `jP_at`, `jQ_at`): in `A_W`,
`r̂ − trA ŝ = tr4R(n̂_{R,tgt} − n̂_{R,src}) − tr4Y₂(n̂_{S,tgt} − n̂_{S,src})` at the pinned data — the one line (M) cites. -/
theorem H_W_at_junctions (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    rHatOf β (b₂'āTriv β) - trA (sHatOf β (b₂aTriv β)) =
      tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
        tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) := by
  have h := H_W_at β
  rw [jR3_at, jR12_at, jP_at, jQ_at] at h
  unfold tr4X₀ at h
  simp only [AutId.refl_eq_zero, autTransport_zero, sub_zero, zero_add] at h
  exact h

end Cattrace.BraidedMonoidalBicategory.Shuffle22
