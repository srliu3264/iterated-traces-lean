import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersTgtR

/-!
# The unit letter `n̂_{S,tgt}` decomposed into stock loops — region B3c, evaluation of (H)'s right side, part 6

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`. The mirror of `Shuffle22UnitLettersTgtR`: `nSTgt β b₂'ā σ₂L` is the class of
`hexSTgtNat (U,U,L_I) = compNat (whiskerNatLeft U (braidNat U L_I)) (compNat (assocInvNat (U,L_I,U)) (whiskerNatRight (braidNat U L_I) U))` at
the stock (`refSTgt β`, BU's `σ₂L = assocInvNat (U,U,L_I) ≪≫ refU2La` on the source word, `refS₂Tgt b₂'ā` on the target word).

* **the head letter `U ⊗ (braidNat U L_I)` is `b̂_{(U,L_I)} = bHatUL β b₂'ā` (BU's `LetterStock`) transported along `L_{I⊗(I⊗I)}`** (`headS_eq`;
  base `U⊗(U⊗L_I)`, base change along `refUL⁻¹` from `L_{I⊗I}` to `U⊗L_I`);
* **the tail letter `(braidNat U L_I) ⊗ U` is `bHatUL β b₂'ā` transported along `R_{I⊗(I⊗I)}`** (`tailS_eq`; base change along `refAInvLU⁻¹`),
  then along `a•₂` and `U⊗a•`;
* the middle letter `assocInvNat (U,L_I,U)` has class 0 against the `π•`-route references (`τS`, `σπ'`), and the junction of BU's
  `σ₂L`-route with the `π•`-route at the word `(U⊗a•) ⊙ (U⊗(L_I⊗U)) ⊙ a•` is the **NEW stock loop `aHatInvULU`** (`routeA'` against
  `routeB'`; the mirror of `aHatULU`).

**`nSTgt_eq : n̂_{S,tgt} = tr_{L_{I⊗(I⊗I)}}(b̂_{(U,L_I)}) + â•_{(U,L_I,U)} + tr_{U⊗a•}(tr_{a•₂}(tr_{R_{I⊗(I⊗I)}}(b̂_{(U,L_I)})))`** at BU's `σ₂L`.
With `nRSrc_eq`, `nSSrc_at`, `nRTgt_eq` the four unit letters of `H_W_at_junctions` are decomposed into: BU's `bHatLU β b₂a`, `bHatUL β b₂'ā`
(transported), the two braiding letters at composite unit letters `bHatLU₂`, `bHatU₂L`, and the three unit-coherence loops `aHatLUU σ₁L`,
`aHatULU`, `aHatInvULU`.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`. Parent-clean (imports Shuffle22UnitLettersTgtR;
NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LU" => (lunit I ⊗ₘ 𝟙 I)
local notation "UL" => (𝟙 I ⊗ₘ lunit I)
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "ULU" => ((𝟙 I ⊗ₘ lunit I) ⊗ₘ 𝟙 I)
local notation "ULU'" => (𝟙 I ⊗ₘ (lunit I ⊗ₘ 𝟙 I))
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))
local notation "bU" => (Lb B ⊗ₘ 𝟙 I)
local notation "Ub" => (𝟙 I ⊗ₘ Lb B)
local notation "b₂'U" => (Lb₂' B ⊗ₘ 𝟙 I)
local notation "Ub₂'" => (𝟙 I ⊗ₘ Lb₂' B)
local notation "āU" => (Lā B ⊗ₘ 𝟙 I)
local notation "Uā" => (𝟙 I ⊗ₘ Lā B)
local notation "aU" => (La B ⊗ₘ 𝟙 I)

/-- The tail collapse of `refSTgt β`: `a• ⊙ (b⊗U) ≅ a•`. -/
def cST (β : Lb B ≅ 𝟙 (I ⊗ I)) : Lā B ≫ bU ≅ Lā B := whiskerLeftIso (Lā B) (trivbU β) ≪≫ ρ_ (Lā B)

/-- Source reference of the head letter `U ⊗ braidNat (U,L_I)`: `(U⊗(U⊗L)) ⊙ (U⊗b) ≅ U⊗(U⊗L)`. -/
def hS₁ (β : Lb B ≅ 𝟙 (I ⊗ I)) : UUL ≫ Ub ≅ UUL := whiskerLeftIso UUL (trivUb β) ≪≫ ρ_ UUL

/-- Target reference of the head letter: `(U⊗b₂') ⊙ (U⊗(L⊗U)) ≅ (U⊗a•) ⊙ (U⊗(L⊗U)) ≅ U ⊗ (a• ⊙ (L⊗U)) ≅ U⊗(U⊗L)` (`refAInvLU`, `refUL⁻¹`). -/
def hS₂ (b₂'ā : Lb₂' B ≅ Lā B) : Ub₂' ≫ ULU' ≅ UUL :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) ULU' ≪≫ tensorLeftComp I (Lā B) LU ≪≫
    tensorLeftIso₁₁ I (refAInvLU ≪≫ refUL.symm)

theorem hS₁_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    hS₁ β = tensorLeftComp I UL (Lb B) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (whiskerLeftIso UL β ≪≫ ρ_ UL ≪≫ (refUL ≪≫ refUL.symm))) := by
  rw [tensorLeftComp_collapse₂]
  ext
  simp only [hS₁, trivUb, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom,
    Iso.hom_inv_id]
  rw [show (𝟙 (𝟙 I) ×ₘ 𝟙 UL) = 𝟙 (𝟙 I ×ₘ UL) from rfl, PrelaxFunctor.map₂_id, Category.comp_id]

theorem hS₂_eq (b₂'ā : Lb₂' B ≅ Lā B) :
    hS₂ b₂'ā = (tensorLeftComp I (Lb₂' B) LU).symm.symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (whiskerRightIso b₂'ā LU ≪≫ (refAInvLU ≪≫ refUL.symm))) := by
  ext
  simp only [hS₂, tensorLeftIso₁₁, Iso.symm_symm_eq, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.symm_hom]
  have hsplit : (𝟙 (𝟙 I) ×ₘ (b₂'ā.hom ▷ LU ≫ refAInvLU.hom ≫ refUL.inv)) =
      (𝟙 (𝟙 I) ×ₘ (b₂'ā.hom ▷ LU)) ≫ (𝟙 (𝟙 I) ×ₘ (refAInvLU.hom ≫ refUL.inv)) := by
    rw [prod_comp]; simp
  rw [hsplit, PrelaxFunctor.map₂_comp, tensorLeft_map₂_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Counit of `Q = a• ⊙ (b⊗U)` (inverse `a`, through the tail collapse). -/
def εQS (β : Lb B ≅ 𝟙 (I ⊗ I)) : (Lā B ≫ bU) ≫ La B ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  whiskerRightIso (cST β) (La B) ≪≫ assocCounit I I I
/-- Its unit. -/
def ηQS (β : Lb B ≅ 𝟙 (I ⊗ I)) : 𝟙 ((I ⊗ I) ⊗ I) ≅ La B ≫ (Lā B ≫ bU) :=
  assocUnit I I I ≪≫ whiskerLeftIso (La B) (cST β).symm

/-- The common rest of the head-letter references: `(U⊗(U⊗L)) ⊙ a• ⊙ (b⊗U) ≅ (U⊗(U⊗L)) ⊙ a• ≅ V` (tail collapse, BU's `σ₂L`). -/
def σTS (β : Lb B ≅ 𝟙 (I ⊗ I)) : UUL ≫ (Lā B ≫ bU) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU :=
  whiskerLeftIso UUL (cST β) ≪≫ σ₂L

/-- **Piece 1 of `n̂_{S,tgt}`: the head letter `U ⊗ braidNat (U,L_I)` is `bHatUL β b₂'ā` transported along `L_{I⊗(I⊗I)}`.** -/
theorem headS_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B) :
    relClass εUUL (hS₁ β) (hS₂ b₂'ā) (whiskerNatLeft (𝟙 I) (braidNat (𝟙 I) (lunit I))) = autTransport εLI2 (bHatUL β b₂'ā) := by
  rw [hS₁_eq, hS₂_eq, whiskerNatLeft_unit_eq, relClass_conj_refs]
  unfold εUUL εLI2 bHatUL
  rw [relClass_tensorLeftUnit (whiskerLeftEquivCounit I lunitICounit) (whiskerLeftEquivUnit I lunitIUnit)]
  congr 1
  rw [← relClass_base_change lunitIICounit (whiskerLeftEquivCounit I lunitICounit) lunitIIUnit refUL.symm (refULb β) (refB₂'LU b₂'ā)
    (braidNat (𝟙 I) (lunit I))]
  congr 1
  · exact Iso.ext (by simp [refULb])
  · exact Iso.ext (by simp [refB₂'LU])

/-- Counit of `L_I ⊗ U`. -/
def εLU : LU ≫ (lunitInv I ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := whiskerRightEquivCounit lunitICounit I
/-- Unit of `L_I ⊗ U`. -/
def ηLU : 𝟙 (I ⊗ I) ≅ (lunitInv I ⊗ₘ 𝟙 I) ≫ LU := whiskerRightEquivUnit lunitIUnit I

/-- Source reference of the tail letter `braidNat (U,L_I) ⊗ U`: `((U⊗L)⊗U) ⊙ (b⊗U) ≅ (U⊗L)⊗U ≅ (a• ⊙ (L⊗U)) ⊗ U ≅ (a•⊗U) ⊙ ((L⊗U)⊗U)`. -/
def tailS₁ (β : Lb B ≅ 𝟙 (I ⊗ I)) : ULU ≫ bU ≅ āU ≫ LUU :=
  whiskerLeftIso ULU (trivbU β) ≪≫ ρ_ ULU ≪≫ tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I ≪≫ (tensorRightComp (Lā B) LU I).symm

/-- Target reference of the tail letter: `(b₂'⊗U) ⊙ ((L⊗U)⊗U) ≅ (a•⊗U) ⊙ ((L⊗U)⊗U)` by `b₂'ā ⊗ U`. -/
def tailS₂ (b₂'ā : Lb₂' B ≅ Lā B) : b₂'U ≫ LUU ≅ āU ≫ LUU :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) LUU

theorem tailS₁_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    tailS₁ β = (tensorRightComp UL (Lb B) I ≪≫
      (tensorFun B).map₂Iso (Iso.prod (whiskerLeftIso UL β ≪≫ ρ_ UL ≪≫ (refUL ≪≫ refAInvLU.symm)) (Iso.refl (𝟙 I)))) ≪≫
      (tensorRightComp (Lā B) LU I).symm := by
  unfold tailS₁
  rw [tensorRightComp_collapse₂, Iso.trans_assoc, Iso.trans_assoc]
  rfl

theorem tailS₂_eq (b₂'ā : Lb₂' B ≅ Lā B) :
    tailS₂ b₂'ā = ((tensorRightComp (Lb₂' B) LU I).symm.symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (whiskerRightIso b₂'ā LU) (Iso.refl (𝟙 I)))) ≪≫ (tensorRightComp (Lā B) LU I).symm := by
  rw [Iso.symm_symm_eq, tensorRightComp_whiskerRight, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rfl

/-- **Piece 3 of `n̂_{S,tgt}`: the tail letter `braidNat (U,L_I) ⊗ U` is `bHatUL β b₂'ā` transported along `R_{I⊗(I⊗I)}`.** -/
theorem tailS_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B) :
    relClass (compCounit εāU εLUU) (tailS₁ β) (tailS₂ b₂'ā) (whiskerNatRight (braidNat (𝟙 I) (lunit I)) (𝟙 I)) =
      autTransport εRI2 (bHatUL β b₂'ā) := by
  rw [tailS₁_eq, tailS₂_eq, whiskerNatRight_unit_eq,
    relClass_base_change (whiskerRightEquivCounit (compCounit (assocCounit I I I) εLU) I) (compCounit εāU εLUU)
      (whiskerRightEquivUnit (compUnit (assocUnit I I I) ηLU) I) (tensorRightComp (Lā B) LU I).symm,
    relClass_conj_refs, relClass_tensorRightUnit (compCounit (assocCounit I I I) εLU) (compUnit (assocUnit I I I) ηLU)]
  unfold εRI2 bHatUL
  congr 1
  rw [← relClass_base_change lunitIICounit (compCounit (assocCounit I I I) εLU) lunitIIUnit refAInvLU.symm (refULb β) (refB₂'LU b₂'ā)
    (braidNat (𝟙 I) (lunit I))]
  congr 1
  · exact Iso.ext (by simp [refULb])
  · exact Iso.ext (by simp [refB₂'LU])

/-- `τ_S : (U⊗(L_I⊗U)) ⊙ a• ≅ a•₂ ⊙ (a•⊗U) ⊙ ((L_I⊗U)⊗U)`: `assocInvNat (U,L_I,U)`, then `(U⊗L_I ≅ a• ⊙ (L_I⊗U)) ⊗ U` and the inverse tensorator. -/
def τS : ULU' ≫ Lā B ≅ Lā₂ B ≫ (āU ≫ LUU) :=
  assocInvNat (𝟙 I) (lunit I) (𝟙 I) ≪≫
    whiskerLeftIso (Lā₂ B) (tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I ≪≫ (tensorRightComp (Lā B) LU I).symm)

/-- The `π•`-route to the base: `(U⊗a•) ⊙ a•₂ ⊙ (a•⊗U) ⊙ ((L_I⊗U)⊗U) ≅ (a•₃ ⊙ a•₁) ⊙ ((L_I⊗U)⊗U)` by `pentRev`. -/
def σπ' : Uā ≫ (Lā₂ B ≫ (āU ≫ LUU)) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU :=
  whiskerLeftIso Uā (α_ (Lā₂ B) āU LUU).symm ≪≫ (α_ Uā (Lā₂ B ≫ āU) LUU).symm ≪≫ whiskerRightIso (pentRev I I I I) LUU

/-- BU's route for the word `(U⊗a•) ⊙ (U⊗(L_I⊗U)) ⊙ a•`: tensorator, `U ⊗ (refAInvLU ; refUL⁻¹)`, then `σ₂L`. -/
def routeA' : Uā ≫ (ULU' ≫ Lā B) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU :=
  (α_ Uā ULU' (Lā B)).symm ≪≫ whiskerRightIso (tensorLeftComp I (Lā B) LU ≪≫ tensorLeftIso₁₁ I (refAInvLU ≪≫ refUL.symm)) (Lā B) ≪≫ σ₂L

/-- The `π•`-route for the same word: `(U⊗a•) ◁ τ_S`, then `σπ'`. -/
def routeB' : Uā ≫ (ULU' ≫ Lā B) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU := whiskerLeftIso Uā τS ≪≫ σπ'

/-- **`â•_{(U,L_I,U)}`: the loop of BU's `routeA'` against the `π•`-route `routeB'` at `(U⊗a•) ⊙ (U⊗(L_I⊗U)) ⊙ a•`**, the mirror of `aHatULU`,
in `Aut(𝟙 (I⊗(I⊗(I⊗I))))`. -/
def aHatInvULU : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  relClass (compCounit εV₂ εLUU) routeA' routeB' (Iso.refl (Uā ≫ (ULU' ≫ Lā B)))

/-- The `π•`-route reference of the inner word `(U⊗(L_I⊗U)) ⊙ a• ⊙ (b⊗U)`: tail collapse, then `τ_S`. -/
def ρπ' (β : Lb B ≅ 𝟙 (I ⊗ I)) : ULU' ≫ (Lā B ≫ bU) ≅ Lā₂ B ≫ (āU ≫ LUU) := whiskerLeftIso ULU' (cST β) ≪≫ τS

/-- Counit of the base `a•₂ ⊙ (a•⊗U) ⊙ ((L_I⊗U)⊗U)`. -/
def εĀ₂ : (Lā₂ B ≫ (āU ≫ LUU)) ≫ ((((lunitInv I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ aU) ≫ La₂ B) ≅ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) :=
  compCounit (assocCounit I (I ⊗ I) I) (compCounit εāU εLUU)
/-- Its unit. -/
def ηĀ₂ : 𝟙 ((I ⊗ I) ⊗ I) ≅ ((((lunitInv I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ aU) ≫ La₂ B) ≫ (Lā₂ B ≫ (āU ≫ LUU)) :=
  compUnit (assocUnit I (I ⊗ I) I) (compUnit ηāU ηLUU)

/-- **`n̂_{S,tgt} = tr_L(b̂_{(U,L_I)}) + â•_{(U,L_I,U)} + tr_{U⊗a•}(tr_{a•₂}(tr_R(b̂_{(U,L_I)})))`** at BU's `σ₂L`. -/
theorem nSTgt_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B) :
    nSTgt β b₂'ā σ₂L =
      autTransport εLI2 (bHatUL β b₂'ā) + aHatInvULU +
        autTransport εUā (autTransport (assocCounit I (I ⊗ I) I) (autTransport εRI2 (bHatUL β b₂'ā))) := by
  have e₁ : (α_ UUL Ub (Lā B ≫ bU)).symm.symm ≪≫ (whiskerLeftIso UUL (refSTgt β) ≪≫ σ₂L) =
      whiskerRightIso (hS₁ β) (Lā B ≫ bU) ≪≫ σTS β := by
    ext
    simp only [refSTgt, hS₁, σTS, cST, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have e₃ : (α_ Ub₂' ULU' (Lā B ≫ bU)).symm ≪≫ (whiskerRightIso (hS₂ b₂'ā) (Lā B ≫ bU) ≪≫ σTS β) =
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) (ULU' ≫ (Lā B ≫ bU)) ≪≫
        whiskerLeftIso Uā (whiskerLeftIso ULU' (cST β))) ≪≫ routeA' := by
    ext
    simp only [hS₂, σTS, cST, routeA', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)).hom ▷ (ULU' ≫ (Lā B ≫ bU)) ≫
            (α_ Uā ULU' (Lā B ≫ bU)).inv ≫
            (((tensorLeftComp I (Lā B) LU).hom ≫ (tensorLeftIso₁₁ I (refAInvLU ≪≫ refUL.symm)).hom) ▷ (Lā B ≫ bU) ≫
              UUL ◁ (Lā B ◁ (trivbU β).hom ≫ (ρ_ (Lā B)).hom)) ≫ σ₂L.hom := by
          bicategory
      _ = ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)).hom ▷ (ULU' ≫ (Lā B ≫ bU)) ≫
            (α_ Uā ULU' (Lā B ≫ bU)).inv ≫
            ((Uā ≫ ULU') ◁ (Lā B ◁ (trivbU β).hom ≫ (ρ_ (Lā B)).hom) ≫
              ((tensorLeftComp I (Lā B) LU).hom ≫ (tensorLeftIso₁₁ I (refAInvLU ≪≫ refUL.symm)).hom) ▷ Lā B) ≫ σ₂L.hom := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  have e₃π : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) (ULU' ≫ (Lā B ≫ bU)) ≪≫
        whiskerLeftIso Uā (whiskerLeftIso ULU' (cST β))) ≪≫ routeB' =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) (ULU' ≫ (Lā B ≫ bU)) ≪≫
        (whiskerLeftIso Uā (ρπ' β) ≪≫ σπ') := by
    ext
    simp [routeB', ρπ']
  have e₄ : (α_ Ub₂' (Lā₂ B ≫ b₂'U) LUU).symm ≪≫ whiskerRightIso (refS₂Tgt b₂'ā) LUU =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) ((Lā₂ B ≫ b₂'U) ≫ LUU) ≪≫
        (whiskerLeftIso Uā (α_ (Lā₂ B) b₂'U LUU ≪≫
          whiskerLeftIso (Lā₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) LUU)) ≪≫ σπ') := by
    ext
    simp only [refS₂Tgt, σπ', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have e₅ : (α_ ULU' (Lā B) bU).symm.symm ≪≫ ρπ' β =
      whiskerRightIso (assocInvNat (𝟙 I) (lunit I) (𝟙 I)) bU ≪≫
        (whiskerLeftIso (Lā₂ B ≫ ULU) (trivbU β) ≪≫ ρ_ (Lā₂ B ≫ ULU) ≪≫
          whiskerLeftIso (Lā₂ B) (tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I ≪≫ (tensorRightComp (Lā B) LU I).symm)) := by
    ext
    simp only [ρπ', τS, cST, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (ULU' ≫ Lā B) ◁ (trivbU β).hom ≫ (assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ▷ 𝟙 ((I ⊗ I) ⊗ I) ≫
            (ρ_ (Lā₂ B ≫ ULU)).hom ≫
            Lā₂ B ◁ ((tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I).hom ≫ (tensorRightComp (Lā B) LU I).inv) := by
          bicategory
      _ = (assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ▷ bU ≫ (Lā₂ B ≫ ULU) ◁ (trivbU β).hom ≫
            (ρ_ (Lā₂ B ≫ ULU)).hom ≫
            Lā₂ B ◁ ((tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I).hom ≫ (tensorRightComp (Lā B) LU I).inv) := by
          rw [whisker_exchange_assoc]
      _ = _ := by bicategory
  have e₆ : (α_ (Lā₂ B) ULU bU).symm ≪≫
      (whiskerLeftIso (Lā₂ B ≫ ULU) (trivbU β) ≪≫ ρ_ (Lā₂ B ≫ ULU) ≪≫
        whiskerLeftIso (Lā₂ B) (tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I ≪≫ (tensorRightComp (Lā B) LU I).symm)) =
      whiskerLeftIso (Lā₂ B) (tailS₁ β) := by
    ext
    simp only [tailS₁, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory
  have e₇ : (α_ (Lā₂ B) b₂'U LUU).symm ≪≫
      (α_ (Lā₂ B) b₂'U LUU ≪≫ whiskerLeftIso (Lā₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) LUU)) =
      whiskerLeftIso (Lā₂ B) (tailS₂ b₂'ā) := by
    ext
    simp [tailS₂]
  have hA : relClass (compCounit εV₂ εLUU)
      ((α_ UUL Ub (Lā B ≫ bU)).symm.symm ≪≫ (whiskerLeftIso UUL (refSTgt β) ≪≫ σ₂L))
      (whiskerRightIso (hS₂ b₂'ā) (Lā B ≫ bU) ≪≫ σTS β)
      (whiskerRightIso (whiskerNatLeft (𝟙 I) (braidNat (𝟙 I) (lunit I))) (Lā B ≫ bU)) =
      autTransport εLI2 (bHatUL β b₂'ā) := by
    rw [e₁, relClass_head εUUL ηUUL (εQS β) (ηQS β) (compCounit εV₂ εLUU) (σTS β) (hS₁ β) (hS₂ b₂'ā)
      (whiskerNatLeft (𝟙 I) (braidNat (𝟙 I) (lunit I))), headS_eq]
  have hB : relClass (compCounit εV₂ εLUU)
      ((α_ Ub₂' ULU' (Lā B ≫ bU)).symm ≪≫ (whiskerRightIso (hS₂ b₂'ā) (Lā B ≫ bU) ≪≫ σTS β))
      ((α_ Ub₂' (Lā₂ B ≫ b₂'U) LUU).symm ≪≫ whiskerRightIso (refS₂Tgt b₂'ā) LUU)
      (whiskerLeftIso Ub₂' ((α_ ULU' (Lā B) bU).symm ≪≫ whiskerRightIso (assocInvNat (𝟙 I) (lunit I) (𝟙 I)) bU ≪≫
        α_ (Lā₂ B) ULU bU ≪≫ whiskerLeftIso (Lā₂ B) (whiskerNatRight (braidNat (𝟙 I) (lunit I)) (𝟙 I)) ≪≫
        (α_ (Lā₂ B) b₂'U LUU).symm)) =
      aHatInvULU + autTransport εUā (autTransport (assocCounit I (I ⊗ I) I) (autTransport εRI2 (bHatUL β b₂'ā))) := by
    rw [← Iso.refl_trans (whiskerLeftIso Ub₂' _),
      relClass_trans _ _ ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) (ULU' ≫ (Lā B ≫ bU)) ≪≫
        whiskerLeftIso Uā (whiskerLeftIso ULU' (cST β))) ≪≫ routeB') _ _ _,
      e₃, relClass_refl_conj, e₃π, e₄,
      relClass_headChange (compCounit εV₂ εLUU) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) _
        (whiskerLeftIso Uā (ρπ' β) ≪≫ σπ')
        (whiskerLeftIso Uā (α_ (Lā₂ B) b₂'U LUU ≪≫
          whiskerLeftIso (Lā₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) LUU)) ≪≫ σπ'),
      relClass_tail εUā ηUā εĀ₂ ηĀ₂ (compCounit εV₂ εLUU) σπ' (ρπ' β)
        (α_ (Lā₂ B) b₂'U LUU ≪≫ whiskerLeftIso (Lā₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) LUU)) _,
      relClass_trans _ _ ((α_ ULU' (Lā B) bU).symm.symm ≪≫ ρπ' β) _ _ _, relClass_glue,
      relClass_trans _ _ (whiskerLeftIso (Lā₂ B ≫ ULU) (trivbU β) ≪≫ ρ_ (Lā₂ B ≫ ULU) ≪≫
          whiskerLeftIso (Lā₂ B) (tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I ≪≫ (tensorRightComp (Lā B) LU I).symm)) _ _ _,
      e₅, relClass_self_src,
      relClass_trans _ _ ((α_ (Lā₂ B) ULU bU).symm ≪≫
          (whiskerLeftIso (Lā₂ B ≫ ULU) (trivbU β) ≪≫ ρ_ (Lā₂ B ≫ ULU) ≪≫
            whiskerLeftIso (Lā₂ B) (tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm) I ≪≫ (tensorRightComp (Lā B) LU I).symm))) _ _ _,
      relClass_glue,
      relClass_trans _ _ ((α_ (Lā₂ B) b₂'U LUU).symm ≪≫
          (α_ (Lā₂ B) b₂'U LUU ≪≫ whiskerLeftIso (Lā₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) LUU))) _ _ _,
      relClass_self_src, e₆, e₇]
    unfold εĀ₂
    rw [relClass_whiskerLeft (assocCounit I (I ⊗ I) I) (compCounit εāU εLUU) (tailS₁ β) (tailS₂ b₂'ā)
      (whiskerNatRight (braidNat (𝟙 I) (lunit I)) (𝟙 I)), tailS_eq]
    unfold aHatInvULU
    simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero]
  unfold nSTgt hexSTgtNat compNat
  rw [relClass_trans _ _ ((α_ UUL Ub (Lā B ≫ bU)).symm.symm ≪≫ (whiskerLeftIso UUL (refSTgt β) ≪≫ σ₂L)) _ _ _,
    relClass_glue,
    relClass_trans _ _ (whiskerRightIso (hS₂ b₂'ā) (Lā B ≫ bU) ≪≫ σTS β) _ _ _,
    relClass_trans _ _ ((α_ Ub₂' ULU' (Lā B ≫ bU)).symm ≪≫ (whiskerRightIso (hS₂ b₂'ā) (Lā B ≫ bU) ≪≫ σTS β)) _ _ _,
    relClass_glue,
    relClass_trans _ _ ((α_ Ub₂' (Lā₂ B ≫ b₂'U) LUU).symm ≪≫ whiskerRightIso (refS₂Tgt b₂'ā) LUU) _ _ _,
    relClass_self_src, hA, hB]
  simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero, add_assoc]

end Cattrace.BraidedMonoidalBicategory.Shuffle22
