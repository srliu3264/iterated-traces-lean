import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexFacesL
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassAbel

/-!
# The hexagon letters at `(I⊗I,I,I)`, `(I,I,I⊗I)` identified with those at `(I,I,I)` — region B3c, part 2d

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, after step 5 (NL's requirement for C2, the lead 23:55Z). The two
unknowns of `Shuffle22HexFacesL`, `rHat₂ b₂a bb` (the class of `R_{I⊗I,I,I}` at the stock) and `sHat₂ b₂'ā bb` (`S_{I,I,I⊗I}`),
are read through B1 (i)/(ii) (`HexagonFacesAtUnit`): the modification axiom of the hexagon at `(L_I,U,U)` resp. `(U,U,L_I)` writes
`R_{I⊗I,I,I} ▷ (U⊗(U⊗L_I))` as `hexRSrcNat(L,U,U)⁻¹ ; ((L⊗U)⊗U) ◁ R_{I,I,I} ; hexRTgtNat(L,U,U)`, and in classes
(`relClass_whiskerRight` read backwards, `relClass_trans`, `relClass_tail`):

* **`identify_rHat₂ : rHat₂ b₂a bb = −nRSrc + autTransport εLUU (rHat (refRSrc b₂'ā) (refRTgt β)) + nRTgt`**,
* **`identify_sHat₂ : sHat₂ b₂'ā bb = −nSSrc + autTransport εUUL (sHat (refSSrc b₂a) (refSTgt β)) + nSTgt`**,

where `nRSrc`, `nRTgt`, `nSSrc`, `nSTgt` are the classes of the four naturality composites `hexRSrcNat/hexRTgtNat (L_I,U,U)`,
`hexSSrcNat/hexSTgtNat (U,U,L_I)` at the stock — the `(L_I,U,U)` unit-coherence letters of PLAN §12.3 (`â_{(L_I,U,U)}`,
`b̂_{(L_I,U⊗U)}`, … composed by `compNat`; their finer splitting is a later item), named here, mirrored in `LetterStock` by BU —
and `εLUU`, `εUUL` the pinned counits of `(L_I⊗U)⊗U`, `U⊗(U⊗L_I)` (from NL's `lunitICounit`). The two context isos `σ₁L`, `σ₂L`
(BU's rows S1, S2 of `CONTEXT_ISOS_I4_SPEC.md`) are hypotheses until they land. Conventions as in `Shuffle22AtUnit`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))

/-! ### The pinned (co)units of the unit letters `(L_I⊗U)⊗U` and `U⊗(U⊗L_I)` -/

/-- Counit of `(L_I⊗U)⊗U : ((I⊗I)⊗I)⊗I ⟶ (I⊗I)⊗I`. -/
def εLUU : LUU ≫ ((lunitInv I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  whiskerRightEquivCounit (whiskerRightEquivCounit lunitICounit I) I
/-- Unit of `(L_I⊗U)⊗U`. -/
def ηLUU : 𝟙 ((I ⊗ I) ⊗ I) ≅ ((lunitInv I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ LUU :=
  whiskerRightEquivUnit (whiskerRightEquivUnit lunitIUnit I) I
/-- Counit of `U⊗(U⊗L_I) : I⊗(I⊗(I⊗I)) ⟶ I⊗(I⊗I)`. -/
def εUUL : UUL ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunitInv I)) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  whiskerLeftEquivCounit I (whiskerLeftEquivCounit I lunitICounit)
/-- Unit of `U⊗(U⊗L_I)`. -/
def ηUUL : 𝟙 (I ⊗ (I ⊗ I)) ≅ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunitInv I)) ≫ UUL :=
  whiskerLeftEquivUnit I (whiskerLeftEquivUnit I lunitIUnit)

/-! ### The four unit-coherence letters of B1 (i)/(ii), as classes at the stock -/

/-- **`n̂_{R,src}`: the class of `hexRSrcNat (L_I,U,U) : ((L⊗U)⊗U) ⊙ hexRSrc I I I ≅ hexRSrc (I⊗I) I I ⊙ (U⊗(U⊗L))`** at the stock
(source word through `refRSrc b₂'ā` and the context iso `σ₁L`, target word through `refR₂Src bb`), in `Aut(𝟙 (((I⊗I)⊗I)⊗I))`. -/
def nRSrc (b₂'ā : Lb₂' B ≅ Lā B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  relClass (compCounit εV₁ εUUL) (whiskerLeftIso LUU (refRSrc b₂'ā) ≪≫ σ₁L) (whiskerRightIso (refR₂Src bb) UUL)
    (hexRSrcNat (lunit I) (𝟙 I) (𝟙 I))

/-- **`n̂_{R,tgt}`: the class of `hexRTgtNat (L_I,U,U)`** at the stock (`refRTgt β`, `σ₁L`; `refR₂Tgt b₂a`). -/
def nRTgt (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B)
    (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  relClass (compCounit εV₁ εUUL) (whiskerLeftIso LUU (refRTgt β) ≪≫ σ₁L) (whiskerRightIso (refR₂Tgt b₂a) UUL)
    (hexRTgtNat (lunit I) (𝟙 I) (𝟙 I))

/-- **`n̂_{S,src}`: the class of `hexSSrcNat (U,U,L_I) : (U⊗(U⊗L)) ⊙ hexSSrc I I I ≅ hexSSrc I I (I⊗I) ⊙ ((L⊗U)⊗U)`** at the stock
(`refSSrc b₂a`, `σ₂L`; `refS₂Src bb`), in `Aut(𝟙 (I⊗(I⊗(I⊗I))))`. -/
def nSSrc (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  relClass (compCounit εV₂ εLUU) (whiskerLeftIso UUL (refSSrc b₂a) ≪≫ σ₂L) (whiskerRightIso (refS₂Src bb) LUU)
    (hexSSrcNat (𝟙 I) (𝟙 I) (lunit I))

/-- **`n̂_{S,tgt}`: the class of `hexSTgtNat (U,U,L_I)`** at the stock (`refSTgt β`, `σ₂L`; `refS₂Tgt b₂'ā`). -/
def nSTgt (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂'ā : Lb₂' B ≅ Lā B)
    (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  relClass (compCounit εV₂ εLUU) (whiskerLeftIso UUL (refSTgt β) ≪≫ σ₂L) (whiskerRightIso (refS₂Tgt b₂'ā) LUU)
    (hexSTgtNat (𝟙 I) (𝟙 I) (lunit I))

/-! ### B1 (i): `r̂₂` through `r̂` -/

/-- B1 (i) as an equation of isos: `R_{I⊗I,I,I} ▷ (U⊗(U⊗L)) = hexRSrcNat⁻¹ ≪≫ ((L⊗U)⊗U) ◁ R_{I,I,I} ≪≫ hexRTgtNat`. -/
theorem hexR_lunit_slot_I_iso :
    whiskerRightIso (hexR (I ⊗ I) I I) UUL =
      (hexRSrcNat (lunit I) (𝟙 I) (𝟙 I)).symm ≪≫ whiskerLeftIso LUU (hexR I I I) ≪≫
        hexRTgtNat (lunit I) (𝟙 I) (𝟙 I) := by
  ext
  simp only [whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  exact hexR_lunit_slot_I_whiskerRight

/-- **`r̂₂ = −n̂_{R,src} + tr_{(L⊗U)⊗U}(r̂) + n̂_{R,tgt}`** (in `Aut(𝟙 (((I⊗I)⊗I)⊗I))`, with `r̂ = rHat (refRSrc b₂'ā) (refRTgt β)`). -/
theorem identify_rHat₂ (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B) (b₂'ā : Lb₂' B ≅ Lā B)
    (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) :
    rHat₂ b₂a bb =
      -nRSrc b₂'ā bb σ₁L + autTransport εLUU (rHat (refRSrc b₂'ā) (refRTgt β)) + nRTgt β b₂a σ₁L := by
  unfold rHat₂ nRSrc nRTgt
  rw [← relClass_whiskerRight εV₁ εUUL (refR₂Src bb) (refR₂Tgt b₂a) (hexR (I ⊗ I) I I), hexR_lunit_slot_I_iso,
    relClass_trans _ _ (whiskerLeftIso LUU (refRSrc b₂'ā) ≪≫ σ₁L),
    relClass_trans _ _ (whiskerLeftIso LUU (refRTgt β) ≪≫ σ₁L), relClass_neg,
    relClass_tail εLUU ηLUU (assocUnit I I I).symm (assocCounit I I I).symm _ σ₁L, ← rHat_eq,
    AutId.trans_eq_add, AutId.trans_eq_add]
  abel

/-! ### B1 (ii): `ŝ₂` through `ŝ` -/

/-- B1 (ii) as an equation of isos: `S_{I,I,I⊗I} ▷ ((L⊗U)⊗U) = hexSSrcNat⁻¹ ≪≫ (U⊗(U⊗L)) ◁ S_{I,I,I} ≪≫ hexSTgtNat`. -/
theorem hexS_lunit_slot_I_iso :
    whiskerRightIso (hexS I I (I ⊗ I)) LUU =
      (hexSSrcNat (𝟙 I) (𝟙 I) (lunit I)).symm ≪≫ whiskerLeftIso UUL (hexS I I I) ≪≫
        hexSTgtNat (𝟙 I) (𝟙 I) (lunit I) := by
  ext
  simp only [whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  exact hexS_lunit_slot_I_whiskerRight

/-- **`ŝ₂ = −n̂_{S,src} + tr_{U⊗(U⊗L)}(ŝ) + n̂_{S,tgt}`** (in `Aut(𝟙 (I⊗(I⊗(I⊗I))))`, with `ŝ = sHat (refSSrc b₂a) (refSTgt β)`). -/
theorem identify_sHat₂ (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B) (b₂'ā : Lb₂' B ≅ Lā B)
    (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) (σ₂L : UUL ≫ Lā B ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) :
    sHat₂ b₂'ā bb =
      -nSSrc b₂a bb σ₂L + autTransport εUUL (sHat (refSSrc b₂a) (refSTgt β)) + nSTgt β b₂'ā σ₂L := by
  unfold sHat₂ nSSrc nSTgt
  rw [← relClass_whiskerRight εV₂ εLUU (refS₂Src bb) (refS₂Tgt b₂'ā) (hexS I I (I ⊗ I)), hexS_lunit_slot_I_iso,
    relClass_trans _ _ (whiskerLeftIso UUL (refSSrc b₂a) ≪≫ σ₂L),
    relClass_trans _ _ (whiskerLeftIso UUL (refSTgt β) ≪≫ σ₂L), relClass_neg,
    relClass_tail εUUL ηUUL (assocCounit I I I) (assocUnit I I I) _ σ₂L, ← sHat_eq,
    AutId.trans_eq_add, AutId.trans_eq_add]
  abel

end Cattrace.BraidedMonoidalBicategory.Shuffle22
