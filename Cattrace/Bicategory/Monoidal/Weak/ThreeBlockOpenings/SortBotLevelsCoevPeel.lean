import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPext
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# The front pieces and the letter brick B2 of the core identity (G1, step (E))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `pext Φ C` (`SortBotLevelsCoevPext`) at a prefix extended by the
letters of the `S`-closing word (B1) or by `a•` (B2), in terms of `pext` at the shorter prefix: on one side the two front pieces `L•_Y ⊗ U` and
`(C ⊗ U_Y) ⊗ U` pass the letters one at a time (`k9Gen`, `k10Gen`, `k11Gen`, resp. `k12Gen`, as `nestedCoevLHS` does), on the other the letters
are read in the slot `U_{A⊗A'} ⊗ (−)` at the carried block (`Conv`'s `slotToCarriedGen`, resp. `prefixRegroupNoF`). `frontStep` converts the
passed front `((L•_Y ⊗ U_K) ⊗ U_W) ⊙ (((C ⊗ U_Y) ⊗ U_K) ⊗ U_W)` into the form `pext` expects at the block `Y ⊗ K` (Stay's `λ` for `L•`,
`lunitInvTensor`, and `a•` past `C ⊗ U`, `k6Gen`, under `− ⊗ U_W`). Both statements are generic (block `C`, strand `W`, prefix `Φ` free).
B1 (`pext_closing`) is stated in `SortBotLevelsCoevClosing` (it needs the unit loop of G3's `UnitLoopWeak` for the letter `R_Y`); B2 is here,
TO BE PROVED.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Front

variable {A A' Y K W : B} (C : unitObj B ⟶ A ⊗ A')

/-- The passed front `((L•_Y ⊗ U_K) ⊗ U_W) ⊙ (((C ⊗ U_Y) ⊗ U_K) ⊗ U_W)` in `pext`'s form at the block `Y ⊗ K`:
`L•_Y ⊗ U_K = L•_{Y⊗K} ⊙ a•_{I,Y,K}` (`lunitInvTensor`) and `a•_{I,Y,K} ⊙ ((C ⊗ U_Y) ⊗ U_K) = (C ⊗ U_{Y⊗K}) ⊙ a•_{A⊗A',Y,K}` (`k6Gen`), under
`− ⊗ U_W`. -/
def frontStep :
    ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≅
      (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (lunitInvTensor Y K) (Iso.refl (𝟙 W))) ≪≫
      (tensorRightComp (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) W).symm) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 W)
      (tensorRightComp (assocInv (unitObj B) Y K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) W ≪≫
        (tensorFun B).map₂Iso (Iso.prod (k6Gen C Y K) (Iso.refl (𝟙 W))) ≪≫
        (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) W).symm)

/-- `pext` at a prefix whose front carries one extra factor `K`: the passed front converted (`frontStep`), then `pext`. -/
def pextF₁ (Φ : unitObj B ⟶ (Y ⊗ K) ⊗ W) :
    Φ ≫ ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≅
      lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ) ≫ assocInv (A ⊗ A') (Y ⊗ K) W ≫
        (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) :=
  whiskerLeftIso Φ (frontStep C) ≪⊗≫ whiskerRightIso (pext Φ C) (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) ≪⊗≫ Iso.refl _

/-- `pextF₁` is natural in its prefix (`pext_natural` and `whisker_exchange` with `frontStep`). -/
theorem pextF₁_natural {Φ Φ' : unitObj B ⟶ (Y ⊗ K) ⊗ W} (θ : Φ ⟶ Φ') :
    θ ▷ (((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W)) ≫ (pextF₁ C Φ').hom =
      (pextF₁ C Φ).hom ≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ θ) ▷ (assocInv (A ⊗ A') (Y ⊗ K) W ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W)))) := by
  simp only [pextF₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (θ ▷ (((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W)) ≫ Φ' ◁ (frontStep C).hom) ⊗≫
        (pext Φ' C).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (Φ ◁ (frontStep C).hom ≫
          θ ▷ ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W))) ⊗≫
        (pext Φ' C).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Φ ◁ (frontStep C).hom ⊗≫
        (θ ▷ ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 W)) ≫ (pext Φ' C).hom) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [pext_natural]
        bicategory

end Front

section Front₂

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (Φ₁ : unitObj B ⟶ ((Y ⊗ A₁) ⊗ A₂) ⊗ W)

/-- The front passed twice (`K := A₁`, then `A₂`) in `pext`'s form at the block `(Y ⊗ A₁) ⊗ A₂`: `frontStep` at `(Y, A₁)` under `(− ⊗ U_{A₂}) ⊗ U_W`
(split and merged by `tensorRightComp`), then `frontStep` at `(Y ⊗ A₁, A₂)`. -/
def frontConv₂ :
    (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≅
      (lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
        ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) :=
  tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (frontStep C (K := A₁) (W := A₂)) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) W).symm ≪≫
    whiskerLeftIso ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)
      (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).symm ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (frontStep C (K := A₂) (W := W)) ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- `pext` at a prefix whose front carries two extra factors `A₁`, `A₂`: `frontConv₂`, then `pext`. -/
def pextF₂ :
    Φ₁ ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≅
      lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ₁) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫
        (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) :=
  whiskerLeftIso Φ₁ (frontConv₂ C) ≪⊗≫
    whiskerRightIso (pext Φ₁ C) ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≪⊗≫
    Iso.refl _

/-- `pextF₂` is natural in its prefix. -/
theorem pextF₂_natural {Φ Φ' : unitObj B ⟶ ((Y ⊗ A₁) ⊗ A₂) ⊗ W} (θ : Φ ⟶ Φ') :
    θ ▷ ((((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (pextF₂ C Φ').hom =
      (pextF₂ C Φ).hom ≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ θ) ▷
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) := by
  simp only [pextF₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (θ ▷ ((((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫
          Φ' ◁ (frontConv₂ C).hom) ⊗≫
        (pext Φ' C).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Φ ◁ (frontConv₂ C).hom ≫
          θ ▷ ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
            ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (pext Φ' C).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Φ ◁ (frontConv₂ C).hom ⊗≫
        (θ ▷ ((lunitInv ((Y ⊗ A₁) ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)) ≫ (pext Φ' C).hom) ▷
          ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [pext_natural]
        bicategory

end Front₂

end Cattrace.MonoidalBicategory
