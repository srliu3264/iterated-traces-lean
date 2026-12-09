import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The prefix extraction `pext` and its naturality in the prefix (brick (A)/(C) of G1)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), steps (A) and (C) of its proof. The coevaluation extraction of
`kappaLower` moves `L•` and `C ⊗ U` leftward THROUGH THE FACTORS of the box one at a time (`k2Gen`, `k3Gen`, `k8Gen` at each) and absorbs
the unit at the coevaluation in front (`lunitInvTensor`, k5, `k6Gen`, `unitBlockMerge`). Here the same extraction is written against the WHOLE
prefix `Φ : I ⟶ Z ⊗ W` at once: `pext Φ C` passes `L•_Z ⊗ 1_W` and `(C ⊗ U_Z) ⊗ 1_W` to the front of `Φ` by the naturality of `L•` at `Φ`
and the interchange of `C` with `Φ` (after Stay's `λ` at `(Z, W)` and `a•`'s naturality at `(C, U_Z, U_W)`), ending at `L•_I ⊙ (C ⊗ U_I) ⊙
(U_{A⊗A'} ⊗ Φ) ⊙ a•_{A⊗A',Z,W}`. Its one property is `pext_natural`: `pext` is natural in `Φ` — a 2-cell `θ : Φ ⟶ Φ'` before `pext Φ' C` is
`pext Φ C` followed by `U_{A⊗A'} ⊗ θ` — because `lunitInvTensor Z W` and `k6Gen C Z W` do not involve `Φ` (`whisker_exchange`) and the two
cells that do are natural in it (`lunitInvNat_natural`, `blockInterchange_natural_right`). This is what moves the whole `S`-extraction
through the `P`-extraction in one step (step (C) of the node), instead of transporting cell by cell through the box moves.
Source: Campbell–Ponto, proof of Proposition 6.11 (the coevaluation moves of Figure 6.14).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Pext

variable {Z W A A' : B} (Φ : unitObj B ⟶ Z ⊗ W) (C : unitObj B ⟶ A ⊗ A')

/-- The prefix extraction: `Φ ⊙ (L•_Z ⊗ 1_W) ⊙ ((C ⊗ U_Z) ⊗ 1_W) ≅ L•_I ⊙ (C ⊗ U_I) ⊙ (U_{A⊗A'} ⊗ Φ) ⊙ a•_{A⊗A',Z,W}` — Stay's `λ` at `(Z, W)`
(`lunitInvTensor`), the naturality of `L•` at the whole prefix `Φ`, `a•` past `C ⊗ U` (`k6Gen`), and the interchange of `C` with `Φ`
(`blockInterchange`); each cell under the factors before it, glued by `≪⊗≫`. -/
def pext :
    Φ ≫ (lunitInv Z ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≅
      lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ) ≫ assocInv (A ⊗ A') Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso Φ (whiskerRightIso (lunitInvTensor Z W) ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerRightIso (lunitInvNaturalityWeak Φ) (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ Φ) (k6Gen C Z W)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange C Φ) (assocInv (A ⊗ A') Z W)) ≪⊗≫
    Iso.refl _

/-- The hom form of `pext`, with the four cells and the associators of `⊙` written out. -/
theorem pext_hom :
    (pext Φ C).hom =
      Φ ◁ ((lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak Φ).hom ▷ (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ (α_ _ _ _).hom ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ Φ) ◁ (k6Gen C Z W).hom) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
        lunitInv (unitObj B) ◁ ((blockInterchange C Φ).hom ▷ assocInv (A ⊗ A') Z W) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).hom := by
  simp only [pext, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end Pext

section Natural

variable {Z W A A' : B} {Φ Φ' : unitObj B ⟶ Z ⊗ W} (θ : Φ ⟶ Φ') (C : unitObj B ⟶ A ⊗ A')

/-- The naturality cell of `L•` (in `lunitInvNaturalityWeak`'s form) is natural in its 1-cell (`lunitInvNat_natural`). -/
theorem lunitInvNaturalityWeak_natural :
    θ ▷ lunitInv (Z ⊗ W) ≫ (lunitInvNaturalityWeak Φ').hom =
      (lunitInvNaturalityWeak Φ).hom ≫ lunitInv (unitObj B) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) :=
  lunitInvNat_natural θ

/-- **`pext` is natural in its prefix**: `θ : Φ ⟶ Φ'` before `pext Φ' C` is `pext Φ C` followed by `U_{A⊗A'} ⊗ θ` under `L•_I ⊙ (C ⊗ U_I)`.
The cells `lunitInvTensor Z W` and `k6Gen C Z W` act on factors disjoint from `Φ` (`whisker_exchange`); the naturality of `L•` at `Φ` is
natural in `Φ` (`lunitInvNat_natural`) and so is the interchange of `C` with `Φ` (`blockInterchange_natural_right`). -/
theorem pext_natural :
    θ ▷ ((lunitInv Z ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ (pext Φ' C).hom =
      (pext Φ C).hom ≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ θ) ▷ assocInv (A ⊗ A') Z W)) := by
  rw [pext_hom, pext_hom]
  calc _ = Φ ◁ ((lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (θ ▷ lunitInv (Z ⊗ W) ≫ (lunitInvNaturalityWeak Φ').hom) ▷ (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫
          (α_ _ _ _).hom ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ Φ') ◁ (k6Gen C Z W).hom) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
          lunitInv (unitObj B) ◁ ((blockInterchange C Φ').hom ▷ assocInv (A ⊗ A') Z W) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).hom := by
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
        bicategory
    _ = Φ ◁ ((lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak Φ).hom ▷ (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ (α_ _ _ _).hom ≫
          lunitInv (unitObj B) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) ▷ (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫
              (𝟙 (unitObj B) ⊗ₘ Φ') ◁ (k6Gen C Z W).hom) ≫
          lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
          lunitInv (unitObj B) ◁ ((blockInterchange C Φ').hom ▷ assocInv (A ⊗ A') Z W) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).hom := by
        rw [lunitInvNaturalityWeak_natural]
        bicategory
    _ = Φ ◁ ((lunitInvTensor Z W).hom ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak Φ).hom ▷ (assocInv (unitObj B) Z W ≫ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ (α_ _ _ _).hom ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ Φ) ◁ (k6Gen C Z W).hom) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
          lunitInv (unitObj B) ◁
            (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) ▷ (C ⊗ₘ 𝟙 (Z ⊗ W)) ≫ (blockInterchange C Φ').hom) ▷
              assocInv (A ⊗ A') Z W) ≫
          lunitInv (unitObj B) ◁ (α_ _ _ _).hom := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [blockInterchange_natural_right]
        bicategory

end Natural


end Cattrace.MonoidalBicategory
