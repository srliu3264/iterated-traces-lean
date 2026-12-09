import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The prefix extraction `pextMirror` and its naturality in the prefix (brick (A°)/(C°) of G1°)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su), steps (A°) and (C°): the mirror, under the design's dictionary
(CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's `SortBotLevelsCoevPext` (4d6eeb57), generated from the landed
text by `gen/gen_lv.py` (statements, the Iso body and the proofs by the token mirror). `pextMirror Φ C` passes `1_W ⊗ R•_Z` and `1_W ⊗ (U_Z ⊗ C)`
to the front of the whole prefix `Φ : I ⟶ W ⊗ Z` by the naturality of `R•` at `Φ` and the interchange of `C` with `Φ` (after the mirror of Stay's `λ`
at `(W, Z)` and `a`'s naturality at `(U_W, U_Z, C)`), ending at `R•_I ⊙ (U_I ⊗ C) ⊙ (Φ ⊗ U_{A'⊗A}) ⊙ a_{W,Z,A'⊗A}`; `pextMirror_natural`: a 2-cell
`θ : Φ ⟶ Φ'` before `pextMirror Φ' C` is `pextMirror Φ C` followed by `θ ⊗ U_{A'⊗A}` (the cells not involving `Φ` by `whisker_exchange`, the two
that do by `runitInvNat_natural_direct` and the naturality of the interchange in its first argument, inverse form). The interchange cell of the
mirror is `(blockInterchange Φ C).symm`, so its naturality is the inverse form of `blockInterchange_natural_left`, derived here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section InvNatural

variable {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y')

/-- The inverse form of `blockInterchange_natural_left`: the interchange cell `(blockInterchange f g).inv : (f ⊗ U) ⊙ (U ⊗ g) ⟶ (U ⊗ g) ⊙ (f ⊗ U)`
is natural in its first argument. The naturality of the mirror's interchange cell `(blockInterchange Φ C).symm` in the prefix `Φ`. -/
theorem blockInterchange_inv_natural_left_weak :
    (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g) ≫ (blockInterchange f' g).inv =
      (blockInterchange f g).inv ≫ (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (blockInterchange_natural_left φ g).symm

end InvNatural

section Pext

variable {Z W A A' : B} (Φ : unitObj B ⟶ W ⊗ Z) (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `pext` (`SortBotLevelsCoevPext`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix extraction: `Φ ⊙ (L•_Z ⊗ 1_W) ⊙ ((C ⊗ U_Z) ⊗ 1_W) ≅ R•_I ⊙ (C ⊗ U_I) ⊙ (U_{A⊗A'} ⊗ Φ) ⊙ a_{A⊗A',Z,W}` — Stay's `λ` at `(Z, W)`
(`runitInvTensor`), the naturality of `L•` at the whole prefix `Φ`, `a` past `C ⊗ U` (`k16Gen`), and the interchange of `C` with `Φ`
(`blockInterchange`); each cell under the factors before it, glued by `≪⊗≫`. -/
def pextMirror :
    Φ ≫ (𝟙 W ⊗ₘ runitInv Z) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Z (A' ⊗ A) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso Φ (whiskerRightIso (runitInvTensor W Z) (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≪⊗≫
    whiskerRightIso (runitInvNaturalityWeak Φ) (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (Φ ⊗ₘ 𝟙 (unitObj B)) (k16Gen W Z C)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockInterchange Φ C).symm (assoc W Z (A' ⊗ A))) ≪⊗≫
    Iso.refl _

/-- Mirror of `pext_hom` (`SortBotLevelsCoevPext`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The hom form of `pextMirror`, with the four cells and the associators of `⊙` written out. -/
theorem pextMirror_hom :
    (pextMirror Φ C).hom =
      Φ ◁ ((runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak Φ).hom ▷ (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((Φ ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W Z C).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((blockInterchange Φ C).inv ▷ assoc W Z (A' ⊗ A)) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).hom := by
  simp only [pextMirror, bicategoricalIsoComp, Iso.symm_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

end Pext

section Natural

variable {Z W A A' : B} {Φ Φ' : unitObj B ⟶ W ⊗ Z} (θ : Φ ⟶ Φ') (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `lunitInvNaturalityWeak_natural` (`SortBotLevelsCoevPext`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The naturality cell of `L•` (in `runitInvNaturalityWeak`'s form) is natural in its 1-cell (`runitInvNat_natural_direct`). -/
theorem runitInvNaturalityWeak_natural :
    θ ▷ runitInv (W ⊗ Z) ≫ (runitInvNaturalityWeak Φ').hom =
      (runitInvNaturalityWeak Φ).hom ≫ runitInv (unitObj B) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) :=
  runitInvNat_natural_direct θ

/-- Mirror of `pext_natural` (`SortBotLevelsCoevPext`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`pextMirror` is natural in its prefix**: `θ : Φ ⟶ Φ'` before `pextMirror Φ' C` is `pextMirror Φ C` followed by `U_{A⊗A'} ⊗ θ` under `R•_I ⊙ (C ⊗ U_I)`.
The cells `runitInvTensor Z W` and `k16Gen C Z W` act on factors disjoint from `Φ` (`whisker_exchange`); the naturality of `L•` at `Φ` is
natural in `Φ` (`runitInvNat_natural_direct`) and so is the interchange of `C` with `Φ` (`blockInterchange_inv_natural_left_weak`). -/
theorem pextMirror_natural :
    θ ▷ ((𝟙 W ⊗ₘ runitInv Z) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (pextMirror Φ' C).hom =
      (pextMirror Φ C).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ▷ assoc W Z (A' ⊗ A))) := by
  rw [pextMirror_hom, pextMirror_hom]
  calc _ = Φ ◁ ((runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (θ ▷ runitInv (W ⊗ Z) ≫ (runitInvNaturalityWeak Φ').hom) ▷ (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((Φ' ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W Z C).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((blockInterchange Φ' C).inv ▷ assoc W Z (A' ⊗ A)) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).hom := by

        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
        bicategory
    _ = Φ ◁ ((runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak Φ).hom ▷ (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (Φ' ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W Z C).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((blockInterchange Φ' C).inv ▷ assoc W Z (A' ⊗ A)) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).hom := by

        rw [runitInvNaturalityWeak_natural]
        bicategory
    _ = Φ ◁ ((runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ Φ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak Φ).hom ▷ (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((Φ ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W Z C).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ (((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ (𝟙 (W ⊗ Z) ⊗ₘ C) ≫ (blockInterchange Φ' C).inv) ▷ assoc W Z (A' ⊗ A)) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).hom := by

        rw [← whisker_exchange]
        bicategory
    _ = _ := by

        rw [blockInterchange_inv_natural_left_weak]
        bicategory

end Natural

end Cattrace.MonoidalBicategory
