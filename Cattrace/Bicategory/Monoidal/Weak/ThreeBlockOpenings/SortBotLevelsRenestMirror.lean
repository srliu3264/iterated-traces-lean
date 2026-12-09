import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsOpenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror

/-!
# Sorting the bottom opening, upper side (renest): the landed cells as their generic twins, the head through `coevExtractMirror`

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror of bc's `SortBotLevelsRenest` (3d86f5b1),
generated token for token from the landed text by `gen/gen_parts.py`. The two `rfl` instances `slotCloseSplitMirror_eq_gen`, `slotToCarriedMirror_eq_gen`
are already in `SortBotLevelsConvMirror` (not repeated). `prefixRegroupMirror_eq`: `UpperLevels.prefixRegroupMirror` = `prefixRegroupNoFMirror`
whiskered by the `P`-closing factor, then `k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)` (UpperLevels' own last cell; the token mirror of bc's
`k12Gen dS.dual S (blockClose dP R) dR.dual` is `k12MirrorGen dR.dual S dS.dual (blockCloseMirror dP R)`, the same cell by `rfl`).
`coevSPrefixMirror_hom_eq`, `head_flat_hom_extract_mirror`: the head of the left side through `coevExtractMirror`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `prefixRegroup_eq` (`SortBotLevelsRenest`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `LowerLevels.prefixRegroup` = `prefixRegroupNoFMirror` (under nothing, whiskered by the `P`-closing factor `((f' ⊗ 1_S') ⊗ 1_S) ⊗ 1_R'`)
followed by `k12MirrorGen` at `f' = blockCloseMirror dP R` (the `a_{Bx⊗By,S,R'}` past the `P`-closing). -/
theorem prefixRegroupMirror_eq :
    prefixRegroupMirror dR dS dP =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (prefixRegroupNoFMirror (Bx := dP.dual ⊗ R) (P := P) (S := S) (S' := dS.dual) (R' := dR.dual)) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≪⊗≫
      whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≪⊗≫
      Iso.refl _ :=
by
  ext
  simp only [prefixRegroupMirror, prefixRegroupNoFMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `coevSPrefix_hom_eq` (`SortBotLevelsRenest`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Part 2's `coevSPrefixMirror` is `coevExtractMirror dR.coev dS.coev M` whiskered by the three remaining `S`-closing factors. -/
theorem coevSPrefixMirror_hom_eq :
    (coevSPrefixMirror dR dS M).hom =
      𝟙 _ ⊗≫
      (coevExtractMirror dR.coev dS.coev M).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)) ⊗≫
      𝟙 _ :=
by
  simp only [coevSPrefixMirror, coevExtractMirror, k2Mirror_eq_k2MirrorGen, k3Mirror_eq_k3MirrorGen, k5Mirror_eq_runitInvNaturalityWeak, k6Mirror_eq_k16Gen, k8Mirror_eq_k8MirrorGen, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- Mirror of `head_flat_hom_extract` (`SortBotLevelsRenest`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `head_flat_hom_mirror` through `coevExtractMirror` (the Flat re-cut): the head of the left side is `coevExtractMirror dR.coev dS.coev M` whiskered by
`1⊗a_S ⊙ 1⊗(E'_S⊗U) ⊙ 1⊗L_S ⊙ (N, T_P, Q)⊙ b ⊙ E'_R`, then the four flat `S`-closing cells at the pieces, the merge at `S'`, `k13UnderMirror`, `tailUnderMirror`. -/
theorem head_flat_hom_extract_mirror :
    ((mergeGUnderMirror dR dS dP M N Q ≪⊗≫ Iso.refl _).symm ≪≫ (Iso.refl _ ≪⊗≫ coevSAtMMirror dR dS dP M N Q ≪⊗≫ boxGUnderMirror dR dS dP M N Q ≪⊗≫ k13UnderMirror dR dS dP M N Q ≪⊗≫ tailUnderMirror dR dS dP M N Q ≪⊗≫ Iso.refl _)).hom =
      𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
      (coevExtractMirror dR.coev dS.coev M).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      (k13UnderMirror dR dS dP M N Q).hom ⊗≫
      (tailUnderMirror dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBotMirror dR dS dP M N Q) :=
by
  rw [head_flat_hom_mirror, coevSPrefixMirror_hom_eq]
  simp only [bicategoricalComp]
  bicategory

end Cattrace.ShadowDatum
