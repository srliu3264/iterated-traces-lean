import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHeadMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotBoxDecompMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsFlat

/-!
# Sorting the bottom opening, upper side, part 2° (flat): the composite box decomposed, the merge cancelled

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror of bc's `SortBotLevelsFlat` (49a16a74),
generated token for token from the landed text by `gen/gen_parts.py` (the generic `whisker_cancel₃/₂/₁` cited from `SortBotLevelsFlat`). Part 1°
left the head of the left side as `mergeGUnderMirror⁻¹ ; coevSAtMMirror ; boxGUnderMirror ; k13UnderMirror ; tailUnderMirror`. Here, at the hom
level: `qMovesMirror_at_box_hom` (`qMovesMirror dR dS G` at the composite box is su's S2° decomposition `SortBotBoxDecompMirror`: the split of
`1 ⊗ G` into `(N, T_P, Q)` at `R'` (`splitPairWMirror`), the four flat cells `k9FlatPairMirror⁻¹ … k12FlatPairMirror⁻¹`, the merge
`splitPairLLMirror S' (R'⊗S)⁻¹` at the strand `S'`; the three intermediate merge/split pairs cancel); `coevSPrefixMirror`,
`coevSAtMMirror_hom_prefix` ((k2°)–(k8°) at `M` act on the prefix alone); `w1MirrorGen_inv_comp_splitPairWMirror` (the merge `w1MirrorGen⁻¹`
followed by the split is the structural `flatPairInvMirror`, by `w1MirrorGen_hom_eq`); `head_flat_hom_mirror` (the head of the left side with the
merge exchanged past `coevSPrefixMirror` and cancelled against the split). Every cell is a landed cell; the glue is `⊗≫`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `flatPairInv` (`SortBotLevelsFlat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse of su's `flatPairMirror` (the reassociation of the five `T`-factors after `1 ⊗ M`), written out. -/
abbrev flatPairInvMirror (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (𝟙 W ⊗ₘ M) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫ (𝟙 W ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ N) ⟶
      (𝟙 W ⊗ₘ M) ≫ (triFiveMirror W dY ≫ (𝟙 W ⊗ₘ N)) :=
  (𝟙 W ⊗ₘ M) ◁ ((𝟙 W ⊗ₘ runitInv Y) ◁ ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ◁ ((𝟙 W ⊗ₘ assocInv Y dY.dual Y) ◁ (α_ (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (𝟙 W ⊗ₘ N)).inv ≫ (α_ (𝟙 W ⊗ₘ assocInv Y dY.dual Y) ((𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (𝟙 W ⊗ₘ N)).inv) ≫ (α_ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ((𝟙 W ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (𝟙 W ⊗ₘ N)).inv) ≫ (α_ (𝟙 W ⊗ₘ runitInv Y) ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫ (𝟙 W ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (𝟙 W ⊗ₘ N)).inv)

/-- Mirror of `w1Gen_inv_comp_splitPairW` (`SortBotLevelsFlat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `w1MirrorGen⁻¹` (the merge of the seven factors into the box) followed by su's split at the pair word is the structural `flatPairInvMirror`. -/
theorem w1MirrorGen_inv_comp_splitPairWMirror (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (w1MirrorGen W dY M N).inv ≫ (splitPairWMirror W dY M N).hom =
      flatPairInvMirror W dY M N :=
by
  rw [Iso.inv_comp_eq, w1MirrorGen_hom_eq]
  simp only [flatPairMirror, flattenFive, flatPairInvMirror]
  bicategory

/-- Mirror of `qMoves_at_box_hom` (`SortBotLevelsFlat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). su's `qMovesMirror` at the composite box `G`, flat: su's S2 decomposition with the three intermediate merge/split pairs cancelled. -/
theorem qMovesMirror_at_box_hom :
    (qMovesMirror dR dS (N ≫ (dP.T ≫ Q))).hom =
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ ((splitPairWMirror dR.dual dP N Q).hom ▷ (braid dR.dual R ≫ dR.ev))))) ⊗≫
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev)))) ⊗≫
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ⊗≫
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
      (k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) :=
by
  simp only [qMovesMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  rw [k9Mirror_at_box, k10Mirror_at_box, k11Mirror_at_box, k12Mirror_at_box]
  calc _ = assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ ((splitPairWMirror dR.dual dP N Q).hom ▷ (braid dR.dual R ≫ dR.ev))))) ⊗≫
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev)))) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((splitPairLLMirror (unitObj B) dR.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((splitPairLLMirror (unitObj B) dR.dual dP N Q).hom ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((splitPairLLMirror (S ⊗ dS.dual) dR.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≫ assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((splitPairLLMirror (S ⊗ dS.dual) dR.dual dP N Q).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ S) ◁ ((splitPairLLLMirror dS.dual S dR.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ≫ assoc dR.dual S (dS.dual ⊗ S) ◁ ((splitPairLLLMirror dS.dual S dR.dual dP N Q).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ⊗≫
      (k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) := by
        bicategory
    _ = _ := by
        rw [whisker_cancel₃, whisker_cancel₂, whisker_cancel₁]
        bicategory

/-- Mirror of `coevSPrefix` (`SortBotLevelsFlat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k2°)–(k8°) of `kappaBotMirror` on the prefix `C'_R ⊙ (1⊗M) ⊙ (R•_S⊗1) ⊙ ((C'_S⊗U)⊗1) ⊙ (a⊗1) ⊙ (1⊗(E'_S⊗U)) ⊙ (1⊗L_S)` alone (the suffix
`(1⊗G) ⊙ b ⊙ E'_R` of `coevSAtMMirror` dropped): `B1°-prefix ≅ B2-prefix`. -/
def coevSPrefixMirror :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≅
      runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S))) ≪⊗≫
    whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dS) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev) (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (k8Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)))) ≪⊗≫
    Iso.refl _

/-- Mirror of `coevSAtM_hom_prefix` (`SortBotLevelsFlat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `coevSAtMMirror` is `coevSPrefixMirror` whiskered by the untouched suffix. -/
theorem coevSAtMMirror_hom_prefix :
    (coevSAtMMirror dR dS dP M N Q).hom =
      𝟙 (dR.coev ≫ ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (coevSPrefixMirror dR dS M).hom ▷ ((𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev) :=
by
  simp only [coevSAtMMirror, coevSPrefixMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- Mirror of `head_flat_hom` (`SortBotLevelsFlat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The head of the left side (part 1), flat: the merge `w1MirrorGen⁻¹` exchanged past `coevSPrefixMirror` and cancelled against su's split,
the four flat `S`-closing cells at the pieces `(N, T_P, Q)`, the merge at `S'`, then `k13UnderMirror`, `tailUnderMirror`. -/
theorem head_flat_hom_mirror :
    ((mergeGUnderMirror dR dS dP M N Q ≪⊗≫ Iso.refl _).symm ≪≫ (Iso.refl _ ≪⊗≫ coevSAtMMirror dR dS dP M N Q ≪⊗≫ boxGUnderMirror dR dS dP M N Q ≪⊗≫ k13UnderMirror dR dS dP M N Q ≪⊗≫ tailUnderMirror dR dS dP M N Q ≪⊗≫ Iso.refl _)).hom =
      𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
      (coevSPrefixMirror dR dS M).hom ▷ ((𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      (k13UnderMirror dR dS dP M N Q).hom ⊗≫
      (tailUnderMirror dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBotMirror dR dS dP M N Q) :=
by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, mergeGUnderMirror, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, boxGUnderMirror, Category.id_comp, Category.comp_id, Category.assoc]
  rw [coevSAtMMirror_hom_prefix, qMovesMirror_at_box_hom]
  calc _ = 𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
      ((dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)) ◁ ((w1MirrorGen dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev)) ≫ (coevSPrefixMirror dR dS M).hom ▷ ((𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ ((splitPairWMirror dR.dual dP N Q).hom ▷ (braid dR.dual R ≫ dR.ev)))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      (k13UnderMirror dR dS dP M N Q).hom ⊗≫
      (tailUnderMirror dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBotMirror dR dS dP M N Q) := by
        bicategory
    _ = 𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
      ((coevSPrefixMirror dR dS M).hom ▷ (((𝟙 dR.dual ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ≫ (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)) ◁ ((w1MirrorGen dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ ((splitPairWMirror dR.dual dP N Q).hom ▷ (braid dR.dual R ≫ dR.ev)))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      (k13UnderMirror dR dS dP M N Q).hom ⊗≫
      (tailUnderMirror dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBotMirror dR dS dP M N Q) := by
        rw [whisker_exchange]
    _ = 𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
      (coevSPrefixMirror dR dS M).hom ▷ (((𝟙 dR.dual ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)) ◁ (((w1MirrorGen dR.dual dP N Q).inv ≫ (splitPairWMirror dR.dual dP N Q).hom) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      (k13UnderMirror dR dS dP M N Q).hom ⊗≫
      (tailUnderMirror dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBotMirror dR dS dP M N Q) := by
        bicategory
    _ = 𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
      (coevSPrefixMirror dR dS M).hom ▷ (((𝟙 dR.dual ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S)) ◁ (flatPairInvMirror dR.dual dP N Q ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
      (k13UnderMirror dR dS dP M N Q).hom ⊗≫
      (tailUnderMirror dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBotMirror dR dS dP M N Q) := by
        rw [w1MirrorGen_inv_comp_splitPairWMirror]
    _ = _ := by
        simp only [flatPairInvMirror]
        bicategory

end Cattrace.ShadowDatum
