import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHeadMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevMirror

/-!
# Sorting the bottom opening, upper side (open): `innerOpenMirror` in groups, `coevSAtMMirror` as `coevExtractMirror`, `omegaBotOpenMirror` flat

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror of bc's `SortBotLevelsOpen` (07031340),
generated token for token from the landed text by `gen/gen_parts.py`. `innerOpenMirror_eq`: `innerOpenMirror` in groups — the split (w1°), the
coevaluation extraction `coevExtractMirror dX.coev dY.coev M` ((k2°)–(k8°), whiskered by the closing factors of `Y` and `N`; the bridges
`k2Mirror_eq_k2MirrorGen`, `k3Mirror_eq_k3MirrorGen`, `k5Mirror_eq_runitInvNaturalityWeak`, `k6Mirror_eq_k16Gen`, `k8Mirror_eq_k8MirrorGen`),
then (w9°)–(w12°), the join and the merge. `coevSAtMMirror_eq_extract`: part 1°'s `coevSAtMMirror` is `coevExtractMirror dR.coev dS.coev M`
whiskered by the untouched suffix. `omegaBotOpenMirror_hom`: `omegaBotOpenMirror` flat, with `innerOpenMirror` in its grouped shape inside the
slot `C'_R ⊗ (−)` (B5° → B6°).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {X Y Z : B}
  (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- Mirror of `innerOpen_eq` (`SortBotLevelsOpen`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `innerOpenMirrorMirror` in groups: the split (w1Mirror), the coevaluation extraction `coevExtractMirror dX.coev dY.coev M` ((k2°)–(k8°), whiskered by the closing
factors of `Y` and `N`), then (w9Mirror)–(w12Mirror), the join and the merge, every cell verbatim. -/
theorem innerOpenMirror_eq :
    innerOpenMirror dX dY M N =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso dX.coev (w1Mirror dX dY M N) ≪⊗≫
      whiskerRightIso (coevExtractMirror dX.coev dY.coev M) ((𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev) (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y)) (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Y)) (whiskerLeftIso (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) (whiskerLeftIso (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) (w9Mirror dX N)))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev) (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y)) (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Y)) (whiskerLeftIso (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) (whiskerRightIso (w10Mirror dX dY N) (𝟙 dX.dual ⊗ₘ lunit Z)))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev) (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y)) (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Y)) (whiskerRightIso (w11Mirror dX dY N) ((𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫ (𝟙 dX.dual ⊗ₘ lunit Z)))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev) (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y)) (whiskerRightIso (w12Mirror dX dY N) ((𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Z) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫ (𝟙 dX.dual ⊗ₘ lunit Z))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev) (whiskerRightIso (blockUnitMerge (𝟙 dX.dual ⊗ₘ M) (𝟙 dY.dual ⊗ₘ N)) (assoc dX.dual Y (dY.dual ⊗ Z) ≫ (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Z) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫ (𝟙 dX.dual ⊗ₘ lunit Z)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev) (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ (𝟙 dY.dual ⊗ₘ N)) (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Z)) (tensorLeftComp₃ dX.dual (assocInv Y dY.dual Z) (dY.ev ⊗ₘ 𝟙 Z) (lunit Z))))) ≪⊗≫
      Iso.refl _ :=
by
  ext
  simp only [innerOpenMirror, coevExtractMirror, k2Mirror_eq_k2MirrorGen, k3Mirror_eq_k3MirrorGen, k5Mirror_eq_runitInvNaturalityWeak, k6Mirror_eq_k16Gen, k8Mirror_eq_k8MirrorGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `coevSAtM_eq_extract` (`SortBotLevelsOpen`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Part 1's `coevSAtMMirror` ((k2°)–(k8°) of `kappaBotMirror` at `M`) is `coevExtractMirror dR.coev dS.coev M` whiskered by the untouched suffix
`(a•_S ⊗ 1) ⊙ ((E'_S ⊗ U) ⊗ 1) ⊙ (L_S ⊗ 1) ⊙ (G ⊗ 1) ⊙ b ⊙ E'_R`. -/
theorem coevSAtMMirror_eq_extract :
    coevSAtMMirror dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (coevExtractMirror dR.coev dS.coev M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫
      Iso.refl _ :=
by
  ext
  simp only [coevSAtMMirror, coevExtractMirror, k2Mirror_eq_k2MirrorGen, k3Mirror_eq_k3MirrorGen, k5Mirror_eq_runitInvNaturalityWeak, k6Mirror_eq_k16Gen, k8Mirror_eq_k8MirrorGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `omegaBotOpen_hom` (`SortBotLevelsOpen`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `omegaBotOpenMirrorMirror` flat, with `innerOpenMirrorMirror` in its grouped shape inside the slot `C'_R ⊗ (−)` (B5 → B6°). -/
theorem omegaBotOpenMirror_hom :
    (omegaBotOpenMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).symm (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId dR.coev dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl dR.coev) (Iso.refl (dS.coev ≫ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≪⊗≫ whiskerLeftIso dS.coev (w1Mirror dS dP N Q) ≪⊗≫ whiskerRightIso (coevExtractMirror dS.coev dP.coev N) ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ P)) (whiskerLeftIso (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) (whiskerLeftIso (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) (w9Mirror dS Q)))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ P)) (whiskerLeftIso (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) (whiskerRightIso (w10Mirror dS dP Q) (𝟙 dS.dual ⊗ₘ lunit R)))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ P)) (whiskerRightIso (w11Mirror dS dP Q) ((𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (w12Mirror dS dP Q) ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerRightIso (blockUnitMerge (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ R)) (tensorLeftComp₃ dS.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R))))) ≪⊗≫ Iso.refl (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))))) (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (tensorIdCompLeft dR.coev (runitInv (unitObj B)) ((dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId dR.coev (dS.coev ⊗ₘ dP.coev) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerRightIso ((tensorLeftComp (dR.dual ⊗ R) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm ≪≫ whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (tensorLeftComp (dR.dual ⊗ R) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).symm) (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerRightIso (blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerRightIso (blockInterchange (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R))) ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerRightIso (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))).hom ⊗≫
      𝟙 _ :=
by
  simp only [omegaBotOpenMirror, omegaBotOpenRestMirror, innerOpenMirror_eq, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.ShadowDatum
