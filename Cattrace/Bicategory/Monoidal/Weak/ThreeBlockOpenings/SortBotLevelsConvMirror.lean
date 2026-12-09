import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels

/-!
# Sorting the bottom opening, upper side: the conversion `Conv° : W2a° ≅ T_G1°` (G1°'s right side, generic letters)

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4,
md5 aab8048c, §5), of bc's `SortBotLevelsConv` (5a0f677b), generated from the landed text (`gen/gen_all.py`: token-level mirror of bc's
text; the `Bx`-generic twins also obtained from `UpperLevels` (5aed4ff3) by letter substitution and checked identical). On su's base
`SortBotLevelsCoevGenMirror` (letters `cR cS cP eS eP M N tail`, words `boxNWordGenMirror` = W2a° and `nestedCoevTargetMirror` = T_G1°): the
structural isomorphism `nestedCoevConvMirror : boxNWordGenMirror ≅ nestedCoevTargetMirror` that G1°'s right side `coevPGenMirror ≪≫ coevSGenMirror
≪≫ boxNGenMirror ≪≫ nestedCoevConvMirror` ends with. Its cells, in bc's order mirrored: (i) the `P`-closing split (`tensorLeftComp₃⁻¹`); (ii) the
`S`-closing in the slot `(−) ⊗ U_{Bx}` read at the carried block `X° = P ⊗ Bx`, `Bx = P' ⊗ P` — the `Bx`-generic twins `slotCloseSplitGenMirror`,
`slotToCarriedGenMirror` of `UpperLevels.slotCloseSplitMirror`, `slotToCarriedMirror` (same text, `dP.dual ⊗ R` → `Bx`, `dS.ev` → `eS`, so the
instances `slotCloseSplitMirror_eq_gen`, `slotToCarriedMirror_eq_gen` are `rfl`) and `prefixRegroupNoFMirror` (`UpperLevels.prefixRegroupMirror`
without the `P`-closing `f'°`: `pentShiftRight`, the cancelled `(U ⊗ a•) ⊙ (U ⊗ a)`, `k16Gen`); (iii) the created `a_{R'⊗S,S'⊗P,Bx}` moved to the
front (`assocNat` at the boxes, `assocNat` at the coevaluations, `runitInvUnitSplit⁻¹`). Definitions and the two `rfl` instances only; the
structural identities relating `prefixRegroupNoFMirror` to `prefixRegroupMirror` (its first three cells) and `nestedCoevConvMirror` to
`omegaBotRebracketFrontMirror`'s renesting are the Renest part, as downstairs. Over `[MonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Twins

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx P S S' R' : B} (eS : S ⊗ S' ⟶ unitObj B)

/-- `UpperLevels.slotCloseSplitMirror` with the carried block `Bx` and the evaluation `eS` free: the closing word of the pair `S` at `P`, in the
slot `(U_{R'} ⊗ (−)) ⊗ U_{Bx}`, split into its three factors. Mirror of bc's `slotCloseSplitGen`. -/
def slotCloseSplitGenMirror :
    ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≅
      ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp R' (assocInv S S' P) ((eS ⊗ₘ 𝟙 P) ≫ lunit P)).symm
      (Iso.refl (𝟙 Bx))) ≪≫
    (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ≫ lunit P)) Bx).symm ≪≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx)
      ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp R' (eS ⊗ₘ 𝟙 P) (lunit P)).symm (Iso.refl (𝟙 Bx))) ≪≫
        (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) Bx).symm)

/-- `UpperLevels.slotToCarriedMirror` with `Bx`, `eS` free: the three slot cells of the `S`-closing read at the carried block `X° = P ⊗ Bx`
(`a_{R',−,Bx}` moved before them by `k8MirrorGen⁻¹` ×3, then inside `U_{R'} ⊗ (−)`: `pentagonInvPairMirror S S' P Bx` split into four,
`k6Gen eS P Bx` — the mirror of `k16Gen` — and `leftTwoUnitorAssocInv P Bx`). Mirror of bc's `slotToCarriedGen`. -/
def slotToCarriedGenMirror :
    ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Bx) ≫ assoc R' P Bx ≅
      assoc R' (S ⊗ (S' ⊗ P)) Bx ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ Bx)) :=
  Iso.refl _ ≪⊗≫
    -- `a` before `L_P`, before `E'_S ⊗ U_P`, before `a•_{S,S',P}`
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx)
      (whiskerLeftIso ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Bx)
        (k8MirrorGen R' (lunit P) Bx).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Bx)
      (whiskerRightIso (k8MirrorGen R' (eS ⊗ₘ 𝟙 P) Bx).symm
        (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx))) ≪⊗≫
    whiskerRightIso (k8MirrorGen R' (assocInv S S' P) Bx).symm
      ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx))) ≪⊗≫
    -- the pentagonator at the slot's `a•_{S,S',P}`, split into four factors inside `U_{R'} ⊗ (−)`
    whiskerLeftIso (assoc R' (S ⊗ (S' ⊗ P)) Bx)
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (pentagonInvPairMirror S S' P Bx)) ≪≫
          (tensorLeftComp R' (assoc S (S' ⊗ P) Bx)
            ((𝟙 S ⊗ₘ assoc S' P Bx) ≫ assocInv S S' (P ⊗ Bx) ≫
              assocInv (S ⊗ S') P Bx)).symm ≪≫
          whiskerLeftIso (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx)
            ((tensorLeftComp R' (𝟙 S ⊗ₘ assoc S' P Bx)
                (assocInv S S' (P ⊗ Bx) ≫ assocInv (S ⊗ S') P Bx)).symm ≪≫
              whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx))
                (tensorLeftComp R' (assocInv S S' (P ⊗ Bx)) (assocInv (S ⊗ S') P Bx)).symm))
        ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx)))) ≪⊗≫
    -- `a•_{S⊗S',P,Bx°} ⊙ ((E'_S ⊗ U_P) ⊗ U)` read as `(E'_S ⊗ U_{X°}) ⊙ a•_{I,P,Bx°}`
    whiskerLeftIso (assoc R' (S ⊗ (S' ⊗ P)) Bx)
      (whiskerLeftIso (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx)
        (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx))
          (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx))
            (whiskerRightIso
              (tensorLeftComp R' (assocInv (S ⊗ S') P Bx) ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx) ≪≫
                (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (k6Gen eS P Bx)) ≪≫
                (tensorLeftComp R' (eS ⊗ₘ 𝟙 (P ⊗ Bx)) (assocInv (unitObj B) P Bx)).symm)
              (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx)))))) ≪⊗≫
    -- the triangle: `a•_{I,P,Bx°} ⊙ (L_P ⊗ U)` is `L_{X°}`
    whiskerLeftIso (assoc R' (S ⊗ (S' ⊗ P)) Bx)
      (whiskerLeftIso (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx)
        (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx))
          (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx))
            (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx)))
              (tensorLeftComp R' (assocInv (unitObj B) P Bx) (lunit P ⊗ₘ 𝟙 Bx) ≪≫
                (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (leftTwoUnitorAssocInv P Bx))))))) ≪⊗≫
    Iso.refl _

/-- `UpperLevels.prefixRegroupMirror` without the `P`-closing: the associators before the `S`-closing regrouped to the bottom-aligned form —
`pentShiftRight R' S (S'⊗P) Bx`, the cancelled `(U ⊗ a•_{S,By,Bx}) ⊙ (U ⊗ a_{S,By,Bx})`, then `a_{R',S,By⊗Bx}` past `U_S ⊗ a_{S',P,Bx}` (`k16Gen`,
the mirror of `k6Gen`). Mirror of bc's `prefixRegroupNoF`. -/
def prefixRegroupNoFMirror :
    (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) ≫ assoc R' (S ⊗ (S' ⊗ P)) Bx ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)) ≅
      assoc (R' ⊗ S) (S' ⊗ P) Bx ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P Bx) ≫ assoc R' S (S' ⊗ (P ⊗ Bx)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentShiftRight R' S (S' ⊗ P) Bx) ((𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) (S' ⊗ P) Bx) (whiskerLeftIso (assoc R' S ((S' ⊗ P) ⊗ Bx)) (whiskerRightIso (tensorLeftComp R' (assocInv S (S' ⊗ P) Bx) (assoc S (S' ⊗ P) Bx) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (assocCounit S (S' ⊗ P) Bx)) ≪≫ (tensorFun B).mapId (R', S ⊗ ((S' ⊗ P) ⊗ Bx))) (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) (S' ⊗ P) Bx) (k16Gen R' S (assoc S' P Bx)) ≪⊗≫
    Iso.refl _

end Twins

section Conv

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P)
  (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- **`Conv°`**: `W2a° ≅ T_G1°` — (i) the `P`-closing split, (ii) the `S`-closing read at the carried block `P ⊗ (P' ⊗ P)`
(`slotCloseSplitGenMirror`, `slotToCarriedGenMirror`, `prefixRegroupNoFMirror` at `Bx := P' ⊗ P`), (iii) the created `a` moved to the front
(`assocNat` at the boxes and at the coevaluations, `runitInvUnitSplit⁻¹`). The right side of G1° is
`coevPGenMirror ≪≫ coevSGenMirror ≪≫ boxNGenMirror ≪≫ nestedCoevConvMirror`. Mirror of bc's `nestedCoevConv`. -/
def nestedCoevConvMirror : boxNWordGenMirror cR cS cP eS eP M N tail ≅ nestedCoevTargetMirror cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    -- (i) the P-closing split
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerRightIso (tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)).symm tail))))))) ≪⊗≫
    -- (ii) the S-closing split in the slot, read at the carried block, the associators regrouped
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerRightIso (slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS) (assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerRightIso (slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerRightIso (prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    -- (iii) a to the front
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerRightIso (assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))) ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (assocNat cR cS cP) (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    whiskerRightIso runitInvUnitSplit.symm ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫
    Iso.refl _

end Conv

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- `UpperLevels.slotCloseSplitMirror` is the `Bx`-generic twin at `Bx := P' ⊗ R`, `eS := E'_S`. -/
theorem slotCloseSplitMirror_eq_gen :
    slotCloseSplitMirror dR dS dP = slotCloseSplitGenMirror (Bx := dP.dual ⊗ R) (R' := dR.dual) dS.ev := rfl

/-- `UpperLevels.slotToCarriedMirror` is the `Bx`-generic twin at `Bx := P' ⊗ R`, `eS := E'_S`. -/
theorem slotToCarriedMirror_eq_gen :
    slotToCarriedMirror dR dS dP = slotToCarriedGenMirror (Bx := dP.dual ⊗ R) (R' := dR.dual) dS.ev := rfl

end Cattrace.ShadowDatum
