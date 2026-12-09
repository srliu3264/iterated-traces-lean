import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels

/-!
# Sorting the bottom opening: the conversion `Conv : W2a ≅ T_G1` (G1's right side, generic letters)

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §2 (G3), the lead's order of 14:4xZ). On lv's landed base
`SortBotLevelsCoevGen` (letters `cR cS cP eS eP M N tail`, words `boxNWordGen` = W2a and `nestedCoevTarget` = T_G1): the structural
isomorphism `nestedCoevConv : boxNWordGen ≅ nestedCoevTarget` that G1's right side `coevPGen ≪≫ coevSGen ≪≫ boxNGen ≪≫ nestedCoevConv`
ends with. Its cells, in lv's order: (i) the `P`-closing split (`tensorRightComp₃⁻¹`); (ii) the `S`-closing in the slot `U_{Bx} ⊗ (−)` read at the
carried block `X = Bx ⊗ P`, `Bx = P ⊗ P'` — the `Bx`-generic twins `slotCloseSplitGen`, `slotToCarriedGen` of bc's `LowerLevels.slotCloseSplit`,
`slotToCarried` (same text, `R ⊗ P'` → `Bx`, `dS.ev` → `eS`) and `prefixRegroupNoF` (bc's `prefixRegroup` without the `P`-closing `f'`:
`pentShiftLeft`, the cancelled `(a ⊗ U) ⊙ (a• ⊗ U)`, `k6Gen`); (iii) the created `a•_{Bx,P⊗S',S⊗R'}` moved to the front (`assocInvNat` at the
boxes, `assocInvNat` at the coevaluations, `lunitInvUnitSplit⁻¹`). Definition only; the structural identities relating it to the landed
`LowerLevels` cells (instances at `Bx := R ⊗ P'`) and to `omegaBotRebracketFront`'s renesting are the Renest part. Over `[MonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Twins

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx P S S' R' : B} (eS : S' ⊗ S ⟶ unitObj B)

/-- `LowerLevels.slotCloseSplit` with the carried block `Bx` and the evaluation `eS` free: the closing word of the pair `S` at `P`, in the
slot `U_{Bx} ⊗ ((−) ⊗ U_{R'})`, split into its three factors. -/
def slotCloseSplitGen :
    (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≅
      (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫
        (𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx ⊗ₘ (runit P ⊗ₘ 𝟙 R')) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Bx))
      (tensorRightComp (assoc P S' S) ((𝟙 P ⊗ₘ eS) ≫ runit P) R').symm) ≪≫
    (tensorLeftComp Bx (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ≫ runit P) ⊗ₘ 𝟙 R')).symm ≪≫
    whiskerLeftIso (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R'))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Bx))
          (tensorRightComp (𝟙 P ⊗ₘ eS) (runit P) R').symm) ≪≫
        (tensorLeftComp Bx ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).symm)

/-- `LowerLevels.slotToCarried` with `Bx`, `eS` free: the three slot cells of the `S`-closing read at the carried block `X = Bx ⊗ P`. -/
def slotToCarriedGen :
    (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Bx ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≅
      assocInv Bx ((P ⊗ S') ⊗ S) R' ≫
        (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫
        (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫
        (runit (Bx ⊗ P) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    -- a• before `R_P`, before `U_P ⊗ E'_S`, before `a_{P,S',S}`
    whiskerLeftIso (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (𝟙 Bx ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R'))
        (k8Gen Bx (runit P) R').symm) ≪⊗≫
    whiskerLeftIso (𝟙 Bx ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R'))
      (whiskerRightIso (k8Gen Bx (𝟙 P ⊗ₘ eS) R').symm
        ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerRightIso (k8Gen Bx (assoc P S' S) R').symm
      (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- the pentagonator at the slot's `a_{P,S',S}`, split into four factors under `− ⊗ U_{R'}`
    whiskerLeftIso (assocInv Bx ((P ⊗ S') ⊗ S) R')
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (pentagonInvPair Bx P S' S) (Iso.refl (𝟙 R'))) ≪≫
          (tensorRightComp (assocInv Bx (P ⊗ S') S)
            ((assocInv Bx P S' ⊗ₘ 𝟙 S) ≫ assoc (Bx ⊗ P) S' S ≫
              assoc Bx P (S' ⊗ S)) R').symm ≪≫
          whiskerLeftIso (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R')
            ((tensorRightComp (assocInv Bx P S' ⊗ₘ 𝟙 S)
                (assoc (Bx ⊗ P) S' S ≫ assoc Bx P (S' ⊗ S)) R').symm ≪≫
              whiskerLeftIso ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')
                (tensorRightComp (assoc (Bx ⊗ P) S' S) (assoc Bx P (S' ⊗ S)) R').symm))
        (((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R'))) ≪⊗≫
    -- `a_{Bx,P,S'⊗S} ⊙ (U_{Bx} ⊗ (U_P ⊗ E'_S))` read as `(U_X ⊗ E'_S) ⊙ a_{Bx,P,I}`
    whiskerLeftIso (assocInv Bx ((P ⊗ S') ⊗ S) R')
      (whiskerLeftIso (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R')
        (whiskerLeftIso ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')
          (whiskerLeftIso (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R')
            (whiskerRightIso
              (tensorRightComp (assoc Bx P (S' ⊗ S)) (𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) R' ≪≫
                (tensorFun B).map₂Iso (Iso.prod (k16Gen Bx P eS) (Iso.refl (𝟙 R'))) ≪≫
                (tensorRightComp (𝟙 (Bx ⊗ P) ⊗ₘ eS) (assoc Bx P (unitObj B)) R').symm)
              ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R'))))) ≪⊗≫
    -- the triangle: `a_{Bx,P,I} ⊙ (U_{Bx} ⊗ R_P)` is `R_X`
    whiskerLeftIso (assocInv Bx ((P ⊗ S') ⊗ S) R')
      (whiskerLeftIso (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R')
        (whiskerLeftIso ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')
          (whiskerLeftIso (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R')
            (whiskerLeftIso ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')
              (tensorRightComp (assoc Bx P (unitObj B)) (𝟙 Bx ⊗ₘ runit P) R' ≪≫
                (tensorFun B).map₂Iso (Iso.prod (rightTwoUnitor Bx P).symm (Iso.refl (𝟙 R')))))))) ≪⊗≫
    Iso.refl _

/-- `LowerLevels.prefixRegroup` without the `P`-closing: the associators before the `S`-closing regrouped to the bottom-aligned form —
`pentShiftLeft Bx (P⊗S') S R'`, the cancelled `(a_{Bx,By,S} ⊗ U) ⊙ (a•_{Bx,By,S} ⊗ U)`, then `a•_{Bx⊗By,S,R'}` past `a•_{Bx,P,S'} ⊗ U_S` (`k6Gen`). -/
def prefixRegroupNoF :
    (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ assocInv Bx ((P ⊗ S') ⊗ S) R' ≫ (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫
        ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≅
      assocInv Bx (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((Bx ⊗ P) ⊗ S') S R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentShiftLeft Bx (P ⊗ S') S R')
      ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (assocInv Bx (P ⊗ S') (S ⊗ R'))
      (whiskerLeftIso (assocInv (Bx ⊗ (P ⊗ S')) S R')
        (whiskerRightIso
          (tensorRightComp (assoc Bx (P ⊗ S') S) (assocInv Bx (P ⊗ S') S) R' ≪≫
            (tensorFun B).map₂Iso (Iso.prod (assocUnit Bx (P ⊗ S') S).symm (Iso.refl (𝟙 R'))) ≪≫
            (tensorFun B).mapId ((Bx ⊗ (P ⊗ S')) ⊗ S, R'))
          ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (assocInv Bx (P ⊗ S') (S ⊗ R')) (k6Gen (assocInv Bx P S') S R') ≪⊗≫
    Iso.refl _

end Twins

section Conv

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- **`Conv`**: `W2a ≅ T_G1` — (i) the `P`-closing split, (ii) the `S`-closing read at the carried block `(P ⊗ P') ⊗ P`
(`slotCloseSplitGen`, `slotToCarriedGen`, `prefixRegroupNoF` at `Bx := P ⊗ P'`), (iii) the created `a•` moved to the front
(`assocInvNat` at the boxes and at the coevaluations, `lunitInvUnitSplit⁻¹`). The right side of G1 is
`coevPGen ≪≫ coevSGen ≪≫ boxNGen ≪≫ nestedCoevConv`. -/
def nestedCoevConv : boxNWordGen cR cS cP eS eP M N tail ≅ nestedCoevTarget cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    -- (i) the P-closing split
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ (cS ⊗ₘ cR)) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) (whiskerLeftIso (assocInv (P ⊗ P') P R') (whiskerRightIso (tensorRightComp₃ (assoc P P' P) (𝟙 P ⊗ₘ eP) (runit P) R').symm tail))))))) ≪⊗≫
    -- (ii) the S-closing split in the slot, read at the carried block, the associators regrouped
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ (cS ⊗ₘ cR)) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') (whiskerRightIso (slotCloseSplitGen (Bx := P ⊗ P') (R' := R') eS) (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ (cS ⊗ₘ cR)) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') (whiskerRightIso (slotToCarriedGen (Bx := P ⊗ P') (R' := R') eS) ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ (cS ⊗ₘ cR)) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (prefixRegroupNoF (Bx := P ⊗ P') (P := P) (S := S) (S' := S') (R' := R')) ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- (iii) a• to the front
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ (cS ⊗ₘ cR)) (whiskerRightIso (assocInvNat (𝟙 (P ⊗ P')) (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')) ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerRightIso (assocInvNat cP cS cR) (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    whiskerRightIso lunitInvUnitSplit.symm
      (((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫
        assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫
    Iso.refl _

end Conv

end Cattrace.MonoidalBicategory
