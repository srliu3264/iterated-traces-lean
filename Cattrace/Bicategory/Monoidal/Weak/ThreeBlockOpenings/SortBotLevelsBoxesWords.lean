import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxQGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenest
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestJoin

/-!
# The Boxes identity (H-C), part 1: the generic words and twins, and the generic statement

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). With the letters free (`cR cS cP eS eP M N Q tail'`, as in
`SortBotLevelsBoxQGen` / `SortBotLevelsQhalf`): the carried `S`-closing `carriedCloseGen X`, the conversion `convSlotGen Bx` (the slot form of
the `S`-closing read at the carried block, i.e. `slotCloseSplitGen`, `slotToCarriedGen`, `prefixRegroupNoF` at `Bx` — the part of
`nestedCoevConv` that depends on the block), `boxPastCloseGen` (`LowerLevels.boxPastClose` with the letters free; rfl bridge), `convCanonGen`
(`evalCloseBotHead` without its `evalTailLower`: `convSlotGen (R ⊗ P')`, `boxPastCloseGen`, `k12Gen` at `f'`), the target word `w3ppGen`, and
the generic Boxes identity `boxesGen` is stated and proved in the sibling `SortBotLevelsBoxesCore`; the instance `boxes_identity` follows in `SortBotLevelsBoxes`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gen

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Closing

variable {S S' P P' : B} (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B)

/-- The carried `S`-closing at the block `X`: `a•_{X⊗S',S,R'} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ E'_S) ⊗ 1) ⊙ (R_X ⊗ 1) : (X ⊗ S') ⊗ (S ⊗ R') ⟶ X ⊗ R'`. -/
abbrev carriedCloseGen (X R' : B) : (X ⊗ S') ⊗ (S ⊗ R') ⟶ X ⊗ R' :=
  assocInv (X ⊗ S') S R' ≫ (assoc X S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit X ⊗ₘ 𝟙 R')

/-- The conversion of the `S`-closing from its slot form at the block `Bx` to the carried form: `slotCloseSplitGen`, `slotToCarriedGen`,
`prefixRegroupNoF` at `Bx` (the block-dependent part of `nestedCoevConv`, (ii)):
`(U_{Bx} ⊗ a•_{By,S,R'}) ⊙ (U_{Bx} ⊗ (f'_S ⊗ 1)) ⊙ a•_{Bx,P,R'} ≅ a•_{Bx,By,Bz} ⊙ (a•_{Bx,P,S'} ⊗ U_{Bz}) ⊙ carriedCloseGen (Bx ⊗ P)`. -/
def convSlotGen (Bx R' : B) :
    (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Bx ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv Bx P R' ≅
      assocInv Bx (P ⊗ S') (S ⊗ R') ≫ (assocInv Bx P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS (Bx ⊗ P) R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') (whiskerRightIso (slotCloseSplitGen (Bx := Bx) (R' := R') eS) (assocInv Bx P R')) ≪⊗≫
    whiskerLeftIso (𝟙 Bx ⊗ₘ assocInv (P ⊗ S') S R') (slotToCarriedGen (Bx := Bx) (R' := R') eS) ≪⊗≫
    whiskerRightIso (prefixRegroupNoF (Bx := Bx) (P := P) (S := S) (S' := S') (R' := R'))
      ((assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (Bx ⊗ P) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `LowerLevels.boxPastClose` with the letters free: the carried `S`-closing at `(R ⊗ P') ⊗ P` passes `f' = blockCloseGen eP R`
(`k9Gen`, `k10Gen eS`, `k11Gen S' S` at `f'`). -/
def boxPastCloseGen (R R' : B) :
    (assoc ((R ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((R ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((R ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫
        (blockCloseGen eP R ⊗ₘ 𝟙 R') ≅
      (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc ((R ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')
      (whiskerLeftIso ((𝟙 ((R ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') (k9Gen (blockCloseGen eP R) R')) ≪⊗≫
    whiskerLeftIso (assoc ((R ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')
      (whiskerRightIso (k10Gen eS (blockCloseGen eP R) R') (runit R ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerRightIso (k11Gen S' S (blockCloseGen eP R) R') (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

end Closing

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R ⊗ R' ⟶ V)

/-- The suffix of `boxWordGen` after the joined box: the closing part of W3. -/
abbrev closingSuffixGen : (R ⊗ P') ⊗ ((P ⊗ S') ⊗ (S ⊗ R')) ⟶ V :=
  (𝟙 (R ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (R ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ P') P R' ≫
    (blockCloseGen eP R ⊗ₘ 𝟙 R') ≫ tail'

/-- The suffix of W3' (the word before `omegaBotTail`) after the joined box, before the evaluation of the carried closing. -/
abbrev w3ppSuffixGen : (R ⊗ P') ⊗ ((P ⊗ S') ⊗ (S ⊗ R')) ⟶ V :=
  assocInv (R ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫
    ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail'

/-- W3' before the evaluation of the carried closing, with free letters (`qhalfTargetGen` renested). -/
abbrev w3ppGen : unitObj B ⟶ V :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (cP ⊗ₘ (cS ⊗ₘ cR)) ≫
    ((Q ⊗ₘ 𝟙 P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ w3ppSuffixGen eS eP tail'

/-- `evalCloseBotHead` without its `evalTailLower`, with the letters free: `convSlotGen (R ⊗ P')`, then `boxPastCloseGen`, then `k12Gen` at `f'`. -/
def convCanonGen : closingSuffixGen eS eP tail' ≅ w3ppSuffixGen eS eP tail' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (convSlotGen eS (R ⊗ P') R') ((blockCloseGen eP R ⊗ₘ 𝟙 R') ≫ tail') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ P') (P ⊗ S') (S ⊗ R')) (whiskerLeftIso (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))
      (whiskerLeftIso (assocInv (((R ⊗ P') ⊗ P) ⊗ S') S R') (whiskerRightIso (boxPastCloseGen eS eP R R') tail'))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ P') (P ⊗ S') (S ⊗ R')) (whiskerLeftIso (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))
      (whiskerRightIso (k12Gen S' S (blockCloseGen eP R) R')
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    Iso.refl _


end Gen

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- `LowerLevels.boxPastClose` is the generic twin at the route's letters. -/
theorem boxPastClose_eq_gen : boxPastClose dR dS dP = boxPastCloseGen dS.ev dP.ev R dR.dual := rfl

end Cattrace.ShadowDatum
