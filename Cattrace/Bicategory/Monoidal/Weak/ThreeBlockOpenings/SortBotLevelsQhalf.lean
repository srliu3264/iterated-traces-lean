import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoev

/-!
# Sorting the bottom opening: `Qhalf` — the bottom route from `T_G1` to `B6` (H-B, the definition)

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand hb; bc's PLAN.md §7.2 (iv) step 1, BOXES_WORDS.md §1). After lv's cut
`nestedCoevLHS : W1 ≅ T_G1` (`SortBotLevelsCoevGen`), the rest of the bottom route of the lower three-block opening, from `T_G1 =
nestedCoevTarget` to `B6` (`omegaBotOpen`'s target), as ONE isomorphism, every cell a landed generic cell under the factors before it,
glued by `≪⊗≫`:
* `qhalfGen` (letters free, `[MonoidalBicategoryWeak B]`): (α) the carried `S`-closing `a•_{X₀⊗S',S,R'} ⊙ (a_{X₀,S',S} ⊗ 1) ⊙ ((U_{X₀} ⊗ E'_S) ⊗ 1) ⊙
  (R_{X₀} ⊗ 1)` at `X₀ = (P ⊗ P') ⊗ P` passes the four tail letters `a_P, U_P ⊗ E'_P, R_P, Q`, row-major as the real route's flat cells
  `k9FlatPair⁻¹, …, k12FlatPair⁻¹` have them (`k9Gen ℓ R'` ×4, `k10Gen eS ℓ R'` ×4, `k11Gen S' S ℓ R'` ×4, `k12Gen S' S ℓ R'` ×4; the closing
  ends at `R`); (γ) `Q` passes the `P`-closing letters and `a•_{PP',P,S'}` at the `RR` level — the real route's `w9`–`w12 dS dP Q` inside the slot
  `(−) ⊗ C'_R` (`innerOpen`), lifted out: each is SB's slot sandwich `tensorRightComp ; ⊗.map₂ (k*Gen Q S' ×ₘ 𝟙) ; tensorRightComp⁻¹` at the
  strand `Bz = S ⊗ R'`; then the three `P`-closing letters are re-merged into `f' = blockCloseGen eP R` (`tensorRightComp₃`, lifted the same way);
  (δ) the `Q`-join into the `M`-joined box: `compTensorRightId (M ⊗ 1) (U_{PP'} ⊗ (N ⊗ 1)) ((Q ⊗ 1) ⊗ 1)` then `unitBlockMerge (Q ⊗ 1_{P'}) (N ⊗ 1_{S'})`
  in the first factor (the real route has the join inside the slot before `M` joins and `blockUnitMerge` after; `blockUnitMerge_natural_left`
  identifies the two — the restructuring theorem's business, not this definition's).
  Target `qhalfTargetGen`: `B6` with the carried closing at `R` still unevaluated, `… ⊙ ((f' ⊗ 1_{S'}) ⊗ U_{Bz}) ⊙ a•_{R⊗S',S,R'} ⊙ (a ⊗ 1) ⊙
  ((U_R ⊗ E'_S) ⊗ 1) ⊙ (R_R ⊗ 1) ⊙ tail'`.
* `Qhalf dR dS dP M N Q` (the instance, `Cattrace.ShadowDatum`): `qhalfGen` at `(dR.coev, dS.coev, dP.coev, dS.ev, dP.ev, M, N, Q, b_{R,R'} ⊙ E'_R)`
  followed by (β) `evalTailLower dR dS` under the six factors (Flat's `tailUnder` moved here): `nestedCoevTarget … (lowerTail dR Q) ≅ B6`,
  the type bc's Boxes identity consumes. (β) is not generic (`evalTailLower` is bound to the shadow data through `b_{R,R'} ⊙ E'_R`), so it is
  the last cell rather than the second as BOXES_WORDS §1 lists it; it is disjoint from (γ), (δ) (it acts on the closing, they act before it).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gen

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R ⊗ R' ⟶ V)

/-- `B6` before the evaluation of the carried closing, with free letters: the prefix `L•_I ⊙ (L•_I ⊗ U)`, the coevaluations `(C'_P ⊗ C'_S) ⊗ C'_R`, the
three boxes joined left-nested `((Q ⊗ 1_{P'}) ⊗ (N ⊗ 1_{S'})) ⊗ (M ⊗ 1_{R'})`, `a•_{Bx,P,S'} ⊗ U_{Bz}`, the `P`-closing `(f' ⊗ 1_{S'}) ⊗ U_{Bz}` at
`R`, and the carried `S`-closing at `R`: `a•_{R⊗S',S,R'} ⊙ (a_{R,S',S} ⊗ 1) ⊙ ((U_R ⊗ E'_S) ⊗ 1) ⊙ (R_R ⊗ 1) ⊙ tail'`. -/
abbrev qhalfTargetGen : unitObj B ⟶ V :=
  lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ (((Q ⊗ₘ 𝟙 P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'

/-- **`Qhalf`, generic** (BOXES_WORDS.md §1 (α), (γ), (δ)): `T_G1 ≅ B6` before the evaluation of the closing. -/
def qhalfGen : nestedCoevTarget cR cS cP eS eP M N ((Q ⊗ₘ 𝟙 R') ≫ tail') ≅ qhalfTargetGen cR cS cP eS eP M N Q tail' :=
  Iso.refl _ ≪⊗≫
    -- k9Gen at assoc P P' P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (assoc P P' P) R') (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail'))))))))) ≪⊗≫
    -- k9Gen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (𝟙 P ⊗ₘ eP) R') (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail')))))))))) ≪⊗≫
    -- k9Gen at runit P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (runit P) R') ((Q ⊗ₘ 𝟙 R') ≫ tail'))))))))))) ≪⊗≫
    -- k9Gen at Q
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (Q) R') (tail')))))))))))) ≪⊗≫
    -- k10Gen at assoc P P' P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (assoc P P' P) R') ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    -- k10Gen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (𝟙 P ⊗ₘ eP) R') ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))))) ≪⊗≫
    -- k10Gen at runit P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (runit P) R') (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))))) ≪⊗≫
    -- k10Gen at Q
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (Q) R') ((runit R ⊗ₘ 𝟙 R') ≫ tail'))))))))))) ≪⊗≫
    -- k11Gen at assoc P P' P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerRightIso (k11Gen S' S (assoc P P' P) R') ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    -- k11Gen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (𝟙 P ⊗ₘ eP) R') ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    -- k11Gen at runit P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (runit P) R') (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))))) ≪⊗≫
    -- k11Gen at Q
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (Q) R') (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))))) ≪⊗≫
    -- k12Gen at assoc P P' P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (assoc P P' P) R') (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    -- k12Gen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (𝟙 P ⊗ₘ eP) R') (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    -- k12Gen at runit P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (runit P) R') ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    -- k12Gen at Q
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (Q) R') ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))))) ≪⊗≫
    -- (γ) Q past R_P at the RR level: k9Gen Q S' in the slot (−) ⊗ 1_{Bz}
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (runit P ⊗ₘ 𝟙 S') (Q ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9Gen Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    -- Q past U_P ⊗ E'_P: k10Gen eP Q S'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10Gen eP Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    -- Q past a_P: k11Gen P' P Q S'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (assoc P P' P ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (assoc R P' P ⊗ₘ 𝟙 S') (S ⊗ R')).symm) ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    -- Q past a•_{PP',P,S'}: k12Gen P' P Q S'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorRightComp (assocInv (P ⊗ P') P S') (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) (assocInv (R ⊗ P') P S') (S ⊗ R')).symm) (((assoc R P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    -- the three P-closing letters re-merged into f' = blockCloseGen eP R at the RR level (tensorRightComp₃, lifted)
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S') (Iso.refl (𝟙 (S ⊗ R'))))) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    -- (δ) the Q-join into the M-joined box: compTensorRightId then unitBlockMerge (Q ⊗ 1_{P'}) (N ⊗ 1_{S'}) in the first factor
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (compTensorRightId (M ⊗ₘ 𝟙 R') (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (unitBlockMerge (Q ⊗ₘ 𝟙 P') (N ⊗ₘ 𝟙 S')) (Iso.refl (M ⊗ₘ 𝟙 R')))) ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    Iso.refl _

end Gen

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- **`Qhalf`** (BOXES_WORDS.md §1): the bottom route from `T_G1` to `B6` (`omegaBotOpen`'s target) — `qhalfGen` at the route's letters, then
(β) `evalTailLower dR dS` at the carried closing, now at `R`, under the six factors before it. -/
def Qhalf : nestedCoevTarget dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) ≅
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    qhalfGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev) ≪⊗≫
    -- (β) evalTailLower at the closing (now at R), under the six factors before it
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS)))))) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowDatum
