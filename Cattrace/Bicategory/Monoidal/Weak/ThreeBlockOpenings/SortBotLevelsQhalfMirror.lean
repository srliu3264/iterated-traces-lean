import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevMirror

/-!
# Sorting the bottom opening, upper side: `QhalfMirror` — the bottom route from `T_G1°` to `B6°` (H-B°, the definition)

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5
aab8048c, §5), of hb's `SortBotLevelsQhalf` (b9a17647; bc's PLAN.md §7.2 (iv) step 1, BOXES_WORDS.md §1), generated token
for token from the landed text by `gen/gen_boxes.py`. After su's cut `nestedCoevLHSMirror : W1° ≅ T_G1°` (`SortBotLevelsCoevGenMirror`), the rest of the
bottom route of the upper three-block opening, from `T_G1° = nestedCoevTargetMirror` to `B6°` (`omegaBotOpenMirror`'s target), as ONE isomorphism,
every cell a landed generic mirror cell under the factors before it, glued by `≪⊗≫`: `qhalfGenMirror` (letters free, `[MonoidalBicategoryWeak B]`;
(α) the carried `S`-closing passes the four tail letters, `k9MirrorGen R' ℓ`, `k10MirrorGen R' eS ℓ`, `k11MirrorGen R' S S' ℓ`, `k12MirrorGen R' S S' ℓ`
×4; (γ) `Q` passes the `P`-closing letters and `a_{S',P,P'⊗P}` at the `LL` level — the slot sandwiches `tensorLeftComp ; ⊗.map₂ (𝟙 ×ₘ k*MirrorGen S' Q) ;
tensorLeftComp⁻¹` at the strand `Bz° = R' ⊗ S`, then the three `P`-closing letters re-merged into `f'° = blockCloseMirrorGen eP R` (`tensorLeftComp₃`,
lifted the same way); (δ) the `Q`-join into the `M`-joined box: `compTensorLeftId (1 ⊗ M) ((1 ⊗ N) ⊗ U_{P'P}) (1 ⊗ (1_{P'} ⊗ Q))` then
`blockUnitMerge (1_{S'} ⊗ N) (1_{P'} ⊗ Q)` in the second factor); target `qhalfTargetGenMirror` (`B6°` with the carried closing at `R` still
unevaluated); `QhalfMirror dR dS dP M N Q` (the instance): `qhalfGenMirror` at `(dR.coev, dS.coev, dP.coev, dS.ev, dP.ev, M, N, Q, b_{R',R} ⊙ E'_R)`
followed by (β) `evalTailUpper dR dS` under the six factors. The prose of the declaration docstrings is hb's read through the name dictionary.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gen

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P)
  (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R' ⊗ R ⟶ V)

/-- Mirror of `qhalfTargetGen` (`SortBotLevelsQhalf`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `B6°` before the evaluation of the carried closing, with free letters: the prefix `R•_I ⊙ (R•_I ⊗ U)`, the coevaluations `(C'_P ⊗ C'_S) ⊗ C'_R`, the
three boxes joined left-nested `((Q ⊗ 1_{P'}) ⊗ (1 ⊗ N_{S'})) ⊗ (1 ⊗ M_{R'})`, `a_{Bx,P,S'} ⊗ U_{Bz}`, the `P`-closing `(f' ⊗ 1_{S'}) ⊗ U_{Bz}` at
`R`, and the carried `S`-closing at `R`: `a_{R⊗S',S,R'} ⊙ (a_{R,S',S} ⊗ 1) ⊙ ((U_R ⊗ E'_S) ⊗ 1) ⊙ (R_R ⊗ 1) ⊙ tail'`. -/
abbrev qhalfTargetGenMirror :
    unitObj B ⟶
      V :=
  (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ (𝟙 P' ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')

/-- Mirror of `qhalfGen` (`SortBotLevelsQhalf`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`QhalfMirror`, generic** (BOXES_WORDS.md §1 (α), (γ), (δ)): `T_G1° ≅ B6°` before the evaluation of the closing. -/
def qhalfGenMirror :
    nestedCoevTargetMirror cR cS cP eS eP M N ((𝟙 R' ⊗ₘ Q) ≫ tail') ≅
      qhalfTargetGenMirror cR cS cP eS eP M N Q tail' :=
  Iso.refl _ ≪⊗≫
    -- k9MirrorGen at assoc P P' P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerRightIso (k9MirrorGen R' (assocInv P P' P)) ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q) ≫ tail'))))))))) ≪⊗≫
    -- k9MirrorGen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (whiskerRightIso (k9MirrorGen R' (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (lunit P)) ≫ (𝟙 R' ⊗ₘ Q) ≫ tail')))))))))) ≪⊗≫
    -- k9MirrorGen at runit P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k9MirrorGen R' (lunit P)) ((𝟙 R' ⊗ₘ Q) ≫ tail'))))))))))) ≪⊗≫
    -- k9MirrorGen at Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) (whiskerRightIso (k9MirrorGen R' Q) tail'))))))))))) ≪⊗≫
    -- k10MirrorGen at assoc P P' P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerRightIso (k10MirrorGen R' eS (assocInv P P' P)) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))) ≪⊗≫
    -- k10MirrorGen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (whiskerRightIso (k10MirrorGen R' eS (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))))) ≪⊗≫
    -- k10MirrorGen at runit P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k10MirrorGen R' eS (lunit P)) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))))) ≪⊗≫
    -- k10MirrorGen at Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) (whiskerRightIso (k10MirrorGen R' eS Q) ((𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))))))) ≪⊗≫
    -- k11MirrorGen at assoc P P' P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerRightIso (k11MirrorGen R' S S' (assocInv P P' P)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    -- k11MirrorGen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (whiskerRightIso (k11MirrorGen R' S S' (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (lunit P))) ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))) ≪⊗≫
    -- k11MirrorGen at runit P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) (whiskerRightIso (k11MirrorGen R' S S' (lunit P)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ Q)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))))) ≪⊗≫
    -- k11MirrorGen at Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) (whiskerRightIso (k11MirrorGen R' S S' Q) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))))) ≪⊗≫
    -- k12MirrorGen at assoc P P' P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerRightIso (k12MirrorGen R' S S' (assocInv P P' P)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))) ≪⊗≫
    -- k12MirrorGen at 𝟙 P ⊗ₘ eP
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerRightIso (k12MirrorGen R' S S' (eP ⊗ₘ 𝟙 P)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (lunit P)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    -- k12MirrorGen at runit P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k12MirrorGen R' S S' (lunit P)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ Q))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))) ≪⊗≫
    -- k12MirrorGen at Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) (whiskerRightIso (k12MirrorGen R' S S' Q) ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))))) ≪⊗≫
    -- (γ) Q past L_P at the RR level: k9MirrorGen Q S' in the slot (−) ⊗ 1_{Bz}
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ lunit P) (𝟙 S' ⊗ₘ Q) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k9MirrorGen S' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) (𝟙 S' ⊗ₘ lunit R)).symm) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))) ≪⊗≫
    -- Q past E'_P ⊗ U_P: k10MirrorGen eP Q S'
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)) (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k10MirrorGen S' eP Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    -- Q past a•_P: k11MirrorGen P' P Q S'
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' P) (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k11MirrorGen S' P P' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) (𝟙 S' ⊗ₘ assocInv P P' R)).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))) ≪⊗≫
    -- Q past a_{PP',P,S'}: k12MirrorGen P' P Q S'
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (assoc S' P (P' ⊗ P)) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k12MirrorGen S' P P' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q)) (assoc S' P (P' ⊗ R))).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))) ≪⊗≫
    -- the three P-closing letters re-merged into f' = blockCloseGen eP R at the RR level (tensorLeftComp₃, lifted)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) (whiskerRightIso (tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)))) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    -- (δ) the Q-join into the M-joined box: compTensorLeftId then blockUnitMerge (Q ⊗ 1_{P'}) (1 ⊗ N_{S'}) in the first factor
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (compTensorLeftId (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R' ⊗ₘ M)) (blockUnitMerge (𝟙 S' ⊗ₘ N) (𝟙 P' ⊗ₘ Q)))) ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))) ≪⊗≫
    Iso.refl _

end Gen

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `Qhalf` (`SortBotLevelsQhalf`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`QhalfMirror`** (BOXES_WORDS.md §1): the bottom route from `T_G1°` to `B6°` (`omegaBotOpenMirrorMirror`'s target) — `qhalfGenMirror` at the route's letters, then
(β) `evalTailUpper dR dS` at the carried closing, now at `R`, under the six factors before it. -/
def QhalfMirror :
    nestedCoevTargetMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    qhalfGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev) ≪⊗≫
    -- (β) evalTailLower at the closing (now at R), under the six factors before it
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS)))))) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowDatum
