import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Lower
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# The level isomorphisms of the canonical lower opening (part module of `def_three_block_canonical_forms`)

DAG node `def_three_block_canonical_forms`, `lean.parts` (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.3 §2.1; record
`coord/changes/three_block_canonical_defs.md` note (xv)): the genuine isomorphisms between the level words of
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Lower` — `splitIso : closedForm ≅ splitWord` (W0 → W1), `coevLevel : splitWord ≅ coevWord`
(W1 → W2), `boxLevel : coevWord ≅ boxWord` (W2 → W3), `evalLevelTop/Bot : boxWord ≅ evalWordTop/Bot` (W3 → W4/W4') — and the canonical openings
`canonicalOpen := splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelTop ≪≫ assemblyTop`, `canonicalOpenBot` with the bottom evaluation order.
Every cell is one of the landed cells of `ShadowRearrangement` (k1-k20), `ShadowThreeBlockOpeningCells` (w1-w13, `innerOpen`, `closeOpen`,
`strandShift*`) or the toolkit `Weak/ThreeBlockCells/`, taken at the FACTORS of the right-nested words and glued by `≪⊗≫` (the coherence of
`⊙`), as `kappaLower` and `omegaTop` glue theirs. Over `[SymmetricMonoidalBicategoryWeak B]`, at `j = 1`. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111); steps S1-S3 of `lem_shadow_three_block_openings_agree_lower_weak`.

## Gluing (the design fixes the cell lists, this file the gluing; the lead's Q6: RIGHT-NESTED)

Every word is right-nested (`≫` is `infixr`), every cell is placed by `whiskerLeftIso p₁ (… (whiskerLeftIso pₖ (whiskerRightIso c suffix)))` with
the factors before it as `p₁ … pₖ` ONE AT A TIME (never a composite prefix) and everything after it as ONE suffix, and consecutive cells are
glued by `≪⊗≫` (`bicategoricalIsoComp`), which supplies the associators of `⊙` between the nestings the two whiskerings leave — exactly as
`kappaLower` and `omegaTopTail` glue theirs; a trailing `Iso.refl _` lets `≪⊗≫` end at the stated right-nested target. Iso by iso:
* `splitIso`: `eqToIso (shadowFunctor_lower_obj …)` (Sh_R unfolded: `C'_R ⊙ (box ⊗ 1) ⊙ b ⊙ E'_R`), then `k1 dR dP (M ⊙ T_S ⊙ N) Q` under `C'_R`
  with suffix `b ⊙ E'_R`, then `w1 dR dS M N` under `C'_R` with suffix = the six `P`-factors `⊙ (Q ⊗ 1) ⊙ b ⊙ E'_R`.
* `evalTailLower dR dS` (k14-k20 as one cell, source `a•_{R⊗S',S,R'} ⊙ (a ⊗ 1) ⊙ ((U ⊗ E'_S) ⊗ 1) ⊙ (R_R ⊗ 1) ⊙ b ⊙ E'_R`): each k-cell under the
  factors before it (`a•`; then `b_{(R⊗S')⊗S,R'}`; then `a•_{R',R⊗S',S}`, `(a•_{R',R,S'} ⊗ U_S)`, `a_{R'⊗R,S',S}`; then `U_{R'⊗R} ⊗ E'_S`) with suffix
  the rest up to `E'_R`, in the order k14, k15 (`pentagonInvPair R' R S' S`), k16, k17 (`rightTwoUnitor⁻¹`), k18, k19 (`unitBlockMerge E'_R E'_S`),
  k20 (`υ_I⁻¹`); the final `Iso.refl _` identifies the five-factor shift word with `cyclicShift R R' S S'`.
* `evalCloseTop` (source `closingWord`, target `closedSkeletonTop ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I`): under `U_{R⊗P'} ⊗ a•_{P⊗S',S,R'}` and
  `U_{R⊗P'} ⊗ (blockClose dS P ⊗ 1)`: `tensorRightComp⁻¹` twice (the closing word of `P` split under `a•_{R⊗P',P,R'}`), then `evalTailLower dR dP`;
  under the first factor alone: `omegaTopTail dR dS dP` (strandShiftSecond, closeOpen dP dS, distributed), then under `cyclicShift R R' ((P⊗S')⊗S) P'`:
  `(tensorFun B).map₂Iso (refl ×ₘ closeRebracket⁻¹)` and `tensorLeftComp⁻¹` splitting `U_{R'⊗R} ⊗ (−)` into the skeleton's two cells.
* `evalLevelTop`: `evalCloseTop` under the four factors of `levelPrefix` (`L•_I`, `U_I ⊗ L•_I`, `C'_P ⊗ (C'_S ⊗ C'_R)`, the three boxes).
* `evalLevelBot` (SB's split: the C- and box-level renesting is sort_bot's S5, this iso does the strand/E-level regrouping only), as `evalCloseBot` under
  the four prefix factors; `evalCloseBot` (source `closingWord`, target `closedSkeletonBot ⊙ evaluations ⊙ units`) is five named sub-isos glued by
  `≪⊗≫`, each placed under the factors before it: `slotCloseSplit` (under `U_{Bx} ⊗ a•_{By,S,R'}`: the `S`-closing `U_{Bx} ⊗ (blockClose dS P ⊗ U)`
  split into three slot factors — `tensorRightComp⁻¹` inside the slot via `map₂Iso (refl ×ₘ −)`, then `tensorLeftComp⁻¹`); `slotToCarried` (same
  place: `k8Gen Bx g R'`⁻¹ at `g = R_P, U_P ⊗ E'_S, a_{P,S',S}` moving `a•_{Bx,−,R'}` before them, then under `− ⊗ U_{R'}` the pentagonator
  `pentagonInvPair Bx P S' S` split into four by `tensorRightComp⁻¹`, `k16Gen Bx P E'_S` and `rightTwoUnitor Bx P`⁻¹, each applied inside one
  `tensorRightComp … ≪≫ map₂Iso ≪≫ tensorRightComp⁻¹` sandwich); `boxPastClose` (under the first four factors: SB's `k9Gen`, `k10Gen`, `k11Gen` at
  `f = blockClose dP R`, strand `R'`); `prefixRegroup` (at the head: `pentShiftLeft Bx By S R'`, the cancelled `(a ⊗ U) ⊙ (a• ⊗ U)` by
  `tensorRightComp ≪≫ map₂Iso (assocUnit⁻¹ ×ₘ refl) ≪≫ mapId`, `k6Gen a•_{Bx,P,S'} S R'`, SB's `k12Gen S' S f R'`); then `evalTailLower dR dS` under the
  three leading factors, `omegaBotTail dR dS dP` under the two leading `a•`s, and `botAssembly⁻¹` whiskered before the evaluations (the word being
  `cyclicShiftThreeFirst ⊙ evaluations`).
* `coevLevel = coevMoveP ≪≫ coevMoveS` (MS's CELL_ORDER.md §1, the two words W1a spelled out as the sub-isos' types). `coevMoveP` (§1a, 25 cells, no
  tensorator; the text GENERATED from the seven factors f₁ … f₇ of `F` with the word tracked step by step — each cell under the factors before it one
  at a time, suffix the rest): `k2Gen dR.dual fᵢ` at f₇ … f₁, `k3Gen dP.coev fᵢ dR.dual` at f₇ … f₁ (last factor first: `L•_P`, then `C'_P ⊗ U`, meet f₇
  first), `lunitInvTensor R R'`, `k5 dR`, `k6 dR dP`, `unitBlockMerge C'_P C'_R`, then `k8Gen (P ⊗ P') fᵢ dR.dual` at f₁ … f₇ (FIRST factor first:
  `a•_{PP',R,R'}` stands before f₁ — CELL_ORDER lists it last-first, which adjacency does not allow; MS to confirm). `coevMoveS` (§1b): the seven
  cells of `innerOpen` after (w1) lifted into the slot `U_{P⊗P'} ⊗ (−)` — a two-factor cell `c` as `tensorLeftComp U a b ≪≫ map₂Iso (refl ×ₘ c) ≪≫
  (tensorLeftComp U a' b')⁻¹`, `lunitInvTensor` as `map₂Iso ≪≫ tensorLeftComp⁻¹`, `k5` and `unitBlockMerge C'_S C'_R` through `C'_R` as
  `compTensorLeftId C'_P (−) (−) ≪≫ map₂Iso (refl C'_P ×ₘ c) (≪≫ tensorIdCompLeft⁻¹)` — in `innerOpen`'s order k2, k3, lunitInvTensor, k5, k6,
  unitBlockMerge, k8; then the two merges `coevWord` asks for: `tensorLeftComp₃ U … ≪≫ map₂Iso (refl ×ₘ tensorRightComp₃ …)` for the `S`-closing word in
  the slot and `tensorRightComp₃` for the `P`-closing word.
* `boxLevel = boxMoveN ≪≫ boxMoveQ` (CELL_ORDER.md §2, W2a spelled out as the sub-isos' type; text generated as for `coevMoveP`). `boxMoveN` (§2a,
  inside the slot `U_{P⊗P'} ⊗ (−)`): the `S`-closing split back (`map₂Iso (refl ×ₘ tensorRightComp₃⁻¹) ≪≫ tensorLeftComp₃⁻¹`), the lifted
  `k9Gen N R'`, `k10Gen E'_S N R'`, `k11Gen S' S N R'`, `k12Gen S' S N R'` (SB's bricks; each a two-factor slot lift), the lifted join
  `unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})` (`tensorLeftComp ≪≫ map₂Iso`), the `S`-closing re-merged at the carried `P`. `boxMoveQ` (§2b, at the top
  level): the `P`-closing split (`tensorRightComp₃⁻¹`), `k9Gen Q R'`, `k10Gen E'_P Q R'`, `k11Gen P' P Q R'`, `k12Gen P' P Q R'`, the passive block
  `(Q ⊗ U_{P'}) ⊗ U` back past the two `S`-closing slot factors (`blockInterchange (Q ⊗ U_{P'}) (blockClose dS P ⊗ U)`, then `… (a•_{P⊗S',S,R'})` —
  `omegaTopOpenRest`'s two cells in that order), the join `unitBlockMerge (Q ⊗ U_{P'}) ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'}))`, the `P`-closing merged at `R`
  (`tensorRightComp₃`) into `closingWord`'s form.
* `canonicalOpen := splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelTop ≪≫ assemblyTop`, `canonicalOpenBot := … ≪≫ evalLevelBot ≪≫ assemblyBot`
  (Lower.lean's `assemblyTop/Bot`; `evalCloseBot`'s trailing `botAssembly⁻¹` cancels against `assemblyBot`'s `botAssembly` in sort_bot's S6).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `splitIso : Cl_1 ≅ W1`: the rfl-unfolding of `Sh_R`, then (k1) at the outer block `(F, T_P, Q)` with `F = M ⊙ T_S ⊙ N`
(the seven whiskered factors of the pair `P`), then (w1) at `F` (the seven of the pair `S`) — twelve `tensorRightComp⁻¹` in all;
the other order (w1 at `(M, G)`, `G = T_P ⊙ Q`, then k1 at `G`) gives the same cell (`tensorRightMerge_assoc`). -/
def splitIso : closedForm dR dS dP M N Q ≅ splitWord dR dS dP M N Q :=
  eqToIso (shadowFunctor_lower_obj dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dP (M ≫ (dS.T ≫ N)) Q) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (w1 dR dS M N)
      ((lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    Iso.refl _

/-! ### The evaluation of one pair at the bare strand: the (k14)-(k20) group of `kappaLower` as one cell -/

/-- The evaluation tail of a pair `S` inside the pair `R`, the group (k14)-(k20) of `kappaLower` (`ShadowRearrangement`) as ONE cell:
`a•_{R⊗S',S,R'} ⊙ (a_{R,S',S} ⊗ U) ⊙ ((U_R ⊗ E'_S) ⊗ U) ⊙ (R_R ⊗ U) ⊙ b_{R,R'} ⊙ E'_R ≅ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I` — the closing word of
`S` carried through `b_{R,R'}` (k14 = `braidNat` at `(blockClose dS R, 𝟙 R')`), the pentagonator `k15 = pentagonInvPair R' R S' S`, and `E'_S`
collected (k16, k17 = `rightTwoUnitor⁻¹`, k18, k19 = `unitBlockMerge E'_R E'_S`, k20 = `υ_I⁻¹`), ending at the two-block cyclic shift
`cyclicShift R R' S S'` at the bare strand `S`. -/
def evalTailLower {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) :
    assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev ≅
      cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- k14
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerRightIso (k14 dR dS) dR.ev) ≪⊗≫
    -- k15
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S)
          ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≪⊗≫
    -- k16
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
          (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
            (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
              (whiskerRightIso (k16 dR dS) ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
    -- k17
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
          (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
            (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
              (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev)
                (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev)))))) ≪⊗≫
    -- k18
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
          (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
            (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
              (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR)))))) ≪⊗≫
    -- k19
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
          (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
            (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
              (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B))))))) ≪⊗≫
    -- k20
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
          (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
            (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
              (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm))))) ≪⊗≫
    Iso.refl _

/-! ### W3 → W4: the evaluations collected in the top order -/

/-- The common prefix of W3 and W4: `L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ ((Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗ (M ⊗ 1_R)))`. -/
abbrev levelPrefix : unitObj B ⟶ (R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))

/-- `closingWord ≅ closedSkeletonTop ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I`, the evaluation moves in the TOP order at the closing
word: the closing word of `P` split into its factors (two `tensorRightComp⁻¹`), carried through `b_{R,R'}` and collected (`evalTailLower dR dP`:
k14-k20, assembling `cyclicShift R R' P P'` at the bare strand), then the closing word of `S` carried through the shift (`strandShiftSecond`) and
closed (`closeOpen dP dS`) by `omegaTopTail`, whose regrouping `a•_{P',P⊗S',S} ⊙ (a•_{P',P,S'} ⊗ U_S) ⊙ a_{P'⊗P,S',S}` is read back through
`closeRebracket⁻¹` as the skeleton's `(U_{P'} ⊗ a_{P,S',S}) ⊙ a•_{P',P,S'⊗S}` (the pentagonator part belongs to the assembly). -/
def evalCloseTop :
    closingWord dR dS dP ≅
      closedSkeletonTop R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the closing word of `P` split into its three factors
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual)
          (whiskerRightIso (tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).symm
            (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual)
          (whiskerLeftIso (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual)
            (whiskerRightIso (tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).symm
              (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- k14-k20 at the pair `P`
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dP)) ≪⊗≫
    -- the closing word of `S` through the shift and closed
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (omegaTopTail dR dS dP) ≪⊗≫
    -- the regrouping read back as the skeleton's cells
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
        (whiskerRightIso
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (dR.dual ⊗ R))) (closeRebracket P dP.dual S dS.dual).symm))
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
        (whiskerRightIso
          (tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).symm
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ≪⊗≫
    Iso.refl _

/-- `evalLevelTop : W3 ≅ W4` (top order): `evalCloseTop` whiskered after the common prefix. -/
def evalLevelTop : boxWord dR dS dP M N Q ≅ evalWordTop dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (evalCloseTop dR dS dP))))

/-! ### W3 → W4': the evaluations collected in the bottom order (SB's split: the strand/E-level regrouping only) -/

/-- The closing word of `S` (carried `P`, in the slot `U_{Bx} ⊗ ((−) ⊗ U_{R'})`) split into its three factors. -/
def slotCloseSplit :
    (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≅
      (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R ⊗ dP.dual)))
      (tensorRightComp (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P) dR.dual).symm) ≪≫
    (tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) (((𝟙 P ⊗ₘ dS.ev) ≫ runit P) ⊗ₘ 𝟙 dR.dual)).symm ≪≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R ⊗ dP.dual)))
          (tensorRightComp (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).symm) ≪≫
        (tensorLeftComp (R ⊗ dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit P ⊗ₘ 𝟙 dR.dual)).symm)

/-- The three slot cells of the `S`-closing read at the carried block `X = Bx ⊗ P`: `a•_{Bx,−,R'}` moved before them (`k8Gen⁻¹` ×3), then under
`− ⊗ U_{R'}`: the pentagonator `pentagonInvPair Bx P S' S` (the slot's `a_{P,S',S}` as `a•_{Bx,By,S} ⊙ (a•_{Bx,P,S'} ⊗ U_S) ⊙ a_{X,S',S} ⊙ a_{Bx,P,S'⊗S}`),
`k16Gen Bx P E'_S` and the triangle `rightTwoUnitor Bx P` (the slot's `U_P ⊗ E'_S`, `R_P` as `U_X ⊗ E'_S`, `R_X`). -/
def slotToCarried :
    (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≅
      assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫
        (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit ((R ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫
    -- a• before `R_P`, before `U_P ⊗ E'_S`, before `a_{P,S',S}`
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual))
      (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))
        (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).symm) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual))
      (whiskerRightIso (k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).symm
        ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    whiskerRightIso (k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).symm
      (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    -- the pentagonator at the slot's `a_{P,S',S}`, split into four factors under `− ⊗ U_{R'}`
    whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual)
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (pentagonInvPair (R ⊗ dP.dual) P dS.dual S) (Iso.refl (𝟙 dR.dual))) ≪≫
          (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)
            ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
              assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).symm ≪≫
          whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual)
            ((tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)
                (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).symm ≪≫
              whiskerLeftIso ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
                (tensorRightComp (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).symm))
        (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    -- `a_{Bx,P,S'⊗S} ⊙ (U_{Bx} ⊗ (U_P ⊗ E'_S))` read as `(U_X ⊗ E'_S) ⊙ a_{Bx,P,I}`
    whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual)
      (whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual)
        (whiskerLeftIso ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
          (whiskerLeftIso (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual)
            (whiskerRightIso
              (tensorRightComp (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) dR.dual ≪≫
                (tensorFun B).map₂Iso (Iso.prod (k16Gen (R ⊗ dP.dual) P dS.ev) (Iso.refl (𝟙 dR.dual))) ≪≫
                (tensorRightComp (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B)) dR.dual).symm)
              ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))))) ≪⊗≫
    -- the triangle: `a_{Bx,P,I} ⊙ (U_{Bx} ⊗ R_P)` is `R_X`
    whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual)
      (whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual)
        (whiskerLeftIso ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
          (whiskerLeftIso (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual)
            (whiskerLeftIso ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
              (tensorRightComp (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual ≪≫
                (tensorFun B).map₂Iso (Iso.prod (rightTwoUnitor (R ⊗ dP.dual) P).symm (Iso.refl (𝟙 dR.dual)))))))) ≪⊗≫
    Iso.refl _

/-- The closing word of `P` (`f = blockClose dP R : X ⟶ R`) moved before the `S`-closing at the carried block: SB's `k9Gen`, `k10Gen`, `k11Gen`. -/
def boxPastClose :
    (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit ((R ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≅
      (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual)
      (whiskerLeftIso ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k9Gen (blockClose dP R) dR.dual)) ≪⊗≫
    whiskerLeftIso (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual)
      (whiskerRightIso (k10Gen dS.ev (blockClose dP R) dR.dual) (runit R ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    whiskerRightIso (k11Gen dS.dual S (blockClose dP R) dR.dual)
      (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    Iso.refl _

/-- The associators before the `S`-closing regrouped to the bottom-aligned form: `pentShiftLeft Bx By S R'` (the a•-pentagon), the cancelled
`(a_{Bx,By,S} ⊗ U) ⊙ (a•_{Bx,By,S} ⊗ U)`, then `a•_{Bx⊗By,S,R'}` carried past `a•_{Bx,P,S'} ⊗ U_S` (`k6Gen`) and past the `P`-closing (SB's `k12Gen`). -/
def prefixRegroup :
    (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫
        (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual)
      ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    -- `(a ⊗ U) ⊙ (a• ⊗ U)` cancelled
    whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))
      (whiskerLeftIso (assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual)
        (whiskerRightIso
          (tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual ≪≫
            (tensorFun B).map₂Iso (Iso.prod (assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).symm (Iso.refl (𝟙 dR.dual))) ≪≫
            (tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual))
          (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
            (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    -- `a•_{Bx⊗By,S,R'}` past `a•_{Bx,P,S'} ⊗ U_S`, then past the `P`-closing
    whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))
      (whiskerRightIso (k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual)
        ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))
      (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))
        (k12Gen dS.dual S (blockClose dP R) dR.dual)) ≪⊗≫
    Iso.refl _

/-- `closingWord ≅ closedSkeletonBot ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I`, the evaluation moves in the BOTTOM order at the closing word
(SB's split): the `S`-closing split and read at the carried block (`slotCloseSplit`, `slotToCarried`), the `P`-closing moved before it
(`boxPastClose`), the associators regrouped (`prefixRegroup`) — the word is then the bottom route's `((blockClose dP R ⊗ U_{S'}) ⊗ U_{Bz}) ⊙
a•_{R⊗S',S,R'} ⊙ (blockClose dS R split) ⊙ b ⊙ E'_R` under `a•_{Bx,By,Bz} ⊙ (a•_{Bx,P,S'} ⊗ U_{Bz})`; then `evalTailLower dR dS` (the `S`-closing
through `b`, `E'_S` collected: `cyclicShift R R' S S'` at the bare strand), `omegaBotTail dR dS dP` (`strandShiftFirst`, `closeOpen dR dP`,
`evalTail`) and `botAssembly⁻¹` (the word is `cyclicShiftThreeFirst ⊙ evaluations`), leaving the strand (w5) cells to `assemblyBot`. -/
def evalCloseBot :
    closingWord dR dS dP ≅
      closedSkeletonBot R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerRightIso (slotCloseSplit dR dS dP)
        (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerRightIso (slotToCarried dR dS dP) ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      (whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual)
        (whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual)
          (whiskerLeftIso ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
            (whiskerRightIso (boxPastClose dR dS dP) (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    whiskerRightIso (prefixRegroup dR dS dP)
      ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))
      (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))
        (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))
      (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (omegaBotTail dR dS dP)) ≪⊗≫
    whiskerRightIso (botAssembly R dR.dual P dP.dual S dS.dual).symm
      ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- `evalLevelBot : W3 ≅ W4'` (bottom order): `evalCloseBot` whiskered after the common prefix. -/
def evalLevelBot : boxWord dR dS dP M N Q ≅ evalWordBot dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (evalCloseBot dR dS dP))))

/-! ### W1 → W2: the coevaluations to the front (CELL_ORDER.md §1) -/

/-- CELL_ORDER §1a: the coevaluation of `P` to the front, at the seven factors of `F = M ⊙ T_S ⊙ N` (25 cells, no tensorator): `k2Gen` at
f₇ … f₁ (`L•_P` passes the factors, last first), `k3Gen dP.coev` at f₇ … f₁ (`C'_P ⊗ U` passes them), `lunitInvTensor R R'`, `k5 dR`, `k6 dR dP`,
`unitBlockMerge C'_P C'_R` (as in `kappaLower`), `k8Gen (P ⊗ P')` at f₁ … f₇ (`a•_{PP',R,R'}` passes them — FIRST factor first, the order adjacency
forces; CELL_ORDER lists it last-first). Target: the word W1a of the `F`-factors in the slot `U_{P⊗P'} ⊗ (−)` with the `P`-closing still split. -/
def coevMoveP :
    splitWord dR dS dP M N Q ≅
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev :=
  Iso.refl _ ≪⊗≫
    -- k2Gen at f7 = N
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((runit S ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k2Gen dR.dual N) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    -- k2Gen at f6 = runit S
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k2Gen dR.dual (runit S)) (((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- k2Gen at f5 = (𝟙 S ⊗ₘ dS.ev)
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k2Gen dR.dual (𝟙 S ⊗ₘ dS.ev)) (((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- k2Gen at f4 = assoc S dS.dual S
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k2Gen dR.dual (assoc S dS.dual S)) (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- k2Gen at f3 = (dS.coev ⊗ₘ 𝟙 S)
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k2Gen dR.dual (dS.coev ⊗ₘ 𝟙 S)) (((𝟙 (unitObj B) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- k2Gen at f2 = lunitInv S
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k2Gen dR.dual (lunitInv S)) (((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k2Gen at f1 = M
    whiskerLeftIso (dR.coev) (whiskerRightIso (k2Gen dR.dual M) (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k3Gen at f7
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev N dR.dual) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))))) ≪⊗≫
    -- k3Gen at f6
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev (runit S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    -- k3Gen at f5
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev (𝟙 S ⊗ₘ dS.ev) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- k3Gen at f4
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev (assoc S dS.dual S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- k3Gen at f3
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev (dS.coev ⊗ₘ 𝟙 S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- k3Gen at f2
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev (lunitInv S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- k3Gen at f1
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k3Gen dP.coev M dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k4: lunitInvTensor
    whiskerLeftIso (dR.coev) (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k5
    whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    -- k6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ dR.coev)) (whiskerRightIso (k6 dR dP) (((𝟙 (P ⊗ dP.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k7: unitBlockMerge
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k8Gen at f1
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerRightIso (k8Gen (P ⊗ dP.dual) M dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k8Gen at f2
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8Gen (P ⊗ dP.dual) (lunitInv S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ (dS.coev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- k8Gen at f3
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8Gen (P ⊗ dP.dual) (dS.coev ⊗ₘ 𝟙 S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- k8Gen at f4
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8Gen (P ⊗ dP.dual) (assoc S dS.dual S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 S ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- k8Gen at f5
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8Gen (P ⊗ dP.dual) (𝟙 S ⊗ₘ dS.ev) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ runit S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- k8Gen at f6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8Gen (P ⊗ dP.dual) (runit S) dR.dual) (((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    -- k8Gen at f7
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k8Gen (P ⊗ dP.dual) N dR.dual) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))))) ≪⊗≫
    Iso.refl _

/-- CELL_ORDER §1b: the coevaluation of `S` to the front INSIDE the slot `U_{P⊗P'} ⊗ (−)` — `innerOpen`'s cells after (w1) lifted (`tensorLeftComp ≪≫
map₂Iso (refl ×ₘ c) ≪≫ tensorLeftComp⁻¹` for a two-factor cell; `k5` and `unitBlockMerge C'_S C'_R` through `C'_R` by `compTensorLeftId`/`tensorIdCompLeft`),
in `innerOpen`'s order: k2, k3, lunitInvTensor, k5, k6, unitBlockMerge, k8 — then the two merges `coevWord` asks for (`tensorLeftComp₃`/`tensorRightComp₃`:
the `S`-closing word in the slot, the `P`-closing word). -/
def coevMoveS :
    lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev ≅
      coevWord dR dS dP M N Q :=
  Iso.refl _ ≪⊗≫
    -- lift k2 dR M
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((M ⊗ₘ 𝟙 dR.dual)) ((lunitInv S ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k2 dR M)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- lift k3 dR dS M
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv R ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k3 dR dS M)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- lift lunitInvTensor R R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (lunitInvTensor R dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (lunitInv (R ⊗ dR.dual)) (assocInv (unitObj B) R dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k5 through C'_R
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorLeftId dP.coev dR.coev (lunitInv (R ⊗ dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl dP.coev) (k5 dR)) ≪≫ (tensorIdCompLeft dP.coev (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ dR.coev)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (unitObj B) R dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- lift k6 dR dS
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (𝟙 (unitObj B) ⊗ₘ dR.coev))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (assocInv (unitObj B) R dR.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k6 dR dS)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) (assocInv (S ⊗ dS.dual) R dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- unitBlockMerge C'_S C'_R through C'_R
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerRightIso (compTensorLeftId dP.coev (𝟙 (unitObj B) ⊗ₘ dR.coev) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl dP.coev) (unitBlockMerge dS.coev dR.coev))) ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) R dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- lift k8 dR dS M
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (assocInv (S ⊗ dS.dual) R dR.dual) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k8 dR dS M)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (assocInv (S ⊗ dS.dual) S dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- merge: the S-closing word
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerRightIso (tensorLeftComp₃ (P ⊗ dP.dual) (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (tensorRightComp₃ (assoc S dS.dual S) (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual))) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- merge: the P-closing word
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual) (whiskerRightIso (tensorRightComp₃ (assoc P dP.dual P) (𝟙 P ⊗ₘ dP.ev) (runit P) dR.dual) ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))))) ≪⊗≫
    Iso.refl _

/-- `coevLevel : W1 ≅ W2`, the coevaluations to the front in the canonical order (`P` first, then `S`): CELL_ORDER §1a then §1b. -/
def coevLevel : splitWord dR dS dP M N Q ≅ coevWord dR dS dP M N Q :=
  coevMoveP dR dS dP M N Q ≪≫ coevMoveS dR dS dP M N Q

/-! ### W2 → W3: the boxes joined (CELL_ORDER.md §2) -/

/-- CELL_ORDER §2a: the box `N` before the closing word of `S`, INSIDE the slot `U_{P⊗P'} ⊗ (−)`: the `S`-closing split back into its three
slot factors, the lifted `k9Gen N R'`, `k10Gen E'_S N R'`, `k11Gen S' S N R'`, `k12Gen S' S N R'` (the `N`-box through `R_S`, `U_S ⊗ E'_S`, `a_{S,S',S}`,
`a•_{S⊗S',S,R'}`), the lifted join `unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})`, and the `S`-closing re-merged at the carried `P`. -/
def boxMoveN :
    coevWord dR dS dP M N Q ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev :=
  Iso.refl _ ≪⊗≫
    -- the S-closing word split in the slot
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (tensorRightComp₃ (assoc S dS.dual S) (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).symm) ≪≫ (tensorLeftComp₃ (P ⊗ dP.dual) (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- lift k9Gen N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((runit S ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k9Gen N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ((runit P ⊗ₘ 𝟙 dR.dual))).symm) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    -- lift k10Gen E'_S N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k10Gen dS.ev N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) (((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- lift k11Gen S' S N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k11Gen dS.dual S N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ((assoc P dS.dual S ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- lift k12Gen S' S N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (assocInv (S ⊗ dS.dual) S dR.dual) ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k12Gen dS.dual S N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) (assocInv (P ⊗ dS.dual) S dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- lift unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)))) ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- merge: the S-closing word at the carried P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerRightIso (tensorLeftComp₃ (P ⊗ dP.dual) (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit P ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual))) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    Iso.refl _

/-- CELL_ORDER §2b: the box `Q` before the closing word of `P`: the `P`-closing split, `k9Gen Q R'`, `k10Gen E'_P Q R'`, `k11Gen P' P Q R'`,
`k12Gen P' P Q R'` (as `kappaLower`'s k9-k12, at `Q`), the passive block `(Q ⊗ U_{P'}) ⊗ U` back past the two `S`-closing slot factors
(`omegaTopOpenRest`'s two `blockInterchange`s, in that order), the join `unitBlockMerge (Q ⊗ U_{P'}) ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'}))`, and the
`P`-closing merged at `R` into `closingWord`'s form. -/
def boxMoveQ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev ≅
      boxWord dR dS dP M N Q :=
  Iso.refl _ ≪⊗≫
    -- the P-closing word split
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual) (whiskerRightIso ((tensorRightComp₃ (assoc P dP.dual P) (𝟙 P ⊗ₘ dP.ev) (runit P) dR.dual).symm) ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    -- k9Gen Q R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual) (whiskerLeftIso ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k9Gen Q dR.dual) (braid R dR.dual ≫ dR.ev)))))))))) ≪⊗≫
    -- k10Gen E'_P Q R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual) (whiskerLeftIso ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k10Gen dP.ev Q dR.dual) ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))))) ≪⊗≫
    -- k11Gen P' P Q R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual) (whiskerRightIso (k11Gen dP.dual P Q dR.dual) (((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    -- k12Gen P' P Q R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (k12Gen dP.dual P Q dR.dual) ((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- blockInterchange: the passive block past the S-closing
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerRightIso (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- blockInterchange: the passive block past a•
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerRightIso (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- unitBlockMerge: the three-block box
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerRightIso (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- merge: the P-closing word at R
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual) (whiskerRightIso (tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual) (braid R dR.dual ≫ dR.ev)))))))) ≪⊗≫
    Iso.refl _

/-- `boxLevel : W2 ≅ W3`, the boxes joined to the coevaluations (`N` before `blockClose dS`, then `Q` before `blockClose dP`): CELL_ORDER §2a then §2b. -/
def boxLevel : coevWord dR dS dP M N Q ≅ boxWord dR dS dP M N Q :=
  boxMoveN dR dS dP M N Q ≪≫ boxMoveQ dR dS dP M N Q

/-! ### The canonical openings -/

/-- `Ω^{top} = canonicalOpen : Cl_1 ≅ Φ_3^{[1]}` — the five levels in the canonical order with the evaluations in the TOP order (design §2.1). -/
def canonicalOpen : closedForm dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  splitIso dR dS dP M N Q ≪≫ coevLevel dR dS dP M N Q ≪≫ boxLevel dR dS dP M N Q ≪≫ evalLevelTop dR dS dP M N Q ≪≫
    assemblyTop dR dS dP M N Q

/-- `Ω^{bot} = canonicalOpenBot : Cl_1 ≅ Φ_3^{[1]}` — the same with the evaluations in the BOTTOM order and `assemblyBot`. -/
def canonicalOpenBot : closedForm dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  splitIso dR dS dP M N Q ≪≫ coevLevel dR dS dP M N Q ≪≫ boxLevel dR dS dP M N Q ≪≫ evalLevelBot dR dS dP M N Q ≪≫
    assemblyBot dR dS dP M N Q

end Cattrace.ShadowDatum
