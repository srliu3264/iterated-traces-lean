import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror

/-!
# The `S`-level isomorphism `sLevelGenMirror` on the prefix (G1°, step (B2°): the cell lifted into the slot by `coevSGenMirror ⊙ boxNGenMirror`)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su), step (B°) of its proof: the mirror, under the design's dictionary
(CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's `SortBotLevelsCoevTheta` (ec674a4a), generated from the landed
text by `gen/gen_b1.py` (the definitions by the token mirror: `tensorRightComp₃ a b c W ↦ tensorLeftComp₃ W a b c`, `k9Gen N R' ↦ k9MirrorGen R' N`,
`k10Gen eS N R' ↦ k10MirrorGen R' eS N`, `k11/k12Gen S' S N R' ↦ k11/k12MirrorGen R' S S' N`, `unitBlockMerge (N ⊗ U) (M ⊗ U) ↦ blockUnitMerge
(U ⊗ M) (U ⊗ N)`, `blockCloseGen ↦ blockCloseMirrorGen`, `coevExtract ↦ coevExtractMirror`; tensor factors reversed). The cells of `coevSGenMirror`
and `boxNGenMirror` that act inside the slot `(−) ⊗ U_{P'⊗P}` (resp. `(−) ⊗ C'_P`) are the slot lifts of cells on the PREFIX
`Φ = C'_R ⊙ (1 ⊗ f₁) ⊙ ⋯ ⊙ (1 ⊗ f₇) : I → R' ⊗ P` of `splitWordGenMirror`: `coevExtractMirror cR cS M` (the seven cells k2°–k8° at `M`), the
merge of the `S`-closing word at `S` and its split, the box moves `k9MirrorGen`–`k12MirrorGen` at `N`, the join
`blockUnitMerge (U_{R'} ⊗ M) (U_{S'} ⊗ N)` and the merge of the `S`-closing at the carried `P`. `sLevelGenMirror` is that chain of cells,
UN-lifted, on the prefix: `Φ ≅ Φ' = R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) ⊙ a_{R',S,S'⊗P} ⊙ (1 ⊗ blockCloseMirrorGen eS P)`.
Step (B2°) shows `coevSGenMirror ≪≫ boxNGenMirror` is its slot lift (with the bookkeeping), step (C°) moves it in front of the `P`-extraction by
`pextMirror_natural`. Source: Campbell–Ponto, proof of Proposition 6.11 (the `S`-pair's moves of Figure 6.14), read for the upper side.
The prose of the declaration docstrings is lv's read through the name dictionary.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {R R' S S' P P' : B}
  (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixGen` (`SortBotLevelsCoevTheta`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix of `splitWordGenMirror`: `C'_R` and the seven factors of the box `F = M ⊙ T_S ⊙ N` at the strand `R'`. -/
abbrev sPrefixGenMirror :
    unitObj B ⟶
      R' ⊗ P :=
  cR ≫ (𝟙 R' ⊗ₘ M) ≫ (𝟙 R' ⊗ₘ runitInv S) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫ (𝟙 R' ⊗ₘ N)

/-- Mirror of `sPrefixGen'` (`SortBotLevelsCoevTheta`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix after the `S`-level moves: the `S`-pair's coevaluation beside `C'_R`, the two boxes joined, the `S`-closing at the carried `P`. -/
abbrev sPrefixGenMirror' :
    unitObj B ⟶
      R' ⊗ P :=
  runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ≫ assoc R' S (S' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P)

/-- Mirror of `sLevelGen` (`SortBotLevelsCoevTheta`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The `S`-level isomorphism on the prefix**: `coevExtractMirror` at `M`, the merge of the `S`-closing word at `S` and its split (the un-lifted
`mergeS` of `coevSGenMirror` and `splitS` of `boxNGenMirror`), `k9MirrorGen`–`k12MirrorGen` at `N`, the join `blockUnitMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})`, the merge of
the `S`-closing word at the carried `P` — the cells of `coevSGenMirror ⊙ boxNGenMirror` inside the slot, in their order, each under the factors before it. -/
def sLevelGenMirror :
    sPrefixGenMirror cR cS eS M N ≅
      sPrefixGenMirror' cR cS eS M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (coevExtractMirror cR cS M) ((𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫ (𝟙 R' ⊗ₘ N)) ≪⊗≫
    -- the S-closing word merged at S (coevSGen's `mergeS`) and split again (boxNGen's `splitS`)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerRightIso (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)) (𝟙 R' ⊗ₘ N))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerRightIso (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).symm (𝟙 R' ⊗ₘ N))))) ≪⊗≫
    -- N past L_S, E'_S ⊗ U_S, a•_S, a
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) (k9MirrorGen R' N)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerRightIso (k10MirrorGen R' eS N) (𝟙 R' ⊗ₘ lunit P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerRightIso (k11MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerRightIso (k12MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P))))) ≪⊗≫
    -- the join of the two boxes
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerRightIso (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)) (assoc R' S (S' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)))) ≪⊗≫
    -- the S-closing word merged at the carried P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P))))) ≪⊗≫
    Iso.refl _

end Cattrace.MonoidalBicategory
