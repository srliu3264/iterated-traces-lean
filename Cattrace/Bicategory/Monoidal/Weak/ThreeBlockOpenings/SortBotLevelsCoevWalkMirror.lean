import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevThetaMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitRightNested
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevWalk

/-!
# MIRROR — The `S`-level cell `sLevelGenMirror` as a walk on right-nested words (G1, step (B2), part 2)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevWalk` (7a547bfd), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the `S`-level cell as a walk on right-nested words (lv's kit `WordSplitRightNested` is generic over a pseudofunctor and composition words: its own mirror, cited)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `sLevelGenMirror : sPrefixGenMirror ≅ sPrefixGenMirror'` (`SortBotLevelsCoevTheta`) is
rewritten as a chain of fifteen cells, each a `lwhisker pre (rwhisker θ post)` on the right-nested words (`WordSplitRightNested`): the
seven cells of `coevExtractMirror` at `M` (`k2MirrorGen`, `k3MirrorGen`, `runitInvTensor` under `C'_R`; k5Mirror = `runitInvNaturalityWeak C'_R`; `k16Gen` under
`R•_I ⊙ (U ⊗ C'_R)`; `blockUnitMerge C'_S C'_R` under `R•_I`), then under `R•_I ⊙ (C'_S ⊗ C'_R)` the `k8MirrorGen` at `M`, the merge and the split of the
`S`-closing word, `k9MirrorGen`–`k12MirrorGen` at `N`, the join and the merge at the carried `P`. The walk is grouped in five blocks after the letters
`C'_R`, `R•_I ⊙ (U ⊗ C'_R)`, `R•_I`, `R•_I ⊙ (C'_S ⊗ C'_R)` that `coevSGenMirror`'s two cells "through `C'_R`" (k5Mirror, `blockUnitMerge`) separate, so that
its lift into the slot `(−) ⊗ U_{P'⊗P}` (`SortBotLevelsCoevLift`) is read block by block. `sLevelGen_hom_rn` is pure coherence
(`bicategory`) once the words are evaluated.
Source: Campbell–Ponto, proof of Proposition 6.11 (the `S`-pair's moves of Figure 6.14).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor.StrongTrans.Word

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Cells

variable {a b b' c : B}

-- `cell₂₂` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevWalk`, not re-stated.

-- `cell₁₂` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevWalk`, not re-stated.

-- `cell₂₁` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevWalk`, not re-stated.

variable {d : B}

-- `cell₃₁` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevWalk`, not re-stated.

-- `cell₁₃` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevWalk`, not re-stated.

end Cells

section Walk

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixWordGen` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix `sPrefixGenMirror` as a right-nested word of its eight letters; `.eval = sPrefixGenMirror` by `rfl`. -/
def sPrefixWordGenMirror :
    Word (unitObj B) (R' ⊗ P) :=
  .comp (.of cR) (.comp (.of (𝟙 R' ⊗ₘ M)) (.comp (.of (𝟙 R' ⊗ₘ runitInv S)) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N))))))))

theorem sPrefixWordGenMirror_eval :
    (sPrefixWordGenMirror cR cS eS M N).eval =
      sPrefixGenMirror cR cS eS M N :=
  rfl

/-- Mirror of `sPrefixWordGen'` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The moved prefix `sPrefixGenMirror'` as a right-nested word of its five letters; `.eval = sPrefixGenMirror'` by `rfl`. -/
def sPrefixWordGenMirror' :
    Word (unitObj B) (R' ⊗ P) :=
  .comp (.of (runitInv (unitObj B))) (.comp (.of (cR ⊗ₘ cS)) (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N))) (.comp (.of (assoc R' S (S' ⊗ P))) (.of (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P)))))

theorem sPrefixWordGenMirror'_eval :
    (sPrefixWordGenMirror' cR cS eS M N).eval =
      sPrefixGenMirror' cR cS eS M N :=
  rfl

/-- Mirror of `sWalkAGen` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The three cells of `coevExtractMirror C'_R C'_S M` after the letter `C'_R`: `k2MirrorGen` at `M`, `k3MirrorGen` at `M` under `L•_R ⊗ U`, `runitInvTensor R R'`,
on the right-nested seven-letter word `(M ⊗ U) ⊙ (R•_S ⊗ U) ⊙ ((C'_S ⊗ U) ⊗ U) ⊙ (closing of S) ⊙ (N ⊗ U)`. -/
def sWalkAGenMirror :
    (Word.comp (.of (𝟙 R' ⊗ₘ M)) (.comp (.of (𝟙 R' ⊗ₘ runitInv S)) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))))).eval ⟶
      (Word.comp (.of (runitInv (R' ⊗ R))) (.comp (.of (assoc R' R (unitObj B))) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N))))))))).eval :=
  rwhisker (cell₂₂ (k2MirrorGen R' M).hom) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))) ≫ lwhisker (.of (𝟙 R' ⊗ₘ runitInv R)) (rwhisker (cell₂₂ (k3MirrorGen R' cS M).hom) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))) ≫ rwhisker (cell₁₂ (runitInvTensor R' R).hom) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))))

/-- Mirror of `sWalkCGen` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The nine cells after the letters `R•_I ⊙ (C'_S ⊗ C'_R)`: `k8MirrorGen` at `M`, the merge and the split of the `S`-closing word, `k9MirrorGen`–`k12MirrorGen`
at `N`, the join `blockUnitMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})`, the merge of the `S`-closing word at the carried `P`; on the right-nested
six-letter word `a⁻¹ ⊙ ((U ⊗ M) ⊗ U) ⊙ (closing of S) ⊙ (N ⊗ U)` to the three-letter word `box ⊙ a⁻¹ ⊙ (closing of P ⊗ U)`. -/
def sWalkCGenMirror :
    (Word.comp (.of (assoc R' R (S' ⊗ S))) (.comp (.of (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N))))))).eval ⟶
      (Word.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N))) (.comp (.of (assoc R' S (S' ⊗ P))) (.of (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P)))).eval :=
  rwhisker (cell₂₂ (k8MirrorGen R' M (S' ⊗ S)).hom) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N))))) ≫ lwhisker (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.of (assoc R' S (S' ⊗ S)))) (rwhisker (cell₃₁ (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).hom) (.of (𝟙 R' ⊗ₘ N))) ≫ lwhisker (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.of (assoc R' S (S' ⊗ S)))) (rwhisker (cell₁₃ (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).inv) (.of (𝟙 R' ⊗ₘ N))) ≫ lwhisker (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.comp (.of (assoc R' S (S' ⊗ S))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)))))) (cell₂₂ (k9MirrorGen R' N).hom) ≫ lwhisker (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.comp (.of (assoc R' S (S' ⊗ S))) (.of (𝟙 R' ⊗ₘ assocInv S S' S)))) (rwhisker (cell₂₂ (k10MirrorGen R' eS N).hom) (.of (𝟙 R' ⊗ₘ lunit P))) ≫ lwhisker (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.of (assoc R' S (S' ⊗ S)))) (rwhisker (cell₂₂ (k11MirrorGen R' S S' N).hom) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (.of (𝟙 R' ⊗ₘ lunit P)))) ≫ lwhisker (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (rwhisker (cell₂₂ (k12MirrorGen R' S S' N).hom) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' P)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (.of (𝟙 R' ⊗ₘ lunit P))))) ≫ rwhisker (cell₂₁ (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom) (.comp (.of (assoc R' S (S' ⊗ P))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' P)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (.of (𝟙 R' ⊗ₘ lunit P))))) ≫ lwhisker (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N))) (.of (assoc R' S (S' ⊗ P)))) (cell₃₁ (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom)

/-- Mirror of `sLevelWalkGen` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sLevelGenMirror` as a walk of five blocks on the right-nested words `sPrefixWordGenMirror → sPrefixWordGenMirror'`: `sWalkAGenMirror` under `C'_R`; k5Mirror
(`runitInvNaturalityWeak C'_R`) at the first two letters; `k16Gen` under `R•_I ⊙ (U ⊗ C'_R)`; `blockUnitMerge C'_S C'_R` under `R•_I`; `sWalkCGenMirror`
under `R•_I ⊙ (C'_S ⊗ C'_R)`. -/
def sLevelWalkGenMirror :
    (sPrefixWordGenMirror cR cS eS M N).eval ⟶
      (sPrefixWordGenMirror' cR cS eS M N).eval :=
  lwhisker (.of cR) (sWalkAGenMirror cS eS M N) ≫ rwhisker (cell₂₂ (runitInvNaturalityWeak cR).hom) (.comp (.of (assoc R' R (unitObj B))) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))))) ≫ lwhisker (.comp (.of (runitInv (unitObj B))) (.of (cR ⊗ₘ 𝟙 (unitObj B)))) (rwhisker (cell₂₂ (k16Gen R' R cS).hom) (.comp (.of (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N))))))) ≫ lwhisker (.of (runitInv (unitObj B))) (rwhisker (cell₂₁ (blockUnitMerge cR cS).hom) (.comp (.of (assoc R' R (S' ⊗ S))) (.comp (.of (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))))) ≫ lwhisker (.comp (.of (runitInv (unitObj B))) (.of (cR ⊗ₘ cS))) (sWalkCGenMirror eS M N)

/-- Mirror of `sLevelGen_hom` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The hom form of `sLevelGenMirror`: its nine cells (`coevExtractMirror` at `M` as one atom) with the associators of `⊙` written out. -/
theorem sLevelGenMirror_hom :
    (sLevelGenMirror cR cS eS M N).hom =
      cR ◁ ((𝟙 R' ⊗ₘ M) ◁ (α_ _ _ _).inv) ≫ cR ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (coevExtractMirror cR cS M).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫ (𝟙 R' ⊗ₘ N)) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((𝟙 R' ⊗ₘ assocInv S S' S) ◁ (α_ _ _ _).inv)))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ (α_ _ _ _).inv))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).hom ▷ (𝟙 R' ⊗ₘ N))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).inv ▷ (𝟙 R' ⊗ₘ N))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ (α_ _ _ _).hom))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((𝟙 R' ⊗ₘ assocInv S S' S) ◁ (α_ _ _ _).hom)))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((𝟙 R' ⊗ₘ assocInv S S' S) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ◁ (k9MirrorGen R' N).hom))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((𝟙 R' ⊗ₘ assocInv S S' S) ◁ (α_ _ _ _).inv)))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((𝟙 R' ⊗ₘ assocInv S S' S) ◁ ((k10MirrorGen R' eS N).hom ▷ (𝟙 R' ⊗ₘ lunit P)))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((𝟙 R' ⊗ₘ assocInv S S' S) ◁ (α_ _ _ _).hom)))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ (α_ _ _ _).inv))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((k11MirrorGen R' S S' N).hom ▷ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ (α_ _ _ _).hom))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (α_ _ _ _).inv)) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ ((k12MirrorGen R' S S' N).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (α_ _ _ _).hom)) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (α_ _ _ _).inv) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ (assoc R' S (S' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ◁ (assoc R' S (S' ⊗ P) ◁ (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) := by
  simp only [sLevelGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory


/-- Mirror of `sLevelGen_hom_rn` (`SortBotLevelsCoevWalk`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sLevelGenMirror`'s hom is the walk `sLevelWalkGenMirror` (coherence: the same fifteen cells in the same order). -/
theorem sLevelGenMirror_hom_rn :
    (sLevelGenMirror cR cS eS M N).hom =
      sLevelWalkGenMirror cR cS eS M N := by
  rw [sLevelGenMirror_hom, coevExtractMirror_hom]
  dsimp only [sLevelWalkGenMirror, sWalkAGenMirror, sWalkCGenMirror, cell₂₂, cell₁₂, cell₂₁, cell₃₁, cell₁₃, lwhisker, rwhisker, rconsIso, rcons, Word.eval]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Walk

end Cattrace.MonoidalBicategory
