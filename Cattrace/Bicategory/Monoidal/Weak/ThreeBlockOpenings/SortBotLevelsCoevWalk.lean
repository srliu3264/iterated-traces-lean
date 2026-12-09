import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevTheta
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEq
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitRightNested

/-!
# The `S`-level cell `sLevelGen` as a walk on right-nested words (G1, step (B2), part 2)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `sLevelGen : sPrefixGen ≅ sPrefixGen'` (`SortBotLevelsCoevTheta`) is
rewritten as a chain of fifteen cells, each a `lwhisker pre (rwhisker θ post)` on the right-nested words (`WordSplitRightNested`): the
seven cells of `coevExtract` at `M` (`k2Gen`, `k3Gen`, `lunitInvTensor` under `C'_R`; k5 = `lunitInvNaturalityWeak C'_R`; `k6Gen` under
`L•_I ⊙ (U ⊗ C'_R)`; `unitBlockMerge C'_S C'_R` under `L•_I`), then under `L•_I ⊙ (C'_S ⊗ C'_R)` the `k8Gen` at `M`, the merge and the split of the
`S`-closing word, `k9Gen`–`k12Gen` at `N`, the join and the merge at the carried `P`. The walk is grouped in five blocks after the letters
`C'_R`, `L•_I ⊙ (U ⊗ C'_R)`, `L•_I`, `L•_I ⊙ (C'_S ⊗ C'_R)` that `coevSGen`'s two cells "through `C'_R`" (k5, `unitBlockMerge`) separate, so that
its lift into the slot `U_{P⊗P'} ⊗ (−)` (`SortBotLevelsCoevLift`) is read block by block. `sLevelGen_hom_rn` is pure coherence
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

/-- A 2-cell between two-letter composites, read as a cell between the words of its letters. -/
abbrev cell₂₂ {x : a ⟶ b} {y : b ⟶ c} {x' : a ⟶ b'} {y' : b' ⟶ c} (θ : x ≫ y ⟶ x' ≫ y') :
    (Word.comp (.of x) (.of y)).eval ⟶ (Word.comp (.of x') (.of y')).eval := θ

/-- A 2-cell from one letter to a two-letter composite, read as a cell between words. -/
abbrev cell₁₂ {x : a ⟶ c} {x' : a ⟶ b'} {y' : b' ⟶ c} (θ : x ⟶ x' ≫ y') :
    (Word.of x).eval ⟶ (Word.comp (.of x') (.of y')).eval := θ

/-- A 2-cell from a two-letter composite to one letter, read as a cell between words. -/
abbrev cell₂₁ {x : a ⟶ b} {y : b ⟶ c} {x' : a ⟶ c} (θ : x ≫ y ⟶ x') :
    (Word.comp (.of x) (.of y)).eval ⟶ (Word.of x').eval := θ

variable {d : B}

/-- A 2-cell from a three-letter composite to one letter, read as a cell between words. -/
abbrev cell₃₁ {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {x' : a ⟶ d} (θ : x ≫ y ≫ z ⟶ x') :
    (Word.comp (.of x) (.comp (.of y) (.of z))).eval ⟶ (Word.of x').eval := θ

/-- A 2-cell from one letter to a three-letter composite, read as a cell between words. -/
abbrev cell₁₃ {x : a ⟶ d} {x' : a ⟶ b} {y' : b ⟶ c} {z' : c ⟶ d} (θ : x ⟶ x' ≫ y' ≫ z') :
    (Word.of x).eval ⟶ (Word.comp (.of x') (.comp (.of y') (.of z'))).eval := θ

end Cells

section Walk

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- The prefix `sPrefixGen` as a right-nested word of its eight letters; `.eval = sPrefixGen` by `rfl`. -/
def sPrefixWordGen : Word (unitObj B) (P ⊗ R') :=
  .comp (.of cR) (.comp (.of (M ⊗ₘ 𝟙 R')) (.comp (.of (lunitInv S ⊗ₘ 𝟙 R')) (.comp (.of ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))
    (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R'))))))))

theorem sPrefixWordGen_eval : (sPrefixWordGen cR cS eS M N).eval = sPrefixGen cR cS eS M N := rfl

/-- The moved prefix `sPrefixGen'` as a right-nested word of its five letters; `.eval = sPrefixGen'` by `rfl`. -/
def sPrefixWordGen' : Word (unitObj B) (P ⊗ R') :=
  .comp (.of (lunitInv (unitObj B))) (.comp (.of (cS ⊗ₘ cR)) (.comp (.of ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))
    (.comp (.of (assocInv (P ⊗ S') S R')) (.of (blockCloseGen eS P ⊗ₘ 𝟙 R')))))

theorem sPrefixWordGen'_eval : (sPrefixWordGen' cR cS eS M N).eval = sPrefixGen' cR cS eS M N := rfl

/-- The three cells of `coevExtract C'_R C'_S M` after the letter `C'_R`: `k2Gen` at `M`, `k3Gen` at `M` under `L•_R ⊗ U`, `lunitInvTensor R R'`,
on the right-nested seven-letter word `(M ⊗ U) ⊙ (L•_S ⊗ U) ⊙ ((C'_S ⊗ U) ⊗ U) ⊙ (closing of S) ⊙ (N ⊗ U)`. -/
def sWalkAGen :
    (Word.comp (.of (M ⊗ₘ 𝟙 R')) (.comp (.of (lunitInv S ⊗ₘ 𝟙 R')) (.comp (.of ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))
      (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))))).eval ⟶
    (Word.comp (.of (lunitInv (R ⊗ R'))) (.comp (.of (assocInv (unitObj B) R R')) (.comp (.of ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R'))
      (.comp (.of ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))
        (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R'))))))))).eval :=
  rwhisker (cell₂₂ (k2Gen R' M).hom)
      (.comp (.of ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))
        (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))) ≫
    lwhisker (.of (lunitInv R ⊗ₘ 𝟙 R')) (rwhisker (cell₂₂ (k3Gen cS M R').hom)
      (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))) ≫
    rwhisker (cell₁₂ (lunitInvTensor R R').hom)
      (.comp (.of ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R'))
        (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))))

/-- The nine cells after the letters `L•_I ⊙ (C'_S ⊗ C'_R)`: `k8Gen` at `M`, the merge and the split of the `S`-closing word, `k9Gen`–`k12Gen`
at `N`, the join `unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})`, the merge of the `S`-closing word at the carried `P`; on the right-nested
six-letter word `a•⁻¹ ⊙ ((U ⊗ M) ⊗ U) ⊙ (closing of S) ⊙ (N ⊗ U)` to the three-letter word `box ⊙ a•⁻¹ ⊙ (closing of P ⊗ U)`. -/
def sWalkCGen :
    (Word.comp (.of (assocInv (S ⊗ S') R R')) (.comp (.of ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R'))
      (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R'))))))).eval ⟶
    (Word.comp (.of ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.comp (.of (assocInv (P ⊗ S') S R')) (.of (blockCloseGen eS P ⊗ₘ 𝟙 R')))).eval :=
  rwhisker (cell₂₂ (k8Gen (S ⊗ S') M R').hom)
      (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R'))))) ≫
    lwhisker (.comp (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.of (assocInv (S ⊗ S') S R')))
      (rwhisker (cell₃₁ (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').hom) (.of (N ⊗ₘ 𝟙 R'))) ≫
    lwhisker (.comp (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.of (assocInv (S ⊗ S') S R')))
      (rwhisker (cell₁₃ (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').inv) (.of (N ⊗ₘ 𝟙 R'))) ≫
    lwhisker (.comp (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.comp (.of (assocInv (S ⊗ S') S R'))
        (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')))))
      (cell₂₂ (k9Gen N R').hom) ≫
    lwhisker (.comp (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.comp (.of (assocInv (S ⊗ S') S R')) (.of (assoc S S' S ⊗ₘ 𝟙 R'))))
      (rwhisker (cell₂₂ (k10Gen eS N R').hom) (.of (runit P ⊗ₘ 𝟙 R'))) ≫
    lwhisker (.comp (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.of (assocInv (S ⊗ S') S R')))
      (rwhisker (cell₂₂ (k11Gen S' S N R').hom) (.comp (.of ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.of (runit P ⊗ₘ 𝟙 R')))) ≫
    lwhisker (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))
      (rwhisker (cell₂₂ (k12Gen S' S N R').hom)
        (.comp (.of (assoc P S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.of (runit P ⊗ₘ 𝟙 R'))))) ≫
    rwhisker (cell₂₁ (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom)
      (.comp (.of (assocInv (P ⊗ S') S R')) (.comp (.of (assoc P S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R'))
        (.of (runit P ⊗ₘ 𝟙 R'))))) ≫
    lwhisker (.comp (.of ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.of (assocInv (P ⊗ S') S R')))
      (cell₃₁ (tensorRightComp₃ (assoc P S' S) (𝟙 P ⊗ₘ eS) (runit P) R').hom)

/-- `sLevelGen` as a walk of five blocks on the right-nested words `sPrefixWordGen → sPrefixWordGen'`: `sWalkAGen` under `C'_R`; k5
(`lunitInvNaturalityWeak C'_R`) at the first two letters; `k6Gen` under `L•_I ⊙ (U ⊗ C'_R)`; `unitBlockMerge C'_S C'_R` under `L•_I`; `sWalkCGen`
under `L•_I ⊙ (C'_S ⊗ C'_R)`. -/
def sLevelWalkGen : (sPrefixWordGen cR cS eS M N).eval ⟶ (sPrefixWordGen' cR cS eS M N).eval :=
  lwhisker (.of cR) (sWalkAGen cS eS M N) ≫
    rwhisker (cell₂₂ (lunitInvNaturalityWeak cR).hom)
      (.comp (.of (assocInv (unitObj B) R R')) (.comp (.of ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))
        (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))))) ≫
    lwhisker (.comp (.of (lunitInv (unitObj B))) (.of (𝟙 (unitObj B) ⊗ₘ cR)))
      (rwhisker (cell₂₂ (k6Gen cS R R').hom)
        (.comp (.of ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))
          (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R'))))))) ≫
    lwhisker (.of (lunitInv (unitObj B)))
      (rwhisker (cell₂₁ (unitBlockMerge cS cR).hom)
        (.comp (.of (assocInv (S ⊗ S') R R')) (.comp (.of ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) (.comp (.of (assoc S S' S ⊗ₘ 𝟙 R'))
          (.comp (.of ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.comp (.of (runit S ⊗ₘ 𝟙 R')) (.of (N ⊗ₘ 𝟙 R')))))))) ≫
    lwhisker (.comp (.of (lunitInv (unitObj B))) (.of (cS ⊗ₘ cR))) (sWalkCGen eS M N)

/-- The hom form of `sLevelGen`: its nine cells (`coevExtract` at `M` as one atom) with the associators of `⊙` written out. -/
theorem sLevelGen_hom :
    (sLevelGen cR cS eS M N).hom =
      cR ◁ ((M ⊗ₘ 𝟙 R') ◁ (α_ _ _ _).inv) ≫ cR ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (coevExtract cR cS M).hom ▷
          ((assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R')) ≫
        (α_ _ _ _).hom ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).hom ≫ lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (α_ _ _ _).hom) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((assoc S S' S ⊗ₘ 𝟙 R') ◁ (α_ _ _ _).inv)))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁ (α_ _ _ _).inv))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').hom ▷ (N ⊗ₘ 𝟙 R'))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').inv ▷ (N ⊗ₘ 𝟙 R'))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁ (α_ _ _ _).hom))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((assoc S S' S ⊗ₘ 𝟙 R') ◁ (α_ _ _ _).hom)))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((assoc S S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ (k9Gen N R').hom))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((assoc S S' S ⊗ₘ 𝟙 R') ◁ (α_ _ _ _).inv)))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((assoc S S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS N R').hom ▷ (runit P ⊗ₘ 𝟙 R')))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((assoc S S' S ⊗ₘ 𝟙 R') ◁ (α_ _ _ _).hom)))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁ (α_ _ _ _).inv))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((k11Gen S' S N R').hom ▷ (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁ (α_ _ _ _).hom))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (α_ _ _ _).inv)) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁
          ((k12Gen S' S N R').hom ▷ ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (α_ _ _ _).hom)) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (α_ _ _ _).inv) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷
          (assocInv (P ⊗ S') S R' ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (P ⊗ S') S R' ◁
          (tensorRightComp₃ (assoc P S' S) (𝟙 P ⊗ₘ eS) (runit P) R').hom))) := by
  simp only [sLevelGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.id_comp, Category.comp_id]
  bicategory


/-- `sLevelGen`'s hom is the walk `sLevelWalkGen` (coherence: the same fifteen cells in the same order). -/
theorem sLevelGen_hom_rn : (sLevelGen cR cS eS M N).hom = sLevelWalkGen cR cS eS M N := by
  rw [sLevelGen_hom, coevExtract_hom]
  dsimp only [sLevelWalkGen, sWalkAGen, sWalkCGen, cell₂₂, cell₁₂, cell₂₁, cell₃₁, cell₁₃, lwhisker, rwhisker, rconsIso, rcons, Word.eval]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Walk

end Cattrace.MonoidalBicategory
