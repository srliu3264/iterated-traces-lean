import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The canonical forms of the lower three-block opening, and the transported swaps

DAG node `def_three_block_canonical_forms` (G2; `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §2.1, §2.3; record
`coord/changes/three_block_canonical_defs.md`). Over the fully weak class `SymmetricMonoidalBicategoryWeak`, for the lower side at `j = 1`
(`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, strands `X = R, Y = P, Z = S`): the RIGHT-NESTED level words of the opening
`Cl_1 = closedForm → Φ_3^{[1]} = necklaceThree` — `splitWord` (W1, fully split), `coevWord` (W2, coevaluations in front), `closingWord` and
`boxWord` (W3, boxes joined), `evalWordTop`/`evalWordBot` (W4, evaluations collected, the strand skeleton of the top/bottom route unassembled) —
and the assembly isomorphisms `assemblyTop`, `assemblyBot` to `necklaceThree` (the strand cells `topAssembly`, `botAssembly ≪≫ cyclicShiftThreeFirstIso`
of `Weak.ThreeBlockCanonical.Strands`, whiskered into place). The level ISOMORPHISMS `splitIso`, `coevLevel`, `boxLevel`, `evalLevelTop/Bot` and
`canonicalOpen`, `canonicalOpenBot` follow once the design's reviews are complete (CANONICAL_FORMS.md §2.1; estimate 1.5-2 hand-days).

Also here, MOVED VERBATIM from `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose` (l. 42-49) under their exact names in `Cattrace.ShadowDatum`
(the ruling's condition 1): the transported swaps `sigmaThreeTop`, `sigmaThreeBot` of DAG node `lem_shadow_three_block_swaps_compose_lower`, which
the quasistrict statement module now imports; they stay `def`s unfolding to `(omegaTop …).symm ≪≫ sigmaTop … ≪≫ omegaBot …` as today, since the
cocycle modules unfold them by `simp only`. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111); steps
S1-S3 of `lem_shadow_three_block_openings_agree_lower_weak` (the canonical order), the TRANSPORTED SWAPS paragraph of
`def_shadow_three_block_necklace_lower`. Conventions of `ShadowThreeBlockNecklace`; `1_R = 𝟙 dR.dual`; `blockClose dY Z = assoc Z Y' Y ≫
(𝟙 Z ⊗ₘ dY.ev) ≫ runit Z` (`ShadowThreeBlockOpeningCells`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### The transported swaps (moved from `ShadowThreeBlockSwapsCompose`) -/

/-- `Σ^{top}_1 := (ω^{top}_1)⁻¹ ; σ^{top}_1 ; ω^{bot}_3 : Φ_3^{[1]} ≅ Φ_3^{[3]}` (node, TRANSPORTED SWAPS). -/
def sigmaThreeTop : necklaceThree dR dS dP M N Q ≅ necklaceThree dP dR dS Q M N :=
  (omegaTop dR dS dP M N Q).symm ≪≫ sigmaTop dR dS dP M N Q ≪≫ omegaBot dP dR dS Q M N

/-- `Σ^{bot}_1 := (ω^{bot}_1)⁻¹ ; σ^{bot}_1 ; ω^{top}_2 : Φ_3^{[1]} ≅ Φ_3^{[2]}`. -/
def sigmaThreeBot : necklaceThree dR dS dP M N Q ≅ necklaceThree dS dP dR N Q M :=
  (omegaBot dR dS dP M N Q).symm ≪≫ sigmaBot dR dS dP M N Q ≪≫ omegaTop dS dP dR N Q M

/-! ### The level words of the lower opening -/

/-- Level word W1, the fully split closed form: `Cl_1` with `((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q)) ⊗ 1_R` split into its fourteen whiskered
factors (`splitIso : closedForm ≅ splitWord` = the rfl-unfolding of `Sh_R` and twelve `tensorRightComp⁻¹`; bracketing independence
`tensorRightMerge_assoc`). -/
abbrev splitWord : unitObj B ⟶ unitObj B :=
  dR.coev ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
    (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫
    (N ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫
    (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫
    (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

/-- Level word W2, the coevaluations in front (`C'_P`, then `C'_S`, beside `C'_R`), the boxes and the closing words of the pairs `S`, `P`
still in place: `L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ (U ⊗ (U ⊗ (M ⊗ 1))) ⊙ (U ⊗ a•) ⊙ (U ⊗ (blockClose dS S ⊗ 1)) ⊙ (U ⊗ (N ⊗ 1)) ⊙ a• ⊙
(blockClose dP P ⊗ 1) ⊙ (Q ⊗ 1) ⊙ b_{R,R'} ⊙ E'_R`. -/
abbrev coevWord : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS S ⊗ₘ 𝟙 dR.dual)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫
    (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

/-- The closing word `K : Bx ⊗ (By ⊗ Bz) ⟶ I` of level word W3: the two closing words `blockClose dS P`, `blockClose dP R` in place after
the boxes, the braiding `b_{R,R'}` and `E'_R` (no evaluation moved yet). -/
abbrev closingWord : (R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) ⟶ unitObj B :=
  (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
    (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual ≫
    (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

/-- Level word W3, the boxes joined to the coevaluations (`N` before `blockClose dS`, `Q` before `blockClose dP`):
`L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ ((Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗ (M ⊗ 1_R))) ⊙ K`. -/
abbrev boxWord : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ closingWord dR dS dP

/-- Level word W4 (top order): the evaluations collected, the strand skeleton of the top route (`closedSkeletonTop`) not yet assembled. -/
abbrev evalWordTop : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
    closedSkeletonTop R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
    (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)

/-- Level word W4' (bottom order): the same with the strand skeleton of the bottom route (`closedSkeletonBot`). -/
abbrev evalWordBot : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
    closedSkeletonBot R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
    (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)

/-- The assembly level of the top route: `evalWordTop ≅ Φ_3` by `topAssembly` whiskered into place. -/
def assemblyTop : evalWordTop dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (topAssembly R dR.dual P dP.dual S dS.dual) _))))

/-- The assembly level of the bottom route: `evalWordBot ≅ Φ_3` by `botAssembly ≪≫ cyclicShiftThreeFirstIso` whiskered into place. -/
def assemblyBot : evalWordBot dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (botAssembly R dR.dual P dP.dual S dS.dual ≪≫ cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual) _))))

end Cattrace.ShadowDatum
