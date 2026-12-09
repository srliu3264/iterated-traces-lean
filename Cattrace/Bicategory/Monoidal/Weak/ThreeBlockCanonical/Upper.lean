import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The canonical forms of the upper (mirrored) three-block opening, and the transported swaps

DAG node `def_three_block_canonical_forms_upper` (G2; `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §2.1, §5; record
`coord/changes/three_block_canonical_defs.md`): the mirror of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Lower` word for word under the
dictionary of `def_shadow_functor_either_side` (tensor factors reversed, so LEFT-nested words; boxes `U_{A'} ⊗ f` in the second slot; `a ↔ a•`,
`L ↔ R` — prefix `R•_I ⊙ (R•_I ⊗ U_I)`, suffix `(R_I ⊗ U_I) ⊙ R_I`; `b_{A,A'} ↔ b_{A',A}`; `blockClose ↔ blockCloseMirror`; the strand skeletons and
cells of `Weak.ThreeBlockCanonical.Strands` with the suffix `Mirror`), over the fully weak class, for the upper side at `j = 1`
(`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, data `ShadowDatum .upper`): the level words `splitWordMirror`, `coevWordMirror`,
`closingWordMirror`, `boxWordMirror`, `evalWordTopMirror`, `evalWordBotMirror` of the opening `Cl°_1 = closedFormMirror → Φ°_3 = necklaceThreeMirror`,
and the assembly isomorphisms `assemblyTopMirror`, `assemblyBotMirror` (`topAssemblyMirror`, `botAssemblyMirror ≪≫ cyclicShiftThreeMirrorFirstIso`
whiskered into place). The level isomorphisms follow the design's reviews, as on the lower side.

Also here, MOVED VERBATIM from `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper` under their exact names in `Cattrace.ShadowDatum`
(the ruling's condition 1): the transported swaps `sigmaThreeTopMirror`, `sigmaThreeBotMirror` of DAG node `lem_shadow_three_block_swaps_compose_upper`,
which the quasistrict statement module now imports; they stay `def`s unfolding exactly as today (the cocycle modules unfold them by `simp only`).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111); steps S1°-S3° of
`lem_shadow_three_block_openings_agree_upper_weak`; the TRANSPORTED SWAPS paragraph of `def_shadow_three_block_necklace_upper`. Conventions of
`ShadowThreeBlockNecklaceUpper`; `blockCloseMirror dY Z = assocInv Y Y' Z ≫ (dY.ev ⊗ₘ 𝟙 Z) ≫ lunit Z` (`ShadowThreeBlockOpeningCellsUpper`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### The transported swaps (moved from `ShadowThreeBlockSwapsComposeUpper`) -/

/-- `Σ°^{top}_1 := (ω°^{top}_1)⁻¹ ; σ°^{top}_1 ; ω°^{bot}_3 : Φ°_3^{[1]} ≅ Φ°_3^{[3]}` (node, TRANSPORTED SWAPS).
Mirror of `sigmaThreeTop`. -/
def sigmaThreeTopMirror : necklaceThreeMirror dR dS dP M N Q ≅ necklaceThreeMirror dP dR dS Q M N :=
  (omegaTopMirror dR dS dP M N Q).symm ≪≫ sigmaTopMirror dR dS dP M N Q ≪≫ omegaBotMirror dP dR dS Q M N

/-- `Σ°^{bot}_1 := (ω°^{bot}_1)⁻¹ ; σ°^{bot}_1 ; ω°^{top}_2 : Φ°_3^{[1]} ≅ Φ°_3^{[2]}`. Mirror of `sigmaThreeBot`. -/
def sigmaThreeBotMirror : necklaceThreeMirror dR dS dP M N Q ≅ necklaceThreeMirror dS dP dR N Q M :=
  (omegaBotMirror dR dS dP M N Q).symm ≪≫ sigmaBotMirror dR dS dP M N Q ≪≫ omegaTopMirror dS dP dR N Q M

/-! ### The level words of the upper opening (mirror of `Lower`) -/

/-- Level word W1°, the fully split mirrored closed form: `Cl°_1` with `U_{R'} ⊗ ((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q))` split into its fourteen whiskered
factors (`U_{R'} ⊗ −` the second-slot box of the upper side; bracketing independence `tensorLeftMerge_assoc`). -/
abbrev splitWordMirror : unitObj B ⟶ unitObj B :=
  dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
    (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫
    (𝟙 dR.dual ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫
    (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫
    (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev

/-- Level word W2°, the coevaluations in front (`(C'_R ⊗ C'_S) ⊗ C'_P`, left-nested), the box `M` and the closing words of the pairs `S`, `P` in place. -/
abbrev coevWordMirror : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫
    (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev

/-- The closing word `K° : ((R' ⊗ S) ⊗ (S' ⊗ P)) ⊗ (P' ⊗ R) ⟶ I` of level word W3°: the two closing words in place after the boxes, the braiding
`b_{R',R}` and `E'_R`. -/
abbrev closingWordMirror : ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R) ⟶ unitObj B :=
  (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫
    (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev

/-- Level word W3°, the boxes joined to the coevaluations: `R•_I ⊙ (R•_I ⊗ U_I) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P) ⊙ (((1_R ⊗ M) ⊗ (1_S ⊗ N)) ⊗ (1_P ⊗ Q)) ⊙ K°`. -/
abbrev boxWordMirror : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ closingWordMirror dR dS dP

/-- Level word W4° (top order): the evaluations collected, the strand skeleton of the top route (`closedSkeletonTopMirror`) unassembled. -/
abbrev evalWordTopMirror : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
    closedSkeletonTopMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
    (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)

/-- Level word W4°' (bottom order): the same with `closedSkeletonBotMirror`. -/
abbrev evalWordBotMirror : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
    closedSkeletonBotMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
    (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)

/-- The assembly level of the top route: `evalWordTopMirror ≅ Φ°_3` by `topAssemblyMirror` whiskered into place. -/
def assemblyTopMirror : evalWordTopMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (topAssemblyMirror R dR.dual P dP.dual S dS.dual) _))))

/-- The assembly level of the bottom route: `evalWordBotMirror ≅ Φ°_3` by `botAssemblyMirror ≪≫ cyclicShiftThreeMirrorFirstIso` whiskered into place. -/
def assemblyBotMirror : evalWordBotMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (botAssemblyMirror R dR.dual P dP.dual S dS.dual ≪≫
      cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual) _))))

end Cattrace.ShadowDatum
