import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The Σ-half of the three-block canonical forms: swap words, compatibility cells, unit cells, intrinsic swaps, residue sides (both sides)

DAG node `def_three_block_compat_cells` (G2; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §2.2-§2.3 v3; record
`coord/changes/three_block_canonical_defs.md`, ruling (a)). Every declaration is MOVED VERBATIM — same fully qualified name, namespace and docstring —
from `Cattrace.Paper.ThreeBlockCyclicShiftCompat` (sections Words l. 55-74, the definitions of Swaps l. 123-240 and UnitEnds l. 293-415), its Mirror
(l. 55-74, 122-228, 294-400) and `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose/G1Intrinsic` (in full) with
`…Upper/G1IntrinsicMirror` (in full), and `stbs_tgtNat_inv` / `stbsm_tgtNat_inv` of `…SwapsCompose/G1Compose` l. 39 / `…Upper/G1ComposeMirror` l. 42 (G1's
decision of 2026-11-13, design v3.2 §15), the binder weakened from `[SymmetricMonoidalBicategory B]` to `[SymmetricMonoidalBicategoryWeak B]`
(the unit cells `braidUnit*` and `cyclicShift(Mirror)Braid` are stated over the symmetric weak class in their modules, so the whole module takes it; the
probe's binder); rightB's GEN2 probe (2026-11-13) compiled every one of them under these binders with no cast token; the quasistrict
theorems (`threeBlockSwapsResidue`, `…Prefix`, `…Suffix`, the Mirrors; G1's proof modules) stay in their modules and import this one. Source: Campbell–Ponto,
proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); DAG nodes `lem_three_block_cyclic_shift_compat` (Σ),
`lem_shadow_three_block_swaps_compose_{lower,upper}` S1-S7, `lem_three_block_braiding_modification` (Ξ, Ξ'). Conventions as in the source modules.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ## Lower side: the words (`Paper.ThreeBlockCyclicShiftCompat` section Words) -/

section Words

variable (X Y Z : B)

/-- `Λ_{X,Y,Z} ⊙ a_{X,Y,Z} : Y ⊗ (Z ⊗ X) → X ⊗ (Y ⊗ Z)`: the braiding word of two successive swaps (`Y` carried past
`Z ⊗ X`, then `Z` past `X ⊗ Y`), ending at the right-nested word of the necklace. -/
abbrev threeBlockSrcA : Y ⊗ (Z ⊗ X) ⟶ X ⊗ (Y ⊗ Z) :=
  threeBlockSrc X Y Z ≫ assoc X Y Z
/-- `Ρ_{X,Y,Z} ⊙ a_{X,Y,Z} : Y ⊗ (Z ⊗ X) → X ⊗ (Y ⊗ Z)`: the braiding word of one swap carrying `X` past `Y ⊗ Z`. -/
abbrev threeBlockTgtA : Y ⊗ (Z ⊗ X) ⟶ X ⊗ (Y ⊗ Z) :=
  threeBlockTgt X Y Z ≫ assoc X Y Z
/-- `Ξ_{X,Y,Z} ▷ a_{X,Y,Z}`: the three-block braiding modification of `lem_three_block_braiding_modification`
between the two words. -/
def threeBlockXiIsoA : threeBlockSrcA X Y Z ≅ threeBlockTgtA X Y Z :=
  whiskerRightIso (threeBlockXiIso X Y Z) (assoc X Y Z)

end Words

/-! ## Lower side: the compatibility cells and the residue sides (section Swaps, definitions) -/

section Swaps

variable (X X' Y Y' Z Z' : B)

/-- The strand-level content of `Σ^{top}_j = (ω^{top}_j)⁻¹ ; σ^{top}_j ; ω^{bot}_{j+2}`: `Θ_{X,Y}` of
`lem_cyclic_shift_braiding_compat` at the opened strand `(Y ⊗ Z') ⊗ Z` (the (s3) cell of `sigmaTop` after the
(w4) cells of `ω^{top}_j` have replaced the strand `Y` of its two-block shift by the opened pair), transported
to the three-block shifts: the braiding `b_{By⊗Bz,Bx}` crosses `a•_{Y⊗Z',Z,X'}` and the rebracketing `rebr`
of `cyclicShiftThree` by the pseudonaturality of `b` (QS.2 casts), the units of `a` adjust the bracketing, and
`cyclicShiftThreeFirstIso Y Y' Z Z' X X'` identifies the bottom route of `ω^{bot}_{j+2}` with
`cyclicShiftThree Y Y' Z Z' X X'`. -/
def swapTopBlock :
    threeBlockTgtA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z' ≅
      cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockTgtA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    -- `a•_{Bx,By,Bz} ⊙ a_{Bx,By,Bz}` cancelled
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ (Z ⊗ X')) (X ⊗ Y'))
      (whiskerRightIso (assocCounit (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (cyclicShiftThree X X' Y Y' Z Z')) ≪⊗≫
    -- the braiding crosses `a•_{Y⊗Z',Z,X'}` (QS.2)
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y'))
      (whiskerRightIso (braidNat (assocInv (Y ⊗ Z') Z X') (𝟙 (X ⊗ Y'))).symm
        (cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y' ≫
          (𝟙 (X' ⊗ X) ⊗ₘ
            (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))) ≪⊗≫
    -- `Θ_{X,(Y⊗Z')⊗Z}`
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')))
      (whiskerRightIso (cyclicShiftBraid X X' ((Y ⊗ Z') ⊗ Z) Y')
        (𝟙 (X' ⊗ X) ⊗ₘ
          (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))) ≪⊗≫
    -- the braiding crosses `rebr` (QS.2)
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
        cyclicShift ((Y ⊗ Z') ⊗ Z) Y' X X')
      (braidNat (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)
        (𝟙 (X' ⊗ X))).symm ≪⊗≫
    -- `a_{Ey,Ez,Ex} ⊙ a•_{Ey,Ez,Ex}` inserted
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
        cyclicShift ((Y ⊗ Z') ⊗ Z) Y' X X' ≫
        ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)))
      (whiskerRightIso (assocUnit (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X))
        (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ≪⊗≫
    -- the bottom route of `ω^{bot}_{j+2}` identified with `cyclicShiftThree Y Y' Z Z' X X'`
    whiskerRightIso (cyclicShiftThreeFirstIso Y Y' Z Z' X X')
      (assocInv (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X) ≫ braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ≪⊗≫
    -- `a•_{Ex,Ey,Ez} ⊙ a_{Ex,Ey,Ez}` inserted
    whiskerLeftIso (cyclicShiftThree Y Y' Z Z' X X' ≫ assocInv (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X) ≫
        braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))
      (assocCounit (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).symm ≪⊗≫
    Iso.refl _
/-- The strand-level content of `Σ^{bot}_j = (ω^{bot}_j)⁻¹ ; σ^{bot}_j ; ω^{top}_{j+1}`: `Θ_{X,Z}` of
`lem_cyclic_shift_braiding_compat` at the opened strand `(X ⊗ Y') ⊗ Y` (the (s3) cell of `sigmaBot` after the
(w4) cells of `ω^{bot}_j` have replaced the strand `X` of its two-block shift by the opened pair), transported to
the three-block shifts: `cyclicShiftThreeFirstIso X X' Y Y' Z Z'` brings `cyclicShiftThree X X' Y Y' Z Z'` to
the bottom route of `ω^{bot}_j`, the unit of `a` cancels `a_{Bx,By,Bz} ⊙ a•_{Bx,By,Bz}`, the braiding `b_{Bz,Bx⊗By}`
crosses `a•_{X⊗Y',Y,Z'}` and `φ` by the pseudonaturality of `b` (QS.2 casts), and the result is
`cyclicShiftThree Z Z' X X' Y Y'` (the shift of `Φ_3^{[j+1]}`, whose second slot holds the opened pair) followed
by `b_{Ez,Ex⊗Ey} ⊙ a`. -/
def swapBotBlock :
    braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z')) ≫ assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫
        cyclicShiftThree X X' Y Y' Z Z' ≅
      cyclicShiftThree Z Z' X X' Y Y' ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    -- the shift in its first-block form
    whiskerLeftIso (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z')) ≫ assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X'))
      (cyclicShiftThreeFirstIso X X' Y Y' Z Z').symm ≪⊗≫
    -- `a_{Bx,By,Bz} ⊙ a•_{Bx,By,Bz}` cancelled
    whiskerLeftIso (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z')))
      (whiskerRightIso (assocUnit (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')).symm
        ((assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫ cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the braiding crosses `a•_{X⊗Y',Y,Z'}` (QS.2)
    whiskerRightIso (braidNat (𝟙 (Z ⊗ X')) (assocInv (X ⊗ Y') Y Z')).symm
      (cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    -- `Θ_{(X⊗Y')⊗Y,Z}`
    whiskerLeftIso (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z')
      (whiskerRightIso (cyclicShiftBraid ((X ⊗ Y') ⊗ Y) X' Z Z')
        (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the braiding crosses `φ` (QS.2)
    whiskerLeftIso ((𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ cyclicShift Z Z' ((X ⊗ Y') ⊗ Y) X')
      (whiskerRightIso
        (braidNat (𝟙 (Z' ⊗ Z))
          (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)).symm
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _
/-- The left side of (Σ) at the block level: `Σ^{top}_j` after S1-S6, `Ξ` at the blocks after the boxes
(`threeBlockXi_naturality` at the coevaluations and the boxes, S5), `swapTopBlock`, `Ξ⁻¹` at the blocks before the
evaluations (`threeBlockXi_naturality` at the evaluations, S6). -/
def swapsResidueTop :
    threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z' ≅
      cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  whiskerRightIso (threeBlockXiIsoA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (cyclicShiftThree X X' Y Y' Z Z') ≪≫
    swapTopBlock X X' Y Y' Z Z' ≪≫
    whiskerLeftIso (cyclicShiftThree Y Y' Z Z' X X')
      (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).symm
/-- The right side of (Σ) at the block level: `Σ^{bot}_j ; Σ^{bot}_{j+1}` after S1-S6, the pasting of
`swapBotBlock X X' Y Y' Z Z'` and `swapBotBlock Z Z' X X' Y Y'` along the common shift
`cyclicShiftThree Z Z' X X' Y Y'` of `Φ_3^{[j+1]}`. -/
def swapsResidueBot :
    threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z' ≅
      cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z'))
      (swapBotBlock X X' Y Y' Z Z') ≪⊗≫
    whiskerRightIso (swapBotBlock Z Z' X X' Y Y')
      (braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    Iso.refl _

end Swaps

/-! ## Lower side: the unit cells (section UnitEnds, definitions) -/

section UnitEnds

variable (B)

/-- The unit cell of `Σ^{top}_j` at the prefix `L•_I ⊙ (U_I ⊗ L•_I)` of the necklace, at the strand level: the
(s1) cell `braidUnitLunitInvIso⁻¹` of `sigmaTop` inserts `b_{I,I}` after `L•_I`, the pseudonaturality of `b` at
`(L•_I, U_I)` (QS.2) carries it past `U_I ⊗ L•_I`, `lunitInvUnitSplit` restores the prefix, and the counit of `a`
completes the word `Ρ_{I,I,I} ⊙ a_{I,I,I}`. -/
def unitSwapTopPre :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        threeBlockTgtA (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso braidUnitLunitInvIso.symm (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B))
      (braidNat (lunitInv (unitObj B)) (𝟙 (unitObj B))).symm ≪⊗≫
    whiskerRightIso lunitInvUnitSplit (braid (unitObj B ⊗ unitObj B) (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B))
      (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm ≪⊗≫
    Iso.refl _
/-- The unit cell of `Σ^{bot}_j` at the prefix, at the strand level: the counit of `a`, `lunitInvUnitSplit⁻¹`,
the (s1) cell `braidUnitLunitInvIso⁻¹` of `sigmaBot` inserting `b_{I,I}` after `L•_I`, and the pseudonaturality
of `b` at `(U_I, L•_I)` (QS.2) carrying it past `L•_I ⊗ U_I` into the word `b_{I,I⊗I} ⊙ a_{I,I,I}`. -/
def unitSwapBotPre :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)))
      (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm ≪⊗≫
    whiskerRightIso lunitInvUnitSplit.symm (assoc (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    whiskerRightIso braidUnitLunitInvIso.symm
      ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso (braidNat (𝟙 (unitObj B)) (lunitInv (unitObj B))).symm
        (assoc (unitObj B) (unitObj B) (unitObj B))) ≪⊗≫
    Iso.refl _
/-- The unit cell of `Σ^{top}_j` at the suffix `(U_I ⊗ L_I) ⊙ L_I`, at the strand level: the counit of `a`, the
pseudonaturality of `b` at `(L_I, U_I)` (QS.2), the (s4) cell `braidUnitLunitIso` of `sigmaTop`,
`lunitUnitMerge` and the counit of `a`. -/
def unitSwapTopSuf :
    threeBlockTgtA (unitObj B) (unitObj B) (unitObj B) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) ≅
      (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        braid (unitObj B ⊗ unitObj B) (unitObj B))
      (whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B))
        ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B))
      (whiskerRightIso (braidNat (lunit (unitObj B)) (𝟙 (unitObj B))).symm (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      braidUnitLunitIso ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) lunitUnitMerge ≪⊗≫
    whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B))
      ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _
/-- The unit cell of `Σ^{bot}_j` at the suffix, at the strand level: `lunitUnitMerge⁻¹`, the pseudonaturality
of `b` at `(U_I, L_I)` (QS.2), and the (s4) cell `braidUnitLunitIso` of `sigmaBot`. -/
def unitSwapBotSuf :
    braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) ≅
      (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (unitObj B) (unitObj B ⊗ unitObj B)) lunitUnitMerge.symm ≪⊗≫
    whiskerRightIso (braidNat (𝟙 (unitObj B)) (lunit (unitObj B))).symm (lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) braidUnitLunitIso ≪⊗≫
    Iso.refl _
/-- The left side of (Σ) at the prefix: the prefix cell of `Σ^{top}_j` followed by `Ξ_{I,I,I}⁻¹` (the cell
`threeBlockXi_naturality` leaves at the prefix in S5). -/
def unitResidueTopPre :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        threeBlockSrcA (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫ unitSwapTopPre B ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)))
      (threeBlockXiIsoA (unitObj B) (unitObj B) (unitObj B)).symm ≪⊗≫
    Iso.refl _
/-- The right side of (Σ) at the prefix: the prefix cells of `Σ^{bot}_j` and of `Σ^{bot}_{j+1}`. -/
def unitResidueBotPre :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        threeBlockSrcA (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫ unitSwapBotPre B ≪⊗≫
    whiskerRightIso (unitSwapBotPre B)
      (braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    Iso.refl _
/-- The left side of (Σ) at the suffix: `Ξ_{I,I,I}` (the cell `threeBlockXi_naturality` leaves at the suffix in
S6) followed by the suffix cell of `Σ^{top}_j`. -/
def unitResidueTopSuf :
    threeBlockSrcA (unitObj B) (unitObj B) (unitObj B) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) ≅
      (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (threeBlockXiIsoA (unitObj B) (unitObj B) (unitObj B))
      ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    unitSwapTopSuf B ≪⊗≫ Iso.refl _
/-- The right side of (Σ) at the suffix: the suffix cells of `Σ^{bot}_j` (on the last braiding) and of
`Σ^{bot}_{j+1}`. -/
def unitResidueBotSuf :
    threeBlockSrcA (unitObj B) (unitObj B) (unitObj B) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) ≅
      (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (unitObj B) (unitObj B ⊗ unitObj B) ≫
        assoc (unitObj B) (unitObj B) (unitObj B))
      (unitSwapBotSuf B) ≪⊗≫
    unitSwapBotSuf B ≪⊗≫ Iso.refl _

end UnitEnds

/-! ## Upper side (mirror) -/

section WordsMirror

variable (X Y Z : B)

/-- `Λ'_{X,Y,Z} ⊙ a•_{X,Y,Z} : (Z ⊗ X) ⊗ Y → (X ⊗ Y) ⊗ Z`: the braiding word of two successive mirrored swaps
(`Y` carried past `Z ⊗ X`, then `X` past `Y ⊗ Z`, each from the last place to the first), ending at the left-nested
word of the mirrored necklace. Mirror of `threeBlockSrcA`. -/
abbrev threeBlockSrcA' : (Z ⊗ X) ⊗ Y ⟶ (X ⊗ Y) ⊗ Z :=
  threeBlockSrc' X Y Z ≫ assocInv X Y Z
/-- `Ρ'_{X,Y,Z} ⊙ a•_{X,Y,Z} : (Z ⊗ X) ⊗ Y → (X ⊗ Y) ⊗ Z`: the braiding word of one mirrored swap carrying `Z` from the
first place to the last. Mirror of `threeBlockTgtA`. -/
abbrev threeBlockTgtA' : (Z ⊗ X) ⊗ Y ⟶ (X ⊗ Y) ⊗ Z :=
  threeBlockTgt' X Y Z ≫ assocInv X Y Z
/-- `Ξ'_{X,Y,Z} ▷ a•_{X,Y,Z}`. Mirror of `threeBlockXiIsoA`. -/
def threeBlockXiIsoA' : threeBlockSrcA' X Y Z ≅ threeBlockTgtA' X Y Z :=
  whiskerRightIso (threeBlockXiIso' X Y Z) (assocInv X Y Z)

end WordsMirror

section SwapsMirror

variable (X X' Y Y' Z Z' : B)

/-- The strand-level content of `Σ°^{top}_j = (ω°^{top}_j)⁻¹ ; σ°^{top}_j ; ω°^{bot}_{j+2}`: `Θ^{mir}_{X,Y}` of
`lem_cyclic_shift_braiding_compat_mirror` at the opened strand `Z ⊗ (Z' ⊗ Y)` (the (s3°) cell of `sigmaTopMirror`
after the (w4°) cells of `ω°^{top}_j` have replaced the strand `Y` of its two-block shift by the opened pair),
transported to the mirrored three-block shifts: the braiding `b_{Bx°,Bz°⊗By°}` crosses `a_{X',Z,Z'⊗Y}` and the
rebracketing of `cyclicShiftThreeMirror` by the pseudonaturality of `b` (QS.2 casts), the units of `a` adjust the
bracketing, and `cyclicShiftThreeMirrorFirstIso Y Y' Z Z' X X'` identifies the route of `ω°^{bot}_{j+2}` with
`cyclicShiftThreeMirror Y Y' Z Z' X X'`. Mirror of `swapTopBlock`. -/
def swapTopBlockMirror :
    threeBlockTgtA' (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ cyclicShiftThreeMirror X X' Y Y' Z Z' ≅
      cyclicShiftThreeMirror Y Y' Z Z' X X' ≫ threeBlockTgtA' (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  Iso.refl _ ≪⊗≫
    -- `a_{Bz°,By°,Bx°} ⊙ a•_{Bz°,By°,Bx°}` cancelled
    whiskerLeftIso (assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ braid (Y' ⊗ X) ((X' ⊗ Z) ⊗ (Z' ⊗ Y)))
      (whiskerRightIso (assocUnit (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X)).symm
        (cyclicShiftThreeMirror X X' Y Y' Z Z')) ≪⊗≫
    -- the braiding crosses `a_{X',Z,Z'⊗Y}` (QS.2)
    whiskerLeftIso (assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y))
      (whiskerRightIso (braidNat (𝟙 (Y' ⊗ X)) (assoc X' Z (Z' ⊗ Y))).symm
        (cyclicShiftMirror X X' (Z ⊗ (Z' ⊗ Y)) Y' ≫
          ((assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y')) ⊗ₘ
            𝟙 (X ⊗ X')))) ≪⊗≫
    -- `Θ^{mir}_{X,Z⊗(Z'⊗Y)}`
    whiskerLeftIso (assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ (𝟙 (Y' ⊗ X) ⊗ₘ assoc X' Z (Z' ⊗ Y)))
      (whiskerRightIso (cyclicShiftMirrorBraid X X' (Z ⊗ (Z' ⊗ Y)) Y')
        ((assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y')) ⊗ₘ
          𝟙 (X ⊗ X'))) ≪⊗≫
    -- the braiding crosses the rebracketing (QS.2)
    whiskerLeftIso (assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ (𝟙 (Y' ⊗ X) ⊗ₘ assoc X' Z (Z' ⊗ Y)) ≫
        cyclicShiftMirror (Z ⊗ (Z' ⊗ Y)) Y' X X')
      (braidNat (𝟙 (X ⊗ X'))
        (assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y'))).symm ≪⊗≫
    -- `a•_{Ex°,Ez°,Ey°} ⊙ a_{Ex°,Ez°,Ey°}` inserted
    whiskerLeftIso (assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ (𝟙 (Y' ⊗ X) ⊗ₘ assoc X' Z (Z' ⊗ Y)) ≫
        cyclicShiftMirror (Z ⊗ (Z' ⊗ Y)) Y' X X' ≫
        (𝟙 (X ⊗ X') ⊗ₘ (assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y'))))
      (whiskerRightIso (assocCounit (X ⊗ X') (Z ⊗ Z') (Y ⊗ Y')).symm
        (braid (X ⊗ X') ((Z ⊗ Z') ⊗ (Y ⊗ Y')))) ≪⊗≫
    -- the route of `ω°^{bot}_{j+2}` identified with `cyclicShiftThreeMirror Y Y' Z Z' X X'`
    whiskerRightIso (cyclicShiftThreeMirrorFirstIso Y Y' Z Z' X X')
      (assoc (X ⊗ X') (Z ⊗ Z') (Y ⊗ Y') ≫ braid (X ⊗ X') ((Z ⊗ Z') ⊗ (Y ⊗ Y'))) ≪⊗≫
    -- `a_{Ez°,Ey°,Ex°} ⊙ a•_{Ez°,Ey°,Ex°}` inserted
    whiskerLeftIso (cyclicShiftThreeMirror Y Y' Z Z' X X' ≫ assoc (X ⊗ X') (Z ⊗ Z') (Y ⊗ Y') ≫
        braid (X ⊗ X') ((Z ⊗ Z') ⊗ (Y ⊗ Y')))
      (assocUnit (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) ≪⊗≫
    Iso.refl _
/-- The strand-level content of `Σ°^{bot}_j = (ω°^{bot}_j)⁻¹ ; σ°^{bot}_j ; ω°^{top}_{j+1}`: `Θ^{mir}_{X,Z}` at the
opened strand `Y ⊗ (Y' ⊗ X)` (the (s3°) cell of `sigmaBotMirror` after the (w4°) cells of `ω°^{bot}_j` have
replaced the strand `X` of its two-block shift by the opened pair), transported to the mirrored three-block shifts:
`cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z'` brings `cyclicShiftThreeMirror X X' Y Y' Z Z'` to the route of
`ω°^{bot}_j`, the counit of `a` cancels `a•_{Bz°,By°,Bx°} ⊙ a_{Bz°,By°,Bx°}`, the braiding `b_{By°⊗Bx°,Bz°}` crosses
`a_{Z',Y,Y'⊗X}` and `φ°` by the pseudonaturality of `b` (QS.2 casts), and the result is
`cyclicShiftThreeMirror Z Z' X X' Y Y'` (the shift of `Φ°_3^{[j+1]}`) followed by `b_{Ey°⊗Ex°,Ez°} ⊙ a•`. Mirror of
`swapBotBlock`. -/
def swapBotBlockMirror :
    braid ((Z' ⊗ Y) ⊗ (Y' ⊗ X)) (X' ⊗ Z) ≫ assocInv (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫
        cyclicShiftThreeMirror X X' Y Y' Z Z' ≅
      cyclicShiftThreeMirror Z Z' X X' Y Y' ≫ braid ((Y ⊗ Y') ⊗ (X ⊗ X')) (Z ⊗ Z') ≫
        assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  Iso.refl _ ≪⊗≫
    -- the shift in its first-block form
    whiskerLeftIso (braid ((Z' ⊗ Y) ⊗ (Y' ⊗ X)) (X' ⊗ Z) ≫ assocInv (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X))
      (cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z').symm ≪⊗≫
    -- `a•_{Bz°,By°,Bx°} ⊙ a_{Bz°,By°,Bx°}` cancelled
    whiskerLeftIso (braid ((Z' ⊗ Y) ⊗ (Y' ⊗ X)) (X' ⊗ Z))
      (whiskerRightIso (assocCounit (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X))
        ((𝟙 (X' ⊗ Z) ⊗ₘ assoc Z' Y (Y' ⊗ X)) ≫ cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z' ≫
          (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫
          assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    -- the braiding crosses `a_{Z',Y,Y'⊗X}` (QS.2)
    whiskerRightIso (braidNat (assoc Z' Y (Y' ⊗ X)) (𝟙 (X' ⊗ Z))).symm
      (cyclicShiftMirror (Y ⊗ (Y' ⊗ X)) X' Z Z' ≫
        (𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫
        assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) ≪⊗≫
    -- `Θ^{mir}_{Y⊗(Y'⊗X),Z}`
    whiskerLeftIso (assoc Z' Y (Y' ⊗ X) ⊗ₘ 𝟙 (X' ⊗ Z))
      (whiskerRightIso (cyclicShiftMirrorBraid (Y ⊗ (Y' ⊗ X)) X' Z Z')
        ((𝟙 (Z ⊗ Z') ⊗ₘ (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≫
          assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    -- the braiding crosses `φ°` (QS.2)
    whiskerLeftIso ((assoc Z' Y (Y' ⊗ X) ⊗ₘ 𝟙 (X' ⊗ Z)) ≫ cyclicShiftMirror Z Z' (Y ⊗ (Y' ⊗ X)) X')
      (whiskerRightIso
        (braidNat (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))
          (𝟙 (Z ⊗ Z'))).symm
        (assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X'))) ≪⊗≫
    Iso.refl _
/-- The left side of (Σ°) at the block level: `Σ°^{top}_j` after S1°-S6°, `Ξ'` at the blocks after the boxes
(`threeBlockXi'_naturality` at the coevaluations and the boxes, S5°), `swapTopBlockMirror`, `Ξ'⁻¹` at the blocks before
the evaluations (S6°). Mirror of `swapsResidueTop`. -/
def swapsResidueTopMirror :
    threeBlockSrcA' (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ cyclicShiftThreeMirror X X' Y Y' Z Z' ≅
      cyclicShiftThreeMirror Y Y' Z Z' X X' ≫ threeBlockSrcA' (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  whiskerRightIso (threeBlockXiIsoA' (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X))
      (cyclicShiftThreeMirror X X' Y Y' Z Z') ≪≫
    swapTopBlockMirror X X' Y Y' Z Z' ≪≫
    whiskerLeftIso (cyclicShiftThreeMirror Y Y' Z Z' X X')
      (threeBlockXiIsoA' (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')).symm
/-- The right side of (Σ°) at the block level: `Σ°^{bot}_j ; Σ°^{bot}_{j+1}` after S1°-S6°, the pasting of
`swapBotBlockMirror X X' Y Y' Z Z'` and `swapBotBlockMirror Z Z' X X' Y Y'` along the common shift
`cyclicShiftThreeMirror Z Z' X X' Y Y'` of `Φ°_3^{[j+1]}`. Mirror of `swapsResidueBot`. -/
def swapsResidueBotMirror :
    threeBlockSrcA' (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ cyclicShiftThreeMirror X X' Y Y' Z Z' ≅
      cyclicShiftThreeMirror Y Y' Z Z' X X' ≫ threeBlockSrcA' (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid ((Y' ⊗ X) ⊗ (X' ⊗ Z)) (Z' ⊗ Y) ≫ assocInv (Z' ⊗ Y) (Y' ⊗ X) (X' ⊗ Z))
      (swapBotBlockMirror X X' Y Y' Z Z') ≪⊗≫
    whiskerRightIso (swapBotBlockMirror Z Z' X X' Y Y')
      (braid ((Y ⊗ Y') ⊗ (X ⊗ X')) (Z ⊗ Z') ≫ assocInv (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) ≪⊗≫
    Iso.refl _

end SwapsMirror

section UnitEndsMirror

variable (B)

/-- The unit cell of `Σ°^{top}_j` at the prefix `R•_I ⊙ (R•_I ⊗ U_I)` of the mirrored necklace: the (s1°) cell
`braidUnitRunitInvIso⁻¹` of `sigmaTopMirror` inserts `b_{I,I}` after `R•_I`, the pseudonaturality of `b` at
`(U_I, R•_I)` (QS.2) carries it past `R•_I ⊗ U_I`, `runitInvUnitSplit` restores the prefix, and the unit of `a`
completes the word `Ρ'_{I,I,I} ⊙ a•_{I,I,I}`. Mirror of `unitSwapTopPre`. -/
def unitSwapTopPreMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        threeBlockTgtA' (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso braidUnitRunitInvIso.symm (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (braidNat (𝟙 (unitObj B)) (runitInv (unitObj B))).symm ≪⊗≫
    whiskerRightIso runitInvUnitSplit (braid (unitObj B) (unitObj B ⊗ unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B))
      (assocUnit (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    Iso.refl _
/-- The unit cell of `Σ°^{bot}_j` at the prefix: the unit of `a`, `runitInvUnitSplit⁻¹`, the (s1°) cell
`braidUnitRunitInvIso⁻¹` of `sigmaBotMirror`, and the pseudonaturality of `b` at `(R•_I, U_I)` (QS.2) carrying
`b_{I,I}` past `U_I ⊗ R•_I` into the word `b_{I⊗I,I} ⊙ a•_{I,I,I}`. Mirror of `unitSwapBotPre`. -/
def unitSwapBotPreMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      (assocUnit (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    whiskerRightIso runitInvUnitSplit.symm (assocInv (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    whiskerRightIso braidUnitRunitInvIso.symm
      ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso (braidNat (runitInv (unitObj B)) (𝟙 (unitObj B))).symm
        (assocInv (unitObj B) (unitObj B) (unitObj B))) ≪⊗≫
    Iso.refl _
/-- The unit cell of `Σ°^{top}_j` at the suffix `(R_I ⊗ U_I) ⊙ R_I`: the unit of `a`, the pseudonaturality of `b` at
`(U_I, R_I)` (QS.2), the (s4°) cell `braidUnitRunitIso` of `sigmaTopMirror`, `runitUnitMerge` and the unit of `a`.
Mirror of `unitSwapTopSuf`. -/
def unitSwapTopSufMirror :
    threeBlockTgtA' (unitObj B) (unitObj B) (unitObj B) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) ≅
      (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫
        braid (unitObj B) (unitObj B ⊗ unitObj B))
      (whiskerRightIso (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
        ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
      (whiskerRightIso (braidNat (𝟙 (unitObj B)) (runit (unitObj B))).symm (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫
        (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)))
      braidUnitRunitIso ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) runitUnitMerge ≪⊗≫
    whiskerRightIso (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
      ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _
/-- The unit cell of `Σ°^{bot}_j` at the suffix: `runitUnitMerge⁻¹`, the pseudonaturality of `b` at `(R_I, U_I)`
(QS.2), and the (s4°) cell `braidUnitRunitIso` of `sigmaBotMirror`. Mirror of `unitSwapBotSuf`. -/
def unitSwapBotSufMirror :
    braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) ≅
      (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (unitObj B ⊗ unitObj B) (unitObj B)) runitUnitMerge.symm ≪⊗≫
    whiskerRightIso (braidNat (runit (unitObj B)) (𝟙 (unitObj B))).symm (runit (unitObj B)) ≪⊗≫
    whiskerLeftIso (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) braidUnitRunitIso ≪⊗≫
    Iso.refl _
/-- The left side of (Σ°) at the prefix: the prefix cell of `Σ°^{top}_j` followed by `Ξ'_{I,I,I}⁻¹`. -/
def unitResidueTopPreMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        threeBlockSrcA' (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫ unitSwapTopPreMirror B ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      (threeBlockXiIsoA' (unitObj B) (unitObj B) (unitObj B)).symm ≪⊗≫
    Iso.refl _
/-- The right side of (Σ°) at the prefix: the prefix cells of `Σ°^{bot}_j` and of `Σ°^{bot}_{j+1}`. -/
def unitResidueBotPreMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        threeBlockSrcA' (unitObj B) (unitObj B) (unitObj B) :=
  Iso.refl _ ≪⊗≫ unitSwapBotPreMirror B ≪⊗≫
    whiskerRightIso (unitSwapBotPreMirror B)
      (braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    Iso.refl _
/-- The left side of (Σ°) at the suffix: `Ξ'_{I,I,I}` followed by the suffix cell of `Σ°^{top}_j`. -/
def unitResidueTopSufMirror :
    threeBlockSrcA' (unitObj B) (unitObj B) (unitObj B) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) ≅
      (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (threeBlockXiIsoA' (unitObj B) (unitObj B) (unitObj B))
      ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    unitSwapTopSufMirror B ≪⊗≫ Iso.refl _
/-- The right side of (Σ°) at the suffix: the suffix cells of `Σ°^{bot}_j` (on the last braiding) and of
`Σ°^{bot}_{j+1}`. -/
def unitResidueBotSufMirror :
    threeBlockSrcA' (unitObj B) (unitObj B) (unitObj B) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) ≅
      (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (unitObj B ⊗ unitObj B) (unitObj B) ≫
        assocInv (unitObj B) (unitObj B) (unitObj B))
      (unitSwapBotSufMirror B) ≪⊗≫
    unitSwapBotSufMirror B ≪⊗≫ Iso.refl _

end UnitEndsMirror

/-! ## The swap words' naturality cells and the level-identity core (`G1Intrinsic`, `G1IntrinsicMirror`: sections Words, Nats) -/

section Words

variable (X Y Z : B)

/-- The braiding word of a bottom swap `Σ^{bot}`: the last block `Z` carried to the first place,
`b_{Z,X⊗Y} ⊙ a_{X,Y,Z} : Z ⊗ (X ⊗ Y) → X ⊗ (Y ⊗ Z)` (the word of G2's `swapBotBlock`). -/
abbrev stbs_botWord : Z ⊗ (X ⊗ Y) ⟶ X ⊗ (Y ⊗ Z) :=
  braid Z (X ⊗ Y) ≫ assoc X Y Z

end Words

section Nats

variable {X X' Y Y' Z Z' : B}

/-- The naturality cell of `stbs_botWord` at the letters `(f, g, h)`:
`(h ⊗ (f ⊗ g)) ⊙ (b ⊙ a) ≅ (b ⊙ a) ⊙ (f ⊗ (g ⊗ h))`. -/
def stbs_botNat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (h ⊗ₘ (f ⊗ₘ g)) ≫ stbs_botWord X' Y' Z' ≅ stbs_botWord X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  compNat (braidNat h (f ⊗ₘ g)) (assocNat f g h)

/-- The naturality cell of the top swap's word `threeBlockTgtA X Y Z = Ρ ⊙ a` at `(g, h, f)`. -/
def stbs_tgtNat (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockTgtA X' Y' Z' ≅ threeBlockTgtA X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  compNat (threeBlockTgtNat g h f) (assocNat f g h)

/-- The naturality cell of the word `threeBlockSrcA X Y Z = Λ ⊙ a` at `(g, h, f)`. -/
def stbs_srcNat (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockSrcA X' Y' Z' ≅ threeBlockSrcA X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  compNat (threeBlockSrcNat g h f) (assocNat f g h)

/-- The modification axiom of `Ξ ▷ a` (`threeBlockXiIsoA`) at `(g, h, f)`: `threeBlockXi_naturality` with the trailing
associator. -/
theorem stbs_xiA_naturality (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (g ⊗ₘ (h ⊗ₘ f)) ◁ (threeBlockXiIsoA X' Y' Z').hom ≫ (stbs_tgtNat g h f).hom =
      (stbs_srcNat g h f).hom ≫ (threeBlockXiIsoA X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) := by
  have H := threeBlockXi_naturality g h f
  simp only [stbs_tgtNat, stbs_srcNat, compNat_hom, threeBlockXiIsoA, whiskerRightIso_hom]
  calc _ = (α_ _ _ _).inv ≫ ((g ⊗ₘ (h ⊗ₘ f)) ◁ threeBlockXi X' Y' Z' ≫ (threeBlockTgtNat g h f).hom) ▷ assoc X' Y' Z' ≫
        (α_ _ _ _).hom ≫ threeBlockTgt X Y Z ◁ (assocNat f g h).hom ≫ (α_ _ _ _).inv := by bicategory
    _ = (α_ _ _ _).inv ≫ ((threeBlockSrcNat g h f).hom ≫ threeBlockXi X Y Z ▷ ((f ⊗ₘ g) ⊗ₘ h)) ▷ assoc X' Y' Z' ≫
        (α_ _ _ _).hom ≫ threeBlockTgt X Y Z ◁ (assocNat f g h).hom ≫ (α_ _ _ _).inv := by rw [H]
    _ = (α_ _ _ _).inv ≫ (threeBlockSrcNat g h f).hom ▷ assoc X' Y' Z' ≫ (α_ _ _ _).hom ≫
        (threeBlockXi X Y Z ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ≫ threeBlockTgt X Y Z ◁ (assocNat f g h).hom) ≫
        (α_ _ _ _).inv := by bicategory
    _ = (α_ _ _ _).inv ≫ (threeBlockSrcNat g h f).hom ▷ assoc X' Y' Z' ≫ (α_ _ _ _).hom ≫
        (threeBlockSrc X Y Z ◁ (assocNat f g h).hom ≫ threeBlockXi X Y Z ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)))) ≫
        (α_ _ _ _).inv := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The `srcNat` cell written through `tgtNat` and the cast `Ξ ▷ a`: `stbs_xiA_naturality` solved for `srcNat`. -/
theorem stbs_srcNat_hom (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (stbs_srcNat g h f).hom =
      (g ⊗ₘ (h ⊗ₘ f)) ◁ (threeBlockXiIsoA X' Y' Z').hom ≫ (stbs_tgtNat g h f).hom ≫
        (threeBlockXiIsoA X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) := by
  rw [← Category.assoc, stbs_xiA_naturality, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]

end Nats

section NatsInv

/-- The inverse of the top naturality cell through the level identity, `Ξ_A⁻¹ ▷ _ ; stbs_srcNat⁻¹ ; _ ◁ Ξ_A` (`stbs_srcNat_hom` read
backwards; half of (C)'s level identity). Moved from `ShadowThreeBlockSwapsCompose/G1Compose.lean` l. 39 (G1's decision, 2026-11-13). -/
theorem stbs_tgtNat_inv {X X' Y Y' Z Z' : B} (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (stbs_tgtNat g h f).inv =
      (threeBlockXiIsoA X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (stbs_srcNat g h f).inv ≫
        (g ⊗ₘ (h ⊗ₘ f)) ◁ (threeBlockXiIsoA X' Y' Z').hom := by
  have E : stbs_srcNat g h f = whiskerLeftIso _ (threeBlockXiIsoA X' Y' Z') ≪≫ stbs_tgtNat g h f ≪≫
      (whiskerRightIso (threeBlockXiIsoA X Y Z) (f ⊗ₘ (g ⊗ₘ h))).symm := by
    ext; simpa using stbs_srcNat_hom g h f
  have E3 : stbs_tgtNat g h f = (whiskerLeftIso _ (threeBlockXiIsoA X' Y' Z')).symm ≪≫ stbs_srcNat g h f ≪≫
      whiskerRightIso (threeBlockXiIsoA X Y Z) (f ⊗ₘ (g ⊗ₘ h)) := by
    rw [E]; ext; simp
  rw [E3]; simp

end NatsInv

section Words

variable (X Y Z : B)

/-- The braiding word of a mirrored bottom swap `Σ°^{bot}`: the last block `X` carried to the first place,
`b_{Y⊗Z,X} ⊙ a•_{X,Y,Z} : (Y ⊗ Z) ⊗ X → (X ⊗ Y) ⊗ Z` (the word of G2's `swapBotBlockMirror`, at
`(Bz°, By°, Bx°) = (X' ⊗ Z, Z' ⊗ Y, Y' ⊗ X)`). Mirror of `stbs_botWord X Y Z = b_{Z,X⊗Y} ⊙ a_{X,Y,Z}`. -/
abbrev stbsm_botWord : (Y ⊗ Z) ⊗ X ⟶ (X ⊗ Y) ⊗ Z :=
  braid (Y ⊗ Z) X ≫ assocInv X Y Z

end Words

section Nats

variable {X X' Y Y' Z Z' : B}

/-- The naturality cell of `stbsm_botWord` at the letters `(f, g, h)`:
`((g ⊗ h) ⊗ f) ⊙ (b ⊙ a•) ≅ (b ⊙ a•) ⊙ ((f ⊗ g) ⊗ h)`. Mirror of `stbs_botNat`. -/
def stbsm_botNat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((g ⊗ₘ h) ⊗ₘ f) ≫ stbsm_botWord X' Y' Z' ≅ stbsm_botWord X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) :=
  compNat (braidNat (g ⊗ₘ h) f) (assocInvNat f g h)

/-- The naturality cell of the mirrored top swap's word `threeBlockTgtA' X Y Z = Ρ' ⊙ a•` at `(h, f, g)`. Mirror of
`stbs_tgtNat`. -/
def stbsm_tgtNat (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h ⊗ₘ f) ⊗ₘ g) ≫ threeBlockTgtA' X' Y' Z' ≅ threeBlockTgtA' X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) :=
  compNat (threeBlockTgtNat' h f g) (assocInvNat f g h)

/-- The naturality cell of the word `threeBlockSrcA' X Y Z = Λ' ⊙ a•` at `(h, f, g)`. Mirror of `stbs_srcNat`. -/
def stbsm_srcNat (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h ⊗ₘ f) ⊗ₘ g) ≫ threeBlockSrcA' X' Y' Z' ≅ threeBlockSrcA' X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) :=
  compNat (threeBlockSrcNat' h f g) (assocInvNat f g h)

/-- The modification axiom of `Ξ' ▷ a•` (`threeBlockXiIsoA'`) at `(h, f, g)`: `threeBlockXi'_naturality` with the
trailing inverse associator. Mirror of `stbs_xiA_naturality`. -/
theorem stbsm_xiA_naturality (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h ⊗ₘ f) ⊗ₘ g) ◁ (threeBlockXiIsoA' X' Y' Z').hom ≫ (stbsm_tgtNat h f g).hom =
      (stbsm_srcNat h f g).hom ≫ (threeBlockXiIsoA' X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) := by
  have H := threeBlockXi'_naturality h f g
  simp only [stbsm_tgtNat, stbsm_srcNat, compNat_hom, threeBlockXiIsoA', whiskerRightIso_hom]
  calc _ = (α_ _ _ _).inv ≫ (((h ⊗ₘ f) ⊗ₘ g) ◁ threeBlockXi' X' Y' Z' ≫ (threeBlockTgtNat' h f g).hom) ▷
        assocInv X' Y' Z' ≫ (α_ _ _ _).hom ≫ threeBlockTgt' X Y Z ◁ (assocInvNat f g h).hom ≫ (α_ _ _ _).inv := by
        bicategory
    _ = (α_ _ _ _).inv ≫ ((threeBlockSrcNat' h f g).hom ≫ threeBlockXi' X Y Z ▷ (f ⊗ₘ (g ⊗ₘ h))) ▷
        assocInv X' Y' Z' ≫ (α_ _ _ _).hom ≫ threeBlockTgt' X Y Z ◁ (assocInvNat f g h).hom ≫ (α_ _ _ _).inv := by
        rw [H]
    _ = (α_ _ _ _).inv ≫ (threeBlockSrcNat' h f g).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom ≫
        (threeBlockXi' X Y Z ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ≫
          threeBlockTgt' X Y Z ◁ (assocInvNat f g h).hom) ≫ (α_ _ _ _).inv := by bicategory
    _ = (α_ _ _ _).inv ≫ (threeBlockSrcNat' h f g).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom ≫
        (threeBlockSrc' X Y Z ◁ (assocInvNat f g h).hom ≫
          threeBlockXi' X Y Z ▷ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h))) ≫ (α_ _ _ _).inv := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The `srcNat` cell written through `tgtNat` and the cast `Ξ' ▷ a•`: `stbsm_xiA_naturality` solved for `srcNat`.
Mirror of `stbs_srcNat_hom`. -/
theorem stbsm_srcNat_hom (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    (stbsm_srcNat h f g).hom =
      ((h ⊗ₘ f) ⊗ₘ g) ◁ (threeBlockXiIsoA' X' Y' Z').hom ≫ (stbsm_tgtNat h f g).hom ≫
        (threeBlockXiIsoA' X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [← Category.assoc, stbsm_xiA_naturality, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]

end Nats

section NatsInvMirror

/-- Mirror of `stbs_tgtNat_inv`. -/
theorem stbsm_tgtNat_inv {X X' Y Y' Z Z' : B} (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    (stbsm_tgtNat h f g).inv =
      (threeBlockXiIsoA' X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (stbsm_srcNat h f g).inv ≫
        ((h ⊗ₘ f) ⊗ₘ g) ◁ (threeBlockXiIsoA' X' Y' Z').hom := by
  have E : stbsm_srcNat h f g = whiskerLeftIso _ (threeBlockXiIsoA' X' Y' Z') ≪≫ stbsm_tgtNat h f g ≪≫
      (whiskerRightIso (threeBlockXiIsoA' X Y Z) ((f ⊗ₘ g) ⊗ₘ h)).symm := by
    ext; simpa using stbsm_srcNat_hom h f g
  have E3 : stbsm_tgtNat h f g = (whiskerLeftIso _ (threeBlockXiIsoA' X' Y' Z')).symm ≪≫ stbsm_srcNat h f g ≪≫
      whiskerRightIso (threeBlockXiIsoA' X Y Z) ((f ⊗ₘ g) ⊗ₘ h) := by
    rw [E]; ext; simp
  rw [E3]; simp

end NatsInvMirror

end Cattrace.BraidedMonoidalBicategory

/-! ## The intrinsic swaps on the three-block necklaces (`G1Intrinsic`, `G1IntrinsicMirror`: the `ShadowDatum` sections) -/

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The intrinsic bottom swap `T^{bot}_1 : Φ_3^{[1]} ≅ Φ_3^{[2]}` (the top block `R` carried to the bottom): the unit
cell `unitSwapBotPre`, the naturality cells of `b_{Z,X⊗Y} ⊙ a` at the coevaluations, the boxes and the evaluations
(inverted: they run from `Φ_3^{[2]}`'s letters to `Φ_3^{[1]}`'s), G2's `swapBotBlock` at the shift, `unitSwapBotSuf`. -/
def stbs_swapBotIntrinsic : necklaceThree dR dS dP M N Q ≅ necklaceThree dS dP dR N Q M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (unitSwapBotPre B)
      ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)))
      (whiskerRightIso (stbs_botNat dP.coev dS.coev dR.coev).symm
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
          cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
          (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)))
      (whiskerRightIso (stbs_botNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm
        (cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
          (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))))
      (whiskerRightIso (swapBotBlock R dR.dual P dP.dual S dS.dual)
        ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
        cyclicShiftThree S dS.dual R dR.dual P dP.dual)
      (whiskerRightIso (stbs_botNat dR.ev dP.ev dS.ev).symm
        ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
        cyclicShiftThree S dS.dual R dR.dual P dP.dual ≫ (dS.ev ⊗ₘ (dR.ev ⊗ₘ dP.ev)))
      (unitSwapBotSuf B) ≪⊗≫
    Iso.refl _

/-- The intrinsic top swap `T^{top}_1 : Φ_3^{[1]} ≅ Φ_3^{[3]}` (the bottom block `P` carried to the top): `unitSwapTopPre`,
the naturality cells of `Ρ ⊙ a = threeBlockTgtA` at the three levels (inverted), G2's `swapTopBlock`, `unitSwapTopSuf`. -/
def stbs_swapTopIntrinsic : necklaceThree dR dS dP M N Q ≅ necklaceThree dP dR dS Q M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (unitSwapTopPre B)
      ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)))
      (whiskerRightIso (stbs_tgtNat dS.coev dR.coev dP.coev).symm
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
          cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
          (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)))
      (whiskerRightIso (stbs_tgtNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).symm
        (cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
          (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))))
      (whiskerRightIso (swapTopBlock R dR.dual P dP.dual S dS.dual)
        ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ≫
        cyclicShiftThree P dP.dual S dS.dual R dR.dual)
      (whiskerRightIso (stbs_tgtNat dP.ev dS.ev dR.ev).symm
        ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ≫
        cyclicShiftThree P dP.dual S dS.dual R dR.dual ≫ (dP.ev ⊗ₘ (dS.ev ⊗ₘ dR.ev)))
      (unitSwapTopSuf B) ≪⊗≫
    Iso.refl _

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The intrinsic mirrored bottom swap `T°^{bot}_1 : Φ°_3^{[1]} ≅ Φ°_3^{[2]}` (the first block `R` carried to the last
place): the unit cell `unitSwapBotPreMirror`, the naturality cells of `b_{Y⊗Z,X} ⊙ a•` at the coevaluations, the boxes
and the evaluations (inverted: they run from `Φ°_3^{[2]}`'s letters to `Φ°_3^{[1]}`'s), G2's `swapBotBlockMirror` at the
shift, `unitSwapBotSufMirror`. Mirror of `stbs_swapBotIntrinsic`. -/
def stbsm_swapBotIntrinsic : necklaceThreeMirror dR dS dP M N Q ≅ necklaceThreeMirror dS dP dR N Q M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (unitSwapBotPreMirror B)
      (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      (whiskerRightIso (stbsm_botNat dR.coev dS.coev dP.coev).symm
        ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
          (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev))
      (whiskerRightIso (stbsm_botNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)).symm
        (cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
          (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)))
      (whiskerRightIso (swapBotBlockMirror R dR.dual P dP.dual S dS.dual)
        (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
        cyclicShiftThreeMirror S dS.dual R dR.dual P dP.dual)
      (whiskerRightIso (stbsm_botNat dS.ev dP.ev dR.ev).symm
        ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
        cyclicShiftThreeMirror S dS.dual R dR.dual P dP.dual ≫ ((dP.ev ⊗ₘ dR.ev) ⊗ₘ dS.ev))
      (unitSwapBotSufMirror B) ≪⊗≫
    Iso.refl _

/-- The intrinsic mirrored top swap `T°^{top}_1 : Φ°_3^{[1]} ≅ Φ°_3^{[3]}` (the last block `P` carried to the first
place): `unitSwapTopPreMirror`, the naturality cells of `Ρ' ⊙ a• = threeBlockTgtA'` at the three levels (inverted), G2's
`swapTopBlockMirror`, `unitSwapTopSufMirror`. Mirror of `stbs_swapTopIntrinsic`. -/
def stbsm_swapTopIntrinsic : necklaceThreeMirror dR dS dP M N Q ≅ necklaceThreeMirror dP dR dS Q M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (unitSwapTopPreMirror B)
      (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
      (whiskerRightIso (stbsm_tgtNat dP.coev dR.coev dS.coev).symm
        ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
          (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev))
      (whiskerRightIso (stbsm_tgtNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).symm
        (cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
          (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫ (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))
      (whiskerRightIso (swapTopBlockMirror R dR.dual P dP.dual S dS.dual)
        (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫ (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
        cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual)
      (whiskerRightIso (stbsm_tgtNat dR.ev dS.ev dP.ev).symm
        ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫ (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
        cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual ≫ ((dR.ev ⊗ₘ dS.ev) ⊗ₘ dP.ev))
      (unitSwapTopSufMirror B) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowDatum
