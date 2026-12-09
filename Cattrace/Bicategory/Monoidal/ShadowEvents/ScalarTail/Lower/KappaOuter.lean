import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.OuterCells
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# `κ` of the raw lower rotation at its outer source with a scalar head: the ladder over the twenty tails of `κ`

Fourteen `rfl` lemmas, fifteen carriers and twenty-two theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the text is generated, by
the script `lean/.sandbox/G4/scalar_tail_N3C/gen/gen_kappa_outer_lo.py`). Raw events `dR : ShadowEvents R`, `dS : ShadowEvents S`,
1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I`; no shadow datum, no triangle 2-cell, and no hypothesis.

`κ_{R,S}(M, N)` is the 2-isomorphism `kappaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at
`dR dS M N`, from the word `sh_R(M ⊙ Z_S ⊙ N) = C_R ⊙ ((M ⊙ Z_S ⊙ N) ⊗ U_{R'}) ⊙ b_{R,R'} ⊙ E_R` to the necklace; it is a chain of twenty
cells, written (k1)–(k20) in the declaration docstrings, with tails `kappaTail₁`, …, `kappaTail₂₀`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`). Its OUTER source is `C_R`, the source that opens the word.
With `C_R` replaced by `s ⊙ C_R` (`dR.withSource (s ≫ dR.coev)`) the module proves

  `(kappaLower (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom = (α_ s C_R (…)).hom ≫ s ◁ (kappaLower dR dS M N).hom`

(`kappaLower_outerHead`): `κ` at the scalar-headed outer source, followed by the extraction of the scalar from the SECOND source of the
necklace, is the re-bracketing of the word followed by `s ◁ κ`. Its instance with the two pairs exchanged,
`kappaOuterHeadSquareSnd s M N : KappaOuterHeadSquareSnd dR dS s M N`, is the proposition `KappaOuterHeadSquareSnd` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`: the square marked (A_h) of the scalar-head square (S1-raw) there, for
`κ_{S,R}(N, M)` at the source `s ⊙ C_S`.

**The carriers.** `outerHeadCarrier_j dR dS s M N` (j = 6, …, 20) is a 2-isomorphism from the j-th source word of `κ` at the source
`s ⊙ C_R` to `s ⊙` the j-th source word:
* j = 8, …, 20: `sourceHeadLSnd C_S C_R s`, right-whiskered by the rest of the word;
* j = 7: `sourceHeadLSndSplit C_S C_R s`, and j = 6: `sourceHeadLunitInv C_R s`, right-whiskered by the rest of the word.
For j = 1, …, 5 the source opens the word and the carrier is the re-bracketing `(s ⊙ C_R) ⊙ w ≅ s ⊙ (C_R ⊙ w)` (a coherence isomorphism).

**The theorems.** `kappaTail_j_outerHead` (j = 20, …, 1):
`(kappaTail_j (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom = (carrier of j).hom ≫ s ◁ (kappaTail_j dR dS M N).hom`,
each from the lemma of the next tail.
* j = 8, …, 20 and j = 6: the cell does not meet the source and passes the carrier by the interchange law (`whisker_exchange`);
* j = 7, the unit-block merge (k7): the local square `unitBlockMerge_sourceHeadLSnd C_S C_R s`;
* j = 5, the pseudonaturality (k5) of `L•` at the source: the local square `lunitInvNaturality_sourceHeadLunitInv C_R s`;
* j = 1, …, 4: the source left-whiskers the cell, and the step is coherence.
Twelve of the `rfl` lemmas, `k1_withSourceFst`, …, `k18_withSourceFst`, say that the cells (k1)–(k3), (k6), (k8)–(k12), (k14), (k16),
(k18) do not depend on the source of the first events; the other two, `k5_withSourceFst` and `k5_eq_lunitInvNaturality`, read (k5) as
`lunitInvNaturality` of the source. `kappaLower_outerHead` is the lemma of j = 1 read through `kappaLower_hom_tail`.

**The class.** Typed over and binding `SymmetricMonoidalBicategoryWeak`.

**The cells and facts used.** `neckHeadSwapLo` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`); `sourceHeadLSnd`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `sourceHeadLSndSplit`, `sourceHeadLunitInv`, `sourceHeadLSndSplit_hom`,
`unitBlockMerge_sourceHeadLSnd` and `lunitInvNaturality_sourceHeadLunitInv`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.OuterCells`); `kappaLower_hom_tail`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); `withSource`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource`); `lunitInvNaturality`
(`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `unitBlockMerge` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSourceFst

/-! The cells of `κ` other than `(k5)` do not read the source of the outer datum (`rfl`). -/
variable (c' : unitObj B ⟶ R ⊗ dR.dual) (M : R ⟶ S) (N : S ⟶ R)
theorem k1_withSourceFst : k1 (dR.withSource c') dS M N = k1 dR dS M N := rfl
theorem k2_withSourceFst : k2 (dR.withSource c') M = k2 dR M := rfl
theorem k3_withSourceFst : k3 (dR.withSource c') dS M = k3 dR dS M := rfl
theorem k6_withSourceFst : k6 (dR.withSource c') dS = k6 dR dS := rfl
theorem k8_withSourceFst : k8 (dR.withSource c') dS M = k8 dR dS M := rfl
theorem k9_withSourceFst : k9 (dR.withSource c') N = k9 dR N := rfl
theorem k10_withSourceFst : k10 (dR.withSource c') dS N = k10 dR dS N := rfl
theorem k11_withSourceFst : k11 (dR.withSource c') dS N = k11 dR dS N := rfl
theorem k12_withSourceFst : k12 (dR.withSource c') dS N = k12 dR dS N := rfl
theorem k14_withSourceFst : k14 (dR.withSource c') dS = k14 dR dS := rfl
theorem k16_withSourceFst : k16 (dR.withSource c') dS = k16 dR dS := rfl
theorem k18_withSourceFst : k18 (dR.withSource c') = k18 dR := rfl
theorem k5_withSourceFst : k5 (dR.withSource c') = lunitInvNaturality c' := rfl
theorem k5_eq_lunitInvNaturality : k5 dR = lunitInvNaturality dR.coev := rfl

end WithSourceFst

section OuterHead

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The carrier at the source word of `kappaTail₂₀`, the outer source with a scalar head. -/
def outerHeadCarrier₂₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₉`, the outer source with a scalar head. -/
def outerHeadCarrier₁₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₈`, the outer source with a scalar head. -/
def outerHeadCarrier₁₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ runit (dR.dual ⊗ R) ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₇`, the outer source with a scalar head. -/
def outerHeadCarrier₁₇ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₆`, the outer source with a scalar head. -/
def outerHeadCarrier₁₆ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₅`, the outer source with a scalar head. -/
def outerHeadCarrier₁₅ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₄`, the outer source with a scalar head. -/
def outerHeadCarrier₁₄ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₃`, the outer source with a scalar head. -/
def outerHeadCarrier₁₃ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₂`, the outer source with a scalar head. -/
def outerHeadCarrier₁₂ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₁`, the outer source with a scalar head. -/
def outerHeadCarrier₁₁ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₀`, the outer source with a scalar head. -/
def outerHeadCarrier₁₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₉`, the outer source with a scalar head. -/
def outerHeadCarrier₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₈`, the outer source with a scalar head. -/
def outerHeadCarrier₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dS.coev dR.coev s) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₇`, the outer source with a scalar head. -/
def outerHeadCarrier₇ :
    lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (s ≫ dR.coev)) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSndSplit dS.coev dR.coev s) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₆`, the outer source with a scalar head. -/
def outerHeadCarrier₆ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (s ≫ dR.coev)) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLunitInv dR.coev s) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- `(k20)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₂₀_outerHead :
    (kappaTail₂₀ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₂₀ dR dS s M N).hom ≫ s ◁ (kappaTail₂₀ dR dS M N).hom := by
  unfold kappaTail₂₀ neckHeadSwapLo outerHeadCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ dS.ev) ◁ ((unitorsAgreeIso).inv)))))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ dS.ev) ◁ ((unitorsAgreeIso).inv))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k19)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₉_outerHead :
    (kappaTail₁₉ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₉ dR dS s M N).hom ≫ s ◁ (kappaTail₁₉ dR dS M N).hom := by
  unfold kappaTail₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₂₀_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₉ outerHeadCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ (runit (unitObj B))))))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ (runit (unitObj B)))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k18)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₈_outerHead :
    (kappaTail₁₈ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₈ dR dS s M N).hom ≫ s ◁ (kappaTail₁₈ dR dS M N).hom := by
  unfold kappaTail₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₉_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₈ outerHeadCarrier₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((k18 dR).hom)))))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((k18 dR).hom))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k17)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₇_outerHead :
    (kappaTail₁₇ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₇ dR dS s M N).hom ≫ s ◁ (kappaTail₁₇ dR dS M N).hom := by
  unfold kappaTail₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₈_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₇ outerHeadCarrier₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ (dR.ev))))))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ (dR.ev)))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k16)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₆_outerHead :
    (kappaTail₁₆ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₆ dR dS s M N).hom ≫ s ◁ (kappaTail₁₆ dR dS M N).hom := by
  unfold kappaTail₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₇_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₆ outerHeadCarrier₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k15)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₅_outerHead :
    (kappaTail₁₅ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₅ dR dS s M N).hom ≫ s ◁ (kappaTail₁₅ dR dS M N).hom := by
  unfold kappaTail₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₆_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₅ outerHeadCarrier₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k14)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₄_outerHead :
    (kappaTail₁₄ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₄ dR dS s M N).hom ≫ s ◁ (kappaTail₁₄ dR dS M N).hom := by
  unfold kappaTail₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₅_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₄ outerHeadCarrier₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((k14 dR dS).hom ▷ (dR.ev)))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((k14 dR dS).hom ▷ (dR.ev))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k13)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₃_outerHead :
    (kappaTail₁₃ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₃ dR dS s M N).hom ≫ s ◁ (kappaTail₁₃ dR dS M N).hom := by
  unfold kappaTail₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₄_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₃ outerHeadCarrier₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k12)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₂_outerHead :
    (kappaTail₁₂ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₂ dR dS s M N).hom ≫ s ◁ (kappaTail₁₂ dR dS M N).hom := by
  unfold kappaTail₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₃_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₂ outerHeadCarrier₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k11)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₁_outerHead :
    (kappaTail₁₁ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₁ dR dS s M N).hom ≫ s ◁ (kappaTail₁₁ dR dS M N).hom := by
  unfold kappaTail₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₂_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₁ outerHeadCarrier₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k10)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₀_outerHead :
    (kappaTail₁₀ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₁₀ dR dS s M N).hom ≫ s ◁ (kappaTail₁₀ dR dS M N).hom := by
  unfold kappaTail₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₁_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₁₀ outerHeadCarrier₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k9)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₉_outerHead :
    (kappaTail₉ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₉ dR dS s M N).hom ≫ s ◁ (kappaTail₉ dR dS M N).hom := by
  unfold kappaTail₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₀_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₉ outerHeadCarrier₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ dR.ev)))))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k8)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₈_outerHead :
    (kappaTail₈ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₈ dR dS s M N).hom ≫ s ◁ (kappaTail₈ dR dS M N).hom := by
  unfold kappaTail₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₉_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₈ outerHeadCarrier₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((k8 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (sourceHeadLSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((k8 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k7)` at the outer source with a scalar head: the cell meets the source. -/
theorem kappaTail₇_outerHead :
    (kappaTail₇ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₇ dR dS s M N).hom ≫ s ◁ (kappaTail₇ dR dS M N).hom := by
  have key := unitBlockMerge_sourceHeadLSnd dS.coev dR.coev s
  unfold kappaTail₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₈_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₇ outerHeadCarrier₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ (lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev (s ≫ dR.coev)).hom ≫ (sourceHeadLSnd dS.coev dR.coev s).hom) ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSndSplit dS.coev dR.coev s).hom ≫ s ◁ lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom) ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k6)` at the outer source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₆_outerHead :
    (kappaTail₆ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (outerHeadCarrier₆ dR dS s M N).hom ≫ s ◁ (kappaTail₆ dR dS M N).hom := by
  unfold kappaTail₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₇_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₆ outerHeadCarrier₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  rw [sourceHeadLSndSplit_hom]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (s ≫ dR.coev))) ◁ ((k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (sourceHeadLunitInv dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLunitInv dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev))) ◁ ((k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k5)` at the outer source with a scalar head: the cell meets the source. -/
theorem kappaTail₅_outerHead :
    (kappaTail₅ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (bicategoricalIso (((s ≫ dR.coev) ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))
        (s ≫ ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫ s ◁ (kappaTail₅ dR dS M N).hom := by
  have key := lunitInvNaturality_sourceHeadLunitInv dR.coev s
  unfold kappaTail₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₆_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold outerHeadCarrier₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInvNaturality (s ≫ dR.coev)).hom ≫ (sourceHeadLunitInv dR.coev s).hom) ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ s dR.coev (lunitInv (R ⊗ dR.dual))).hom ≫ s ◁ (lunitInvNaturality dR.coev).hom) ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k4)` at the outer source with a scalar head: the source left-whiskers the cell. -/
theorem kappaTail₄_outerHead :
    (kappaTail₄ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (bicategoricalIso ((s ≫ dR.coev) ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))
        (s ≫ (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))).hom ≫ s ◁ (kappaTail₄ dR dS M N).hom := by
  unfold kappaTail₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₅_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  bicategory

/-- `(k3)` at the outer source with a scalar head: the source left-whiskers the cell. -/
theorem kappaTail₃_outerHead :
    (kappaTail₃ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (bicategoricalIso ((s ≫ dR.coev) ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))
        (s ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))).hom ≫ s ◁ (kappaTail₃ dR dS M N).hom := by
  unfold kappaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₄_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  bicategory

/-- `(k2)` at the outer source with a scalar head: the source left-whiskers the cell. -/
theorem kappaTail₂_outerHead :
    (kappaTail₂ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (bicategoricalIso ((s ≫ dR.coev) ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))
        (s ≫ (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))).hom ≫ s ◁ (kappaTail₂ dR dS M N).hom := by
  unfold kappaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₃_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  bicategory

/-- `(k1)` at the outer source with a scalar head: the source left-whiskers the cell. -/
theorem kappaTail₁_outerHead :
    (kappaTail₁ (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (bicategoricalIso ((s ≫ dR.coev) ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))
        (s ≫ (dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom ≫ s ◁ (kappaTail₁ dR dS M N).hom := by
  unfold kappaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₂_outerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k1_withSourceFst, k2_withSourceFst, k3_withSourceFst, k6_withSourceFst, k8_withSourceFst, k9_withSourceFst, k10_withSourceFst, k11_withSourceFst, k12_withSourceFst, k14_withSourceFst, k16_withSourceFst, k18_withSourceFst, k5_withSourceFst, k5_eq_lunitInvNaturality]
  try dsimp only [withSource]
  bicategory

/-- **`κ_{R,S}(M, N)` at its outer source `s ≫ C_R`** (template letters), followed by the extraction of the scalar from the second
source of the necklace, is the re-bracketing followed by `s ◁ κ_{R,S}(M, N)`. -/
theorem kappaLower_outerHead :
    (kappaLower (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwapLo dS dR s N M).hom =
      (α_ s dR.coev (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))).hom ≫
        s ◁ (kappaLower dR dS M N).hom := by
  rw [kappaLower_hom_tail, kappaLower_hom_tail, kappaTail₁_outerHead dR dS s M N]
  congr 1
  bicategory

end OuterHead

/-- **Square (A_h) of (S1-raw)**: `κ_{S,R}(N, M)` at its outer source `s ≫ C_S`, followed by the extraction `neckHeadSwapLo`, is the
re-bracketing followed by `s ◁ κ_{S,R}(N, M)` — `kappaLower_outerHead` with the two pairs exchanged. -/
theorem kappaOuterHeadSquareSnd (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R) :
    KappaOuterHeadSquareSnd dR dS s M N :=
  kappaLower_outerHead dS dR s N M

end Cattrace.ShadowEvents
