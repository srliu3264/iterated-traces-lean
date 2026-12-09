import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# `κ_{R,S}(M, N)` at its inner source with a scalar head, from four squares: the ladder over the twenty tails of `κ`

Six `rfl` lemmas, nineteen carriers, four propositions and twenty-two theorems (typed and proved by SHEAF G4 hand N3C, 2026-12-02; the
text is generated, by the script `lean/.sandbox/G4/scalar_tail_N3C/gen/gen_kappa_inner_lo.py`). Raw events `dR : ShadowEvents R`,
`dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I`; no shadow datum, no triangle 2-cell.

`κ_{R,S}(M, N)` is the 2-isomorphism `kappaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at
`dR dS M N`, a chain of twenty cells, written (k1)–(k20) in the declaration docstrings; `kappaTail₁`, …, `kappaTail₂₀`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`) are its tails — `kappaTail_j` is the chain from the j-th
cell on, from the j-th source word to the necklace `necklaceLower dR dS M N` — and `kappaLower_hom_tail` of that module says
`κ.hom = kappaTail₁.hom`. With the source of the second events replaced by `s ⊙ C_S` (`dS.withSource (s ≫ dS.coev)`: the source INSIDE
the zigzag `Z_S` of the word `sh_R(M ⊙ Z_S ⊙ N)`), the module proves, from four named squares,

  `(kappaLower dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom = (scHd dR dS s M N).hom ≫ s ◁ (kappaLower dR dS M N).hom`

(`kappaLower_innerHead_of`), which is the proposition `KappaInnerHeadSquareSnd` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage` (`kappaInnerHeadSquareSnd_of`; the square marked (C_h) of the scalar-head square
(S1-raw) there).

**The carriers.** `innerHeadCarrier_j dR dS s M N` (j = 2, …, 20) is a 2-isomorphism from the j-th source word at the source `s ⊙ C_S`
to `s ⊙` the j-th source word; at the first word the carrier is `scHd`.
* j = 8, …, 20: `sourceHeadLFst C_S C_R s`, right-whiskered by the rest of the word;
* j = 7: `sourceHeadLFstSplit C_S C_R s`, right-whiskered by the rest of the word;
* j = 6, 5, 3: the conjugate of the next carrier by the cell `k6`, `k5`, `k3` (the cell at the source `s ⊙ C_S`, the carrier of j + 1, the
  inverse of `s ◁` the cell at `C_S`);
* j = 4: `innerHeadLo₄ dR dS s`, and j = 2: `innerHeadLo₂ dR dS s M`, right-whiskered by the rest of the word.

**The four named squares** (propositions: equations of 2-cells; hypotheses of the theorems, no proof of them in this module). Each is
the square of ONE cell of `κ` between two consecutive carriers:
* `ScalarHeadSplitSquareLo` — (k1), the cell `k1 dR dS M N`: at the source `s ⊙ C_S` followed by the carrier of 2, it is `scHd` followed by
  `s ◁` the cell at `C_S`;
* `ScalarHeadBoxSquareLo` — (k2), the cell `k2 dR M`, between the carriers of 2 and 3;
* `ScalarHeadAssocSquareLo` — (k4), the cell `lunitInvTensor R R'`, between the carriers of 4 and 5;
* `ScalarHeadMergeSquareLo` — (k7), the unit-block merge `unitBlockMerge C_S C_R` with `s ⊙ C_S` in its first argument, between the
  carriers of 7 and 8.

**The theorems.** `kappaTail_j_innerHead` (j = 20, …, 1):
`(kappaTail_j dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom = (innerHeadCarrier_j dR dS s M N).hom ≫ s ◁ (kappaTail_j dR dS M N).hom`
(`scHd` for j = 1), each from the lemma of the next tail. For j = 8, …, 20 there is no hypothesis: the cell stands behind the two sources
and passes the carrier by the interchange law (`whisker_exchange`) and coherence; the six lemmas `k8_withSourceSnd`, `k10_withSourceSnd`,
`k11_withSourceSnd`, `k12_withSourceSnd`, `k14_withSourceSnd`, `k16_withSourceSnd` say, by `rfl`, that these cells do not depend on the
source of the second events. For j = 7, 4, 2, 1 the step is the named square of (k7), (k4), (k2), (k1); for j = 6, 5, 3 it holds by the
definition of the carrier as a conjugate. `kappaLower_innerHead_of` is the lemma of j = 1 read through `kappaLower_hom_tail`.

**The class.** Typed over and binding `SymmetricMonoidalBicategoryWeak`.

**The cells used.** `scHd` and `neckHeadLo` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`); `sourceHeadLFst`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `sourceHeadLFstSplit`, `innerHeadLo₄` and `innerHeadLo₂`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`); `k1`, `k2`, `k3`, `k5` and `k6`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`); `unitBlockMerge` and `lunitInvTensor`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSourceSnd

/-! The cells of `κ` behind the sources do not read the source of the inner datum (`rfl`). -/
variable (c'' : unitObj B ⟶ S ⊗ dS.dual) (M : R ⟶ S) (N : S ⟶ R)
theorem k8_withSourceSnd : k8 dR (dS.withSource c'') M = k8 dR dS M := rfl
theorem k10_withSourceSnd : k10 dR (dS.withSource c'') N = k10 dR dS N := rfl
theorem k11_withSourceSnd : k11 dR (dS.withSource c'') N = k11 dR dS N := rfl
theorem k12_withSourceSnd : k12 dR (dS.withSource c'') N = k12 dR dS N := rfl
theorem k14_withSourceSnd : k14 dR (dS.withSource c'') = k14 dR dS := rfl
theorem k16_withSourceSnd : k16 dR (dS.withSource c'') = k16 dR dS := rfl

end WithSourceSnd

section InnerHead

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The carrier at the source word of `kappaTail₂₀`, the inner source with a scalar head. -/
def innerHeadCarrier₂₀ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₉`, the inner source with a scalar head. -/
def innerHeadCarrier₁₉ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₈`, the inner source with a scalar head. -/
def innerHeadCarrier₁₈ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ runit (dR.dual ⊗ R) ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₇`, the inner source with a scalar head. -/
def innerHeadCarrier₁₇ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₆`, the inner source with a scalar head. -/
def innerHeadCarrier₁₆ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₅`, the inner source with a scalar head. -/
def innerHeadCarrier₁₅ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₄`, the inner source with a scalar head. -/
def innerHeadCarrier₁₄ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₃`, the inner source with a scalar head. -/
def innerHeadCarrier₁₃ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₂`, the inner source with a scalar head. -/
def innerHeadCarrier₁₂ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₁`, the inner source with a scalar head. -/
def innerHeadCarrier₁₁ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₀`, the inner source with a scalar head. -/
def innerHeadCarrier₁₀ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₉`, the inner source with a scalar head. -/
def innerHeadCarrier₉ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₈`, the inner source with a scalar head. -/
def innerHeadCarrier₈ :
    lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₇`, the inner source with a scalar head. -/
def innerHeadCarrier₇ :
    lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((s ≫ dS.coev) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFstSplit dS.coev dR.coev s) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₆`, the inner source with a scalar head: the conjugate of the next
carrier by the cell `(k6)`. -/
def innerHeadCarrier₆ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR (dS.withSource (s ≫ dS.coev))) (((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    innerHeadCarrier₇ dR dS s M N ≪⊗≫
    whiskerLeftIso s (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).symm

/-- The carrier at the source word of `kappaTail₅`, the inner source with a scalar head: the conjugate of the next
carrier by the cell `(k5)`. -/
def innerHeadCarrier₅ :
    (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      s ≫ ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  (whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ (((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    innerHeadCarrier₆ dR dS s M N ≪⊗≫
    whiskerLeftIso s (whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))).symm

/-- The carrier at the source word of `kappaTail₄`, the inner source with a scalar head. -/
def innerHeadCarrier₄ :
    dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (innerHeadLo₄ dR dS s) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₃`, the inner source with a scalar head: the conjugate of the next
carrier by the cell `(k3)`. -/
def innerHeadCarrier₃ :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR (dS.withSource (s ≫ dS.coev)) M) ((assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    innerHeadCarrier₄ dR dS s M N ≪⊗≫
    whiskerLeftIso s (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).symm

/-- The carrier at the source word of `kappaTail₂`, the inner source with a scalar head. -/
def innerHeadCarrier₂ :
    dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      s ≫ (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (innerHeadLo₂ dR dS s M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    Iso.refl _

/-- **(k7), the merge square**: the unit-block merge at `s ≫ C_S` in its first argument, between `sourceHeadLFstSplit` and
`sourceHeadLFst` (a proposition, no proof here). -/
def ScalarHeadMergeSquareLo : Prop :=
  ((lunitInv (unitObj B)) ◁ ((unitBlockMerge (dS.withSource (s ≫ dS.coev)).coev dR.coev).hom ▷ (assocInv (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) R dR.dual ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₈ dR dS s M N).hom =
    (innerHeadCarrier₇ dR dS s M N).hom ≫ s ◁ ((lunitInv (unitObj B)) ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))

/-- **(k4), the associator square**: `lunitInvTensor R R'` between the carrier at the fourth source word (the left box in front of
`L•_R ⊗ U`, `boxExitHeadLo`) and the conjugate carrier at the fifth (through `(k5)`, `(k6)` to `sourceHeadLFstSplit`) (a proposition, no proof here). -/
def ScalarHeadAssocSquareLo : Prop :=
  (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₅ dR dS s M N).hom =
    (innerHeadCarrier₄ dR dS s M N).hom ≫ s ◁ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 (s ≫ ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- **(k2), the box square**: `L•` natural at `M` under `− ⊗ U`, between the carrier at the second source word (the left box passes
`M`) and the conjugate carrier at the third (the bare block is interchanged with `M`): the unit square of the left scalar box at `M` (a proposition, no proof here). -/
def ScalarHeadBoxSquareLo : Prop :=
  (dR.coev ◁ ((k2 dR M).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₃ dR dS s M N).hom =
    (innerHeadCarrier₂ dR dS s M N).hom ≫ s ◁ (dR.coev ◁ ((k2 dR M).hom ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 (s ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))

/-- **(k1), the head square**: the six tensorators `(k1)` at the source `s ≫ C_S`, followed by the carrier at the second
source word, are the head extraction `scHd` followed by `s ◁ (k1)` (a proposition, no proof here). -/
def ScalarHeadSplitSquareLo : Prop :=
  (dR.coev ◁ ((k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ (innerHeadCarrier₂ dR dS s M N).hom =
    (scHd dR dS s M N).hom ≫ s ◁ (dR.coev ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 (s ≫ (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))

/-- `(k20)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₂₀_innerHead :
    (kappaTail₂₀ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₂₀ dR dS s M N).hom ≫ s ◁ (kappaTail₂₀ dR dS M N).hom := by
  unfold kappaTail₂₀ neckHeadLo innerHeadCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ dS.ev) ◁ ((unitorsAgreeIso).inv)))))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ dS.ev) ◁ ((unitorsAgreeIso).inv))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k19)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₉_innerHead :
    (kappaTail₁₉ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₉ dR dS s M N).hom ≫ s ◁ (kappaTail₁₉ dR dS M N).hom := by
  unfold kappaTail₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₂₀_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₉ innerHeadCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ (runit (unitObj B))))))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ (runit (unitObj B)))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k18)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₈_innerHead :
    (kappaTail₁₈ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₈ dR dS s M N).hom ≫ s ◁ (kappaTail₁₈ dR dS M N).hom := by
  unfold kappaTail₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₉_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₈ innerHeadCarrier₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((k18 dR).hom)))))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((k18 dR).hom))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k17)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₇_innerHead :
    (kappaTail₁₇ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₇ dR dS s M N).hom ≫ s ◁ (kappaTail₁₇ dR dS M N).hom := by
  unfold kappaTail₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₈_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₇ innerHeadCarrier₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ (dR.ev))))))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ (dR.ev)))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k16)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₆_innerHead :
    (kappaTail₁₆ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₆ dR dS s M N).hom ≫ s ◁ (kappaTail₁₆ dR dS M N).hom := by
  unfold kappaTail₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₇_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₆ innerHeadCarrier₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k15)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₅_innerHead :
    (kappaTail₁₅ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₅ dR dS s M N).hom ≫ s ◁ (kappaTail₁₅ dR dS M N).hom := by
  unfold kappaTail₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₆_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₅ innerHeadCarrier₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k14)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₄_innerHead :
    (kappaTail₁₄ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₄ dR dS s M N).hom ≫ s ◁ (kappaTail₁₄ dR dS M N).hom := by
  unfold kappaTail₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₅_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₄ innerHeadCarrier₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((k14 dR dS).hom ▷ (dR.ev)))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((k14 dR dS).hom ▷ (dR.ev))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k13)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₃_innerHead :
    (kappaTail₁₃ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₃ dR dS s M N).hom ≫ s ◁ (kappaTail₁₃ dR dS M N).hom := by
  unfold kappaTail₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₄_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₃ innerHeadCarrier₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k12)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₂_innerHead :
    (kappaTail₁₂ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₂ dR dS s M N).hom ≫ s ◁ (kappaTail₁₂ dR dS M N).hom := by
  unfold kappaTail₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₃_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₂ innerHeadCarrier₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k11)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₁_innerHead :
    (kappaTail₁₁ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₁ dR dS s M N).hom ≫ s ◁ (kappaTail₁₁ dR dS M N).hom := by
  unfold kappaTail₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₂_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₁ innerHeadCarrier₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k10)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₁₀_innerHead :
    (kappaTail₁₀ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₁₀ dR dS s M N).hom ≫ s ◁ (kappaTail₁₀ dR dS M N).hom := by
  unfold kappaTail₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₁_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₁₀ innerHeadCarrier₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10 dR dS N).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k9)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₉_innerHead :
    (kappaTail₉ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₉ dR dS s M N).hom ≫ s ◁ (kappaTail₉ dR dS M N).hom := by
  unfold kappaTail₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₁₀_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₉ innerHeadCarrier₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ dR.ev)))))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9 dR N).hom ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k8)` at the inner source with a scalar head: the cell does not meet the source. -/
theorem kappaTail₈_innerHead :
    (kappaTail₈ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₈ dR dS s M N).hom ≫ s ◁ (kappaTail₈ dR dS M N).hom := by
  unfold kappaTail₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [kappaTail₉_innerHead dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerHeadCarrier₈ innerHeadCarrier₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [k8_withSourceSnd, k10_withSourceSnd, k11_withSourceSnd, k12_withSourceSnd, k14_withSourceSnd, k16_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ◁ ((k8 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (sourceHeadLFst dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((k8 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(k7)` at the inner source with a scalar head: the named square `ScalarHeadMergeSquareLo`. -/
theorem kappaTail₇_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N) :
    (kappaTail₇ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₇ dR dS s M N).hom ≫ s ◁ (kappaTail₇ dR dS M N).hom := by
  have key := hMerge
  unfold ScalarHeadMergeSquareLo at key
  have hn := kappaTail₈_innerHead dR dS s M N
  have e1 : (kappaTail₇ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      ((lunitInv (unitObj B)) ◁ ((unitBlockMerge (dS.withSource (s ≫ dS.coev)).coev dR.coev).hom ▷ (assocInv (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) R dR.dual ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (kappaTail₈ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₇ dR dS M N).hom =
      ((lunitInv (unitObj B)) ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (kappaTail₈ dR dS M N).hom := rfl
  rw [e1, e2]
  calc _ = ((lunitInv (unitObj B)) ◁ ((unitBlockMerge (dS.withSource (s ≫ dS.coev)).coev dR.coev).hom ▷ (assocInv (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) R dR.dual ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ ((kappaTail₈ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((unitBlockMerge (dS.withSource (s ≫ dS.coev)).coev dR.coev).hom ▷ (assocInv (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) R dR.dual ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ ((innerHeadCarrier₈ dR dS s M N).hom ≫ s ◁ (kappaTail₈ dR dS M N).hom) := by
        rw [hn]
    _ = (((lunitInv (unitObj B)) ◁ ((unitBlockMerge (dS.withSource (s ≫ dS.coev)).coev dR.coev).hom ▷ (assocInv (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) R dR.dual ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₈ dR dS s M N).hom) ⊗≫ s ◁ (kappaTail₈ dR dS M N).hom := by
        bicategory
    _ = ((innerHeadCarrier₇ dR dS s M N).hom ≫ s ◁ ((lunitInv (unitObj B)) ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 (s ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ s ◁ (kappaTail₈ dR dS M N).hom := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k6)` at the inner source with a scalar head: by the definition of the carrier. -/
theorem kappaTail₆_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N) :
    (kappaTail₆ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₆ dR dS s M N).hom ≫ s ◁ (kappaTail₆ dR dS M N).hom := by
  have hn := kappaTail₇_innerHead dR dS s M N hMerge
  have e1 : (kappaTail₆ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR (dS.withSource (s ≫ dS.coev))).hom ▷ (((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (kappaTail₇ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₆ dR dS M N).hom =
      ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (kappaTail₇ dR dS M N).hom := rfl
  have hc0 : s ◁ (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).inv ≫ s ◁ (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  have hc : s ◁ ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ s ◁ ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) = 𝟙 _ := hc0
  have ec : (innerHeadCarrier₆ dR dS s M N).hom =
      ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR (dS.withSource (s ≫ dS.coev))).hom ▷ (((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (innerHeadCarrier₇ dR dS s M N).hom ⊗≫ s ◁ ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) := rfl
  rw [e1, e2, ec]
  calc _ = ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR (dS.withSource (s ≫ dS.coev))).hom ▷ (((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ ((kappaTail₇ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR (dS.withSource (s ≫ dS.coev))).hom ▷ (((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ ((innerHeadCarrier₇ dR dS s M N).hom ≫ s ◁ (kappaTail₇ dR dS M N).hom) := by
        rw [hn]
    _ = ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR (dS.withSource (s ≫ dS.coev))).hom ▷ (((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (innerHeadCarrier₇ dR dS s M N).hom ⊗≫ (s ◁ ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ s ◁ ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ s ◁ (kappaTail₇ dR dS M N).hom := by
        rw [hc]
        bicategory
    _ = _ := by
        bicategory

/-- `(k5)` at the inner source with a scalar head: by the definition of the carrier. -/
theorem kappaTail₅_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N) :
    (kappaTail₅ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₅ dR dS s M N).hom ≫ s ◁ (kappaTail₅ dR dS M N).hom := by
  have hn := kappaTail₆_innerHead dR dS s M N hMerge
  have e1 : (kappaTail₅ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ (kappaTail₆ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₅ dR dS M N).hom =
      ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ (kappaTail₆ dR dS M N).hom := rfl
  have hc0 : s ◁ (whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))).inv ≫ s ◁ (whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  have hc : s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s ◁ ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) = 𝟙 _ := hc0
  have ec : (innerHeadCarrier₅ dR dS s M N).hom =
      ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ (innerHeadCarrier₆ dR dS s M N).hom ⊗≫ s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) := rfl
  rw [e1, e2, ec]
  calc _ = ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ ((kappaTail₆ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ ((innerHeadCarrier₆ dR dS s M N).hom ≫ s ◁ (kappaTail₆ dR dS M N).hom) := by
        rw [hn]
    _ = ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ (innerHeadCarrier₆ dR dS s M N).hom ⊗≫ (s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s ◁ ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ (kappaTail₆ dR dS M N).hom := by
        rw [hc]
        bicategory
    _ = _ := by
        bicategory

/-- `(k4)` at the inner source with a scalar head: the named square `ScalarHeadAssocSquareLo`. -/
theorem kappaTail₄_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N)
    (hAssoc : ScalarHeadAssocSquareLo dR dS s M N) :
    (kappaTail₄ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₄ dR dS s M N).hom ≫ s ◁ (kappaTail₄ dR dS M N).hom := by
  have key := hAssoc
  unfold ScalarHeadAssocSquareLo at key
  have hn := kappaTail₅_innerHead dR dS s M N hMerge
  have e1 : (kappaTail₄ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (kappaTail₅ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₄ dR dS M N).hom =
      (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (kappaTail₅ dR dS M N).hom := rfl
  rw [e1, e2]
  calc _ = (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ ((kappaTail₅ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ ((innerHeadCarrier₅ dR dS s M N).hom ≫ s ◁ (kappaTail₅ dR dS M N).hom) := by
        rw [hn]
    _ = ((dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ (dS.withSource (s ≫ dS.coev)).dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₅ dR dS s M N).hom) ⊗≫ s ◁ (kappaTail₅ dR dS M N).hom := by
        bicategory
    _ = ((innerHeadCarrier₄ dR dS s M N).hom ≫ s ◁ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 (s ≫ ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ s ◁ (kappaTail₅ dR dS M N).hom := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k3)` at the inner source with a scalar head: by the definition of the carrier. -/
theorem kappaTail₃_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N)
    (hAssoc : ScalarHeadAssocSquareLo dR dS s M N) :
    (kappaTail₃ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₃ dR dS s M N).hom ≫ s ◁ (kappaTail₃ dR dS M N).hom := by
  have hn := kappaTail₄_innerHead dR dS s M N hMerge hAssoc
  have e1 : (kappaTail₃ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ▷ ((assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (kappaTail₄ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₃ dR dS M N).hom =
      (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (kappaTail₄ dR dS M N).hom := rfl
  have hc0 : s ◁ (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).inv ≫ s ◁ (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  have hc : s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) = 𝟙 _ := hc0
  have ec : (innerHeadCarrier₃ dR dS s M N).hom =
      (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ▷ ((assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (innerHeadCarrier₄ dR dS s M N).hom ⊗≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) := rfl
  rw [e1, e2, ec]
  calc _ = (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ▷ ((assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ ((kappaTail₄ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ▷ ((assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ ((innerHeadCarrier₄ dR dS s M N).hom ≫ s ◁ (kappaTail₄ dR dS M N).hom) := by
        rw [hn]
    _ = (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ▷ ((assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ⊗≫ (innerHeadCarrier₄ dR dS s M N).hom ⊗≫ (s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ s ◁ (kappaTail₄ dR dS M N).hom := by
        rw [hc]
        bicategory
    _ = _ := by
        bicategory

/-- `(k2)` at the inner source with a scalar head: the named square `ScalarHeadBoxSquareLo`. -/
theorem kappaTail₂_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N)
    (hAssoc : ScalarHeadAssocSquareLo dR dS s M N)
    (hBox : ScalarHeadBoxSquareLo dR dS s M N) :
    (kappaTail₂ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (innerHeadCarrier₂ dR dS s M N).hom ≫ s ◁ (kappaTail₂ dR dS M N).hom := by
  have key := hBox
  unfold ScalarHeadBoxSquareLo at key
  have hn := kappaTail₃_innerHead dR dS s M N hMerge hAssoc
  have e1 : (kappaTail₂ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      (dR.coev ◁ ((k2 dR M).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (kappaTail₃ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₂ dR dS M N).hom =
      (dR.coev ◁ ((k2 dR M).hom ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (kappaTail₃ dR dS M N).hom := rfl
  rw [e1, e2]
  calc _ = (dR.coev ◁ ((k2 dR M).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ ((kappaTail₃ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = (dR.coev ◁ ((k2 dR M).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ ((innerHeadCarrier₃ dR dS s M N).hom ≫ s ◁ (kappaTail₃ dR dS M N).hom) := by
        rw [hn]
    _ = ((dR.coev ◁ ((k2 dR M).hom ▷ ((((dS.withSource (s ≫ dS.coev)).coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S (dS.withSource (s ≫ dS.coev)).dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.withSource (s ≫ dS.coev)).ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₃ dR dS s M N).hom) ⊗≫ s ◁ (kappaTail₃ dR dS M N).hom := by
        bicategory
    _ = ((innerHeadCarrier₂ dR dS s M N).hom ≫ s ◁ (dR.coev ◁ ((k2 dR M).hom ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 (s ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ s ◁ (kappaTail₃ dR dS M N).hom := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k1)` at the inner source with a scalar head: the named square `ScalarHeadSplitSquareLo`. -/
theorem kappaTail₁_innerHead
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N)
    (hAssoc : ScalarHeadAssocSquareLo dR dS s M N)
    (hBox : ScalarHeadBoxSquareLo dR dS s M N)
    (hSplit : ScalarHeadSplitSquareLo dR dS s M N) :
    (kappaTail₁ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (scHd dR dS s M N).hom ≫ s ◁ (kappaTail₁ dR dS M N).hom := by
  have key := hSplit
  unfold ScalarHeadSplitSquareLo at key
  have hn := kappaTail₂_innerHead dR dS s M N hMerge hAssoc hBox
  have e1 : (kappaTail₁ dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      (dR.coev ◁ ((k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ (kappaTail₂ dR (dS.withSource (s ≫ dS.coev)) M N).hom := rfl
  have e2 : (kappaTail₁ dR dS M N).hom =
      (dR.coev ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ (kappaTail₂ dR dS M N).hom := rfl
  rw [e1, e2]
  calc _ = (dR.coev ◁ ((k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ ((kappaTail₂ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom) := by
        bicategory
    _ = (dR.coev ◁ ((k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ ((innerHeadCarrier₂ dR dS s M N).hom ≫ s ◁ (kappaTail₂ dR dS M N).hom) := by
        rw [hn]
    _ = ((dR.coev ◁ ((k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ (innerHeadCarrier₂ dR dS s M N).hom) ⊗≫ s ◁ (kappaTail₂ dR dS M N).hom := by
        bicategory
    _ = ((scHd dR dS s M N).hom ≫ s ◁ (dR.coev ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 (s ≫ (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ⊗≫ s ◁ (kappaTail₂ dR dS M N).hom := by
        rw [key]
    _ = _ := by
        bicategory

/-- **`κ_{R,S}(M, N)` at its inner source `s ≫ C_S`**, from the four named squares: followed by the extraction of the scalar from
the necklace it is the head extraction `scHd` followed by `s ◁ κ_{R,S}(M, N)`. -/
theorem kappaLower_innerHead_of
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N)
    (hAssoc : ScalarHeadAssocSquareLo dR dS s M N)
    (hBox : ScalarHeadBoxSquareLo dR dS s M N)
    (hSplit : ScalarHeadSplitSquareLo dR dS s M N) :
    (kappaLower dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
      (scHd dR dS s M N).hom ≫ s ◁ (kappaLower dR dS M N).hom := by
  rw [kappaLower_hom_tail, kappaLower_hom_tail]
  exact kappaTail₁_innerHead dR dS s M N hMerge hAssoc hBox hSplit

/-- **Square (C_h) of (S1-raw) from the four named squares.** -/
theorem kappaInnerHeadSquareSnd_of
    (hMerge : ScalarHeadMergeSquareLo dR dS s M N)
    (hAssoc : ScalarHeadAssocSquareLo dR dS s M N)
    (hBox : ScalarHeadBoxSquareLo dR dS s M N)
    (hSplit : ScalarHeadSplitSquareLo dR dS s M N) :
    KappaInnerHeadSquareSnd dR dS s M N :=
  kappaLower_innerHead_of dR dS s M N hMerge hAssoc hBox hSplit

end InnerHead

end Cattrace.ShadowEvents
