import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHeadCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSourceSigma
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# The swap `σ°_{R,S}(M, N)` of the raw upper rotation at a source with a scalar head

Two `rfl` lemmas, four carriers and five theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G4/scalar_tail_N3C/gen/gen_sigma_head.py`). Raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (a
0-cell `A'`, a source `C' : I ⟶ A' ⊗ A`, a sink `E' : A ⊗ A' ⟶ I`, no relation between them), 1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar
`s : I ⟶ I`; no shadow datum, no triangle 2-cell, no hypothesis.

`σ°_{R,S}(M, N)` is the 2-isomorphism `sigmaMirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) at `dR dS M N`, from
the mirrored necklace `Φ°_{R,S}(M, N) = necklaceMirror dR dS M N` to the swapped one `Φ°_{S,R}(N, M)`; it is a chain of four cells with
tails `sigmaMirrorTail_1`, …, `sigmaMirrorTail_4` (`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSourceSigma`). In the
declaration docstrings (s1°) is its first cell `s1Mirror dR dS`, the swap of the two sources behind `R•_I`; (s2°) and (s4°) are its
second and fourth cells `s2Mirror dR dS M N` and `s4Mirror dR dS`; the third is the cell of `cyclicShiftMirrorBraid`. With the source
of the FIRST events replaced by `s ⊙ C'_R` (`dR.withSource (s ≫ dR.coev)`) the module proves

  `(sigmaMirror (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom = (neckHead dR dS s M N).hom ≫ s ◁ (sigmaMirror dR dS M N).hom`

— `sigmaMirrorHeadSquare dR dS s M N : SigmaMirrorHeadSquare dR dS s M N`, the proposition `SigmaMirrorHeadSquare` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage`; the docstring of the head marks it (B°). Before the swap the scalar heads the
FIRST source of `Φ°_{R,S}(M, N)` (carrier `neckHead`), after it the SECOND source of `Φ°_{S,R}(N, M)` (carrier `neckHeadSwap`).

**The carriers.** `sigmaHeadCarrier_j dR dS s M N` (j = 1, …, 4) is a 2-isomorphism from the j-th source word of `σ°` at the source
`s ⊙ C'_R` to `s ⊙` the j-th source word: for j = 1 it is `sourceHeadFst C'_R C'_S s`, for j = 2, 3, 4 it is `sourceHeadSnd C'_S C'_R s`,
right-whiskered by the rest of the word.

**The theorems.** `sigmaMirrorTail_j_head` (j = 4, …, 1):
`(sigmaMirrorTail_j (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom = (sigmaHeadCarrier_j dR dS s M N).hom ≫ s ◁ (sigmaMirrorTail_j dR dS M N).hom`,
each from the lemma of the next tail. For j = 4, 3, 2 the cell does not meet the sources and passes the carrier by the interchange law
(`whisker_exchange`); `s2Mirror_withSourceFst` and `s4Mirror_withSourceFst` say, by `rfl`, that (s2°) and (s4°) do not depend on the
source of the first events. For j = 1 the cell (s1°) is, by definition, the generic swap `sourceSwap C'_R C'_S`, and the step is the
local square `sourceSwap_scalarHead C'_R C'_S s`. The head follows from the lemma of j = 1 through `sigmaMirror_eq_tail`, the first
carrier being `neckHead` once unfolded.

**The class.** Typed over and binding `SymmetricMonoidalBicategoryWeak`.

**The cells and facts used.** `neckHead` and `neckHeadSwap` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage`); `sourceHeadFst`
and `sourceHeadSnd` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`); `sourceSwap` and `sourceSwap_scalarHead`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHeadCells`); `sigmaMirror_eq_tail`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSourceSigma`); `s1Mirror`, `s2Mirror`, `s4Mirror`, `necklaceMirror` and
`withSource` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`); `cyclicShiftMirrorBraid`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEventsUpper
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

section WithSourceFst

/-! `(s2°)`, `(s4°)` do not read the source of the first datum (`rfl`). `(s1°)` reads it: `s1Mirror dR dS` is the generic
`BraidedMonoidalBicategory.sourceSwap dR.coev dS.coev` by definition (used as such in `sigmaMirrorTail_1_head`). -/
variable (c' : unitObj B ⟶ dR.dual ⊗ R) (M : R ⟶ S) (N : S ⟶ R)
theorem s2Mirror_withSourceFst : s2Mirror (dR.withSource c') dS M N = s2Mirror dR dS M N := rfl
theorem s4Mirror_withSourceFst : s4Mirror (dR.withSource c') dS = s4Mirror dR dS := rfl

end WithSourceFst

section SigmaHead

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The carrier at the source word of `sigmaMirrorTail_4`, the source `C'_R` with a scalar head. -/
def sigmaHeadCarrier_4 :
    runitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫ (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≅
      s ≫ (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫ (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadSnd dS.coev dR.coev s) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaMirrorTail_3`, the source `C'_R` with a scalar head. -/
def sigmaHeadCarrier_3 :
    runitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ ((braid (dS.dual ⊗ R) (dR.dual ⊗ S) ≫ cyclicShiftMirror R dR.dual S dS.dual) ≫ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≅
      s ≫ (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ ((braid (dS.dual ⊗ R) (dR.dual ⊗ S) ≫ cyclicShiftMirror R dR.dual S dS.dual) ≫ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadSnd dS.coev dR.coev s) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ braid (dS.dual ⊗ R) (dR.dual ⊗ S) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaMirrorTail_2`, the source `C'_R` with a scalar head. -/
def sigmaHeadCarrier_2 :
    runitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev)) ≫ ((braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≅
      s ≫ (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadSnd dS.coev dR.coev s) (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaMirrorTail_1`, the source `C'_R` with a scalar head. -/
def sigmaHeadCarrier_1 :
    (runitInv (unitObj B) ≫ ((s ≫ dR.coev) ⊗ₘ dS.coev)) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≅
      s ≫ ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadFst dR.coev dS.coev s) (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The 4-th cell of `σ°` at the source with a scalar head: the cell does not meet the sources. -/
theorem sigmaMirrorTail_4_head :
    (sigmaMirrorTail_4 (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom =
      (sigmaHeadCarrier_4 dR dS s M N).hom ≫ s ◁ (sigmaMirrorTail_4 dR dS M N).hom := by
  unfold sigmaMirrorTail_4 neckHeadSwap sigmaHeadCarrier_4
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [s2Mirror_withSourceFst, s4Mirror_withSourceFst]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((runitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ◁ ((cyclicShiftMirror S dS.dual R dR.dual) ◁ ((s4Mirror dR dS).hom))) ≫ (sourceHeadSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ◁ ((cyclicShiftMirror S dS.dual R dR.dual) ◁ ((s4Mirror dR dS).hom)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The 3-th cell of `σ°` at the source with a scalar head: the cell does not meet the sources. -/
theorem sigmaMirrorTail_3_head :
    (sigmaMirrorTail_3 (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom =
      (sigmaHeadCarrier_3 dR dS s M N).hom ≫ s ◁ (sigmaMirrorTail_3 dR dS M N).hom := by
  unfold sigmaMirrorTail_3
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [sigmaMirrorTail_4_head dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadCarrier_3 sigmaHeadCarrier_4
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [s2Mirror_withSourceFst, s4Mirror_withSourceFst]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((runitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ◁ ((cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≫ (sourceHeadSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ◁ ((cyclicShiftMirrorBraid R dR.dual S dS.dual).hom ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The 2-th cell of `σ°` at the source with a scalar head: the cell does not meet the sources. -/
theorem sigmaMirrorTail_2_head :
    (sigmaMirrorTail_2 (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom =
      (sigmaHeadCarrier_2 dR dS s M N).hom ≫ s ◁ (sigmaMirrorTail_2 dR dS M N).hom := by
  unfold sigmaMirrorTail_2
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [sigmaMirrorTail_3_head dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadCarrier_2 sigmaHeadCarrier_3
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [s2Mirror_withSourceFst, s4Mirror_withSourceFst]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((runitInv (unitObj B) ≫ (dS.coev ⊗ₘ (s ≫ dR.coev))) ◁ ((s2Mirror dR dS M N).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≫ (sourceHeadSnd dS.coev dR.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadSnd dS.coev dR.coev s).hom ▷ _ ≫ (s ≫ (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev))) ◁ ((s2Mirror dR dS M N).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(s1°)` at the source with a scalar head: the cell meets the sources. -/
theorem sigmaMirrorTail_1_head :
    (sigmaMirrorTail_1 (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom =
      (sigmaHeadCarrier_1 dR dS s M N).hom ≫ s ◁ (sigmaMirrorTail_1 dR dS M N).hom := by
  have key : (s1Mirror (dR.withSource (s ≫ dR.coev)) dS).hom ≫ (α_ _ _ _).inv ≫
        (sourceHeadSnd dS.coev dR.coev s).hom ▷ braid (dS.dual ⊗ S) (dR.dual ⊗ R) =
      (sourceHeadFst dR.coev dS.coev s).hom ≫ s ◁ (s1Mirror dR dS).hom ≫ s ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv :=
    sourceSwap_scalarHead dR.coev dS.coev s
  unfold sigmaMirrorTail_1
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [sigmaMirrorTail_2_head dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadCarrier_1 sigmaHeadCarrier_2
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ ((s1Mirror (dR.withSource (s ≫ dR.coev)) dS).hom ≫ (α_ _ _ _).inv ≫
        (sourceHeadSnd dS.coev dR.coev s).hom ▷ braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadFst dR.coev dS.coev s).hom ≫ s ◁ (s1Mirror dR dS).hom ≫ s ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by
        bicategory

/-- **Square (B°)**: the swap `σ°_{R,S}(M, N)` at the source `s ≫ C'_R`, followed by the extraction `neckHeadSwap` of the
scalar from the second source of the swapped mirrored necklace, is the extraction `neckHead` from the first source of the mirrored
necklace followed by `s ◁ σ°_{R,S}(M, N)`. -/
theorem sigmaMirrorHeadSquare : SigmaMirrorHeadSquare dR dS s M N := by
  unfold SigmaMirrorHeadSquare
  rw [sigmaMirror_eq_tail, sigmaMirror_eq_tail]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, Category.id_comp, whiskerLeft_comp]
  rw [sigmaMirrorTail_1_head dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadCarrier_1 neckHead
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id,
    Category.id_comp]
  bicategory

end SigmaHead

end Cattrace.ShadowEventsUpper
