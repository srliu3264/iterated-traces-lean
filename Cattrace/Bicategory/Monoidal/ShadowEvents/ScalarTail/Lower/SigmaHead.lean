import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SigmaHeadCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# The swap `σ_{R,S}(M, N)` of the raw lower rotation at the source of the second pair with a scalar head

Two `rfl` lemmas, four carriers and five theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G4/scalar_tail_N3C/gen/gen_sigma_head_lo.py`). Raw events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells
`M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I`; no shadow datum, no triangle 2-cell, no hypothesis.

`σ_{R,S}(M, N)` is the 2-isomorphism `sigmaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at `dR dS M N`,
from the necklace `Φ_{R,S}(M, N)` to the swapped necklace `Φ_{S,R}(N, M)`; it is a chain of four cells with tails `sigmaTail₁`, …,
`sigmaTail₄` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma`). In the declaration docstrings (s1) is its
first cell `s1 dR dS`, the swap of the two sources behind `L•_I`; (s2) and (s4) are its second and fourth cells `s2 dR dS M N` and
`s4 dR dS`; the third is the cell of `cyclicShiftBraid`. With the source of the second events replaced by `s ⊙ C_S`
(`dS.withSource (s ≫ dS.coev)`) the module proves

  `(sigmaLower dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom = (neckHeadLo dR dS s M N).hom ≫ s ◁ (sigmaLower dR dS M N).hom`

— `sigmaHeadSquareSnd dR dS s M N : SigmaHeadSquareSnd dR dS s M N`, the proposition `SigmaHeadSquareSnd` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`: the square marked (B_h) of the scalar-head square (S1-raw) there. Before the swap
the scalar heads the FIRST source of `Φ_{R,S}(M, N)` (carrier `neckHeadLo`), after it the SECOND source of `Φ_{S,R}(N, M)` (carrier
`neckHeadSwapLo`).

**The carriers.** `sigmaHeadSndCarrier_j dR dS s M N` (j = 1, …, 4) is a 2-isomorphism from the j-th source word of `σ` at the source
`s ⊙ C_S` to `s ⊙` the j-th source word: for j = 1 it is `sourceHeadLFst C_S C_R s`, for j = 2, 3, 4 it is `sourceHeadLSnd C_R C_S s`,
right-whiskered by the rest of the word.

**The theorems.** `sigmaTail_j_headSnd` (j = 4, …, 1):
`(sigmaTail_j dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom = (sigmaHeadSndCarrier_j dR dS s M N).hom ≫ s ◁ (sigmaTail_j dR dS M N).hom`,
each from the lemma of the next tail. For j = 4, 3, 2 the cell does not meet the sources and passes the carrier by the interchange law
(`whisker_exchange`); `s2_withSourceSnd` and `s4_withSourceSnd` say, by `rfl`, that (s2) and (s4) do not depend on the source of the
second events. For j = 1 the cell (s1) is, by definition, the generic swap `sourceSwapL C_S C_R`, and the step is the local square
`sourceSwapL_scalarHead C_S C_R s`. The head follows from the lemma of j = 1 through `sigmaLower_eq_tail`, the first carrier being
`neckHeadLo` once unfolded.

**The class.** Typed over and binding `SymmetricMonoidalBicategoryWeak`.

**The cells and facts used.** `neckHeadLo` and `neckHeadSwapLo` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`);
`sourceHeadLFst` and `sourceHeadLSnd` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `sourceSwapL` and
`sourceSwapL_scalarHead` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SigmaHeadCells`); `sigmaLower_eq_tail`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma`); `s1`, `s2` and `s4`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`); `withSource`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource`); `cyclicShiftBraid`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSourceSnd

/-! `(s2)`, `(s4)` do not read the source of the second datum (`rfl`). `(s1)` reads it: `s1 dR dS` is the generic
`BraidedMonoidalBicategory.sourceSwapL dS.coev dR.coev` by definition (used as such in `sigmaTail₁_headSnd`). -/
variable (c'' : unitObj B ⟶ S ⊗ dS.dual) (M : R ⟶ S) (N : S ⟶ R)
theorem s2_withSourceSnd : s2 dR (dS.withSource c'') M N = s2 dR dS M N := rfl
theorem s4_withSourceSnd : s4 dR (dS.withSource c'') = s4 dR dS := rfl

end WithSourceSnd

section SigmaHeadSnd

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The carrier at the source word of `sigmaTail₄`, the source `C_S` with a scalar head. -/
def sigmaHeadSndCarrier₄ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ (s ≫ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dR.coev dS.coev s) (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₃`, the source `C_S` with a scalar head. -/
def sigmaHeadSndCarrier₃ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ (s ≫ dS.coev)) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dR.coev dS.coev s) (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₂`, the source `C_S` with a scalar head. -/
def sigmaHeadSndCarrier₂ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ (s ≫ dS.coev)) ≫ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≅
      s ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLSnd dR.coev dS.coev s) (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₁`, the source `C_S` with a scalar head. -/
def sigmaHeadSndCarrier₁ :
    (lunitInv (unitObj B) ≫ ((s ≫ dS.coev) ⊗ₘ dR.coev)) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅
      s ≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLFst dS.coev dR.coev s) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The 4-th cell of `σ` at the source with a scalar head: the cell does not meet the sources. -/
theorem sigmaTail₄_headSnd :
    (sigmaTail₄ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom =
      (sigmaHeadSndCarrier₄ dR dS s M N).hom ≫ s ◁ (sigmaTail₄ dR dS M N).hom := by
  unfold sigmaTail₄ neckHeadSwapLo sigmaHeadSndCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [s2_withSourceSnd, s4_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ (s ≫ dS.coev))) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ ((s4 dR dS).hom))) ≫ (sourceHeadLSnd dR.coev dS.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dR.coev dS.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev))) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ ((s4 dR dS).hom)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The 3-th cell of `σ` at the source with a scalar head: the cell does not meet the sources. -/
theorem sigmaTail₃_headSnd :
    (sigmaTail₃ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom =
      (sigmaHeadSndCarrier₃ dR dS s M N).hom ≫ s ◁ (sigmaTail₃ dR dS M N).hom := by
  unfold sigmaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [sigmaTail₄_headSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadSndCarrier₃ sigmaHeadSndCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [s2_withSourceSnd, s4_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ (s ≫ dS.coev))) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≫ (sourceHeadLSnd dR.coev dS.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dR.coev dS.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev))) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The 2-th cell of `σ` at the source with a scalar head: the cell does not meet the sources. -/
theorem sigmaTail₂_headSnd :
    (sigmaTail₂ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom =
      (sigmaHeadSndCarrier₂ dR dS s M N).hom ≫ s ◁ (sigmaTail₂ dR dS M N).hom := by
  unfold sigmaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [sigmaTail₃_headSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadSndCarrier₂ sigmaHeadSndCarrier₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  try simp only [s2_withSourceSnd, s4_withSourceSnd]
  try dsimp only [withSource]
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ (s ≫ dS.coev))) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ (sourceHeadLSnd dR.coev dS.coev s).hom ▷ _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLSnd dR.coev dS.coev s).hom ▷ _ ≫ (s ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev))) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- `(s1)` at the source with a scalar head: the cell meets the sources. -/
theorem sigmaTail₁_headSnd :
    (sigmaTail₁ dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom =
      (sigmaHeadSndCarrier₁ dR dS s M N).hom ≫ s ◁ (sigmaTail₁ dR dS M N).hom := by
  have key : (s1 dR (dS.withSource (s ≫ dS.coev))).hom ≫ (α_ _ _ _).inv ≫
        (sourceHeadLSnd dR.coev dS.coev s).hom ▷ braid (R ⊗ dR.dual) (S ⊗ dS.dual) =
      (sourceHeadLFst dS.coev dR.coev s).hom ≫ s ◁ (s1 dR dS).hom ≫ s ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv :=
    sourceSwapL_scalarHead dS.coev dR.coev s
  unfold sigmaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  rw [sigmaTail₂_headSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadSndCarrier₁ sigmaHeadSndCarrier₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ ((s1 dR (dS.withSource (s ≫ dS.coev))).hom ≫ (α_ _ _ _).inv ≫
        (sourceHeadLSnd dR.coev dS.coev s).hom ▷ braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFst dS.coev dR.coev s).hom ≫ s ◁ (s1 dR dS).hom ≫ s ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv) ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by
        bicategory

/-- **Square (B_h) of (S1-raw)**: the swap `σ_{R,S}(M, N)` at the source `s ≫ C_S`, followed by the extraction `neckHeadSwapLo` of the
scalar from the second source of the swapped necklace, is the extraction `neckHeadLo` from the first source of the necklace followed by
`s ◁ σ_{R,S}(M, N)`. -/
theorem sigmaHeadSquareSnd : SigmaHeadSquareSnd dR dS s M N := by
  unfold SigmaHeadSquareSnd
  rw [sigmaLower_eq_tail, sigmaLower_eq_tail]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, Category.id_comp, whiskerLeft_comp]
  rw [sigmaTail₁_headSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaHeadSndCarrier₁ neckHeadLo
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id,
    Category.id_comp]
  bicategory

end SigmaHeadSnd

end Cattrace.ShadowEvents
