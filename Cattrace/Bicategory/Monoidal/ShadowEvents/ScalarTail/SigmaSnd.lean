import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCellsSnd
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# The swap `σ_{R,S}(M, N)` of the raw rearrangement at the sink of `dS` with a scalar tail

For events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I` and
`dSs := dS.withSink (dS.ev ≫ s)`, this module proves

`(sigmaLower dR dSs M N).hom ≫ (neckTail dS dR s N M).hom = (neckTailSwap dS dR s N M).hom ≫ (sigmaLower dR dS M N).hom ▷ s`

(`sigmaLower_scalarTailSnd`): before the swap `σ_{R,S}(M, N) = sigmaLower dR dS M N`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) the scalar stands at the second sink of the necklace
`necklaceLower dR dS M N` and is taken out by the carrier `neckTailSwap dS dR s N M`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma`; the cell `sinkTailSnd`), after it at the first sink of the swapped necklace
`necklaceLower dS dR N M`, taken out by the carrier `neckTail dS dR s N M` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter`;
the cell `sinkTailFst`). It is the square of `σ` for the scalar-tail square at the sink of the SECOND pair
(stated in a later module of this family); the square of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma` has the scalar
at the sink of `dR`. Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ShadowEvents` (typed and proved by
SHEAF G4 hand N3, 2026-12-02; the text is generated, by the script `lean/.sandbox/G4/scalar_tail_N3/gen/gen_sigma_snd.py`).

* `s1_withSinkSnd`, `s2_withSinkSnd` — the cells `s1`, `s2` of `σ` do not change when the sink of `dS` is replaced.
* `sigmaTailSndCarrier₄`, …, `sigmaTailSndCarrier₁` — the carriers of the scalar at the source words of the four tails
  `sigmaTail₄`, …, `sigmaTail₁` of `σ` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma`), built on
  `sinkTailSnd` of `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`.
* `sigmaTail₄_scalarTailSnd` — the fourth cell (s4) of `σ`, the swap of the two sinks, which meets them:
  `sinkSwap_scalarTailSnd` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCellsSnd` (`braidNat` at a composite in its first slot
  and the unit square of `b_{I,I}` at a scalar in the first factor, which uses the second unit cell `ζ` of the braiding), whiskered.
  `sigmaTail₃_scalarTailSnd`, `sigmaTail₂_scalarTailSnd`, `sigmaTail₁_scalarTailSnd` — the first three cells of `σ` do not meet the
  sinks: one interchange each.
* `sigmaLower_scalarTailSnd` — the first tail's lemma, through the landed `sigmaLower_eq_tail` (the same module as the tails).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSinkSnd

/-! (s1), (s2) do not read the sink of `dS` (`rfl`). -/
variable (e'' : dS.dual ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)
theorem s1_withSinkSnd : s1 dR (dS.withSink e'') = s1 dR dS := rfl
theorem s2_withSinkSnd : s2 dR (dS.withSink e'') M N = s2 dR dS M N := rfl

end WithSinkSnd

section ScalarTailSnd

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The carrier at the source word of `sigmaTail₄`, the scalar at the sink of `dS`. -/
def sigmaTailSndCarrier₄ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B)) ≅
      (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (whiskerLeftIso (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (sinkTailSnd dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₃`, the scalar at the sink of `dS`. -/
def sigmaTailSndCarrier₃ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B))) ≅
      (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) (sinkTailSnd dR.ev dS.ev s)))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₂`, the scalar at the sink of `dS`. -/
def sigmaTailSndCarrier₂ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B))) ≅
      (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual) (sinkTailSnd dR.ev dS.ev s)))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₁`, the scalar at the sink of `dS`. -/
def sigmaTailSndCarrier₁ :
    (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B)) ≅
      ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual) (sinkTailSnd dR.ev dS.ev s))) ≪⊗≫
    Iso.refl _

/-- (s4) at the sink of `dS` with a scalar tail. -/
theorem sigmaTail₄_scalarTailSnd :
    (sigmaTail₄ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTail dS dR s N M).hom =
      (sigmaTailSndCarrier₄ dR dS s M N).hom ≫ (sigmaTail₄ dR dS M N).hom ▷ s := by
  have key : (s4 dR (dS.withSink (dS.ev ≫ s))).hom ≫ (sinkTailFst dS.ev dR.ev s).hom =
      braid (dS.dual ⊗ S) (dR.dual ⊗ R) ◁ (sinkTailSnd dR.ev dS.ev s).hom ≫
        (α_ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) s).inv ≫ (s4 dR dS).hom ▷ s :=
    sinkSwap_scalarTailSnd dS.ev dR.ev s
  unfold sigmaTail₄ neckTail sigmaTailSndCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  calc _ = (lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ ((s4 dR (dS.withSink (dS.ev ≫ s))).hom ≫ (sinkTailFst dS.ev dR.ev s).hom)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ◁ (sinkTailSnd dR.ev dS.ev s).hom ≫ (α_ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) s).inv ≫ (s4 dR dS).hom ▷ s)))) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- The 3-th cell of `σ` at the sink of `dS` with a scalar tail: the cell does not meet the sinks. -/
theorem sigmaTail₃_scalarTailSnd :
    (sigmaTail₃ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTail dS dR s N M).hom =
      (sigmaTailSndCarrier₃ dR dS s M N).hom ≫ (sigmaTail₃ dR dS M N).hom ▷ s := by
  unfold sigmaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [sigmaTail₄_scalarTailSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailSndCarrier₃ sigmaTailSndCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try simp only [s1_withSinkSnd, s2_withSinkSnd]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B)) ≫ _ ◁ ((sinkTailSnd dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ (_ ◁ ((sinkTailSnd dR.ev dS.ev s).hom) ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ (((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ s))))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The 2-th cell of `σ` at the sink of `dS` with a scalar tail: the cell does not meet the sinks. -/
theorem sigmaTail₂_scalarTailSnd :
    (sigmaTail₂ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTail dS dR s N M).hom =
      (sigmaTailSndCarrier₂ dR dS s M N).hom ≫ (sigmaTail₂ dR dS M N).hom ▷ s := by
  unfold sigmaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [sigmaTail₃_scalarTailSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailSndCarrier₂ sigmaTailSndCarrier₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try simp only [s1_withSinkSnd, s2_withSinkSnd]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B)) ≫ _ ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailSnd dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (_ ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailSnd dR.ev dS.ev s).hom)) ≫ (s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ s)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The 1-th cell of `σ` at the sink of `dS` with a scalar tail: the cell does not meet the sinks. -/
theorem sigmaTail₁_scalarTailSnd :
    (sigmaTail₁ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTail dS dR s N M).hom =
      (sigmaTailSndCarrier₁ dR dS s M N).hom ≫ (sigmaTail₁ dR dS M N).hom ▷ s := by
  unfold sigmaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [sigmaTail₂_scalarTailSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailSndCarrier₁ sigmaTailSndCarrier₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try simp only [s1_withSinkSnd, s2_withSinkSnd]
  try dsimp only [withSink]
  calc _ = ((s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ lunit (unitObj B)) ≫ _ ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailSnd dR.ev dS.ev s).hom)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (_ ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailSnd dR.ev dS.ev s).hom))) ≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ s)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **The σ-square of N3 at the second pair**: the swap `σ_{R,S}(M, N)` at the sink `E'_S ≫ s`, followed by the extraction `neckTail`
of the scalar from the first sink of the swapped necklace, is the extraction `neckTailSwap` from the second sink of the necklace
followed by `σ_{R,S}(M, N) ▷ s`. -/
theorem sigmaLower_scalarTailSnd :
    (sigmaLower dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTail dS dR s N M).hom =
      (neckTailSwap dS dR s N M).hom ≫ (sigmaLower dR dS M N).hom ▷ s := by
  rw [sigmaLower_eq_tail, sigmaLower_eq_tail]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, Category.id_comp, comp_whiskerRight]
  rw [sigmaTail₁_scalarTailSnd dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailSndCarrier₁ neckTailSwap
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.assoc, Category.comp_id]
  bicategory

end ScalarTailSnd

end Cattrace.ShadowEvents
