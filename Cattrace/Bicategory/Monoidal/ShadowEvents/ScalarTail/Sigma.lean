import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# The swap `σ_{R,S}(M, N)` of the raw rearrangement at the sink of `dR` with a scalar tail

For events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I` and
`dRs := dR.withSink (dR.ev ≫ s)`, this module proves

`(sigmaLower dRs dS M N).hom ≫ (neckTailSwap dR dS s M N).hom = (neckTail dR dS s M N).hom ≫ (sigmaLower dR dS M N).hom ▷ s`

(`sigmaLower_scalarTail`): the swap `σ_{R,S}(M, N) = sigmaLower dR dS M N` from the necklace `necklaceLower dR dS M N` to the swapped
necklace `necklaceLower dS dR N M` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at the sink `dR.ev ≫ s`,
followed by the extraction of `s` from the swapped necklace, is the extraction of `s` from the necklace (`neckTail` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter`) followed by `σ_{R,S}(M, N)`, whiskered by `s`. Typed over
`[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ShadowEvents` (typed and proved by SHEAF G4 hand N3, 2026-12-02; the
text is generated, by the script `lean/.sandbox/G4/scalar_tail_N3/gen/gen_sigma.py`).

This is the square that the docstrings of this family of modules call (B): the second of the three squares — (A) for `κ` at its outer
sink, (B) for the swap `σ`, (C) for `κ` at its inner sink — whose pasting is the scalar-tail square of the raw rearrangement, called
N3 there (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage`).

* `neckTailSwap dR dS s M N : necklaceLower dS dRs N M ≅ necklaceLower dS dR N M ≫ s` — the carrier of the scalar at the swapped
  necklace (called `c₂` in its docstring): `sinkTailSnd dS.ev dR.ev s` of `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`,
  whiskered by the word before the two sinks.
* `s1_withSink`, `s2_withSink` — the cells `s1`, `s2` of `σ` do not change when the sink of `dR` is replaced (`rfl`);
  `s4_eq_sinkSwap : s4 dR dS = sinkSwap dS.ev dR.ev` — the fourth cell of `σ` is the swap of the two sinks of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells` (`rfl`).
* `sigmaTailCarrier₄`, …, `sigmaTailCarrier₁` — the carriers of the scalar at the source words of the four tails `sigmaTail₄`, …,
  `sigmaTail₁` of `σ` (the j-th tail is the composite of the cells from the j-th to the fourth;
  `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma`).
* `sigmaTail₄_scalarTail` — the cell (s4), which meets the sinks: `sinkSwap_scalarTail dS.ev dR.ev s` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells`, whiskered. `sigmaTail₃_scalarTail`, `sigmaTail₂_scalarTail`,
  `sigmaTail₁_scalarTail` — the first three cells of `σ` do not meet the sinks: one interchange each.
* `sigmaLower_scalarTail` — the first tail's lemma, through the landed `sigmaLower_eq_tail` (the same module as the tails).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSink

/-! (s1), (s2) do not read the sink of `dR` (`rfl`); (s4) is the swap of the two sinks. -/
variable (e' : dR.dual ⊗ R ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)
theorem s1_withSink : s1 (dR.withSink e') dS = s1 dR dS := rfl
theorem s2_withSink : s2 (dR.withSink e') dS M N = s2 dR dS M N := rfl
theorem s4_eq_sinkSwap : s4 dR dS = sinkSwap dS.ev dR.ev := rfl

end WithSink

section ScalarTail

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **The carrier `c₂`**: the scalar tail of the sink `E'_R ≫ s`, taken out of the swapped necklace `Φ_{S,R}(N, M)` to its right end
(`MonoidalBicategory.sinkTailSnd` whiskered by the word before the sinks). -/
def neckTailSwap : necklaceLower dS (dR.withSink (dR.ev ≫ s)) N M ≅ necklaceLower dS dR N M ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (sinkTailSnd dS.ev dR.ev s)))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₄`. -/
def sigmaTailCarrier₄ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ ((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅
      (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (whiskerLeftIso (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (sinkTailFst dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₃`. -/
def sigmaTailCarrier₃ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ (((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≅
      (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ ((braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) (sinkTailFst dR.ev dS.ev s)))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₂`. -/
def sigmaTailCarrier₂ :
    lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≅
      (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual) (sinkTailFst dR.ev dS.ev s)))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `sigmaTail₁`. -/
def sigmaTailCarrier₁ :
    (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅
      ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual) (sinkTailFst dR.ev dS.ev s))) ≪⊗≫
    Iso.refl _

/-- (s4) at the sink with a scalar tail. -/
theorem sigmaTail₄_scalarTail :
    (sigmaTail₄ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTailSwap dR dS s M N).hom =
      (sigmaTailCarrier₄ dR dS s M N).hom ≫ (sigmaTail₄ dR dS M N).hom ▷ s := by
  have key : (s4 (dR.withSink (dR.ev ≫ s)) dS).hom ≫ (sinkTailSnd dS.ev dR.ev s).hom =
      braid (dS.dual ⊗ S) (dR.dual ⊗ R) ◁ (sinkTailFst dR.ev dS.ev s).hom ≫
        (α_ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) s).inv ≫ (s4 dR dS).hom ▷ s :=
    sinkSwap_scalarTail dS.ev dR.ev s
  unfold sigmaTail₄ neckTailSwap sigmaTailCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  calc _ = (lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ ((s4 (dR.withSink (dR.ev ≫ s)) dS).hom ≫ (sinkTailSnd dS.ev dR.ev s).hom)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShift S dS.dual R dR.dual) ◁ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ◁ (sinkTailFst dR.ev dS.ev s).hom ≫ (α_ (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) s).inv ≫ (s4 dR dS).hom ▷ s)))) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- The 3-th cell of `σ` at the sink with a scalar tail: the cell does not meet the sinks. -/
theorem sigmaTail₃_scalarTail :
    (sigmaTail₃ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTailSwap dR dS s M N).hom =
      (sigmaTailCarrier₃ dR dS s M N).hom ≫ (sigmaTail₃ dR dS M N).hom ▷ s := by
  unfold sigmaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [sigmaTail₄_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailCarrier₃ sigmaTailCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try simp only [s1_withSink, s2_withSink]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ (((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ _ ◁ ((sinkTailFst dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ (_ ◁ ((sinkTailFst dR.ev dS.ev s).hom) ≫ (cyclicShiftBraid R dR.dual S dS.dual).hom ▷ (((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ s))))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The 2-th cell of `σ` at the sink with a scalar tail: the cell does not meet the sinks. -/
theorem sigmaTail₂_scalarTail :
    (sigmaTail₂ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTailSwap dR dS s M N).hom =
      (sigmaTailCarrier₂ dR dS s M N).hom ≫ (sigmaTail₂ dR dS M N).hom ▷ s := by
  unfold sigmaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [sigmaTail₃_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailCarrier₂ sigmaTailCarrier₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try simp only [s1_withSink, s2_withSink]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ _ ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailFst dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (_ ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailFst dR.ev dS.ev s).hom)) ≫ (s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ s)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The 1-th cell of `σ` at the sink with a scalar tail: the cell does not meet the sinks. -/
theorem sigmaTail₁_scalarTail :
    (sigmaTail₁ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTailSwap dR dS s M N).hom =
      (sigmaTailCarrier₁ dR dS s M N).hom ≫ (sigmaTail₁ dR dS M N).hom ▷ s := by
  unfold sigmaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [sigmaTail₂_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailCarrier₁ sigmaTailCarrier₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try simp only [s1_withSink, s2_withSink]
  try dsimp only [withSink]
  calc _ = ((s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ _ ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailFst dR.ev dS.ev s).hom)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (_ ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((cyclicShift R dR.dual S dS.dual) ◁ ((sinkTailFst dR.ev dS.ev s).hom))) ≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ s)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **Square (B) of N3**: the swap `σ_{R,S}(M, N)` at the sink `E'_R ≫ s`, followed by the extraction `neckTailSwap` of the scalar
from the swapped necklace, is the extraction `neckTail` from the necklace followed by `σ_{R,S}(M, N) ▷ s`. -/
theorem sigmaLower_scalarTail :
    (sigmaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTailSwap dR dS s M N).hom =
      (neckTail dR dS s M N).hom ≫ (sigmaLower dR dS M N).hom ▷ s := by
  rw [sigmaLower_eq_tail, sigmaLower_eq_tail]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, Category.id_comp, comp_whiskerRight]
  rw [sigmaTail₁_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold sigmaTailCarrier₁ neckTail
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.assoc, Category.comp_id]
  bicategory

end ScalarTail

end Cattrace.ShadowEvents
