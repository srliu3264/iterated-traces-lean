import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# The opening `κ_{R,S}(M, N)` of the raw rearrangement at its OUTER sink with a scalar tail

For events `dR : ShadowEvents R`, `dS : ShadowEvents S` (a 0-cell `dual`, a source `coev`, a sink `ev`; no duality 2-cell), 1-cells
`M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I` and `dRs := dR.withSink (dR.ev ≫ s)`, this module proves

`(kappaLower dRs dS M N).hom ≫ (neckTail dR dS s M N).hom = (re-bracketing).hom ≫ (kappaLower dR dS M N).hom ▷ s`

(`kappaLower_scalarTail`): the opening `κ_{R,S}(M, N) = kappaLower dR dS M N` (from the shadow word of `M ≫ dS.T ≫ N` at `dR` to the
necklace `necklaceLower dR dS M N`; `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at the sink `dR.ev ≫ s`,
followed by the extraction of `s` from the necklace, is the re-bracketing of the source word (a coherence isomorphism) followed by
`κ_{R,S}(M, N)`, whiskered by `s`. Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ShadowEvents` (typed
and proved by SHEAF G4 hand N3, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G4/scalar_tail_N3/gen/gen_outer.py`).

This is the square that the docstrings of this family of modules call (A): the first of the three squares — (A) for `κ` at its outer
sink, (B) for the swap `σ`, (C) for `κ` at its inner sink — whose pasting is the scalar-tail square of the raw rearrangement
`κ_{R,S}(M, N) ; σ_{R,S}(M, N) ; κ_{S,R}(N, M)⁻¹`, called N3 there (it is stated in a later module of this family).

* `neckTail dR dS s M N : necklaceLower dRs dS M N ≅ necklaceLower dR dS M N ≫ s` — the carrier of the scalar at the necklace (called
  `c₁` in its docstring): `sinkTailFst dR.ev dS.ev s` of `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`, whiskered by the word
  before the two sinks.
* `k1_withSink`, …, `k16_withSink` — twelve equalities by `rfl`: the cells `k1`, `k2`, `k3`, `k5`, `k6`, `k8`–`k12`, `k14`, `k16` of
  `κ` do not change when the sink of `dR` is replaced.
* One lemma per tail of `κ`, `kappaTail₂₀_scalarTail`, …, `kappaTail₁_scalarTail`: the j-th of the landed tails `kappaTail₁`, …, `kappaTail₂₀` is the composite of the cells
  (kj), …, (k20) of `κ` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`), and the lemma is the square
  above for that composite, with the carrier at its source word in the place of the re-bracketing (`kappaTailCarrier₂₀`,
  `kappaTailCarrier₁₉` for the last two tails; a re-bracketing for the others). The three cells that meet the sink use the local
  squares of `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`: (k20), `υ_I⁻¹`, by `unitorsAgreeInv_sinkTailFst`; (k19), the unit-block
  merge, by `unitBlockMerge_sinkTailFstRunit`; (k18), the pseudonaturality cell of `R` at the sink, by
  `runitNat_inv_sinkTailFstSplit`. In the tails 17, …, 1 the sink right-whiskers the cell: each lemma unfolds its tail, uses the
  lemma of the next tail and the `rfl` equalities, and closes by coherence (`bicategory`).
* `kappaLower_scalarTail` — the first tail's lemma, through the landed `kappaLower_hom_tail` (the same module as the tails).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSink

/-! The cells of `κ` other than `(k18)` do not read the sink of the outer datum (`rfl`). -/
variable (e' : dR.dual ⊗ R ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)
theorem k1_withSink : k1 (dR.withSink e') dS M N = k1 dR dS M N := rfl
theorem k2_withSink : k2 (dR.withSink e') M = k2 dR M := rfl
theorem k3_withSink : k3 (dR.withSink e') dS M = k3 dR dS M := rfl
theorem k5_withSink : k5 (dR.withSink e') = k5 dR := rfl
theorem k6_withSink : k6 (dR.withSink e') dS = k6 dR dS := rfl
theorem k8_withSink : k8 (dR.withSink e') dS M = k8 dR dS M := rfl
theorem k9_withSink : k9 (dR.withSink e') N = k9 dR N := rfl
theorem k10_withSink : k10 (dR.withSink e') dS N = k10 dR dS N := rfl
theorem k11_withSink : k11 (dR.withSink e') dS N = k11 dR dS N := rfl
theorem k12_withSink : k12 (dR.withSink e') dS N = k12 dR dS N := rfl
theorem k14_withSink : k14 (dR.withSink e') dS = k14 dR dS := rfl
theorem k16_withSink : k16 (dR.withSink e') dS = k16 dR dS := rfl

end WithSink

section ScalarTail

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **The carrier `c₁`**: the scalar tail of the sink `E'_R ≫ s`, taken out of the necklace `Φ_{R,S}(M, N)` to its right end
(`MonoidalBicategory.sinkTailFst` whiskered by the word before the sinks). -/
def neckTail : necklaceLower (dR.withSink (dR.ev ≫ s)) dS M N ≅ necklaceLower dR dS M N ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (cyclicShift R dR.dual S dS.dual) (sinkTailFst dR.ev dS.ev s)))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₂₀` (before `υ_I⁻¹`). -/
def kappaTailCarrier₂₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((dR.ev ≫ s) ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (sinkTailFstRunit dR.ev dS.ev s)))))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₉` (before the unit-block merge). -/
def kappaTailCarrier₁₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((dR.ev ≫ s) ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))) ≫ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (sinkTailFstSplit dR.ev dS.ev s)))))))) ≪⊗≫
    Iso.refl _

/-- `(k20)` at the sink with a scalar tail. -/
theorem kappaTail₂₀_scalarTail :
    (kappaTail₂₀ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (kappaTailCarrier₂₀ dR dS s M N).hom ≫ (kappaTail₂₀ dR dS M N).hom ▷ s := by
  have key := unitorsAgreeInv_sinkTailFst dR.ev dS.ev s
  unfold kappaTail₂₀ neckTail kappaTailCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try dsimp only [withSink]
  calc _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dR.dual ⊗ R) dS.dual S ◁ (((dR.ev ≫ s) ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv ≫ (sinkTailFst dR.ev dS.ev s).hom)))))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dR.dual ⊗ R) dS.dual S ◁ ((sinkTailFstRunit dR.ev dS.ev s).hom ≫ ((dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv) ▷ s)))))))) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- `(k19)` at the sink with a scalar tail. -/
theorem kappaTail₁₉_scalarTail :
    (kappaTail₁₉ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (kappaTailCarrier₁₉ dR dS s M N).hom ≫ (kappaTail₁₉ dR dS M N).hom ▷ s := by
  have key := unitBlockMerge_sinkTailFstRunit dR.ev dS.ev s
  unfold kappaTail₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₂₀_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold kappaTailCarrier₁₉ kappaTailCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try dsimp only [withSink]
  calc _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dR.dual ⊗ R) dS.dual S ◁ ((unitBlockMerge (dR.ev ≫ s) dS.ev).hom ▷ runit (unitObj B) ≫ (sinkTailFstRunit dR.ev dS.ev s).hom)))))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dR.dual ⊗ R) dS.dual S ◁ ((sinkTailFstSplit dR.ev dS.ev s).hom ≫ ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B)) ▷ s)))))))) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- `(k18)` at the sink with a scalar tail. -/
theorem kappaTail₁₈_scalarTail :
    (kappaTail₁₈ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ (dR.ev ≫ s)))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)) ≫ s)).hom ≫ (kappaTail₁₈ dR dS M N).hom ▷ s := by
  have key := runitNat_inv_sinkTailFstSplit dR.ev dS.ev s
  unfold kappaTail₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₉_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold kappaTailCarrier₁₉
  simp only [k18, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  try dsimp only [withSink]
  calc _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dR.dual ⊗ R) dS.dual S ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (runitNat (dR.ev ≫ s)).inv ≫ (α_ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ((dR.ev ≫ s) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ≫ (sinkTailFstSplit dR.ev dS.ev s).hom)))))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dR.dual ⊗ R) dS.dual S ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (α_ (runit (dR.dual ⊗ R)) dR.ev s).inv ≫ (α_ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (runit (dR.dual ⊗ R) ≫ dR.ev) s).inv ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (runitNat dR.ev).inv) ▷ s ≫ (α_ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (dR.ev ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ▷ s)))))))) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- `(k17)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₇_scalarTail :
    (kappaTail₁₇ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ (dR.ev ≫ s)))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev)) ≫ s)).hom ≫ (kappaTail₁₇ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₈_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k16)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₆_scalarTail :
    (kappaTail₁₆ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ (dR.ev ≫ s))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≫ s)).hom ≫ (kappaTail₁₆ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₇_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k15)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₅_scalarTail :
    (kappaTail₁₅ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ (dR.ev ≫ s))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≫ s)).hom ≫ (kappaTail₁₅ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₆_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k14)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₄_scalarTail :
    (kappaTail₁₄ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ (dR.ev ≫ s)))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) ≫ s)).hom ≫ (kappaTail₁₄ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₅_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k13)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₃_scalarTail :
    (kappaTail₁₃ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₁₃ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₄_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k12)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₂_scalarTail :
    (kappaTail₁₂ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₁₂ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₃_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k11)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₁_scalarTail :
    (kappaTail₁₁ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₁₁ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₂_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k10)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁₀_scalarTail :
    (kappaTail₁₀ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₁₀ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₁_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k9)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₉_scalarTail :
    (kappaTail₉ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫ (kappaTail₉ dR dS M N).hom ▷ s := by
  unfold kappaTail₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₁₀_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k8)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₈_scalarTail :
    (kappaTail₈ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₈ dR dS M N).hom ▷ s := by
  unfold kappaTail₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₉_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k7)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₇_scalarTail :
    (kappaTail₇ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₇ dR dS M N).hom ▷ s := by
  unfold kappaTail₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₈_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k6)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₆_scalarTail :
    (kappaTail₆ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₆ dR dS M N).hom ▷ s := by
  unfold kappaTail₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₇_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k5)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₅_scalarTail :
    (kappaTail₅ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        (((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫ (kappaTail₅ dR dS M N).hom ▷ s := by
  unfold kappaTail₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₆_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k4)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₄_scalarTail :
    (kappaTail₄ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₄ dR dS M N).hom ▷ s := by
  unfold kappaTail₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₅_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k3)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₃_scalarTail :
    (kappaTail₃ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₃ dR dS M N).hom ▷ s := by
  unfold kappaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₄_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k2)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₂_scalarTail :
    (kappaTail₂ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s)))))
        ((dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s)).hom ≫ (kappaTail₂ dR dS M N).hom ▷ s := by
  unfold kappaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₃_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- `(k1)` at the sink with a scalar tail: the sink right-whiskers the cell. -/
theorem kappaTail₁_scalarTail :
    (kappaTail₁ (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫ (kappaTail₁ dR dS M N).hom ▷ s := by
  unfold kappaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, comp_whiskerRight]
  rw [kappaTail₂_scalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  try simp only [k1_withSink, k2_withSink, k3_withSink, k5_withSink, k6_withSink, k8_withSink, k9_withSink, k10_withSink, k11_withSink, k12_withSink, k14_withSink, k16_withSink]
  try dsimp only [withSink]
  bicategory

/-- **Square (A) of N3**: `κ_{R,S}(M, N)` at the outer sink `E'_R ≫ s`, followed by the extraction `neckTail` of the scalar from the
necklace, is the re-bracketing `sh_{(C'_R, E'_R ≫ s)}(X) ≅ sh_R(X) ≫ s` followed by `κ_{R,S}(M, N) ▷ s`. -/
theorem kappaLower_scalarTail :
    (kappaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (neckTail dR dS s M N).hom =
      (bicategoricalIso (dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫ (kappaLower dR dS M N).hom ▷ s := by
  rw [kappaLower_hom_tail, kappaLower_hom_tail]
  exact kappaTail₁_scalarTail dR dS s M N

end ScalarTail

end Cattrace.ShadowEvents
