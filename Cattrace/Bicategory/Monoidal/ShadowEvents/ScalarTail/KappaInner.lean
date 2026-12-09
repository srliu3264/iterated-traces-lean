import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
# The opening `κ_{R,S}(M, N)` of the raw rearrangement at its INNER sink with a scalar tail

For events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I` and
`dSs := dS.withSink (dS.ev ≫ s)` — the sink inside the zigzag box `dS.T` of the shadow word of `M ≫ dS.T ≫ N` at `dR` — this module
proves, from four hypotheses,

`(kappaLower dR dSs M N).hom ≫ (neckTailSwap dS dR s N M).hom = (sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫ (kappaLower dR dS M N).hom ▷ s`

(`kappaLower_innerScalarTail_of`): the opening `κ_{R,S}(M, N)` at the inner sink `dS.ev ≫ s`, followed by the extraction of `s` from
the necklace (`neckTailSwap` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma`), is the extraction `sc` of the scalar from the
zigzag box of the source word (`Cattrace.Bicategory.Monoidal.ScalarBox`) followed by `κ_{R,S}(M, N)`, whiskered by `s`. Typed
over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ShadowEvents` (typed and proved by SHEAF G4 hand N3,
2026-12-02; the text is generated, by the script `lean/.sandbox/G4/scalar_tail_N3/gen/gen_inner.py`).

With the two data exchanged this is the square that the docstrings of this family of modules call (C), the third of the three
squares — (A) for `κ` at its outer sink, (B) for the swap `σ`, (C) for `κ` at its inner sink — whose pasting is the scalar-tail
square of the raw rearrangement, called N3 there (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage`).

THE FOUR HYPOTHESES are named propositions; this module proves none of them: `hAssoc : ScalarOutAssocSquare …` (the cell (k16)),
`hBraid : ScalarOutBraidSquare …` (the cell (k14)), `hBox : ScalarOutBoxSquare …` (the cell (k9)) — the three propositions of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells` at the events — and `hHead : ScalarOutHeadSquare dR dS s M N`, defined here:
the cell (k1) (six tensorators) at the sink `dS.ev ≫ s`, followed by the carrier of the scalar at the second source word, is `sc`
followed by (k1) at `dS.ev`, whiskered by `s`.

The content:
* eleven equalities by `rfl`: the cells `k3`, `k6`, `k8`, `k11`, `k12` do not read the sink of `dS` (`k3_withSinkSnd`, …), and
  `k9`, `k10`, `k14`, `k16` are the generic cells `k9Gen`, `k10Gen`, `braidPassCell`, `k16Gen` at the events (`k9_eq_k9Gen`,
  `k10_eq_k10Gen`, `k10_withSinkSnd`, `k14_withSinkSnd`, `k16_eq_k16Gen`, `k16_withSinkSnd`); the tails also use the landed
  `k14_eq_braidPassCell` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells`);
* `innerCarrier₂₀`, …, `innerCarrier₂` — the carrier of the scalar at the source word of the j-th of the landed tails `kappaTail₁`, …, `kappaTail₂₀` (the composite of the cells
  (kj), …, (k20) of `κ`; `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`): the local carrier of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells` for that word, whiskered by the word before it;
* one lemma per tail, `kappaTail₂₀_innerScalarTail`, …, `kappaTail₁_innerScalarTail`. Nine cells meet the scalar: (k20), (k19),
  (k18), (k17), (k10) by the proved local squares `unitorsAgreeInv_sinkTailSnd`, `unitBlockMerge_sinkTailSndRunit`,
  `runitNat_inv_sinkTailSndSplit`, `rightTwoUnitor_inv_scalarOutRunit`, `k10Gen_scalarOutBraid` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells`; (k16), (k14), (k9), (k1) by the hypotheses `hAssoc`, `hBraid`, `hBox`,
  `hHead`. The eleven other cells do not meet the scalar: one interchange each;
* `kappaLower_innerScalarTail_of` — the first tail's lemma, through the landed `kappaLower_hom_tail` (the same module as
  the tails).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

section WithSinkSnd

/-! The cells of `κ` in the letters of the generic cells (`rfl`). -/
variable (e'' : dS.dual ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)
theorem k3_withSinkSnd : k3 dR (dS.withSink e'') M = k3 dR dS M := rfl
theorem k6_withSinkSnd : k6 dR (dS.withSink e'') = k6 dR dS := rfl
theorem k8_withSinkSnd : k8 dR (dS.withSink e'') M = k8 dR dS M := rfl
theorem k11_withSinkSnd : k11 dR (dS.withSink e'') N = k11 dR dS N := rfl
theorem k12_withSinkSnd : k12 dR (dS.withSink e'') N = k12 dR dS N := rfl
theorem k9_eq_k9Gen : k9 dR N = k9Gen N dR.dual := rfl
theorem k10_eq_k10Gen : k10 dR dS N = k10Gen dS.ev N dR.dual := rfl
theorem k10_withSinkSnd : k10 dR (dS.withSink e'') N = k10Gen e'' N dR.dual := rfl
theorem k14_withSinkSnd :
    k14 dR (dS.withSink e'') = braidPassCell (assoc R dS.dual S) (𝟙 R ⊗ₘ e'') (runit R) dR.dual := rfl
theorem k16_eq_k16Gen (dR : ShadowEvents R) (dS : ShadowEvents S) : k16 dR dS = k16Gen dR.dual R dS.ev := rfl
theorem k16_withSinkSnd : k16 dR (dS.withSink e'') = k16Gen dR.dual R e'' := rfl

end WithSinkSnd

section InnerScalarTail

variable (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The carrier at the source word of `kappaTail₂₀`, the inner sink with a scalar tail. -/
def innerCarrier₂₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ (dS.ev ≫ s)) ≫ runit (unitObj B)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (sinkTailSndRunit dR.ev dS.ev s)))))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₉`, the inner sink with a scalar tail. -/
def innerCarrier₁₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (dS.ev ≫ s)) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (sinkTailSndSplit dR.ev dS.ev s)))))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₈`, the inner sink with a scalar tail. -/
def innerCarrier₁₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (dS.ev ≫ s)) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (scalarOutRunit dR.ev dS.ev s)))))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₇`, the inner sink with a scalar tail. -/
def innerCarrier₁₇ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (dS.ev ≫ s)) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev)) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (scalarOutTwoUnitor dR.dual R dR.ev dS.ev s)))))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₆`, the inner sink with a scalar tail. -/
def innerCarrier₁₆ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (dS.ev ≫ s)))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (assoc dR.dual R (dS.dual ⊗ S)) (scalarOutTensorLeft dR.dual R dR.ev dS.ev s))))))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₅`, the inner sink with a scalar tail. -/
def innerCarrier₁₅ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (dS.ev ≫ s))) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc R dS.dual S) (scalarOutTensorLeft dR.dual R dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₄`, the inner sink with a scalar tail. -/
def innerCarrier₁₄ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBraid dR.dual R dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₃`, the inner sink with a scalar tail. -/
def innerCarrier₁₃ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBraid dR.dual R dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₂`, the inner sink with a scalar tail. -/
def innerCarrier₁₂ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBraid dR.dual R dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₁`, the inner sink with a scalar tail. -/
def innerCarrier₁₁ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (scalarOutBraid dR.dual R dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₁₀`, the inner sink with a scalar tail. -/
def innerCarrier₁₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutInterchange dR.dual N dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₉`, the inner sink with a scalar tail. -/
def innerCarrier₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₈`, the inner sink with a scalar tail. -/
def innerCarrier₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (assocInv (S ⊗ dS.dual) R dR.dual) (whiskerLeftIso ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₇`, the inner sink with a scalar tail. -/
def innerCarrier₇ :
    lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerLeftIso (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) R dR.dual) (whiskerLeftIso ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₆`, the inner sink with a scalar tail. -/
def innerCarrier₆ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerLeftIso (assocInv (unitObj B) R dR.dual) (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₅`, the inner sink with a scalar tail. -/
def innerCarrier₅ :
    (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (dR.coev) (whiskerLeftIso (lunitInv (R ⊗ dR.dual)) (whiskerLeftIso (assocInv (unitObj B) R dR.dual) (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s)))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₄`, the inner sink with a scalar tail. -/
def innerCarrier₄ :
    dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (dR.coev) (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₃`, the inner sink with a scalar tail. -/
def innerCarrier₃ :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (dR.coev) (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- The carrier at the source word of `kappaTail₂`, the inner sink with a scalar tail. -/
def innerCarrier₂ :
    dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (dR.coev) (whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (lunitInv S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (scalarOutBox dR.dual N dR.ev dS.ev s))))) ≪⊗≫
    Iso.refl _

/-- **(k1), the head square** (a proposition; no proof in this module): the six tensorators `(k1)` at the sink `E'_S ≫ s`, followed by the carrier
of the scalar at the second source word, are the extraction `Cattrace.ScalarBox.sc`, followed by `(k1)` at `E'_S`, whiskered by `s`. -/
def ScalarOutHeadSquare : Prop :=
  dR.coev ◁ (k1 dR (dS.withSink (dS.ev ≫ s)) M N).hom ▷ (braid R dR.dual ≫ dR.ev) ⊗≫ (innerCarrier₂ dR dS s M N).hom =
    (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫
      (dR.coev ◁ (k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev)) ▷ s ⊗≫ 𝟙 _

/-- `(k20)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₂₀_innerScalarTail :
    (kappaTail₂₀ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₂₀ dR dS s M N).hom ≫ (kappaTail₂₀ dR dS M N).hom ▷ s := by
  have key := unitorsAgreeInv_sinkTailSnd dR.ev dS.ev s
  unfold kappaTail₂₀ neckTailSwap innerCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((dR.ev ⊗ₘ (dS.ev ≫ s)) ◁ unitorsAgreeIso.inv ≫ (sinkTailSnd dR.ev dS.ev s).hom))))))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((sinkTailSndRunit dR.ev dS.ev s).hom ≫ ((dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv) ▷ s))))))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k19)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₁₉_innerScalarTail :
    (kappaTail₁₉ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₉ dR dS s M N).hom ≫ (kappaTail₁₉ dR dS M N).hom ▷ s := by
  have key := unitBlockMerge_sinkTailSndRunit dR.ev dS.ev s
  unfold kappaTail₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₂₀_innerScalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₉ innerCarrier₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((unitBlockMerge dR.ev (dS.ev ≫ s)).hom ▷ runit (unitObj B) ≫ (sinkTailSndRunit dR.ev dS.ev s).hom))))))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((sinkTailSndSplit dR.ev dS.ev s).hom ≫ ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B)) ▷ s))))))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k18)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₁₈_innerScalarTail :
    (kappaTail₁₈ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₈ dR dS s M N).hom ≫ (kappaTail₁₈ dR dS M N).hom ▷ s := by
  have key := runitNat_inv_sinkTailSndSplit dR.ev dS.ev s
  unfold kappaTail₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₉_innerScalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₈ innerCarrier₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (dS.ev ≫ s)) ◁ (runitNat dR.ev).inv ≫ (α_ (𝟙 (dR.dual ⊗ R) ⊗ₘ (dS.ev ≫ s)) (dR.ev ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ≫ (sinkTailSndSplit dR.ev dS.ev s).hom))))))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((scalarOutRunit dR.ev dS.ev s).hom ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (runitNat dR.ev).inv ≫ (α_ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (dR.ev ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv) ▷ s))))))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k17)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₁₇_innerScalarTail :
    (kappaTail₁₇ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₇ dR dS s M N).hom ≫ (kappaTail₁₇ dR dS M N).hom ▷ s := by
  have key := rightTwoUnitor_inv_scalarOutRunit dR.dual R dR.ev dS.ev s
  unfold kappaTail₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₈_innerScalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₇ innerCarrier₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (dS.ev ≫ s)) ◁ (rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (scalarOutRunit dR.ev dS.ev s).hom))))))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((scalarOutTwoUnitor dR.dual R dR.ev dS.ev s).hom ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (rightTwoUnitor dR.dual R).inv ▷ dR.ev) ▷ s))))))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k16)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₁₆_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s) :
    (kappaTail₁₆ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₆ dR dS s M N).hom ≫ (kappaTail₁₆ dR dS M N).hom ▷ s := by
  have key := hAssoc
  unfold ScalarOutAssocSquare at key
  unfold kappaTail₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₇_innerScalarTail dR dS s M N]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₆ innerCarrier₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ ((k16Gen dR.dual R (dS.ev ≫ s)).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫ (scalarOutTwoUnitor dR.dual R dR.ev dS.ev s).hom))))))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((assocInv dR.dual (R ⊗ dS.dual) S) ◁ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ ((assoc (dR.dual ⊗ R) dS.dual S) ◁ (𝟙 _ ⊗≫ assoc dR.dual R (dS.dual ⊗ S) ◁ (scalarOutTensorLeft dR.dual R dR.ev dS.ev s).hom ⊗≫ ((k16Gen dR.dual R dS.ev).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ▷ s ⊗≫ 𝟙 _))))))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k15)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₁₅_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s) :
    (kappaTail₁₅ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₅ dR dS s M N).hom ≫ (kappaTail₁₅ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₆_innerScalarTail dR dS s M N hAssoc]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₅ innerCarrier₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (dS.ev ≫ s))) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ≫ _ ◁ ((scalarOutTensorLeft dR.dual R dR.ev dS.ev s).hom))))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ (_ ◁ ((scalarOutTensorLeft dR.dual R dR.ev dS.ev s).hom) ≫ (pentagonInvPair dR.dual R dS.dual S).hom ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ≫ s))))))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k14)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₁₄_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s) :
    (kappaTail₁₄ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₄ dR dS s M N).hom ≫ (kappaTail₁₄ dR dS M N).hom ▷ s := by
  have key := hBraid
  unfold ScalarOutBraidSquare at key
  unfold kappaTail₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₅_innerScalarTail dR dS s M N hAssoc]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₄ innerCarrier₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((braidPassCell (assoc R dS.dual S) (𝟙 R ⊗ₘ (dS.ev ≫ s)) (runit R) dR.dual).hom ▷ dR.ev ⊗≫ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ assoc R dS.dual S)) ◁ (scalarOutTensorLeft dR.dual R dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ (𝟙 _ ⊗≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (scalarOutBraid dR.dual R dR.ev dS.ev s).hom ⊗≫ ((braidPassCell (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ dR.ev) ▷ s ⊗≫ 𝟙 _))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k13)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₁₃_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s) :
    (kappaTail₁₃ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₃ dR dS s M N).hom ≫ (kappaTail₁₃ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₄_innerScalarTail dR dS s M N hAssoc hBraid]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₃ innerCarrier₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBraid dR.dual R dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (_ ◁ ((assocInv (R ⊗ dS.dual) S dR.dual) ◁ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBraid dR.dual R dR.ev dS.ev s).hom))) ≫ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k12)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₁₂_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s) :
    (kappaTail₁₂ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₂ dR dS s M N).hom ≫ (kappaTail₁₂ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₃_innerScalarTail dR dS s M N hAssoc hBraid]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₂ innerCarrier₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBraid dR.dual R dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (_ ◁ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBraid dR.dual R dR.ev dS.ev s).hom)) ≫ (k12 dR dS N).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s))))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k11)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₁₁_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s) :
    (kappaTail₁₁ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₁ dR dS s M N).hom ≫ (kappaTail₁₁ dR dS M N).hom ▷ s := by
  unfold kappaTail₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₂_innerScalarTail dR dS s M N hAssoc hBraid]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₁ innerCarrier₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((k11 dR dS N).hom ▷ (((𝟙 R ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((scalarOutBraid dR.dual R dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (_ ◁ ((scalarOutBraid dR.dual R dR.ev dS.ev s).hom) ≫ (k11 dR dS N).hom ▷ ((((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s)))))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k10)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₁₀_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s) :
    (kappaTail₁₀ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₁₀ dR dS s M N).hom ≫ (kappaTail₁₀ dR dS M N).hom ▷ s := by
  have key := k10Gen_scalarOutBraid dR.dual N dR.ev dS.ev s
  unfold kappaTail₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₁_innerScalarTail dR dS s M N hAssoc hBraid]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₁₀ innerCarrier₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10Gen (dS.ev ≫ s) N dR.dual).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ◁ (scalarOutBraid dR.dual R dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 _ ⊗≫ (scalarOutInterchange dR.dual N dR.ev dS.ev s).hom ⊗≫ ((k10Gen dS.ev N dR.dual).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ▷ s ⊗≫ 𝟙 _)))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k9)` at the inner sink with a scalar tail: the cell meets the scalar. -/
theorem kappaTail₉_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₉ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₉ dR dS s M N).hom ≫ (kappaTail₉ dR dS M N).hom ▷ s := by
  have key := hBox
  unfold ScalarOutBoxSquare at key
  unfold kappaTail₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₁₀_innerScalarTail dR dS s M N hAssoc hBraid]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₉ innerCarrier₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ◁ (k9Gen N dR.dual).hom ▷ (braid R dR.dual ≫ dR.ev) ⊗≫ (scalarOutInterchange dR.dual N dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 (_) := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 _ ⊗≫ (scalarOutBox dR.dual N dR.ev dS.ev s).hom ⊗≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (k9Gen N dR.dual).hom ▷ (braid R dR.dual ≫ dR.ev)) ▷ s ⊗≫ 𝟙 _)))))) ⊗≫ 𝟙 (_) := by
        rw [key]
    _ = _ := by
        bicategory

/-- `(k8)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₈_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₈ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₈ dR dS s M N).hom ≫ (kappaTail₈ dR dS M N).hom ▷ s := by
  unfold kappaTail₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₉_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₈ innerCarrier₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((k8 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (_ ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)) ≫ (k8 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k7)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₇_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₇ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₇ dR dS s M N).hom ≫ (kappaTail₇ dR dS M N).hom ▷ s := by
  unfold kappaTail₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₈_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₇ innerCarrier₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((assocInv (S ⊗ dS.dual) R dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ (_ ◁ ((assocInv (S ⊗ dS.dual) R dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)))) ≫ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k6)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₆_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₆ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₆ dR dS s M N).hom ≫ (kappaTail₆ dR dS M N).hom ▷ s := by
  unfold kappaTail₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₇_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₆ innerCarrier₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ (_ ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom))) ≫ (k6 dR dS).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k5)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₅_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₅ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₅ dR dS s M N).hom ≫ (kappaTail₅ dR dS M N).hom ▷ s := by
  unfold kappaTail₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₆_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₅ innerCarrier₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((assocInv (unitObj B) R dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (_ ◁ ((assocInv (unitObj B) R dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom))))) ≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k4)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₄_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₄ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₄ dR dS s M N).hom ≫ (kappaTail₄ dR dS M N).hom ▷ s := by
  unfold kappaTail₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₅_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₄ innerCarrier₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (dR.coev ◁ (_ ◁ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)))) ≫ (lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k3)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₃_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₃ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₃ dR dS s M N).hom ≫ (kappaTail₃ dR dS M N).hom ▷ s := by
  unfold kappaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₄_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₃ innerCarrier₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (_ ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom)) ≫ (k3 dR dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k2)` at the inner sink with a scalar tail: the cell does not meet the scalar. -/
theorem kappaTail₂_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s) :
    (kappaTail₂ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (innerCarrier₂ dR dS s M N).hom ≫ (kappaTail₂ dR dS M N).hom ▷ s := by
  unfold kappaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₃_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  unfold innerCarrier₂ innerCarrier₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  try simp only [k3_withSinkSnd, k6_withSinkSnd, k8_withSinkSnd, k11_withSinkSnd, k12_withSinkSnd, k10_withSinkSnd,
    k14_withSinkSnd, k16_withSinkSnd, k9_eq_k9Gen, k10_eq_k10Gen, k14_eq_braidPassCell, k16_eq_k16Gen, k18, Iso.symm_hom]
  try dsimp only [withSink]
  calc _ = (dR.coev ◁ ((k2 dR M).hom ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ _ ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (dR.coev ◁ (_ ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((scalarOutBox dR.dual N dR.ev dS.ev s).hom))) ≫ (k2 dR M).hom ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ s))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `(k1)` at the inner sink with a scalar tail: the head square. -/
theorem kappaTail₁_innerScalarTail
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s)
    (hHead : ScalarOutHeadSquare dR dS s M N) :
    (kappaTail₁ dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫ (kappaTail₁ dR dS M N).hom ▷ s := by
  have key := hHead
  unfold ScalarOutHeadSquare at key
  unfold kappaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, Category.id_comp, comp_whiskerRight]
  rw [kappaTail₂_innerScalarTail dR dS s M N hAssoc hBraid hBox]
  simp only [← Category.assoc]
  congr 1
  calc _ = (dR.coev ◁ (k1 dR (dS.withSink (dS.ev ≫ s)) M N).hom ▷ (braid R dR.dual ≫ dR.ev) ⊗≫ (innerCarrier₂ dR dS s M N).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = ((Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫ (dR.coev ◁ (k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev)) ▷ s ⊗≫ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- **`κ_{R,S}(M, N)` at its inner sink `E'_S ≫ s`**, from its four local squares as hypotheses: followed by the extraction of the
scalar from the necklace it is the extraction `Cattrace.ScalarBox.sc` followed by `κ_{R,S}(M, N) ▷ s`. -/
theorem kappaLower_innerScalarTail_of
    (hAssoc : ScalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (hBraid : ScalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s)
    (hBox : ScalarOutBoxSquare dR.dual N dR.ev dS.ev s)
    (hHead : ScalarOutHeadSquare dR dS s M N) :
    (kappaLower dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫ (kappaLower dR dS M N).hom ▷ s := by
  rw [kappaLower_hom_tail, kappaLower_hom_tail]
  exact kappaTail₁_innerScalarTail dR dS s M N hAssoc hBraid hBox hHead

end InnerScalarTail

end Cattrace.ShadowEvents
