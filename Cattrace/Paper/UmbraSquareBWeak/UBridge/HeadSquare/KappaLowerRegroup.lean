import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.KappaLowerRegroupAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The regrouping of the lower opening into box cells and source cells: proved

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02):

`ShadowEvents.kappaLowerRegroup dR dS M N : KappaLowerRegroup dR dS M N`,

for ARBITRARY lower events `dR`, `dS` and boxes `M : R ⟶ S`, `N : S ⟶ R`. The proposition — marked (R0) in the declaration docstring —
is stated in `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`; at the braided events it is one of the seven block squares of
the head square. It says: the lower opening `kappaLower dR dS M N` followed by its last tail `kappaTail₁₄ dR dS M N` inverted — the
cells k1, …, k13 of the opening, in its order — is the pasting of the box cells `headBoxChain dR dS M N` (k1, k9, k10, k11),
whiskered by the source `dR.coev` and the word `b_{R,R'} ⊙ dR.ev`, and the source cells `headSourceChain dR dS M N` (k2, …, k8, k12,
k13), whiskered by `headLowerSink dR dS ⊙ b_{R,R'} ⊙ dR.ev`.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorem binds it. The events are raw lower events
`ShadowEvents`: no relation between source and sink is used.

**Proof.** `kappaLower_eq_tail` and the tails `kappaTail₁`, …, `kappaTail₁₃`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`) unfold the opening into its thirteen whiskered cells:
`k1`, `k2`, `k3`, `k5`, `k6`, `k8`, `k9`, `k10`, `k11`, `k12` of `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`
and `lunitInvTensor` (k4), `unitBlockMerge` (k7, k13) of `Cattrace.Bicategory.Monoidal.ShadowRearrangement`. The block k9, k10, k11
acts on the sink half of the box
and the block k2, …, k8 on its source half and the source: one interchange, the abstract pasting
`Cattrace.KappaHeadRegroupAbstract.lowerRegroup_abs`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.KappaLowerRegroupAbstract`); the rest is the tactic `bicategory`.

**Source.** No document states it; the regrouping is a block of the cut of the head square made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (M : R ⟶ S) (N : S ⟶ R)

/-- **(R0), the regrouping of the lower opening** (PROVED). Arbitrary lower events; interchange and coherence only. -/
theorem kappaLowerRegroup : KappaLowerRegroup dR dS M N := by
  unfold KappaLowerRegroup
  have key := Cattrace.KappaHeadRegroupAbstract.lowerRegroup_abs (c := dR.coev) (be := braid R dR.dual ≫ dR.ev)
    (k1 dR dS M N).hom (k2 dR M).hom (k3 dR dS M).hom (lunitInvTensor R dR.dual).hom (k5 dR).hom (k6 dR dS).hom
    (unitBlockMerge dS.coev dR.coev).hom (k8 dR dS M).hom (k9 dR N).hom (k10 dR dS N).hom (k11 dR dS N).hom
    (k12 dR dS N).hom (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom
  have key' := congrArg
    (fun t : dR.coev ≫ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev ⟶
        lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =>
      t ⊗≫ (kappaTail₁₄ dR dS M N).hom) key
  beta_reduce at key'
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.comp_inv_eq]
  rw [kappaLower_eq_tail]
  unfold kappaTail₁ kappaTail₂ kappaTail₃ kappaTail₄ kappaTail₅ kappaTail₆ kappaTail₇ kappaTail₈ kappaTail₉ kappaTail₁₀
    kappaTail₁₁ kappaTail₁₂ kappaTail₁₃ headBoxChain headSourceChain
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eqToIso_refl]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEvents

end Cattrace
