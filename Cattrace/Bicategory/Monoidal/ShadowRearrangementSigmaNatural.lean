import Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural

/-!
# Naturality of `σ` (lower side): the braiding of the necklace

DAG node `lem_shadow_rearrangement_sigma_natural_lower` (step 2 of `lem_shadow_rearrangement_natural_lower`).
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*: not stated; implicit in the "natural
isomorphism `θ`" of Definition 2.12 applied to the arrow `γ` of Figure 6.13 (PDF p. 21), whose regions "commute by
the naturality of the monoidal symmetry map and the unit maps" (line 1111).

Setting as in `Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural`: `B` a symmetric monoidal bicategory,
lower data `dR`, `dS`, the necklaces `Φ_{R,S}(M, N) = necklaceLower dR dS M N` and `Φ_{S,R}(N, M)`, the 2-cell
`Φ(α, β) = necklaceMap dR dS α β` of `α : M ⇒ M'`, `β : N ⇒ N'` on the factor `(N ⊗ 1') ⊗ (M ⊗ 1)`, and
`σ_{R,S}(M, N) = sigmaLower dR dS M N : Φ_{R,S}(M, N) ≅ Φ_{S,R}(N, M)`, the composite
`refl ≪⊗≫ s1 ≪⊗≫ s2 ≪⊗≫ cyclicShiftBraid ≪⊗≫ s4 ≪⊗≫ refl`.

## Statement

`sigmaLower_natural`: `Φ(α, β) ; σ_{R,S}(M', N') = σ_{R,S}(M, N) ; Φ'(β, α)`, with `Φ'(β, α) = necklaceMap dS dR β α`
the same 2-cell on `Φ_{S,R}`, where `α`, `β` act as `(α ⊗ 1) ⊗ (β ⊗ 1')`.

## Proof

Of the cells of `σ` only `s2 = (braidNat (M ⊗ 1) (N ⊗ 1')).symm` meets `M`, `N`; it is natural by
`braidNat_natural_inv` (`lem_braiding_naturality_2cell_natural`, `Cattrace.Bicategory.Monoidal.BraidingNaturality`),
which also turns `(β ⊗ 1') ⊗ (α ⊗ 1)` into `(α ⊗ 1) ⊗ (β ⊗ 1')`; `s1`, `cyclicShiftBraid`, `s4` involve neither `M`
nor `N`, and the 2-cell on another factor passes them by the interchange law `whisker_exchange`
(`mathlib_whisker_exchange`); the coherence cells inserted by `≪⊗≫` are natural (`bicategory` tactic,
`mathlib_associator_unitor_naturality`). The proof is a `calc` in `⊗≫` form: each step regroups the composite so
that the cell to be passed stands next to the 2-cell (`bicategory`), then rewrites with the naturality of that cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S)

set_option maxHeartbeats 800000 in
/-- **`σ` is natural in `M` and `N`** (step 2 of `lem_shadow_rearrangement_natural_lower`):
`Φ(α, β) ; σ_{R,S}(M', N') = σ_{R,S}(M, N) ; Φ'(β, α)`. -/
theorem sigmaLower_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    necklaceMap dR dS α β ≫ (sigmaLower dR dS M' N').hom =
      (sigmaLower dR dS M N).hom ≫ necklaceMap dS dR β α := by
  calc necklaceMap dR dS α β ≫ (sigmaLower dR dS M' N').hom
      = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ (s1 dR dS).hom ▷ (((N' ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M' ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M' N').hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom := by
        simp only [necklaceMap, sigmaLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M' N').hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((braid (R ⊗ dR.dual) (S ⊗ dS.dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ≫ (s2 dR dS M' N').hom) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ (((s2 dR dS M N).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual))) ▷ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom := by
        simp only [s2, Iso.symm_hom]
        rw [braidNat_natural_inv]
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual))) ▷ (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ cyclicShift R dR.dual S dS.dual) ≫ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ (cyclicShiftBraid R dR.dual S dS.dual).hom) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ (cyclicShiftBraid R dR.dual S dS.dual).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual))) ▷ (cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual))) ▷ (cyclicShift S dS.dual R dR.dual ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ ((M' ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N' ⊗ₘ 𝟙 dS.dual)) ◁ (cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (s1 dR dS).hom ▷ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁ (cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual))) ▷ (cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B))) := by
        rw [← whisker_exchange]
    _ = (sigmaLower dR dS M N).hom ≫ necklaceMap dS dR β α := by
        simp only [necklaceMap, sigmaLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.ShadowDatum
