import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport

/-!
# The Σ-commutation library: a box carried past a straddled partner, the core (NecklaceSigma.BoxPastStraddle)

(G3's F1 assembler, 2026-10-31, for the "EQUAL head — a transposition straddles the pair" heads of `rcL_sideB_leaf` whose carried
swap is a BOX interchange: `Cs/RcLg1sBOpStep29` head 7 (`blockInterchange P (Ex)` under four strands), `Cs/RcLg1sBOpStep30/32`
head 2 (`(blockInterchange M (E8)).symm` under two strands); G1's `blockInterchange` straddles may cite it too.) The box twins of
`NecklaceSigma.SrcPastStraddle` §2: κ(w) carries the box `f` past `E₁` with a crossing `Xr` standing as its own letter before the
pair, the side carries it past `E₂` with the crossing `Xt` after the pair, where `Xr ⊙ E₁ = E₂ ⊙ Xt` (the far interchange `hfar`)
and both interchanges of `f` with the crossings are casts (`isCast_blockInterchange_braid_*`, or `kit_closure`). Sources: the
landed `blockInterchange_comp_right_castConj` (NecklaceSigma.Erase; the interchange past a composite is the two interchanges with
the tensorator and associator casts) with the cast factor erased, `CastConj.blockInterchange_congr` for `hfar`, `CastConj.of_both`
— ac25's inline source core, box version. The spliced forms (`(α_).inv ≫ − ▷ rest ≫ (α_).hom` under `tlComp₂₂` layers) are
`CastConj.tlComp₂₂_whisker` + `CastConj.splice_chain` on these cores, as for the source and sink straddles.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section BoxStraddle

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The straddle core, box version.** The crossing `Xr` (in the box's strand context `𝟙 X ⊗ₘ Xr`) before the pair whiskering the
interchange of the box `f` with `E₁`, against the interchange with `E₂` whiskered by the crossing `Xt` after the pair, when
`Xr ⊙ E₁ = E₂ ⊙ Xt` and both interchanges of `f` with the crossings are casts: `blockInterchange_comp_right_castConj` on both
composites (their cast factors erased), `blockInterchange_congr` across `hfar`, `of_both`. -/
theorem CastConj.blockInterchange_straddle_core {X X' R₀ R₁ R₂ R₃ : B} (f : X ⟶ X')
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (blockInterchange f Xr)) (hXt : IsCastIso (blockInterchange f Xt)) :
    CastConj ((𝟙 X ⊗ₘ Xr) ◁ (blockInterchange f E₁).hom) ((blockInterchange f E₂).hom ▷ (𝟙 X' ⊗ₘ Xt)) := by
  have cl : CastConj ((𝟙 X ⊗ₘ Xr) ◁ (blockInterchange f E₁).hom) (blockInterchange f (Xr ≫ E₁)).hom :=
    (blockInterchange_comp_right_castConj f Xr E₁).trans
      (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight hXr _)))
  have cr : CastConj ((blockInterchange f E₂).hom ▷ (𝟙 X' ⊗ₘ Xt)) (blockInterchange f (E₂ ≫ Xt)).hom :=
    (blockInterchange_comp_right_castConj f E₂ Xt).trans
      (CastConj.comp_left (IsCast.whiskerLeft _ hXt) (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _)))
  have cg : CastConj (blockInterchange f (Xr ≫ E₁)).hom (blockInterchange f (E₂ ≫ Xt)).hom :=
    CastConj.blockInterchange_congr rfl hfar
  exact CastConj.of_both (cg.trans cl).symm cr.symm

/-- The box core for an interchange spelled `(blockInterchange f E).symm` (the box moving back over the event): the inverses are
conjugate too (`CastConj.inv`). -/
theorem CastConj.blockInterchange_straddle_core_inv {X X' R₀ R₁ R₂ R₃ : B} (f : X ⟶ X')
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (blockInterchange f Xr)) (hXt : IsCastIso (blockInterchange f Xt)) :
    CastConj ((𝟙 X ⊗ₘ Xr) ◁ (blockInterchange f E₁).inv) ((blockInterchange f E₂).inv ▷ (𝟙 X' ⊗ₘ Xt)) :=
  CastConj.inv (W := whiskerLeftIso (𝟙 X ⊗ₘ Xr) (blockInterchange f E₁))
    (e := whiskerRightIso (blockInterchange f E₂) (𝟙 X' ⊗ₘ Xt)) (CastConj.blockInterchange_straddle_core f hfar hXr hXt)

end BoxStraddle

end Cattrace
