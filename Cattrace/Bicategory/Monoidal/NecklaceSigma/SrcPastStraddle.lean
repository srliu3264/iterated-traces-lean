import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SrcPastJump

/-!
# The Σ-commutation library, part 10: a source or a sink carried past a straddled partner, at every depth
(NecklaceSigma.SrcPastStraddle)

(G2 hand a698, for the κ-square heads of G3's rcL_sideA leaf `RcLSideALeaf` that the walk labels "EQUAL head — a transposition
straddles the pair": `Cs/RcLg1sAOpStep19/24/25/28–35` (the source `d.evDual` carried past the `C5` insertion or a boxed letter, the
pair at the top of the word) and `Cs/RcLpentLnAOpStep76/84/91/93/99/100/101` (the sink `d.coevDual` carried the other way, the brick
spelled `(sinkBottomPast F E).symm`, under zero, one or two strands).) The sink originals are in `NecklaceSigma.SinkPastSlide` §2–3:
`CastConj.sinkBottomPast_congr`, `sinkBottomPast_comp_left`, `sinkBottomPast_comp_right` and `CastConj.sinkBottomPast_straddle`
(the pair under one strand `x`, the carry spelled `.hom`). This module mirrors them for the source carry `srcBottomPast S E`
(`srcBottomPast_comp`, SlotUnitForms.SrcCarry) and adds the other depths and the `.symm` spelling, for both carries.

The shape (the walk's "straddle"): κ(w) carries the pair past `E₁` with a crossing `Xr` standing as its own letter before the pair;
the side carries it past `E₂` with the crossing `Xt` after the pair, where `Xr ⊙ E₁ = E₂ ⊙ Xt` (the far interchange, `hfar`) and
both carries past the crossings are casts (the kit's `isCast_srcBottomPast_braid` / `isCast_sinkBottomPast_braid`, or
`kit_closure`). For a source the crossing before the pair is bare and the one after sits under the two new strands,
`U_{z₁} ⊗ (U_{z₂} ⊗ Xt)`; for a sink it is the other way round.

* §1 The source carry past a composite: `CastConj.srcBottomPast_congr`, `srcBottomPast_comp_left`, `srcBottomPast_comp_right`
  (`srcBottomPast_comp`, the carry past the cast factor erased).
* §2 The cores, at the swaps' depth: `CastConj.srcBottomPast_straddle_core`, `sinkBottomPast_straddle_core`
  (`CastConj (Xr ◁ carry E₁) (carry E₂ ▷ Xt)`), and their `.inv` twins `srcBottomPast_straddle_core_inv`,
  `sinkBottomPast_straddle_core_inv` (`CastConj.inv`) for a brick spelled `.symm`.
* §3 The engine's spliced cells `(α_).inv ≫ − ▷ rest ≫ (α_).hom`: at the top of the word `CastConj.srcBottomPast_straddle₀`,
  `sinkBottomPast_straddle₀`; under a strand `x` (`tlComp₂₂ x`) `CastConj.srcBottomPast_straddle`, the exact mirror of
  `sinkBottomPast_straddle`; and for the `.symm` spelling `srcBottomPast_straddle₀_inv`, `sinkBottomPast_straddle₀_inv` (the carry's `inv`),
  `sinkBottomPast_straddle_symm` (one strand), `sinkBottomPast_straddle₂_symm` (two strands `x`, `y`).
  All by `CastConj.splice_chain` (BraidFaces) and `CastConj.tlComp₂₂_whisker` (SinkSlideTop) over the cores.

Cast-free in SIGMA_LIB.md's sense: no quasistrict fact is used; the hypotheses `hXr`, `hXt` carry the casts.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section SrcCarry

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 The source carry past a composite -/

/-- The source carry is congruent in the event: two spellings of one 1-cell `E` give conjugate carries (the twin of
`CastConj.sinkBottomPast_congr`). -/
theorem CastConj.srcBottomPast_congr {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E E' : R ⟶ R'} (h : E = E') :
    CastConj (srcBottomPast S E).hom (srcBottomPast S E').hom := by
  subst h; exact CastConj.refl _

/-- **A source carried past `X ⊙ E` with the carry past `X` a cast** is conjugate to the carry past `E` whiskered by the letter `X`
on the left (`srcBottomPast_comp`: the pasting's associators, the carry past `X` and the `tlComp₂₁` regrouping are casts; the twin of
`CastConj.sinkBottomPast_comp_left`). -/
theorem CastConj.srcBottomPast_comp_left {R R' R'' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (X : R ⟶ R') (E : R' ⟶ R'')
    (hX : IsCastIso (srcBottomPast S X)) :
    CastConj (X ◁ (srcBottomPast S E).hom) (srcBottomPast S (X ≫ E)).hom := by
  rw [Cattrace.srcBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerLeftIso_hom]
  simp only [Category.assoc]
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight hX _)
    (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))))

/-- The mirror: a source carried past `E ⊙ X` with the carry past `X` a cast is the carry past `E` whiskered on the right by `X`
under the two new strands, `U_{z₁} ⊗ (U_{z₂} ⊗ X)` (the twin of `CastConj.sinkBottomPast_comp_right`). -/
theorem CastConj.srcBottomPast_comp_right {R R' R'' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') (X : R' ⟶ R'')
    (hX : IsCastIso (srcBottomPast S X)) :
    CastConj ((srcBottomPast S E).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ X))) (srcBottomPast S (E ≫ X)).hom := by
  rw [Cattrace.srcBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerLeftIso_hom]
  simp only [Category.assoc]
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ hX) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  exact IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))

/-! ## §2 The cores: the straddle at the swaps' depth -/

/-- **The straddle core, source version.** The crossing `Xr` before the pair whiskering the carry past `E₁`, against the carry past
`E₂` whiskered by the crossing `Xt` after the pair (under the two new strands), when `Xr ⊙ E₁ = E₂ ⊙ Xt` and both carries past the
crossings are casts: `srcBottomPast_comp_left`, `srcBottomPast_congr`, `srcBottomPast_comp_right` chained. -/
theorem CastConj.srcBottomPast_straddle_core {R₀ R₁ R₂ R₃ z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (srcBottomPast S Xr)) (hXt : IsCastIso (srcBottomPast S Xt)) :
    CastConj (Xr ◁ (srcBottomPast S E₁).hom) ((srcBottomPast S E₂).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ Xt))) :=
  (CastConj.srcBottomPast_comp_right S E₂ Xt hXt).symm.trans
    ((CastConj.srcBottomPast_congr S hfar).trans (CastConj.srcBottomPast_comp_left S Xr E₁ hXr))

/-- **The straddle core, sink version**: the crossing before the pair sits under the two strands that the sink closes, the one after
the pair is bare (the core of `CastConj.sinkBottomPast_straddle`, SinkPastSlide §3, stated on its own). -/
theorem CastConj.sinkBottomPast_straddle_core {R₀ R₁ R₂ R₃ y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt)) :
    CastConj ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr)) ◁ (sinkBottomPast F E₁).hom) ((sinkBottomPast F E₂).hom ▷ Xt) :=
  (CastConj.sinkBottomPast_comp_right F E₂ Xt hXt).symm.trans
    ((CastConj.sinkBottomPast_congr F hfar).trans (CastConj.sinkBottomPast_comp_left F Xr E₁ hXr))

/-- The source core for a brick spelled `(srcBottomPast S E).symm` (the carried source moving back over the event): the inverses are
conjugate too (`CastConj.inv`). -/
theorem CastConj.srcBottomPast_straddle_core_inv {R₀ R₁ R₂ R₃ z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (srcBottomPast S Xr)) (hXt : IsCastIso (srcBottomPast S Xt)) :
    CastConj (Xr ◁ (srcBottomPast S E₁).inv) ((srcBottomPast S E₂).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ Xt))) :=
  CastConj.inv (W := whiskerLeftIso Xr (srcBottomPast S E₁))
    (e := whiskerRightIso (srcBottomPast S E₂) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ Xt))) (CastConj.srcBottomPast_straddle_core S hfar hXr hXt)

/-- The sink core for a brick spelled `(sinkBottomPast F E).symm` (`CastConj.inv`). -/
theorem CastConj.sinkBottomPast_straddle_core_inv {R₀ R₁ R₂ R₃ y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt)) :
    CastConj ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr)) ◁ (sinkBottomPast F E₁).inv) ((sinkBottomPast F E₂).inv ▷ Xt) :=
  CastConj.inv (W := whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr)) (sinkBottomPast F E₁))
    (e := whiskerRightIso (sinkBottomPast F E₂) Xt) (CastConj.sinkBottomPast_straddle_core F hfar hXr hXt)

/-! ## §3 The engine's spliced cells -/

/-- **Shape T at the top of the word, source version.** κ(w) carries the source `S` past `E₁` with the crossing `Xr` as the letter
before the pair; the side carries `S` past `E₂` with the crossing `Xt` after the pair, under the two new strands, where
`Xr ⊙ E₁ = E₂ ⊙ Xt` and both carries past the crossings are casts. -/
theorem CastConj.srcBottomPast_straddle₀ {R₀ R₁ R₂ R₃ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (srcBottomPast S Xr)) (hXt : IsCastIso (srcBottomPast S Xt))
    (tail : z₁ ⊗ (z₂ ⊗ R₂) ⟶ T) {rest₀ : z₁ ⊗ (z₂ ⊗ R₃) ⟶ T} (hr : rest₀ = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ Xt)) ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (srcBottomPast S E₂).hom ▷ rest₀ ≫ (α_ _ _ _).hom)
      (Xr ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₁).hom ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr (CastConj.srcBottomPast_straddle_core S hfar hXr hXt).symm

/-- **Shape T at the top of the word, sink version** (`CastConj.sinkBottomPast_straddle` with no strand above the pair). -/
theorem CastConj.sinkBottomPast_straddle₀ {R₀ R₁ R₂ R₃ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt))
    (tail : R₂ ⟶ T) {rest₀ : R₃ ⟶ T} (hr : rest₀ = Xt ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).hom ▷ rest₀ ≫ (α_ _ _ _).hom)
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₁).hom ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr (CastConj.sinkBottomPast_straddle_core F hfar hXr hXt).symm

/-- **Shape T under a strand `x`, source version**: the exact mirror of `CastConj.sinkBottomPast_straddle` (SinkPastSlide §3). The
pair sits under `x` (`tlComp₂₂ x`), the crossings are whiskered by `U_x`, the one after the pair also under the two new strands. -/
theorem CastConj.srcBottomPast_straddle (x : B) {R₀ R₁ R₂ R₃ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (srcBottomPast S Xr)) (hXt : IsCastIso (srcBottomPast S Xt))
    (tail : x ⊗ (z₁ ⊗ (z₂ ⊗ R₂)) ⟶ T) {rest₀ : x ⊗ (z₁ ⊗ (z₂ ⊗ R₃)) ⟶ T}
    (hr : rest₀ = (𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ Xt))) ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₂)).hom ▷ rest₀ ≫ (α_ _ _ _).hom)
      ((𝟙 x ⊗ₘ Xr) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₁)).hom ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr
    (CastConj.tlComp₂₂_whisker x (CastConj.srcBottomPast_straddle_core S hfar hXr hXt)).symm

/-- Shape T at the top of the word for a source brick spelled `.symm` (its `hom` is the carry's `inv`; the 1-cells of the splice are
those of `srcBottomPast_straddle₀`, only the 2-cell is inverted). -/
theorem CastConj.srcBottomPast_straddle₀_inv {R₀ R₁ R₂ R₃ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (srcBottomPast S Xr)) (hXt : IsCastIso (srcBottomPast S Xt))
    (tail : z₁ ⊗ (z₂ ⊗ R₂) ⟶ T) {rest₀ : z₁ ⊗ (z₂ ⊗ R₃) ⟶ T} (hr : rest₀ = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ Xt)) ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (srcBottomPast S E₂).inv ▷ rest₀ ≫ (α_ _ _ _).hom)
      (Xr ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₁).inv ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr (CastConj.srcBottomPast_straddle_core_inv S hfar hXr hXt).symm

/-- Shape T at the top of the word for a sink brick spelled `.symm` (the leaf's `RcLpentLnAOpStep91/93/99/100/101`; after
`simp only [Iso.symm_hom, whiskerRightIso_hom]` the cell shows the carry's `inv`). -/
theorem CastConj.sinkBottomPast_straddle₀_inv {R₀ R₁ R₂ R₃ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt))
    (tail : R₂ ⟶ T) {rest₀ : R₃ ⟶ T} (hr : rest₀ = Xt ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).inv ▷ rest₀ ≫ (α_ _ _ _).hom)
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₁).inv ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr (CastConj.sinkBottomPast_straddle_core_inv F hfar hXr hXt).symm

/-- Shape T under a strand `x` for a sink brick spelled `.symm` (the leaf's `RcLpentLnAOpStep84`; the wrapper
`tlComp₂₂ x (sinkBottomPast F E).symm` is kept as the cell spells it). -/
theorem CastConj.sinkBottomPast_straddle_symm (x : B) {R₀ R₁ R₂ R₃ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt))
    (tail : x ⊗ R₂ ⟶ T) {rest₀ : x ⊗ R₃ ⟶ T} (hr : rest₀ = (𝟙 x ⊗ₘ Xt) ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₂).symm).hom ▷ rest₀ ≫ (α_ _ _ _).hom)
      ((𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₁).symm).hom ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr
    (CastConj.tlComp₂₂_whisker x (τ := (sinkBottomPast F E₁).symm) (σ := (sinkBottomPast F E₂).symm)
      (CastConj.sinkBottomPast_straddle_core_inv F hfar hXr hXt)).symm

/-- Shape T under two strands `x`, `y` for a sink brick spelled `.symm` (the leaf's `RcLpentLnAOpStep76`). -/
theorem CastConj.sinkBottomPast_straddle₂_symm (x y : B) {R₀ R₁ R₂ R₃ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt))
    (tail : x ⊗ (y ⊗ R₂) ⟶ T) {rest₀ : x ⊗ (y ⊗ R₃) ⟶ T} (hr : rest₀ = (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ Xt)) ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (sinkBottomPast F E₂).symm)).hom ▷ rest₀ ≫ (α_ _ _ _).hom)
      ((𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr)))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (sinkBottomPast F E₁).symm)).hom ▷ tail ≫ (α_ _ _ _).hom)) :=
  CastConj.splice_chain tail rest₀ hr (CastConj.tlComp₂₂_whisker x
    (CastConj.tlComp₂₂_whisker y (τ := (sinkBottomPast F E₁).symm) (σ := (sinkBottomPast F E₂).symm)
      (CastConj.sinkBottomPast_straddle_core_inv F hfar hXr hXt))).symm

end SrcCarry

end Cattrace
