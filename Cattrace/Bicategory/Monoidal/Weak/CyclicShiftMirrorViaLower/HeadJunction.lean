import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.HeadJunctionMid

/-!
# (u6), the head junction: the head part of `thetaMirrorViaLower` is the mirror opening, the head half and `ρ⁻¹`

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 7 of its proof, head side (G1 hand UA,
2026-12-02; `lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 7, `FIT_NOTES.md` §5.4). Letters as in
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: `PRE = braid S' R ⊗ₘ braid R' S`, `SUF = braid S' S ⊗ₘ braid R' R`.

The first three factors of `thetaMirrorViaLower R R' S S'` — `b_{S'⊗R,R'⊗S} ◁ π_{R,S}`, `N1⁻¹ ▷ (P_{S,R} ⊙ SUF)` and the head half
`Θ_L` of `Θ_{S,R}` between `PRE` and `SUF`, here with `Θ_L` already replaced by the lower kit's opening and reduction
`cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S'` (the canonical form of step 2 without its last factor `Ω⁻¹`) — are the
mirror kit's opening `cyclicShiftMirrorOpen₀ S S' R R'`, the head half `thetaMirrorViaLowerHead R R' S S'` and `ρ⁻¹`.

No axiom of the braiding is used: the two ends of π are the openings of the two cyclic shifts that the two `O₀` use
(`cyclicShiftMirrorFramedLast R R' S S'` with `strandBlockOpenNested R' S S' R`; `cyclicShiftFramedLast S S' R R'` with
`blockStrandOpenNested S R' R S'`), and the two ends of the opened `N1` are their openings of the block crossings; the proof is two
whisker exchanges, two cancellations of an isomorphism with its inverse, and coherence. The left side is brought to the middle form
`thetaMirrorViaLowerHeadMid` in module `HeadJunctionMid` (`thetaMirrorViaLower_head_eq_mid`); this module has the right side.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The right half of the head junction: the middle form is `Oᵐ₀ ≪≫ thetaMirrorViaLowerHead ≪≫ ρ⁻¹` (the opening `E_L` passes the
opening of `P^{mir}_{R,S}` and the five steps of π and cancels `E_L⁻¹`; coherence). -/
private theorem headMid_eq_open_head_rho (R R' S S' : B) :
    thetaMirrorViaLowerHeadMid R R' S S' =
      cyclicShiftMirrorOpen₀ S S' R R' ≪≫ thetaMirrorViaLowerHead R R' S S' ≪≫ (cyclicShiftMirrorRho R R' S S').symm := by
  have hH : thetaMirrorViaLowerHead R R' S S' ≪≫ (cyclicShiftMirrorRho R R' S S').symm =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
          (cyclicShiftMirrorPiSteps R R' S S') ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorN1Open R R' S S')
          (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
        whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
          (whiskerRightIso (cyclicShiftReduce₀ R R' S S') (braid S' S ⊗ₘ braid R' R)) := by
    unfold thetaMirrorViaLowerHead
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hH]
  ext
  simp only [thetaMirrorViaLowerHeadMid, headJunctionMid, cyclicShiftMirrorOpen₀, cyclicShiftMirrorN1Open, cyclicShiftMirrorPiSteps,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **The head junction of (u6).** `(b ◁ π_{R,S}) ; (N1⁻¹ ▷ (P_{S,R} ⊙ SUF)) ; (PRE ◁ ((O₀ ; Reduce₀) ▷ SUF))` is
`Oᵐ₀ ; thetaMirrorViaLowerHead ; ρ⁻¹`, as 2-cells `b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ⟹ PRE ⊙ cyclicShiftMinWord R R' S S' ⊙ SUF`
(`O₀ = cyclicShiftOpen₀ R R' S S'`, `Oᵐ₀ = cyclicShiftMirrorOpen₀ S S' R R'`).

**Source.** The agents' statement (G1; `lean/.sandbox/G1/direct_plans/U6/FIT_NOTES.md` §5.4, `NODE_FRAGMENT.md` §1 step 7).

**Proof (complete, in words).** Unfold the definitions. `π_{R,S} = OPᵐ ≪≫ (five steps) ≪≫ PiClose` with
`OPᵐ = cyclicShiftMirrorFramedLast R R' S S' ≪≫ a• ◁ strandBlockOpenNested R' S S' R ▷ a•` — the opening of `P^{mir}_{R,S}` inside
`Oᵐ₀` — and `PiClose = (b_{R',S} ⊗ b_{S',R}) ◁ (OP⁻¹ ▷ SUF)` with `OP = cyclicShiftFramedLast S S' R R' ≪≫ a ◁ blockStrandOpenNested S R' R S' ▷ a`
— the opening of `P_{S,R}` inside `O₀`. `Oᵐ₀ = E_L ▷ P^{mir} ; (L-word) ◁ OPᵐ`, `O₀ = E_R ▷ P_{S,R} ; (R-word) ◁ OP`, and
`cyclicShiftMirrorN1Open = E_L⁻¹ ▷ (b_{R',S} ⊗ b_{S',R}) ; N1⁻¹ ; PRE ◁ E_R` (`E_L`, `E_R` the framed openings of the two block crossings);
`thetaMirrorViaLowerHead ≪≫ ρ⁻¹` is its first four factors (`Iso.self_symm_id`). On the left side the closing `OP⁻¹` passes
`N1⁻¹` and `E_R` (they act on disjoint 1-cells: whisker exchange) and cancels the opening `OP` of `O₀`; on the right side `E_L` passes
`OPᵐ` and the five steps of π (whisker exchange) and cancels `E_L⁻¹`. Both sides are then `b ◁ (OPᵐ ; five steps)`,
`(N1⁻¹ ; PRE ◁ E_R) ▷ (opened P_{S,R} ⊙ SUF)`, `PRE ◁ (Reduce₀ ▷ SUF)`, up to associators of `B` (`bicategory`). -/
theorem thetaMirrorViaLower_head_junction (R R' S S' : B) :
    whiskerLeftIso (braid (S' ⊗ R) (R' ⊗ S)) (cyclicShiftMirrorAsBraided R R' S S') ≪⊗≫
        whiskerRightIso (braidNat (braid S' R) (braid R' S)).symm
          (cyclicShift S S' R R' ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
        whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
          (whiskerRightIso (cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S') (braid S' S ⊗ₘ braid R' R)) =
      cyclicShiftMirrorOpen₀ S S' R R' ≪≫ thetaMirrorViaLowerHead R R' S S' ≪≫ (cyclicShiftMirrorRho R R' S S').symm :=
  (thetaMirrorViaLower_head_eq_mid R R' S S').trans (headMid_eq_open_head_rho R R' S S')

end BraidedMonoidalBicategory

end Cattrace
