import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.HeadJunction
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.TailJunction
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT28
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT19

/-!
# (u6), the assembly: the mirror cyclic-shift comparison is the lower one between the braidings of the pairs, from the two halves

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 8 of its proof (G1 hand UA, 2026-12-02;
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 steps 1, 2, 8). The claim of
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`, `cyclicShiftMirrorBraid R R' S S' = thetaMirrorViaLower R R' S S'`, from

* the lower kit's two halves in canonical form, `cyclicShiftBraidL_eq_canon`, `cyclicShiftBraidR_eq_canon` (landed, Region6fT28);
* the two junctions of step 7, `thetaMirrorViaLower_head_junction`, `thetaMirrorViaLower_tail_junction`;
* the two halves (L), (R) of steps 5, 6, `thetaMirrorViaLowerHead_eq_reduce₀`, `thetaMirrorViaLowerTail_eq_reduce₅`;
* the mirror kit's two halves in canonical form, here as HYPOTHESES `hLm`, `hRm` (the statements of
  `cyclicShiftMirrorBraidL_eq_canon`, `cyclicShiftMirrorBraidR_eq_canon` of the mirror kit's Region6fT28, not landed on 2026-12-02), at
  the kit letters `(S, S', R, R')`.

When the mirror kit's two theorems land, the claim is this theorem applied to them.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The pasting behind the assembly, in a bare bicategory: a five-factor chain whose middle cell is cut as
`(OR₀ ≪≫ Ω⁻¹) ≪≫ (OR₅ ≪≫ Ω⁻¹)⁻¹` is its first three factors with `OR₀`, followed by the inverse of the last two (read backwards) with
`OR₅`: `Ω⁻¹ ≪≫ Ω` cancels, the rest is coherence. -/
private theorem assembly_pasting {C : Type u} [Bicategory.{w, v} C] {A A₁ A₂ A₃ Z₂ Z₃ Z' Z : C}
    {bm : A ⟶ A₁} {Pm : A₁ ⟶ Z} {Pm' : A ⟶ Z'} {bm' : Z' ⟶ Z} {PRE : A ⟶ A₂} {PRE' : A₁ ⟶ A₃} {b₀ : A₂ ⟶ A₃} {P' : A₃ ⟶ Z₃}
    {SUF : Z₃ ⟶ Z} {P : A₂ ⟶ Z₂} {b₅ : Z₂ ⟶ Z₃} {SUF' : Z₂ ⟶ Z'} {mid mn : A₂ ⟶ Z₃}
    (π : Pm ≅ PRE' ≫ P' ≫ SUF) (π' : Pm' ≅ PRE ≫ P ≫ SUF') (N1 : PRE ≫ b₀ ≅ bm ≫ PRE') (N2 : SUF' ≫ bm' ≅ b₅ ≫ SUF)
    (OR₀ : b₀ ≫ P' ≅ mn) (OR₅ : P ≫ b₅ ≅ mn) (Ω : mid ≅ mn) :
    whiskerLeftIso bm π ≪⊗≫ whiskerRightIso N1.symm (P' ≫ SUF) ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso ((OR₀ ≪≫ Ω.symm) ≪≫ (OR₅ ≪≫ Ω.symm).symm) SUF) ≪⊗≫
        whiskerLeftIso (PRE ≫ P) N2.symm ≪⊗≫ whiskerRightIso π'.symm bm' =
      (whiskerLeftIso bm π ≪⊗≫ whiskerRightIso N1.symm (P' ≫ SUF) ≪⊗≫ whiskerLeftIso PRE (whiskerRightIso OR₀ SUF)) ≪≫
        (whiskerRightIso π' bm' ≪⊗≫ whiskerLeftIso (PRE ≫ P) N2 ≪⊗≫ whiskerLeftIso PRE (whiskerRightIso OR₅ SUF)).symm := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
  bicategory

/-- **(u6) from the mirror kit's two halves.** If the two halves of the mirror comparison `Θ^{mir}_{R,S}` are in canonical form on the
mirror kit at `(S, S', R, R')` (`hLm`, `hRm`), then `Θ^{mir}_{R,S} = (b ◁ π_{R,S}) ; N1⁻¹ ; Θ_{S,R} ; N2⁻¹ ; (π_{S,R}⁻¹ ▷ b)`.

**Source.** DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`, steps 1, 2, 8 (`NODE_FRAGMENT.md` §1).

**Proof (complete, in words).** (1) Cut. `cyclicShiftBraid S S' R R' = cyclicShiftBraidL S S' R R' ≪≫ (cyclicShiftBraidR S S' R R').symm` by
definition, and by `cyclicShiftBraidL_eq_canon`, `cyclicShiftBraidR_eq_canon` the two halves are `(O₀ ≪≫ Reduce₀) ≪≫ Ω⁻¹` and
`(O₅ ≪≫ Reduce₅) ≪≫ Ω⁻¹` (`O₀ = cyclicShiftOpen₀ R R' S S'`, `Ω = cyclicShiftThetaOmega R R' S S'`, …). (2) Substituted into the middle
factor of `thetaMirrorViaLower R R' S S'`, `Ω⁻¹ ≪≫ Ω` cancels between `PRE` and `SUF`, and the five-factor chain is the composite of its
head part `(b ◁ π_{R,S}) ; (N1⁻¹ ▷ …) ; (PRE ◁ ((O₀ ; Reduce₀) ▷ SUF))` with the inverse of its tail part
`(π_{S,R} ▷ b) ; (… ◁ N2) ; (PRE ◁ ((O₅ ; Reduce₅) ▷ SUF))` (`assembly_pasting`: coherence). (3) By the two junctions the head part is
`Oᵐ₀ ≪≫ thetaMirrorViaLowerHead ≪≫ ρ⁻¹` and the tail part `Oᵐ₅ ≪≫ thetaMirrorViaLowerTail ≪≫ ρ⁻¹`; by (L) and (R) the two halves are
`cyclicShiftMirrorReduce₀ S S' R R'`, `cyclicShiftMirrorReduce₅ S S' R R'`. (4) So the right side is
`Oᵐ₀ ≪≫ Reduce₀ᵐ ≪≫ ρ⁻¹ ≪≫ ρ ≪≫ (Reduce₅ᵐ)⁻¹ ≪≫ (Oᵐ₅)⁻¹`; `ρ⁻¹ ≪≫ ρ` cancels. (5) The left side is
`cyclicShiftMirrorBraidL R R' S S' ≪≫ (cyclicShiftMirrorBraidR R R' S S').symm` by definition; by `hLm`, `hRm` it is
`Oᵐ₀ ≪≫ Reduce₀ᵐ ≪≫ (Ωᵐ)⁻¹ ≪≫ Ωᵐ ≪≫ (Reduce₅ᵐ)⁻¹ ≪≫ (Oᵐ₅)⁻¹`; `(Ωᵐ)⁻¹ ≪≫ Ωᵐ` cancels. The two sides agree. -/
theorem cyclicShiftMirrorBraid_eq_viaLower_of_mirror_canon (R R' S S' : B)
    (hLm : cyclicShiftMirrorBraidL R R' S S' =
      cyclicShiftMirrorOpen₀ S S' R R' ≪≫ cyclicShiftMirrorReduce₀ S S' R R' ≪≫ (cyclicShiftMirrorThetaOmega S S' R R').symm)
    (hRm : cyclicShiftMirrorBraidR R R' S S' =
      cyclicShiftMirrorOpen₅ S S' R R' ≪≫ cyclicShiftMirrorReduce₅ S S' R R' ≪≫ (cyclicShiftMirrorThetaOmega S S' R R').symm) :
    cyclicShiftMirrorBraid R R' S S' = thetaMirrorViaLower R R' S S' := by
  have hΘ : cyclicShiftBraid S S' R R' =
      ((cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S') ≪≫ (cyclicShiftThetaOmega R R' S S').symm) ≪≫
        ((cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S') ≪≫ (cyclicShiftThetaOmega R R' S S').symm).symm := by
    unfold cyclicShiftBraid
    rw [cyclicShiftBraidL_eq_canon, cyclicShiftBraidR_eq_canon]
    simp only [Iso.trans_assoc]
  have hA := assembly_pasting (cyclicShiftMirrorAsBraided R R' S S') (cyclicShiftMirrorAsBraided S S' R R')
    (braidNat (braid S' R) (braid R' S)) (braidNat (braid R' R) (braid S' S))
    (cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S') (cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S')
    (cyclicShiftThetaOmega R R' S S')
  have hT : thetaMirrorViaLower R R' S S' =
      (cyclicShiftMirrorOpen₀ S S' R R' ≪≫ cyclicShiftMirrorReduce₀ S S' R R' ≪≫ (cyclicShiftMirrorRho R R' S S').symm) ≪≫
        (cyclicShiftMirrorOpen₅ S S' R R' ≪≫ cyclicShiftMirrorReduce₅ S S' R R' ≪≫ (cyclicShiftMirrorRho R R' S S').symm).symm := by
    rw [← thetaMirrorViaLowerHead_eq_reduce₀, ← thetaMirrorViaLowerTail_eq_reduce₅, ← thetaMirrorViaLower_head_junction,
      ← thetaMirrorViaLower_tail_junction]
    unfold thetaMirrorViaLower
    rw [hΘ]
    refine Eq.trans ?_ (hA.trans ?_)
    · ext
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory
    · ext
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory
  rw [hT]
  unfold cyclicShiftMirrorBraid
  rw [hLm, hRm]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]

end BraidedMonoidalBicategory

end Cattrace
