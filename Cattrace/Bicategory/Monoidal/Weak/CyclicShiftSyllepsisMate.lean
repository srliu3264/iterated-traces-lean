import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6d

/-!
# The cyclic-shift compatibility cell of the swapped pair is the vertical mate of the first (lower side)

The one identity `lem_cyclic_shift_braiding_syllepsis_compat` reduces to (its regions 1–2, `lem_syllepsis_compat_iff_vmate_weak`,
`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate`): with `f = b_{Q,Z}`, `f' = b_{Z,Q}`, `g = b_{V,W}`, `g' = b_{W,V}`
(`Q = S ⊗ R'`, `Z = R ⊗ S'`, `W = R' ⊗ R`, `V = S' ⊗ S`), `P = cyclicShift R R' S S' : Z ⊗ Q → W ⊗ V`, `P' = cyclicShift S S' R R'`,
`Θ = cyclicShiftBraid R R' S S' : f ⊙ P ≅ P' ⊙ g` and `Θ' = cyclicShiftBraid S S' R R' : f' ⊙ P' ≅ P ⊙ g'`,

  `Θ' = vmate ν_{Z,Q} ν_{V,W}⁻¹ Θ`  — `Θ'` is the vertical mate of `Θ` along the syllepsis equivalences `f ⊣ f'` (counit `ν_{Z,Q}`)
  and `g ⊣ g'` (unit `ν_{V,W}⁻¹`) of `lem_syllepsis_adjoint_equivalence_weak`.

`syllepsis_compat_of_vmate` then gives the CLAIM of the node verbatim (`cyclicShiftBraid_syllepsis_compat`, proved there by
`syllepsis_compat_of_vmate _ _ (cyclicShiftBraid_swap_eq_vmate R R' S S')`).

**Proof plan (the node's regions 2–7; G1 hand CS, `lean/.sandbox/G1/direct_plans/CS/DESIGN45.md`, `probe/PROBE6.md`).**
2. `vmate_trans_symm`: `vmate ν_{Z,Q} ν_{V,W}⁻¹ (Θ_L ≪≫ Θ_R.symm) = (f' ◁ Λ_R) ; a°⁻¹ ; (Λ_L ▷ g')` with the half-mates
   `Λ_L = (varSrcFirst ν_{Z,Q} Θ_L).symm : f' ⊙ Mid ≅ P` and `Λ_R = (varTgtLast ν_{V,W}⁻¹ Θ_R.symm).symm : P' ≅ Mid ⊙ g'`
   (`Θ_L = cyclicShiftBraidL`, `Θ_R = cyclicShiftBraidR`, `Mid = cyclicShiftMid`).
4a. `Λ_L` opened: `f' ◁ (L5 ; L4 ; L3'' ; L3' ; L3 ; L2)⁻¹`, then the kit's `syllepsis_hexR_counit_form Z S R'`
   (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`: `ν_{Z,S⊗R'}` framed = `R_{Z,S,R'}` ; `S_{S,R',Z}` ; `(S ⊗ ν_{Z,R'})` ; `(η_a)⁻¹` ;
   `(ν_{Z,S} ⊗ R')`) applied to `f' ◁ L1⁻¹ ; ν_{Z,Q} ▷ P` after framing `f'` by the units of `a` (`assocUnit Z S R'`, `assocUnit S R' Z`).
4b. `Λ_R` opened: `R0 ; R1 ; R2 ; R3` on `P'`, then the kit's `syllepsis_hexS_counit_form S' S W` applied to `P' ◁ ν_{V,W}⁻¹ ; R4 ▷ g'`
   (`R4 = cyclicShiftHexR4`, the `S_{S',S,W}` opening of `g`), then `R5 ; R6 ; R7 ; R8`, then `R_{W,S',S}` closing `g'`.
5. Reconcile the four block openings with the landed bricks: `blockBraiding_openLeft_eq_openRight R S' S R'` (`f'`) and
   `… R' R S' S` (`g'`); `blockStrand_openNested_eq_openAssoc R S' S R'` (`P`'s `b_{(R⊗S')⊗S,R'}`) and `… S R' R S'` (`P'`'s);
   `strandBlock_openNested_eq_openAssoc S R' R S'` (`Mid`'s `b_{S,R'⊗(R⊗S')}`) and `… R S' S R'` (`Mid'`'s); each dressed to the
   variations of `CyclicShiftBraiding.lean` by the modification axioms of `R`, `S` (`hexagonR_naturality`, `hexagonS_naturality`),
   `braidNat_natural` and the triangle identities of `a`.
6. Cancel the single-pair syllepses with `syllepsis_naturality` at `a`, `a•`, `𝟙`, and flip the two tops with
   `breen_syllepsis_top_flip S S' R` and `breen_syllepsis_top_flip R R' S` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxter`;
   PROBE6.md: no arrangement avoids them).
7. Assemble: `Θ_L' ; Θ_R'⁻¹ = (f' ◁ Λ_R) ; a°⁻¹ ; (Λ_L ▷ g')`, i.e. this theorem.
Conventions as in `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding` and `Weak.SyllepsisCompatVmate`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- THE MATE IDENTITY of the lower cyclic shift (DAG node `lem_cyclic_shift_braiding_syllepsis_compat`, regions 2–7): `Θ_{S,R}` is the
vertical mate of `Θ_{R,S}` along the syllepsis equivalences `b_{S⊗R',R⊗S'} ⊣ b_{R⊗S',S⊗R'}` (counit `ν_{R⊗S',S⊗R'}`) and
`b_{S'⊗S,R'⊗R} ⊣ b_{R'⊗R,S'⊗S}` (unit `ν_{S'⊗S,R'⊗R}⁻¹`). With `syllepsis_compat_of_vmate` it is the node's CLAIM
(`cyclicShiftBraid_syllepsis_compat`). Proof: the regions of the module docstring. -/
theorem cyclicShiftBraid_swap_eq_vmate (R R' S S' : B) :
    cyclicShiftBraid S S' R R' =
      vmate (syllepsis (R ⊗ S') (S ⊗ R')) (syllepsis (S' ⊗ S) (R' ⊗ R)).symm (cyclicShiftBraid R R' S S') := by
  rw [vmate_cyclicShiftBraid_eq_strand, cyclicShiftStrand_eq, cyclicShiftBraid_eq_strand]
  rfl

end BraidedMonoidalBicategory

end Cattrace
