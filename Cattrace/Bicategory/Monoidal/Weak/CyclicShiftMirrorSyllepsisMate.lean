import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7b

/-!
# The mirrored cyclic-shift compatibility cell of the swapped pair is the vertical mate of the first (upper side)

The MIRROR of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`: `lem_cyclic_shift_braiding_syllepsis_compat_mirror` reduces by
`lem_syllepsis_compat_iff_vmate_weak` to the mate identity for `Θ^{mir} = cyclicShiftMirrorBraid`: with `f^m = b_{Z^m,Q^m}`,
`f'^m = b_{Q^m,Z^m}`, `g^m = b_{W^m,V^m}`, `g'^m = b_{V^m,W^m}` (`Q^m = R' ⊗ S`, `Z^m = S' ⊗ R`, `W^m = R ⊗ R'`, `V^m = S ⊗ S'`),
`P^m = cyclicShiftMirror R R' S S'`, `P'^m = cyclicShiftMirror S S' R R'`, `Θ^m = cyclicShiftMirrorBraid R R' S S' : f^m ⊙ P^m ≅ P'^m ⊙ g^m`,
`Θ'^m = cyclicShiftMirrorBraid S S' R R'`:

  `Θ'^m = vmate ν_{Q^m,Z^m} ν_{W^m,V^m}⁻¹ Θ^m`.

`syllepsis_compat_of_vmate` then gives the mirror node's CLAIM verbatim (`cyclicShiftMirrorBraid_syllepsis_compat`). The proof is the
lower module's, region by region, read through the mirror dictionary of `def_shadow_functor_either_side`
(`CyclicShiftBraidingMirror.lean` header l. 12-21: every 0-cell word reversed, `hexR ↔ hexS`, `R_1 ↔ S_1`, `pentagonator ↔ pentRev`,
`a ↔ a•` at reversed arguments, `X ⊗ f ↔ f ⊗ X`, `b_{X,Y} ↔ b_{Y,X}`, `ν_{X,Y} ↔ ν_{Y,X}` (through `lem_syllepsis_adjoint_equivalence_weak`),
`braidNat f g ↔ braidNat g^m f^m`, `whiskerLeftEquiv* ↔ whiskerRightEquiv*`): the kit's `syllepsis_hexS_counit_form R' S Z^m` for `Λ^m_L`,
`syllepsis_hexR_counit_form W^m S S'` for `Λ^m_R`; the bricks `blockBraiding_openLeft_eq_openRight` at `(R', S, S', R)` and `(S, S', R, R')`,
`strandBlock_openNested_eq_openAssoc` at `(R', S, S', R)` and `(S', R, R', S)`, `blockStrand_openNested_eq_openAssoc` at `(S', R, R', S)` and
`(R', S, S', R)`; `breen_syllepsis_top_flip` at the reversed triples. Everything generic (A, B, the kit, F, G, G′, H) is shared, not
transcribed; the mirror's own content is the transcription of the lower node's regions 4–7.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- THE MATE IDENTITY of the mirrored cyclic shift (DAG node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`): `Θ^{mir}_{S,R}` is the
vertical mate of `Θ^{mir}_{R,S}` along `b_{S'⊗R,R'⊗S} ⊣ b_{R'⊗S,S'⊗R}` (counit `ν_{R'⊗S,S'⊗R}`) and `b_{R⊗R',S⊗S'} ⊣ b_{S⊗S',R⊗R'}` (unit
`ν_{R⊗R',S⊗S'}⁻¹`). With `syllepsis_compat_of_vmate` it is the node's CLAIM (`cyclicShiftMirrorBraid_syllepsis_compat`). Proof: the mirror
of `cyclicShiftBraid_swap_eq_vmate`, region by region. -/
theorem cyclicShiftMirrorBraid_swap_eq_vmate (R R' S S' : B) :
    cyclicShiftMirrorBraid S S' R R' =
      vmate (syllepsis (R' ⊗ S) (S' ⊗ R)) (syllepsis (R ⊗ R') (S ⊗ S')).symm (cyclicShiftMirrorBraid R R' S S') := by
  rw [vmate_cyclicShiftMirrorBraid_eq_strand, cyclicShiftMirrorStrand_eq, cyclicShiftMirrorBraid_eq_strand]
  rfl

end BraidedMonoidalBicategory

end Cattrace
