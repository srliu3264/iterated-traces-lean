import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger

/-!
# The upper zigzag as a lower zigzag, at a sink with a scalar tail — STATEMENT ONLY

One cell, `bigSqZigTailScalarUp`, and one named PROPOSITION, `ZigzagBraidedScalarTail c e s`; this module holds no theorem and no
`sorry` (typed by SHEAF G4 hand RF, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `a•` the adjoint inverse of the associator, `L`, `R` the
unitors and `L•`, `R•` their adjoint inverses. For two ARBITRARY 1-cells `c : I ⟶ A' ⊗ A`, `e : A ⊗ A' ⟶ I` (no duality datum) the
upper zigzag is `Z°(c, e) = R•_A ⊙ (U_A ⊗ c) ⊙ a•_{A,A',A} ⊙ (e ⊗ U_A) ⊙ L_A` (`MonoidalBicategory.triangleOneCellDual c e`), and
`ζ_{c,e} = Cattrace.ZigzagBraided.zigzagBraided c e : Z°(c, e) ≅ Z(c ⊙ b′, b′ ⊙ e)` identifies it with the lower zigzag of the braided pair, `b′ = b_{A',A}`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`). For a scalar `s : I ⟶ I`: `[s] = Cattrace.ScalarBox.scalarBox s = R• ⊙ (U ⊗ s) ⊙ R` is
the right scalar box (`Cattrace.Bicategory.Monoidal.ScalarBox`), `bigSqBoxLeft s = L• ⊙ (s ⊗ U) ⊙ L` the left one, and
`bigSqBoxSwapZeta A s : [s] ≅ bigSqBoxLeft s` reads the box to the other side of the strand through the unit cell
`ζ_A = braidUnitZetaIso A` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`).

* `bigSqZigTailScalarUp c e s : Z°(c, e ⊙ s) ≅ Z°(c, e) ⊙ bigSqBoxLeft s` — the scalar leaves the tail of the upper zigzag as a LEFT
  box: the tensorator `tensorRightComp e s A`, inverted, and the unit `bigSqLUnit A : 𝟙 ≅ L_A ⊙ L•_A`.
* `ZigzagBraidedScalarTail c e s` — at the sink `e ⊙ s` the cell `ζ` is `ζ_{c,e}` with the scalar carried along as a box:

  `ζ_{c, e ⊙ s} = bigSqZigTailScalarUp c e s ; Z°(c, e) ◁ (bigSqBoxSwapZeta A s)⁻¹ ; ζ_{c,e} ▷ [s] ; (Cattrace.ScalarBox.zigScalar (c ⊙ b′) (b′ ⊙ e) s)⁻¹ ;
  Z(c ⊙ b′, a_{b′,e,s})`,

  an equation of 2-isomorphisms `Z°(c, e ⊙ s) ≅ Z(c ⊙ b′, b′ ⊙ (e ⊙ s))`: out of the tail of the upper zigzag as a left box, to the other
  side of the strand, through `ζ_{c,e}`, into the tail of the sink of the lower zigzag (`Cattrace.ScalarBox.zigScalar`, inverted), and the
  associator `a_{b′,e,s}` in the sink slot (`Cattrace.ZigzagBraided.zbLoMapSnkIso`).

## The class

The cell and the proposition are typed over `SymmetricMonoidalBicategoryWeak`, the class of this module's variables.

## Its proof and its consumer

`TwoDualizableData.zigzagBraided_scalarTail` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTailProof`)
proves it for all `c`, `e`, `s`. It is the hypothesis of `rhoSinkSlot_of_scalarTail`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.RhoSinkSlot`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A A' : B}

/-- The upper zigzag at a scalar-TAILED sink: `Z°(c, e ⊙ s) ≅ Z°(c, e) ⊙ L•(s ⊗ U)L` — the tensorator `tensorRightComp e s A` (inverted)
and the unit `1 ≅ L ⊙ L•` (`bigSqLUnit`). The scalar leaves the tail of the upper zigzag as a LEFT box (the mirror of
`bigSqZigHeadScalar` and of `Cattrace.ScalarBox.zigScalarUp`). Triangle-free (raw events). -/
def bigSqZigTailScalarUp (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c (e ≫ s) ≅
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≫ bigSqBoxLeft (X := A) s :=
  whiskerLeftIso (runitInv A) (whiskerLeftIso (𝟙 A ⊗ₘ c) (whiskerLeftIso (assocInv A A' A)
      (whiskerRightIso (tensorRightComp e s A).symm (lunit A)))) ≪⊗≫
    whiskerLeftIso (runitInv A) (whiskerLeftIso (𝟙 A ⊗ₘ c) (whiskerLeftIso (assocInv A A' A) (whiskerLeftIso (e ⊗ₘ 𝟙 A)
      (whiskerRightIso (bigSqLUnit A) ((s ⊗ₘ 𝟙 A) ≫ lunit A))))) ≪⊗≫
    Iso.refl ((runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≫
      (lunitInv A ≫ ((s ⊗ₘ 𝟙 A) ≫ lunit A)))

/-- **ζ at a scalar-tailed sink** (a proposition; NOT proved here; raw upper events `c : I ⟶ A' ⊗ A`, `e : A ⊗ A' ⟶ I`, a scalar
`s : I ⟶ I`):
`ζ_{c, e ⊙ s} = (Z°(c, e ⊙ s) ≅ Z°(c, e) ⊙ L•(s ⊗ U)L) ; Z°(c, e) ◁ ℓ^ζ_s⁻¹ ; ζ_{c,e} ▷ [s] ; zigScalar⁻¹ ; Z(c ⊙ b′, a_{b′,e,s})`,
isomorphisms `Z°(c, e ⊙ s) ≅ Z(c ⊙ b′, b′ ⊙ (e ⊙ s))`, with `ℓ^ζ_s = bigSqBoxSwapZeta A s : [s] ≅ L•(s ⊗ U)L` (the swap through `ζ_A`),
`[s] = Cattrace.ScalarBox.scalarBox s`, `zigScalar = Cattrace.ScalarBox.zigScalar (c ⊙ b′) (b′ ⊙ e) s`.
Proof in words: `ζ_{c,e}` is "source half, `Θ`, sink half, two tensorators", and only the sink half
`zbSnk e` = (`braidNat (𝟙 A) e` inverted, then `ζ_A : b_{A,I} ⊙ L ≅ R`) and the tensorator `tensorLeftComp A b′ e` see the sink. At the
sink `e ⊙ s`: `braidNat (𝟙 A) (e ⊙ s)` is the pasting of `braidNat (𝟙 A) e` and `braidNat (𝟙 A) s` between the tensorators of `− ⊗ U_A` and
`U_A ⊗ −` (the composition axiom of the pseudonatural braiding, the landed `braidNat_comp`); `braidNat (𝟙 A) s` between `ζ_A⁻¹` and
`ζ_A` is the swap `ℓ^ζ_s` (its definition), the unit `1 ≅ L ⊙ L•` inserted by `bigSqZigTailScalarUp` is the one removed inside
`bigSqRunitInvBraid`, the pair `R• ⊙ R` inserted by `bigSqRunitInvBraid⁻¹` meets the unit `1 ≅ R ⊙ R•` of `zigScalar⁻¹` in the triangle
identity of the adjoint equivalence `R ⊣ R•`; the tensorators `tensorLeftComp A b′ e`, `tensorLeftComp A e s`,
`tensorLeftComp A (b′ ⊙ e) s`, `tensorLeftComp A b′ (e ⊙ s)` compose by the associativity of the tensorator of `U_A ⊗ −`; the cells that
do not see the sink commute with the rest by the interchange law.
Syllepsis: `ν_{A',A}⁻¹` once on each side (inside `ζ`: `zbTheta`). -/
def ZigzagBraidedScalarTail (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) : Prop :=
  Cattrace.ZigzagBraided.zigzagBraided c (e ≫ s) =
    bigSqZigTailScalarUp c e s ≪≫
      whiskerLeftIso (MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e) (bigSqBoxSwapZeta A s).symm ≪≫
      whiskerRightIso (Cattrace.ZigzagBraided.zigzagBraided c e) (Cattrace.ScalarBox.scalarBox (X := A) s) ≪≫
      (Cattrace.ScalarBox.zigScalar (c ≫ braid A' A) (braid A' A ≫ e) s).symm ≪≫
      Cattrace.ZigzagBraided.zbLoMapSnkIso (c ≫ braid A' A) (α_ (braid A' A) e s)

end

end TwoDualizableData

end Cattrace
