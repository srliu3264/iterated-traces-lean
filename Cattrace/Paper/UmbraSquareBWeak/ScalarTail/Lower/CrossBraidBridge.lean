import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAMain
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBMain
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The right scalar box across the braiding, from ONE unit statement: `scalarBoxCrossBraid_of_runit`

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand S1W, 2026-12-02, on the design of hand S1V). Generic at two 0-cells
`A`, `A'` and a scalar `s : I ⟶ I`: no datum, no syllepsis cell, no triangle 2-cell of a duality.

The proposition `ScalarBoxCrossBraid A A' s` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`; the declaration docstrings
call it (Ξ)) says that the right scalar box `[s]_R` riding on `A` across the braiding `b_{A,A'}`, read to the right of both strands and
swapped to their left, is the box swapped to the left of `A` first, read to the left of both strands and carried through the
braiding by the centrality of the left box `[s]_L`. `I` is the unit 0-cell, `U_W` the identity 1-cell, `a•` the inverse associator,
`R_W` the right unitor.

* `scalarBoxCrossBraid_of_runit A A' s : BraidNatRunitWeak A A' → BigSqBoxSwapStrand (braid A A') s → ScalarBoxCrossBraid A A' s` — THE
  BRIDGE. Its two hypotheses: the proposition `BraidNatRunitWeak A A'` of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` (the
  pseudonaturality square of the braiding at the right unitor of its first variable is its split chain; (Ξ₁) in the declaration
  docstrings), at the one pair `(A, A')`; and `BigSqBoxSwapStrand (braid A A') s` of
  `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions` (the swap `bigSqBoxSwap` is natural in the strand: it intertwines the
  centralities of the right and of the left box at a 1-cell; (c4) in the declaration docstrings), at the 1-cell `b_{A,A'}`. The
  proposition `BraidUnitUTensorWeak` is not a hypothesis.
* `crossBridge_assembly` — the assembly in any bicategory, one letter per cell: from `hA` (the box across the crossing `b`, then `TL`,
  is a helper cell `KRw` followed by the centrality `cR`, whiskered by `r`; (A-w) in the declaration docstrings), `h4`
  (`ℓ₁ ▷ b ; cL = cR ; b ◁ ℓ₂`: the swap intertwines the centralities), `hB` (`KRw ; r ◁ ℓ₁ = r ◁ (ℓ₀ ; LTR)`, whiskered by `P`; (B-w) in
  the declaration docstrings) and the injectivity of the whiskerings by `P` and by `r` (`hP`, `hr`):
  `bn ; b ◁ TL ; b ◁ ℓ₂ = (ℓ₀ ; LTR) ▷ b ; cL`.
* `assocInv_braid_whiskerLeft_injective A A'` — whiskering on the left by `a•_{I,A,A'} ⊙ (b_{I,A} ⊗ U_{A'})` is injective on 2-cells.

**The class.** `crossBridge_assembly` holds in any bicategory; the other two are typed over and bind
`SymmetricMonoidalBicategoryWeak` (the class of the two propositions of the scalar boxes).

**Proof.** `scalarBoxCrossBraid_of_runit` is `crossBridge_assembly` at: `crossBraidA A A' s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAMain`; it takes the first hypothesis) for `hA`; the second hypothesis,
unfolded, for `h4`; `crossBraidB A A' s` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBMain`; no hypothesis) for `hB`;
`assocInv_braid_whiskerLeft_injective` for `hP`; and, for `hr`, `whiskerLeft_injective_of_counit`
(`Cattrace.Bicategory.VerticalMate`) at the counit of `R_A` under `− ⊗ U_{A'}`. `assocInv_braid_whiskerLeft_injective` is
`whiskerLeft_injective_of_counit` twice: at the unit of the associator and at the counit `braidCounit I A`
(`Cattrace.Bicategory.Monoidal.Weak.Braided`) under `− ⊗ U_{A'}`. The assembly is coherence of the bicategory and the three hypotheses.

**Source.** No document states it; the statement is the proposition of
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`, unchanged.

**The consumer.** `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapClosing` takes `scalarBoxCrossBraid_of_runit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **The assembly of the bridge, abstractly** (any bicategory): (A-w) `hA`, (c4) at the crossing `h4`, (B-w) `hB`, and the two
cancellations `hP`, `hr`. -/
theorem crossBridge_assembly {C : Type u} [Bicategory.{w, v} C] {o x a y : C} {P : o ⟶ x} {r : x ⟶ a} {b : a ⟶ y}
    {Bx BxL S₁ SL₁ : a ⟶ a} {Q S₂ SL₂ : y ⟶ y}
    (bn : Bx ≫ b ≅ b ≫ Q) (TL : Q ≅ S₂) (ℓ₂ : S₂ ⟶ SL₂) (KRw : r ≫ Bx ≅ r ≫ S₁) (cR : S₁ ≫ b ≅ b ≫ S₂) (ℓ₁ : S₁ ⟶ SL₁)
    (cL : SL₁ ≫ b ≅ b ≫ SL₂) (ℓ₀ : Bx ⟶ BxL) (LTR : BxL ≅ SL₁)
    (hA : r ◁ bn.hom ≫ (α_ r b Q).inv ≫ (r ≫ b) ◁ TL.hom ≫ (α_ r b S₂).hom =
      (α_ r Bx b).inv ≫ KRw.hom ▷ b ≫ (α_ r S₁ b).hom ≫ r ◁ cR.hom)
    (h4 : ℓ₁ ▷ b ≫ cL.hom = cR.hom ≫ b ◁ ℓ₂)
    (hB : P ◁ (KRw.hom ≫ r ◁ ℓ₁) = P ◁ (r ◁ (ℓ₀ ≫ LTR.hom)))
    (hP : ∀ θ₁ θ₂ : r ≫ Bx ⟶ r ≫ SL₁, P ◁ θ₁ = P ◁ θ₂ → θ₁ = θ₂)
    (hr : ∀ θ₁ θ₂ : Bx ≫ b ⟶ b ≫ SL₂, r ◁ θ₁ = r ◁ θ₂ → θ₁ = θ₂) :
    bn.hom ≫ b ◁ TL.hom ≫ b ◁ ℓ₂ = (ℓ₀ ≫ LTR.hom) ▷ b ≫ cL.hom := by
  have hB' : KRw.hom ≫ r ◁ ℓ₁ = r ◁ (ℓ₀ ≫ LTR.hom) := hP _ _ hB
  apply hr
  calc r ◁ (bn.hom ≫ b ◁ TL.hom ≫ b ◁ ℓ₂)
      = (r ◁ bn.hom ≫ (α_ r b Q).inv ≫ (r ≫ b) ◁ TL.hom ≫ (α_ r b S₂).hom) ≫ r ◁ (b ◁ ℓ₂) := by
        bicategory
    _ = ((α_ r Bx b).inv ≫ KRw.hom ▷ b ≫ (α_ r S₁ b).hom ≫ r ◁ cR.hom) ≫ r ◁ (b ◁ ℓ₂) := by
        rw [hA]
    _ = (α_ r Bx b).inv ≫ KRw.hom ▷ b ≫ (α_ r S₁ b).hom ≫ r ◁ (cR.hom ≫ b ◁ ℓ₂) := by
        bicategory
    _ = (α_ r Bx b).inv ≫ KRw.hom ▷ b ≫ (α_ r S₁ b).hom ≫ r ◁ (ℓ₁ ▷ b ≫ cL.hom) := by
        rw [h4]
    _ = (α_ r Bx b).inv ≫ (KRw.hom ≫ r ◁ ℓ₁) ▷ b ≫ (α_ r SL₁ b).hom ≫ r ◁ cL.hom := by
        bicategory
    _ = (α_ r Bx b).inv ≫ (r ◁ (ℓ₀ ≫ LTR.hom)) ▷ b ≫ (α_ r SL₁ b).hom ≫ r ◁ cL.hom := by
        rw [hB']
    _ = r ◁ ((ℓ₀ ≫ LTR.hom) ▷ b ≫ cL.hom) := by
        bicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Whiskering by the equivalence 1-cell `a•_{I,A,A'} ⊙ (b_{I,A} ⊗ U_{A'})` is injective on 2-cells (the unit of `a`, the counit of
`b_{I,A}` under `− ⊗ U_{A'}`). -/
theorem assocInv_braid_whiskerLeft_injective (A A' : B) {W : B} {g h : (A ⊗ unitObj B) ⊗ A' ⟶ W} {θ₁ θ₂ : g ⟶ h}
    (H : (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A')) ◁ θ₁ =
      (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A')) ◁ θ₂) : θ₁ = θ₂ := by
  rw [comp_whiskerLeft, comp_whiskerLeft, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at H
  exact whiskerLeft_injective_of_counit (whiskerRightEquivCounit (braidCounit (unitObj B) A) A')
    (whiskerLeft_injective_of_counit (assocUnit (unitObj B) A A').symm H)

/-- **THE BRIDGE**: the box statement (Ξ) from the unit leaf (Ξ₁) at `(A, A')` and the formal region (c4) at `b_{A,A'}`. -/
theorem scalarBoxCrossBraid_of_runit (A A' : B) (s : unitObj B ⟶ unitObj B) (h₁ : BraidNatRunitWeak A A')
    (h₄ : BigSqBoxSwapStrand (braid A A') s) : ScalarBoxCrossBraid A A' s := by
  unfold ScalarBoxCrossBraid
  unfold BigSqBoxSwapStrand at h₄
  exact crossBridge_assembly _ _ _ _ _ _ _ _ _ (crossBraidA A A' s h₁) h₄ (crossBraidB A A' s)
    (fun _ _ H => assocInv_braid_whiskerLeft_injective A A' H)
    (fun _ _ H => whiskerLeft_injective_of_counit (whiskerRightEquivCounit (Cattrace.ScalarBox.rCounit A) A') H)

end TwoDualizableData

end Cattrace
