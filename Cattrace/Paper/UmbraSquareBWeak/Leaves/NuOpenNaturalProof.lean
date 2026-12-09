import Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The opening `nuOpen` is natural in the 2-cell of its box

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). `d : ShadowEventsUpper A` are upper events and `f f'`
boxes.

* `ShadowEventsUpper.nuOpen_natural_box d (φ : f ⟶ f') : NuOpenNaturalBox d φ` — the proposition of
  `Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNatural`, unchanged:
  `d.shMap φ ≫ (d.nuOpen f').hom = (d.nuOpen f).hom ≫ d.braided.shMap φ`.
* `ShadowEventsUpper.nuOpen_natural_iso d (θ : f ≅ f')` — the same square for an isomorphism of boxes, as an equation of isomorphisms:
  `d.shMapIso θ ≪≫ d.nuOpen f' = d.nuOpen f ≪≫ d.braided.shMapIso θ`.
* `ShadowEventsUpper.nuOpen_inv_shMap_nuOpen d φ` — the square solved for the lower word:
  `(d.nuOpen f).inv ≫ d.shMap φ ≫ (d.nuOpen f').hom = d.braided.shMap φ`.
* `ShadowEventsUpper.nuOpen_natural_box_abs` — the formal lemma over an arbitrary bicategory (Mathlib only): a 2-cell `m` of the third factor of
  a word against a 2-cell `W` of its tail, under two left whiskerings and one associator.

**The class.** The statements about `d` bind `SymmetricMonoidalBicategoryWeak`; no law of the monoidal structure is used.

**Proof.** `nuOpen_natural_box` is `nuOpen_natural_box_abs` at `m = φ ⊗ 1`, the 2-cell of the box, and `W` the cell "left unitor inverted,
`ν_{A,A'}⁻¹` whiskered by the sink, one associator" behind the box: one interchange (`whisker_exchange`) and the naturality of one
associator (`associator_inv_naturality_right`). The other two follow from it (`Iso.ext`; `Iso.inv_hom_id_assoc`).

**Source.** No document states it; `nuOpen_natural_box` is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.MidTargetFrame` and
`Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuKit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- The interchange behind `nuOpen_natural_box` (any bicategory): a 2-cell `m` of the third factor of a word against a 2-cell `W` of
its tail, under two left whiskerings and one associator. -/
theorem nuOpen_natural_box_abs {B' : Type u} [Bicategory.{w, v} B'] {a b c d e : B'} (c0 : a ⟶ b) (b' : b ⟶ c)
    {f f' : c ⟶ d} (m : f ⟶ f') {x y : d ⟶ e} (W : x ⟶ y) :
    c0 ◁ (b' ◁ (m ▷ x)) ≫ c0 ◁ (b' ◁ (f' ◁ W)) ≫ (α_ c0 b' (f' ≫ y)).inv =
      (c0 ◁ (b' ◁ (f ◁ W)) ≫ (α_ c0 b' (f ≫ y)).inv) ≫ (c0 ≫ b') ◁ (m ▷ y) := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← whisker_exchange, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, Category.assoc, associator_inv_naturality_right]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **`nuOpen` is natural in the 2-cell of its box**: `Sh°_d(φ) ; nuOpen(f') = nuOpen(f) ; Sh_{d^b}(φ)` for raw upper events `d` and
every 2-cell `φ : f ⟹ f'`. Steps: `whisker_exchange` (`φ ⊗ 1` on the box against `W = λ⁻¹ ; ν⁻¹ ▷ E' ; a` behind it),
`associator_inv_naturality_right`. -/
theorem nuOpen_natural_box (d : ShadowEventsUpper A) {f f' : A ⟶ A} (φ : f ⟶ f') : NuOpenNaturalBox d φ :=
  nuOpen_natural_box_abs d.coev (braid d.dual A) (f := f ⊗ₘ 𝟙 d.dual) (f' := f' ⊗ₘ 𝟙 d.dual)
    ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 d.dual)))
    ((λ_ d.ev).symm ≪≫ whiskerRightIso (syllepsis A d.dual).symm d.ev ≪≫ α_ (braid A d.dual) (braid d.dual A) d.ev).hom

/-- `nuOpen_natural_box` on an isomorphism of boxes, as an equation of isomorphisms: `Sh°_d(θ) ; nuOpen(f') = nuOpen(f) ; Sh_{d^b}(θ)`. -/
theorem nuOpen_natural_iso (d : ShadowEventsUpper A) {f f' : A ⟶ A} (θ : f ≅ f') :
    d.shMapIso θ ≪≫ d.nuOpen f' = d.nuOpen f ≪≫ d.braided.shMapIso θ :=
  Iso.ext (nuOpen_natural_box d θ.hom)

/-- `nuOpen_natural_box` solved for the lower word: `nuOpen(f)⁻¹ ; Sh°_d(φ) ; nuOpen(f') = Sh_{d^b}(φ)`. -/
theorem nuOpen_inv_shMap_nuOpen (d : ShadowEventsUpper A) {f f' : A ⟶ A} (φ : f ⟶ f') :
    (d.nuOpen f).inv ≫ d.shMap φ ≫ (d.nuOpen f').hom = d.braided.shMap φ := by
  rw [show d.shMap φ ≫ (d.nuOpen f').hom = (d.nuOpen f).hom ≫ d.braided.shMap φ from nuOpen_natural_box d φ,
    Iso.inv_hom_id_assoc]

end ShadowEventsUpper

end Cattrace
