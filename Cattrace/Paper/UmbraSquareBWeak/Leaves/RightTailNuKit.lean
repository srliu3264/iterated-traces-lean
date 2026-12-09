import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNatural
import Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNaturalProof
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# Naturality lemmas for the reduction of the right tail frame: the scalar box, the tail of the sink, the inverse opening

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02). Statements on cells of events; no dualizable datum.

* `Cattrace.ScalarBox.scBox_natural_right c e s f (ξ : g ⟶ g')` — `Cattrace.ScalarBox.scBox c e s f g` (`Cattrace.Bicategory.Monoidal.ScalarBox`), which carries
  the scalar box `Cattrace.ScalarBox.scalarBox s` out of the box `f ⊙ [s] ⊙ g` of the lower shadow word, is natural in the part `g` of the box BEHIND
  the scalar box: `shLoMap c e (f ◁ (scalarBox s ◁ ξ)) ≫ (scBox c e s f g').hom = (scBox c e s f g).hom ≫ shLoMap c e (f ◁ ξ) ▷ s`.
* `ShadowEvents.shTailIso_natural_box dR s (θ : X ⟶ X')` — `dR.shTailIso s X` (`Cattrace.Paper.UmbraSquareBWeak.LeftHalf`), which
  reads a scalar `s` at the tail of the sink behind the shadow word (associators only), is natural in the 2-cell of the box:
  `(dR.withSink (dR.ev ≫ s)).shMap θ ≫ (dR.shTailIso s X').hom = (dR.shTailIso s X).hom ≫ dR.shMap θ ▷ s`.
* `ShadowEventsUpper.nuOpen_inv_shMap d (φ : f ⟶ f')` — the naturality of the opening `nuOpen` in the box, solved for the inverse
  openings: `(d.nuOpen f).inv ≫ d.shMap φ = d.braided.shMap φ ≫ (d.nuOpen f').inv`.
* `box_insert_remove_abs` — a formal lemma over an arbitrary bicategory (Mathlib only): if a cell `mU` inserts an invertible
  `tri : 𝟙 ≅ T` behind a 1-cell and continues with `mF`, then `mU` followed by the removal of the next `T` by `tri⁻¹` is `mF` on the
  `T` at hand.

**The class.** The three statements about the monoidal bicategory bind `SymmetricMonoidalBicategoryWeak`.

**Proof.** `scBox_natural_right`: `Cattrace.ScalarBox.scalarBoxNat_natural₂` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit`), the
naturality of one associator, `Cattrace.ScalarBox.shLoMap_comp` and `Cattrace.ScalarBox.scBoxEnd_natural` (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`), after
unfolding `scBox`. `shTailIso_natural_box`: unfolding `shTailIso`, `shMap`, then re-bracketing and interchange by the tactic
`bicategory`. `nuOpen_inv_shMap`: `nuOpen_natural_box` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNaturalProof`).

**Source.** No document states them; they are used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuFrameReduction`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

/-- Formal: `mU = (insert △) ; mF`; then `mU` followed by the removal of the next `T` is `mF` on the `T` at hand. -/
theorem box_insert_remove_abs {C : Type u} [Bicategory.{w, v} C] {a : C} {P TG T N box : a ⟶ a} {mF : TG ≫ T ⟶ box}
    {mU : TG ⟶ box} {tri : 𝟙 a ≅ T} (hU : mU = (ρ_ TG).inv ≫ TG ◁ tri.hom ≫ mF) :
    (α_ P TG (T ≫ N)).hom ≫ P ◁ ((α_ TG T N).inv ≫ mF ▷ N) =
      (P ◁ mU) ▷ (T ≫ N) ≫ (α_ P box (T ≫ N)).hom ≫ P ◁ (box ◁ (tri.inv ▷ N ≫ (λ_ N).hom)) := by
  have hex1 : mF ▷ (T ≫ N) ≫ box ◁ (tri.inv ▷ N ≫ (λ_ N).hom) =
      (TG ≫ T) ◁ (tri.inv ▷ N ≫ (λ_ N).hom) ≫ mF ▷ N := by
    rw [whisker_exchange]
  have hex2 : tri.hom ▷ (T ≫ N) ≫ T ◁ (tri.inv ▷ N ≫ (λ_ N).hom) =
      𝟙 a ◁ (tri.inv ▷ N ≫ (λ_ N).hom) ≫ tri.hom ▷ N := by
    rw [whisker_exchange]
  have hc : tri.inv ▷ N ≫ tri.hom ▷ N = 𝟙 _ := by rw [inv_hom_whiskerRight]
  rw [hU]
  symm
  calc _ = 𝟙 _ ⊗≫ P ◁ (TG ◁ tri.hom ▷ (T ≫ N)) ⊗≫ P ◁ (mF ▷ (T ≫ N) ≫ box ◁ (tri.inv ▷ N ≫ (λ_ N).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (TG ◁ (tri.hom ▷ (T ≫ N) ≫ T ◁ (tri.inv ▷ N ≫ (λ_ N).hom))) ⊗≫ P ◁ (mF ▷ N) ⊗≫ 𝟙 _ := by
        rw [hex1]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (TG ◁ (tri.inv ▷ N ≫ tri.hom ▷ N)) ⊗≫ P ◁ (mF ▷ N) ⊗≫ 𝟙 _ := by
        rw [hex2]; bicategory
    _ = _ := by
        rw [hc]; bicategory

end Cattrace

namespace Cattrace.ScalarBox

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `scBox` is natural in the box BEHIND the scalar box. -/
theorem scBox_natural_right {S S' X : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B)
    (f : S ⟶ X) {g g' : X ⟶ S} (ξ : g ⟶ g') :
    shLoMap c e (f ◁ (scalarBox s ◁ ξ)) ≫ (scBox c e s f g').hom = (scBox c e s f g).hom ≫ shLoMap c e (f ◁ ξ) ▷ s := by
  have hbox : f ◁ (scalarBox s ◁ ξ) ≫ (f ◁ (scalarBoxNat g' s).hom ≫ (α_ f g' (scalarBox s)).inv) =
      (f ◁ (scalarBoxNat g s).hom ≫ (α_ f g (scalarBox s)).inv) ≫ (f ◁ ξ) ▷ scalarBox s := by
    rw [← Category.assoc, ← whiskerLeft_comp, scalarBoxNat_natural₂, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle, ← Category.assoc]
  unfold scBox
  simp only [Iso.trans_hom, shLoMapIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← shLoMap_comp, hbox, shLoMap_comp, Category.assoc, scBoxEnd_natural, Category.assoc]

end Cattrace.ScalarBox

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B}

/-- `shTailIso` is natural in the box. -/
theorem shTailIso_natural_box (dR : ShadowEvents R) (s : unitObj B ⟶ unitObj B) {X X' : R ⟶ R} (θ : X ⟶ X') :
    (dR.withSink (dR.ev ≫ s)).shMap θ ≫ (dR.shTailIso s X').hom = (dR.shTailIso s X).hom ≫ dR.shMap θ ▷ s := by
  simp only [shTailIso, shMap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

end ShadowEvents

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- `nuOpen_natural_box`, solved for the inverse openings: `nuOpen(f)⁻¹ ; Sh°_d(φ) = Sh_{d^b}(φ) ; nuOpen(f′)⁻¹`. -/
theorem nuOpen_inv_shMap (d : ShadowEventsUpper A) {f f' : A ⟶ A} (φ : f ⟶ f') :
    (d.nuOpen f).inv ≫ d.shMap φ = d.braided.shMap φ ≫ (d.nuOpen f').inv := by
  have h : d.shMap φ ≫ (d.nuOpen f').hom = (d.nuOpen f).hom ≫ d.braided.shMap φ := nuOpen_natural_box d φ
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

end ShadowEventsUpper

end Cattrace
