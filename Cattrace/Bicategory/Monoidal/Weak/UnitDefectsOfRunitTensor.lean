import Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects
import Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefectForms
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The unit-syllepsis product and one combined unit leaf make the other defect the identity

Seven theorems, proved, no `sorry` (proved by SHEAF G4 hand UQ, 2026-12-02). No unit statement is proved here: the product and the
combined leaf enter as HYPOTHESES. Generic in 0-cells and one 1-cell: no event occurs.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `R_W` the right unitor. The propositions and cells:

* the product `UnitSyllepsisProduct X Z` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`);
* the combined leaf (Ξ₁₂) `BraidNatRunitTensorWeak X Z` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`) and the mirror
  combined leaf (Ξ₃₅) `BraidNatLunitTensorWeak Z X` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta`);
* the `ζ`-defect at a tensor `unitZetaTensorDefect Z T` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`), a 2-automorphism of
  `R_{Z⊗T} ⊙ b_{Z,T}`, and the same defect read on the crossing, `unitZetaCrossingDefect Z T`
  (`Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects`), a 2-automorphism of `b_{Z,T}`, written `Δ_H(Z,T)`.

The theorems marked (i) and (ii) in the declaration docstrings, and what follows from them:

* (i) `unitZetaTensorDefect_eq_refl_of_prod_of_runitTensor X Z : UnitSyllepsisProduct X Z → BraidNatRunitTensorWeak X Z →
  unitZetaTensorDefect Z X = Iso.refl _`. The product says that the two defects cancel along a carrier (`unitDefects_transport`,
  `unitDefectCarrier`); the leaf (Ξ₁₂) at `(X, Z)` makes the `u`-defect the identity (`unitUTensorDefect_eq_refl_of_runitTensor`); so the
  `ζ`-defect at `(Z, X)`, whiskered in front by `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X}`, is the identity, and the two whiskerings are cancelled:
  each of the two 1-cells has a quasi-inverse, by the syllepsis `ν_{Z,X}` under `U_I ⊗ −` and by the syllepsis `ν_{Z⊗X,I}`.
* `braidNatLunitTensor_of_prod_of_runitTensor X Z` — hence the mirror combined leaf (Ξ₃₅) at `(Z, X)` is a CONSEQUENCE of the product and
  (Ξ₁₂) at `(X, Z)` (by `braidNatLunitTensor_defect_form` of `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefectForms`).
* `unitZetaCrossingDefect_eq_refl_of_prod_of_runitTensor X Z` — and the defect on the crossing `b_{Z,X}` is the identity.
* (ii) `unitZetaCrossingDefect_natural Z f : UnitZetaTensorDefectNatural Z f → IsModif (braidNat (𝟙 Z) f) (braidNat (𝟙 Z) f)
  (unitZetaCrossingDefect Z T').hom (unitZetaCrossingDefect Z T).hom` — the modification fact of the defect on `R_{Z⊗T} ⊙ b_{Z,T}`
  (`Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural`) read on the crossing: the naturality square of the right unitor
  and the unitor itself are cancelled.
* `whiskerLeft_unitZetaCrossingDefect_of_natural Z c₀ f` — with (ii) at `f : T ⟶ T'` and the defect at `(Z, T)` the identity, the defect
  at `(Z, T')` is the identity behind every 1-cell of the form `c₀ ⊙ (U_Z ⊗ f)`: `(c₀ ⊙ (U_Z ⊗ f)) ◁ Δ_H(Z,T') = 𝟙`.
* In any bicategory: `whiskerLeft_eq_id_cancel` (whiskering on the left by a 1-cell `e` with `e' ⊙ e ≅ 𝟙` reflects identities) and
  `isModif_of_whiskerLeft_abs` (a modification of a pasted transformation, whiskered along such a 1-cell, is a modification of the
  second factor).

**The class.** The two abstract lemmas: any bicategory. (ii) and `whiskerLeft_unitZetaCrossingDefect_of_natural` are typed over
`BraidedMonoidalBicategoryHexStructWeak`; (i) and its two consequences over `SymmetricMonoidalBicategoryWeak`.

**Proof.** The landed `MonoidalBicategory.whiskerLeft_injective_of_counit` (`Cattrace.Bicategory.VerticalMate`) cancels the
whiskerings: at the counit of the right unitor for (ii) and for the defect on the crossing
(`runit_whiskerLeft_unitZetaCrossingDefect`), at `whiskerLeftEquivCounit` (`Cattrace.Bicategory.Monoidal.Struct`) of the syllepsis
`syllepsis Z X` and at the syllepsis `syllepsis (Z ⊗ X) (unitObj B)` for (i); one rewriting by the interchange law in
`isModif_of_whiskerLeft_abs`.

**Source.** No document states them; the defects belong to the treatment of the unit cells of the braiding in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Abstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- Whiskering on the left by a 1-cell `e` with `e' ≫ e ≅ 𝟙` reflects identities (the landed
`MonoidalBicategory.whiskerLeft_injective_of_counit` at `θ₂ = 𝟙`). -/
theorem whiskerLeft_eq_id_cancel {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {g : Y ⟶ W} (θ : g ⟶ g)
    (h : e ◁ θ = 𝟙 (e ≫ g)) : θ = 𝟙 g :=
  MonoidalBicategory.whiskerLeft_injective_of_counit ε (h.trans (Bicategory.whiskerLeft_id e g).symm)

/-- **A modification of a pasted transformation, whiskered along a 1-cell with a quasi-inverse, is a modification of the second
factor.** Letters: `rn : x ≫ r' ≅ r ≫ y₁` and `bn : y₁ ≫ b' ≅ b ≫ y` the two naturality squares (their pasting written out), `Δ'`, `Δ`
the 2-cells of `b'`, `b`; the hypothesis is the modification axiom for `r' ◁ Δ'`, `r ◁ Δ` at the pasted square. -/
theorem isModif_of_whiskerLeft_abs {a a' c c' d d' : C} {x : a ⟶ a'} {r' : a' ⟶ c'} {b' : c' ⟶ d'} {r : a ⟶ c}
    {y₁ : c ⟶ c'} {b : c ⟶ d} {y : d ⟶ d'} {e' : c ⟶ a} (ε : e' ≫ r ≅ 𝟙 c) (rn : x ≫ r' ≅ r ≫ y₁) (bn : y₁ ≫ b' ≅ b ≫ y)
    (Δ' : b' ⟶ b') (Δ : b ⟶ b)
    (h : x ◁ (r' ◁ Δ') ≫ (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ bn.hom ≫ (α_ r b y).inv =
      (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ bn.hom ≫ (α_ r b y).inv ≫ (r ◁ Δ) ▷ y) :
    IsModif bn bn Δ' Δ := by
  unfold IsModif
  have e1 : x ◁ (r' ◁ Δ') ≫ (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ bn.hom ≫ (α_ r b y).inv =
      (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ (y₁ ◁ Δ' ≫ bn.hom) ≫ (α_ r b y).inv := by
    calc x ◁ (r' ◁ Δ') ≫ (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ bn.hom ≫ (α_ r b y).inv
        = 𝟙 _ ⊗≫ ((x ≫ r') ◁ Δ' ≫ rn.hom ▷ b') ⊗≫ r ◁ bn.hom ⊗≫ 𝟙 ((r ≫ b) ≫ y) := by
          bicategory
      _ = 𝟙 _ ⊗≫ (rn.hom ▷ b' ≫ (r ≫ y₁) ◁ Δ') ⊗≫ r ◁ bn.hom ⊗≫ 𝟙 ((r ≫ b) ≫ y) := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  have e2 : (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ bn.hom ≫ (α_ r b y).inv ≫ (r ◁ Δ) ▷ y =
      (α_ x r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r y₁ b').hom ≫ r ◁ (bn.hom ≫ Δ ▷ y) ≫ (α_ r b y).inv := by
    bicategory
  rw [e1, e2] at h
  have h1 := (cancel_epi (α_ x r' b').inv).1 h
  have h2 := (cancel_epi (rn.hom ▷ b')).1 h1
  have h3 := (cancel_epi (α_ r y₁ b').hom).1 h2
  have h4 := (cancel_mono (α_ r b y).inv).1 h3
  exact MonoidalBicategory.whiskerLeft_injective_of_counit ε h4

end Abstract

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

section Natural

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **(ii) The `ζ`-defect on the crossing is a modification in its second variable**, from the modification fact for the defect on
`R_{Z⊗T} ⊙ b_{Z,T}`: `(U_Z ⊗ f) ◁ Δ_H(Z,T') ≫ b_{(U_Z, f)} = b_{(U_Z, f)} ≫ Δ_H(Z,T) ▷ (f ⊗ U_Z)`. -/
theorem unitZetaCrossingDefect_natural (Z : B) {T T' : B} (f : T ⟶ T') (h : UnitZetaTensorDefectNatural Z f) :
    IsModif (braidNat (𝟙 Z) f) (braidNat (𝟙 Z) f) (unitZetaCrossingDefect Z T').hom (unitZetaCrossingDefect Z T).hom := by
  have h' := (unitZetaTensorDefectNatural_iff Z f).1 h
  rw [← runit_whiskerLeft_unitZetaCrossingDefect Z T', ← runit_whiskerLeft_unitZetaCrossingDefect Z T] at h'
  refine isModif_of_whiskerLeft_abs (r := runit (Z ⊗ T)) (r' := runit (Z ⊗ T')) (e' := runitInv (Z ⊗ T))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (Z ⊗ T)) (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f) _ _ ?_
  simpa only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] using h'

/-- With the modification fact at `f : T ⟶ T'` and the defect at `(Z, T)` the identity, the defect at `(Z, T')` dies behind every
1-cell of the form `c₀ ⊙ (U_Z ⊗ f)`. -/
theorem whiskerLeft_unitZetaCrossingDefect_of_natural {Y : B} (Z : B) {T T' : B} (c₀ : Y ⟶ Z ⊗ T) (f : T ⟶ T')
    (hN : UnitZetaTensorDefectNatural Z f) (h0 : unitZetaCrossingDefect Z T = Iso.refl _) :
    (c₀ ≫ (𝟙 Z ⊗ₘ f)) ◁ (unitZetaCrossingDefect Z T').hom = 𝟙 _ := by
  have hm := unitZetaCrossingDefect_natural Z f hN
  unfold IsModif at hm
  rw [h0] at hm
  simp only [Iso.refl_hom, id_whiskerRight, Category.comp_id] at hm
  have h1 : (𝟙 Z ⊗ₘ f) ◁ (unitZetaCrossingDefect Z T').hom = 𝟙 _ := by
    apply (cancel_mono (braidNat (𝟙 Z) f).hom).1
    rw [hm, Category.id_comp]
  rw [Bicategory.comp_whiskerLeft, h1]
  simp only [Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

end Natural

section Leaf

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(i) THE HINGE: the product and the combined leaf (Ξ₁₂) at `(X, Z)` make the `ζ`-defect at `(Z, X)` the identity.** -/
theorem unitZetaTensorDefect_eq_refl_of_prod_of_runitTensor (X Z : B) (hP : UnitSyllepsisProduct X Z)
    (hL : BraidNatRunitTensorWeak X Z) : unitZetaTensorDefect Z X = Iso.refl _ := by
  have hT := unitDefects_transport X Z hP
  rw [unitUTensorDefect_eq_refl_of_runitTensor X Z hL] at hT
  simp only [Iso.refl_inv, id_whiskerRight, Category.comp_id] at hT
  have h1 : (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁ braid (unitObj B) (Z ⊗ X) ◁ (unitZetaTensorDefect Z X).hom = 𝟙 _ := by
    apply (cancel_mono (unitDefectCarrier X Z).hom).1
    rw [hT, Category.id_comp]
  have h2 := whiskerLeft_eq_id_cancel (whiskerLeftEquivCounit (unitObj B) (syllepsis Z X)) _ h1
  have h3 := whiskerLeft_eq_id_cancel (syllepsis (Z ⊗ X) (unitObj B)) _ h2
  exact Iso.ext h3

/-- The product and the combined leaf (Ξ₁₂) at `(X, Z)` give the mirror combined leaf (Ξ₃₅) at `(Z, X)`. -/
theorem braidNatLunitTensor_of_prod_of_runitTensor (X Z : B) (hP : UnitSyllepsisProduct X Z)
    (hL : BraidNatRunitTensorWeak X Z) : BraidNatLunitTensorWeak Z X := by
  unfold BraidNatLunitTensorWeak
  rw [braidNatLunitTensor_defect_form Z X]
  have hd : unitZetaTensorDefectAtLunitTensor Z X = Iso.refl _ := by
    unfold unitZetaTensorDefectAtLunitTensor
    rw [unitZetaTensorDefect_eq_refl_of_prod_of_runitTensor X Z hP hL]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Iso.hom_inv_id]
  rw [hd, Iso.refl_trans]

/-- The product and the combined leaf (Ξ₁₂) at `(X, Z)` make the `ζ`-defect on the crossing `b_{Z,X}` the identity. -/
theorem unitZetaCrossingDefect_eq_refl_of_prod_of_runitTensor (X Z : B) (hP : UnitSyllepsisProduct X Z)
    (hL : BraidNatRunitTensorWeak X Z) : unitZetaCrossingDefect Z X = Iso.refl _ := by
  apply Iso.ext
  have h := runit_whiskerLeft_unitZetaCrossingDefect Z X
  rw [unitZetaTensorDefect_eq_refl_of_prod_of_runitTensor X Z hP hL] at h
  exact whiskerLeft_eq_id_cancel (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (Z ⊗ X)) _ h

end Leaf

end

end BraidedMonoidalBicategory

end Cattrace
