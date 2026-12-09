import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The braiding at the right unitor against the unit cell `u` at a tensor, with the common block cancelled

One chain, one named PROPOSITION (stated, not proved in this module) and three formal implications, with the abstract cancellation
they rest on; no `sorry` (typed and proved by SHEAF G4 hand S1V, 2026-12-02). Generic at two 0-cells `X`, `Z`: no datum, no
syllepsis cell, no triangle 2-cell of a duality.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W`, `R_W` the
unitors, `u_W : b_{I,W} ⊙ R_W ≅ L_W` the unit cell `braidUnitUIso W`, `R̂ = hexRVar₁`, `Ŝ = hexSVar₁` the variations of the two hexagon
modifications. The module `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` states two propositions, each "a cell is its split
chain":

* (Ξ₁) `BraidNatRunitWeak X Z : braidNat (runit X) (𝟙 Z) = braidNatRunitSplitW X Z` — the pseudonaturality square of the braiding at the
  right unitor of its first variable;
* (Ξ₂) `BraidUnitUTensorWeak X Z : braidUnitUIso (X ⊗ Z) = braidUnitUSplitW X Z` — the unit cell `u` at a tensor object.

At the same pair `(X, Z)` both split chains hold the same block of three cells
`K_{X,Z} : R_X ⊗ U_Z ≅ a_{X,I,Z} ⊙ (U_X ⊗ b_{I,Z}) ⊙ a•_{X,Z,I} ⊙ R_{X⊗Z}` (`middleTwoUnitor X Z`; `U_X ⊗ u_Z⁻¹`; the 2-unitor of `R` at `(X, Z)` solved
along the associator, inverted): the chain of (Ξ₁) begins with `K`, the chain of (Ξ₂) holds `K⁻¹` as its second to fourth cells.
Composing the two statements cancels the block.

* `braidNatRunitTensorSplitW X Z` — THE COMBINED CHAIN, seven cells, 2-cells
  `(a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)) ⊙ ((R_X ⊗ U_Z) ⊙ b_{X,Z}) ⟹ (a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)) ⊙ (b_{X⊗I,Z} ⊙ (U_Z ⊗ R_X))`:
  `u_X ⊗ U_Z` (`trComp₂₁ (braidUnitUIso X) Z`) merges `(b_{I,X} ⊗ U_Z) ⊙ (R_X ⊗ U_Z)` into `L_X ⊗ U_Z`; the 2-unitor of `L` solved along the
  associator (`varTgtFirst (assocCounit I X Z) (leftTwoUnitor X Z)`) turns `a•_{I,X,Z} ⊙ (L_X ⊗ U_Z)` into `L_{X⊗Z}`; `u_{X⊗Z}⁻¹` splits it into
  `b_{I,X⊗Z} ⊙ R_{X⊗Z}`; `R̂(I,X,Z)` opens `b_{I,X⊗Z}` into five letters; the inverse of the pseudonaturality square of `R` at the crossing
  (`runitNat (braid X Z)`) moves `R` past `b_{X,Z}`; `rightTwoUnitor Z X` splits `R_{Z⊗X}` into `a_{Z,X,I} ⊙ (U_Z ⊗ R_X)`; `Ŝ(X,I,Z)⁻¹` closes
  five letters into `b_{X⊗I,Z}`. The cells `middleTwoUnitor X Z`, `u_Z` and the 2-unitor of `R` at `(X, Z)` do not occur.
* (Ξ₁₂) `BraidNatRunitTensorWeak X Z` — the proposition: the square `braidNat (runit X) (𝟙 Z)`, whiskered on the left by
  `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`, is `braidNatRunitTensorSplitW X Z`.
* `braidNatRunitTensor_of_pair X Z : BraidNatRunitWeak X Z → BraidUnitUTensorWeak X Z → BraidNatRunitTensorWeak X Z`.
* `braidNatRunit_whiskered_of_tensor X Z` — from (Ξ₁₂) and (Ξ₂): the statement (Ξ₁) whiskered on the left by
  `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`.
* `braidUnitUTensor_whiskered_of_tensor X Z` — from (Ξ₁₂) and (Ξ₁): the statement (Ξ₂), inverted, whiskered on the right by `b_{X,Z}`.
* `tlComp₁₂_symm_eq X h` — `tlComp₁₂ X h.symm = (tlComp₂₁ X h).symm` (by `rfl`): the two middle cells of the block are inverse to each
  other.
* In any bicategory: `braidNatRunit_braidUnitU_combine` (a square `n` with its chain `K ; n₄⁻¹ ; ρ ; S⁻¹` and a cell `U` with its chain
  `Rh ; K⁻¹ ; w ; lam` give `(p₁ ⊙ p₂) ◁ n` as the chain without the block); `braidNatRunit_braidUnitU_combine_cancel` (the converse: from the chain of
  `n` and the combined statement, `U⁻¹ ▷ bb` is its chain whiskered); `bicategoricalIsoComp_left_cancel`,
  `bicategoricalIsoComp_right_cancel` (a first, a last factor of `≪⊗≫` cancels).

**The class.** The chain and the proposition are typed over `BraidedMonoidalBicategoryHexStructWeak` (the braiding with its two
hexagon modifications); the three implications bind that class and use none of its axioms. The four abstract lemmas hold in any
bicategory.

**Proof.** `braidNatRunit_braidUnitU_combine` is coherence of the bicategory and three cancellations of an isomorphism against its inverse; the
implications unfold the definitions of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` (`BraidNatRunitWeak`,
`braidNatRunitSplitW`, `BraidUnitUTensorWeak`, `braidUnitUSplitW`) and apply it with `tlComp₁₂_symm_eq`. The cells are
`braidUnitUIso` (`Cattrace.Bicategory.Monoidal.BraidingUnit`), `trComp₂₁`, `tlComp₁₂`, `tlComp₂₁`
(`Cattrace.Bicategory.Monoidal.NecklaceMoves`), `hexRVar₁`, `hexSVar₁` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), `varTgtFirst`,
`runitNat` (`Cattrace.Bicategory.Monoidal.Struct`) and the 2-unitors of the class `MonoidalBicategoryWeak`
(`Cattrace.Bicategory.Monoidal.Weak.Basic`).

**Source.** No document states it; it is the composite of the two propositions above. The library proves both over
`BraidedMonoidalBicategoryWeak` — `braidNat_runit_weak` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.Runit`) and
`braidUnitU_tensor_weak` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.UTensor`); this module does not import them.

**The consumer.** The closing of the bridge of the weak big square (a later module) takes `braidNatRunitTensor_of_pair` at the pairs of a
datum and its dual; a later module has the mirror of `braidNatRunit_braidUnitU_combine` for the unit cell `ζ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### The abstract cancellation (any bicategory) -/

/-- **`K ≫ K⁻¹ = 𝟙`, abstractly.** Letters: `n` the square at the right unitor with its chain `h₁` (first three cells `μ`, `k₂'`, `k₃⁻¹`
= the block `K`, then `n₄⁻¹`, `ρ`, `S⁻¹`); `U` the unit cell at the tensor with its chain `h₂` (`Rh`, then `k₃`, `k₂`, `μ⁻¹` = `K⁻¹`, then
`w`, `lam`); `hk` says that the two middle cells of the block are inverse to each other. Conclusion: the square whiskered by `p₁ ≫ p₂`
is the chain without the block. -/
theorem braidNatRunit_braidUnitU_combine {C : Type u} [Bicategory.{w, v} C] {o₀ o₁ x y t x₁ x₂ x₃ t₂ t₃ : C}
    {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ x} {r : x ⟶ y} {bb : y ⟶ t} {a₁ : x ⟶ x₁} {l : x₁ ⟶ y} {c : x₁ ⟶ x₂} {d : x₂ ⟶ y}
    {a₂ : x₂ ⟶ x₃} {R' : x₃ ⟶ y} {bU : x₃ ⟶ t₃} {R'' : t₃ ⟶ t} {a₃ : t₃ ⟶ t₂} {g : t₂ ⟶ t} {Bx : x ⟶ t₂}
    {q : o₁ ⟶ y} {L' : o₀ ⟶ y} {β : o₀ ⟶ x₃}
    {μ : r ≅ a₁ ≫ l} {k₂' : l ≅ c ≫ d} {k₂ : c ≫ d ≅ l} {k₃ : a₂ ≫ R' ≅ d} {n₄ : bU ≫ R'' ≅ R' ≫ bb} {ρ : R'' ≅ a₃ ≫ g}
    {S : Bx ≅ a₁ ≫ c ≫ a₂ ≫ bU ≫ a₃} {Rh : β ≅ p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂} {w : p₂ ≫ r ≅ q} {lam : p₁ ≫ q ≅ L'}
    {n : r ≫ bb ≅ Bx ≫ g} {U : β ≫ R' ≅ L'}
    (hk : k₂' = k₂.symm)
    (h₁ : n = whiskerRightIso μ bb ≪⊗≫ whiskerLeftIso a₁ (whiskerRightIso k₂' bb) ≪⊗≫
      whiskerLeftIso (a₁ ≫ c) (whiskerRightIso k₃.symm bb) ≪⊗≫ whiskerLeftIso (a₁ ≫ c ≫ a₂) n₄.symm ≪⊗≫
      whiskerLeftIso (a₁ ≫ c ≫ a₂ ≫ bU) ρ ≪⊗≫ whiskerRightIso S.symm g)
    (h₂ : U = whiskerRightIso Rh R' ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c) k₃ ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁) k₂ ≪⊗≫
      whiskerLeftIso (p₁ ≫ p₂) μ.symm ≪⊗≫ whiskerLeftIso p₁ w ≪⊗≫ lam) :
    whiskerLeftIso (p₁ ≫ p₂) n =
      Iso.refl ((p₁ ≫ p₂) ≫ (r ≫ bb)) ≪⊗≫ whiskerLeftIso p₁ (whiskerRightIso w bb) ≪⊗≫ whiskerRightIso lam bb ≪⊗≫
        whiskerRightIso U.symm bb ≪⊗≫ whiskerRightIso Rh (R' ≫ bb) ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) n₄.symm ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) ρ ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂) (whiskerRightIso S.symm g) ≪⊗≫ Iso.refl ((p₁ ≫ p₂) ≫ (Bx ≫ g)) := by
  subst hk h₁ h₂
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
  symm
  calc _ = 𝟙 _ ⊗≫ p₁ ◁ (w.hom ▷ bb) ⊗≫ (lam.hom ≫ lam.inv) ▷ bb ⊗≫ p₁ ◁ (w.inv ▷ bb) ⊗≫ (p₁ ≫ p₂) ◁ (μ.hom ▷ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁) ◁ (k₂.inv ▷ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁ ≫ c) ◁ (k₃.inv ▷ bb) ⊗≫
          (Rh.inv ≫ Rh.hom) ▷ (R' ≫ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) ◁ n₄.inv ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) ◁ ρ.hom ⊗≫ (p₁ ≫ p₂) ◁ (S.inv ▷ g) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (Bx ≫ g)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ p₁ ◁ ((w.hom ≫ w.inv) ▷ bb) ⊗≫ (p₁ ≫ p₂) ◁ (μ.hom ▷ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁) ◁ (k₂.inv ▷ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁ ≫ c) ◁ (k₃.inv ▷ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) ◁ n₄.inv ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) ◁ ρ.hom ⊗≫ (p₁ ≫ p₂) ◁ (S.inv ▷ g) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (Bx ≫ g)) := by
        rw [Iso.hom_inv_id, Iso.inv_hom_id]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- Cancellation of a first factor of `≪⊗≫`. -/
theorem bicategoricalIsoComp_left_cancel {C : Type u} [Bicategory.{w, v} C] {a b : C} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] (A : f ≅ g) {V V' : h ≅ i} (H : A ≪⊗≫ V = A ≪⊗≫ V') : V = V' := by
  apply Iso.ext
  have H' := congrArg Iso.hom H
  simpa only [bicategoricalIsoComp, Iso.trans_hom, Iso.cancel_iso_hom_left] using H'

/-- Cancellation of a last factor of `≪⊗≫`. -/
theorem bicategoricalIsoComp_right_cancel {C : Type u} [Bicategory.{w, v} C] {a b : C} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] {V V' : f ≅ g} (T : h ≅ i) (H : V ≪⊗≫ T = V' ≪⊗≫ T) : V = V' := by
  apply Iso.ext
  have H' := congrArg Iso.hom H
  simpa only [bicategoricalIsoComp, Iso.trans_hom, Iso.cancel_iso_hom_right_assoc, Iso.cancel_iso_hom_right] using H'

/-- **The converse cancellation, abstractly**: from the chain `h₁` of the square and the combined statement `h₁₂`, the unit cell `U`
whiskered by `bb` is its chain (`Rh`, `K⁻¹`, `w`, `lam`) whiskered by `bb`. -/
theorem braidNatRunit_braidUnitU_combine_cancel {C : Type u} [Bicategory.{w, v} C] {o₀ o₁ x y t x₁ x₂ x₃ t₂ t₃ : C}
    {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ x} {r : x ⟶ y} {bb : y ⟶ t} {a₁ : x ⟶ x₁} {l : x₁ ⟶ y} {c : x₁ ⟶ x₂} {d : x₂ ⟶ y}
    {a₂ : x₂ ⟶ x₃} {R' : x₃ ⟶ y} {bU : x₃ ⟶ t₃} {R'' : t₃ ⟶ t} {a₃ : t₃ ⟶ t₂} {g : t₂ ⟶ t} {Bx : x ⟶ t₂}
    {q : o₁ ⟶ y} {L' : o₀ ⟶ y} {β : o₀ ⟶ x₃}
    {μ : r ≅ a₁ ≫ l} {k₂' : l ≅ c ≫ d} {k₂ : c ≫ d ≅ l} {k₃ : a₂ ≫ R' ≅ d} {n₄ : bU ≫ R'' ≅ R' ≫ bb} {ρ : R'' ≅ a₃ ≫ g}
    {S : Bx ≅ a₁ ≫ c ≫ a₂ ≫ bU ≫ a₃} {Rh : β ≅ p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂} {w : p₂ ≫ r ≅ q} {lam : p₁ ≫ q ≅ L'}
    {n : r ≫ bb ≅ Bx ≫ g} {U : β ≫ R' ≅ L'}
    (hk : k₂' = k₂.symm)
    (h₁ : n = whiskerRightIso μ bb ≪⊗≫ whiskerLeftIso a₁ (whiskerRightIso k₂' bb) ≪⊗≫
      whiskerLeftIso (a₁ ≫ c) (whiskerRightIso k₃.symm bb) ≪⊗≫ whiskerLeftIso (a₁ ≫ c ≫ a₂) n₄.symm ≪⊗≫
      whiskerLeftIso (a₁ ≫ c ≫ a₂ ≫ bU) ρ ≪⊗≫ whiskerRightIso S.symm g)
    (h₁₂ : whiskerLeftIso (p₁ ≫ p₂) n =
      Iso.refl ((p₁ ≫ p₂) ≫ (r ≫ bb)) ≪⊗≫ whiskerLeftIso p₁ (whiskerRightIso w bb) ≪⊗≫ whiskerRightIso lam bb ≪⊗≫
        whiskerRightIso U.symm bb ≪⊗≫ whiskerRightIso Rh (R' ≫ bb) ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) n₄.symm ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) ρ ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂) (whiskerRightIso S.symm g) ≪⊗≫ Iso.refl ((p₁ ≫ p₂) ≫ (Bx ≫ g))) :
    whiskerRightIso U.symm bb =
      whiskerRightIso (whiskerRightIso Rh R' ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c) k₃ ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂ ≫ a₁) k₂ ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂) μ.symm ≪⊗≫ whiskerLeftIso p₁ w ≪⊗≫ lam).symm bb := by
  have h := braidNatRunit_braidUnitU_combine (p₁ := p₁) (p₂ := p₂) (Rh := Rh) (w := w) (lam := lam) hk h₁ rfl
  exact bicategoricalIsoComp_right_cancel _ (bicategoricalIsoComp_left_cancel _ (bicategoricalIsoComp_left_cancel _
    (bicategoricalIsoComp_left_cancel _ (h₁₂.symm.trans h))))

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

noncomputable section

/-- The chain of (Ξ₁₂): `b_{(R_X, U_Z)}` behind `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`, written through `u_X`, `u_{X⊗Z}` and the two hexagons at the
unit — `u_X ⊗ U_Z` merges `b_{I,X} ⊙ R_X` into `L_X`; `λ_{X,Z}` (solved along `a`) turns `a• ⊙ (L_X ⊗ U_Z)` into `L_{X⊗Z}`; `u_{X⊗Z}⁻¹` splits it
into `b_{I,X⊗Z} ⊙ R_{X⊗Z}`; `R̂(I,X,Z)` opens `b_{I,X⊗Z}` into five letters; `R_{b_{X,Z}}⁻¹` moves `R` past the crossing; `ρ_{Z,X}` splits
`R_{Z⊗X}` into `a ⊙ (U_Z ⊗ R_X)`; `Ŝ(X,I,Z)⁻¹` merges five letters into `b_{X⊗I,Z}`. No `μ`, no `u_Z`, no `ρ_{X,Z}`. -/
def braidNatRunitTensorSplitW (X Z : B) :
    (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ ((runit X ⊗ₘ 𝟙 Z) ≫ braid X Z) ≅
      (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ (braid (X ⊗ unitObj B) Z ≫ (𝟙 Z ⊗ₘ runit X)) :=
  Iso.refl ((assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ ((runit X ⊗ₘ 𝟙 Z) ≫ braid X Z)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z) (whiskerRightIso (trComp₂₁ (braidUnitUIso X) Z) (braid X Z)) ≪⊗≫
    whiskerRightIso (varTgtFirst (assocCounit (unitObj B) X Z) (leftTwoUnitor X Z)) (braid X Z) ≪⊗≫
    whiskerRightIso (braidUnitUIso (X ⊗ Z)).symm (braid X Z) ≪⊗≫
    whiskerRightIso (hexRVar₁ (unitObj B) X Z) (runit (X ⊗ Z) ≫ braid X Z) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z) ≫ assoc X (unitObj B) Z ≫
        (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B))
      (runitNat (braid X Z)).symm ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z) ≫ assoc X (unitObj B) Z ≫
        (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B) ≫ (braid X Z ⊗ₘ 𝟙 (unitObj B)))
      (rightTwoUnitor Z X) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z))
      (whiskerRightIso (hexSVar₁ X (unitObj B) Z).symm (𝟙 Z ⊗ₘ runit X)) ≪⊗≫
    Iso.refl ((assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ (braid (X ⊗ unitObj B) Z ≫ (𝟙 Z ⊗ₘ runit X)))

/-- **(Ξ₁₂), the braiding at the right unitor of its first variable against `u` at a tensor, weak** (a proposition; no proof in this module): the
square `b_{(R_X, U_Z)}` whiskered on the left by `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)` is `braidNatRunitTensorSplitW X Z`, 2-cells
`a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z) ⊙ (R_X ⊗ U_Z) ⊙ b_{X,Z} ⟹ a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z) ⊙ b_{X⊗I,Z} ⊙ (U_Z ⊗ R_X)`. It is the composite of (Ξ₁)
`BraidNatRunitWeak X Z` and (Ξ₂) `BraidUnitUTensorWeak X Z` with their common block cancelled (`braidNatRunitTensor_of_pair`). No datum;
no triangle 2-cell; no syllepsis (a statement of the braided structure and the unit cell `u`). -/
def BraidNatRunitTensorWeak (X Z : B) : Prop :=
  whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) (braidNat (runit X) (𝟙 Z)) =
    braidNatRunitTensorSplitW X Z

/-- The two middle cells of the common block are inverse to each other (`U_X ⊗ u_Z⁻¹` split against `U_X ⊗ u_Z` merged). -/
theorem tlComp₁₂_symm_eq (X : B) {Y Z' W : B} {a : Y ⟶ Z'} {b : Z' ⟶ W} {c : Y ⟶ W} (h : a ≫ b ≅ c) :
    tlComp₁₂ X h.symm = (tlComp₂₁ X h).symm :=
  rfl

/-- **(Ξ₁) + (Ξ₂) ⟹ (Ξ₁₂)**, both at the same pair `(X, Z)`: `K ≫ K⁻¹ = 𝟙` and coherence, nothing else. -/
theorem braidNatRunitTensor_of_pair (X Z : B) (h₁ : BraidNatRunitWeak X Z) (h₂ : BraidUnitUTensorWeak X Z) :
    BraidNatRunitTensorWeak X Z := by
  unfold BraidNatRunitWeak braidNatRunitSplitW at h₁
  unfold BraidUnitUTensorWeak braidUnitUSplitW at h₂
  unfold BraidNatRunitTensorWeak braidNatRunitTensorSplitW
  exact braidNatRunit_braidUnitU_combine (tlComp₁₂_symm_eq X (braidUnitUIso Z)) h₁ h₂

/-- **(Ξ₁₂) + (Ξ₂) ⟹ (Ξ₁), whiskered** on the left by the equivalence 1-cell `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`: given `u` at the tensor, the
combined statement IS the statement at the right unitor ((Ξ₁) itself follows by cancelling the whiskering by an equivalence). -/
theorem braidNatRunit_whiskered_of_tensor (X Z : B) (h₁₂ : BraidNatRunitTensorWeak X Z) (h₂ : BraidUnitUTensorWeak X Z) :
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) (braidNat (runit X) (𝟙 Z)) =
      whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) (braidNatRunitSplitW X Z) := by
  unfold BraidUnitUTensorWeak braidUnitUSplitW at h₂
  unfold BraidNatRunitTensorWeak braidNatRunitTensorSplitW at h₁₂
  refine h₁₂.trans (Eq.symm ?_)
  unfold braidNatRunitSplitW
  exact braidNatRunit_braidUnitU_combine (tlComp₁₂_symm_eq X (braidUnitUIso Z)) rfl h₂

/-- **(Ξ₁₂) + (Ξ₁) ⟹ (Ξ₂), whiskered** on the right by the equivalence 1-cell `b_{X,Z}`: given the square at the right unitor, the
combined statement IS the statement of `u` at the tensor ((Ξ₂) itself follows by cancelling the whiskering by an equivalence). -/
theorem braidUnitUTensor_whiskered_of_tensor (X Z : B) (h₁₂ : BraidNatRunitTensorWeak X Z) (h₁ : BraidNatRunitWeak X Z) :
    whiskerRightIso (braidUnitUIso (X ⊗ Z)).symm (braid X Z) =
      whiskerRightIso (braidUnitUSplitW X Z).symm (braid X Z) := by
  unfold BraidNatRunitWeak braidNatRunitSplitW at h₁
  unfold BraidNatRunitTensorWeak braidNatRunitTensorSplitW at h₁₂
  unfold braidUnitUSplitW
  exact braidNatRunit_braidUnitU_combine_cancel (tlComp₁₂_symm_eq X (braidUnitUIso Z)) h₁ h₁₂

end

end BraidedMonoidalBicategory

end Cattrace
