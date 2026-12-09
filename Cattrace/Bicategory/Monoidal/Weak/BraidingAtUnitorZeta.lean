import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The unit cell `ζ` of the braiding at a tensor, and the mirror combined statement, over the weak braided class

Two named PROPOSITIONS with the cells they equate, not proved here; one theorem over an ARBITRARY bicategory and one implication
between the propositions, both proved; no `sorry` (typed and proved by SHEAF G4 hand UH, 2026-12-02). The sibling of
`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` (the propositions `BraidNatRunitWeak`, `BraidUnitUTensorWeak`, the declaration
docstrings' (Ξ₁), (Ξ₂)) and of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit` (`BraidNatLunitWeak`, `BraidNatLunitFirstWeak`,
their (Ξ₃), (Ξ₄)): same namespace, same naming.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W : I ⊗ W ⟶ W` and
`R_W : W ⊗ I ⟶ W` the unitors, `λ`, `μ`, `ρ` the three 2-unitors (`leftTwoUnitor`, `middleTwoUnitor`, `rightTwoUnitor`), `R̂ = hexRVar₁`,
`Ŝ = hexSVar₁` the variations of the two hexagon modifications, and `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` the unit cell `braidUnitZetaIso W`
(`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`).

* `braidUnitZetaSplitW u t : b_{u⊗t,I} ⊙ L_{u⊗t} ≅ R_{u⊗t}` — seven cells: `Ŝ(u,t,I)` splits `b_{u⊗t,I}`; `λ_{u,t}⁻¹` moves `L_{u⊗t}` through `a_{I,u,t}` to
  `L_u ⊗ U_t`; `ζ_u ⊗ U_t`; `μ_{u,t}` and the counit of `a_{u,I,t}` turn `a• ⊙ (R_u ⊗ U_t)` into `U_u ⊗ L_t`; `U_u ⊗ ζ_t`; `ρ_{u,t}⁻¹` closes
  `a_{u,t,I} ⊙ (U_u ⊗ R_t)` to `R_{u⊗t}`. `BraidUnitZetaTensorWeak u t : Prop := braidUnitZetaIso (u ⊗ t) = braidUnitZetaSplitW u t` —
  **`ζ` at a tensor**, the docstrings' (Ξ₅). The quasistrict library has this statement as the theorem `braidUnitZeta_tensor` with the
  chain `braidUnitZetaSplit` (`Cattrace.Bicategory.Monoidal.BraidingUnitTensor`).
* `braidNatLunitTensorSplitW Z T`, a 2-isomorphism
  `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ ((U_Z ⊗ L_T) ⊙ b_{Z,T}) ≅ (a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ (b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z))` — seven cells: `U_Z ⊗ ζ_T` merges
  `b_{T,I} ⊙ L_T` into `R_T`; `ρ_{Z,T}⁻¹` turns `a ⊙ (U_Z ⊗ R_T)` into `R_{Z⊗T}`; `ζ_{Z⊗T}⁻¹` splits it into `b_{Z⊗T,I} ⊙ L_{Z⊗T}`; `Ŝ(Z,T,I)` opens
  `b_{Z⊗T,I}` into five letters; the inverse of the pseudonaturality square of `L` at the crossing `b_{Z,T}` (`lunitNat (braid Z T)`) moves
  `L` past it; `leftTwoUnitorAssocInv T Z` inverted splits `L_{T⊗Z}` into `a• ⊙ (L_T ⊗ U_Z)`; `R̂(Z,I,T)⁻¹` merges five letters into `b_{Z,I⊗T}`.
  `BraidNatLunitTensorWeak Z T : Prop` says that the pseudonaturality square of `b` at `(U_Z, L_T)` (`braidNat (𝟙 Z) (lunit T)`),
  whiskered on the left by `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`, is this chain — **the mirror combined statement**, the docstrings' (Ξ₃₅). The
  docstrings' (Ξ₁₂) is the proposition `BraidNatRunitTensorWeak` of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`, of which
  this one is the image under the reversal of `⊗`.

## The theorems

* `Cattrace.braidNatLunit_braidUnitZeta_combine` — any bicategory, Mathlib only; one letter per 1-cell and per 2-isomorphism. Given the square `n`
  at the left unitor with its chain `h₁`, whose first four cells form a block, the unit cell `U` at the tensor with its chain `h₂`,
  which holds the inverse of that block, and `hk`, which says that the two middle cells of the block are inverse to each other: the
  square whiskered by `p₁ ≫ p₂` is the chain without the block. The mirror of `Cattrace.braidNatRunit_braidUnitU_combine`
  (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`).
* `tensorRightIso₁₂_symm_eq` — `(tensorRightIso₁₂ h W).symm = (trComp₁₂ h W).symm`, by `rfl`: the two names of `− ⊗ U_W` on a rewriting of
  one 1-cell into two are the same cell.
* `braidNatLunitTensor_of_pair Z T : BraidNatLunitWeak Z T → BraidUnitZetaTensorWeak Z T → BraidNatLunitTensorWeak Z T` — the
  docstrings' "(Ξ₃) + (Ξ₅) ⟹ (Ξ₃₅)", both at the same pair. The three propositions of the implication are unfolded and `braidNatLunit_braidUnitZeta_combine` applies
  with `tensorRightIso₁₂_symm_eq`: the common block cancels; no axiom of the braided class is used.

## The class

The propositions and the implication are typed over `BraidedMonoidalBicategoryHexStructWeak` (the braiding with its two hexagon
modifications and their modification axioms). The two propositions are stated, not proved: a module that needs one takes it as a
hypothesis or cites its proof where one exists.

**Source.** No document states them for this definition of a braided monoidal bicategory. No datum of a dual pair, no triangle
2-cell and no syllepsis occurs in the statements.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### The abstract cancellation (any bicategory) -/

/-- **`K° ≫ K°⁻¹ = 𝟙`, abstractly, for the mirror pair.** Letters: `n` the square at the left unitor with its chain `h₁` (first four
cells `ε⁻¹`, `μ⁻¹`, `k`, `lam` = the block `K°`, then `n₅`, `n₆`, `Sx⁻¹`); `U` the unit cell at the tensor with its chain `h₂` (`Rh`, then
`lam⁻¹`, `k'`, `μ`, `ε` = `K°⁻¹`, then `w`, `z`); `hk` says that the two middle cells of the block are inverse to each other.
Conclusion: the square whiskered by `p₁ ≫ p₂` is the chain without the block. The mirror of `Cattrace.braidNatRunit_braidUnitU_combine`
(the block of the mirror pair has four cells: the counit `ε` of the associator is a cell of its own). -/
theorem braidNatLunit_braidUnitZeta_combine {C : Type u} [Bicategory.{w, v} C] {o₀ o₁ x y t x₁ x₂ x₃ t₂ t₃ : C}
    {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ x} {r : x ⟶ y} {bb : y ⟶ t} {a₁ : x ⟶ x₁} {a₁' : x₁ ⟶ x} {l : x₁ ⟶ y} {c : x₁ ⟶ x₂}
    {d : x₂ ⟶ y} {a₂ : x₂ ⟶ x₃} {Lz : x₃ ⟶ y} {bU : x₃ ⟶ t₃} {R'' : t₃ ⟶ t} {a₃ : t₃ ⟶ t₂} {g : t₂ ⟶ t} {Bx : x ⟶ t₂}
    {q : o₁ ⟶ y} {L' : o₀ ⟶ y} {β : o₀ ⟶ x₃}
    {ε : a₁ ≫ a₁' ≅ 𝟙 x} {μ : l ≅ a₁' ≫ r} {k : l ≅ c ≫ d} {k' : c ≫ d ≅ l} {lam : d ≅ a₂ ≫ Lz}
    {n₅ : Lz ≫ bb ≅ bU ≫ R''} {n₆ : R'' ≅ a₃ ≫ g} {Sx : Bx ≅ a₁ ≫ c ≫ a₂ ≫ bU ≫ a₃}
    {Rh : β ≅ p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂} {w : p₂ ≫ r ≅ q} {z : p₁ ≫ q ≅ L'}
    {n : r ≫ bb ≅ Bx ≫ g} {U : β ≫ Lz ≅ L'}
    (hk : k' = k.symm)
    (h₁ : n = whiskerRightIso ((λ_ r).symm ≪≫ whiskerRightIso ε.symm r ≪≫ α_ a₁ a₁' r) bb ≪⊗≫
      whiskerLeftIso a₁ (whiskerRightIso μ.symm bb) ≪⊗≫ whiskerLeftIso a₁ (whiskerRightIso k bb) ≪⊗≫
      whiskerLeftIso (a₁ ≫ c) (whiskerRightIso lam bb) ≪⊗≫ whiskerLeftIso (a₁ ≫ c ≫ a₂) n₅ ≪⊗≫
      whiskerLeftIso (a₁ ≫ c ≫ a₂ ≫ bU) n₆ ≪⊗≫ whiskerRightIso Sx.symm g)
    (h₂ : U = whiskerRightIso Rh Lz ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c) lam.symm ≪⊗≫
      whiskerLeftIso (p₁ ≫ p₂ ≫ a₁) k' ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂) (whiskerLeftIso a₁ μ) ≪⊗≫
      whiskerLeftIso (p₁ ≫ p₂) (whiskerRightIso ε r) ≪⊗≫ whiskerLeftIso p₁ w ≪⊗≫ z) :
    whiskerLeftIso (p₁ ≫ p₂) n =
      Iso.refl ((p₁ ≫ p₂) ≫ (r ≫ bb)) ≪⊗≫ whiskerLeftIso p₁ (whiskerRightIso w bb) ≪⊗≫ whiskerRightIso z bb ≪⊗≫
        whiskerRightIso U.symm bb ≪⊗≫ whiskerRightIso Rh (Lz ≫ bb) ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) n₅ ≪⊗≫ whiskerLeftIso (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) n₆ ≪⊗≫
        whiskerLeftIso (p₁ ≫ p₂) (whiskerRightIso Sx.symm g) ≪⊗≫ Iso.refl ((p₁ ≫ p₂) ≫ (Bx ≫ g)) := by
  subst hk h₁ h₂
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
  symm
  calc _ = 𝟙 _ ⊗≫ p₁ ◁ (w.hom ▷ bb) ⊗≫ (z.hom ≫ z.inv) ▷ bb ⊗≫ p₁ ◁ (w.inv ▷ bb) ⊗≫
          (p₁ ≫ p₂) ◁ ((ε.inv ▷ r) ▷ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁) ◁ (μ.inv ▷ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁) ◁ (k.hom ▷ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c) ◁ (lam.hom ▷ bb) ⊗≫ (Rh.inv ≫ Rh.hom) ▷ (Lz ≫ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) ◁ n₅.hom ⊗≫ (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) ◁ n₆.hom ⊗≫
          (p₁ ≫ p₂) ◁ (Sx.inv ▷ g) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (Bx ≫ g)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ p₁ ◁ ((w.hom ≫ w.inv) ▷ bb) ⊗≫
          (p₁ ≫ p₂) ◁ ((ε.inv ▷ r) ▷ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁) ◁ (μ.inv ▷ bb) ⊗≫ (p₁ ≫ p₂ ≫ a₁) ◁ (k.hom ▷ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c) ◁ (lam.hom ▷ bb) ⊗≫
          (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂) ◁ n₅.hom ⊗≫ (p₁ ≫ p₂ ≫ a₁ ≫ c ≫ a₂ ≫ bU) ◁ n₆.hom ⊗≫
          (p₁ ≫ p₂) ◁ (Sx.inv ▷ g) ⊗≫ 𝟙 ((p₁ ≫ p₂) ≫ (Bx ≫ g)) := by
        rw [Iso.hom_inv_id, Iso.inv_hom_id]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

noncomputable section

/-- The quasistrict `braidUnitZetaSplit` under the weak binder, letter for letter: `ζ_{u⊗t}` written through the hexagon at the unit —
`Ŝ(u,t,I)` splits `b_{u⊗t,I}`; `λ_{u,t}⁻¹` moves `L_{u⊗t}` through `a_{I,u,t}` to `L_u ⊗ U_t`; `ζ_u ⊗ U_t`; `μ_{u,t}` and the counit of `a_{u,I,t}`
turn `a• ⊙ (R_u ⊗ U_t)` into `U_u ⊗ L_t`; `U_u ⊗ ζ_t`; `ρ_{u,t}⁻¹` closes `a_{u,t,I} ⊙ (U_u ⊗ R_t)` to `R_{u⊗t}`. -/
def braidUnitZetaSplitW (u t : B) : braid (u ⊗ t) (unitObj B) ≫ lunit (u ⊗ t) ≅ runit (u ⊗ t) :=
  whiskerRightIso (hexSVar₁ u t (unitObj B)) (lunit (u ⊗ t)) ≪⊗≫
    whiskerLeftIso
      (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)) ≫ assocInv u (unitObj B) t ≫
        (braid u (unitObj B) ⊗ₘ 𝟙 t))
      (leftTwoUnitor u t).symm ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)) ≫ assocInv u (unitObj B) t)
      (tensorRightIso₁₂ (braidUnitZetaIso u).symm t).symm ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)))
      (whiskerLeftIso (assocInv u (unitObj B) t) (middleTwoUnitor u t)) ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)))
      (whiskerRightIso (assocCounit u (unitObj B) t) (𝟙 u ⊗ₘ lunit t)) ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B)) (tensorLeftIso₁₂ u (braidUnitZetaIso t).symm).symm ≪⊗≫
    (rightTwoUnitor u t).symm

/-- **(Ξ₅), the unit cell `ζ` of the braiding at a tensor, weak, hom form** (a proposition; NOT proved; the weak twin of
`braidUnitZeta_tensor`): `ζ_{u⊗t} = braidUnitZetaSplitW u t`, 2-cells `b_{u⊗t,I} ⊙ L_{u⊗t} ⟹ R_{u⊗t}`. The mirror image of (Ξ₂)
`BraidUnitUTensorWeak`. No datum; no triangle 2-cell; no syllepsis. -/
def BraidUnitZetaTensorWeak (u t : B) : Prop :=
  braidUnitZetaIso (u ⊗ t) = braidUnitZetaSplitW u t

/-- The chain of (Ξ₃₅): `b_{(U_Z, L_T)}` behind `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`, written through `ζ_T`, `ζ_{Z⊗T}` and the two hexagons at the unit —
`U_Z ⊗ ζ_T` merges `b_{T,I} ⊙ L_T` into `R_T`; `ρ_{Z,T}⁻¹` turns `a ⊙ (U_Z ⊗ R_T)` into `R_{Z⊗T}`; `ζ_{Z⊗T}⁻¹` splits it into
`b_{Z⊗T,I} ⊙ L_{Z⊗T}`; `Ŝ(Z,T,I)` opens `b_{Z⊗T,I}` into five letters; `L_{b_{Z,T}}⁻¹` moves `L` past the crossing; `λ'_{T,Z}⁻¹` splits
`L_{T⊗Z}` into `a• ⊙ (L_T ⊗ U_Z)`; `R̂(Z,I,T)⁻¹` merges five letters into `b_{Z,I⊗T}`. No `μ`, no `ζ_Z`, no `λ_{Z,T}`. The mirror image of hand
S1V's `braidNatRunitTensorSplitW`, letter for letter. -/
def braidNatLunitTensorSplitW (Z T : B) :
    (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T) ≅
      (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ (braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z)) :=
  Iso.refl ((assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T)) ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B))
      (whiskerRightIso (tensorLeftIso₁₂ Z (braidUnitZetaIso T).symm).symm (braid Z T)) ≪⊗≫
    whiskerRightIso (rightTwoUnitor Z T).symm (braid Z T) ≪⊗≫
    whiskerRightIso (braidUnitZetaIso (Z ⊗ T)).symm (braid Z T) ≪⊗≫
    whiskerRightIso (hexSVar₁ Z T (unitObj B)) (lunit (Z ⊗ T) ≫ braid Z T) ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)) ≫ assocInv Z (unitObj B) T ≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T)
      (lunitNat (braid Z T)).symm ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)) ≫ assocInv Z (unitObj B) T ≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T))
      (leftTwoUnitorAssocInv T Z).symm ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)))
      (whiskerRightIso (hexRVar₁ Z (unitObj B) T).symm (lunit T ⊗ₘ 𝟙 Z)) ≪⊗≫
    Iso.refl ((assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ (braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z)))

/-- **(Ξ₃₅), the braiding at the left unitor of its second variable against `ζ` at a tensor, weak** (a proposition; NOT proved): the
square `b_{(U_Z, L_T)}` whiskered on the left by `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})` is `braidNatLunitTensorSplitW Z T`, 2-cells
`a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I}) ⊙ (U_Z ⊗ L_T) ⊙ b_{Z,T} ⟹ a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I}) ⊙ b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z)`. It is the composite of (Ξ₃)
`BraidNatLunitWeak Z T` and (Ξ₅) `BraidUnitZetaTensorWeak Z T` with their common block cancelled (`braidNatLunitTensor_of_pair`), and the
image of (Ξ₁₂) `BraidNatRunitTensorWeak` under the reversal of `⊗`. No datum; no triangle 2-cell; no syllepsis (a statement of the
braided structure and the unit cell `ζ`). -/
def BraidNatLunitTensorWeak (Z T : B) : Prop :=
  whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) (braidNat (𝟙 Z) (lunit T)) =
    braidNatLunitTensorSplitW Z T

/-- The two middle cells of the common block are inverse to each other (`ζ_Z⁻¹ ⊗ U_T` split against `ζ_Z ⊗ U_T` merged): the two
names of `− ⊗ U_W` on a rewriting of one event into two are the same cell. -/
theorem tensorRightIso₁₂_symm_eq {Y Z' V : B} {a : Y ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≅ a' ≫ b') (W : B) :
    (tensorRightIso₁₂ h W).symm = (trComp₁₂ h W).symm :=
  rfl

/-- **(Ξ₃) + (Ξ₅) ⟹ (Ξ₃₅)**, both at the same pair `(Z, T)`: `K° ≫ K°⁻¹ = 𝟙` and coherence, nothing else. -/
theorem braidNatLunitTensor_of_pair (Z T : B) (h₁ : BraidNatLunitWeak Z T) (h₂ : BraidUnitZetaTensorWeak Z T) :
    BraidNatLunitTensorWeak Z T := by
  unfold BraidNatLunitWeak braidNatLunitSplitW at h₁
  unfold BraidUnitZetaTensorWeak braidUnitZetaSplitW at h₂
  unfold BraidNatLunitTensorWeak braidNatLunitTensorSplitW
  exact braidNatLunit_braidUnitZeta_combine (tensorRightIso₁₂_symm_eq (braidUnitZetaIso Z).symm T) h₁ h₂

end

end BraidedMonoidalBicategory

end Cattrace
