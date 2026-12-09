import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.BraidingUnitTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross

/-!
# The bundle jump (`SlotUnitForms.JumpBundle`)

The jump of a source under a bundle of two strands is the two jumps under the strands, with the hexagon between
(the core S1 of the Ξ-stretch L1'' of `def_3_fold_twisting_gamma1`), and the transport bricks of G4's `g1eASrcAcross1/2`.

* **The shape of a jump** (generic bicategory, namespace `Cattrace`): `jumpOf ν n z : f ≫ g ≅ f' ≫ g' ≫ r` from the
  counit `ν : l ≫ r ≅ 𝟙` of a letter, the square `n : g ≫ l ≅ k ≫ g'` and the absorbing cell `z : f ≫ k ≅ f'`
  (`jumpUnderCell W S = jumpOf (syllepsis W Z) (braidNat (𝟙 W) S) (braidUnitInvZeta W)`), and its algebra:
  `jumpOf_cancel_left/right` (an isomorphism of the letter in `ν` and `n`, or of the moved letter in `n` and `z`,
  cancels), `jumpOf_pull_nu/kappa/tau/rho` (isomorphisms of the return, of `g`, of `g'`, of `f` come out),
  `jumpOf_whiskerLeft`, and `jumpOf_comp` (the jump of a two-letter path, counit `nuComp`, square `compNat`, absorbing
  cell `zComp`, is the composite of the letter jumps).
* **The right mirror** of `Jump`'s `tlComp₂₃_jumpUnderCell`: `map₂_prod_id_*` (the tensorator on `− ⊗ U_W`),
  `jumpUnderCellR`, `trComp₂₃_jumpUnderCell : trComp₂₃ (jumpUnderCell t S) W = jumpUnderCellR W t S`.
* **The associator letters**: `jumpOf_assoc_mate`, `jumpOf_assocInv_mate` (the jump of `a` or `a•` with its unit and
  counit is the mate `assocInvNat`/`assocNat`), `assoc_left_triangle'`.
* **S1**: the three inputs in the jump vocabulary (`syllepsisVar₁Split_eq_nuComp` from L1a, `braidNat_id_tensor_eq_iso`,
  `braidUnitInvZetaSplit_eq_zComp` from the blocked input (I)), `jumpUnderCellSplit u t S` (the two whiskered jumps
  `jumpUnderCellL u t S`, `jumpUnderCellR t u S`, the letter jump of `a_{Z,u,t}`, the mates of the `a`-letters and the
  unit bookkeeping, the hexagon `hexRVar₁ Z u t` last), and `jumpUnderCell_tensor : jumpUnderCell (u ⊗ t) S =
  jumpUnderCellSplit u t S`.
* **The transport bricks**: `srcAcrossBlock₂ w₁ v₁ v₂ w₄ E` (the source `E` carried back across `crossBlock₂`, the
  `T`-less `compNat` chain of `assocInvNat`, `braidNat (𝟙 Z)`, `assocNat` with `tensorIdLeft`, `srcRegroup`) and
  `srcAcrossBlock₂T w₁ v₁ v₂ w₄ T E` (across `crossBlock₂T`: the instance of `srcAcrossCore` with the end letters
  `srcAcrossBlock₂T_h₁`, `srcAcrossBlock₂T_h₇`).

**Sorries.** None here. `#print axioms jumpUnderCell_tensor` shows `sorryAx`, inherited from exactly one named theorem:
`braidUnitInvZeta_tensor` (`BraidingUnitTensor`, the blocked node `lem_braiding_unit_inv_zeta_tensor`, input (I)).
Everything else (the jump algebra, the right mirror, the mates, the bricks) is axiom-clean.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

/-! ## The shape of a jump and its algebra (generic bicategory) -/

namespace Cattrace

section JumpShape

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The shape of a jump.** A letter `l : P ⟶ Q` with return `r : Q ⟶ P` and counit `ν : l ≫ r ≅ 𝟙`, the square
`n : g ≫ l ≅ k ≫ g'` carrying `g` across `l` (the letter becoming `k`), and the cell `z : f ≫ k ≅ f'` absorbing `k`:
`f ≫ g ≅ f' ≫ g' ≫ r` by inserting `l ≫ r` after `g`, carrying `g` across `l`, absorbing `k` into `f`. `jumpUnderCell W S`
is `jumpOf (syllepsis W Z) (braidNat (𝟙 W) S) (braidUnitInvZeta W)`. -/
def jumpOf {X Y Y' P Q : C} {f : X ⟶ Y} {g : Y ⟶ P} {l : P ⟶ Q} {r : Q ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q}
    {f' : X ⟶ Y'} (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f') : f ≫ g ≅ f' ≫ g' ≫ r :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (f ≫ g) ν.symm ≪⊗≫ whiskerLeftIso f (whiskerRightIso n r) ≪⊗≫
    whiskerRightIso z (g' ≫ r) ≪⊗≫ Iso.refl _

variable {X Y Y' P Q : C} {f : X ⟶ Y} {g : Y ⟶ P} {l : P ⟶ Q} {r : Q ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q} {f' : X ⟶ Y'}

theorem jumpOf_hom (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f') :
    (jumpOf ν n z).hom = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n.hom ▷ r) ⊗≫ z.hom ▷ (g' ≫ r) := by
  simp only [jumpOf, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.assoc, Category.comp_id]
  bicategory

/-- A left whiskering of the letter by an isomorphism `Sh : l ≅ lh` in `ν` cancels against the same `Sh` in `n`. -/
theorem jumpOf_cancel_left {lh : P ⟶ Q} (Sh : l ≅ lh) (ν' : lh ≫ r ≅ 𝟙 P) {g₁ : Y ⟶ P} (κ : g ≅ g₁)
    (n' : g₁ ≫ lh ≅ k ≫ g') (z : f ≫ k ≅ f') :
    jumpOf (whiskerRightIso Sh r ≪≫ ν') (whiskerRightIso κ l ≪≫ whiskerLeftIso g₁ Sh ≪≫ n') z =
      jumpOf ν' (whiskerRightIso κ lh ≪≫ n') z := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν'.inv ⊗≫
        f ◁ ((g ◁ Sh.inv ≫ (κ.hom ▷ l ≫ g₁ ◁ Sh.hom)) ▷ r) ⊗≫ f ◁ (n'.hom ▷ r) ⊗≫ z.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν'.inv ⊗≫ f ◁ ((κ.hom ▷ lh) ▷ r) ⊗≫ f ◁ (n'.hom ▷ r) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        rw [← whisker_exchange, whiskerLeft_inv_hom_assoc]
    _ = _ := by bicategory


/-- A whiskering `Sh : k ≅ kh` of the moved letter at the end of `n` cancels against the same `Sh` in `z`, past the
isomorphisms `τ` (on `g'`) and `ρ'` (on `f`) between them. -/
theorem jumpOf_cancel_right (ν : l ≫ r ≅ 𝟙 P) {kh : Y ⟶ Y'} (Sh : k ≅ kh) {g₁ : Y' ⟶ Q} (n₁ : g ≫ l ≅ kh ≫ g₁)
    (τ : g₁ ≅ g') {f₁ : X ⟶ Y} (ρ' : f ≅ f₁) (z' : f₁ ≫ kh ≅ f') :
    jumpOf ν (n₁ ≪≫ whiskerRightIso Sh.symm g₁ ≪≫ whiskerLeftIso k τ)
        (whiskerRightIso ρ' k ≪≫ whiskerLeftIso f₁ Sh ≪≫ z') =
      jumpOf ν (n₁ ≪≫ whiskerLeftIso kh τ) (whiskerRightIso ρ' kh ≪≫ z') := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n₁.hom ▷ r) ⊗≫
        f ◁ (Sh.inv ▷ (g₁ ≫ r) ≫ k ◁ (τ.hom ▷ r)) ⊗≫ (ρ'.hom ▷ k) ▷ (g' ≫ r) ⊗≫
        (f₁ ◁ Sh.hom) ▷ (g' ≫ r) ⊗≫ z'.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n₁.hom ▷ r) ⊗≫
        f ◁ (kh ◁ (τ.hom ▷ r) ≫ Sh.inv ▷ (g' ≫ r)) ⊗≫ (ρ'.hom ▷ k) ▷ (g' ≫ r) ⊗≫
        (f₁ ◁ Sh.hom) ▷ (g' ≫ r) ⊗≫ z'.hom ▷ (g' ≫ r) := by
        rw [← whisker_exchange]
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n₁.hom ▷ r) ⊗≫ f ◁ (kh ◁ (τ.hom ▷ r)) ⊗≫
        (f ◁ (Sh.inv ▷ (g' ≫ r)) ≫ ρ'.hom ▷ (k ≫ (g' ≫ r))) ⊗≫ f₁ ◁ (Sh.hom ▷ (g' ≫ r)) ⊗≫
        z'.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n₁.hom ▷ r) ⊗≫ f ◁ (kh ◁ (τ.hom ▷ r)) ⊗≫
        (ρ'.hom ▷ (kh ≫ (g' ≫ r)) ≫ f₁ ◁ (Sh.inv ▷ (g' ≫ r))) ⊗≫ f₁ ◁ (Sh.hom ▷ (g' ≫ r)) ⊗≫
        z'.hom ▷ (g' ≫ r) := by
        rw [whisker_exchange]
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n₁.hom ▷ r) ⊗≫ f ◁ (kh ◁ (τ.hom ▷ r)) ⊗≫
        ρ'.hom ▷ (kh ≫ (g' ≫ r)) ⊗≫ (f₁ ◁ (Sh.inv ▷ (g' ≫ r)) ≫ f₁ ◁ (Sh.hom ▷ (g' ≫ r))) ⊗≫
        z'.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n₁.hom ▷ r) ⊗≫ f ◁ (kh ◁ (τ.hom ▷ r)) ⊗≫
        ρ'.hom ▷ (kh ≫ (g' ≫ r)) ⊗≫ z'.hom ▷ (g' ≫ r) := by
        rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by bicategory

/-- An isomorphism `R : r ≅ rh` of the return inside `ν` comes out at the end. -/
theorem jumpOf_pull_nu {rh : Q ⟶ P} (R : r ≅ rh) (ν₂ : l ≫ rh ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f') :
    jumpOf (whiskerLeftIso l R ≪≫ ν₂) n z = jumpOf ν₂ n z ≪≫ whiskerLeftIso f' (whiskerLeftIso g' R.symm) := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerLeft_comp]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₂.inv ⊗≫ f ◁ ((g ≫ l) ◁ R.inv ≫ n.hom ▷ r) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₂.inv ⊗≫ f ◁ (n.hom ▷ rh ≫ (k ≫ g') ◁ R.inv) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        rw [whisker_exchange]
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₂.inv ⊗≫ f ◁ (n.hom ▷ rh) ⊗≫
        ((f ≫ k) ◁ (g' ◁ R.inv) ≫ z.hom ▷ (g' ≫ r)) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₂.inv ⊗≫ f ◁ (n.hom ▷ rh) ⊗≫
        (z.hom ▷ (g' ≫ rh) ≫ f' ◁ (g' ◁ R.inv)) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- An isomorphism `κ : g ≅ g₁` at the start of `n` comes out at the front. -/
theorem jumpOf_pull_kappa (ν : l ≫ r ≅ 𝟙 P) {g₁ : Y ⟶ P} (κ : g ≅ g₁) (n : g₁ ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f') :
    jumpOf ν (whiskerRightIso κ l ≪≫ n) z = whiskerLeftIso f κ ≪≫ jumpOf ν n z := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, whiskerLeft_comp]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ ((f ≫ g) ◁ ν.inv ≫ (f ◁ κ.hom) ▷ (l ≫ r)) ⊗≫ f ◁ (n.hom ▷ r) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ ((f ◁ κ.hom) ▷ 𝟙 P ≫ (f ≫ g₁) ◁ ν.inv) ⊗≫ f ◁ (n.hom ▷ r) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- An isomorphism `τ : g₁ ≅ g'` at the end of `n` comes out at the end. -/
theorem jumpOf_pull_tau (ν : l ≫ r ≅ 𝟙 P) {g₁ : Y' ⟶ Q} (n : g ≫ l ≅ k ≫ g₁) (τ : g₁ ≅ g') (z : f ≫ k ≅ f') :
    jumpOf ν (n ≪≫ whiskerLeftIso k τ) z = jumpOf ν n z ≪≫ whiskerLeftIso f' (whiskerRightIso τ r) := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, whiskerLeft_comp]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n.hom ▷ r) ⊗≫
        ((f ≫ k) ◁ (τ.hom ▷ r) ≫ z.hom ▷ (g' ≫ r)) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ f ◁ (n.hom ▷ r) ⊗≫
        (z.hom ▷ (g₁ ≫ r) ≫ f' ◁ (τ.hom ▷ r)) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- An isomorphism `ρ' : f ≅ f₁` at the start of `z` comes out at the front. -/
theorem jumpOf_pull_rho (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') {f₁ : X ⟶ Y} (ρ' : f ≅ f₁) (z : f₁ ≫ k ≅ f') :
    jumpOf ν n (whiskerRightIso ρ' k ≪≫ z) = whiskerRightIso ρ' g ≪≫ jumpOf ν n z := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ (f ◁ (n.hom ▷ r) ≫ ρ'.hom ▷ ((k ≫ g') ≫ r)) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν.inv ⊗≫ (ρ'.hom ▷ ((g ≫ l) ≫ r) ≫ f₁ ◁ (n.hom ▷ r)) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        rw [whisker_exchange]
    _ = (ρ_ (f ≫ g)).inv ⊗≫ ((f ≫ g) ◁ ν.inv ≫ (ρ'.hom ▷ g) ▷ (l ≫ r)) ⊗≫ f₁ ◁ (n.hom ▷ r) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ ((ρ'.hom ▷ g) ▷ 𝟙 P ≫ (f₁ ≫ g) ◁ ν.inv) ⊗≫ f₁ ◁ (n.hom ▷ r) ⊗≫
        z.hom ▷ (g' ≫ r) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- A jump whose `f` is `p ≫ f₀` and whose `z` acts on `f₀` is the jump on `f₀` whiskered by `p`. -/
theorem jumpOf_whiskerLeft {X₀ : C} (p : X₀ ⟶ X) (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f')
    {f'' : X₀ ⟶ Y'} (e : p ≫ f' ≅ f'') :
    jumpOf ν n (α_ p f k ≪≫ whiskerLeftIso p z ≪≫ e) =
      α_ p f g ≪≫ whiskerLeftIso p (jumpOf ν n z) ≪≫ (α_ p f' (g' ≫ r)).symm ≪≫ whiskerRightIso e (g' ≫ r) := by
  ext
  simp only [jumpOf_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight]
  bicategory

/-- The counit of a two-letter path `l₁ ≫ l₂` with return `r₂ ≫ r₁`: the inner counit `ν₂`, then `ν₁`. -/
def nuComp {Q₁ : C} {l₁ : P ⟶ Q₁} {r₁ : Q₁ ⟶ P} {l₂ : Q₁ ⟶ Q} {r₂ : Q ⟶ Q₁} (ν₁ : l₁ ≫ r₁ ≅ 𝟙 P)
    (ν₂ : l₂ ≫ r₂ ≅ 𝟙 Q₁) : (l₁ ≫ l₂) ≫ (r₂ ≫ r₁) ≅ 𝟙 P :=
  α_ _ _ _ ≪≫ whiskerLeftIso l₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso ν₂ r₁ ≪≫ λ_ r₁) ≪≫ ν₁

/-- The absorbing cell of a two-letter moved path `k₁ ≫ k₂`: `z₁`, then `z₂`. -/
def zComp {Y₁ Y₂ : C} {k₁ : Y ⟶ Y₁} {k₂ : Y₁ ⟶ Y₂} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} (z₁ : f ≫ k₁ ≅ f₁)
    (z₂ : f₁ ≫ k₂ ≅ f₂) : f ≫ (k₁ ≫ k₂) ≅ f₂ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso z₁ k₂ ≪≫ z₂

open MonoidalBicategory (compNat) in
/-- **The jump of a two-letter path is the composite of the jumps of its letters**: with the counit `nuComp ν₁ ν₂`,
the pasted square `compNat n₁ n₂` and the absorbing cell `zComp z₁ z₂`, the jump is the jump along `l₁` followed by
the jump along `l₂` whiskered by the return `r₁`. -/
theorem jumpOf_comp {Q₁ Y₁ Y₂ : C} {l₁ : P ⟶ Q₁} {r₁ : Q₁ ⟶ P} {l₂ : Q₁ ⟶ Q} {r₂ : Q ⟶ Q₁}
    {k₁ : Y ⟶ Y₁} {g₁ : Y₁ ⟶ Q₁} {k₂ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Q} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂}
    (ν₁ : l₁ ≫ r₁ ≅ 𝟙 P) (ν₂ : l₂ ≫ r₂ ≅ 𝟙 Q₁) (n₁ : g ≫ l₁ ≅ k₁ ≫ g₁) (n₂ : g₁ ≫ l₂ ≅ k₂ ≫ g₂)
    (z₁ : f ≫ k₁ ≅ f₁) (z₂ : f₁ ≫ k₂ ≅ f₂) :
    jumpOf (nuComp ν₁ ν₂) (compNat n₁ n₂) (zComp z₁ z₂) =
      jumpOf ν₁ n₁ z₁ ≪≫ (α_ f₁ g₁ r₁).symm ≪≫ whiskerRightIso (jumpOf ν₂ n₂ z₂) r₁ ≪≫ α_ f₂ (g₂ ≫ r₂) r₁ ≪≫
        whiskerLeftIso f₂ (α_ g₂ r₂ r₁) := by
  ext
  simp only [jumpOf_hom, nuComp, zComp, compNat_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  calc _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₁.inv ⊗≫
        f ◁ ((g ≫ l₁) ◁ ((λ_ r₁).inv ≫ ν₂.inv ▷ r₁) ≫ n₁.hom ▷ ((l₂ ≫ r₂) ≫ r₁)) ⊗≫
        (f ≫ k₁) ◁ ((n₂.hom ▷ r₂) ▷ r₁) ⊗≫ z₁.hom ▷ (k₂ ≫ (g₂ ≫ (r₂ ≫ r₁))) ⊗≫
        z₂.hom ▷ (g₂ ≫ (r₂ ≫ r₁)) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₁.inv ⊗≫
        f ◁ (n₁.hom ▷ r₁ ≫ (k₁ ≫ g₁) ◁ ((λ_ r₁).inv ≫ ν₂.inv ▷ r₁)) ⊗≫
        (f ≫ k₁) ◁ ((n₂.hom ▷ r₂) ▷ r₁) ⊗≫ z₁.hom ▷ (k₂ ≫ (g₂ ≫ (r₂ ≫ r₁))) ⊗≫
        z₂.hom ▷ (g₂ ≫ (r₂ ≫ r₁)) := by
        rw [whisker_exchange]
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₁.inv ⊗≫ f ◁ (n₁.hom ▷ r₁) ⊗≫
        ((f ≫ k₁) ◁ (g₁ ◁ ((λ_ r₁).inv ≫ ν₂.inv ▷ r₁) ≫ (α_ g₁ (l₂ ≫ r₂) r₁).inv ≫
            (α_ g₁ l₂ r₂).inv ▷ r₁ ≫ (n₂.hom ▷ r₂) ▷ r₁) ≫
          z₁.hom ▷ (((k₂ ≫ g₂) ≫ r₂) ≫ r₁)) ⊗≫
        z₂.hom ▷ (g₂ ≫ (r₂ ≫ r₁)) := by
        bicategory
    _ = (ρ_ (f ≫ g)).inv ⊗≫ (f ≫ g) ◁ ν₁.inv ⊗≫ f ◁ (n₁.hom ▷ r₁) ⊗≫
        (z₁.hom ▷ (g₁ ≫ r₁) ≫
          f₁ ◁ (g₁ ◁ ((λ_ r₁).inv ≫ ν₂.inv ▷ r₁) ≫ (α_ g₁ (l₂ ≫ r₂) r₁).inv ≫
            (α_ g₁ l₂ r₂).inv ▷ r₁ ≫ (n₂.hom ▷ r₂) ▷ r₁)) ⊗≫
        z₂.hom ▷ (g₂ ≫ (r₂ ≫ r₁)) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end JumpShape

end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-! ### The whiskered single jump, distributed: the right mirror (`− ⊗ U_W`) of `tlComp₂₃_jumpUnderCell`. -/

section WhiskeredJumpR

variable (W : B)

theorem map₂_prod_id_comp {Y Y' : B} {f g h : Y ⟶ Y'} (c₁ : f ⟶ g) (c₂ : g ⟶ h) :
    (tensorFun B).map₂ (((c₁ ≫ c₂) ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (h ×ₘ 𝟙 W))) =
      (tensorFun B).map₂ ((c₁ ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (g ×ₘ 𝟙 W))) ≫
        (tensorFun B).map₂ ((c₂ ×ₘ 𝟙 (𝟙 W) : (g ×ₘ 𝟙 W) ⟶ (h ×ₘ 𝟙 W))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- `map₂ (ρ⁻¹ ×ₘ 𝟙)` through the tensorator (`tensorRightMerge_id_right` inverted). -/
theorem map₂_prod_id_rightUnitor_inv {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ ((ρ_ f).inv ×ₘ 𝟙 (𝟙 W)) =
      (ρ_ (f ⊗ₘ 𝟙 W)).inv ≫ (f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Z, W)).inv ≫ (tensorRightComp f (𝟙 Z) W).hom := by
  have h := tensorRightMerge_id_right (B := B) f W
  rw [tensorRightMerge_eq_tensorRightComp_hom] at h
  have h' : (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f (𝟙 Z) W).inv ≫ ((f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Z, W)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 W)).hom) := by
    rw [← h, Iso.inv_hom_id_assoc]
  let Mρ : (tensorFun B).map ((f ≫ 𝟙 Z) ×ₘ 𝟙 W) ≅ (tensorFun B).map (f ×ₘ 𝟙 W) :=
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f) (Iso.refl (𝟙 W)) : ((f ≫ 𝟙 Z) ×ₘ 𝟙 W) ≅ (f ×ₘ 𝟙 W))
  have hi : (tensorFun B).map₂ ((ρ_ f).inv ×ₘ 𝟙 (𝟙 W)) = Mρ.inv := rfl
  have hh : (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 W)) = Mρ.hom := rfl
  rw [hi]
  apply Iso.inv_ext
  rw [← hh, h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]

/-- `map₂ (ε⁻¹ ×ₘ 𝟙)` for a counit `ε : s' ≫ s ≅ 𝟙`: through `whiskerRightEquivCounit`. -/
theorem map₂_prod_id_counit_inv {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (tensorFun B).map₂ (ε.inv ×ₘ 𝟙 (𝟙 W)) =
      ((tensorFun B).mapId (Z, W)).hom ≫ (whiskerRightEquivCounit ε W).inv ≫ (tensorRightComp s' s W).hom := by
  simp [whiskerRightEquivCounit]

/-- `map₂ (α⁻¹ ×ₘ 𝟙)` through the tensorators (`tensorRightMerge_assoc`). -/
theorem map₂_prod_id_associator_inv {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f (g ≫ h) W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ (tensorRightComp g h W).inv ≫
        (α_ (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (h ⊗ₘ 𝟙 W)).inv ≫ (tensorRightComp f g W).hom ▷ (h ⊗ₘ 𝟙 W) ≫
        (tensorRightComp (f ≫ g) h W).hom := by
  have H := tensorRightMerge_assoc (B := B) f g h W
  simp only [tensorRightMerge_eq_tensorRightComp_hom] at H
  rw [← cancel_epi ((α_ (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (h ⊗ₘ 𝟙 W)).hom ≫ (f ⊗ₘ 𝟙 W) ◁ (tensorRightComp g h W).hom ≫
    (tensorRightComp f (g ≫ h) W).hom)]
  simp only [Category.assoc]
  rw [← H]
  simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

/-- `map₂ (α ×ₘ 𝟙)` through the tensorators. -/
theorem map₂_prod_id_associator_hom {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ ((α_ f g h).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp (f ≫ g) h W).inv ≫ (tensorRightComp f g W).inv ▷ (h ⊗ₘ 𝟙 W) ≫
        (α_ (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (h ⊗ₘ 𝟙 W)).hom ≫ (f ⊗ₘ 𝟙 W) ◁ (tensorRightComp g h W).hom ≫
        (tensorRightComp f (g ≫ h) W).hom := by
  let Mi : (tensorFun B).map (((f ≫ g) ≫ h) ×ₘ 𝟙 W) ≅ (tensorFun B).map ((f ≫ g ≫ h) ×ₘ 𝟙 W) :=
    (tensorFun B).map₂Iso (Iso.prod (α_ f g h) (Iso.refl (𝟙 W)) : (((f ≫ g) ≫ h) ×ₘ 𝟙 W) ≅ ((f ≫ g ≫ h) ×ₘ 𝟙 W))
  have hi : (tensorFun B).map₂ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 W)) = Mi.inv := rfl
  have hh : (tensorFun B).map₂ ((α_ f g h).hom ×ₘ 𝟙 (𝟙 W)) = Mi.hom := rfl
  rw [hh, ← cancel_mono Mi.inv, Iso.hom_inv_id, ← hi, map₂_prod_id_associator_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id]

/-- `map₂ ((x ◁ η) ×ₘ 𝟙)` through the tensorator (`tensorRightComp_natural_right`). -/
theorem map₂_prod_id_whiskerLeft {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (η : y ⟶ y') :
    (tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp x y W).inv ≫ (x ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp x y' W).hom := by
  rw [tensorRightComp_natural_right, Iso.inv_hom_id_assoc]

/-- `map₂ ((η ▷ y) ×ₘ 𝟙)` through the tensorator (`tensorRightComp_natural_left`). -/
theorem map₂_prod_id_whiskerRight {X' Y' Z : B} {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ Z) :
    (tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp x y W).inv ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (y ⊗ₘ 𝟙 W) ≫ (tensorRightComp x' y W).hom := by
  rw [tensorRightComp_natural_left, Iso.inv_hom_id_assoc]

/-- `map₂ (n.hom ×ₘ 𝟙)` for a square `n`, through `whiskerNatRight n (𝟙 W)` (`trComp₂₂_eq_whiskerNatRight`). -/
theorem map₂_prod_id_square {X' Y' Z Z' : B} {x : X' ⟶ Y'} {s' : Y' ⟶ Z'} {s : X' ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp x s' W).inv ≫ (whiskerNatRight n (𝟙 W)).hom ≫ (tensorRightComp s y W).hom := by
  rw [← trComp₂₂_eq_whiskerNatRight]
  simp only [trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- `map₂ (h.hom ×ₘ 𝟙)` for `h : a ≫ b ≅ c`, through `trComp₂₁ h W`. -/
theorem map₂_prod_id_merge {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) :
    (tensorFun B).map₂ (h.hom ×ₘ 𝟙 (𝟙 W)) = (tensorRightComp a b W).inv ≫ (trComp₂₁ h W).hom := by
  simp only [trComp₂₁, trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.inv_hom_id_assoc]
  rfl

end WhiskeredJumpR

end

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

noncomputable section

section WhiskeredJumpR

variable (W : B)

/-- The jump under `t` whiskered by `− ⊗ U_W`, cell by cell. -/
def jumpUnderCellR (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (runitInv t ⊗ₘ 𝟙 W) ≫ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 W) ≅
      (lunitInv t ⊗ₘ 𝟙 W) ≫ ((S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 W) ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 W) :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso ((runitInv t ⊗ₘ 𝟙 W) ≫ ((𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 W))
      (whiskerRightEquivCounit (syllepsis t (z₁ ⊗ z₂)) W).symm ≪⊗≫
    whiskerLeftIso (runitInv t ⊗ₘ 𝟙 W)
      (whiskerRightIso (whiskerNatRight (braidNat (𝟙 t) S) (𝟙 W)) (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerRightIso (trComp₂₁ (braidUnitInvZeta t) W) (((S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 W) ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 W)) ≪⊗≫
    Iso.refl _

/-- **The whiskered jump distributes (right)**: `− ⊗ U_W` on `jumpUnderCell t S` is `jumpUnderCellR W t S`. -/
theorem trComp₂₃_jumpUnderCell (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    trComp₂₃ (jumpUnderCell t S) W = jumpUnderCellR W t S := by
  apply Iso.ext
  simp only [trComp₂₃, trWhisk, tensorRightComp₃, jumpUnderCell, jumpUnderCellR, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc]
  repeat rw [map₂_prod_id_comp]
  repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_prod_id_whiskerRight])
  rw [map₂_prod_id_rightUnitor_inv, map₂_prod_id_counit_inv]
  repeat (first | rw [map₂_prod_id_associator_hom] | rw [map₂_prod_id_associator_inv])
  rw [map₂_prod_id_square, map₂_prod_id_merge]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [iso_rightUnitor_inv_whiskerLeft_cancel, whiskerLeft_assoc_cancel, whiskerLeft_assocInv_exchange_cancel]

end WhiskeredJumpR

end

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-! ### The jump of an associator letter is the mate -/

/-- The left triangle inverted. -/
theorem assoc_left_triangle' (X Y Z : B) :
    assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ _ _ _).inv ≫ (assocUnit X Y Z).inv ▷ assoc X Y Z =
      (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
  have L := assoc_left_triangle X Y Z
  rw [← cancel_mono ((λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv), Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, ← L, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom]

/-- **The jump of the associator letter is the mate**: with counit `(assocUnit X' Y' Z').symm`, square
`assocNat f g h` and absorbing cell `assocCounit X Y Z`, the jump is `(assocInvNat f g h).symm` (up to `λ`). -/
theorem jumpOf_assoc_mate {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    jumpOf (assocUnit X' Y' Z').symm (assocNat f g h) (assocCounit X Y Z) =
      (assocInvNat f g h).symm ≪≫ (λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')).symm := by
  have E := (assocUnit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  have hN : (assocNat f g h).hom ▷ assocInv X' Y' Z' =
      (α_ _ _ _).hom ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ≫
        ((ρ_ _).hom ≫ (λ_ _).inv ≫ (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h)) ≫
        (α_ _ _ _).hom ≫ assoc X Y Z ◁ (assocInvNat f g h).inv ≫ (α_ _ _ _).inv := by
    rw [← E]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  rw [← cancel_mono ((λ_ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')).hom ≫ (assocInvNat f g h).hom)]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [jumpOf_hom, Iso.symm_inv, hN]
  calc _ = 𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫
          ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv) ⊗≫
        assocInv X Y Z ◁ ((assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        ((assocInv X Y Z ≫ assoc X Y Z) ◁ (assocInvNat f g h).inv ≫
          (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')) ⊗≫
        (assocInvNat f g h).hom := by
        bicategory
    _ = 𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        assocInv X Y Z ◁ ((assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        ((assocCounit X Y Z).hom ▷ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫
          𝟙 (X ⊗ (Y ⊗ Z)) ◁ (assocInvNat f g h).inv) ⊗≫
        (assocInvNat f g h).hom := by
        rw [whiskerLeft_hom_inv, whiskerLeft_id, whisker_exchange]
        bicategory
    _ = 𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        (assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z) ▷
          ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ ((assocInvNat f g h).inv ≫ (assocInvNat f g h).hom) := by
        bicategory
    _ = _ := by
        rw [assoc_right_triangle, Iso.inv_hom_id]
        bicategory

/-- **The jump of the inverse-associator letter is the mate**: with counit `assocCounit X' Y' Z'`, square
`assocInvNat f g h` and absorbing cell `(assocUnit X Y Z).symm`, the jump is `(assocNat f g h).symm` (up to `λ`). -/
theorem jumpOf_assocInv_mate {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    jumpOf (assocCounit X' Y' Z') (assocInvNat f g h) (assocUnit X Y Z).symm =
      (assocNat f g h).symm ≪≫ (λ_ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z')).symm := by
  have E := (assocCounit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  have hM : (assocInvNat f g h).hom ▷ assoc X' Y' Z' =
      (α_ _ _ _).hom ≫ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫
        (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocNat f g h).inv ≫
        (α_ _ _ _).inv := by
    rw [E]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  rw [← cancel_mono ((λ_ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z')).hom ≫ (assocNat f g h).hom)]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [jumpOf_hom, Iso.symm_hom, hM]
  calc _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
        assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
          (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom) ⊗≫
        assoc X Y Z ◁ ((assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
        ((assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).inv ≫
          (assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z')) ⊗≫
        (assocNat f g h).hom := by
        bicategory
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
        assoc X Y Z ◁ ((assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
        ((assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫
          𝟙 ((X ⊗ Y) ⊗ Z) ◁ (assocNat f g h).inv) ⊗≫
        (assocNat f g h).hom := by
        rw [whiskerLeft_inv_hom, whiskerLeft_id, whisker_exchange]
        bicategory
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ _ _ _).inv ≫ (assocUnit X Y Z).inv ▷ assoc X Y Z) ▷
          (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ ((assocNat f g h).inv ≫ (assocNat f g h).hom) := by
        bicategory
    _ = _ := by
        rw [assoc_left_triangle', Iso.inv_hom_id]
        bicategory

/-! ### The three inputs of S1 in the jump-shape vocabulary -/

theorem jumpUnderCell_eq_jumpOf (W : B) {Z : B} (S : unitObj B ⟶ Z) :
    jumpUnderCell W S = jumpOf (syllepsis W Z) (braidNat (𝟙 W) S) (braidUnitInvZeta W) := rfl

theorem jumpUnderCellL_eq_jumpOf (W t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderCellL W t S =
      jumpOf (whiskerLeftEquivCounit W (syllepsis t (z₁ ⊗ z₂))) (whiskerNatLeft (𝟙 W) (braidNat (𝟙 t) S))
        (tlComp₂₁ W (braidUnitInvZeta t)) := rfl

theorem jumpUnderCellR_eq_jumpOf (W t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderCellR W t S =
      jumpOf (whiskerRightEquivCounit (syllepsis t (z₁ ⊗ z₂)) W) (whiskerNatRight (braidNat (𝟙 t) S) (𝟙 W))
        (trComp₂₁ (braidUnitInvZeta t) W) := rfl

/-- L1a's split in the nested form: `Ŝ ▷ b'`, `β̂ ◁ R̂` (rebracketed), and the nested counits `nuComp`. -/
theorem syllepsisVar₁Split_eq_nuComp (u t Z : B) :
    syllepsisVar₁Split u t Z =
      whiskerRightIso (hexSVar₁ u t Z) (braid Z (u ⊗ t)) ≪≫
      whiskerLeftIso (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)
        (hexRVar₁ Z u t ≪⊗≫ Iso.refl ((((assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t)) ≫ assoc u Z t) ≫
          (𝟙 u ⊗ₘ braid Z t)) ≫ assocInv u t Z)) ≪≫
      nuComp (assocUnit u t Z).symm (nuComp (whiskerLeftEquivCounit u (syllepsis t Z))
        (nuComp (assocCounit u Z t) (nuComp (whiskerRightEquivCounit (syllepsis u Z) t) (assocUnit Z u t).symm))) := by
  ext
  simp only [syllepsisVar₁Split, nuComp, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `braidNat (𝟙 (u ⊗ t)) S` as an isomorphism equation (`braidNat_id_tensor_eq`). -/
theorem braidNat_id_tensor_eq_iso (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    braidNat (𝟙 (u ⊗ t)) S =
      whiskerRightIso (tensorIdLeft u t S).symm (braid (u ⊗ t) (z₁ ⊗ z₂)) ≪≫
      whiskerLeftIso ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) (hexSVar₁ u t (z₁ ⊗ z₂)) ≪≫
      compNat (assocNat (𝟙 u) (𝟙 t) S) (compNat (whiskerNatLeft (𝟙 u) (braidNat (𝟙 t) S))
        (compNat (assocInvNat (𝟙 u) S (𝟙 t)) (compNat (whiskerNatRight (braidNat (𝟙 u) S) (𝟙 t))
          (assocNat S (𝟙 u) (𝟙 t))))) ≪≫
      whiskerRightIso (hexSVar₁ u t (unitObj B)).symm (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ≪≫
      whiskerLeftIso (braid (u ⊗ t) (unitObj B)) (tensorIdRight S u t) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  exact braidNat_id_tensor_eq u t S

/-- `braidUnitInvZetaSplit` in the nested form: `rIOT ▷ b`, `_ ◁ Ŝ_I`, and the nested absorbing cells `zComp`. -/
theorem braidUnitInvZetaSplit_eq_zComp (u t : B) :
    braidUnitInvZetaSplit u t =
      whiskerRightIso (runitInvOfTensor u t) (braid (u ⊗ t) (unitObj B)) ≪≫
      whiskerLeftIso ((𝟙 u ⊗ₘ runitInv t) ≫ assocInv u t (unitObj B)) (hexSVar₁ u t (unitObj B)) ≪≫
      zComp (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 u ⊗ₘ runitInv t) (assocCounit u t (unitObj B)) ≪≫ ρ_ _)
        (zComp (tlComp₂₁ u (braidUnitInvZeta t))
          (zComp (whiskerRightIso (middleTwoUnitorRev' u t) (assocInv u (unitObj B) t) ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso (runitInv u ⊗ₘ 𝟙 t) (assocUnit u (unitObj B) t).symm ≪≫ ρ_ _)
            (zComp (trComp₂₁ (braidUnitInvZeta u) t) (lunitInvTensor' u t).symm))) := by
  ext
  simp only [braidUnitInvZetaSplit, zComp, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-! ### The core of the bundle jump (S1): `jumpUnderCell` at a bundle
`jumpUnderCell (u ⊗ t) S` is the jump under `t` inside `u ⊗ −`, the jump under `u` tensored with `t`, and the merge
`R̂(Z,u,t)⁻¹`, between the inverse 2-unitors `ρ•_{u,t}` (`runitInvOfTensor`), `μ•_{u,t}` (`middleTwoUnitorRev'`) and
`λ•_{u,t}` (`lunitInvTensor'`) — the same three cells as `braidUnitInvZetaSplit`. Inputs: `braidUnitInvZeta_tensor` (ζ),
`syllepsis_tensor_left` (ν), `hexSVar₁_isModif (𝟙 u) (𝟙 t) S` (`b_{(U,S)}`). -/

/-- **The split form of the bundle jump** `jumpUnderCell (u ⊗ t) S`: the jump under `t` whiskered by `U_u`
(`jumpUnderCellL u t S`), the jump under `u` whiskered by `U_t` (`jumpUnderCellR t u S`), the letter jump of
`a_{Z,u,t}` (`jumpOf (assocUnit Z u t).symm (assocNat S (𝟙 u) (𝟙 t)) (lunitInvTensor' u t).symm`, which inserts
`a ⊙ a•`, carries `(S ⊗ U_u) ⊗ U_t` across `a` and absorbs `L•_u ⊗ U_t ⊙ a_{I,u,t}` into `L•_{u⊗t}`), and the
bookkeeping between: `runitInvOfTensor`, `tensorIdLeft`, the mates `assocInvNat (𝟙 u) (𝟙 t) S`, `assocNat (𝟙 u) S (𝟙 t)`
of the `a`-letters, `middleTwoUnitorRev'`, `tensorIdRight`, and the hexagon `hexRVar₁ Z u t` last. This is the form the
jump algebra (`jumpOf_comp`, `jumpOf_assoc_mate`, …) produces from the three inputs of S1; it is this file's own
definition, consumed only by S2 (`jumpUnderStrand_tensor`). -/
def jumpUnderCellSplit (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    runitInv (u ⊗ t) ≫ (𝟙 (u ⊗ t) ⊗ₘ S) ≅ lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t)) ≫ braid (z₁ ⊗ z₂) (u ⊗ t) :=
  whiskerLeftIso (runitInv (u ⊗ t)) (tensorIdLeft u t S).symm ≪≫
    whiskerRightIso (runitInvOfTensor u t) ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ≪⊗≫
    whiskerLeftIso (𝟙 u ⊗ₘ runitInv t) (assocInvNat (𝟙 u) (𝟙 t) S).symm ≪⊗≫
    whiskerRightIso (jumpUnderCellL u t S) (assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' u t)
      ((𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t)) ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso (runitInv u ⊗ₘ 𝟙 t)
      (whiskerRightIso (assocNat (𝟙 u) S (𝟙 t)).symm ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂))) ≪⊗≫
    whiskerRightIso (jumpUnderCellR t u S)
      (assoc u (z₁ ⊗ z₂) t ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
    whiskerRightIso (jumpOf (assocUnit (z₁ ⊗ z₂) u t).symm (assocNat S (𝟙 u) (𝟙 t)) (lunitInvTensor' u t).symm)
      ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso (lunitInv (u ⊗ t))
      (whiskerRightIso (tensorIdRight S u t) (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫
        assoc u (z₁ ⊗ z₂) t ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso (lunitInv (u ⊗ t)) (whiskerLeftIso (S ⊗ₘ 𝟙 (u ⊗ t)) (hexRVar₁ (z₁ ⊗ z₂) u t).symm)

/-- **(S1) The bundle jump at the cell level**: `jumpUnderCell (u ⊗ t) S` is `jumpUnderCellSplit u t S`. -/
theorem jumpUnderCell_tensor (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderCell (u ⊗ t) S = jumpUnderCellSplit u t S := by
  rw [jumpUnderCell_eq_jumpOf, syllepsis_tensor_var₁, syllepsisVar₁Split_eq_nuComp, braidNat_id_tensor_eq_iso,
    braidUnitInvZeta_tensor, braidUnitInvZetaSplit_eq_zComp]
  rw [jumpOf_cancel_left, jumpOf_pull_kappa, jumpOf_cancel_right, jumpOf_pull_nu, jumpOf_pull_tau, jumpOf_pull_rho]
  rw [jumpOf_comp, jumpOf_comp, jumpOf_comp, jumpOf_comp]
  rw [jumpOf_whiskerLeft, jumpOf_assoc_mate, jumpOf_pull_rho, jumpOf_whiskerLeft, jumpOf_assocInv_mate]
  rw [← jumpUnderCellL_eq_jumpOf, ← jumpUnderCellR_eq_jumpOf]
  ext
  simp only [jumpUnderCellSplit, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-! ### The transport bricks (a1c63's, in their naturality form `braidNat (𝟙 Z) f` / `crossNat`; placeholders here) -/

/-- **The transport brick** (G4's `g1eASrcAcross1`): the source `E : I → v₁ ⊗ v₂` inserted after the block crossing
`⟦Z ▷ (w₁ w₄)⟧` between `w₁` and `w₄` is carried back before it, the crossing becoming `⟦Z ▷ (w₁ v₁ v₂ w₄)⟧`: the
pseudonaturality squares of the three letters `a•_{z₁,z₂,W}`, `b_{Z,W}`, `a_{w₁,w₄,Z}` at the event
`U_{w₁} ⊗ ins_{w₄} E : W = w₁ ⊗ w₄ → w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))` (`assocInvNat`, `braidNat (𝟙 Z) _`, `assocNat`), pasted
(`compNat`), with the end letters `tensorIdLeft` (the unit of `Z`) and `srcRegroup` (the nesting letters of the grown
strand absorb the insertion). The `T`-less twin of `srcAcrossCore`. -/
def srcAcrossBlock₂ {z₁ z₂ : B} (w₁ v₁ v₂ w₄ : B) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    crossBlock₂ z₁ z₂ w₁ w₄ ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns w₄ E))) ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄ :=
  (compNat (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 w₁ ⊗ₘ srcIns w₄ E) ≪≫
      whiskerLeftIso (assocInv z₁ z₂ (w₁ ⊗ w₄)) (tensorIdLeft z₁ z₂ (𝟙 w₁ ⊗ₘ srcIns w₄ E)))
    (compNat (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ srcIns w₄ E))
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (𝟙 w₁) (srcIns w₄ E) (𝟙 (z₁ ⊗ z₂)))
          (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 v₁ ⊗ₘ assoc v₂ w₄ (z₁ ⊗ z₂)))) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assoc w₁ w₄ (z₁ ⊗ z₂)) (tlComp₂₁ w₁ (srcRegroup E w₄ (z₁ ⊗ z₂)).symm)))).symm

/-- The first end letter of the stacked brick: the event before the crossing (`U_{w₁} ⊗ ins_{w₄ ⊗ T} E` under
`U_{z₁} ⊗ U_{z₂}`) carried across the nesting letters of `crossBlock₄T` onto the strand `W = w₁ ⊗ w₄` beside the rest
`T` (`srcRegroupInv`, `assocInvNat (𝟙 w₁)`, `assocInvNat (𝟙 z₁) (𝟙 z₂)`, `tensorIdLeft`). -/
def srcAcrossBlock₂T_h₁ {z₁ z₂ : B} (w₁ v₁ v₂ w₄ T : B) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ T) E))) ≫
        ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 w₁ ⊗ₘ ((𝟙 v₁ ⊗ₘ assocInv v₂ w₄ T) ≫ assocInv v₁ (v₂ ⊗ w₄) T)) ≫
          assocInv w₁ (v₁ ⊗ (v₂ ⊗ w₄)) T))) ≫ assocInv z₁ z₂ ((w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) ⊗ T)) ≅
      ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ T)) ≫ assocInv z₁ z₂ ((w₁ ⊗ w₄) ⊗ T)) ≫
        (𝟙 (z₁ ⊗ z₂) ⊗ₘ ((𝟙 w₁ ⊗ₘ srcIns w₄ E) ⊗ₘ 𝟙 T)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tlComp₂₂ z₁ (tlComp₂₂ z₂
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ w₁ (srcRegroupInv E w₄ T).symm) (assocInv w₁ (v₁ ⊗ (v₂ ⊗ w₄)) T) ≪≫
        assocInvNat (𝟙 w₁) (srcIns w₄ E) (𝟙 T))))
      (assocInv z₁ z₂ ((w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) ⊗ T)) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ T))
      (assocInvNat (𝟙 z₁) (𝟙 z₂) ((𝟙 w₁ ⊗ₘ srcIns w₄ E) ⊗ₘ 𝟙 T)) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerLeftIso ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ T)) ≫ assocInv z₁ z₂ ((w₁ ⊗ w₄) ⊗ T))
      (tensorIdLeft z₁ z₂ ((𝟙 w₁ ⊗ₘ srcIns w₄ E) ⊗ₘ 𝟙 T))

/-- The last end letter of the stacked brick: the event after the crossing, beside `Z ⊗ T`, through the nesting letters
of `crossBlock₄T` to its form `U_{w₁} ⊗ ins_{w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T))} E` (`tensorIdRight`, `assocNat (𝟙 w₁)`,
`srcRegroup`, and `srcBottomPast` for the last letter `U_{w₄} ⊗ a_{z₁,z₂,T}`). -/
def srcAcrossBlock₂T_h₇ {z₁ z₂ : B} (w₁ v₁ v₂ w₄ T : B) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    ((𝟙 w₁ ⊗ₘ srcIns w₄ E) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≫
        (assoc w₁ (v₁ ⊗ (v₂ ⊗ w₄)) ((z₁ ⊗ z₂) ⊗ T) ≫
          (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) ((z₁ ⊗ z₂) ⊗ T) ≫
            (𝟙 v₁ ⊗ₘ (assoc v₂ w₄ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 v₂ ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T))))))) ≅
      (assoc w₁ w₄ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T))) ≫
        (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T))) E) :=
  whiskerRightIso (tensorIdRight (𝟙 w₁ ⊗ₘ srcIns w₄ E) (z₁ ⊗ z₂) T) _ ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 w₁) (srcIns w₄ E) (𝟙 ((z₁ ⊗ z₂) ⊗ T)))
      (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) ((z₁ ⊗ z₂) ⊗ T) ≫
        (𝟙 v₁ ⊗ₘ (assoc v₂ w₄ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 v₂ ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T)))))) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc w₁ w₄ ((z₁ ⊗ z₂) ⊗ T)) (tlComp₂₂ w₁
      (whiskerLeftIso (srcIns w₄ E ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ T))
        (whiskerLeftIso (assoc v₁ (v₂ ⊗ w₄) ((z₁ ⊗ z₂) ⊗ T))
          (tensorLeftComp v₁ (assoc v₂ w₄ ((z₁ ⊗ z₂) ⊗ T)) (𝟙 v₂ ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T))).symm) ≪⊗≫
        whiskerRightIso (srcRegroup E w₄ ((z₁ ⊗ z₂) ⊗ T)).symm (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T))) ≪⊗≫
        (srcBottomPast E (𝟙 w₄ ⊗ₘ assoc z₁ z₂ T)).symm)) ≪≫
    (α_ _ _ _).symm

/-- **The stacked transport brick** (G4's `g1eASrcAcross2`): the same with the stacking `T` above `w₄`; the instance
of `srcAcrossCore` at the event `U_{w₁} ⊗ ins_{w₄} E` on `W = w₁ ⊗ w₄` (`evZ = 𝟙 Z`), with the nesting letters of
`crossBlock₂T`/`crossBlock₄T` and the end letters `srcAcrossBlock₂T_h₁`, `srcAcrossBlock₂T_h₇`, up to the bracketing
of the five letters. -/
def srcAcrossBlock₂T {z₁ z₂ : B} (w₁ v₁ v₂ w₄ T : B) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    crossBlock₂T z₁ z₂ w₁ w₄ T ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T))) E) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ T) E))) ≫ crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ T :=
  whiskerRightIso (α_ _ _ _).symm (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ T))) E) ≪≫
    srcAcrossCore (srcAcrossBlock₂T_h₁ w₁ v₁ v₂ w₄ T E) (srcAcrossBlock₂T_h₇ w₁ v₁ v₂ w₄ T E) ≪≫
    whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ T) E))) (α_ _ _ _)

end

end BraidedMonoidalBicategory
end Cattrace

