import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirrorCross
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Cells at the SOURCE LETTER of a left passenger route (abstract, any bicategory)

Proved, no `sorry`, over an ARBITRARY bicategory, Mathlib only (proved by SHEAF G4 hand PS2, 2026-12-02). The route of the
passenger starts at a source letter `c_z` that gives the passenger letter up on its right, `ρ : c ⊙ b_z ≅ c_z` (a tensorator; the
route start is `ρ.symm`). Squares of a cell that involves the source letter and the letter BEFORE it, each to be lifted by
`Passenger.passCrossL_whisker` and `Passenger.passHead_cell`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror`, `….PassMirrorCross`):

* `srcRoute_swap` — a cell `κ : p ⊙ c ≅ c' ⊙ p'` that moves the source letter one letter LEFT; the letter `p'` it has passed becomes
  the first letter of the route, crossed by `k`. Hypothesis: `κ` at the source letter with its passenger is the pasting of `κ` and
  `k`, the splits exchanged. Two cancellations.
* `srcRoute_merge` — a cell `m : d ⊙ c ≅ c'` that merges the letter before the source letter into it. Hypothesis: `m` at the source
  letter with its passenger is `m` between the two splits. One cancellation.
* `passHead_absorb_merge` — the passenger square of a cell that merges the box with the ROUTE letter before it.
* `crossNat_of_cube_inv` — a cube whose paths run against the passenger, read as a naturality hypothesis.

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The source letter passes the letter before it.** -/
theorem srcRoute_swap {U W W' V : C} {p : U ⟶ W} {c cz : W ⟶ V} {bz : V ⟶ V} (ρ : c ≫ bz ≅ cz) {c' cz' : U ⟶ W'}
    {bz' : W' ⟶ W'} (ρ' : c' ≫ bz' ≅ cz') (p' : W' ⟶ V) (k : bz' ≫ p' ≅ p' ≫ bz) (κ : p ≫ c ≅ c' ≫ p')
    (κz : p ≫ cz ≅ cz' ≫ p')
    (hcomp : κz.hom = p ◁ ρ.inv ≫ (α_ p c bz).inv ≫ κ.hom ▷ bz ≫ (α_ c' p' bz).hom ≫ c' ◁ k.inv ≫ (α_ c' bz' p').inv ≫
      ρ'.hom ▷ p') :
    (whiskerLeftIso p ρ.symm ≪≫ (α_ p c bz).symm).hom ≫ κ.hom ▷ bz = κz.hom ≫ (passCrossL p' k ρ'.symm).hom := by
  simp only [passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hcomp]
  symm
  calc _ = 𝟙 _ ⊗≫ p ◁ ρ.inv ⊗≫ κ.hom ▷ bz ⊗≫ c' ◁ k.inv ⊗≫ (ρ'.hom ≫ ρ'.inv) ▷ p' ⊗≫ c' ◁ k.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ p ◁ ρ.inv ⊗≫ κ.hom ▷ bz ⊗≫ c' ◁ (k.inv ≫ k.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The letter before the source letter merges into it.** -/
theorem srcRoute_merge {U W V : C} {d : U ⟶ W} {c cz : W ⟶ V} {bz : V ⟶ V} (ρ : c ≫ bz ≅ cz) {c' cz' : U ⟶ V}
    (ρ' : c' ≫ bz ≅ cz') (m : d ≫ c ≅ c') (mz : d ≫ cz ≅ cz')
    (hcomp : mz.hom = d ◁ ρ.inv ≫ (α_ d c bz).inv ≫ m.hom ▷ bz ≫ ρ'.hom) :
    (whiskerLeftIso d ρ.symm ≪≫ (α_ d c bz).symm).hom ≫ m.hom ▷ bz = mz.hom ≫ ρ'.symm.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [hcomp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The passenger square of a cell that merges the box with the ROUTE letter before it** (the shape of `unitBlockMerge` at a
composite first factor, with the interchange): `m : c ⊙ b_N ≅ b_{Nc}`, `m_z : c ⊙ b_{zN} ≅ b_{zNc}`; the passenger letter crosses `c` by
`k`. If `m_z` is the pasting of the split, the crossing (inverted), `m` and the merge with the merged box (`hcomp`), then the passenger
iso through `c`, followed by `m_z`, is `m` followed by the passenger iso of the merged box. -/
theorem passHead_absorb_merge {Y U W V : C} {l lz : Y ⟶ U} {bz₀ : U ⟶ U} (c : U ⟶ W) {bz : W ⟶ W} (bN : W ⟶ V)
    {bzN : W ⟶ V} {bNc bzNc : U ⟶ V} (m : c ≫ bN ≅ bNc) (mz : c ≫ bzN ≅ bzNc) (k : bz₀ ≫ c ≅ c ≫ bz) (μ : bz ≫ bN ≅ bzN)
    (μ' : bz₀ ≫ bNc ≅ bzNc) (χ : lz ≅ l ≫ bz₀)
    (hcomp : mz.hom = c ◁ μ.inv ≫ (α_ c bz bN).inv ≫ k.inv ▷ bN ≫ (α_ bz₀ c bN).hom ≫ bz₀ ◁ m.hom ≫ μ'.hom) :
    (passHead bN μ (passCrossL c k χ)).hom ≫ (α_ l c bzN).hom ≫ l ◁ mz.hom =
      (α_ lz c bN).hom ≫ lz ◁ m.hom ≫ (passHead bNc μ' χ).hom := by
  have h' : c ◁ μ.hom ≫ mz.hom = (α_ c bz bN).inv ≫ k.inv ▷ bN ≫ (α_ bz₀ c bN).hom ≫ bz₀ ◁ m.hom ≫ μ'.hom := by
    rw [hcomp, whiskerLeft_hom_inv_assoc]
  simp only [passHead, passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (χ.hom ▷ c) ▷ bN ⊗≫ l ◁ (k.hom ▷ bN) ⊗≫ l ◁ (c ◁ μ.hom ≫ mz.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ c) ▷ bN ⊗≫ l ◁ ((k.hom ≫ k.inv) ▷ bN) ⊗≫ l ◁ (bz₀ ◁ m.hom) ⊗≫ l ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ (c ≫ bN) ≫ (l ≫ bz₀) ◁ m.hom) ⊗≫ l ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (lz ◁ m.hom ≫ χ.hom ▷ bNc) ⊗≫ l ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- A landed CUBE whose two three-face paths run AGAINST the passenger (the cell `κ` and the crossings inverted), read as the
naturality hypothesis `hN` of `Passenger.passCrossL_cell` for `κ : p₁ ⊙ p₂ ≅ q₁ ⊙ q₂`: both paths inverted
(companion of `Passenger.crossNat_of_cube`). -/
theorem crossNat_of_cube_inv {W V V' U : C} {bz : W ⟶ W} {p₁ : W ⟶ V} {bz₁ : V ⟶ V} {p₂ : V ⟶ V'} {bz₂ : V' ⟶ V'}
    {q₁ : W ⟶ U} {bu : U ⟶ U} {q₂ : U ⟶ V'} (κ : p₁ ≫ p₂ ≅ q₁ ≫ q₂) (k₁ : bz ≫ p₁ ≅ p₁ ≫ bz₁)
    (k₂ : bz₁ ≫ p₂ ≅ p₂ ≫ bz₂) (k₁' : bz ≫ q₁ ≅ q₁ ≫ bu) (k₂' : bu ≫ q₂ ≅ q₂ ≫ bz₂)
    (h : 𝟙 (q₁ ≫ q₂ ≫ bz₂) ⊗≫ κ.inv ▷ bz₂ ⊗≫ p₁ ◁ k₂.inv ⊗≫ k₁.inv ▷ p₂ ⊗≫ 𝟙 (bz ≫ p₁ ≫ p₂) =
      𝟙 (q₁ ≫ q₂ ≫ bz₂) ⊗≫ q₁ ◁ k₂'.inv ⊗≫ k₁'.inv ▷ q₂ ⊗≫ bz ◁ κ.inv ⊗≫ 𝟙 (bz ≫ p₁ ≫ p₂)) :
    (crossPaste k₁ k₂).hom ≫ κ.hom ▷ bz₂ = bz ◁ κ.hom ≫ (crossPaste k₁' k₂').hom := by
  have hi : (crossPaste k₁ k₂ ≪≫ whiskerRightIso κ bz₂).inv = (whiskerLeftIso bz κ ≪≫ crossPaste k₁' k₂').inv := by
    simp only [crossPaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    calc _ = 𝟙 _ ⊗≫ (𝟙 (q₁ ≫ q₂ ≫ bz₂) ⊗≫ κ.inv ▷ bz₂ ⊗≫ p₁ ◁ k₂.inv ⊗≫ k₁.inv ▷ p₂ ⊗≫ 𝟙 (bz ≫ p₁ ≫ p₂)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (q₁ ≫ q₂ ≫ bz₂) ⊗≫ q₁ ◁ k₂'.inv ⊗≫ k₁'.inv ▷ q₂ ⊗≫ bz ◁ κ.inv ⊗≫ 𝟙 (bz ≫ p₁ ≫ p₂)) ⊗≫ 𝟙 _ := by
          rw [h]
      _ = _ := by
          bicategory
  exact (Iso.inv_eq_inv _ _).mp hi

end Cattrace.Passenger
