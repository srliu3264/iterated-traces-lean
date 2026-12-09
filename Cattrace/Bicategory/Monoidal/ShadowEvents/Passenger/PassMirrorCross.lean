import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Cells of the left part against a passenger that comes from the LEFT (abstract, any bicategory)

Proved, no `sorry`, over an ARBITRARY bicategory, Mathlib only (proved by SHEAF G4 hand PS2, 2026-12-02). Companion of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror` for a left route `χ : l_z ≅ l ⊙ b_z`: the squares that a cell of the
LEFT PART `l` has with the route, to be used as the hypothesis `h` of `Passenger.passHead_cell`.

* `leftRoute e ρ : e ⊙ c_z ≅ (e ⊙ c) ⊙ b_z` — the left route of a word `e ⊙ c_z` whose last letter gives up the passenger letter
  (`ρ : c ⊙ b_z ≅ c_z`, a tensorator read backwards);
* `leftRoute_insert` — the cell `e ⊙ c ≅ e ⊙ c' ⊙ b` that inserts a letter `β` after `e` (`u : e ⊙ β ≅ e`) and moves it past `c`
  (`n : c' ⊙ b ≅ β ⊙ c`): if the mover at the letter with its passenger is the pasting of the mover and of the crossing `k` of the
  passenger letter (`hcomp`), then the route before the cell, followed by the cell, is the cell at the letter with its passenger
  followed by the route after it, which crosses `b`. Two cancellations and one interchange.
* `leftRoute_natComp`, `leftRoute_merge` — a cell of the left part at a composite source; a cell that merges the last letter of the
  left part with the first crossed letter.
* `passHead_split`, `passHead_merge` — the passenger square of a cell that splits the first letter off the box, and of a cell that
  merges the box with the letter after it.

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

variable {C : Type u} [Bicategory.{w, v} C]

/-- The left route of a word `e ⊙ c_z`: the last letter gives up the passenger letter `b_z` on its right. -/
def leftRoute {Y I W : C} (e : Y ⟶ I) {c cz : I ⟶ W} {bz : W ⟶ W} (ρ : c ≫ bz ≅ cz) : e ≫ cz ≅ (e ≫ c) ≫ bz :=
  whiskerLeftIso e ρ.symm ≪≫ (α_ e c bz).symm

/-- The cell that inserts a letter `β` after `e` and moves it past the next letter `c`, which becomes `c' ⊙ b`. -/
def insertMove {Y I W W' : C} (e : Y ⟶ I) {β : I ⟶ I} (u : e ≫ β ≅ e) {c : I ⟶ W} {c' : I ⟶ W'} {b : W' ⟶ W}
    (n : c' ≫ b ≅ β ≫ c) : e ≫ c ≅ e ≫ c' ≫ b :=
  whiskerRightIso u.symm c ≪≫ α_ e β c ≪≫ whiskerLeftIso e n.symm

/-- The route after an inserted letter `b`: through `b` by the crossing `k`, on the right-nested word `e ⊙ c_z' ⊙ b`. -/
def leftRouteThrough {Y I W W' : C} (e : Y ⟶ I) {c' cz' : I ⟶ W'} {bz' : W' ⟶ W'} (ρ' : c' ≫ bz' ≅ cz') (b : W' ⟶ W)
    {bz : W ⟶ W} (k : bz' ≫ b ≅ b ≫ bz) : e ≫ cz' ≫ b ≅ (e ≫ c' ≫ b) ≫ bz :=
  (α_ e cz' b).symm ≪≫ passCrossL b k (leftRoute e ρ') ≪≫ whiskerRightIso (α_ e c' b) bz

/-- **The route of a left passenger against an inserted and moved letter.** -/
theorem leftRoute_insert {Y I W W' : C} (e : Y ⟶ I) {β : I ⟶ I} (u : e ≫ β ≅ e) {c cz : I ⟶ W} {bz : W ⟶ W}
    (ρ : c ≫ bz ≅ cz) {c' cz' : I ⟶ W'} {bz' : W' ⟶ W'} (ρ' : c' ≫ bz' ≅ cz') (b : W' ⟶ W) (n : c' ≫ b ≅ β ≫ c)
    (nz : cz' ≫ b ≅ β ≫ cz) (k : bz' ≫ b ≅ b ≫ bz)
    (hcomp : nz.inv = β ◁ ρ.inv ≫ (α_ β c bz).inv ≫ n.inv ▷ bz ≫ (α_ c' b bz).hom ≫ c' ◁ k.inv ≫ (α_ c' bz' b).inv ≫
      ρ'.hom ▷ b) :
    (leftRoute e ρ).hom ≫ (insertMove e u n).hom ▷ bz = (insertMove e u nz).hom ≫ (leftRouteThrough e ρ' b k).hom := by
  simp only [leftRoute, insertMove, leftRouteThrough, passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [hcomp]
  symm
  calc _ = 𝟙 _ ⊗≫ u.inv ▷ cz ⊗≫ e ◁ (β ◁ ρ.inv) ⊗≫ e ◁ (n.inv ▷ bz) ⊗≫ e ◁ (c' ◁ k.inv) ⊗≫
          e ◁ ((ρ'.hom ≫ ρ'.inv) ▷ b) ⊗≫ e ◁ (c' ◁ k.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ u.inv ▷ cz ⊗≫ e ◁ (β ◁ ρ.inv) ⊗≫ e ◁ (n.inv ▷ bz) ⊗≫ e ◁ (c' ◁ (k.inv ≫ k.hom)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (u.inv ▷ cz ≫ (e ≫ β) ◁ ρ.inv) ⊗≫ e ◁ (n.inv ▷ bz) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (e ◁ ρ.inv ≫ u.inv ▷ (c ≫ bz)) ⊗≫ e ◁ (n.inv ▷ bz) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The crossing of two letters `p₁ ⊙ p₂` to the right, pasted from the crossings of each. -/
def crossPaste {W V V' : C} {bz : W ⟶ W} {p₁ : W ⟶ V} {bz' : V ⟶ V} {p₂ : V ⟶ V'} {bz'' : V' ⟶ V'}
    (k₁ : bz ≫ p₁ ≅ p₁ ≫ bz') (k₂ : bz' ≫ p₂ ≅ p₂ ≫ bz'') : bz ≫ (p₁ ≫ p₂) ≅ (p₁ ≫ p₂) ≫ bz'' :=
  (α_ bz p₁ p₂).symm ≪≫ whiskerRightIso k₁ p₂ ≪≫ α_ p₁ bz' p₂ ≪≫ whiskerLeftIso p₁ k₂ ≪≫ (α_ p₁ p₂ bz'').symm

/-- A cell `ω` of the left part passes one more crossing (mirror of `Passenger.passCross_whisker`). -/
theorem passCrossL_whisker {Y W V' : C} {l lz l' lz' : Y ⟶ W} {bz : W ⟶ W} (a' : W ⟶ V') {bz' : V' ⟶ V'}
    (kz : bz ≫ a' ≅ a' ≫ bz') (χ : lz ≅ l ≫ bz) (χ' : lz' ≅ l' ≫ bz) (ω : l ⟶ l') (ωz : lz ⟶ lz')
    (h : χ.hom ≫ ω ▷ bz = ωz ≫ χ'.hom) :
    (passCrossL a' kz χ).hom ≫ (ω ▷ a') ▷ bz' = ωz ▷ a' ≫ (passCrossL a' kz χ').hom := by
  simp only [passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ χ.hom ▷ a' ⊗≫ (l ◁ kz.hom ≫ ω ▷ (a' ≫ bz')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ χ.hom ▷ a' ⊗≫ (ω ▷ (bz ≫ a') ≫ l' ◁ kz.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (χ.hom ≫ ω ▷ bz) ▷ a' ⊗≫ l' ◁ kz.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- A cell `κ : p ≅ q` of the letter being crossed, natural for the passenger (`hN`), passes the crossing (mirror of
`Passenger.passCross_cell`). -/
theorem passCrossL_cell {Y W V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} {p q : W ⟶ V'} (κ : p ≅ q) {bz' : V' ⟶ V'}
    (kp : bz ≫ p ≅ p ≫ bz') (kq : bz ≫ q ≅ q ≫ bz') (hN : kp.hom ≫ κ.hom ▷ bz' = bz ◁ κ.hom ≫ kq.hom)
    (χ : lz ≅ l ≫ bz) :
    (passCrossL p kp χ).hom ≫ (l ◁ κ.hom) ▷ bz' = lz ◁ κ.hom ≫ (passCrossL q kq χ).hom := by
  simp only [passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ χ.hom ▷ p ⊗≫ l ◁ (kp.hom ≫ κ.hom ▷ bz') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ p ≫ (l ≫ bz) ◁ κ.hom) ⊗≫ l ◁ kq.hom ⊗≫ 𝟙 _ := by
        rw [hN]
        bicategory
    _ = 𝟙 _ ⊗≫ (lz ◁ κ.hom ≫ χ.hom ▷ q) ⊗≫ l ◁ kq.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- A landed CUBE (two three-face paths, written with `⊗≫`) read as the naturality hypothesis `hN` of `passCrossL_cell` for a cell
`κ : p₁ ⊙ p₂ ≅ q₁ ⊙ q₂` of two crossed letters (mirror of `Passenger.passNat_of_cube_front`). -/
theorem crossNat_of_cube {W V V' U : C} {bz : W ⟶ W} {p₁ : W ⟶ V} {bz' : V ⟶ V} {p₂ : V ⟶ V'} {bz'' : V' ⟶ V'}
    {q₁ : W ⟶ U} {bu : U ⟶ U} {q₂ : U ⟶ V'} (κ : p₁ ≫ p₂ ≅ q₁ ≫ q₂) (k₁ : bz ≫ p₁ ≅ p₁ ≫ bz')
    (k₂ : bz' ≫ p₂ ≅ p₂ ≫ bz'') (k₁' : bz ≫ q₁ ≅ q₁ ≫ bu) (k₂' : bu ≫ q₂ ≅ q₂ ≫ bz'')
    (h : 𝟙 (bz ≫ p₁ ≫ p₂) ⊗≫ k₁.hom ▷ p₂ ⊗≫ p₁ ◁ k₂.hom ⊗≫ κ.hom ▷ bz'' ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ bz'') =
      𝟙 (bz ≫ p₁ ≫ p₂) ⊗≫ bz ◁ κ.hom ⊗≫ k₁'.hom ▷ q₂ ⊗≫ q₁ ◁ k₂'.hom ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ bz'')) :
    (crossPaste k₁ k₂).hom ≫ κ.hom ▷ bz'' = bz ◁ κ.hom ≫ (crossPaste k₁' k₂').hom := by
  simp only [crossPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (𝟙 (bz ≫ p₁ ≫ p₂) ⊗≫ k₁.hom ▷ p₂ ⊗≫ p₁ ◁ k₂.hom ⊗≫ κ.hom ▷ bz'' ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ bz'')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (bz ≫ p₁ ≫ p₂) ⊗≫ bz ◁ κ.hom ⊗≫ k₁'.hom ▷ q₂ ⊗≫ q₁ ◁ k₂'.hom ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ bz'')) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by
        bicategory

/-- **A cell of the left part at a composite source** (the shape of the naturality of a transformation at a composite 1-cell,
`lunitInvNat_comp_hom`): the source `c ⊙ b_z` followed by `p`; the cell `ω : c ⊙ p ≅ e ⊙ d` at `c`, `ω_z` at `c ⊙ b_z`; if `ω_z` is the
pasting of the crossing `k` of `p`, of `ω`, and of the merge `ρ : d ⊙ b_z' ≅ d_z`, then the route through `p`, followed by `ω`, is
`ω_z` followed by the route out of `d_z`. One cancellation. -/
theorem leftRoute_natComp {Y W V I : C} {c : Y ⟶ W} {bz : W ⟶ W} {p : W ⟶ V} {bz' : V ⟶ V} (k : bz ≫ p ≅ p ≫ bz')
    (e : Y ⟶ I) {d dz : I ⟶ V} (ω : c ≫ p ≅ e ≫ d) (ωz : (c ≫ bz) ≫ p ≅ e ≫ dz) (ρ : d ≫ bz' ≅ dz)
    (hcomp : ωz.hom = (α_ c bz p).hom ≫ c ◁ k.hom ≫ (α_ c p bz').inv ≫ ω.hom ▷ bz' ≫ (α_ e d bz').hom ≫ e ◁ ρ.hom) :
    (passCrossL p k (Iso.refl (c ≫ bz))).hom ≫ ω.hom ▷ bz' = ωz.hom ≫ (leftRoute e ρ).hom := by
  simp only [passCrossL, leftRoute, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hcomp]
  symm
  calc _ = 𝟙 _ ⊗≫ c ◁ k.hom ⊗≫ ω.hom ▷ bz' ⊗≫ e ◁ (ρ.hom ≫ ρ.inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- **A cell that merges the last letter of the left part with the first crossed letter** (the shape of `unitBlockMerge` at a
composite): `m : d ⊙ c₆ ≅ c`, `m_z : d_z ⊙ c₆ ≅ c_z`; if `m_z` is the pasting of the split `ρ`, the crossing `k` of `c₆`, `m`, and the
merge `ρ' : c ⊙ b_z' ≅ c_z`, then the route out of `d_z` and through `c₆`, followed by `m`, is `m_z` followed by the route out of
`c_z`. One cancellation. -/
theorem leftRoute_merge {Y I V W : C} (e : Y ⟶ I) {d dz : I ⟶ V} {bz : V ⟶ V} (ρ : d ≫ bz ≅ dz) (c₆ : V ⟶ W) {bz' : W ⟶ W}
    (k : bz ≫ c₆ ≅ c₆ ≫ bz') {c cz : I ⟶ W} (m : d ≫ c₆ ≅ c) (mz : dz ≫ c₆ ≅ cz) (ρ' : c ≫ bz' ≅ cz)
    (hcomp : mz.hom = ρ.inv ▷ c₆ ≫ (α_ d bz c₆).hom ≫ d ◁ k.hom ≫ (α_ d c₆ bz').inv ≫ m.hom ▷ bz' ≫ ρ'.hom) :
    (passCrossL c₆ k (leftRoute e ρ)).hom ≫ ((α_ e d c₆).hom ≫ e ◁ m.hom) ▷ bz' =
      ((α_ e dz c₆).hom ≫ e ◁ mz.hom) ≫ (leftRoute e ρ').hom := by
  simp only [passCrossL, leftRoute, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hcomp]
  symm
  calc _ = 𝟙 _ ⊗≫ e ◁ (ρ.inv ▷ c₆) ⊗≫ e ◁ (d ◁ k.hom) ⊗≫ e ◁ (m.hom ▷ bz') ⊗≫ e ◁ (ρ'.hom ≫ ρ'.inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- **The passenger square of a cell that splits the first letter off the box** (the shape of the associativity of a tensorator):
`s : b_N ≅ b_N₁ ⊙ q`, `s_z : b_{zN} ≅ b_{zN₁} ⊙ q`; if the merge followed by `s_z` is `s` followed by the merge with the first
letter (`hcomp`), then the passenger iso followed by `s_z` is `s` followed by the passenger iso of the first letter. -/
theorem passHead_split {Y W V V₁ : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V} (bN₁ : W ⟶ V₁)
    {bzN₁ : W ⟶ V₁} (q : V₁ ⟶ V) (s : bN ≅ bN₁ ≫ q) (sz : bzN ≅ bzN₁ ≫ q) (μ : bz ≫ bN ≅ bzN) (μ₁ : bz ≫ bN₁ ≅ bzN₁)
    (χ : lz ≅ l ≫ bz) (hcomp : μ.hom ≫ sz.hom = bz ◁ s.hom ≫ (α_ bz bN₁ q).inv ≫ μ₁.hom ▷ q) :
    (passHead bN μ χ).hom ≫ l ◁ sz.hom =
      lz ◁ s.hom ≫ (α_ lz bN₁ q).inv ≫ (passHead bN₁ μ₁ χ).hom ▷ q ≫ (α_ l bzN₁ q).hom := by
  simp only [passHead, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ χ.hom ▷ bN ⊗≫ l ◁ (μ.hom ≫ sz.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ bN ≫ (l ≫ bz) ◁ s.hom) ⊗≫ l ◁ (μ₁.hom ▷ q) ⊗≫ 𝟙 _ := by
        rw [hcomp]
        bicategory
    _ = 𝟙 _ ⊗≫ (lz ◁ s.hom ≫ χ.hom ▷ (bN₁ ≫ q)) ⊗≫ l ◁ (μ₁.hom ▷ q) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **The passenger square of a cell that merges the box with the letter after it** (the shape of `unitBlockMerge_comp_right`):
`m : b_N ⊙ c ≅ b_{Nc}`, `m_z : b_{zN} ⊙ c ≅ b_{zNc}`; if the merge followed by `m_z` is `m` followed by the merge with the merged
box (`hcomp`), then the passenger iso followed by `m_z` is `m` followed by the passenger iso of the merged box. -/
theorem passHead_merge {Y W V U : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V} (c : V ⟶ U)
    {bNc bzNc : W ⟶ U} (m : bN ≫ c ≅ bNc) (mz : bzN ≫ c ≅ bzNc) (μ : bz ≫ bN ≅ bzN) (μ' : bz ≫ bNc ≅ bzNc)
    (χ : lz ≅ l ≫ bz) (hcomp : μ.hom ▷ c ≫ mz.hom = (α_ bz bN c).hom ≫ bz ◁ m.hom ≫ μ'.hom) :
    (passHead bN μ χ).hom ▷ c ≫ (α_ l bzN c).hom ≫ l ◁ mz.hom =
      (α_ lz bN c).hom ≫ lz ◁ m.hom ≫ (passHead bNc μ' χ).hom := by
  simp only [passHead, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (χ.hom ▷ bN) ▷ c ⊗≫ l ◁ (μ.hom ▷ c ≫ mz.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ (bN ≫ c) ≫ (l ≫ bz) ◁ m.hom) ⊗≫ l ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [hcomp]
        bicategory
    _ = 𝟙 _ ⊗≫ (lz ◁ m.hom ≫ χ.hom ▷ bNc) ⊗≫ l ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- `Passenger.passHead_absorb` with the associators written out (no `⊗≫`: the form to instantiate at composite letters, where the
coherence instances of `⊗≫` differ from those at atoms). -/
theorem passHead_absorb_assoc {Y U W V V' : C} {l lz : Y ⟶ U} {bz' : U ⟶ U} (a : U ⟶ W) {bz : W ⟶ W} (bN : W ⟶ V)
    {bzN : W ⟶ V} (bN' : U ⟶ V') {bzN' : U ⟶ V'} (a' : V' ⟶ V) (kN : a ≫ bN ≅ bN' ≫ a') (kz : bz' ≫ a ≅ a ≫ bz)
    (kNz : a ≫ bzN ≅ bzN' ≫ a') (μ : bz ≫ bN ≅ bzN) (μ' : bz' ≫ bN' ≅ bzN') (χ : lz ≅ l ≫ bz')
    (hcomp : kNz.hom = a ◁ μ.inv ≫ (α_ a bz bN).inv ≫ kz.inv ▷ bN ≫ (α_ bz' a bN).hom ≫ bz' ◁ kN.hom ≫
      (α_ bz' bN' a').inv ≫ μ'.hom ▷ a') :
    (passHead bN μ (passCrossL a kz χ)).hom ≫ (α_ l a bzN).hom ≫ l ◁ kNz.hom =
      (α_ lz a bN).hom ≫ lz ◁ kN.hom ≫ (α_ lz bN' a').inv ≫ (passHead bN' μ' χ).hom ▷ a' ≫ (α_ l bzN' a').hom := by
  have h := passHead_absorb a bN bN' a' kN kz kNz μ μ' χ hcomp
  calc _ = (passHead bN μ (passCrossL a kz χ)).hom ⊗≫ l ◁ kNz.hom ⊗≫ 𝟙 (l ≫ bzN' ≫ a') := by
        bicategory
    _ = 𝟙 ((lz ≫ a) ≫ bN) ⊗≫ lz ◁ kN.hom ⊗≫ (passHead bN' μ' χ).hom ▷ a' ⊗≫ 𝟙 (l ≫ bzN' ≫ a') := h
    _ = _ := by
        bicategory

/-- `Passenger.passHead_move` with the associators written out (no `⊗≫`). -/
theorem passHead_move_assoc {Y W V U V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V} (a : V ⟶ U)
    (a' : W ⟶ V') {bz' : V' ⟶ V'} (bN' : V' ⟶ U) {bzN' : V' ⟶ U} (kN : bN ≫ a ≅ a' ≫ bN') (kz : bz ≫ a' ≅ a' ≫ bz')
    (kzN : bzN ≫ a ≅ a' ≫ bzN') (μ : bz ≫ bN ≅ bzN) (μ' : bz' ≫ bN' ≅ bzN') (χ : lz ≅ l ≫ bz)
    (hcomp : kzN.hom = μ.inv ▷ a ≫ (α_ bz bN a).hom ≫ bz ◁ kN.hom ≫ (α_ bz a' bN').inv ≫ kz.hom ▷ bN' ≫
      (α_ a' bz' bN').hom ≫ a' ◁ μ'.hom) :
    (passHead bN μ χ).hom ▷ a ≫ (α_ l bzN a).hom ≫ l ◁ kzN.hom ≫ (α_ l a' bzN').inv =
      (α_ lz bN a).hom ≫ lz ◁ kN.hom ≫ (α_ lz a' bN').inv ≫ (passHead bN' μ' (passCrossL a' kz χ)).hom := by
  have h := passHead_move bN a a' bN' kN kz kzN μ μ' χ hcomp
  calc _ = (passHead bN μ χ).hom ▷ a ⊗≫ l ◁ kzN.hom ⊗≫ 𝟙 ((l ≫ a') ≫ bzN') := by
        bicategory
    _ = 𝟙 ((lz ≫ bN) ≫ a) ⊗≫ lz ◁ kN.hom ⊗≫ (passHead bN' μ' (passCrossL a' kz χ)).hom := h
    _ = _ := by
        bicategory

end Cattrace.Passenger
