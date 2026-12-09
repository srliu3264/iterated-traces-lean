import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiL

/-!
# `lem_3_fold_twisting_gamma1_eq_slot`: the slot family of `γ₁` at the closed slot — the claim `gamma1Slot_eq` (module `Final`)

The node's theorem `gamma1Slot_eq`, with its statement moved here unchanged from `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq` (which
keeps the definitions `gamma1SlotZ1`, `gamma1SlotC1Open`, `slotBOpen*`, `gamma1SlotBOpen`; 2026-10-26, the maintainer's placement ruling
(A), so that the proof can import G4's side chains, which import that module). Proof: G3's reduction (2026-10-25) `gamma1Slot_eq ⇐ (A) ∧
(Ξ) ∧ (B)` along the bridge isos of the two normal forms — `gamma1Slot_eq_of_bridges` below (the groupoid algebra of `≪≫`) applied to
G4's `g1eASideA` (`SideA`), `g1eBSideB` (`SideB`) with `openNA := g1eAOpenNA`, `openNB := g1eBOpenNB`, and to the `Ξ`-square
`gamma1Slot_xi` (`XiL`, node `lem_gamma1_slot_xi`, the one open piece). This module has no `sorry` of its own.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The reduction of `gamma1Slot_eq` to three lemmas along two bridge isos** between the normal forms `N(Π_J^Z)(Z₁)`,
`N(Π'^Z)(Z₁)` of the slot program and `gamma1JWord41`, `gamma1S4Word55` of `γ₁` (G3, 2026-10-25, `Scratch.lean`): `sideA` compares
`g1sA` with `slotC1 ; (2) ; (5)`, `xi` the two `Ξ`-blocks across the bridges, `sideB` compares `g1sB` with `slotB ; (4)`; the assembly is
`Iso` algebra on `gamma1Slot Z = g1sA ≪≫ gamma1SlotXi ≪≫ g1sB⁻¹` and `γ₁ = (1) ; (2) ; (5) ; Ξ ; (4)⁻¹` (`gamma1Stage1⁻¹ ; gamma1Stage1`
cancels). -/
theorem gamma1Slot_eq_of_bridges (d : TwoDualizableData A) (M N P : A ⟶ A)
    (openNA : gamma1SlotNA d M N P (gamma1SlotZ1 d) ≅ gamma1JWord41 d M N P)
    (openNB : gamma1SlotNB d M N P (gamma1SlotZ1 d) ≅ gamma1S4Word55 d M N P)
    (sideA : g1sA d M N P (gamma1SlotZ1 d) ≪≫ openNA =
      gamma1SlotC1Open d M N P ≪≫ gamma1Stage2 d M N P ≪≫ gamma1Stage5 d M N P)
    (xi : openNA ≪≫ gamma1Xi d M N P = gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ openNB)
    (sideB : g1sB d M N P (gamma1SlotZ1 d) ≪≫ openNB = gamma1SlotBOpen d M N P ≪≫ gamma1Stage4 d M N P) :
    gamma1Slot d M N P (gamma1SlotZ1 d) ≪≫ gamma1SlotBOpen d M N P =
      gamma1SlotC1Open d M N P ≪≫ (gamma1Stage1 d M N P).symm ≪≫ gamma1 d M N P := by
  have hA := congrArg Iso.hom sideA
  have hX := congrArg Iso.hom xi
  have hB := congrArg Iso.hom sideB
  simp only [Iso.trans_hom] at hA hX hB
  have hB' : openNB.hom ≫ (gamma1Stage4 d M N P).inv = (g1sB d M N P (gamma1SlotZ1 d)).inv ≫
      (gamma1SlotBOpen d M N P).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hB, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  simp only [gamma1Slot, gamma1, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hB', ← Category.assoc (gamma1SlotXi d M N P (gamma1SlotZ1 d)).hom openNB.hom, ← hX]
  simp only [Category.assoc]
  rw [← Category.assoc (g1sA d M N P (gamma1SlotZ1 d)).hom openNA.hom, hA]
  simp only [Category.assoc]

/-- **`lem_3_fold_twisting_gamma1_eq_slot`**: the slot family of `γ₁` at the closed slot `Z₁ = T*_A ⊗ U` is `γ₁` up to the openings:
`gamma1Slot Z₁ ; slotB = slotC1 ; gamma1Stage1⁻¹ ; γ₁` as isomorphisms `C1^{Z₁} ≅ C2`. Proof (the node's steps 1-4). Both sides are
explicit composites of constraint cells between the same words. Open the slot on both: `slotC1` turns `C1^{Z₁}` into `W1`; `gamma1Slot Z₁`'s
program is `γ₁`'s program (stages (2), (5a), (5b), (4)) with the pair `(5 4)` carried as one bundle and `T*_A ⊗ U` a passive 1-cell on it,
while `γ₁` carries the events `E*_8`, `C*_7` and the strands `6`, `7` they create separately. (2) A step of the slot program that moves the
slot past an event on other strands (`slotPast`) or transports it across a crossing on its passive bundle equals, after `upperTriangleOpen`
at the slot, the interchanges and transports of `E*_8`, `C*_7` and of the strands `6`, `7` of `γ₁`'s program: the pseudonaturality cell
`b_{(f, g ⊙ h)}` is the composite of `b_{(f,g)}` and `b_{(f,h)}` (`StrongTrans.naturality_comp`) and `b_{(f, U)}` is a unit cell
(`naturality_id`), so the transport of the composite 1-cell on the bundle is the composite of the transports of its factors. (3) The braid
words: `Π_J^Z` at the bundle and `γ₁`'s `Π_J` on the strands `4, 5, 6, 7` are related by the hexagon splits of the bundle, and the
conjugation `⟦4 ▷ 5⟧ ⊙ Z₁ ⊙ ⟦5 ▷ 4⟧` of `B^{Z₁}` becomes, by `b_{(T*_A, U)}` and the syllepsis, the box `T*_A` and then `E*_8`, `C*_7` at the
place where `T*_A`'s strand `7` crosses `c1A*` (`slotB`); the cells of `lem_slot_braid_compat` and of `lem_3_fold_braid_compat` (i) are then
the same explicit cells on the same positioned braidings, and the bookkeeping between words with the same positioned braidings is
`rebr`. (4) Composing: a finite computation along the two generated composites once the step lists are aligned by (2)-(3). -/
theorem gamma1Slot_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1Slot d M N P (gamma1SlotZ1 d) ≪≫ gamma1SlotBOpen d M N P =
      gamma1SlotC1Open d M N P ≪≫ (gamma1Stage1 d M N P).symm ≪≫ gamma1 d M N P :=
  gamma1Slot_eq_of_bridges d M N P (g1eAOpenNA d M N P) (g1eBOpenNB d M N P) (g1eASideA d M N P)
    (gamma1Slot_xi d M N P) (g1eBSideB d M N P)

end

end TwoDualizableData

end Cattrace
