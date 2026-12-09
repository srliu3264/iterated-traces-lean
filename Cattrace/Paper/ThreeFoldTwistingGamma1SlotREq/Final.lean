import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.SideRA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.SideRB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiR

/-!
# `lem_3_fold_twisting_gamma1_eq_slot_right`: the right slot family of `γ₁` at the closed slot — the claim `gamma1SlotR_eq` (module `Final`)

The node's theorem `gamma1SlotR_eq`, with its statement moved here unchanged from `Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq` (which
keeps the definitions; 2026-10-26, the maintainer's placement ruling (A), so that the proof can import G4's side chains, which import
that module). Proof: the reduction `gamma1SlotR_eq ⇐ (A) ∧ (Ξ') ∧ (B)` along the bridge isos of the two normal forms —
`gamma1SlotR_eq_of_bridges` (a3502's `XiR`, the groupoid algebra of `≪≫`) applied to G4's `g1eRASideA` (`SideRA`), `g1eRBSideB`
(`SideRB`) with `openNA := g1eRAOpenNA`, `openNB := g1eRBOpenNB`, and to the `Ξ`-square `gamma1SlotR_xi` (`XiR`, node
`lem_gamma1_slot_xi_right`, the one open piece). This module has no `sorry` of its own.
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

/-- **`lem_3_fold_twisting_gamma1_eq_slot_right`**: the right slot family of `γ₁` at the closed slot `Z₁' = T_A ⊗ U` is `γ₁` up to the
openings: `gamma1SlotR Z₁' ; slotB' = slotC1' ; gamma1Stage1⁻¹ ; γ₁` as isomorphisms `C1'^{Z₁'} ≅ C2`. Proof (the node's steps 1-4). Both
sides are explicit composites of constraint cells between the same words. Open the slot on both: `slotC1'` turns `C1'^{Z₁'}` into `W1`;
`gamma1SlotR Z₁'`'s program is `γ₁`'s program (stages (2), (5a), (5b), (4)) with the pair `(3 4)` carried as one bundle and `T_A ⊗ U` a
passive 1-cell on it, while `γ₁` carries the events `C_5`, `E_6` and the strands `1`, `2` they create separately. (2) A step of the slot
program that moves the slot past an event on other strands (`slotPast`) or across a crossing on its bundle (`slotAcrossCrossW`, the
syllepsis pair `blockSylPair` inserted and cancelled) equals, after `lowerTriangleOpen` at the slot, the interchanges, jumps and
transports of `C_5`, `E_6` and of the strands `1`, `2` of `γ₁`'s program: the pseudonaturality cell `b_{(f, g ⊙ h)}` is the composite of
`b_{(f,g)}` and `b_{(f,h)}` (`StrongTrans.naturality_comp`) and `b_{(f, U)}` is a unit cell (`naturality_id`), so the transport of the
composite 1-cell on the bundle is the composite of the transports of its factors. (3) The braid words: `Π_1'^A ⊙ Π_2'^A` at the bundle
and `γ₁`'s `Π_J` on the strands `1, 2, 3, 4` are related by the hexagon splits of the bundle and the syllepsis (the pair
`⟦8 ▷ (3 4)⟧ ⊙ ⟦(3 4) ▷ 8⟧`), and the conjugation `⟦4 ▷ 3⟧ ⊙ Z₁' ⊙ ⟦3 ▷ 4⟧` of `B'^{Z₁'}` becomes, by `b_{(T_A, U)}` and the syllepsis,
the box `T_A` and then `C_5`, `E_6` on `mA` after `G2` (`slotB'`); the cells of `lem_slot_braid_compat_right` and of
`lem_3_fold_braid_compat` (i) are then the same explicit cells on the same positioned braidings, and the bookkeeping between words with
the same positioned braidings is `rebr`. (4) Composing: a finite computation along the two generated composites once the step lists
are aligned by (2)-(3). -/
theorem gamma1SlotR_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotR d M N P (gamma1SlotRZ1 d) ≪≫ gamma1SlotRBOpen d M N P =
      gamma1SlotRC1Open d M N P ≪≫ (gamma1Stage1 d M N P).symm ≪≫ gamma1 d M N P :=
  gamma1SlotR_eq_of_bridges d M N P (g1eRAOpenNA d M N P) (g1eRBOpenNB d M N P) (g1eRASideA d M N P)
    (gamma1SlotR_xi d M N P) (g1eRBSideB d M N P)

end

end TwoDualizableData

end Cattrace
