import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.SideRA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.SideRB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssembly

/-! # The right slot identity: the Ξ middle and the assembly

FROZEN statement file (G3 worker a3502c, 2026-10-26 23:10Z; proposed module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiR`,
downstream of `SideRA`/`SideRB` — the node module `ThreeFoldTwistingGamma1SlotREq` is upstream of the bridges (`BricksRA/RB`,
`RightCompositeEqThreeFoldTwisting.Bridges` import it), so the capstone's proof lives here, not in the node module).

`gamma1SlotR_eq_of_bridges` (G3's reduction, proved): `gamma1SlotR_eq` from two bridge isos and three squares. G4's chains deliver
the bridges (`g1eRAOpenNA`, `g1eRBOpenNB`) and the two side squares (`g1eRASideA`, `g1eRBSideB`); the one open square is the Ξ middle
`gamma1SlotR_xi` below (named sorry, the node's step (3)). The capstone is then one line, to be placed where the lead decides (the
node module cannot import this one; `import_prune_check` flags the restated capstone as the node's own statement):
```
theorem gamma1SlotR_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotR d M N P (gamma1SlotRZ1 d) ≪≫ gamma1SlotRBOpen d M N P =
      gamma1SlotRC1Open d M N P ≪≫ (gamma1Stage1 d M N P).symm ≪≫ gamma1 d M N P :=
  gamma1SlotR_eq_of_bridges d M N P (g1eRAOpenNA d M N P) (g1eRBOpenNB d M N P) (g1eRASideA d M N P)
    (gamma1SlotR_xi d M N P) (g1eRBSideB d M N P)
```
(checked to typecheck in this file before it was moved into this docstring). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The reduction of `gamma1SlotR_eq` to three lemmas along two bridge isos between the normal forms `NA(Z₁')`, `NB(Z₁')`
of the slot program and `JWord41`, `S4Word55` of `γ₁` (the mirror of the left side's reduction): `sideA` compares
`g1rA` with `slotC1' ; (2) ; (5)`, `xi` the two `Ξ`-blocks across the bridges, `sideB` compares `g1rB` with `slotB' ; (4)`;
the assembly is `Iso` algebra (`gamma1Stage1⁻¹ ; gamma1Stage1` cancels). -/
theorem gamma1SlotR_eq_of_bridges (d : TwoDualizableData A) (M N P : A ⟶ A)
    (openNA : gamma1SlotRNA d M N P (gamma1SlotRZ1 d) ≅ gamma1JWord41 d M N P)
    (openNB : gamma1SlotRNB d M N P (gamma1SlotRZ1 d) ≅ gamma1S4Word55 d M N P)
    (sideA : g1rA d M N P (gamma1SlotRZ1 d) ≪≫ openNA =
      gamma1SlotRC1Open d M N P ≪≫ gamma1Stage2 d M N P ≪≫ gamma1Stage5 d M N P)
    (xi : openNA ≪≫ gamma1Xi d M N P = gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ openNB)
    (sideB : g1rB d M N P (gamma1SlotRZ1 d) ≪≫ openNB = gamma1SlotRBOpen d M N P ≪≫ gamma1Stage4 d M N P) :
    gamma1SlotR d M N P (gamma1SlotRZ1 d) ≪≫ gamma1SlotRBOpen d M N P =
      gamma1SlotRC1Open d M N P ≪≫ (gamma1Stage1 d M N P).symm ≪≫ gamma1 d M N P := by
  have hA := congrArg Iso.hom sideA
  have hX := congrArg Iso.hom xi
  have hB := congrArg Iso.hom sideB
  simp only [Iso.trans_hom] at hA hX hB
  have hB' : openNB.hom ≫ (gamma1Stage4 d M N P).inv = (g1rB d M N P (gamma1SlotRZ1 d)).inv ≫
      (gamma1SlotRBOpen d M N P).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hB, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  simp only [gamma1SlotR, gamma1, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hB', ← Category.assoc (gamma1SlotRXi d M N P (gamma1SlotRZ1 d)).hom openNB.hom, ← hX]
  simp only [Category.assoc]
  rw [← Category.assoc (g1rA d M N P (gamma1SlotRZ1 d)).hom openNA.hom, hA]
  simp only [Category.assoc]

/-- **The Ξ middle of the right slot identity** (`gamma1SlotR_eq`, step (3) of its docstring): across G4's openings
`openNA = g1eRAOpenNA = g1eRABr46` (`g1eRAOp46A`: the slot `Z₁' = T_A ⊗ U` opened into the bottom source `C_5` and the sink `E_6` by
`lowerTriangleOpen` inside the word and `slotEventsUnnestR`; then `g1eRACarry46`, 42 carry moves: `C_5` back past the boxes and sources,
across `s8a = ⟦8 ▷ (3 4)⟧` and `beta1` with its jumps J14–J21 and the hexagon merges `gamma1JAux4-6` into `beta2`, `beta4`; `E_6`
forward across `jEb`, `t1`–`t3` into `beta3`; the slot program's sink slides `t1`–`t3` undone and the sinks reordered to
`E6 Ca Ed C7 C2`) and `openNB = g1eRBOpenNB = g1eRBBr16 ≪≫ gamma1S4Step26 ≪≫ … ≪≫ gamma1S4Step55` (`g1eRBOp16A/B`: the region
`c1 ⊙ Zs ⊙ c2` fused by `slotConj` into `Zt` and opened by `conjSlotOpen d.T` + `lowerTriangleOpen` under `U_{A*} ⊗ −`; `g1eRBCarry16`:
`C_5` to the front past `G1`, `G2b`, `G2a`, `M`; then γ₁'s stage-4 slides `s1`–`s8` of `C_7`, `E_6`, `Ca`, `Ed`, `C_2` and the sink order), the slot
program's `Ξ'^Z = gamma1SlotRXi Z₁'` (`slotBraidCompatR1 : Π_1^A ≅ Π_1^B` and `slotBraidCompatR2 : Π_2^A ≅ Π_2^B` of
`lem_slot_braid_compat_right`, whiskered by `SRC' ⊙ BOXES` and `SINKS^Z`: the Compare rules 1A1, 1B1, 1B2, 2A1 — hexagon splits/merges
`hexSVar₁`/`hexRVar₁`, interchanges `blockInterchange`, Yang–Baxter `braidNat`, syllepsis cancellations, and `rebr`) equals γ₁'s
`Ξ = gamma1Xi` (`tenStrandBraidCompat` of `lem_3_fold_braid_compat` (i) between `gamma1PiJ_eq` and `gamma1PiPrime_eq`, parts A–E3,
whiskered by `SRC' ⊙ BOXES` and `SINKS`).

Route (the inventories: `lean/.sandbox/G3/ThreeFoldTwistingGamma1SlotREq/Xi_ALIGNMENT.md` §1–§5, `XI_BLOCKS.md`, `ALIGNMENT.md`).
(1) Transport reduction: every carry move of `g1eRACarry46`, `g1eRBCarry16` and every stage-4 step 26–55 is an event (`C_5`, `E_6`, `C_7`,
`Ca`, `Ed`, `C_2`, the boxes) carried past a braid crossing or another event by a `Word.transport` cell, a `srcBottomPast`/`sinkBottomPast`
or an `srcAcross*`/`sinkAcross*` brick; each is pseudonatural in the braid-level cells it passes (`StrongTrans.naturality_comp`,
`naturality_id`, `rebr_transport`, the `*_natural`/`*_isModif` laws of the bricks), so the squares "carry ; Ξ-cell = Ξ-cell ; carry" hold
cell by cell and the equation reduces to an identity between two composites of braid-level cells on the OPENED ten-strand words with
`C_5`, `E_6` at fixed positions (the hole templates `xiRPiJHole`, `xiRPiPrimeHole` of `Xi_Words.lean`: the slot's bundle `(3 4)` refined
to the strands 3, 4 by `rebr_subst` with σ = `A ⊗ A*`).
(2) The braid-level identity, by the alignment of §4–§5: the cells common to both chains — the syllepsis `ν_{A,A*}` at `(mA, c1A*)`
(slot 1B2 = γ₁ A5), the hexagon cells of `beta1` against `G2a`, `G2b` on the strands 3–7 (slot 1A1 HS/HR = γ₁ E1 merges, read in opposite
directions and at the bracketings single/block) and the Yang–Baxter carriage of `⟦4 ▷ 3⟧` (slot 1B1's three `braidNat` = γ₁ A1) — are the
same explicit cells on the same positioned braidings; the one-sided cells cancel against the openings' tails: the slot's syllepsis round
trips of `(3 4)` with 8, 9, 10 (1A1 NU×2 from `s8a`/`s8b` against `beta1`'s 8-part, 2A1 NU×4 from `jEb`, `t1`–`t3`) against the undone
slides of `g1eRACarry46` (decision (A): the pair `s8a ⊙ [slot] ⊙ s8b` cancelled as one block, `slotSylPair = blockSylPair`;
`slotAcrossCrossW` for the slot across `s8a`), γ₁'s syllepses of `C_7`'s slides (parts B, C, D2: `pA–mA`, `pA–ebA*`, `ccA*–ebA*`) and D7
(`G1` against `s8`) against `gamma1S4Step26-55`, `jEb`/`E_6`'s crossings against E2 (`beta4`) and `C_5`'s jumps and merges against E3
(`beta2`, `beta3`); the cores of this part are the right's XiCores (the mirror of `lem_gamma1_slot_eq_xi_core_1/2`): the NU round trip, the
HS splits of `beta1`/`beta4`, the slot across `s8a`, `C_5`'s hexagon merges.
(3) Bookkeeping: the remaining cells are `rebr` between words with the same positioned braidings (`gamma1PiJ_eq`, `gamma1PiPrime_eq`,
the four `rebr` of `slotBraidCompatR1/R2`, the transports) — equal by `eval_unique`/`threeFoldBraid_quasistrictBookkeeping` (the accepted
bookkeeping leaf), on disjoint 8- and 10-strand word pairs related only through `rebr_subst` and `rebr_transport`. The assembly is `Iso`
algebra. -/
theorem gamma1SlotR_xi (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRAOpenNA d M N P ≪≫ gamma1Xi d M N P =
      gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ g1eRBOpenNB d M N P := by
  rw [xra_openNA_factor, xra_openNB_factor]
  exact xiRXi_of_core d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A)
    (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl rfl (xra_bA d M N P) (xra_bB d M N P) (xra_core d M N P)

end

end TwoDualizableData

end Cattrace
