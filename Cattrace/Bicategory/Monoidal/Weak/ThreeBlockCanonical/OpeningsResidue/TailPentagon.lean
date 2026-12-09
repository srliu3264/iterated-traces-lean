import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.LeftTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairZ
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairY

/-!
# Region R4 of the residue (O): the six-letter pentagon identity in the tail slot (`lem_three_block_openings_residue_tail_pentagon`)

Part of `lem_three_block_cyclic_shift_compat_weak`'s instance (O) = `threeBlockOpeningsResidue_weak`, proved DIRECTLY region by region
(the maintainer's re-ruling of 2026-11-17; su's `RESIDUE_O_PLAN.md` §2 R4, decision (β): cut by FACES). After R1 (`openingsResidue_braid_cancel`,
cb) and R2 (`openingsResidue_left_tail`, su) the two sides of (O) are the common prefix whiskered on two isos
`openingsResidueTailTop ≅ openingsResidueTailShift`: the left tail `openingsResidueLeftTail` (`topTailShift`, `topAssembly` in the tail slot) and
the right tail `openingsResidueRightTail` (`closingLink`, `botTailShift`, `botAssembly`, `rebracketPostA/B`). R4 is their equality as 2-cells —
Mac Lane's pentagon coherence on the six letters `X' X Y' Y Z' Z`, which in the weak class is the associahedron axiom at three 5-letter
instances (F1, F2, F3) + the modification axiom of the pentagonator + the triangle identities of `a ⊣ a•` + the pseudofunctor axioms of `⊗`.

THE CUT (su's decision (a)/(β)): the left tail splits at RB's cut word `openingsResidueTailMid` into `openingsResiduePairYLeft` (pair Y: F1's
`pentagonInvPair X' X Y' W`; TailPentagonPairY1) and `openingsResiduePairZLeft` (pair Z: F3's `U_Ex ⊗ π(Y',Y,Z',Z)`; TailPentagonPairZ); the
right tail is not cut: R4b (`openingsResidue_tail_pentagon_pair_z`, RB) is `PairZLeft = PairZRight`, R4a (`openingsResidue_tail_pentagon_pair_y`,
LA, TailPentagonPairY) is `PairYLeft ≫ PairZRight = RightTail`, and the head is the split of the left tail + R4b + R4a. Statements and this head by
G1 hand LA (text protocol; the head's statement is the node's), the split lemma and its proof as G2's draft of 2026-11-17 (lv). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14, line 1111.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section TailPentagon

variable (X X' Y Y' Z Z' : B)

/-- **The left tail is its two halves** (glue only): `openingsResidueLeftTail` is the `≪⊗≫`-composite of the cells (t1)–(t4), (a1), (a2);
`openingsResiduePairYLeft` is (t1)–(t4) and `openingsResiduePairZLeft` is (a1)–(a2), cut at `openingsResidueTailMid`. Proof: unfold
`bicategoricalIsoComp` on both sides; `bicategory`. -/
theorem openingsResidueLeftTail_hom_split :
    (openingsResidueLeftTail X X' Y Y' Z Z').hom =
      (openingsResiduePairYLeft X X' Y Y' Z Z').hom ≫ (openingsResiduePairZLeft X X' Y Y' Z Z').hom := by
  simp only [openingsResidueLeftTail, openingsResiduePairYLeft, openingsResiduePairZLeft, pentK5Left, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- **R4 (the head)** — `openingsResidue_tail_pentagon`: the left and the right tail of (O) are the same 2-cell
`openingsResidueTailTop ⟶ openingsResidueTailShift`. Proof: `openingsResidueLeftTail_hom_split`, then R4b
(`openingsResidue_tail_pentagon_pair_z`: `PairZLeft = PairZRight`) and R4a (`openingsResidue_tail_pentagon_pair_y`: `PairYLeft ≫ PairZRight = RightTail`).
R5 (`threeBlockOpeningsResidue_weak`) composes it with R1 (`openingsResidue_braid_cancel`) and R2 (`openingsResidue_left_tail`) under the prefix. -/
theorem openingsResidue_tail_pentagon :
    (openingsResidueLeftTail X X' Y Y' Z Z').hom = (openingsResidueRightTail X X' Y Y' Z Z').hom := by
  rw [openingsResidueLeftTail_hom_split, openingsResidue_tail_pentagon_pair_z, openingsResidue_tail_pentagon_pair_y]

end TailPentagon

end Cattrace.BraidedMonoidalBicategory
