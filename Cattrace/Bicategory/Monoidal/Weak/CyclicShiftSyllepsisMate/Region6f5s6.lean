import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s5
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jc
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordEq

/-!
# Region 6f₅s₆: block B1: `cyclicShiftBPath₁ = cyclicShiftBPath₃` (surgery of block B1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4e; DESIGN57.md §7.6.P0 M-(B),
P0_M_B_REGIONS.md block B1). Source: the derivation `p0/deriveB.out`, `p0/order_20261202.py` (the order of the rewrites, checked in the
crossing-word model).

Proof in words. `bPath₁_eq₁₁` (Region6f₅c₁g); `bPath₁₁_eq_segments`; the junctions `bJunction₁`, `bJunction₂`, `bJunction₃`; `bjRoutes_eq_first_kills`; the
tetrahedron brick `braidNat_triangle_word_eq R S' S R'` inside `cyclicShiftBJFirst` (it becomes `cyclicShiftBJLast`); `bjLast_eq_head_tail`;
`bJunctionC` on Steps 3, 4, 5, `cyclicShiftBJEightFr`, `cyclicShiftBJLastHead` (`cyclicShiftBJCPath` by definition); `bjSecond_eq_pair_reduce`;
the junctions `bJunctionD₁`, `bJunctionD₂`; `bjPairHead_red_eq_path₃`. Iso algebra only (`Iso.trans_assoc`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bPath₁_eq_path₃ (R R' S S' : B) : cyclicShiftBPath₁ R R' S S' = cyclicShiftBPath₃ R R' S S' := by
  have hT : cyclicShiftBJFirst R R' S S' = cyclicShiftBJLast R R' S S' := by
    unfold cyclicShiftBJFirst cyclicShiftBJLast
    rw [braidNat_triangle_word_eq]
  rw [bPath₁_eq₁₁, bPath₁₁_eq_segments, bJunction₁, bJunction₂, bJunction₃, bjRoutes_eq_first_kills, hT, bjLast_eq_head_tail]
  calc _ = cyclicShiftBHStep₁ R R' S S' ≪≫ cyclicShiftBHStep₂ R R' S S' ≪≫ cyclicShiftBJCPath R R' S S' ≪≫ cyclicShiftBJLastTail R R' S S' ≪≫
          cyclicShiftBJKills R R' S S' := by
        simp only [cyclicShiftBJCPath, Iso.trans_assoc]
    _ = cyclicShiftBJPairHead R R' S S' ≪≫ cyclicShiftBJDPath₁ R R' S S' ≪≫ cyclicShiftBJDPath₂ R R' S S' := by
        rw [bJunctionC, bjSecond_eq_pair_reduce]
    _ = _ := by
        rw [bJunctionD₁, bJunctionD₂, bjPairHead_red_eq_path₃]

end BraidedMonoidalBicategory
end Cattrace
