import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideKillWindow
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s2g

/-!
# Region 6f₅s₂: the routes of the three junctions are route FIRST, then the kills (STATEMENT; surgery of block B1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4e; DESIGN57.md §7.6.P0 M-(B),
P0_M_B_REGIONS.md block B1). Source: the derivation `p0/deriveB.out`, `p0/order_20261202.py` (the order of the rewrites, checked in the
crossing-word model).

Proof in words. (1) Unfold `cyclicShiftBJRoute₂` and rewrite its second cell by `strandSlideNWin_left_eq_right R S' R' S` (BRK-N on the slide): it becomes
`strandSlideWhiskerRight R S' R' S`, the unit pair removed, the kill `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R') S) R`.
(2) The left side is now `θ`, then six slide cells with three brackets between them — after the second slide a counit and the kill of
`S'×S · S×S'`, after the fourth the unit pair and the kill of `S'×R' · R'×S'`, after the sixth a counit, `a` passes `S×R'`, the kill of
`S×R' · R'×S` and three counits. Each bracket acts on letters behind `R`'s block, each later slide on the block and one letter in front of it:
move the first two brackets to the end by interchanges (a generic lemma on abstract letters: six cells `s_i : u_i ≫ B_{i-1} ≅ B_i ≫ v_i` and
three cells on the suffix; six `whisker_exchange`). (3) The six slides with `θ` in front are `cyclicShiftBJFirst` (unfold
`triangleSlideRouteFirst`: the same seven cells whiskered inside `triangleSlideWordSrc`; coherence), the three brackets in their final context
are `cyclicShiftBJKills` (coherence).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bjRoutes_eq_first_kills (R R' S S' : B) :
    cyclicShiftBJTheta R R' S S' ≪≫ cyclicShiftBJRoute₁ R R' S S' ≪≫ cyclicShiftBJRoute₂ R R' S S' ≪≫ cyclicShiftBJRoute₃ R R' S S' =
      cyclicShiftBJFirst R R' S S' ≪≫ cyclicShiftBJKills R R' S S' := by
  ext
  exact (bjRoutes_hom_eq_chain R R' S S').trans (bjFirstKills_hom_eq_chain R R' S S').symm

end BraidedMonoidalBicategory
end Cattrace
