import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd0

/-!
# Region 6f₅s₅: the tail of P3: the reduction sides of JD-1, JD-2 behind the pair's head (surgery of block B1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4e; DESIGN57.md §7.6.P0 M-(B),
P0_M_B_REGIONS.md block B1). Source: the derivation `p0/deriveB.out`, `p0/order_20261202.py` (the order of the rewrites, checked in the
crossing-word model).

Proof in words. Unfold `cyclicShiftBJDRed₁`, `cyclicShiftBJDRed₂`: `cyclicShiftBJDFrame ≪≫ cyclicShiftBJDFrame.symm` cancels (`Iso.self_symm_id_assoc`). What
is left is the pair opened, then `cyclicShiftReduce₀Step1 … Step6` whiskered by the pair word in three groups, then `cyclicShiftBPairClose` under
`cyclicShiftMinWord`: `cyclicShiftBPath₃` after `whiskerRightIso_trans` (the functoriality of `− ▷ cyclicShiftBPairWord`) and coherence
(`cyclicShiftReduce₀` is the composite of its six steps by definition).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bjPairHead_red_eq_path₃ (R R' S S' : B) :
    cyclicShiftBJPairHead R R' S S' ≪≫ cyclicShiftBJDRed₁ R R' S S' ≪≫ cyclicShiftBJDRed₂ R R' S S' = cyclicShiftBPath₃ R R' S S' := by
  unfold cyclicShiftBJDRed₁ cyclicShiftBJDRed₂
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  ext
  simp only [cyclicShiftBJPairHead, cyclicShiftBPath₃, cyclicShiftReduce₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
