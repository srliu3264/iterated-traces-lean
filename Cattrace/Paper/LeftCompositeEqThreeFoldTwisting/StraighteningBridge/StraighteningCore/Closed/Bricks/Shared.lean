import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase

/-!
# `Bricks.Shared`: the kit-cell brick facts shared by two or more erase+sort instances (G4 designer, 2026-10-31 18:3xZ)

The κ-runs of the erase+sort instances (R-B, RES, L-A, L-B, R-A leaves; lcp9) use the same kit cells as bricks — a box past a crossing, a sink
or source past a braided strand, a block interchange — and each instance's KC parts proved `IsCastIso` of every brick it uses. Thirty of those
statements occur in two or more instances (the census hand's cross-set pass, 17:45Z; land_set's rule 5 refuses a statement stated twice).
This module states each of them exactly once, generic in `d M N P`, importing only the kit; every instance's KC parts cite these facts by name
(`sharedBrick<n>_isCast`) instead of restating them (the lead's ruling 18:3xZ: one shared module, like the walks' `Casts`). The proofs are the
kit's `kit_closure`, as in the KC parts. The numbering follows the statements' lexicographic order and is frozen.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option maxHeartbeats 1000000 in
/-- Shared brick 1, a cast (kit); used by L-A kL22Brick20_isCast (P7), RES kL13Brick3_isCast (P4). -/
theorem sharedBrick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange M ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 2, a cast (kit); used by R-A kR67Brick15_isCast (P40), RES kR15Brick17_isCast (P12). -/
theorem sharedBrick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 3, a cast (kit); used by R-A kR59Brick29_isCast (P36), RES kR35Brick21_isCast (P16). -/
theorem sharedBrick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 4, a cast (kit); used by L-B kR1Brick42_isCast (P4), R-B kL0Brick19_isCast (P1). -/
theorem sharedBrick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 5, a cast (kit); used by L-B kR1Brick43_isCast (P4), R-B kL0Brick20_isCast (P1). -/
theorem sharedBrick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 6, a cast (kit); used by L-A kL0Brick23_isCast (P1), L-B kR72Brick22_isCast (P45). -/
theorem sharedBrick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (braid A d.dual)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 7, a cast (kit); used by L-A kL22Brick36_isCast (P7), L-B kR72Brick29_isCast (P45). -/
theorem sharedBrick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 8, a cast (kit); used by R-A kL27Brick23_isCast (P10), RES kR35Brick20_isCast (P16). -/
theorem sharedBrick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 9, a cast (kit); used by L-A kR13Brick15_isCast (P40), R-A kR26Brick23_isCast (P31). -/
theorem sharedBrick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (braid A d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 10, a cast (kit); used by L-B kR29Brick24_isCast (P32), RES kR96Brick6_isCast (P27). -/
theorem sharedBrick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 11, a cast (kit); used by R-A kL27Brick22_isCast (P10), RES kR35Brick19_isCast (P16). -/
theorem sharedBrick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 12, a cast (kit); used by R-B kL0Brick24_isCast (P1), RES kR76Brick1_isCast (P22). -/
theorem sharedBrick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 13, a cast (kit); used by L-A kR35Brick23_isCast (P50), R-A kR42Brick26_isCast (P32), RES kL24Brick4_isCast (P7). -/
theorem sharedBrick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 14, a cast (kit); used by L-A kL77Brick1_isCast (P35), L-B kR126Brick1_isCast (P77). -/
theorem sharedBrick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (braid A d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 15, a cast (kit); used by L-A kR58Brick26_isCast (P58), R-A kR67Brick34_isCast (P40). -/
theorem sharedBrick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 16, a cast (kit); used by L-B kL0Brick24_isCast (P1), R-B kL0Brick29_isCast (P1). -/
theorem sharedBrick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 17, a cast (kit); used by L-B kL0Brick23_isCast (P1), R-A kL54Brick4_isCast (P24), R-B kL0Brick28_isCast (P1). -/
theorem sharedBrick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 18, a cast (kit); used by L-B kL0Brick25_isCast (P1), R-B kR28Brick13_isCast (P31). -/
theorem sharedBrick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 19, a cast (kit); used by R-A kR5Brick5_isCast (P28), RES kR9Brick9_isCast (P11). -/
theorem sharedBrick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 20, a cast (kit); used by L-A kL17Brick13_isCast (P4), lcp9 kL0Brick1_isCast (P1). -/
theorem sharedBrick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 21, a cast (kit); used by L-A kL52Brick1_isCast (P22), L-B kR95Brick1_isCast (P56). -/
theorem sharedBrick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 22, a cast (kit); used by L-A kR121Brick1_isCast (P83), RES kR13Brick6_isCast (P12). -/
theorem sharedBrick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 23, a cast (kit); used by R-A kR67Brick6_isCast (P40), RES kR15Brick8_isCast (P12). -/
theorem sharedBrick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 24, a cast (kit); used by L-A kL113Brick1_isCast (P36), R-A kR59Brick10_isCast (P36). -/
theorem sharedBrick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 25, a cast (kit); used by L-A kL115Brick1_isCast (P36), R-A kR59Brick9_isCast (P36). -/
theorem sharedBrick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 26, a cast (kit); used by L-B kR27Brick1_isCast (P30), R-B kL0Brick4_isCast (P1), RES kR85Brick1_isCast (P26). -/
theorem sharedBrick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 27, a cast (kit); used by L-A kL0Brick9_isCast (P1), L-B kR72Brick2_isCast (P45), R-A kR1Brick20_isCast (P28). -/
theorem sharedBrick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (braid A d.dual)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 28, a cast (kit); used by L-A kL22Brick10_isCast (P7), L-B kR72Brick9_isCast (P45). -/
theorem sharedBrick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 29, a cast (kit); used by R-A kL0Brick14_isCast (P1), RES kR22Brick13_isCast (P13). -/
theorem sharedBrick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Shared brick 30, a cast (kit); used by L-B kR29Brick2_isCast (P32), RES kR86Brick2_isCast (P26). -/
theorem sharedBrick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) := by
  kit_closure

end TwoDualizableData

end Cattrace
