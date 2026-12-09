import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmStations
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmRenest

/-! # `XiCoreL_S1Transport.AsmTyped`: the station's transport and unit removal typed at the ten-strand letters, left-nested

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmTyped`;
no `sorry`; prefix `xcLS1_t`). The transport `Word.transport d.coevDual (xcLS1_HWZ d)` of the station has, by definition, the lower edge
`((xcLS1_HWZ d).fill (A ⊗ A*)).eval` (the pair as one strand); the letter skeletons and the cell's `rebr`s live on the ten strands
(`xcLS1_tLkσ`). The two agree by `rfl` at every letter (the `fill` boundary), and this module pays that boundary ONCE for the whole station:
`xcLS1_tT` is the station's transport ascribed the left-nested ten-strand type, `xcLS1_tE` the station's unit removal ascribed the left-nested
type in the erased letters, and `xcLS1_tE_eq` (here) and `xcLS1_tT_eq` (`AsmTypedT`, the one expensive declaration of the
assembly) write them as the left-nested `compNat` nests of the letters' squares (`AsmRenest.xcLS1_t_transport_comp6L`,
`xcLS1_t_eraseNat_comp6L`; the nests' types are syntactically those of `xcLS1_tT`/`xcLS1_tE`, so everything downstream rewrites
syntactically). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The station's transport, typed at the ten-strand letters, left-nested (the whole station's `fill` boundary, paid here). -/
abbrev xcLS1_tT (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL1 d).src ≫
        ((((((Word.fill (unitObj B) (xcLS1_tL1 d)).eval ≫ (Word.fill (unitObj B) (xcLS1_tL2 d)).eval) ≫
          (Word.fill (unitObj B) (xcLS1_tL3 d)).eval) ≫ (Word.fill (unitObj B) (xcLS1_tL4 d)).eval) ≫
          (Word.fill (unitObj B) (xcLS1_tL5 d)).eval) ≫ (Word.fill (unitObj B) (xcLS1_tL6 d)).eval) ≅
      ((((((xcLS1_tL1σ d).eval ≫ (xcLS1_tL2σ d).eval) ≫ (xcLS1_tL3σ d).eval) ≫ (xcLS1_tL4σ d).eval) ≫ (xcLS1_tL5σ d).eval) ≫
          (xcLS1_tL6σ d).eval) ≫ Obj.hom d.coevDual (xcLS1_tL6 d).tgt :=
  Word.transport d.coevDual (xcLS1_HWZ d)

/-- The station's unit removal, typed at the erased letters, left-nested. -/
abbrev xcLS1_tE (d : TwoDualizableData A) :
    Obj.eraseHom (xcLS1_tL1 d).src ≫
        (((((((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)).eval ≫
          ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)).eval) ≫
          ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)).eval) ≫
          ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)).eval) ≫
          ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)).eval) ≫
          ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)).eval) ≅
      ((((((Word.fill (unitObj B) (xcLS1_tL1 d)).eval ≫ (Word.fill (unitObj B) (xcLS1_tL2 d)).eval) ≫
          (Word.fill (unitObj B) (xcLS1_tL3 d)).eval) ≫ (Word.fill (unitObj B) (xcLS1_tL4 d)).eval) ≫
          (Word.fill (unitObj B) (xcLS1_tL5 d)).eval) ≫ (Word.fill (unitObj B) (xcLS1_tL6 d)).eval) ≫
        Obj.eraseHom (xcLS1_tL6 d).tgt :=
  Word.eraseNat (xcLS1_HWZ d) (xcLS1_feHWZp d) (xcLS1_feHWZh d)

/-- The station's unit removal is the left-nested `compNat` nest of the letters' unit removals (the `comp` clause of `Word.eraseNat`). -/
theorem xcLS1_tE_eq (d : TwoDualizableData A) :
    xcLS1_tE d = compNat (compNat (compNat (compNat (compNat (Word.eraseNat (xcLS1_tL1 d) (xcLS1_tL1_proper d) (xcLS1_tL1_holes d))
      (Word.eraseNat (xcLS1_tL2 d) (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))) (Word.eraseNat (xcLS1_tL3 d) (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)))
      (Word.eraseNat (xcLS1_tL4 d) (xcLS1_tL4_proper d) (xcLS1_tL4_holes d))) (Word.eraseNat (xcLS1_tL5 d) (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)))
      (Word.eraseNat (xcLS1_tL6 d) (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)) :=
  xcLS1_t_eraseNat_comp6L (xcLS1_tL1 d) (xcLS1_tL2 d) (xcLS1_tL3 d) (xcLS1_tL4 d) (xcLS1_tL5 d) (xcLS1_tL6 d) (xcLS1_feHWZp d) (xcLS1_feHWZh d)
    (xcLS1_tL1_proper d) (xcLS1_tL2_proper d) (xcLS1_tL3_proper d) (xcLS1_tL4_proper d) (xcLS1_tL5_proper d) (xcLS1_tL6_proper d)
    (xcLS1_tL2_holes d) (xcLS1_tL3_holes d) (xcLS1_tL4_holes d) (xcLS1_tL5_holes d) (xcLS1_tL6_holes d)

end

end TwoDualizableData

end Cattrace
