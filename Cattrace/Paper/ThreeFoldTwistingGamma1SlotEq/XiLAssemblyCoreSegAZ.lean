import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXi
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAShapes

/-! # `XiLAssemblyCoreSegAZ`: the block identifications and the regroupings of SEG-A's ladder`

G3 left holder of `gamma1Slot_xi`, 2026-10-30 (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAZ`; prefix `xlc_`; no `sorry`).
The shared definitions of SEG-A's ladder, below both block-square modules (`…SegABox` by K5B_T35, `…SegABlocks`) and the squares:

* `xlc_segA_Z0`: the four `β` factors of the opened word regrouped are `gamma1SlotPiJ d` (`gamma1SlotPiJ_eq`), `rebr`-ed to the hole word
  `xL_A1W0` at `A` — the block of `xlc_frameT (Word.fill A (xL_A1W0 d)).eval`;
* `xlc_segA_Zmid`: the carried `β`s (`gamma1PiJWord`) are the lifted hole word `xlc_lift d (xL_A1W0 d)` (= `(xlc_WA d).eval` definitionally, the
  fill/subst identification, paid once here);
* `xlc_segA_rho0 … xlc_segA_rho16`: the regroupings `xlc_regZ` of the four crossings into one factor on the words of the carry (depth 6 with
  `xlc_segA_Z0` before the source passage, depth 7 with `xlc_segA_Zmid` after it) — the rungs of the ladder;
* `xlc_segA_rho0_eq`: `xlc_openT_A ≪≫ xlc_whiskT (rebr …) = xlc_segA_rho0` (`xlc_rho0_gen`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The identification of the braid block at the start of the carry: the four `β` factors regrouped are `gamma1SlotPiJ d`
(`gamma1SlotPiJ_eq`), `rebr`-ed to the hole word `xL_A1W0` at `A` (`xla_slotA_br1`) — the block of `xlc_frameT (Word.fill A (xL_A1W0 d)).eval`. -/
def xlc_segA_Z0 (d : TwoDualizableData A) :=
  gamma1SlotPiJ_eq d ≪≫ (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : gamma1SlotPiJ d ≅ (Word.fill A (xL_A1W0 d)).eval)

set_option maxHeartbeats 4000000 in
/-- The identification of the block after the source passage: the carried `β`s (γ₁'s four crossings of `gamma1JWord37–41`, written out so that the
squares never evaluate `gamma1PiJWord`) are the lifted hole word `xlc_lift d (xL_A1W0 d)` (= `(xlc_WA d).eval` definitionally, the fill/subst
identification paid once here): the bookkeeping `rebr gamma1PiJWord xlc_WA`. -/
def xlc_segA_Zmid (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))))))))) ≅ xlc_lift d (xL_A1W0 d) :=
  (rebr (gamma1PiJWord d) (xlc_WA d)
    ((show (gamma1PiJWord d).braids = (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).braids from rfl).trans (xlc_brJA d)) : _ ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 0 (`g1eAOpen35`) -/
def xlc_segA_rho0 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Z0 d) _)))))) : g1eAOpen35 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 1 (`g1eACarry35Word1`) -/
def xlc_segA_rho1 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Z0 d) _)))))) : g1eACarry35Word1 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 2 (`g1eACarry35Word2`) -/
def xlc_segA_rho2 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Z0 d) _)))))) : g1eACarry35Word2 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 3 (`g1eACarry35Word3`) -/
def xlc_segA_rho3 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Z0 d) _)))))) : g1eACarry35Word3 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 7 (`g1eACarry35Word7`) -/
def xlc_segA_rho7 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word7 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 8 (`g1eACarry35Word8`) -/
def xlc_segA_rho8 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word8 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 9 (`g1eACarry35Word9`) -/
def xlc_segA_rho9 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word9 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 10 (`g1eACarry35Word10`) -/
def xlc_segA_rho10 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word10 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 11 (`g1eACarry35Word11`) -/
def xlc_segA_rho11 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word11 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 12 (`g1eACarry35Word12`) -/
def xlc_segA_rho12 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word12 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 13 (`g1eACarry35Word13`) -/
def xlc_segA_rho13 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word13 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 14 (`g1eACarry35Word14`) -/
def xlc_segA_rho14 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word14 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 15 (`g1eACarry35Word15`) -/
def xlc_segA_rho15 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : g1eACarry35Word15 d M N P ≅ _)

/-- the regrouping of the four crossings into one factor on the word after carry move 16 (`gamma1JWord37`) -/
def xlc_segA_rho16 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xlc_regZ (xlc_segA_Zmid d) _))))))) : gamma1JWord37 d M N P ≅ _)

set_option maxHeartbeats 4000000 in
/-- `xlc_openT_A ≪≫ xlc_whiskT (rebr …)` is the regrouping `xlc_segA_rho0` (`xlc_regZ (xlc_segA_Z0 d)` at depth six). -/
theorem xlc_segA_rho0_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_openT_A d M N P ≪≫ xlc_whiskT d M N P (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _) =
      xlc_segA_rho0 d M N P := by
  unfold xlc_segA_rho0 xlc_openT_A xlc_whiskT xlc_segA_Z0
  exact xlc_rho0_gen _ _ _ _ _ _ (gamma1SlotPiJ_eq d) (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : gamma1SlotPiJ d ≅ (Word.fill A (xL_A1W0 d)).eval) _

end

end TwoDualizableData
end Cattrace
