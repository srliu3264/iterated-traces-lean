import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Spine
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Conj
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lifts

/-! # `XiCoreL_S1UnitSide.Groups`: the fired letters `s2 … s7` of the unit side in G4's shape (G1)

Support for `xcLS1_unitSide`. For each fired letter `s_k` (`k = 2 … 7`; the hole word's spine element `xcLS1_uP(k+4)`, the letter's
sub-letters each under the idle hole), the G4-shaped hole word `xcLS1_uLg_k := Word.whiskerL (Obj.atom none) (xcLS1_tF_(k-1)w d)` (a450e's lift, XiCoreL_S1Transport.Lifts)
(letter 7 = a450e's `xcLS1_tL6g`), its transport and unit removal in a450e's hole-free shape (`whiskerNatLeft F (unitSwapIso ι ι' g)`, the
`lunitNat g` form), the agreement of the braidings of the two shapes (pair-filled, unit-filled, erased), the conjugation
`xcLS1_uG_k_sq` of the hole word's square pasting to the G4-shaped one by the bookkeeping `rebr`s (`xcLS1_u_transport_conj`,
`xcLS1_u_eraseNat_conj`, `xcLS1_u_squarePaste_conj`), and `xcLS1_uE_k_eval : (xcLS1_tF_(k-1) d).eval = G4's brick argument` (`rfl`).
Prefix `xcLS1_u`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The unit constraint of the idle strands at station 1 (the source of `s2`). -/
abbrev xcLS1_uι1 (d : TwoDualizableData A) := Obj.homIdIso (A ⊗ d.dual) (xcLS1_tF1w d).src
/-- The unit constraint of the idle strands at station 2 (the source of `s3`). -/
abbrev xcLS1_uι2 (d : TwoDualizableData A) := Obj.homIdIso (A ⊗ d.dual) (xcLS1_tF2w d).src
/-- The unit constraint of the idle strands at station 3 (the source of `s4`). -/
abbrev xcLS1_uι3 (d : TwoDualizableData A) := Obj.homIdIso (A ⊗ d.dual) (xcLS1_tF3w d).src
/-- The unit constraint of the idle strands at station 4 (the source of `s5`). -/
abbrev xcLS1_uι4 (d : TwoDualizableData A) := Obj.homIdIso (A ⊗ d.dual) (xcLS1_tF4w d).src
/-- The unit constraint of the idle strands at station 5 (the source of `s6`). -/
abbrev xcLS1_uι5 (d : TwoDualizableData A) := Obj.homIdIso (A ⊗ d.dual) (xcLS1_tF5w d).src

/-- The G4-shaped hole word of letter 2: the hole whiskered on the left of `s2` (a450e's lift `xcLS1_tF1w`). -/
abbrev xcLS1_uLg2 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom none) (xcLS1_tF1w d)
theorem xcLS1_uLg2_proper (d : TwoDualizableData A) : (xcLS1_uLg2 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uLg2_holes (d : TwoDualizableData A) : (xcLS1_uLg2 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- `s2`'s 1-cell is G4's (the brick's argument). -/
theorem xcLS1_uE2_eval (d : TwoDualizableData A) : (xcLS1_tF1 d).eval = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) := rfl

theorem xcLS1_uLg2_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uLg2 d) = whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι1 d) (xcLS1_uι2 d) (xcLS1_tF1 d).eval) := by
  show whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tF1w d)) = _
  rw [show Word.transport d.coevDual (xcLS1_tF1w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tF1w d) from rfl, Word.transport_id]
  rfl

theorem xcLS1_uLg2_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uLg2 d) (xcLS1_uLg2_proper d) (xcLS1_uLg2_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF1 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι1 d) (xcLS1_uι2 d) (xcLS1_tF1 d).eval)) _ ≪≫ α_ _ _ _ := by
  show α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF1 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (Word.eraseNat (xcLS1_tF1w d) (xcLS1_uLg2_proper d).1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _ = _
  rw [show Word.eraseNat (xcLS1_tF1w d) (xcLS1_uLg2_proper d).1 (Obj.holes_le_one _ rfl) = Word.transport (𝟙 (unitObj B)) (xcLS1_tF1w d) from rfl,
    Word.transport_id]
  rfl
/-- The braidings of the hole word's letter 2 and of the G4-shaped one agree: filled by the pair, by the unit, and erased. -/
theorem xcLS1_uG2_brX (d : TwoDualizableData A) : ((xcLS1_uP6 d).fill (A ⊗ d.dual)).braids = ((xcLS1_uLg2 d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_uG2_brI (d : TwoDualizableData A) : ((xcLS1_uP6 d).fill (unitObj B)).braids = ((xcLS1_uLg2 d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_uG2_brE (d : TwoDualizableData A) :
    ((xcLS1_uP6 d).erase (xcLS1_uP6_proper d) (xcLS1_uP6_holes d)).braids = ((xcLS1_uLg2 d).erase (xcLS1_uLg2_proper d) (xcLS1_uLg2_holes d)).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

/-- Letter 2's square pasting is the G4-shaped one conjugated by the bookkeeping of the erased and the pair-filled words. -/
theorem xcLS1_uG2_sq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uP6 d)) (Word.eraseNat (xcLS1_uP6 d) (xcLS1_uP6_proper d) (xcLS1_uP6_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_uP6 d).erase (xcLS1_uP6_proper d) (xcLS1_uP6_holes d)) ((xcLS1_uLg2 d).erase (xcLS1_uLg2_proper d) (xcLS1_uLg2_holes d)) (xcLS1_uG2_brE d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_uLg2 d)) (Word.eraseNat (xcLS1_uLg2 d) (xcLS1_uLg2_proper d) (xcLS1_uLg2_holes d)) ≪≫
        whiskerRightIso (rebr ((xcLS1_uP6 d).fill (A ⊗ d.dual)) ((xcLS1_uLg2 d).fill (A ⊗ d.dual)) (xcLS1_uG2_brX d)).symm _ := by
  rw [xcLS1_u_transport_conj d.coevDual (xcLS1_uP6 d) (xcLS1_uLg2 d) (xcLS1_uG2_brX d) (xcLS1_uG2_brI d),
    xcLS1_u_eraseNat_conj (xcLS1_uP6 d) (xcLS1_uLg2 d) (xcLS1_uP6_proper d) (xcLS1_uLg2_proper d) (xcLS1_uP6_holes d) (xcLS1_uG2_brE d) (xcLS1_uG2_brI d)]
  exact xcLS1_u_squarePaste_conj _ _ _ _ _

/-- The G4-shaped square pasting of letter 2 in a450e's hole-free shape. -/
theorem xcLS1_uG2_sqL (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uLg2 d)) (Word.eraseNat (xcLS1_uLg2 d) (xcLS1_uLg2_proper d) (xcLS1_uLg2_holes d)) =
      squarePaste (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι1 d) (xcLS1_uι2 d) (xcLS1_tF1 d).eval))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF1 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι1 d) (xcLS1_uι2 d) (xcLS1_tF1 d).eval)) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_uLg2_transport, xcLS1_uLg2_eraseNat]
  rfl

/-- The G4-shaped hole word of letter 3: the hole whiskered on the left of `s3` (a450e's lift `xcLS1_tF2w`). -/
abbrev xcLS1_uLg3 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom none) (xcLS1_tF2w d)
theorem xcLS1_uLg3_proper (d : TwoDualizableData A) : (xcLS1_uLg3 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uLg3_holes (d : TwoDualizableData A) : (xcLS1_uLg3 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- `s3`'s 1-cell is G4's (the brick's argument). -/
theorem xcLS1_uE3_eval (d : TwoDualizableData A) : (xcLS1_tF2 d).eval = (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) := rfl

theorem xcLS1_uLg3_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uLg3 d) = whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι2 d) (xcLS1_uι3 d) (xcLS1_tF2 d).eval) := by
  show whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tF2w d)) = _
  rw [show Word.transport d.coevDual (xcLS1_tF2w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tF2w d) from rfl, Word.transport_id]
  rfl

theorem xcLS1_uLg3_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uLg3 d) (xcLS1_uLg3_proper d) (xcLS1_uLg3_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF2 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι2 d) (xcLS1_uι3 d) (xcLS1_tF2 d).eval)) _ ≪≫ α_ _ _ _ := by
  show α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF2 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (Word.eraseNat (xcLS1_tF2w d) (xcLS1_uLg3_proper d).1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _ = _
  rw [show Word.eraseNat (xcLS1_tF2w d) (xcLS1_uLg3_proper d).1 (Obj.holes_le_one _ rfl) = Word.transport (𝟙 (unitObj B)) (xcLS1_tF2w d) from rfl,
    Word.transport_id]
  rfl
/-- The braidings of the hole word's letter 3 and of the G4-shaped one agree: filled by the pair, by the unit, and erased. -/
theorem xcLS1_uG3_brX (d : TwoDualizableData A) : ((xcLS1_uP7 d).fill (A ⊗ d.dual)).braids = ((xcLS1_uLg3 d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem xcLS1_uG3_brI (d : TwoDualizableData A) : ((xcLS1_uP7 d).fill (unitObj B)).braids = ((xcLS1_uLg3 d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem xcLS1_uG3_brE (d : TwoDualizableData A) :
    ((xcLS1_uP7 d).erase (xcLS1_uP7_proper d) (xcLS1_uP7_holes d)).braids = ((xcLS1_uLg3 d).erase (xcLS1_uLg3_proper d) (xcLS1_uLg3_holes d)).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

/-- Letter 3's square pasting is the G4-shaped one conjugated by the bookkeeping of the erased and the pair-filled words. -/
theorem xcLS1_uG3_sq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uP7 d)) (Word.eraseNat (xcLS1_uP7 d) (xcLS1_uP7_proper d) (xcLS1_uP7_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_uP7 d).erase (xcLS1_uP7_proper d) (xcLS1_uP7_holes d)) ((xcLS1_uLg3 d).erase (xcLS1_uLg3_proper d) (xcLS1_uLg3_holes d)) (xcLS1_uG3_brE d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_uLg3 d)) (Word.eraseNat (xcLS1_uLg3 d) (xcLS1_uLg3_proper d) (xcLS1_uLg3_holes d)) ≪≫
        whiskerRightIso (rebr ((xcLS1_uP7 d).fill (A ⊗ d.dual)) ((xcLS1_uLg3 d).fill (A ⊗ d.dual)) (xcLS1_uG3_brX d)).symm _ := by
  rw [xcLS1_u_transport_conj d.coevDual (xcLS1_uP7 d) (xcLS1_uLg3 d) (xcLS1_uG3_brX d) (xcLS1_uG3_brI d),
    xcLS1_u_eraseNat_conj (xcLS1_uP7 d) (xcLS1_uLg3 d) (xcLS1_uP7_proper d) (xcLS1_uLg3_proper d) (xcLS1_uP7_holes d) (xcLS1_uG3_brE d) (xcLS1_uG3_brI d)]
  exact xcLS1_u_squarePaste_conj _ _ _ _ _

/-- The G4-shaped square pasting of letter 3 in a450e's hole-free shape. -/
theorem xcLS1_uG3_sqL (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uLg3 d)) (Word.eraseNat (xcLS1_uLg3 d) (xcLS1_uLg3_proper d) (xcLS1_uLg3_holes d)) =
      squarePaste (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι2 d) (xcLS1_uι3 d) (xcLS1_tF2 d).eval))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF2 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι2 d) (xcLS1_uι3 d) (xcLS1_tF2 d).eval)) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_uLg3_transport, xcLS1_uLg3_eraseNat]
  rfl

/-- The G4-shaped hole word of letter 4: the hole whiskered on the left of `s4` (a450e's lift `xcLS1_tF3w`). -/
abbrev xcLS1_uLg4 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom none) (xcLS1_tF3w d)
theorem xcLS1_uLg4_proper (d : TwoDualizableData A) : (xcLS1_uLg4 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uLg4_holes (d : TwoDualizableData A) : (xcLS1_uLg4 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- `s4`'s 1-cell is G4's (the brick's argument). -/
theorem xcLS1_uE4_eval (d : TwoDualizableData A) : (xcLS1_tF3 d).eval = (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) := rfl

theorem xcLS1_uLg4_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uLg4 d) = whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι3 d) (xcLS1_uι4 d) (xcLS1_tF3 d).eval) := by
  show whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tF3w d)) = _
  rw [show Word.transport d.coevDual (xcLS1_tF3w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tF3w d) from rfl, Word.transport_id]
  rfl

theorem xcLS1_uLg4_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uLg4 d) (xcLS1_uLg4_proper d) (xcLS1_uLg4_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF3 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι3 d) (xcLS1_uι4 d) (xcLS1_tF3 d).eval)) _ ≪≫ α_ _ _ _ := by
  show α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF3 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (Word.eraseNat (xcLS1_tF3w d) (xcLS1_uLg4_proper d).1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _ = _
  rw [show Word.eraseNat (xcLS1_tF3w d) (xcLS1_uLg4_proper d).1 (Obj.holes_le_one _ rfl) = Word.transport (𝟙 (unitObj B)) (xcLS1_tF3w d) from rfl,
    Word.transport_id]
  rfl
/-- The braidings of the hole word's letter 4 and of the G4-shaped one agree: filled by the pair, by the unit, and erased. -/
theorem xcLS1_uG4_brX (d : TwoDualizableData A) : ((xcLS1_uP8 d).fill (A ⊗ d.dual)).braids = ((xcLS1_uLg4 d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem xcLS1_uG4_brI (d : TwoDualizableData A) : ((xcLS1_uP8 d).fill (unitObj B)).braids = ((xcLS1_uLg4 d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem xcLS1_uG4_brE (d : TwoDualizableData A) :
    ((xcLS1_uP8 d).erase (xcLS1_uP8_proper d) (xcLS1_uP8_holes d)).braids = ((xcLS1_uLg4 d).erase (xcLS1_uLg4_proper d) (xcLS1_uLg4_holes d)).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

/-- Letter 4's square pasting is the G4-shaped one conjugated by the bookkeeping of the erased and the pair-filled words. -/
theorem xcLS1_uG4_sq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uP8 d)) (Word.eraseNat (xcLS1_uP8 d) (xcLS1_uP8_proper d) (xcLS1_uP8_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_uP8 d).erase (xcLS1_uP8_proper d) (xcLS1_uP8_holes d)) ((xcLS1_uLg4 d).erase (xcLS1_uLg4_proper d) (xcLS1_uLg4_holes d)) (xcLS1_uG4_brE d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_uLg4 d)) (Word.eraseNat (xcLS1_uLg4 d) (xcLS1_uLg4_proper d) (xcLS1_uLg4_holes d)) ≪≫
        whiskerRightIso (rebr ((xcLS1_uP8 d).fill (A ⊗ d.dual)) ((xcLS1_uLg4 d).fill (A ⊗ d.dual)) (xcLS1_uG4_brX d)).symm _ := by
  rw [xcLS1_u_transport_conj d.coevDual (xcLS1_uP8 d) (xcLS1_uLg4 d) (xcLS1_uG4_brX d) (xcLS1_uG4_brI d),
    xcLS1_u_eraseNat_conj (xcLS1_uP8 d) (xcLS1_uLg4 d) (xcLS1_uP8_proper d) (xcLS1_uLg4_proper d) (xcLS1_uP8_holes d) (xcLS1_uG4_brE d) (xcLS1_uG4_brI d)]
  exact xcLS1_u_squarePaste_conj _ _ _ _ _

/-- The G4-shaped square pasting of letter 4 in a450e's hole-free shape. -/
theorem xcLS1_uG4_sqL (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uLg4 d)) (Word.eraseNat (xcLS1_uLg4 d) (xcLS1_uLg4_proper d) (xcLS1_uLg4_holes d)) =
      squarePaste (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι3 d) (xcLS1_uι4 d) (xcLS1_tF3 d).eval))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF3 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι3 d) (xcLS1_uι4 d) (xcLS1_tF3 d).eval)) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_uLg4_transport, xcLS1_uLg4_eraseNat]
  rfl

/-- The G4-shaped hole word of letter 5: the hole whiskered on the left of `s5` (a450e's lift `xcLS1_tF4w`). -/
abbrev xcLS1_uLg5 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom none) (xcLS1_tF4w d)
theorem xcLS1_uLg5_proper (d : TwoDualizableData A) : (xcLS1_uLg5 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uLg5_holes (d : TwoDualizableData A) : (xcLS1_uLg5 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- `s5`'s 1-cell is G4's (the brick's argument). -/
theorem xcLS1_uE5_eval (d : TwoDualizableData A) : (xcLS1_tF4 d).eval = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) := rfl

theorem xcLS1_uLg5_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uLg5 d) = whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι4 d) (xcLS1_uι5 d) (xcLS1_tF4 d).eval) := by
  show whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tF4w d)) = _
  rw [show Word.transport d.coevDual (xcLS1_tF4w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tF4w d) from rfl, Word.transport_id]
  rfl

theorem xcLS1_uLg5_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uLg5 d) (xcLS1_uLg5_proper d) (xcLS1_uLg5_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF4 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι4 d) (xcLS1_uι5 d) (xcLS1_tF4 d).eval)) _ ≪≫ α_ _ _ _ := by
  show α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF4 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (Word.eraseNat (xcLS1_tF4w d) (xcLS1_uLg5_proper d).1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _ = _
  rw [show Word.eraseNat (xcLS1_tF4w d) (xcLS1_uLg5_proper d).1 (Obj.holes_le_one _ rfl) = Word.transport (𝟙 (unitObj B)) (xcLS1_tF4w d) from rfl,
    Word.transport_id]
  rfl
/-- The braidings of the hole word's letter 5 and of the G4-shaped one agree: filled by the pair, by the unit, and erased. -/
theorem xcLS1_uG5_brX (d : TwoDualizableData A) : ((xcLS1_uP9 d).fill (A ⊗ d.dual)).braids = ((xcLS1_uLg5 d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_uG5_brI (d : TwoDualizableData A) : ((xcLS1_uP9 d).fill (unitObj B)).braids = ((xcLS1_uLg5 d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_uG5_brE (d : TwoDualizableData A) :
    ((xcLS1_uP9 d).erase (xcLS1_uP9_proper d) (xcLS1_uP9_holes d)).braids = ((xcLS1_uLg5 d).erase (xcLS1_uLg5_proper d) (xcLS1_uLg5_holes d)).braids := by
  simp only [Word.erase, Word.glueL, Word.braidE, Word.assocE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 5's square pasting is the G4-shaped one conjugated by the bookkeeping of the erased and the pair-filled words. -/
theorem xcLS1_uG5_sq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uP9 d)) (Word.eraseNat (xcLS1_uP9 d) (xcLS1_uP9_proper d) (xcLS1_uP9_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_uP9 d).erase (xcLS1_uP9_proper d) (xcLS1_uP9_holes d)) ((xcLS1_uLg5 d).erase (xcLS1_uLg5_proper d) (xcLS1_uLg5_holes d)) (xcLS1_uG5_brE d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_uLg5 d)) (Word.eraseNat (xcLS1_uLg5 d) (xcLS1_uLg5_proper d) (xcLS1_uLg5_holes d)) ≪≫
        whiskerRightIso (rebr ((xcLS1_uP9 d).fill (A ⊗ d.dual)) ((xcLS1_uLg5 d).fill (A ⊗ d.dual)) (xcLS1_uG5_brX d)).symm _ := by
  rw [xcLS1_u_transport_conj d.coevDual (xcLS1_uP9 d) (xcLS1_uLg5 d) (xcLS1_uG5_brX d) (xcLS1_uG5_brI d),
    xcLS1_u_eraseNat_conj (xcLS1_uP9 d) (xcLS1_uLg5 d) (xcLS1_uP9_proper d) (xcLS1_uLg5_proper d) (xcLS1_uP9_holes d) (xcLS1_uG5_brE d) (xcLS1_uG5_brI d)]
  exact xcLS1_u_squarePaste_conj _ _ _ _ _

/-- The G4-shaped square pasting of letter 5 in a450e's hole-free shape. -/
theorem xcLS1_uG5_sqL (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uLg5 d)) (Word.eraseNat (xcLS1_uLg5 d) (xcLS1_uLg5_proper d) (xcLS1_uLg5_holes d)) =
      squarePaste (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι4 d) (xcLS1_uι5 d) (xcLS1_tF4 d).eval))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF4 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι4 d) (xcLS1_uι5 d) (xcLS1_tF4 d).eval)) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_uLg5_transport, xcLS1_uLg5_eraseNat]
  rfl

/-- The G4-shaped hole word of letter 6: the hole whiskered on the left of `s6` (a450e's lift `xcLS1_tF5w`). -/
abbrev xcLS1_uLg6 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom none) (xcLS1_tF5w d)
theorem xcLS1_uLg6_proper (d : TwoDualizableData A) : (xcLS1_uLg6 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uLg6_holes (d : TwoDualizableData A) : (xcLS1_uLg6 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
/-- `s6`'s 1-cell is G4's (the brick's argument). -/
theorem xcLS1_uE6_eval (d : TwoDualizableData A) : (xcLS1_tF5 d).eval = ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) := rfl

theorem xcLS1_uLg6_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uLg6 d) = whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι5 d) (xcLS1_tι6 d) (xcLS1_tF5 d).eval) := by
  show whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tF5w d)) = _
  rw [show Word.transport d.coevDual (xcLS1_tF5w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tF5w d) from rfl, Word.transport_id]
  rfl

theorem xcLS1_uLg6_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uLg6 d) (xcLS1_uLg6_proper d) (xcLS1_uLg6_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF5 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι5 d) (xcLS1_tι6 d) (xcLS1_tF5 d).eval)) _ ≪≫ α_ _ _ _ := by
  show α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF5 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (Word.eraseNat (xcLS1_tF5w d) (xcLS1_uLg6_proper d).1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _ = _
  rw [show Word.eraseNat (xcLS1_tF5w d) (xcLS1_uLg6_proper d).1 (Obj.holes_le_one _ rfl) = Word.transport (𝟙 (unitObj B)) (xcLS1_tF5w d) from rfl,
    Word.transport_id]
  rfl
/-- The braidings of the hole word's letter 6 and of the G4-shaped one agree: filled by the pair, by the unit, and erased. -/
theorem xcLS1_uG6_brX (d : TwoDualizableData A) : ((xcLS1_uP10 d).fill (A ⊗ d.dual)).braids = ((xcLS1_uLg6 d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem xcLS1_uG6_brI (d : TwoDualizableData A) : ((xcLS1_uP10 d).fill (unitObj B)).braids = ((xcLS1_uLg6 d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem xcLS1_uG6_brE (d : TwoDualizableData A) :
    ((xcLS1_uP10 d).erase (xcLS1_uP10_proper d) (xcLS1_uP10_holes d)).braids = ((xcLS1_uLg6 d).erase (xcLS1_uLg6_proper d) (xcLS1_uLg6_holes d)).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

/-- Letter 6's square pasting is the G4-shaped one conjugated by the bookkeeping of the erased and the pair-filled words. -/
theorem xcLS1_uG6_sq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uP10 d)) (Word.eraseNat (xcLS1_uP10 d) (xcLS1_uP10_proper d) (xcLS1_uP10_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_uP10 d).erase (xcLS1_uP10_proper d) (xcLS1_uP10_holes d)) ((xcLS1_uLg6 d).erase (xcLS1_uLg6_proper d) (xcLS1_uLg6_holes d)) (xcLS1_uG6_brE d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_uLg6 d)) (Word.eraseNat (xcLS1_uLg6 d) (xcLS1_uLg6_proper d) (xcLS1_uLg6_holes d)) ≪≫
        whiskerRightIso (rebr ((xcLS1_uP10 d).fill (A ⊗ d.dual)) ((xcLS1_uLg6 d).fill (A ⊗ d.dual)) (xcLS1_uG6_brX d)).symm _ := by
  rw [xcLS1_u_transport_conj d.coevDual (xcLS1_uP10 d) (xcLS1_uLg6 d) (xcLS1_uG6_brX d) (xcLS1_uG6_brI d),
    xcLS1_u_eraseNat_conj (xcLS1_uP10 d) (xcLS1_uLg6 d) (xcLS1_uP10_proper d) (xcLS1_uLg6_proper d) (xcLS1_uP10_holes d) (xcLS1_uG6_brE d) (xcLS1_uG6_brI d)]
  exact xcLS1_u_squarePaste_conj _ _ _ _ _

/-- The G4-shaped square pasting of letter 6 in a450e's hole-free shape. -/
theorem xcLS1_uG6_sqL (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uLg6 d)) (Word.eraseNat (xcLS1_uLg6 d) (xcLS1_uLg6_proper d) (xcLS1_uLg6_holes d)) =
      squarePaste (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι5 d) (xcLS1_tι6 d) (xcLS1_tF5 d).eval))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tF5 d).eval).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_uι5 d) (xcLS1_tι6 d) (xcLS1_tF5 d).eval)) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_uLg6_transport, xcLS1_uLg6_eraseNat]
  rfl

/-- Letter 7 is a450e's `xcLS1_tL6g` (the hole whiskered on the left of `s7`): its 1-cell `xcLS1_tE7` is G4's brick argument. -/
theorem xcLS1_uE7_eval (d : TwoDualizableData A) : xcLS1_tE7 d = (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))) := rfl
/-- The braidings of the hole word's letter 7 and of the G4-shaped one agree: filled by the pair, by the unit, and erased. -/
theorem xcLS1_uG7_brX (d : TwoDualizableData A) : ((xcLS1_uP11 d).fill (A ⊗ d.dual)).braids = ((xcLS1_tL6g d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_uG7_brI (d : TwoDualizableData A) : ((xcLS1_uP11 d).fill (unitObj B)).braids = ((xcLS1_tL6g d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_uG7_brE (d : TwoDualizableData A) :
    ((xcLS1_uP11 d).erase (xcLS1_uP11_proper d) (xcLS1_uP11_holes d)).braids = ((xcLS1_tL6g d).erase (xcLS1_tL6g_proper d) (xcLS1_tL6g_holes d)).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 7's square pasting is the G4-shaped one conjugated by the bookkeeping of the erased and the pair-filled words. -/
theorem xcLS1_uG7_sq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uP11 d)) (Word.eraseNat (xcLS1_uP11 d) (xcLS1_uP11_proper d) (xcLS1_uP11_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_uP11 d).erase (xcLS1_uP11_proper d) (xcLS1_uP11_holes d)) ((xcLS1_tL6g d).erase (xcLS1_tL6g_proper d) (xcLS1_tL6g_holes d)) (xcLS1_uG7_brE d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_tL6g d)) (Word.eraseNat (xcLS1_tL6g d) (xcLS1_tL6g_proper d) (xcLS1_tL6g_holes d)) ≪≫
        whiskerRightIso (rebr ((xcLS1_uP11 d).fill (A ⊗ d.dual)) ((xcLS1_tL6g d).fill (A ⊗ d.dual)) (xcLS1_uG7_brX d)).symm _ := by
  rw [xcLS1_u_transport_conj d.coevDual (xcLS1_uP11 d) (xcLS1_tL6g d) (xcLS1_uG7_brX d) (xcLS1_uG7_brI d),
    xcLS1_u_eraseNat_conj (xcLS1_uP11 d) (xcLS1_tL6g d) (xcLS1_uP11_proper d) (xcLS1_tL6g_proper d) (xcLS1_uP11_holes d) (xcLS1_uG7_brE d) (xcLS1_uG7_brI d)]
  exact xcLS1_u_squarePaste_conj _ _ _ _ _

/-- The G4-shaped square pasting of letter 7 in a450e's hole-free shape. -/
theorem xcLS1_uG7_sqL (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_tL6g d)) (Word.eraseNat (xcLS1_tL6g d) (xcLS1_tL6g_proper d) (xcLS1_tL6g_holes d)) =
      squarePaste (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_tι6 d) (xcLS1_tι6 d) (xcLS1_tE7 d)))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tE7 d)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_tι6 d) (xcLS1_tι6 d) (xcLS1_tE7 d))) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_tL6g_transport, xcLS1_tL6g_eraseNat]
  rfl

end

end TwoDualizableData

end Cattrace
