import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs

/-! # `XiCoreL_S1UnitSide.Stair`: the seven carry steps of (U) as one staircase on the segment (G1)

Support for `xcLS1_unitSide`: the mirror of a450e's `xcLS1_t_stair`/`xcLS1_t_lhs_eq` (XiCoreL_S1Transport.Tools) for moves 46–52, read
forwards: `xcLS1_u_stair` (generic coherence: the slide at depth 11 and six sink passes at depths 12 … 17 are the `compNat` staircase of the
bricks in the shape of `xcLS1_tSegOf₄₅`), `xcLS1_uStair` (G4's seven bricks pasted), `xcLS1_u_lhs_eq` (Step46 ≪≫ … ≪≫ Step52 =
xcLS1_tSegOf₄₅ d M N P (xcLS1_uStair d)). Prefix `xcLS1_u`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

set_option maxHeartbeats 4000000 in
/-- The seven carry steps of (U) — the slide `whiskerLeftIso^11 (whiskerRightIso b₁ _ ≪≫ α_)` and six `whiskerLeftIso^k ((α_).symm ≪≫
whiskerRightIso bᵢ _ ≪≫ α_)` at depths 12 … 17 — are the staircase of the bricks (`compNat`, right-nested, after the slide) whiskered into the
word in the shape of `xcLS1_tSegOf₄₅`. Pure coherence; the mirror of a450e's `xcLS1_t_stair`. -/
theorem xcLS1_u_stair {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 a0 a1 a2 a3 a4 a5 a6 a7 z1 z2 z3 z4 z5 z6 z7 ω : B} (c1 : p0 ⟶ p1) (c2 : p1 ⟶ p2) (c3 : p2 ⟶ p3) (c4 : p3 ⟶ p4) (c5 : p4 ⟶ p5) (c6 : p5 ⟶ p6) (c7 : p6 ⟶ p7) (c8 : p7 ⟶ p8) (c9 : p8 ⟶ p9) (c10 : p9 ⟶ p10) (c11 : p10 ⟶ a0) (f2 : z1 ⟶ z2) (f3 : z2 ⟶ z3) (f4 : z3 ⟶ z4) (f5 : z4 ⟶ z5) (f6 : z5 ⟶ z6) (f7 : z6 ⟶ z7) (R : z7 ⟶ ω) (C0 : a0 ⟶ z1) (f1' : a0 ⟶ a1) (f2' : a1 ⟶ a2) (f3' : a2 ⟶ a3) (f4' : a3 ⟶ a4) (f5' : a4 ⟶ a5) (f6' : a5 ⟶ a6) (f7' : a6 ⟶ a7) (C1 : a1 ⟶ z1) (C2 : a2 ⟶ z2) (C3 : a3 ⟶ z3) (C4 : a4 ⟶ z4) (C5 : a5 ⟶ z5) (C6 : a6 ⟶ z6) (C7 : a7 ⟶ z7) (b1 : C0 ≅ f1' ≫ C1) (b2 : C1 ≫ f2 ≅ f2' ≫ C2) (b3 : C2 ≫ f3 ≅ f3' ≫ C3) (b4 : C3 ≫ f4 ≅ f4' ≫ C4) (b5 : C4 ≫ f5 ≅ f5' ≫ C5) (b6 : C5 ≫ f6 ≅ f6' ≫ C6) (b7 : C6 ≫ f7 ≅ f7' ≫ C7) :
    (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerRightIso b1 (f2 ≫ (f3 ≫ (f4 ≫ (f5 ≫ (f6 ≫ (f7 ≫ R)))))) ≪≫ α_ _ _ _)))))))))))) ≪≫
      (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f1' ((α_ _ _ _).symm ≪≫ (whiskerRightIso b2 (f3 ≫ (f4 ≫ (f5 ≫ (f6 ≫ (f7 ≫ R))))) ≪≫ α_ _ _ _)))))))))))))) ≪≫
      (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f1' (whiskerLeftIso f2' ((α_ _ _ _).symm ≪≫ (whiskerRightIso b3 (f4 ≫ (f5 ≫ (f6 ≫ (f7 ≫ R)))) ≪≫ α_ _ _ _))))))))))))))) ≪≫
      (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f1' (whiskerLeftIso f2' (whiskerLeftIso f3' ((α_ _ _ _).symm ≪≫ (whiskerRightIso b4 (f5 ≫ (f6 ≫ (f7 ≫ R))) ≪≫ α_ _ _ _)))))))))))))))) ≪≫
      (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f1' (whiskerLeftIso f2' (whiskerLeftIso f3' (whiskerLeftIso f4' ((α_ _ _ _).symm ≪≫ (whiskerRightIso b5 (f6 ≫ (f7 ≫ R)) ≪≫ α_ _ _ _))))))))))))))))) ≪≫
      (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f1' (whiskerLeftIso f2' (whiskerLeftIso f3' (whiskerLeftIso f4' (whiskerLeftIso f5' ((α_ _ _ _).symm ≪≫ (whiskerRightIso b6 (f7 ≫ R) ≪≫ α_ _ _ _)))))))))))))))))) ≪≫
      (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f1' (whiskerLeftIso f2' (whiskerLeftIso f3' (whiskerLeftIso f4' (whiskerLeftIso f5' (whiskerLeftIso f6' ((α_ _ _ _).symm ≪≫ (whiskerRightIso b7 R ≪≫ α_ _ _ _))))))))))))))))))) =
    (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (xcLS1_tReg₇ C0 f2 f3 f4 f5 f6 f7 R ≪≫ whiskerRightIso (whiskerRightIso b1 _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso f1' (compNat b2 (compNat b3 (compNat b4 (compNat b5 (compNat b6 b7))))) ≪≫ (α_ _ _ _).symm) R ≪≫ (xcLS1_tReg₇ f1' f2' f3' f4' f5' f6' f7' (C7 ≫ R) ≪≫ (α_ _ _ _).symm).symm)))))))))))) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄,
    xcLS1_tReg₃, xcLS1_tReg₂, compNat_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- G4's seven bricks of moves 46–52 as one cell on the segment: the slide `slideUnder₂T` creating `s1`, then the sink carried forward
past `s2 … s7` (`sinkBottomPast`, read backwards), pasted (`compNat`). -/
noncomputable def xcLS1_uStair (d : TwoDualizableData A) : xcLS1_tSeg45 d ≅ xcLS1_tSeg50 d :=
  whiskerRightIso (slideUnder₂T d.coevDual A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _
      (compNat (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))))).symm
      (compNat (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))).symm
      (compNat (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))).symm
      (compNat (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))).symm
      (compNat (sinkBottomPast d.coevDual ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))).symm
      (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))))))).symm))))) ≪≫
    (α_ _ _ _).symm

set_option maxHeartbeats 4000000 in
/-- G4's seven carry steps 46–52 are the staircase of their bricks whiskered into the word. -/
theorem xcLS1_u_lhs_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step46 d M N P ≪≫ g1eBCarry39Step47 d M N P ≪≫ g1eBCarry39Step48 d M N P ≪≫ g1eBCarry39Step49 d M N P ≪≫
        g1eBCarry39Step50 d M N P ≪≫ g1eBCarry39Step51 d M N P ≪≫ g1eBCarry39Step52 d M N P =
      xcLS1_tSegOf₄₅ d M N P (xcLS1_uStair d) := by
  unfold g1eBCarry39Step46 g1eBCarry39Step47 g1eBCarry39Step48 g1eBCarry39Step49 g1eBCarry39Step50 g1eBCarry39Step51 g1eBCarry39Step52
    xcLS1_tSegOf₄₅ xcLS1_uStair
  exact xcLS1_u_stair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

end TwoDualizableData

end Cattrace
