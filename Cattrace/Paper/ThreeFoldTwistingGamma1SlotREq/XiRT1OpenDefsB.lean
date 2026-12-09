import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1OpenDefs

/-! # XiRT1OpenDefsB — the B end of the opening square `xrs_T1_open`: the opened conjugated slot (G3, 2026-10-30; T1OPEN_PLAN.md, F1_SPEC.md §1
row T1_open, K5a)

`xrs_t1_Bend d M N P : xrs_openB₀ d M N P ≅ g1eRBOpen16 d M N P`. Both words share the nine factors `Cc E8 C1 Eb M N P G2a G2b` and the five
`G1 C7 Ed C2 Ca`; between them `xrs_openB₀` has `c1 ⊙ C5 ⊙ E6 ⊙ c2` (the crossing `⟦4▷3⟧`, the slot `Z₁' = T_A ⊗ U_{A*}` opened in place into
the bottom source `C5` and the sink `E6` on (2 3), the crossing back `⟦3▷4⟧`) and `g1eRBOpen16` has `C5' ⊙ E6'` under `U_{A*}` (the same triangle
on strand 3 with strand 4 idle on the left). The cell is the K5a content with the opened slot: `c2 = ⟦3▷4⟧` (t3's 3-part) is consumed with
`c1 = ⟦4▷3⟧` —
1. the opened slot closed again: `(slotBoxLower T_A R ≪≫ lowerTriangleOpen (A* ⊗ R))⁻¹` under `U_A ⊗ (U_{A*} ⊗ (U_A ⊗ −))` (the A-side opening
   `g1eRAOp46A`'s cell backwards, at the B word; `xrs_t1_openB` backwards);
2. `slotConj Z₁' R` under `tlComp₃₁ A (tlComp₃₁ A* (tlComp₃₁ A −))`: `c1 ⊙ Zs ⊙ c2` fused into the conjugated slot `Zt = b_{A*,A} ⊙ Z₁' ⊙ b_{A,A*}`
   on (4 3) (the bookkeeping of the associators; `g1eRBOp16A`'s cell);
3. `conjSlotOpen T_A R = slotIso (boxThroughBraid T_A) R ≪≫ slotBoxUpper T_A R`: `braidNat T_A (𝟙 A*)` carries the box `T_A` through `c2`, the
   syllepsis `ν_{A*,A}` cancels `c1 ⊙ c2`, `slotBoxUpper` reads the slot `U_{A*} ⊗ T_A` as the box on strand 3 under 4; then
   `tlComp₁₂ A* (lowerTriangleOpen R)` opens `T_A` into `C5' ⊙ E6'` under `U_{A*}` — all under `tlComp₁₂ A (tlComp₁₂ A* (tlComp₁₂ A −))`
   (`g1eRBOp16B`'s cell).
So `xrs_t1_Bend` is `g1eRBOp16A ≪≫ g1eRBOp16B`'s factors with the opening `lowerTriangleOpen` moved to the front, and the reading
`xrs_t1_B : g1eRBOp16A ≪≫ g1eRBOp16B = xrs_t1_openB ≪≫ xrs_t1_Bend` (XiRT1OpenB) is the whisker algebra of this arrangement.
Cross-piece obligation (F1_SPEC §6, K3b): the `c2` consumed here is the one K3b's Route B cancels by `ν(1,4)`; `A4` has no B-side partner. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option maxHeartbeats 1000000

noncomputable section

/-- **The B end of the opening square**: `c1 ⊙ C5 ⊙ E6 ⊙ c2 → U_{A*} ⊗ (C5' ⊙ E6')` under the nine factors `Cc … G2b` and over the five
`G1 … Ca` — the opened slot closed (1), `slotConj` (2), `conjSlotOpen` and `lowerTriangleOpen` under `U_{A*}` (3); see the module docstring. -/
def xrs_t1_Bend (d : TwoDualizableData A) (M N P : A ⟶ A) : xrs_openB₀ d M N P ≅ g1eRBOpen16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _
      (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A
            (slotBoxLower d.T (d.dual ⊗ (d.dual ⊗ A)) ≪≫ d.lowerTriangleOpen (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm _ ≪≫
          (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₃₁ A (tlComp₃₁ d.dual (tlComp₃₁ A
          (Iso.refl _ ≪⊗≫ slotConj (gamma1SlotRZ1 d) (d.dual ⊗ (d.dual ⊗ A)) ≪⊗≫ Iso.refl _)))) _ ≪≫
        whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A
          (conjSlotOpen d.T (d.dual ⊗ (d.dual ⊗ A)) ≪≫ tlComp₁₂ d.dual (d.lowerTriangleOpen (d.dual ⊗ (d.dual ⊗ A))))))) _ ≪≫
        α_ _ _ _)))))))))

end

end TwoDualizableData
end Cattrace
