import Cattrace.Bicategory.Monoidal.Basic

/-! # The exchange chains of `sinkTop_core` (G2 part `SinkTopCoreSteps`)

The four coherence-and-interchange lemmas of the glue of `sinkTop_core` (`UpperOpenUnnest`, G3): the sink block law is the
composite of three letter laws (`st_L` of LunitTensorAssoc, `pentNat_sletter_aInv` of PentNatSletter, `st_A`), and between
their applications the letters of the two sides have to be brought into the same order. These lemmas do exactly that, in a
bicategory with every object, 1-cell and 2-cell a variable: each is an equation between two `⊗≫`-chains of the same whiskered
2-cells, proved by a `calc` whose steps are `bicategory` (coherence), `whisker_exchange` (two 2-cells acting on disjoint
letters change places) and the cancellation of an inverse pair. The instance in `SinkTopCoreGlue` substitutes the letters of
`sinkTop_core`: `st_sinkTop_steps₁` moves the `F` and `L` letters past the `a•` letters on the left side, `st_sinkTop_steps₂`
regroups for the `F` law, `st_sinkTop_steps₃` cancels the interchanger `blockInterchange` and moves the `F`/`L` letters past
the last two `a•` letters, `st_sinkTop_steps₄` orders the right side (its tensorator pair `g15`/`g16` around `nestAssocInv`
is re-created). Generated from the word model of the chains (G2, 2026-10-26); the names `fᵢ` are the 1-cell letters,
`gᵢ nᵢ uᵢ pᵢ lᵢ eᵢ b1 c3 v1 π1 π2` the 2-cells (tensorators, `assocInvNat`, unit constraints, `pentRev`, the `L` letters,
the units, `blockInterchange`, a counit, `nestAssocInv`, `st_pent`), `mXᵢ` the `trWhisk`-whiskered ones. -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- **Left side, part 1**: the tensorator pair `g4` cancels across `g5`, the pair `g13`/`g14` across the two units `e1`, `e2`; the `F`/`L` letters (`g9 g10 n1 g11 g12 u1 l1`) pass the `a•` letters (`e1 e2 p2`); `g12` passes `u1`; `g12`/`l1` pass `n2`/`u2`, so that the `L` letters are contiguous (the `L` law applies). -/
theorem st_sinkTop_steps₁ {X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 : B} {f1 : X1 ⟶ X2} {f2 : X2 ⟶ X3} {f3 : X3 ⟶ X4} {f4 : X2 ⟶ X3} {f5 : X2 ⟶ X5} {f6 : X5 ⟶ X3} {f7 : X5 ⟶ X3} {f8 : X2 ⟶ X3} {f9 : X1 ⟶ X6} {f10 : X6 ⟶ X2} {f11 : X6 ⟶ X5} {f12 : X1 ⟶ X5} {f13 : X1 ⟶ X5} {f14 : X1 ⟶ X7} {f15 : X7 ⟶ X5} {f16 : X5 ⟶ X8} {f17 : X8 ⟶ X3} {f18 : X7 ⟶ X8} {f19 : X7 ⟶ X8} {f20 : X7 ⟶ X9} {f21 : X9 ⟶ X8} {f22 : X9 ⟶ X3} {f23 : X7 ⟶ X9} {f24 : X9 ⟶ X3} {f25 : X7 ⟶ X3} {f26 : X1 ⟶ X3} {f27 : X1 ⟶ X10} {f28 : X10 ⟶ X1} {f29 : X10 ⟶ X11} {f30 : X11 ⟶ X10} {f31 : X11 ⟶ X12} {f32 : X12 ⟶ X7} {f33 : X12 ⟶ X13} {f34 : X13 ⟶ X9} {f35 : X12 ⟶ X13} {f36 : X13 ⟶ X3} {f37 : X13 ⟶ X14} {f38 : X14 ⟶ X4} {f39 : X12 ⟶ X15} {f40 : X15 ⟶ X14} {f41 : X12 ⟶ X15} {f42 : X11 ⟶ X16} {f43 : X16 ⟶ X15} {g2 : (f5 ≫ f6) ≅ f4} {g4 : (f5 ≫ f7) ≅ f8} {g5 : (f9 ≫ f10) ≅ f1} {g6 : (f10 ≫ f5) ≅ f11} {g7 : (f9 ≫ f11) ≅ f12} {g8 : (f14 ≫ f15) ≅ f13} {g9 : (f16 ≫ f17) ≅ f7} {g10 : (f15 ≫ f16) ≅ f18} {g11 : (f20 ≫ f21) ≅ f19} {g12 : (f21 ≫ f17) ≅ f22} {g13 : (f23 ≫ f24) ≅ f25} {g14 : (f14 ≫ f25) ≅ f26} {e1 : 𝟙 X1 ≅ (f27 ≫ f28)} {e2 : 𝟙 X10 ≅ (f29 ≫ f30)} {p2 : (f30 ≫ f28 ≫ f14) ≅ (f31 ≫ f32)} {n2 : (f33 ≫ f34) ≅ (f32 ≫ f23)} {u2 : f33 ≅ f35} {l2 : (f34 ≫ f24) ≅ f36} {l3 : (f37 ≫ f38) ≅ (f36 ≫ f3)} {b1 : (f39 ≫ f40) ≅ (f35 ≫ f37)} {u3 : f41 ≅ f39} {n3 : (f42 ≫ f43) ≅ (f31 ≫ f41)} {mg1 : f2 ⟶ f4} {mg3 : f6 ⟶ f7} {mp1 : f12 ⟶ f13} {mn1 : f18 ⟶ f19} {mu1 : f20 ⟶ f23} {ml1 : f22 ⟶ f24} :
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        ((f1) ◁ (g4.hom ▷ f3) ≫ (g5.inv) ▷ (f8 ≫ f3)) ⊗≫
        f9 ◁ f10 ◁ g4.inv ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        f14 ◁ g13.hom ▷ f3 ⊗≫
        g14.hom ▷ f3 ⊗≫
        e1.hom ▷ f26 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f26 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) =
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ (𝟙 (f34 ≫ f21 ≫ f17 ≫ f3) ⊗≫
        f34 ◁ g12.hom ▷ f3 ⊗≫
        f34 ◁ ml1 ▷ f3 ⊗≫
        l2.hom ▷ f3 ⊗≫
        l3.inv ⊗≫
        𝟙 (f37 ≫ f38)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
  calc _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        ((g5.inv) ▷ ((f5 ≫ f7) ≫ f3) ≫ (f9 ≫ f10) ◁ (g4.hom ▷ f3)) ⊗≫
        f9 ◁ f10 ◁ g4.inv ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        f14 ◁ g13.hom ▷ f3 ⊗≫
        g14.hom ▷ f3 ⊗≫
        e1.hom ▷ f26 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f26 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange (g5.inv) (g4.hom ▷ f3)]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        (f9 ◁ f10 ◁ g4.hom ▷ f3 ≫ f9 ◁ f10 ◁ g4.inv ▷ f3) ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        f14 ◁ g13.hom ▷ f3 ⊗≫
        g14.hom ▷ f3 ⊗≫
        e1.hom ▷ f26 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f26 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        f14 ◁ g13.hom ▷ f3 ⊗≫
        g14.hom ▷ f3 ⊗≫
        e1.hom ▷ f26 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f26 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [show f9 ◁ f10 ◁ g4.hom ▷ f3 ≫ f9 ◁ f10 ◁ g4.inv ▷ f3 = 𝟙 _ from by simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]]; bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        ((𝟙 X1) ◁ (f14 ◁ g13.hom ▷ f3 ⊗≫ g14.hom ▷ f3) ≫ (e1.hom ⊗≫ f27 ◁ e2.hom ▷ f28) ▷ (f26 ≫ f3)) ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        ((e1.hom ⊗≫ f27 ◁ e2.hom ▷ f28) ▷ (f14 ≫ ((f23 ≫ f24) ≫ f3)) ≫ (f27 ≫ ((f29 ≫ f30) ≫ f28)) ◁ (f14 ◁ g13.hom ▷ f3 ⊗≫ g14.hom ▷ f3)) ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange ((e1.hom ⊗≫ f27 ◁ e2.hom ▷ f28)) ((f14 ◁ g13.hom ▷ f3 ⊗≫ g14.hom ▷ f3))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f23 ▷ f24 ▷ f3 ⊗≫
        (f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.hom ▷ f3 ⊗≫ (f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.hom ▷ f3 ≫ f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3) ⊗≫ f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3) ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f23 ▷ f24 ▷ f3 ⊗≫
        (f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.hom ▷ f3 ≫ f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3) ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [show f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.hom ▷ f3 ≫ f27 ◁ f29 ◁ f30 ◁ f28 ◁ g14.inv ▷ f3 = 𝟙 _ from by simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]]; bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        f14 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f14 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f14 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f14 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f14 ◁ f20 ◁ g12.hom ▷ f3 ⊗≫
        f14 ◁ mu1 ▷ f22 ▷ f3 ⊗≫
        f14 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f23 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [show f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.hom ▷ f3 ≫ f27 ◁ f29 ◁ f30 ◁ f28 ◁ f14 ◁ g13.inv ▷ f3 = 𝟙 _ from by simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]]; bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        ((𝟙 X1 ≫ f14) ◁ (f15 ◁ g9.inv ▷ f3 ⊗≫ g10.hom ▷ f17 ▷ f3 ⊗≫ mn1 ▷ f17 ▷ f3 ⊗≫ g11.inv ▷ f17 ▷ f3 ⊗≫ f20 ◁ g12.hom ▷ f3 ⊗≫ mu1 ▷ f22 ▷ f3 ⊗≫ f23 ◁ ml1 ▷ f3) ≫ (e1.hom ▷ f14 ⊗≫ f27 ◁ e2.hom ▷ f28 ▷ f14 ⊗≫ f27 ◁ f29 ◁ p2.hom) ▷ (f23 ≫ (f24 ≫ f3))) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        ((e1.hom ▷ f14 ⊗≫ f27 ◁ e2.hom ▷ f28 ▷ f14 ⊗≫ f27 ◁ f29 ◁ p2.hom) ▷ (f15 ≫ (f7 ≫ f3)) ≫ (f27 ≫ (f29 ≫ (f31 ≫ f32))) ◁ (f15 ◁ g9.inv ▷ f3 ⊗≫ g10.hom ▷ f17 ▷ f3 ⊗≫ mn1 ▷ f17 ▷ f3 ⊗≫ g11.inv ▷ f17 ▷ f3 ⊗≫ f20 ◁ g12.hom ▷ f3 ⊗≫ mu1 ▷ f22 ▷ f3 ⊗≫ f23 ◁ ml1 ▷ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange ((e1.hom ▷ f14 ⊗≫ f27 ◁ e2.hom ▷ f28 ▷ f14 ⊗≫ f27 ◁ f29 ◁ p2.hom)) ((f15 ◁ g9.inv ▷ f3 ⊗≫ g10.hom ▷ f17 ▷ f3 ⊗≫ mn1 ▷ f17 ▷ f3 ⊗≫ g11.inv ▷ f17 ▷ f3 ⊗≫ f20 ◁ g12.hom ▷ f3 ⊗≫ mu1 ▷ f22 ▷ f3 ⊗≫ f23 ◁ ml1 ▷ f3))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        ((f27 ≫ (f29 ≫ (f31 ≫ (f32 ≫ f20)))) ◁ (g12.hom ▷ f3) ≫ (f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1) ▷ (f22 ≫ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        ((f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1) ▷ ((f21 ≫ f17) ≫ f3) ≫ (f27 ≫ (f29 ≫ (f31 ≫ (f32 ≫ f23)))) ◁ (g12.hom ▷ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f23 ◁ ml1 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f24 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange (f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1) (g12.hom ▷ f3)]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        ((f27 ≫ (f29 ≫ (f31 ≫ (f32 ≫ f23)))) ◁ (g12.hom ▷ f3 ⊗≫ ml1 ▷ f3) ≫ (f27 ◁ f29 ◁ f31 ◁ n2.inv ⊗≫ f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34) ▷ (f24 ≫ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        ((f27 ◁ f29 ◁ f31 ◁ n2.inv ⊗≫ f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34) ▷ ((f21 ≫ f17) ≫ f3) ≫ (f27 ≫ (f29 ≫ (f31 ≫ (f35 ≫ f34)))) ◁ (g12.hom ▷ f3 ⊗≫ ml1 ▷ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l2.hom ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ l3.inv ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange ((f27 ◁ f29 ◁ f31 ◁ n2.inv ⊗≫ f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34)) ((g12.hom ▷ f3 ⊗≫ ml1 ▷ f3))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ (𝟙 (f34 ≫ f21 ≫ f17 ≫ f3) ⊗≫
        f34 ◁ g12.hom ▷ f3 ⊗≫
        f34 ◁ ml1 ▷ f3 ⊗≫
        l2.hom ▷ f3 ⊗≫
        l3.inv ⊗≫
        𝟙 (f37 ≫ f38)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory

/-- **Left side, part 2**: after the `L` law, the regroup that makes the `F` letters and `π1` contiguous (the `F` law applies). -/
theorem st_sinkTop_steps₂ {X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X19 : B} {f1 : X1 ⟶ X2} {f2 : X2 ⟶ X3} {f3 : X3 ⟶ X4} {f4 : X2 ⟶ X3} {f5 : X2 ⟶ X5} {f6 : X5 ⟶ X3} {f7 : X5 ⟶ X3} {f9 : X1 ⟶ X6} {f10 : X6 ⟶ X2} {f11 : X6 ⟶ X5} {f12 : X1 ⟶ X5} {f13 : X1 ⟶ X5} {f14 : X1 ⟶ X7} {f15 : X7 ⟶ X5} {f16 : X5 ⟶ X8} {f17 : X8 ⟶ X3} {f18 : X7 ⟶ X8} {f19 : X7 ⟶ X8} {f20 : X7 ⟶ X9} {f21 : X9 ⟶ X8} {f23 : X7 ⟶ X9} {f27 : X1 ⟶ X10} {f28 : X10 ⟶ X1} {f29 : X10 ⟶ X11} {f30 : X11 ⟶ X10} {f31 : X11 ⟶ X12} {f32 : X12 ⟶ X7} {f33 : X12 ⟶ X13} {f34 : X13 ⟶ X9} {f35 : X12 ⟶ X13} {f37 : X13 ⟶ X14} {f38 : X14 ⟶ X4} {f39 : X12 ⟶ X15} {f40 : X15 ⟶ X14} {f41 : X12 ⟶ X15} {f42 : X11 ⟶ X16} {f43 : X16 ⟶ X15} {f50 : X19 ⟶ X8} {f52 : X19 ⟶ X4} {f53 : X4 ⟶ X3} {f54 : X19 ⟶ X4} {f61 : X14 ⟶ X19} {g2 : (f5 ≫ f6) ≅ f4} {g5 : (f9 ≫ f10) ≅ f1} {g6 : (f10 ≫ f5) ≅ f11} {g7 : (f9 ≫ f11) ≅ f12} {g8 : (f14 ≫ f15) ≅ f13} {g9 : (f16 ≫ f17) ≅ f7} {g10 : (f15 ≫ f16) ≅ f18} {g11 : (f20 ≫ f21) ≅ f19} {e1 : 𝟙 X1 ≅ (f27 ≫ f28)} {e2 : 𝟙 X10 ≅ (f29 ≫ f30)} {p2 : (f30 ≫ f28 ≫ f14) ≅ (f31 ≫ f32)} {n2 : (f33 ≫ f34) ≅ (f32 ≫ f23)} {u2 : f33 ≅ f35} {b1 : (f39 ≫ f40) ≅ (f35 ≫ f37)} {u3 : f41 ≅ f39} {n3 : (f42 ≫ f43) ≅ (f31 ≫ f41)} {n6 : (f52 ≫ f53) ≅ (f50 ≫ f17)} {u6 : f52 ≅ f54} {c3 : (f53 ≫ f3) ≅ 𝟙 X4} {l4 : (f61 ≫ f54) ≅ f38} {π1 : (f34 ≫ f21) ≅ (f37 ≫ f61 ≫ f50)} {mg1 : f2 ⟶ f4} {mg3 : f6 ⟶ f7} {mp1 : f12 ⟶ f13} {mn1 : f18 ⟶ f19} {mu1 : f20 ⟶ f23} :
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g10.hom ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mn1 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ g11.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ mu1 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ n2.inv ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u2.hom ▷ f34 ▷ f21 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ (𝟙 (f34 ≫ f21 ≫ f17 ≫ f3) ⊗≫
        π1.hom ▷ f17 ▷ f3 ⊗≫
        f37 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f37 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f37 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f37 ◁ l4.hom ⊗≫
        𝟙 (f37 ≫ f38)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) =
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ (𝟙 (f32 ≫ f15 ≫ f16) ⊗≫
        f32 ◁ g10.hom ⊗≫
        f32 ◁ mn1 ⊗≫
        f32 ◁ g11.inv ⊗≫
        f32 ◁ mu1 ▷ f21 ⊗≫
        n2.inv ▷ f21 ⊗≫
        u2.hom ▷ f34 ▷ f21 ⊗≫
        f35 ◁ π1.hom ⊗≫
        𝟙 (f35 ≫ f37 ≫ f61 ≫ f50)) ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ l4.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
  calc _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ (𝟙 (f32 ≫ f15 ≫ f16) ⊗≫
        f32 ◁ g10.hom ⊗≫
        f32 ◁ mn1 ⊗≫
        f32 ◁ g11.inv ⊗≫
        f32 ◁ mu1 ▷ f21 ⊗≫
        n2.inv ▷ f21 ⊗≫
        u2.hom ▷ f34 ▷ f21 ⊗≫
        f35 ◁ π1.hom ⊗≫
        𝟙 (f35 ≫ f37 ≫ f61 ≫ f50)) ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ l4.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory

/-- **Left side, part 3**: after the `F` law, `blockInterchange` (`b1`) passes the `L_R` letters and cancels its inverse; the `F_R`/`L_R` letters pass `u3`/`n3`; `g9` moves to the front (the `a•` law applies). -/
theorem st_sinkTop_steps₃ {X1 X2 X3 X4 X5 X6 X7 X8 X10 X11 X12 X13 X14 X15 X16 X18 X19 : B} {f1 : X1 ⟶ X2} {f2 : X2 ⟶ X3} {f3 : X3 ⟶ X4} {f4 : X2 ⟶ X3} {f5 : X2 ⟶ X5} {f6 : X5 ⟶ X3} {f7 : X5 ⟶ X3} {f9 : X1 ⟶ X6} {f10 : X6 ⟶ X2} {f11 : X6 ⟶ X5} {f12 : X1 ⟶ X5} {f13 : X1 ⟶ X5} {f14 : X1 ⟶ X7} {f15 : X7 ⟶ X5} {f16 : X5 ⟶ X8} {f17 : X8 ⟶ X3} {f27 : X1 ⟶ X10} {f28 : X10 ⟶ X1} {f29 : X10 ⟶ X11} {f30 : X11 ⟶ X10} {f31 : X11 ⟶ X12} {f32 : X12 ⟶ X7} {f35 : X12 ⟶ X13} {f37 : X13 ⟶ X14} {f38 : X14 ⟶ X4} {f39 : X12 ⟶ X15} {f40 : X15 ⟶ X14} {f41 : X12 ⟶ X15} {f42 : X11 ⟶ X16} {f43 : X16 ⟶ X15} {f47 : X18 ⟶ X5} {f49 : X18 ⟶ X19} {f50 : X19 ⟶ X8} {f51 : X18 ⟶ X19} {f52 : X19 ⟶ X4} {f53 : X4 ⟶ X3} {f54 : X19 ⟶ X4} {f59 : X15 ⟶ X18} {f60 : X15 ⟶ X14} {f61 : X14 ⟶ X19} {g2 : (f5 ≫ f6) ≅ f4} {g5 : (f9 ≫ f10) ≅ f1} {g6 : (f10 ≫ f5) ≅ f11} {g7 : (f9 ≫ f11) ≅ f12} {g8 : (f14 ≫ f15) ≅ f13} {g9 : (f16 ≫ f17) ≅ f7} {e1 : 𝟙 X1 ≅ (f27 ≫ f28)} {e2 : 𝟙 X10 ≅ (f29 ≫ f30)} {p2 : (f30 ≫ f28 ≫ f14) ≅ (f31 ≫ f32)} {b1 : (f39 ≫ f40) ≅ (f35 ≫ f37)} {u3 : f41 ≅ f39} {n3 : (f42 ≫ f43) ≅ (f31 ≫ f41)} {n5 : (f49 ≫ f50) ≅ (f47 ≫ f16)} {u5 : f49 ≅ f51} {n6 : (f52 ≫ f53) ≅ (f50 ≫ f17)} {u6 : f52 ≅ f54} {c3 : (f53 ≫ f3) ≅ 𝟙 X4} {n7 : (f60 ≫ f61) ≅ (f59 ≫ f51)} {u7 : f60 ≅ f40} {l4 : (f61 ≫ f54) ≅ f38} {π2 : (f32 ≫ f15) ≅ (f39 ≫ f59 ≫ f47)} {mg1 : f2 ⟶ f4} {mg3 : f6 ⟶ f7} {mp1 : f12 ⟶ f13} :
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ (𝟙 (f32 ≫ f15 ≫ f16) ⊗≫
        π2.hom ▷ f16 ⊗≫
        f39 ◁ f59 ◁ n5.inv ⊗≫
        f39 ◁ f59 ◁ u5.hom ▷ f50 ⊗≫
        f39 ◁ n7.inv ▷ f50 ⊗≫
        f39 ◁ u7.hom ▷ f61 ▷ f50 ⊗≫
        b1.hom ▷ f61 ▷ f50 ⊗≫
        𝟙 (f35 ≫ f37 ≫ f61 ≫ f50)) ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f35 ◁ f37 ◁ l4.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) =
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        (𝟙 (f1 ≫ f5) ⊗≫
        g5.inv ▷ f5 ⊗≫
        f9 ◁ g6.hom ⊗≫
        g7.hom ⊗≫
        mp1 ⊗≫
        g8.inv ⊗≫
        e1.hom ▷ f14 ▷ f15 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f59 ▷ f47 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f59 ▷ f47 ⊗≫
        𝟙 ((f27 ≫ f29 ≫ f42) ≫ f43 ≫ f59 ≫ f47)) ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
  calc _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        ((f27 ◁ f29 ◁ f31 ◁ b1.hom) ▷ (f61 ≫ ((f50 ≫ f17) ≫ f3)) ≫ (f27 ≫ (f29 ≫ (f31 ≫ (f35 ≫ f37)))) ◁ (f61 ◁ n6.inv ▷ f3 ⊗≫ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f61 ◁ f54 ◁ c3.hom ⊗≫ l4.hom)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        ((f27 ≫ (f29 ≫ (f31 ≫ (f39 ≫ f40)))) ◁ (f61 ◁ n6.inv ▷ f3 ⊗≫ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f61 ◁ f54 ◁ c3.hom ⊗≫ l4.hom) ≫ (f27 ◁ f29 ◁ f31 ◁ b1.hom) ▷ (f38)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [← whisker_exchange (f27 ◁ f29 ◁ f31 ◁ b1.hom) ((f61 ◁ n6.inv ▷ f3 ⊗≫ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f61 ◁ f54 ◁ c3.hom ⊗≫ l4.hom))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ l4.hom ⊗≫
        (f27 ◁ f29 ◁ f31 ◁ b1.hom ▷ f38 ≫ f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f39 ◁ f40 ◁ l4.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f40 ▷ f38 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f40 ▷ f38 ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [show f27 ◁ f29 ◁ f31 ◁ b1.hom ▷ f38 ≫ f27 ◁ f29 ◁ f31 ◁ b1.inv ▷ f38 = 𝟙 _ from by simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]]; bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        ((f27 ≫ (f29 ≫ (f31 ≫ f39))) ◁ (f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫ f40 ◁ l4.hom) ≫ (f27 ◁ f29 ◁ f31 ◁ u3.inv ⊗≫ f27 ◁ f29 ◁ n3.inv) ▷ (f40 ≫ f38)) ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        g5.inv ▷ f5 ▷ f7 ▷ f3 ⊗≫
        f9 ◁ g6.hom ▷ f7 ▷ f3 ⊗≫
        g7.hom ▷ f7 ▷ f3 ⊗≫
        mp1 ▷ f7 ▷ f3 ⊗≫
        g8.inv ▷ f7 ▷ f3 ⊗≫
        e1.hom ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ▷ f7 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ f32 ◁ f15 ◁ g9.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        ((f27 ◁ f29 ◁ f31 ◁ u3.inv ⊗≫ f27 ◁ f29 ◁ n3.inv) ▷ (f59 ≫ (((f47 ≫ f16) ≫ f17) ≫ f3)) ≫ (f27 ≫ (f29 ≫ (f42 ≫ f43))) ◁ (f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫ f40 ◁ l4.hom)) ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange ((f27 ◁ f29 ◁ f31 ◁ u3.inv ⊗≫ f27 ◁ f29 ◁ n3.inv)) ((f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫ f40 ◁ l4.hom))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        ((g5.inv ▷ f5 ⊗≫ f9 ◁ g6.hom ⊗≫ g7.hom ⊗≫ mp1 ⊗≫ g8.inv ⊗≫ e1.hom ▷ f14 ▷ f15 ⊗≫ f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ⊗≫ f27 ◁ f29 ◁ p2.hom ▷ f15) ▷ (f7 ≫ f3) ≫ (f27 ≫ (f29 ≫ ((f31 ≫ f32) ≫ f15))) ◁ (g9.inv ▷ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f59 ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f59 ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        ((f1 ≫ f5) ◁ (g9.inv ▷ f3) ≫ (g5.inv ▷ f5 ⊗≫ f9 ◁ g6.hom ⊗≫ g7.hom ⊗≫ mp1 ⊗≫ g8.inv ⊗≫ e1.hom ▷ f14 ▷ f15 ⊗≫ f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ⊗≫ f27 ◁ f29 ◁ p2.hom ▷ f15) ▷ ((f16 ≫ f17) ≫ f3)) ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f59 ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f59 ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [← whisker_exchange ((g5.inv ▷ f5 ⊗≫ f9 ◁ g6.hom ⊗≫ g7.hom ⊗≫ mp1 ⊗≫ g8.inv ⊗≫ e1.hom ▷ f14 ▷ f15 ⊗≫ f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ⊗≫ f27 ◁ f29 ◁ p2.hom ▷ f15)) (g9.inv ▷ f3)]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        (𝟙 (f1 ≫ f5) ⊗≫
        g5.inv ▷ f5 ⊗≫
        f9 ◁ g6.hom ⊗≫
        g7.hom ⊗≫
        mp1 ⊗≫
        g8.inv ⊗≫
        e1.hom ▷ f14 ▷ f15 ⊗≫
        f27 ◁ e2.hom ▷ f28 ▷ f14 ▷ f15 ⊗≫
        f27 ◁ f29 ◁ p2.hom ▷ f15 ⊗≫
        f27 ◁ f29 ◁ f31 ◁ π2.hom ⊗≫
        f27 ◁ f29 ◁ f31 ◁ u3.inv ▷ f59 ▷ f47 ⊗≫
        f27 ◁ f29 ◁ n3.inv ▷ f59 ▷ f47 ⊗≫
        𝟙 ((f27 ≫ f29 ≫ f42) ≫ f43 ≫ f59 ≫ f47)) ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory

/-- **Right side**: `n7`/`u7` pass `n6 u6 c3`; `nestAssocInv` (`v1`) and `p3` pass the `F_R`/`L_R` letters; the tensorator pair `g15`/`g16` around `v1` is re-created; `g3`/`g9` pass `e3 n4 u4`; `e3` passes `g1`/`g2` — the order of the right side of `sinkTop_core`. -/
theorem st_sinkTop_steps₄ {X1 X2 X3 X4 X5 X8 X10 X11 X14 X15 X16 X17 X18 X19 X20 : B} {f1 : X1 ⟶ X2} {f2 : X2 ⟶ X3} {f3 : X3 ⟶ X4} {f4 : X2 ⟶ X3} {f5 : X2 ⟶ X5} {f6 : X5 ⟶ X3} {f7 : X5 ⟶ X3} {f16 : X5 ⟶ X8} {f17 : X8 ⟶ X3} {f27 : X1 ⟶ X10} {f29 : X10 ⟶ X11} {f38 : X14 ⟶ X4} {f40 : X15 ⟶ X14} {f42 : X11 ⟶ X16} {f43 : X16 ⟶ X15} {f44 : X2 ⟶ X17} {f45 : X17 ⟶ X2} {f46 : X17 ⟶ X18} {f47 : X18 ⟶ X5} {f48 : X17 ⟶ X18} {f49 : X18 ⟶ X19} {f50 : X19 ⟶ X8} {f51 : X18 ⟶ X19} {f52 : X19 ⟶ X4} {f53 : X4 ⟶ X3} {f54 : X19 ⟶ X4} {f55 : X18 ⟶ X4} {f56 : X17 ⟶ X4} {f57 : X16 ⟶ X20} {f58 : X20 ⟶ X17} {f59 : X15 ⟶ X18} {f60 : X15 ⟶ X14} {f61 : X14 ⟶ X19} {g2 : (f5 ≫ f6) ≅ f4} {g9 : (f16 ≫ f17) ≅ f7} {e3 : 𝟙 X2 ≅ (f44 ≫ f45)} {n4 : (f46 ≫ f47) ≅ (f45 ≫ f5)} {u4 : f46 ≅ f48} {n5 : (f49 ≫ f50) ≅ (f47 ≫ f16)} {u5 : f49 ≅ f51} {n6 : (f52 ≫ f53) ≅ (f50 ≫ f17)} {u6 : f52 ≅ f54} {c3 : (f53 ≫ f3) ≅ 𝟙 X4} {g15 : (f51 ≫ f54) ≅ f55} {g16 : (f48 ≫ f55) ≅ f56} {v1 : (f1 ≫ f44) ≅ ((f27 ≫ f29 ≫ f42) ≫ (f57 ≫ f58))} {p3 : (f57 ≫ f58 ≫ f48) ≅ (f43 ≫ f59)} {n7 : (f60 ≫ f61) ≅ (f59 ≫ f51)} {u7 : f60 ≅ f40} {l4 : (f61 ≫ f54) ≅ f38} {mg1 : f2 ⟶ f4} {mg3 : f6 ⟶ f7} :
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        (𝟙 (f1 ≫ f5) ⊗≫
        f1 ◁ e3.hom ▷ f5 ⊗≫
        f1 ◁ f44 ◁ n4.inv ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ⊗≫
        v1.hom ▷ f48 ▷ f47 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f47 ⊗≫
        𝟙 ((f27 ≫ f29 ≫ f42) ≫ f43 ≫ f59 ≫ f47)) ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ n6.inv ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ f61 ◁ f54 ◁ c3.hom ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) =
    𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        ((f1 ◁ e3.hom) ▷ (f2 ≫ f3) ≫ (f1 ≫ (f44 ≫ f45)) ◁ (mg1 ▷ f3 ⊗≫ g2.inv ▷ f3)) ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f6 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f6 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f47 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f47 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        v1.hom ▷ f56 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ g16.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ f48 ◁ g15.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
  calc _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        v1.hom ▷ f48 ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        ((f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ⊗≫ f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61) ▷ ((f50 ≫ f17) ≫ f3) ≫ (f27 ≫ (f29 ≫ (f42 ≫ (f43 ≫ (f40 ≫ f61))))) ◁ (n6.inv ▷ f3 ⊗≫ u6.hom ▷ f53 ▷ f3 ⊗≫ f54 ◁ c3.hom)) ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        v1.hom ▷ f48 ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f59 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        ((f27 ≫ (f29 ≫ (f42 ≫ (f43 ≫ (f59 ≫ f51))))) ◁ (n6.inv ▷ f3 ⊗≫ u6.hom ▷ f53 ▷ f3 ⊗≫ f54 ◁ c3.hom) ≫ (f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ⊗≫ f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61) ▷ (f54 ≫ 𝟙 X4)) ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [← whisker_exchange ((f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ⊗≫ f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61)) ((n6.inv ▷ f3 ⊗≫ u6.hom ▷ f53 ▷ f3 ⊗≫ f54 ◁ c3.hom))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        ((v1.hom ▷ f48 ⊗≫ f27 ◁ f29 ◁ f42 ◁ p3.hom) ▷ (((f47 ≫ f16) ≫ f17) ≫ f3) ≫ (f27 ≫ (f29 ≫ (f42 ≫ (f43 ≫ f59)))) ◁ (n5.inv ▷ f17 ▷ f3 ⊗≫ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫ f51 ◁ n6.inv ▷ f3 ⊗≫ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f51 ◁ f54 ◁ c3.hom)) ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        (((f1 ≫ f44) ≫ f48) ◁ (n5.inv ▷ f17 ▷ f3 ⊗≫ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫ f51 ◁ n6.inv ▷ f3 ⊗≫ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f51 ◁ f54 ◁ c3.hom) ≫ (v1.hom ▷ f48 ⊗≫ f27 ◁ f29 ◁ f42 ◁ p3.hom) ▷ (f51 ≫ (f54 ≫ 𝟙 X4))) ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [← whisker_exchange ((v1.hom ▷ f48 ⊗≫ f27 ◁ f29 ◁ f42 ◁ p3.hom)) ((n5.inv ▷ f17 ▷ f3 ⊗≫ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫ f51 ◁ n6.inv ▷ f3 ⊗≫ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫ f51 ◁ f54 ◁ c3.hom))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        (f1 ◁ f44 ◁ f48 ◁ g15.hom ≫ f1 ◁ f44 ◁ f48 ◁ g15.inv) ⊗≫
        v1.hom ▷ f48 ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [show f1 ◁ f44 ◁ f48 ◁ g15.hom ≫ f1 ◁ f44 ◁ f48 ◁ g15.inv = 𝟙 _ from by simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]]; bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        (f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫ (f1 ◁ f44 ◁ g16.hom ≫ f1 ◁ f44 ◁ g16.inv) ⊗≫ f1 ◁ f44 ◁ f48 ◁ g15.inv) ⊗≫
        v1.hom ▷ f48 ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [show f1 ◁ f44 ◁ g16.hom ≫ f1 ◁ f44 ◁ g16.inv = 𝟙 _ from by simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]]; bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        ((f1 ≫ f44) ◁ (g16.inv ⊗≫ f48 ◁ g15.inv) ≫ (v1.hom) ▷ (f48 ≫ (f51 ≫ f54))) ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        f1 ◁ f5 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f5 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ e3.hom ▷ f5 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f16 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        ((v1.hom) ▷ (f56) ≫ ((f27 ≫ f29 ≫ f42) ≫ (f57 ≫ f58)) ◁ (g16.inv ⊗≫ f48 ◁ g15.inv)) ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange (v1.hom) ((g16.inv ⊗≫ f48 ◁ g15.inv))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        ((f1 ≫ (𝟙 X2 ≫ f5)) ◁ (mg3 ▷ f3 ⊗≫ g9.inv ▷ f3) ≫ (f1 ◁ e3.hom ▷ f5 ⊗≫ f1 ◁ f44 ◁ n4.inv ⊗≫ f1 ◁ f44 ◁ u4.hom ▷ f47) ▷ ((f16 ≫ f17) ≫ f3)) ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        v1.hom ▷ f56 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ g16.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ f48 ◁ g15.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        f1 ◁ mg1 ▷ f3 ⊗≫
        f1 ◁ g2.inv ▷ f3 ⊗≫
        ((f1 ◁ e3.hom ▷ f5 ⊗≫ f1 ◁ f44 ◁ n4.inv ⊗≫ f1 ◁ f44 ◁ u4.hom ▷ f47) ▷ (f6 ≫ f3) ≫ (f1 ≫ (f44 ≫ (f48 ≫ f47))) ◁ (mg3 ▷ f3 ⊗≫ g9.inv ▷ f3)) ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        v1.hom ▷ f56 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ g16.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ f48 ◁ g15.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange ((f1 ◁ e3.hom ▷ f5 ⊗≫ f1 ◁ f44 ◁ n4.inv ⊗≫ f1 ◁ f44 ◁ u4.hom ▷ f47)) ((mg3 ▷ f3 ⊗≫ g9.inv ▷ f3))]
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        ((f1 ≫ 𝟙 X2) ◁ (mg1 ▷ f3 ⊗≫ g2.inv ▷ f3) ≫ (f1 ◁ e3.hom) ▷ ((f5 ≫ f6) ≫ f3)) ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f6 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f6 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f47 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f47 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        v1.hom ▷ f56 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ g16.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ f48 ◁ g15.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        bicategory
    _ = 𝟙 (((f1 ≫ f2) ≫ f3)) ⊗≫
        ((f1 ◁ e3.hom) ▷ (f2 ≫ f3) ≫ (f1 ≫ (f44 ≫ f45)) ◁ (mg1 ▷ f3 ⊗≫ g2.inv ▷ f3)) ⊗≫
        f1 ◁ f44 ◁ n4.inv ▷ f6 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ u4.hom ▷ f47 ▷ f6 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f47 ◁ mg3 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f47 ◁ g9.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ n5.inv ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ u5.hom ▷ f50 ▷ f17 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ n6.inv ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ u6.hom ▷ f53 ▷ f3 ⊗≫
        f1 ◁ f44 ◁ f48 ◁ f51 ◁ f54 ◁ c3.hom ⊗≫
        f1 ◁ f44 ◁ f48 ◁ g15.hom ⊗≫
        f1 ◁ f44 ◁ g16.hom ⊗≫
        v1.hom ▷ f56 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ g16.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f57 ◁ f58 ◁ f48 ◁ g15.inv ⊗≫
        f27 ◁ f29 ◁ f42 ◁ p3.hom ▷ f51 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ n7.inv ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ u7.hom ▷ f61 ▷ f54 ⊗≫
        f27 ◁ f29 ◁ f42 ◁ f43 ◁ f40 ◁ l4.hom ⊗≫
        𝟙 (((f27 ≫ f29 ≫ f42) ≫ (f43 ≫ f40 ≫ f38))) := by
        rw [whisker_exchange (f1 ◁ e3.hom) ((mg1 ▷ f3 ⊗≫ g2.inv ▷ f3))]

end MonoidalBicategory

end Cattrace
