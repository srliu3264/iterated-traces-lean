import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideB

/-! # `XiLAssemblyTailOpen`: the two tail openings agree — the slot's `Ξ^Z` commutes with the opening of the fused tail `ZPC2` (F6.1)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:59Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyTailOpen`); one `sorry` (`xla_tailOpen_sq`); helper `xla_slotXiOpen`.
Profile: EV (`whisker_exchange`) — the openings act on the tail factor, the slot's cell on the braid factors.

## What it says
Both openings open the fused tail `ZPC2 = Z₁ ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual` of the slot's normal forms into the events `E*_8, C*_7, P, C*_2` by the
same cell `whiskerRightIso (upperTriangleOpen d d.dual) _ ≪≫ α_ _ _ _` (A: `g1eATailOpen35` under 13 left whiskerings — `Cc C1 Eb C5 M N β1 β2 β4 β3
E6 Ca Ed`; B: `g1eBOp39A ≪≫ g1eBOp39B` under 19 — `Cc C1 Eb C5 M N G1 G2a G2b s2 … s8 E6 Ca Ed`, `g1eBOp39A = (g1eBFuse39).symm` with `g1eBFuse39 =
whiskerLeftIso^19 (Iso.refl _)`). `xla_slotXiOpen` is `gamma1SlotXi`'s body re-typed at the opened words (`g1eAOpen35 ≅ g1eBOpen39`: the same
`rebr ≪≫ slotBraidCompat ≪≫ rebr` under the same six whiskerings and regroupings, the tail now `E6 Ca Ed E8 C7 P C2`). The square: opening the tail
after the slot's cell is the slot's cell after opening the tail.

## Route
`ext`; unfold `gamma1SlotXi`, `xla_slotXiOpen`, `g1eATailOpen35`, `g1eBOp39A`, `g1eBOp39B`, `g1eBFuse39` (`Iso.refl`, `Iso.symm`, `whiskerLeftIso_hom`,
`whiskerRightIso_hom`, `Iso.trans_hom`); the two cells live in the SAME six-fold `whiskerLeft` context (`Cc C1 Eb C5 M N`), where the slot's cell is
`(α-regroup) ≫ (ξ ▷ rest) ≫ (α-regroup)⁻¹` and the opening is `rest' ◁ (… upperTriangleOpen …)` on the tail — `whisker_exchange` (Mathlib
`Bicategory.whisker_exchange`) after the associators are moved past (`associator_naturality_*`), `bicategory`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- `whisker_exchange` with a continuation: `ξ ▷ h ≫ W' ◁ θ ≫ k = W ◁ θ ≫ ξ ▷ i ≫ k`. -/
theorem xla_tailOpen_exchange {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) {m : a ⟶ c} (k : g ≫ i ⟶ m) :
    η ▷ h ≫ g ◁ θ ≫ k = f ◁ θ ≫ η ▷ i ≫ k := by
  rw [← Category.assoc, ← whisker_exchange, Category.assoc]

/-- The A regroup is natural in the tail: `b1 ◁ b2 ◁ b4 ◁ b3 ◁ θ` past the three inverse associators. -/
theorem xla_tailOpen_natA {x0 x1 x2 x3 x4 y : B} (b1 : x0 ⟶ x1) (b2 : x1 ⟶ x2) (b4 : x2 ⟶ x3) (b3 : x3 ⟶ x4) {t t' : x4 ⟶ y} (θ : t ⟶ t')
    {m : x0 ⟶ y} (k : (b1 ≫ b2 ≫ b4 ≫ b3) ≫ t' ⟶ m) :
    b1 ◁ b2 ◁ b4 ◁ b3 ◁ θ ≫ b1 ◁ (b2 ◁ (α_ b4 b3 t').inv ≫ (α_ b2 (b4 ≫ b3) t').inv) ≫ (α_ b1 (b2 ≫ b4 ≫ b3) t').inv ≫ k =
      b1 ◁ (b2 ◁ (α_ b4 b3 t).inv ≫ (α_ b2 (b4 ≫ b3) t).inv) ≫ (α_ b1 (b2 ≫ b4 ≫ b3) t).inv ≫ (b1 ≫ b2 ≫ b4 ≫ b3) ◁ θ ≫ k := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  bicategory

/-- The B regroup (nine associators) is natural in the tail. -/
theorem xla_tailOpen_natB {x0 z1 z2 z3 z4 z5 z6 z7 z8 z9 x4 y : B}
    (g1 : x0 ⟶ z1) (g2 : z1 ⟶ z2) (g3 : z2 ⟶ z3) (g4 : z3 ⟶ z4) (g5 : z4 ⟶ z5) (g6 : z5 ⟶ z6) (g7 : z6 ⟶ z7) (g8 : z7 ⟶ z8) (g9 : z8 ⟶ z9) (g10 : z9 ⟶ x4)
    {t t' : x4 ⟶ y} (θ : t ⟶ t') :
    (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).hom ≫
      g1 ◁ ((α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).hom ≫
        g2 ◁ ((α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).hom ≫
          g3 ◁ ((α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).hom ≫
            g4 ◁ ((α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).hom ≫
              g5 ◁ ((α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10) t).hom ≫
                g6 ◁ ((α_ g7 (g8 ≫ g9 ≫ g10) t).hom ≫
                  g7 ◁ ((α_ g8 (g9 ≫ g10) t).hom ≫ g8 ◁ (α_ g9 g10 t).hom))))))) ≫
      g1 ◁ g2 ◁ g3 ◁ g4 ◁ g5 ◁ g6 ◁ g7 ◁ g8 ◁ g9 ◁ g10 ◁ θ =
    (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) ◁ θ ≫
    (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t').hom ≫
      g1 ◁ ((α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t').hom ≫
        g2 ◁ ((α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t').hom ≫
          g3 ◁ ((α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t').hom ≫
            g4 ◁ ((α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t').hom ≫
              g5 ◁ ((α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10) t').hom ≫
                g6 ◁ ((α_ g7 (g8 ≫ g9 ≫ g10) t').hom ≫
                  g7 ◁ ((α_ g8 (g9 ≫ g10) t').hom ≫ g8 ◁ (α_ g9 g10 t').hom))))))) := by
  bicategory

/-- `whiskerLeftIso` of a trans. -/
theorem xla_tailOpen_wl_trans {a b c : B} (f : a ⟶ b) {g h i : b ⟶ c} (η : g ≅ h) (θ : h ≅ i) :
    whiskerLeftIso f η ≪≫ whiskerLeftIso f θ = whiskerLeftIso f (η ≪≫ θ) := by
  ext; simp [whiskerLeft_comp]

/-- `whiskerLeftIso` of `Iso.refl`. -/
theorem xla_tailOpen_wl_refl {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : whiskerLeftIso f (Iso.refl g) = Iso.refl (f ≫ g) := by
  ext; simp

set_option maxHeartbeats 4000000 in
/-- The generic square: the slot's cell (the regroups, `ξ` on the braid factors, the regroups back) under six whiskerings, then the opening
of the tail under 19; equals the opening under 13, then the slot's cell at the opened tail. -/
theorem xla_tailOpen_gen {o0 o1 o2 o3 o4 o5 x0 x1 x2 x3 x4 z1 z2 z3 z4 z5 z6 z7 z8 z9 y1 y2 y3 y3' y4 y5 y6 : B}
    {c1 : o0 ⟶ o1} {c2 : o1 ⟶ o2} {c3 : o2 ⟶ o3} {c4 : o3 ⟶ o4} {c5 : o4 ⟶ o5} {c6 : o5 ⟶ x0}
    {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b4 : x2 ⟶ x3} {b3 : x3 ⟶ x4}
    {g1 : x0 ⟶ z1} {g2 : z1 ⟶ z2} {g3 : z2 ⟶ z3} {g4 : z3 ⟶ z4} {g5 : z4 ⟶ z5} {g6 : z5 ⟶ z6} {g7 : z6 ⟶ z7} {g8 : z7 ⟶ z8} {g9 : z8 ⟶ z9} {g10 : z9 ⟶ x4}
    {e6 : x4 ⟶ y1} {ca : y1 ⟶ y2} {ed : y2 ⟶ y3} {z : y3 ⟶ y4} {z' : y3 ⟶ y3'} {z'' : y3' ⟶ y4} {p : y4 ⟶ y5} {c2' : y5 ⟶ y6}
    {ξ : b1 ≫ b2 ≫ b4 ≫ b3 ≅ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10} {u : z ≅ z' ≫ z''} :
    whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso b1 (whiskerLeftIso b2 ((α_ b4 b3 (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ b2 (b4 ≫ b3) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ b1 (b2 ≫ b4 ≫ b3) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm ≪≫ whiskerRightIso ξ (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2') ≪≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 ((α_ g9 g10 (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g8 (g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g7 (g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm) ≪≫ (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z ≫ p ≫ c2')).symm).symm)))))) ≪≫ (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 (whiskerLeftIso g10 (whiskerLeftIso e6 (whiskerLeftIso ca (whiskerLeftIso ed (Iso.refl _)))))))))))))))))))).symm ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 (whiskerLeftIso g10 (whiskerLeftIso e6 (whiskerLeftIso ca (whiskerLeftIso ed (whiskerRightIso u (p ≫ c2') ≪≫ α_ z' z'' (p ≫ c2')))))))))))))))))))) =
    whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b4 (whiskerLeftIso b3 (whiskerLeftIso e6 (whiskerLeftIso ca (whiskerLeftIso ed (whiskerRightIso u (p ≫ c2') ≪≫ α_ z' z'' (p ≫ c2')))))))))))))) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso b1 (whiskerLeftIso b2 ((α_ b4 b3 (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ b2 (b4 ≫ b3) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ b1 (b2 ≫ b4 ≫ b3) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm ≪≫ whiskerRightIso ξ (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2') ≪≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 ((α_ g9 g10 (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g8 (g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g7 (g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm) ≪≫ (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) (e6 ≫ ca ≫ ed ≫ z' ≫ z'' ≫ p ≫ c2')).symm).symm)))))) := by
  simp only [xla_tailOpen_wl_refl, Iso.refl_symm, Iso.refl_trans, xla_tailOpen_wl_trans]
  congr 6
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Category.assoc]
  rw [xla_tailOpen_natB, xla_tailOpen_exchange, xla_tailOpen_natA]

end Generic

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot's `Ξ^Z` at the OPENED words (`gamma1SlotXi`'s body at the type `g1eAOpen35 ≅ g1eBOpen39`). -/
def xla_slotXiOpen (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eAOpen35 d M N P ≅ g1eBOpen39 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (gamma1SlotPiJ_eq d ≪≫ slotBraidCompat d ≪≫ (gamma1SlotPiPrime_eq d).symm) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))

set_option maxHeartbeats 4000000 in
/-- **The two tail openings agree (F6.1)**: `Ξ^Z` then the B opening is the A opening then `Ξ^Z` at the opened words. -/
theorem xla_tailOpen_sq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ g1eBOp39A d M N P ≪≫ g1eBOp39B d M N P =
      g1eATailOpen35 d M N P ≪≫ xla_slotXiOpen d M N P := by
  exact xla_tailOpen_gen

end

end TwoDualizableData

end Cattrace
