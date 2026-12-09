import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160

/-!
# rcL_sideB_leaf: the bridge of `rcLpentLnBOpInv2` (G3's LEFT_HOLDER; plan (b′) 2026-10-31; G3_rcL_sideB_hex_bridges.md f18cd7a6, BRIDGE_SPECS_rcL_sideB_leaf.md d1c3f24b)

The SIGMA step `rcLpentLnBOpInv2` swaps `E8` and `Ex` at position 3 of the word; its two κ-ends differ as 1-cells (class ACROSS): an END junction artifact: the step (pentLnB's second move read backwards) puts `E8` back after `Ex`; κ(w′) first undoes that (`E8` inserted above the pair of `Ex`, past `Ex`) and the two runs then differ in their last moves (`Ex` past `C5`, `P` in κ(w) only).
κ(w) = `kR178` (15 steps, end word `kR178Word15`), κ(w′) = `kR179` (12 steps, end word `kR179Word12`). The two runs never pass through a common
word (the start word `kR178Word0` is `kR179Word0` with the pair swapped; the κ convention respells every later word), so the connecting run of kit
cells goes through the start junction itself: κ(w)'s 15 steps read backwards, the step's own Σ-cell (`Ex` back past `E8` (the forward cell `rcLpentLnBOpStep2` read backwards)), κ(w′)'s 12 steps forwards.
Every factor is a landed kit cell (the κ-runs' step cells by name and the step's cell); no 1-cell equation is needed.

The hex square `hex_rcLpentLnBOpInv2` is then the cancellation of κ(w) against its inverse inside the bridge (G4's ruling of 2026-10-31 15:5xZ: the trivial
hexes of the junction bridges are hand-proved; `@[reassoc]`, the Fold rewrites with `hex_<step>_assoc`); the engine run spec `rcLpentLnBOpInv2.py` is delivered with it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcLpentLnBOpInv2`**: κ(w)'s end word ≅ κ(w′)'s end word as the connecting run of kit cells through the start junction:
`kR178Step15 … kR178Step1` read backwards (κ(w) undone), the step's own Σ-cell `(rcLpentLnBOpStep2 d M N P).symm` (`Ex` back past `E8` (the forward cell `rcLpentLnBOpStep2` read backwards), the swap of
`E8`, `Ex` at position 3), then `kR179Step1 … kR179Step12` (κ(w′)). -/
noncomputable def Bridge_rcLpentLnBOpInv2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR178Word15 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR179Word12 d M N P :=
  (RcLSideBLeaf.kR178Step15 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step14 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step13 d M N P).symm ≪≫
    (RcLSideBLeaf.kR178Step12 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step11 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step10 d M N P).symm ≪≫
    (RcLSideBLeaf.kR178Step9 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step8 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step7 d M N P).symm ≪≫
    (RcLSideBLeaf.kR178Step6 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step5 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step4 d M N P).symm ≪≫
    (RcLSideBLeaf.kR178Step3 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step2 d M N P).symm ≪≫ (RcLSideBLeaf.kR178Step1 d M N P).symm ≪≫
    (rcLpentLnBOpStep2 d M N P).symm ≪≫ RcLSideBLeaf.kR179Step1 d M N P ≪≫ RcLSideBLeaf.kR179Step2 d M N P ≪≫ RcLSideBLeaf.kR179Step3 d M N P ≪≫
    RcLSideBLeaf.kR179Step4 d M N P ≪≫ RcLSideBLeaf.kR179Step5 d M N P ≪≫ RcLSideBLeaf.kR179Step6 d M N P ≪≫ RcLSideBLeaf.kR179Step7 d M N P ≪≫
    RcLSideBLeaf.kR179Step8 d M N P ≪≫ RcLSideBLeaf.kR179Step9 d M N P ≪≫ RcLSideBLeaf.kR179Step10 d M N P ≪≫ RcLSideBLeaf.kR179Step11 d M N P ≪≫
    RcLSideBLeaf.kR179Step12 d M N P

/-- **The hex square of `rcLpentLnBOpInv2`**: the step followed by κ(w′) equals κ(w) followed by the bridge — κ(w)'s steps cancel against their inverses at
the head of the bridge (`Iso.hom_inv_id_assoc`), leaving the step's cell followed by κ(w′) on both sides. -/
@[reassoc]
theorem hex_rcLpentLnBOpInv2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLpentLnBOpStep2 d M N P).inv ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR179C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR178C d M N P).hom ≫ (Bridge_rcLpentLnBOpInv2 d M N P).hom := by
  simp only [kR178C, kR179C, Bridge_rcLpentLnBOpInv2, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
