import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160

/-!
# rcL_sideB_leaf: the bridge of `rcLbrBpentInv1` (G3's LEFT_HOLDER; plan (b′) 2026-10-31; G3_rcL_sideB_hex_bridges.md f18cd7a6, BRIDGE_SPECS_rcL_sideB_leaf.md d1c3f24b)

The SIGMA step `rcLbrBpentInv1` swaps `C5` and `C2` at position 12 of the word; its two κ-ends differ as 1-cells (class ACROSS): an END junction artifact: the step (the pentagon stage's first move read backwards) puts `C5` back after `C2`; κ(w′) first undoes that (`C5` inserted above the pair of `C2`, past `C2`) and then stops after three of κ(w)'s eight `C5` moves.
κ(w) = `kR165` (8 steps, end word `kR165Word8`), κ(w′) = `kR166` (4 steps, end word `kR166Word4`). The two runs never pass through a common
word (the start word `kR165Word0` is `kR166Word0` with the pair swapped; the κ convention respells every later word), so the connecting run of kit
cells goes through the start junction itself: κ(w)'s 8 steps read backwards, the step's own Σ-cell (`C2` back past `C5` (the forward cell `rcLbrBpentStep1` read backwards)), κ(w′)'s 4 steps forwards.
Every factor is a landed kit cell (the κ-runs' step cells by name and the step's cell); no 1-cell equation is needed.

The hex square `hex_rcLbrBpentInv1` is then the cancellation of κ(w) against its inverse inside the bridge (G4's ruling of 2026-10-31 15:5xZ: the trivial
hexes of the junction bridges are hand-proved; `@[reassoc]`, the Fold rewrites with `hex_<step>_assoc`); the engine run spec `rcLbrBpentInv1.py` is delivered with it.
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

/-- **Bridge of `rcLbrBpentInv1`**: κ(w)'s end word ≅ κ(w′)'s end word as the connecting run of kit cells through the start junction:
`kR165Step8 … kR165Step1` read backwards (κ(w) undone), the step's own Σ-cell `(rcLbrBpentStep1 d M N P).symm` (`C2` back past `C5` (the forward cell `rcLbrBpentStep1` read backwards), the swap of
`C5`, `C2` at position 12), then `kR166Step1 … kR166Step4` (κ(w′)). -/
noncomputable def Bridge_rcLbrBpentInv1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR165Word8 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR166Word4 d M N P :=
  (RcLSideBLeaf.kR165Step8 d M N P).symm ≪≫ (RcLSideBLeaf.kR165Step7 d M N P).symm ≪≫ (RcLSideBLeaf.kR165Step6 d M N P).symm ≪≫
    (RcLSideBLeaf.kR165Step5 d M N P).symm ≪≫ (RcLSideBLeaf.kR165Step4 d M N P).symm ≪≫ (RcLSideBLeaf.kR165Step3 d M N P).symm ≪≫
    (RcLSideBLeaf.kR165Step2 d M N P).symm ≪≫ (RcLSideBLeaf.kR165Step1 d M N P).symm ≪≫ (rcLbrBpentStep1 d M N P).symm ≪≫
    RcLSideBLeaf.kR166Step1 d M N P ≪≫ RcLSideBLeaf.kR166Step2 d M N P ≪≫ RcLSideBLeaf.kR166Step3 d M N P ≪≫ RcLSideBLeaf.kR166Step4 d M N P

/-- **The hex square of `rcLbrBpentInv1`**: the step followed by κ(w′) equals κ(w) followed by the bridge — κ(w)'s steps cancel against their inverses at
the head of the bridge (`Iso.hom_inv_id_assoc`), leaving the step's cell followed by κ(w′) on both sides. -/
@[reassoc]
theorem hex_rcLbrBpentInv1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrBpentStep1 d M N P).inv ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR166C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR165C d M N P).hom ≫ (Bridge_rcLbrBpentInv1 d M N P).hom := by
  simp only [kR165C, kR166C, Bridge_rcLbrBpentInv1, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
