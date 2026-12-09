import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160

/-!
# rcL_sideB_leaf: the bridge of `rcLg1sBOpStep1` (G3's LEFT_HOLDER; plan (b′) 2026-10-31; G3_rcL_sideB_hex_bridges.md f18cd7a6, BRIDGE_SPECS_rcL_sideB_leaf.md d1c3f24b)

The SIGMA step `rcLg1sBOpStep1` swaps `M` and `Eb` at position 8 of the word; its two κ-ends differ as 1-cells (class ACROSS): the START junction artifact: κ(w) sorts with `Eb` still after `M` (its step 4 is this very swap), κ(w′) with `Eb` before `M`; the two runs then sort the same word under the two κ conventions and end on different words.
κ(w) = `kL0` (25 steps, end word `kL0Word25`), κ(w′) = `kR1` (48 steps, end word `kR1Word48`). The two runs never pass through a common
word (the start word `kL0Word0` is `kR1Word0` with the pair swapped; the κ convention respells every later word), so the connecting run of kit
cells goes through the start junction itself: κ(w)'s 25 steps read backwards, the step's own Σ-cell (`Eb` past `M`), κ(w′)'s 48 steps forwards.
Every factor is a landed kit cell (the κ-runs' step cells by name and the step's cell); no 1-cell equation is needed.

The hex square `hex_rcLg1sBOpStep1` is then the cancellation of κ(w) against its inverse inside the bridge (G4's ruling of 2026-10-31 15:5xZ: the trivial
hexes of the junction bridges are hand-proved; `@[reassoc]`, the Fold rewrites with `hex_<step>_assoc`); the engine run spec `rcLg1sBOpStep1.py` is delivered with it.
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

/-- **Bridge of `rcLg1sBOpStep1`**: κ(w)'s end word ≅ κ(w′)'s end word as the connecting run of kit cells through the start junction:
`kL0Step25 … kL0Step1` read backwards (κ(w) undone), the step's own Σ-cell `rcLg1sBOpStep1 d M N P` (`Eb` past `M`, the swap of
`M`, `Eb` at position 8), then `kR1Step1 … kR1Step48` (κ(w′)). -/
noncomputable def Bridge_rcLg1sBOpStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL0Word25 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR1Word48 d M N P :=
  (RcLSideBLeaf.kL0Step25 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step24 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step23 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step22 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step21 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step20 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step19 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step18 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step17 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step16 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step15 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step14 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step13 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step12 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step11 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step10 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step9 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step8 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step7 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step6 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step5 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step4 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step3 d M N P).symm ≪≫ (RcLSideBLeaf.kL0Step2 d M N P).symm ≪≫
    (RcLSideBLeaf.kL0Step1 d M N P).symm ≪≫ rcLg1sBOpStep1 d M N P ≪≫ RcLSideBLeaf.kR1Step1 d M N P ≪≫ RcLSideBLeaf.kR1Step2 d M N P ≪≫
    RcLSideBLeaf.kR1Step3 d M N P ≪≫ RcLSideBLeaf.kR1Step4 d M N P ≪≫ RcLSideBLeaf.kR1Step5 d M N P ≪≫ RcLSideBLeaf.kR1Step6 d M N P ≪≫
    RcLSideBLeaf.kR1Step7 d M N P ≪≫ RcLSideBLeaf.kR1Step8 d M N P ≪≫ RcLSideBLeaf.kR1Step9 d M N P ≪≫ RcLSideBLeaf.kR1Step10 d M N P ≪≫
    RcLSideBLeaf.kR1Step11 d M N P ≪≫ RcLSideBLeaf.kR1Step12 d M N P ≪≫ RcLSideBLeaf.kR1Step13 d M N P ≪≫ RcLSideBLeaf.kR1Step14 d M N P ≪≫
    RcLSideBLeaf.kR1Step15 d M N P ≪≫ RcLSideBLeaf.kR1Step16 d M N P ≪≫ RcLSideBLeaf.kR1Step17 d M N P ≪≫ RcLSideBLeaf.kR1Step18 d M N P ≪≫
    RcLSideBLeaf.kR1Step19 d M N P ≪≫ RcLSideBLeaf.kR1Step20 d M N P ≪≫ RcLSideBLeaf.kR1Step21 d M N P ≪≫ RcLSideBLeaf.kR1Step22 d M N P ≪≫
    RcLSideBLeaf.kR1Step23 d M N P ≪≫ RcLSideBLeaf.kR1Step24 d M N P ≪≫ RcLSideBLeaf.kR1Step25 d M N P ≪≫ RcLSideBLeaf.kR1Step26 d M N P ≪≫
    RcLSideBLeaf.kR1Step27 d M N P ≪≫ RcLSideBLeaf.kR1Step28 d M N P ≪≫ RcLSideBLeaf.kR1Step29 d M N P ≪≫ RcLSideBLeaf.kR1Step30 d M N P ≪≫
    RcLSideBLeaf.kR1Step31 d M N P ≪≫ RcLSideBLeaf.kR1Step32 d M N P ≪≫ RcLSideBLeaf.kR1Step33 d M N P ≪≫ RcLSideBLeaf.kR1Step34 d M N P ≪≫
    RcLSideBLeaf.kR1Step35 d M N P ≪≫ RcLSideBLeaf.kR1Step36 d M N P ≪≫ RcLSideBLeaf.kR1Step37 d M N P ≪≫ RcLSideBLeaf.kR1Step38 d M N P ≪≫
    RcLSideBLeaf.kR1Step39 d M N P ≪≫ RcLSideBLeaf.kR1Step40 d M N P ≪≫ RcLSideBLeaf.kR1Step41 d M N P ≪≫ RcLSideBLeaf.kR1Step42 d M N P ≪≫
    RcLSideBLeaf.kR1Step43 d M N P ≪≫ RcLSideBLeaf.kR1Step44 d M N P ≪≫ RcLSideBLeaf.kR1Step45 d M N P ≪≫ RcLSideBLeaf.kR1Step46 d M N P ≪≫
    RcLSideBLeaf.kR1Step47 d M N P ≪≫ RcLSideBLeaf.kR1Step48 d M N P

/-- **The hex square of `rcLg1sBOpStep1`**: the step followed by κ(w′) equals κ(w) followed by the bridge — κ(w)'s steps cancel against their inverses at
the head of the bridge (`Iso.hom_inv_id_assoc`), leaving the step's cell followed by κ(w′) on both sides. -/
@[reassoc]
theorem hex_rcLg1sBOpStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLg1sBOpStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR1C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kL0C d M N P).hom ≫ (Bridge_rcLg1sBOpStep1 d M N P).hom := by
  simp only [kL0C, kR1C, Bridge_rcLg1sBOpStep1, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
