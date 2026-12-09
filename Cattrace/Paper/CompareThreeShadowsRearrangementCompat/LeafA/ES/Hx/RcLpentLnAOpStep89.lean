import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P267

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep89` (G3 RESIDUES hand bridge, 2026-10-31; BRIDGE_SPECS_rcL_sideA_leaf.md f4c741d1 §rcLpentLnAOpStep89,
G3_rcL_sideA_hex_bridges.md 317a8b7e l. 143; LEAF_BRIDGE_RULES v2.2; engine-run spec `la_bridges/runspec/rcLpentLnAOpStep89.py`)

The CAST_OPEN step `rcLpentLnAOpStep89 : rcLpentLnAOpWord88 ≅ rcLpentLnAOpWord89` — the slot `ZC` re-opened into `C2 ≫ C5` (`slotSinkSrc`) — opens the slot `ZC = d.coevDual ≫ d.coev`
(`slotSinkSrc`). κ(w) = `kR134` (0 steps); κ(w′) = `kR135` (8 steps: kR135Step1 [Σ], kR135Step2 [cast], kR135Step3 [cast], kR135Step4 [cast], kR135Step5 [cast], kR135Step6 [cast], kR135Step7 [Σ], kR135Step8 [Σ]). κ does not run on the fused word
(`kR134C` = `Iso.refl`), so the two κ-ends differ and there is no castEnd. **The Bridge is the connecting run of kit cells** from κ(w)'s end word to κ(w′)'s end
word: the step's own cast `rcLpentLnAOpStep89`, then κ(w′) (kR135Step1 [Σ], kR135Step2 [cast], kR135Step3 [cast], kR135Step4 [cast], kR135Step5 [cast], kR135Step6 [cast], kR135Step7 [Σ], kR135Step8 [Σ]) — every cell a K part's own step iso or the landed step itself. The K words `kR134Word0` / `kR135Word0` are the landed
words `rcLpentLnAOpWord88` / `rcLpentLnAOpWord89` text for text (no 1-cell equation, no aux). Σ-content: kR135Step1(C5,C2)@14, kR135Step7(Ex,C2)@20, kR135Step8(Ed,C2)@21.

HEX — in this module (G4's GO of 2026-10-31 16:xxZ): `hex_rcLpentLnAOpStep89` (`@[reassoc]`), statement as the brief, proved by the one-line cancellation of the κ cells against their inverses
(`Iso.hom_inv_id_assoc`, `Iso.refl_hom`/`Category.id_comp`/`Category.comp_id`): no Σ-content is compared.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcLpentLnAOpStep89`** (`kR134Word0 ≅ kR135Word8`): the step `rcLpentLnAOpStep89`, then κ(w′) (kR135Step1 ≫ kR135Step2 ≫ kR135Step3 ≫ kR135Step4 ≫ kR135Step5 ≫ kR135Step6 ≫ kR135Step7 ≫ kR135Step8). Every cell is a kit cell by name (the κ-run's own step isos, the landed opening cast); the words agree
text for text, so no `eqToIso` is needed. The hex square `hex_rcLpentLnAOpStep89` follows below (engine-run spec `rcLpentLnAOpStep89.py`). -/
noncomputable def Bridge_rcLpentLnAOpStep89 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR134Word0 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR135Word8 d M N P :=
  rcLpentLnAOpStep89 d M N P ≪≫
    RcLSideALeaf.kR135Step1 d M N P ≪≫
    RcLSideALeaf.kR135Step2 d M N P ≪≫
    RcLSideALeaf.kR135Step3 d M N P ≪≫
    RcLSideALeaf.kR135Step4 d M N P ≪≫
    RcLSideALeaf.kR135Step5 d M N P ≪≫
    RcLSideALeaf.kR135Step6 d M N P ≪≫
    RcLSideALeaf.kR135Step7 d M N P ≪≫
    RcLSideALeaf.kR135Step8 d M N P

/-- **The hex square of `rcLpentLnAOpStep89`** (statement as the brief): the step followed by κ(w′) equals κ(w) followed by the Bridge. PROOF: the Bridge is κ(w) read
backwards ≫ the step ≫ κ(w′), so after unfolding the composites the κ cells cancel pairwise (`Iso.hom_inv_id`); no Σ-content is compared. -/
@[reassoc] theorem hex_rcLpentLnAOpStep89 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep89 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR135C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR134C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep89 d M N P).hom := by
  simp only [Bridge_rcLpentLnAOpStep89, RcLSideALeaf.kR134C, RcLSideALeaf.kR135C, Iso.trans_hom, Iso.refl_hom, Category.id_comp]

end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
