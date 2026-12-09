import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P267

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep82` (G3 RESIDUES hand bridge, 2026-10-31; BRIDGE_SPECS_rcL_sideA_leaf.md f4c741d1 §rcLpentLnAOpStep82,
G3_rcL_sideA_hex_bridges.md 317a8b7e l. 99; LEAF_BRIDGE_RULES v2.2; engine-run spec `la_bridges/runspec/rcLpentLnAOpStep82.py`)

The CAST_OPEN step `rcLpentLnAOpStep82 : rcLpentLnAOpWord81 ≅ rcLpentLnAOpWord82` — the slot `ZC` re-opened into `C2 ≫ C5` (`slotSinkSrc`) — opens the slot `ZC = d.coevDual ≫ d.coev`
(`slotSinkSrc`). κ(w) = `kR127` (0 steps); κ(w′) = `kR128` (2 steps: kR128Step1 [Σ], kR128Step2 [cast]). κ does not run on the fused word
(`kR127C` = `Iso.refl`), so the two κ-ends differ and there is no castEnd. **The Bridge is the connecting run of kit cells** from κ(w)'s end word to κ(w′)'s end
word: the step's own cast `rcLpentLnAOpStep82`, then κ(w′) (kR128Step1 [Σ], kR128Step2 [cast]) — every cell a K part's own step iso or the landed step itself. The K words `kR127Word0` / `kR128Word0` are the landed
words `rcLpentLnAOpWord81` / `rcLpentLnAOpWord82` text for text (no 1-cell equation, no aux). Σ-content: kR128Step1(C5,C2)@12.

HEX — in this module (G4's GO of 2026-10-31 16:xxZ): `hex_rcLpentLnAOpStep82` (`@[reassoc]`), statement as the brief, proved by the one-line cancellation of the κ cells against their inverses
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

/-- **Bridge of `rcLpentLnAOpStep82`** (`kR127Word0 ≅ kR128Word2`): the step `rcLpentLnAOpStep82`, then κ(w′) (kR128Step1 ≫ kR128Step2). Every cell is a kit cell by name (the κ-run's own step isos, the landed opening cast); the words agree
text for text, so no `eqToIso` is needed. The hex square `hex_rcLpentLnAOpStep82` follows below (engine-run spec `rcLpentLnAOpStep82.py`). -/
noncomputable def Bridge_rcLpentLnAOpStep82 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR127Word0 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR128Word2 d M N P :=
  rcLpentLnAOpStep82 d M N P ≪≫
    RcLSideALeaf.kR128Step1 d M N P ≪≫
    RcLSideALeaf.kR128Step2 d M N P

/-- **The hex square of `rcLpentLnAOpStep82`** (statement as the brief): the step followed by κ(w′) equals κ(w) followed by the Bridge. PROOF: the Bridge is κ(w) read
backwards ≫ the step ≫ κ(w′), so after unfolding the composites the κ cells cancel pairwise (`Iso.hom_inv_id`); no Σ-content is compared. -/
@[reassoc] theorem hex_rcLpentLnAOpStep82 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep82 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR128C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR127C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep82 d M N P).hom := by
  simp only [Bridge_rcLpentLnAOpStep82, RcLSideALeaf.kR127C, RcLSideALeaf.kR128C, Iso.trans_hom, Iso.refl_hom, Category.id_comp]

end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
