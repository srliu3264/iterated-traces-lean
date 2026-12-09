import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P267

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep87` (G3 RESIDUES hand bridge, 2026-10-31; BRIDGE_SPECS_rcL_sideA_leaf.md f4c741d1 §rcLpentLnAOpStep87,
G3_rcL_sideA_hex_bridges.md 317a8b7e l. 121; LEAF_BRIDGE_RULES v2.2; engine-run spec `la_bridges/runspec/rcLpentLnAOpStep87.py`)

The CAST_OPEN step `rcLpentLnAOpStep87 : rcLpentLnAOpWord86 ≅ rcLpentLnAOpWord87` — the content `C2 ≫ C5` re-nested as the slot `ZC` (`slotSinkSrc` backwards) — fuses `C2, C5` into the slot `ZC = d.coevDual ≫ d.coev`
(`slotSinkSrc` backwards). κ(w) = `kR132` (2 steps: kR132Step1 [Σ], kR132Step2 [cast]); κ(w′) = `kR133` (0 steps). κ does not run on the fused word
(`kR133C` = `Iso.refl`), so the two κ-ends differ and there is no castEnd. **The Bridge is the connecting run of kit cells** from κ(w)'s end word to κ(w′)'s end
word: κ(w) undone (kR132Step2 [cast], kR132Step1 [Σ]), then the step's own cast `rcLpentLnAOpStep87` — every cell a K part's own step iso or the landed step itself. The K words `kR132Word0` / `kR133Word0` are the landed
words `rcLpentLnAOpWord86` / `rcLpentLnAOpWord87` text for text (no 1-cell equation, no aux). Σ-content: kR132Step1⁻¹(C5,C2)@13.

HEX — in this module (G4's GO of 2026-10-31 16:xxZ): `hex_rcLpentLnAOpStep87` (`@[reassoc]`), statement as the brief, proved by the one-line cancellation of the κ cells against their inverses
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

/-- **Bridge of `rcLpentLnAOpStep87`** (`kR132Word2 ≅ kR133Word0`): κ(w) read backwards (kR132Step2⁻¹ ≫ kR132Step1⁻¹), then the step `rcLpentLnAOpStep87`. Every cell is a kit cell by name (the κ-run's own step isos, the landed opening cast); the words agree
text for text, so no `eqToIso` is needed. The hex square `hex_rcLpentLnAOpStep87` follows below (engine-run spec `rcLpentLnAOpStep87.py`). -/
noncomputable def Bridge_rcLpentLnAOpStep87 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR132Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR133Word0 d M N P :=
  (RcLSideALeaf.kR132Step2 d M N P).symm ≪≫
    (RcLSideALeaf.kR132Step1 d M N P).symm ≪≫
    rcLpentLnAOpStep87 d M N P

/-- **The hex square of `rcLpentLnAOpStep87`** (statement as the brief): the step followed by κ(w′) equals κ(w) followed by the Bridge. PROOF: the Bridge is κ(w) read
backwards ≫ the step ≫ κ(w′), so after unfolding the composites the κ cells cancel pairwise (`Iso.hom_inv_id`); no Σ-content is compared. -/
@[reassoc] theorem hex_rcLpentLnAOpStep87 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep87 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR133C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR132C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep87 d M N P).hom := by
  simp only [Bridge_rcLpentLnAOpStep87, RcLSideALeaf.kR132C, RcLSideALeaf.kR133C, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]

end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
