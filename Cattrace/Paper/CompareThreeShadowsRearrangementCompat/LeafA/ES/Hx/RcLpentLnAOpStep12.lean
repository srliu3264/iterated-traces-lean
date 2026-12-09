import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P267

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep12` (G3 RESIDUES hand bridge, 2026-10-31; BRIDGE_SPECS_rcL_sideA_leaf.md f4c741d1 §rcLpentLnAOpStep12,
G3_rcL_sideA_hex_bridges.md 317a8b7e l. 54; LEAF_BRIDGE_RULES v2.2; engine-run spec `la_bridges/runspec/rcLpentLnAOpStep12.py`)

The CAST step `rcLpentLnAOpStep12 : rcLpentLnAOpWord11 ≅ rcLpentLnAOpWord12` — `Eb` jumps over `c1A*` — is a source jump (`jumpOverTop`): the crossing `X1` it creates is carried along by κ(w′) and is absent from κ(w).
κ(w) = `kR57` (22 steps: kR57Step1 [Σ], kR57Step2 [Σ], kR57Step3 [Σ], kR57Step4 [cast], kR57Step5 [Σ], kR57Step6 [Σ], kR57Step7 [Σ], kR57Step8 [Σ], kR57Step9 [Σ], kR57Step10 [cast], kR57Step11 [Σ], kR57Step12 [Σ], kR57Step13 [cast], kR57Step14 [Σ], kR57Step15 [Σ], kR57Step16 [Σ], kR57Step17 [cast], kR57Step18 [Σ], kR57Step19 [cast], kR57Step20 [Σ], kR57Step21 [cast], kR57Step22 [Σ]); κ(w′) = `kR58` (26 steps: kR58Step1 [Σ], kR58Step2 [Σ], kR58Step3 [Σ], kR58Step4 [cast], kR58Step5 [Σ], kR58Step6 [Σ], kR58Step7 [Σ], kR58Step8 [Σ], kR58Step9 [Σ], kR58Step10 [Σ], kR58Step11 [cast], kR58Step12 [Σ], kR58Step13 [Σ], kR58Step14 [cast], kR58Step15 [Σ], kR58Step16 [Σ], kR58Step17 [cast], kR58Step18 [Σ], kR58Step19 [cast], kR58Step20 [Σ], kR58Step21 [Σ], kR58Step22 [Σ], kR58Step23 [cast], kR58Step24 [cast], kR58Step25 [cast], kR58Step26 [cast]). The two κ-ends differ (the order of `C5`, `Eb`; the crossing `X1`), so there is no castEnd. **The Bridge is the connecting run of kit cells** from κ(w)'s end word to κ(w′)'s end
word: κ(w) undone (kR57Step22 [Σ], kR57Step21 [cast], kR57Step20 [Σ], kR57Step19 [cast], kR57Step18 [Σ], kR57Step17 [cast], kR57Step16 [Σ], kR57Step15 [Σ], kR57Step14 [Σ], kR57Step13 [cast], kR57Step12 [Σ], kR57Step11 [Σ], kR57Step10 [cast], kR57Step9 [Σ], kR57Step8 [Σ], kR57Step7 [Σ], kR57Step6 [Σ], kR57Step5 [Σ], kR57Step4 [cast], kR57Step3 [Σ], kR57Step2 [Σ], kR57Step1 [Σ]), then the step's own cast `rcLpentLnAOpStep12`, then κ(w′) (kR58Step1 [Σ], kR58Step2 [Σ], kR58Step3 [Σ], kR58Step4 [cast], kR58Step5 [Σ], kR58Step6 [Σ], kR58Step7 [Σ], kR58Step8 [Σ], kR58Step9 [Σ], kR58Step10 [Σ], kR58Step11 [cast], kR58Step12 [Σ], kR58Step13 [Σ], kR58Step14 [cast], kR58Step15 [Σ], kR58Step16 [Σ], kR58Step17 [cast], kR58Step18 [Σ], kR58Step19 [cast], kR58Step20 [Σ], kR58Step21 [Σ], kR58Step22 [Σ], kR58Step23 [cast], kR58Step24 [cast], kR58Step25 [cast], kR58Step26 [cast]) — every cell a K part's own step iso or the landed step itself. The K words `kR57Word0` / `kR58Word0` are the landed
words `rcLpentLnAOpWord11` / `rcLpentLnAOpWord12` text for text (no 1-cell equation, no aux). Σ-content: kR57Step22⁻¹(N,P)@6, kR57Step20⁻¹(M,P)@5, kR57Step18⁻¹(Eb,P)@4, kR57Step16⁻¹(N,C2)@8, kR57Step15⁻¹(M,C2)@7, kR57Step14⁻¹(Eb,C2)@6, kR57Step12⁻¹(N,E6)@9, kR57Step11⁻¹(N,Ca)@10, kR57Step9⁻¹(C5,P)@4, kR57Step8⁻¹(C5,C2)@5, kR57Step7⁻¹(Eb,M)@7, kR57Step6⁻¹(Eb,E6)@8, kR57Step5⁻¹(C1,E8)@1, kR57Step3⁻¹(C1,P)@3, kR57Step2⁻¹(C1,C2)@4, kR57Step1⁻¹(C1,C5)@5, kR58Step1(C1,C5)@5, kR58Step2(C1,C2)@4, kR58Step3(C1,P)@3, kR58Step5(C1,E8)@1, kR58Step6(Eb,E6)@8, kR58Step7(Eb,M)@7, kR58Step8(Eb,C5)@6, kR58Step9(Eb,C2)@5, kR58Step10(Eb,P)@4, kR58Step12(C5,C2)@6, kR58Step13(C5,P)@5, kR58Step15(M,C2)@7, kR58Step16(M,P)@6, kR58Step18(N,Ca)@11, kR58Step20(N,E6)@9, kR58Step21(N,C2)@8, kR58Step22(N,P)@7.

HEX — in this module (G4's GO of 2026-10-31 16:xxZ): `hex_rcLpentLnAOpStep12` (`@[reassoc]`), statement as the brief, proved by the one-line cancellation of the κ cells against their inverses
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

/-- **Bridge of `rcLpentLnAOpStep12`** (`kR57Word22 ≅ kR58Word26`): κ(w) read backwards (kR57Step22⁻¹ ≫ kR57Step21⁻¹ ≫ kR57Step20⁻¹ ≫ kR57Step19⁻¹ ≫ kR57Step18⁻¹ ≫ kR57Step17⁻¹ ≫ kR57Step16⁻¹ ≫ kR57Step15⁻¹ ≫ kR57Step14⁻¹ ≫ kR57Step13⁻¹ ≫ kR57Step12⁻¹ ≫ kR57Step11⁻¹ ≫ kR57Step10⁻¹ ≫ kR57Step9⁻¹ ≫ kR57Step8⁻¹ ≫ kR57Step7⁻¹ ≫ kR57Step6⁻¹ ≫ kR57Step5⁻¹ ≫ kR57Step4⁻¹ ≫ kR57Step3⁻¹ ≫ kR57Step2⁻¹ ≫ kR57Step1⁻¹), then the step `rcLpentLnAOpStep12`, then κ(w′) (kR58Step1 ≫ kR58Step2 ≫ kR58Step3 ≫ kR58Step4 ≫ kR58Step5 ≫ kR58Step6 ≫ kR58Step7 ≫ kR58Step8 ≫ kR58Step9 ≫ kR58Step10 ≫ kR58Step11 ≫ kR58Step12 ≫ kR58Step13 ≫ kR58Step14 ≫ kR58Step15 ≫ kR58Step16 ≫ kR58Step17 ≫ kR58Step18 ≫ kR58Step19 ≫ kR58Step20 ≫ kR58Step21 ≫ kR58Step22 ≫ kR58Step23 ≫ kR58Step24 ≫ kR58Step25 ≫ kR58Step26). Every cell is a kit cell by name (the κ-run's own step isos, the landed opening cast); the words agree
text for text, so no `eqToIso` is needed. The hex square `hex_rcLpentLnAOpStep12` follows below (engine-run spec `rcLpentLnAOpStep12.py`). -/
noncomputable def Bridge_rcLpentLnAOpStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR57Word22 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR58Word26 d M N P :=
  (RcLSideALeaf.kR57Step22 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step21 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step20 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step19 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step18 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step17 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step16 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step15 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step14 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step13 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step12 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step11 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step10 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step9 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step8 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step7 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step6 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step5 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step4 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step3 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step2 d M N P).symm ≪≫
    (RcLSideALeaf.kR57Step1 d M N P).symm ≪≫
    rcLpentLnAOpStep12 d M N P ≪≫
    RcLSideALeaf.kR58Step1 d M N P ≪≫
    RcLSideALeaf.kR58Step2 d M N P ≪≫
    RcLSideALeaf.kR58Step3 d M N P ≪≫
    RcLSideALeaf.kR58Step4 d M N P ≪≫
    RcLSideALeaf.kR58Step5 d M N P ≪≫
    RcLSideALeaf.kR58Step6 d M N P ≪≫
    RcLSideALeaf.kR58Step7 d M N P ≪≫
    RcLSideALeaf.kR58Step8 d M N P ≪≫
    RcLSideALeaf.kR58Step9 d M N P ≪≫
    RcLSideALeaf.kR58Step10 d M N P ≪≫
    RcLSideALeaf.kR58Step11 d M N P ≪≫
    RcLSideALeaf.kR58Step12 d M N P ≪≫
    RcLSideALeaf.kR58Step13 d M N P ≪≫
    RcLSideALeaf.kR58Step14 d M N P ≪≫
    RcLSideALeaf.kR58Step15 d M N P ≪≫
    RcLSideALeaf.kR58Step16 d M N P ≪≫
    RcLSideALeaf.kR58Step17 d M N P ≪≫
    RcLSideALeaf.kR58Step18 d M N P ≪≫
    RcLSideALeaf.kR58Step19 d M N P ≪≫
    RcLSideALeaf.kR58Step20 d M N P ≪≫
    RcLSideALeaf.kR58Step21 d M N P ≪≫
    RcLSideALeaf.kR58Step22 d M N P ≪≫
    RcLSideALeaf.kR58Step23 d M N P ≪≫
    RcLSideALeaf.kR58Step24 d M N P ≪≫
    RcLSideALeaf.kR58Step25 d M N P ≪≫
    RcLSideALeaf.kR58Step26 d M N P

/-- **The hex square of `rcLpentLnAOpStep12`** (statement as the brief): the step followed by κ(w′) equals κ(w) followed by the Bridge. PROOF: the Bridge is κ(w) read
backwards ≫ the step ≫ κ(w′), so after unfolding the composites the κ cells cancel pairwise (`Iso.hom_inv_id`); no Σ-content is compared. -/
@[reassoc] theorem hex_rcLpentLnAOpStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep12 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR58C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR57C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep12 d M N P).hom := by
  simp only [Bridge_rcLpentLnAOpStep12, RcLSideALeaf.kR57C, RcLSideALeaf.kR58C, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
