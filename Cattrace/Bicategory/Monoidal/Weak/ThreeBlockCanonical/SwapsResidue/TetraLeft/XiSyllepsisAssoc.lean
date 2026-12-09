import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisPasting

/-!
# The associativity of `Ξ` with one full turn attached (four free letters)

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/XiSyllepsisAssoc`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); Stay's sylleptic axioms
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1942–2087). The statement is the agent's.

The letters of the pasting lemma `xiAssocSyllepsis_pasting` (`TetraLeft/XiSyllepsisPasting`) are instantiated; its hypotheses are brick
TΞ (`threeBlockXi_assoc`), two triangle identities of `a` and `syllepsis_naturality`; the two ends are matched with the definitions
`xiAssocSyllepsisTop`, `xiAssocSyllepsisBot` by `bicategory`. Text written by `lean/.sandbox/G2/tetra_left_t1/gen/gen_level2.py`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- REGION T1-four (DAG node `lem_three_block_swaps_residue_tetra_left`; four free letters): the upper route `xiAssocSyllepsisTop`
of the square "`Ξ` is associative, with one full turn", whiskered by the closing associators `xiAssocSyllepsisClose`, is the lower route
`xiAssocSyllepsisBot`.

Proof. Write `u = U_D ⊗ a•_{A,B,C}`, `v = a•_{D,A⊗B,C}`, `w = a•_{D,A,B} ⊗ U_C`, `M' = a•_{D⊗A,B,C} ⊙ b_{(D⊗A)⊗B,C} ⊙ a•_{C,D⊗A,B}`. Open the word
`xiAssocSyllepsisMid ⊙ xiAssocSyllepsisClose` to `M'` by `μ` := the first three factors of `xiAssocSyllepsisBot` (`b_{(a•_{D,A,B},U_C)}⁻¹`,
`pentRev D A B C`, the inverse unit of `a` at `(D, A, B⊗C)`); brick TΞ (`threeBlockXi_assoc A B C D`) whiskered by `M'` gives
`xiAssocTop ▷ M' = xiAssocBot ▷ M'`; close by `κ` := the inverse unit of `a` at `(D⊗A, B, C)`, `b_{(a•_{D,A,B},U_C)}`, `ν_{C,D⊗(A⊗B)}`.
(a) `μ ; (xiAssocTop ▷ M') ; κ` is `xiAssocSyllepsisTop ▷ xiAssocSyllepsisClose` (`xiAssocSyllepsis_pasting_top`): the inverse counit of
`xiAssocTop` and the inverse unit of `κ` cancel by the triangle identity of `a` at `(D⊗A, B, C)` (`assocCounit_inv_assocUnit_inv_left_id`);
the inverse unit of `μ` is the counit of `a` at `(D, A, B⊗C)` by the triangle identity there (`assocUnit_assocCounit_right`); `pentRev` of
`μ` and `pentRev⁻¹` of `xiAssocTop`, and the two cells `b_{(a•_{D,A,B},U_C)}^{∓1}`, meet after `whisker_exchange` and cancel.
(b) `μ ; (xiAssocBot ▷ M') ; κ` is `xiAssocSyllepsisBot` (`xiAssocSyllepsis_pasting_mid`, `xiAssocSyllepsis_pasting_bot`): the same
triangle identity at `(D⊗A, B, C)`; the cells `b_{(U_C,a•_{D,A,B})}` (of `xiAssocBot`), `b_{(a•_{D,A,B},U_C)}`, `ν_{C,D⊗(A⊗B)}` (of `κ`) are
`ν_{C,(D⊗A)⊗B}` whiskered by `U_C ⊗ a•_{D,A,B}` — the modification axiom of the syllepsis (`syllepsis_naturality`) at `(U_C, a•_{D,A,B})`; the
inverse unit and the unit of `a` at `(C, D⊗A, B)` of `xiAssocSyllepsisBot` cancel. The other cells — the unit of `a` at `(B, C, D⊗A)`,
`Ξ⁻¹_{D⊗A,B,C}`, `pentagonator B C D A⁻¹`, the two pseudonaturality cells of `b`, `Ξ_{C⊗D,A,B}`, `pentVar₂ C D A B⁻¹`, `pentagonCell A B C D⁻¹` —
agree up to the order of disjoint cells. No pentagon identity is used: `pentRev D A B C` occurs once on each side. -/
theorem threeBlockXi_assoc_syllepsis (A B₁ C D : B) :
    whiskerRightIso (xiAssocSyllepsisTop A B₁ C D) (xiAssocSyllepsisClose A B₁ C D) = xiAssocSyllepsisBot A B₁ C D := by
  have hν : (𝟙 C ⊗ₘ assocInv D A B₁) ◁ (syllepsis C ((D ⊗ A) ⊗ B₁)).hom ≫ (idNat (𝟙 C ⊗ₘ assocInv D A B₁)).hom =
      (compNat (braidNat (𝟙 C) (assocInv D A B₁)) (braidNat (assocInv D A B₁) (𝟙 C))).hom ≫
        (syllepsis C (D ⊗ (A ⊗ B₁))).hom ▷ (𝟙 C ⊗ₘ assocInv D A B₁) :=
    syllepsis_isModif (𝟙 C) (assocInv D A B₁)
  have hA := assocUnit_assocCounit_right D A (B₁ ⊗ C)
  have hA2 : assocInv D A (B₁ ⊗ C) ◁ (assocUnit D A (B₁ ⊗ C)).inv ≫ (ρ_ (assocInv D A (B₁ ⊗ C))).hom =
      (α_ (assocInv D A (B₁ ⊗ C)) (assoc D A (B₁ ⊗ C)) (assocInv D A (B₁ ⊗ C))).inv ≫ (assocCounit D A (B₁ ⊗ C)).hom ▷ assocInv D A (B₁ ⊗ C) ≫ (λ_ (assocInv D A (B₁ ⊗ C))).hom := by
    calc _ = assocInv D A (B₁ ⊗ C) ◁ (assocUnit D A (B₁ ⊗ C)).inv ≫ (assocInv D A (B₁ ⊗ C) ◁ (assocUnit D A (B₁ ⊗ C)).hom ≫
            (α_ (assocInv D A (B₁ ⊗ C)) (assoc D A (B₁ ⊗ C)) (assocInv D A (B₁ ⊗ C))).inv ≫ (assocCounit D A (B₁ ⊗ C)).hom ▷ assocInv D A (B₁ ⊗ C)) ≫ (λ_ (assocInv D A (B₁ ⊗ C))).hom := by
          rw [hA]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (assocInv D A (B₁ ⊗ C) ◁ (assocUnit D A (B₁ ⊗ C)).inv ≫ assocInv D A (B₁ ⊗ C) ◁ (assocUnit D A (B₁ ⊗ C)).hom) ≫
            (α_ (assocInv D A (B₁ ⊗ C)) (assoc D A (B₁ ⊗ C)) (assocInv D A (B₁ ⊗ C))).inv ≫ (assocCounit D A (B₁ ⊗ C)).hom ▷ assocInv D A (B₁ ⊗ C) ≫ (λ_ (assocInv D A (B₁ ⊗ C))).hom := by
          simp only [Category.assoc]
      _ = _ := by rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hT : (𝟙 ((braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A) ≫ (braid (B₁ ⊗ C) (D ⊗ A))) ⊗≫ (threeBlockXiIso D A (B₁ ⊗ C)).hom ⊗≫ ((assocInv A (B₁ ⊗ C) D) ≫ (braid (A ⊗ (B₁ ⊗ C)) D) ≫ (assocInv D A (B₁ ⊗ C))) ◁ (assocCounit (D ⊗ A) B₁ C).inv ⊗≫ ((assocInv A (B₁ ⊗ C) D) ≫ (braid (A ⊗ (B₁ ⊗ C)) D)) ◁ ((pentRev D A B₁ C).inv ▷ ((assoc (D ⊗ A) B₁ C))) ⊗≫ ((assocInv A (B₁ ⊗ C) D)) ◁ ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidNat (assocInv A B₁ C) (𝟙 D)).symm (assocInv D (A ⊗ B₁) C) ≪⊗≫ whiskerLeftIso (assocInv A B₁ C ⊗ₘ 𝟙 D) (whiskerRightIso (assocUnit (A ⊗ B₁) C D) (braid ((A ⊗ B₁) ⊗ C) D ≫ assocInv D (A ⊗ B₁) C)) ≪⊗≫ whiskerLeftIso ((assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D) (threeBlockXiIso D (A ⊗ B₁) C).symm ≪⊗≫ Iso.refl _ : braid (A ⊗ (B₁ ⊗ C)) D ≫ (𝟙 D ⊗ₘ assocInv A B₁ C) ≫ assocInv D (A ⊗ B₁) C ≅ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁) ≫ braid C (D ⊗ (A ⊗ B₁))).hom ▷ ((assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ (assoc (D ⊗ A) B₁ C))) ⊗≫ 𝟙 ((assocInv A (B₁ ⊗ C) D) ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ (assoc (A ⊗ B₁) C D) ≫ (braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁)) ≫ (braid C (D ⊗ (A ⊗ B₁))) ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ (assoc (D ⊗ A) B₁ C)) : (braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A) ≫ (braid (B₁ ⊗ C) (D ⊗ A)) ⟶ (assocInv A (B₁ ⊗ C) D) ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ (assoc (A ⊗ B₁) C D) ≫ (braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁)) ≫ (braid C (D ⊗ (A ⊗ B₁))) ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ (assoc (D ⊗ A) B₁ C)) = 𝟙 ((braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A) ≫ (braid (B₁ ⊗ C) (D ⊗ A))) ⊗≫ ((braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A)) ◁ ((assocUnit B₁ C (D ⊗ A)).hom ▷ ((braid (B₁ ⊗ C) (D ⊗ A)))) ⊗≫ ((braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A) ≫ (assoc B₁ C (D ⊗ A)) ≫ (assocInv B₁ C (D ⊗ A)) ≫ (braid (B₁ ⊗ C) (D ⊗ A))) ◁ (assocCounit (D ⊗ A) B₁ C).inv ⊗≫ ((braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A) ≫ (assoc B₁ C (D ⊗ A))) ◁ ((threeBlockXiIso (D ⊗ A) B₁ C).symm.hom ▷ ((assoc (D ⊗ A) B₁ C))) ⊗≫ (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D)) (whiskerRightIso (pentagonator B₁ C D A).symm (braid B₁ (C ⊗ (D ⊗ A)))) ≪⊗≫ whiskerRightIso (braidNat (𝟙 A) (assoc B₁ C D)).symm (assoc B₁ (C ⊗ D) A ≫ (𝟙 B₁ ⊗ₘ assoc C D A) ≫ braid B₁ (C ⊗ (D ⊗ A))) ≪⊗≫ whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ braid A (B₁ ⊗ (C ⊗ D)) ≫ assoc B₁ (C ⊗ D) A) (braidNat (𝟙 B₁) (assoc C D A)) ≪⊗≫ whiskerLeftIso (𝟙 A ⊗ₘ assoc B₁ C D) (whiskerRightIso (threeBlockXiIso (C ⊗ D) A B₁) (assoc C D A ⊗ₘ 𝟙 B₁)) ≪⊗≫ Iso.refl _ : braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A ≫ assoc B₁ C (D ⊗ A) ≫ braid B₁ (C ⊗ (D ⊗ A)) ≅ (𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁ ≫ (assoc C D A ⊗ₘ 𝟙 B₁)).hom ▷ ((assoc C (D ⊗ A) B₁) ≫ (braid C ((D ⊗ A) ⊗ B₁)) ≫ (assoc (D ⊗ A) B₁ C)) ⊗≫ ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ (assocInv A B₁ (C ⊗ D)) ≫ (braid (A ⊗ B₁) (C ⊗ D))) ◁ ((pentVar₂ C D A B₁).symm.hom ▷ ((braid C ((D ⊗ A) ⊗ B₁)) ≫ (assoc (D ⊗ A) B₁ C))) ⊗≫ ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ (assocInv A B₁ (C ⊗ D)) ≫ (braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁))) ◁ ((braidNat (𝟙 C) (assocInv D A B₁)).hom ▷ ((assoc (D ⊗ A) B₁ C))) ⊗≫ (pentagonCell A B₁ C D).symm.hom ▷ ((braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁)) ≫ (braid C (D ⊗ (A ⊗ B₁))) ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ (assoc (D ⊗ A) B₁ C)) ⊗≫ 𝟙 ((assocInv A (B₁ ⊗ C) D) ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ (assoc (A ⊗ B₁) C D) ≫ (braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁)) ≫ (braid C (D ⊗ (A ⊗ B₁))) ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ (assoc (D ⊗ A) B₁ C)) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t : xiAssocSrc A B₁ C D ⟶ xiAssocTgt A B₁ C D => t ⊗≫ 𝟙 ((assocInv A (B₁ ⊗ C) D) ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ (assoc (A ⊗ B₁) C D) ≫ (braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁)) ≫ (braid C (D ⊗ (A ⊗ B₁))) ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ (assoc (D ⊗ A) B₁ C)))
      (congrArg Iso.hom (threeBlockXi_assoc A B₁ C D))) ?_)
    · simp only [xiAssocTop, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    · simp only [xiAssocBot, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
  have tri1 : (𝟙 ((assocInv (D ⊗ A) B₁ C)) ⊗≫ (assocCounit (D ⊗ A) B₁ C).inv ▷ ((assocInv (D ⊗ A) B₁ C)) ⊗≫ ((assocInv (D ⊗ A) B₁ C)) ◁ (assocUnit (D ⊗ A) B₁ C).inv ⊗≫ 𝟙 ((assocInv (D ⊗ A) B₁ C)) : (assocInv (D ⊗ A) B₁ C) ⟶ (assocInv (D ⊗ A) B₁ C)) = 𝟙 ((assocInv (D ⊗ A) B₁ C)) := by
    refine Eq.trans ?_ (assocCounit_inv_assocUnit_inv_left_id (D ⊗ A) B₁ C)
    bicategory
  have triA : (𝟙 ((assocInv D A (B₁ ⊗ C)) ≫ (assoc D A (B₁ ⊗ C)) ≫ (assocInv D A (B₁ ⊗ C))) ⊗≫ ((assocInv D A (B₁ ⊗ C))) ◁ (assocUnit D A (B₁ ⊗ C)).inv ⊗≫ 𝟙 ((assocInv D A (B₁ ⊗ C))) : (assocInv D A (B₁ ⊗ C)) ≫ (assoc D A (B₁ ⊗ C)) ≫ (assocInv D A (B₁ ⊗ C)) ⟶ (assocInv D A (B₁ ⊗ C))) = 𝟙 ((assocInv D A (B₁ ⊗ C)) ≫ (assoc D A (B₁ ⊗ C)) ≫ (assocInv D A (B₁ ⊗ C))) ⊗≫ (assocCounit D A (B₁ ⊗ C)).hom ▷ ((assocInv D A (B₁ ⊗ C))) ⊗≫ 𝟙 ((assocInv D A (B₁ ⊗ C))) := by
    refine Eq.trans ?_ (Eq.trans hA2 ?_)
    · bicategory
    · bicategory
  have hnu : (𝟙 ((𝟙 C ⊗ₘ assocInv D A B₁) ≫ (braid C ((D ⊗ A) ⊗ B₁)) ≫ (braid ((D ⊗ A) ⊗ B₁) C)) ⊗≫ (braidNat (𝟙 C) (assocInv D A B₁)).hom ▷ ((braid ((D ⊗ A) ⊗ B₁) C)) ⊗≫ ((braid C (D ⊗ (A ⊗ B₁)))) ◁ (braidNat (assocInv D A B₁) (𝟙 C)).hom ⊗≫ (syllepsis C (D ⊗ (A ⊗ B₁))).hom ▷ ((𝟙 C ⊗ₘ assocInv D A B₁)) ⊗≫ 𝟙 ((𝟙 C ⊗ₘ assocInv D A B₁)) : (𝟙 C ⊗ₘ assocInv D A B₁) ≫ (braid C ((D ⊗ A) ⊗ B₁)) ≫ (braid ((D ⊗ A) ⊗ B₁) C) ⟶ (𝟙 C ⊗ₘ assocInv D A B₁)) = 𝟙 ((𝟙 C ⊗ₘ assocInv D A B₁) ≫ (braid C ((D ⊗ A) ⊗ B₁)) ≫ (braid ((D ⊗ A) ⊗ B₁) C)) ⊗≫ ((𝟙 C ⊗ₘ assocInv D A B₁)) ◁ (syllepsis C ((D ⊗ A) ⊗ B₁)).hom ⊗≫ 𝟙 ((𝟙 C ⊗ₘ assocInv D A B₁)) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => t ≫ (λ_ ((𝟙 C ⊗ₘ assocInv D A B₁))).hom) hν.symm) ?_)
    · simp only [compNat_hom]
      bicategory
    · simp only [idNat_hom]
      bicategory
  have key := xiAssocSyllepsis_pasting
      (threeBlockXiIso D A (B₁ ⊗ C))
      (assocCounit D A (B₁ ⊗ C))
      (assocUnit D A (B₁ ⊗ C))
      (assocCounit (D ⊗ A) B₁ C)
      (assocUnit (D ⊗ A) B₁ C)
      (pentRev D A B₁ C)
      (braidNat (assocInv D A B₁) (𝟙 C))
      (Iso.refl _ ≪⊗≫ whiskerRightIso (braidNat (assocInv A B₁ C) (𝟙 D)).symm (assocInv D (A ⊗ B₁) C) ≪⊗≫ whiskerLeftIso (assocInv A B₁ C ⊗ₘ 𝟙 D) (whiskerRightIso (assocUnit (A ⊗ B₁) C D) (braid ((A ⊗ B₁) ⊗ C) D ≫ assocInv D (A ⊗ B₁) C)) ≪⊗≫ whiskerLeftIso ((assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D) (threeBlockXiIso D (A ⊗ B₁) C).symm ≪⊗≫ Iso.refl _ : braid (A ⊗ (B₁ ⊗ C)) D ≫ (𝟙 D ⊗ₘ assocInv A B₁ C) ≫ assocInv D (A ⊗ B₁) C ≅ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assoc C D (A ⊗ B₁) ≫ braid C (D ⊗ (A ⊗ B₁)))
      (syllepsis C (D ⊗ (A ⊗ B₁)))
      (assocUnit B₁ C (D ⊗ A))
      (threeBlockXiIso (D ⊗ A) B₁ C).symm
      (syllepsis C ((D ⊗ A) ⊗ B₁))
      (assocUnit C (D ⊗ A) B₁)
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D)) (whiskerRightIso (pentagonator B₁ C D A).symm (braid B₁ (C ⊗ (D ⊗ A)))) ≪⊗≫ whiskerRightIso (braidNat (𝟙 A) (assoc B₁ C D)).symm (assoc B₁ (C ⊗ D) A ≫ (𝟙 B₁ ⊗ₘ assoc C D A) ≫ braid B₁ (C ⊗ (D ⊗ A))) ≪⊗≫ whiskerLeftIso ((𝟙 A ⊗ₘ assoc B₁ C D) ≫ braid A (B₁ ⊗ (C ⊗ D)) ≫ assoc B₁ (C ⊗ D) A) (braidNat (𝟙 B₁) (assoc C D A)) ≪⊗≫ whiskerLeftIso (𝟙 A ⊗ₘ assoc B₁ C D) (whiskerRightIso (threeBlockXiIso (C ⊗ D) A B₁) (assoc C D A ⊗ₘ 𝟙 B₁)) ≪⊗≫ Iso.refl _ : braid A ((B₁ ⊗ C) ⊗ D) ≫ assoc (B₁ ⊗ C) D A ≫ assoc B₁ C (D ⊗ A) ≫ braid B₁ (C ⊗ (D ⊗ A)) ≅ (𝟙 A ⊗ₘ assoc B₁ C D) ≫ assocInv A B₁ (C ⊗ D) ≫ braid (A ⊗ B₁) (C ⊗ D) ≫ assocInv (C ⊗ D) A B₁ ≫ (assoc C D A ⊗ₘ 𝟙 B₁))
      (pentagonCell A B₁ C D).symm
      (pentVar₂ C D A B₁).symm
      (braidNat (𝟙 C) (assocInv D A B₁))
      hT tri1 triA hnu
  ext
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t : (braid A ((B₁ ⊗ C) ⊗ D)) ≫ (assoc (B₁ ⊗ C) D A) ≫ (braid (B₁ ⊗ C) (D ⊗ A)) ≫ (assoc D A (B₁ ⊗ C)) ≫ (𝟙 D ⊗ₘ assocInv A B₁ C) ≫ (assocInv D (A ⊗ B₁) C) ≫ (braid (D ⊗ (A ⊗ B₁)) C) ≫ (𝟙 C ⊗ₘ assocInv D A B₁) ≫ (assocInv C (D ⊗ A) B₁) ⟶ (assocInv A (B₁ ⊗ C) D) ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ (assoc (A ⊗ B₁) C D) ≫ (braid (A ⊗ B₁) (C ⊗ D)) ≫ (assoc C D (A ⊗ B₁)) ≫ (𝟙 C ⊗ₘ assocInv D A B₁) ≫ (assocInv C (D ⊗ A) B₁) =>
      𝟙 ((xiAssocSrc A B₁ C D ≫ xiAssocSyllepsisMid A B₁ C D) ≫ xiAssocSyllepsisClose A B₁ C D) ⊗≫ t ⊗≫
        𝟙 (xiAssocSyllepsisTgt A B₁ C D ≫ xiAssocSyllepsisClose A B₁ C D)) key) ?_)
  · simp only [xiAssocSyllepsisTop, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [xiAssocSyllepsisBot, cyclicShiftXiSyllepsisLCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
