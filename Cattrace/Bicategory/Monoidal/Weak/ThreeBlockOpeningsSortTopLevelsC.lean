import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels

/-!
# Part C of the lower levels proof: the evaluation and assembly levels (`matchC`)

Node `lem_three_block_openings_sort_top_levels` (G2's; text protocol, G3 hand DS for G3 hand MS's assembly): the last three summands of
the left-hand side of the landed `lhs_reordered_eq_levels` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTop`) — the merge of
the `P`-closing word at `R` taken inverse (the last cell of `boxMoveQ`), `evalTailLower dR dP` under the six-factor prefix, and
`omegaTopClose` — equal the two canonical levels `evalLevelTop ≪≫ assemblyTop` of `canonicalOpen`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels`, `Lower`). Statement by MS (STATUS.md 14:5xZ, verbatim); its two
ends are the boundary cells of MS's final assembly.

Contents: five generic bricks — the nested-whisker cancellations `Cattrace.Bicategory.whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl`
(+ `_assoc`), `…_symm_trans` (+ `_assoc`), and `Cattrace.MonoidalBicategory.tensorFun_map₂Iso_prod_refl_symm_trans` — then the core
`evalCloseTop_trans_topAssembly` (the evaluation level followed by the strand assembly, without the four-factor prefix: the two
regrouping cells of `evalCloseTop` cancel the two cells of `topAssembly`, `bicategory` for the re-nesting of the whisker spellings),
and `matchC` from it. Every cell genuine.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e : B}

/-- Two 2-isomorphisms `u : x ≅ x'`, `u' : x' ≅ x` on the factor `x` whose composite is the identity cancel under two prefix factors
`p ⊙ q` and before the rest `s`: `p ◁ q ◁ (u ▷ s) ≪≫ p ◁ q ◁ (u' ▷ s) = refl` — the nested-whisker form of `u ≪≫ u' = refl`, glue-free,
for `rw` in a `≪⊗≫` chain once `bicategory` has aligned the whisker spellings of the two cells. -/
theorem whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} {u : x ≅ x'} {u' : x' ≅ x}
    (s : d ⟶ e) (h : u ≪≫ u' = Iso.refl x) :
    whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s)) ≪≫ whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u' s)) =
      Iso.refl _ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← Iso.trans_hom, h, Iso.refl_hom, id_whiskerRight,
    whiskerLeft_id, whiskerLeft_id]

/-- `whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl` with a continuation (the form a right-nested `≪≫` chain needs). -/
theorem whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl_assoc (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} {u : x ≅ x'}
    {u' : x' ≅ x} (s : d ⟶ e) (h : u ≪≫ u' = Iso.refl x) {g : a ⟶ e} (γ : p ≫ q ≫ x ≫ s ≅ g) :
    whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s)) ≪≫ (whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u' s)) ≪≫ γ) =
      γ := by
  rw [← Iso.trans_assoc, whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl p q s h, Iso.refl_trans]

/-- The inverse pair: `p ◁ q ◁ (u⁻¹ ▷ s) ≪≫ p ◁ q ◁ (u ▷ s) = refl`. -/
theorem whiskerLeftIso₂_whiskerRightIso_symm_trans (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} (u : x ≅ x') (s : d ⟶ e) :
    whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u.symm s)) ≪≫ whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s)) =
      Iso.refl _ :=
  whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl p q s (Iso.symm_self_id u)

/-- `whiskerLeftIso₂_whiskerRightIso_symm_trans` with a continuation. -/
theorem whiskerLeftIso₂_whiskerRightIso_symm_trans_assoc (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} (u : x ≅ x') (s : d ⟶ e)
    {g : a ⟶ e} (γ : p ≫ q ≫ x' ≫ s ≅ g) :
    whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u.symm s)) ≪≫
        (whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s)) ≪≫ γ) = γ :=
  whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl_assoc p q s (Iso.symm_self_id u) γ

end Cattrace.Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A 2-isomorphism `e` in the second slot of the tensor pseudofunctor and its inverse cancel: `⊗.map₂ (1 × e⁻¹) ≪≫ ⊗.map₂ (1 × e) = refl`
(`Iso.prod` composes componentwise, `Iso.inv_hom_id` in the second component, `map₂_id`). The 0-cells of `B × B` are given
explicitly because `Iso.prod` under `map₂Iso` does not elaborate on its own. -/
theorem tensorFun_map₂Iso_prod_refl_symm_trans (X : B) {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e.symm) ≪≫
        (tensorFun B).map₂Iso (a := (X, Y)) (b := (X, Z)) (Iso.prod (Iso.refl (𝟙 X)) e) = Iso.refl _ := by
  ext
  simp [← PrelaxFunctor.map₂_comp, ← prod_id]
  exact (tensorFun B).map₂_id _

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The core of Part C without the four-factor prefix `p y₁ y₂ z₁`: the evaluation level of the closing word followed by the strand
assembly is the four-cell chain — the two `tensorRightComp⁻¹` splits, `evalTailLower dR dP`, `omegaTopTail dR dS dP` — the two
regrouping cells of `evalCloseTop` (`closeRebracket⁻¹`, `tensorLeftComp⁻¹`) being cancelled by the two cells of `topAssembly`. -/
theorem evalCloseTop_trans_topAssembly :
    evalCloseTop dR dS dP ≪≫
        whiskerRightIso (topAssembly R dR.dual P dP.dual S dS.dual)
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) =
      whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))
            (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual)
              (whiskerRightIso (tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).symm
                (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))
            (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual)
              (whiskerLeftIso (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual)
                (whiskerRightIso (tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).symm
                  (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dP)) ≪⊗≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (omegaTopTail dR dS dP) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [evalCloseTop, topAssembly, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight]
  -- Step 1 (coherence): the two cells of `topAssembly` re-nested as `evalCloseTop` nests its two regrouping cells, the glue between gone
  trans ((whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))
            (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual)
              (whiskerRightIso (tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).symm
                (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))
            (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual)
              (whiskerLeftIso (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual)
                (whiskerRightIso (tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).symm
                  (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dP)) ≪⊗≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (omegaTopTail dR dS dP)) ≪⊗≫
      (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
            (whiskerRightIso
              ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (dR.dual ⊗ R))) (closeRebracket P dP.dual S dS.dual).symm))
              ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ≪≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
            (whiskerRightIso
              (tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).symm
              ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ≪≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
            (whiskerRightIso
              (tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S)))
              ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ≪≫
        whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
            (whiskerRightIso
              ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (dR.dual ⊗ R))) (closeRebracket P dP.dual S dS.dual)))
              ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))) ≪⊗≫
      Iso.refl _).hom
  · simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.comp_id, Category.assoc]
    bicategory
  · -- Step 2: the two pairs cancel (`tensorLeftComp` by `Iso.symm_self_id`, the `closeRebracket` cells through the pseudofunctor);
    -- Step 3: the glue is coherence
    rw [Cattrace.Bicategory.whiskerLeftIso₂_whiskerRightIso_symm_trans_assoc,
      Cattrace.Bicategory.whiskerLeftIso₂_whiskerRightIso_trans_of_eq_refl _ _ _
        (tensorFun_map₂Iso_prod_refl_symm_trans _ _)]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    bicategory

/-- Part C: the `P`-closing merge undone, the evaluations `k14`-`k20` at the pair `P` and the closing of `S` (`omegaTopClose`) are the
evaluation level in the top order followed by the assembly level. -/
theorem matchC :
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dR.dual) (whiskerRightIso (tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual) (braid R dR.dual ≫ dR.ev))))))))).symm ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dP)))))) ≪⊗≫
    omegaTopClose dR dS dP M N Q =
      evalLevelTop dR dS dP M N Q ≪≫ assemblyTop dR dS dP M N Q := by
  -- the right-hand side is the core (`evalCloseTop_trans_topAssembly`) under the four-factor prefix
  have hR : evalLevelTop dR dS dP M N Q ≪≫ assemblyTop dR dS dP M N Q =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
        (evalCloseTop dR dS dP ≪≫ whiskerRightIso (topAssembly R dR.dual P dP.dual S dS.dual) _)))) := by
    ext
    simp only [evalLevelTop, assemblyTop, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp]
  rw [hR, evalCloseTop_trans_topAssembly]
  ext
  simp only [omegaTopClose, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  bicategory

end Cattrace.ShadowDatum
