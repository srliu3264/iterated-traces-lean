import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FaceC

/-!
# The right tetrahedron T2 of (Σ), junction J5 of the pre cells: the inner identity and the triangle (inputs (h1), (h2))

DAG node `lem_three_block_swaps_residue_tetra_right`, part `TetraRight/BackPreCFront/Inner` (G3 hand TT for G2, 2026-12-02; assembled by
`lean/.sandbox/G3/tetra_right_J5_TT/gen/gen_inputs.py` from `gen/*.lean`, `gen/gen_prism.py`, `gen/gen_inner.py`).
Inputs (h1) and (h2) of the pasting `tetraRightBackPre_viaC_eq_viaFront_abs` (`BackPreCFront/Abs`). (h1): in the bicategory,
the lower side `tetraRightFaceCBot Z' Z X' X Y'` of face C behind `U_Z' ⊗ a•_{Bz,X,Y'}`, with the pentagon
`pentVar₂ Z X' X Y'` under `U_Z' ⊗ −`, is `tetraRightMidStrand` followed by the square `g3` (`…_inner_abs` in a bare
bicategory, `…_internal_letters`, `…_inner_faces`); then the same under `X ⊗ −` between the tensorators of the two forms
(`…_inner_under`, used at `X = Y`). (h2): the triangle of `a ⊣ a•` under `X ⊗ −` behind the pentagon (`…_triangle_letters`,
used at `X = Y ⊗ Z'`). Functoriality of `⊗` (the step lemmas of `TensorChainLetters`), the zigzags of `a ⊣ a•` under `⊗`
(`AssocEquivTriangles`), interchanges; no pentagon identity, no braiding. Source: Campbell–Ponto, proof of Proposition 6.11,
Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section AbsInner

/-- **The inner identity of junction J5** (a bare bicategory; abstract letters). Letters: `lh`, `la` an adjoint pair with unit `U` and
counit `K`; `c` the source word of face C; `v1 v2 v3` the word of the pentagon `pent`; `ls lt lm ln` the letters of the pentagon `P`
(`ls ≫ lt ≅ lh ≫ lm ≫ ln`), `lmn` the merged `lm ≫ ln`; `G` the square behind `ls`; `gam` the cell of face C, `mid` the mid-strand cell;
`X1` the internal cell of face C. Hypotheses: the shapes of `gam` (`hγ`) and of `mid` (`hM`), the letterwise form of `X1` (`hX1`: the
pentagon behind `la`, then the unit inverted) and of `P` (`hP`), the right zigzag of `(U, K)` (`tri`). Then the cell of face C behind
`lh`, followed by `P⁻¹`, is the mid-strand cell followed by `G`.

Proof. `lh ◁ X1` is the counit `K` followed by `P` (the zigzag, one exchange); then `K` passes the pentagon and the square (one
exchange), and `P ; P⁻¹` cancels. -/
theorem tetraRightBackPre_viaC_inner_abs {C : Type u} [Bicategory.{w, v} C] {O₁ O₂ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ : C}
    {lh : O₁ ⟶ O₂} {la : O₂ ⟶ O₁} {v1 : O₁ ⟶ O₄} {v2 : O₄ ⟶ O₅} {v3 : O₅ ⟶ O₆} {t' : O₆ ⟶ O₇} {ls : O₁ ⟶ O₈} {k' : O₈ ⟶ O₆} {lt : O₈ ⟶ O₉} {k : O₉ ⟶ O₇} {c : O₂ ⟶ O₇} {lm : O₂ ⟶ O₁₀} {ln : O₁₀ ⟶ O₉} {lmn : O₂ ⟶ O₉}
    {chi : c ≅ la ≫ v1 ≫ v2 ≫ v3 ≫ t'} {pent : v1 ≫ v2 ≫ v3 ≅ ls ≫ k'} {G : k' ≫ t' ≅ lt ≫ k} {X1 : la ≫ ls ≫ lt ≅ lm ≫ ln} {gam : c ≅ lm ≫ ln ≫ k} {mid : lh ≫ c ≅ ls ≫ k' ≫ t'} {P : ls ≫ lt ≅ lh ≫ lm ≫ ln} {Q : ls ≫ lt ⟶ lh ≫ lmn} {Z : lmn ⟶ lm ≫ ln} (U : 𝟙 O₂ ≅ la ≫ lh) (K : lh ≫ la ≅ 𝟙 O₁)
    (hγ : gam.hom = chi.hom ⊗≫ la ◁ pent.hom ▷ t' ⊗≫ (la ≫ ls) ◁ G.hom ⊗≫ X1.hom ▷ k ⊗≫ 𝟙 _)
    (hM : mid.hom = lh ◁ chi.hom ⊗≫ K.hom ▷ (v1 ≫ v2 ≫ v3 ≫ t') ⊗≫ pent.hom ▷ t' ⊗≫ 𝟙 _)
    (hX1 : X1.hom = 𝟙 _ ⊗≫ la ◁ Q ⊗≫ U.inv ▷ lmn ⊗≫ Z ⊗≫ 𝟙 _) (hP : P.hom = Q ≫ lh ◁ Z)
    (tri : lh ◁ U.hom ≫ (α_ lh la lh).inv ≫ K.hom ▷ lh = (ρ_ lh).hom ≫ (λ_ lh).inv) :
    lh ◁ gam.hom ≫ lh ◁ (α_ lm ln k).inv ≫ (α_ lh (lm ≫ ln) k).inv ≫ P.inv ▷ k ≫ (α_ ls lt k).hom = mid.hom ≫ ls ◁ G.hom := by
  have tri' : lh ◁ U.inv = (α_ lh la lh).inv ≫ K.hom ▷ lh ≫ (λ_ lh).hom ≫ (ρ_ lh).inv := by
    have h := congrArg (fun x => lh ◁ U.inv ≫ x ≫ (λ_ lh).hom ≫ (ρ_ lh).inv) tri
    simpa only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
  have hX : (lh ◁ X1.hom : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) = (𝟙 _ ⊗≫ K.hom ▷ (ls ≫ lt) ⊗≫ P.hom ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) := by
    rw [hX1, hP]
    calc (lh ◁ (𝟙 _ ⊗≫ la ◁ Q ⊗≫ U.inv ▷ lmn ⊗≫ Z ⊗≫ 𝟙 _) : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln)
        = (𝟙 _ ⊗≫ (lh ≫ la) ◁ Q ⊗≫ (lh ◁ U.inv) ▷ lmn ⊗≫ lh ◁ Z ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) := by bicategory
      _ = (𝟙 _ ⊗≫ (lh ≫ la) ◁ Q ⊗≫ ((α_ lh la lh).inv ≫ K.hom ▷ lh ≫ (λ_ lh).hom ≫ (ρ_ lh).inv) ▷ lmn ⊗≫ lh ◁ Z ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) := by rw [tri']
      _ = (𝟙 _ ⊗≫ ((lh ≫ la) ◁ Q ≫ K.hom ▷ (lh ≫ lmn)) ⊗≫ lh ◁ Z ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) := by bicategory
      _ = (𝟙 _ ⊗≫ (K.hom ▷ (ls ≫ lt) ≫ 𝟙 O₁ ◁ Q) ⊗≫ lh ◁ Z ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) := by rw [whisker_exchange]
      _ = (𝟙 _ ⊗≫ K.hom ▷ (ls ≫ lt) ⊗≫ (Q ≫ lh ◁ Z) ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) := by bicategory
  calc lh ◁ gam.hom ≫ lh ◁ (α_ lm ln k).inv ≫ (α_ lh (lm ≫ ln) k).inv ≫ P.inv ▷ k ≫ (α_ ls lt k).hom
      = (lh ◁ chi.hom ⊗≫ (lh ≫ la) ◁ (𝟙 _ ⊗≫ pent.hom ▷ t' ⊗≫ ls ◁ G.hom ⊗≫ 𝟙 _ : v1 ≫ v2 ≫ v3 ≫ t' ⟶ ls ≫ lt ≫ k) ⊗≫ (lh ◁ X1.hom) ▷ k ⊗≫ P.inv ▷ k ⊗≫ 𝟙 _ : lh ≫ c ⟶ ls ≫ lt ≫ k) := by rw [hγ]; bicategory
    _ = (lh ◁ chi.hom ⊗≫ (lh ≫ la) ◁ (𝟙 _ ⊗≫ pent.hom ▷ t' ⊗≫ ls ◁ G.hom ⊗≫ 𝟙 _ : v1 ≫ v2 ≫ v3 ≫ t' ⟶ ls ≫ lt ≫ k) ⊗≫ (𝟙 _ ⊗≫ K.hom ▷ (ls ≫ lt) ⊗≫ P.hom ⊗≫ 𝟙 _ : lh ≫ la ≫ ls ≫ lt ⟶ lh ≫ lm ≫ ln) ▷ k ⊗≫ P.inv ▷ k ⊗≫ 𝟙 _ : lh ≫ c ⟶ ls ≫ lt ≫ k) := by rw [hX]
    _ = (lh ◁ chi.hom ⊗≫ ((lh ≫ la) ◁ (𝟙 _ ⊗≫ pent.hom ▷ t' ⊗≫ ls ◁ G.hom ⊗≫ 𝟙 _ : v1 ≫ v2 ≫ v3 ≫ t' ⟶ ls ≫ lt ≫ k) ≫ K.hom ▷ (ls ≫ lt ≫ k)) ⊗≫ (P.hom ≫ P.inv) ▷ k ⊗≫ 𝟙 _ : lh ≫ c ⟶ ls ≫ lt ≫ k) := by bicategory
    _ = (lh ◁ chi.hom ⊗≫ (K.hom ▷ (v1 ≫ v2 ≫ v3 ≫ t') ≫ 𝟙 O₁ ◁ (𝟙 _ ⊗≫ pent.hom ▷ t' ⊗≫ ls ◁ G.hom ⊗≫ 𝟙 _ : v1 ≫ v2 ≫ v3 ≫ t' ⟶ ls ≫ lt ≫ k)) ⊗≫ (P.hom ≫ P.inv) ▷ k ⊗≫ 𝟙 _ : lh ≫ c ⟶ ls ≫ lt ≫ k) := by rw [whisker_exchange]
    _ = (lh ◁ chi.hom ⊗≫ K.hom ▷ (v1 ≫ v2 ≫ v3 ≫ t') ⊗≫ pent.hom ▷ t' ⊗≫ 𝟙 _ : lh ≫ c ⟶ ls ≫ k' ≫ t') ≫ ls ◁ G.hom := by rw [Iso.hom_inv_id]; bicategory
    _ = mid.hom ≫ ls ◁ G.hom := by rw [← hM]

end AbsInner

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The internal cell of face C under `X ⊗ −`, letter by letter** (DAG node `lem_three_block_swaps_residue_tetra_right`, junction J5,
input (h1); generic letters). For `p : s ≫ t ≅ h ≫ m ≫ n` and a unit `η : 𝟙 ≅ a ≫ h`: the cell `a ◁ p ; η⁻¹ ▷ (m ≫ n)` under `X ⊗ −`,
between the tensorator of `(a, s, t)` and the inverse tensorator of `(m, n)`, is `X ⊗ p` between tensorators behind `X ⊗ a`, the
inverse of `whiskerLeftEquivUnit X η` on the letters `(X ⊗ a) ≫ (X ⊗ h)`, and the inverse tensorator of `(m, n)`.

Proof. The cell is `a ◁ p ≪≫ α⁻¹ ≪≫ η⁻¹ ▷ (m ≫ n) ≪≫ λ` (coherence); the step lemmas of `TensorChainLetters`; the adjacent tensorator
pairs cancel; coherence. -/
theorem tetraRightBackPre_viaC_internal_letters (X : B) {P Q R S T : B} {h : P ⟶ Q} {a : Q ⟶ P} {s : P ⟶ R} {t : R ⟶ S} {m : Q ⟶ T} {n : T ⟶ S}
    (p : s ≫ t ≅ h ≫ m ≫ n) (η : 𝟙 Q ≅ a ≫ h) :
    (tensorLeftComp₃ X a s t ≪≫ tensorLeftIso₁₁ X (Iso.refl (a ≫ s ≫ t) ≪⊗≫ whiskerLeftIso a p ≪⊗≫
          whiskerRightIso η.symm (m ≫ n) ≪⊗≫ Iso.refl (m ≫ n)) ≪≫ (tensorLeftComp X m n).symm).hom =
      𝟙 _ ⊗≫ (𝟙 X ⊗ₘ a) ◁ ((tensorLeftComp X s t).hom ≫ (tensorLeftIso₁₁ X p).hom ≫ (tensorLeftComp X h (m ≫ n)).inv) ⊗≫
        (whiskerLeftEquivUnit X η).inv ▷ (𝟙 X ⊗ₘ (m ≫ n)) ⊗≫ (tensorLeftComp X m n).inv ⊗≫ 𝟙 _ := by
  have hθ : (Iso.refl (a ≫ s ≫ t) ≪⊗≫ whiskerLeftIso a p ≪⊗≫ whiskerRightIso η.symm (m ≫ n) ≪⊗≫ Iso.refl (m ≫ n)) =
      whiskerLeftIso a p ≪≫ (α_ a h (m ≫ n)).symm ≪≫ whiskerRightIso η.symm (m ≫ n) ≪≫ λ_ (m ≫ n) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [hθ]
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_leftUnitor, tensorLeftIso₁₁_associator, whiskerLeftEquivUnit_eq_tensorLeftIso₁₁, tensorLeftComp₃]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc]
  bicategory

/-- **The inner identity under `X ⊗ −`** (DAG node `lem_three_block_swaps_residue_tetra_right`, junction J5, input (h1); generic
letters). If, in the bicategory, the cell `γ` behind `lh` followed by `P⁻¹ ▷ k` is `M` followed by `ls ◁ G` (`hI`, with the associators
written out), then under `X ⊗ −`, between the tensorators of the two chains of the junction: `X ⊗ γ` behind `X ⊗ lh` with the inverse
tensorator of `(lm, ln, k)`, followed by `X ⊗ P⁻¹` between tensorators, is the tensorator of `(lh, c)`, `X ⊗ M`, the inverse tensorator of
`(ls, k', t')`, and behind `X ⊗ ls` the tensorator of `(k', t')`, `X ⊗ G`, the inverse tensorator of `(lt, k)`.

Proof. `tensorLeftIso₁₁ X` of both sides of `hI`; each side letter by letter (the step lemmas of `TensorChainLetters`: composition, the
two whiskerings, the associator), between the tensorator of `(lh, c)` and the tensorator of `(ls, lt, k)`; the tensorator pairs cancel. -/
theorem tetraRightBackPre_viaC_inner_under (X : B) {V₁ V₂ V₃ V₄ V₅ V₆ V₇ : B} {lh : V₁ ⟶ V₂} {c : V₂ ⟶ V₃} {lm : V₂ ⟶ V₄} {ln : V₄ ⟶ V₅} {k : V₅ ⟶ V₃}
    {ls : V₁ ⟶ V₆} {lt : V₆ ⟶ V₅} {k' : V₆ ⟶ V₇} {t' : V₇ ⟶ V₃}
    (γ : c ≅ lm ≫ ln ≫ k) (M : lh ≫ c ≅ ls ≫ k' ≫ t') (G : k' ≫ t' ≅ lt ≫ k) (P : ls ≫ lt ≅ lh ≫ lm ≫ ln)
    (hI : lh ◁ γ.hom ≫ lh ◁ (α_ lm ln k).inv ≫ (α_ lh (lm ≫ ln) k).inv ≫ P.inv ▷ k ≫ (α_ ls lt k).hom = M.hom ≫ ls ◁ G.hom) :
    (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ lh) ◁ ((tensorLeftIso₁₁ X γ).hom ≫ (tensorLeftComp₃ X lm ln k).symm.hom) ⊗≫
        (tensorLeftComp X ls lt ≪≫ tensorLeftIso₁₁ X P ≪≫ (tensorLeftComp₃ X lh lm ln).symm).inv ▷ (𝟙 X ⊗ₘ k) ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ lh) ≫ (𝟙 X ⊗ₘ c) ⟶ (𝟙 X ⊗ₘ ls) ≫ (𝟙 X ⊗ₘ lt) ≫ (𝟙 X ⊗ₘ k)) =
      𝟙 _ ⊗≫ ((tensorLeftComp X lh c).hom ≫ (tensorLeftIso₁₁ X M).hom ≫ (tensorLeftComp₃ X ls k' t').symm.hom) ⊗≫
        (𝟙 X ⊗ₘ ls) ◁ ((tensorLeftComp X k' t').hom ≫ (tensorLeftIso₁₁ X G).hom ≫ (tensorLeftComp X lt k).symm.hom) ⊗≫ 𝟙 _ := by
  have E : tensorLeftIso₁₁ X (whiskerLeftIso lh γ ≪≫ whiskerLeftIso lh (α_ lm ln k).symm ≪≫ (α_ lh (lm ≫ ln) k).symm ≪≫
      whiskerRightIso P.symm k ≪≫ α_ ls lt k) = tensorLeftIso₁₁ X (M ≪≫ whiskerLeftIso ls G) :=
    congrArg (tensorLeftIso₁₁ X) (Iso.ext hI)
  have hL : (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ lh) ◁ ((tensorLeftIso₁₁ X γ).hom ≫ (tensorLeftComp₃ X lm ln k).symm.hom) ⊗≫
        (tensorLeftComp X ls lt ≪≫ tensorLeftIso₁₁ X P ≪≫ (tensorLeftComp₃ X lh lm ln).symm).inv ▷ (𝟙 X ⊗ₘ k) ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ lh) ≫ (𝟙 X ⊗ₘ c) ⟶ (𝟙 X ⊗ₘ ls) ≫ (𝟙 X ⊗ₘ lt) ≫ (𝟙 X ⊗ₘ k)) =
      (𝟙 X ⊗ₘ lh) ◁ ((tensorLeftIso₁₁ X γ).hom ≫ (tensorLeftComp₃ X lm ln k).symm.hom) ≫
        (𝟙 X ⊗ₘ lh) ◁ (α_ (𝟙 X ⊗ₘ lm) (𝟙 X ⊗ₘ ln) (𝟙 X ⊗ₘ k)).inv ≫
        (α_ (𝟙 X ⊗ₘ lh) ((𝟙 X ⊗ₘ lm) ≫ (𝟙 X ⊗ₘ ln)) (𝟙 X ⊗ₘ k)).inv ≫
        (tensorLeftComp X ls lt ≪≫ tensorLeftIso₁₁ X P ≪≫ (tensorLeftComp₃ X lh lm ln).symm).inv ▷ (𝟙 X ⊗ₘ k) ≫
        (α_ (𝟙 X ⊗ₘ ls) (𝟙 X ⊗ₘ lt) (𝟙 X ⊗ₘ k)).hom := by
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Category.assoc]
    bicategory
  have hR : (𝟙 _ ⊗≫ ((tensorLeftComp X lh c).hom ≫ (tensorLeftIso₁₁ X M).hom ≫ (tensorLeftComp₃ X ls k' t').symm.hom) ⊗≫
        (𝟙 X ⊗ₘ ls) ◁ ((tensorLeftComp X k' t').hom ≫ (tensorLeftIso₁₁ X G).hom ≫ (tensorLeftComp X lt k).symm.hom) ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ lh) ≫ (𝟙 X ⊗ₘ c) ⟶ (𝟙 X ⊗ₘ ls) ≫ (𝟙 X ⊗ₘ lt) ≫ (𝟙 X ⊗ₘ k)) =
      ((tensorLeftComp X lh c).hom ≫ (tensorLeftIso₁₁ X M).hom ≫ (tensorLeftComp₃ X ls k' t').symm.hom) ≫
        (𝟙 X ⊗ₘ ls) ◁ ((tensorLeftComp X k' t').hom ≫ (tensorLeftIso₁₁ X G).hom ≫ (tensorLeftComp X lt k).symm.hom) := by
    simp only [Iso.symm_hom, Category.assoc]
    bicategory
  rw [hL, hR, ← cancel_epi (tensorLeftComp X lh c).inv, ← cancel_mono (tensorLeftComp₃ X ls lt k).hom]
  have E' := congrArg Iso.hom E
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_associator] at E'
  simp only [tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc] at E' ⊢
  rw [← E']
  bicategory

/-- **The inner identity of junction J5 at the letters of T2** (DAG node `lem_three_block_swaps_residue_tetra_right`, junction J5,
input (h1)): in the bicategory, `tetraRightFaceCBot Z' Z X' X Y'` behind `U_Z' ⊗ a•_{Bz,X,Y'}`, followed by the inverse of the pentagon
`pentVar₂ Z X' X Y'` under `U_Z' ⊗ −` (between tensorators), is `tetraRightMidStrand` followed by the square `g3` of face C behind
`U_Z' ⊗ a_{Z,X',Bx}` (associators written out).

Proof. The abstract inner identity `tetraRightBackPre_viaC_inner_abs` at `chiSimp Z' Z X' X Y'`, `pentagonCell Z' Z X' Bx`, the unit and counit of
`a ⊣ a•` at `(Bz,X,Y')` under `U_Z' ⊗ −`: the two cells unfolded (coherence), the internal cell of face C letter by letter
(`tetraRightBackPre_viaC_internal_letters`), the right zigzag `whiskerLeftEquiv_assocUnit_assocCounit_right` (`AssocEquivTriangles`). -/
theorem tetraRightBackPre_viaC_inner_faces (X X' Y' Z Z' : B) :
    (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ◁ (tetraRightFaceCBot Z' Z X' X Y').hom ≫
        (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ◁ (α_ (𝟙 Z' ⊗ₘ (assoc Z X' X ⊗ₘ 𝟙 Y')) (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ X) Y')
          (assocInv Z' Z ((X' ⊗ X) ⊗ Y'))).inv ≫
        (α_ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ((𝟙 Z' ⊗ₘ (assoc Z X' X ⊗ₘ 𝟙 Y')) ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ X) Y'))
          (assocInv Z' Z ((X' ⊗ X) ⊗ Y'))).inv ≫
        (tensorLeftComp Z' (assoc Z X' (X ⊗ Y')) (𝟙 Z ⊗ₘ assocInv X' X Y') ≪≫ tensorLeftIso₁₁ Z' (pentVar₂ Z X' X Y') ≪≫
          (tensorLeftComp₃ Z' (assocInv (Z ⊗ X') X Y') (assoc Z X' X ⊗ₘ 𝟙 Y') (assoc Z (X' ⊗ X) Y')).symm).inv ▷
          assocInv Z' Z ((X' ⊗ X) ⊗ Y') ≫
        (α_ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assocInv X' X Y')) (assocInv Z' Z ((X' ⊗ X) ⊗ Y'))).hom =
      (tetraRightMidStrand X X' Y' Z Z').hom ≫ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ◁
        (whiskerLeftIso (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) (tensorIdLeft Z' Z (assocInv X' X Y')).symm ≪≫
          (assocInvNat (𝟙 Z') (𝟙 Z) (assocInv X' X Y')).symm).hom := by
  refine tetraRightBackPre_viaC_inner_abs (chi := chiSimp Z' Z X' X Y') (pent := pentagonCell Z' Z X' (X ⊗ Y'))
    (whiskerLeftEquivUnit Z' (assocUnit (Z ⊗ X') X Y')) (whiskerLeftEquivCounit Z' (assocCounit (Z ⊗ X') X Y')) ?_ ?_
    (tetraRightBackPre_viaC_internal_letters Z' (pentVar₂ Z X' X Y') (assocUnit (Z ⊗ X') X Y')) ?_
    (whiskerLeftEquiv_assocUnit_assocCounit_right Z' (Z ⊗ X') X Y')
  · simp only [tetraRightFaceCBot, tensorLeftIso₁₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [tetraRightMidStrand, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]

/-- **The triangle of an adjoint pair under `X ⊗ −`, behind a pentagon** (DAG node `lem_three_block_swaps_residue_tetra_right`,
junction J5, input (h2); generic letters). For `p : s ≫ t ≅ h ≫ m ≫ n`, a unit `η : 𝟙 ≅ n ≫ n'` and a counit `ε : n' ≫ n ≅ 𝟙` whose
images under `X ⊗ −` satisfy the left zigzag (`tri`): the cell `X ⊗ ((h ≫ m) ◁ η ; p⁻¹ ▷ n')` between the tensorator of `(h, m)` and the
inverse tensorator of `(s, t, n')`, followed by `whiskerLeftEquivCounit X ε`, is `X ⊗ p⁻¹` between tensorators.

Proof. The cell is `h ◁ (ρ⁻¹ ≪≫ m ◁ η ≪≫ α⁻¹) ≪≫ α⁻¹ ≪≫ p⁻¹ ▷ n' ≪≫ α` (coherence); by the step lemmas of `TensorChainLetters` its image
is `whiskerLeftEquivUnit X η` behind `(X ⊗ h) ≫ (X ⊗ m)` followed by `X ⊗ p⁻¹` between tensorators (the adjacent tensorator pairs
cancel); the counit passes `X ⊗ p⁻¹` (one exchange) and the zigzag closes. -/
theorem tetraRightBackPre_viaC_triangle_letters (X : B) {P Q T S R : B} {h : P ⟶ Q} {m : Q ⟶ T} {n : T ⟶ S} {n' : S ⟶ T} {s : P ⟶ R} {t : R ⟶ S}
    (p : s ≫ t ≅ h ≫ m ≫ n) (η : 𝟙 T ≅ n ≫ n') (ε : n' ≫ n ≅ 𝟙 S)
    (tri : (whiskerLeftEquivUnit X η).hom ▷ (𝟙 X ⊗ₘ n) ≫ (α_ (𝟙 X ⊗ₘ n) (𝟙 X ⊗ₘ n') (𝟙 X ⊗ₘ n)).hom ≫
        (𝟙 X ⊗ₘ n) ◁ (whiskerLeftEquivCounit X ε).hom = (λ_ (𝟙 X ⊗ₘ n)).hom ≫ (ρ_ (𝟙 X ⊗ₘ n)).inv) :
    (𝟙 _ ⊗≫ ((tensorLeftComp X h m).hom ≫ (tensorLeftIso₁₁ X (Iso.refl (s ≫ t ≫ n') ≪⊗≫ whiskerRightIso p n' ≪⊗≫
            whiskerLeftIso (h ≫ m) η.symm ≪⊗≫ Iso.refl (h ≫ m)).symm).hom ≫ (tensorLeftComp₃ X s t n').symm.hom) ▷ (𝟙 X ⊗ₘ n) ⊗≫
        ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) ◁ (whiskerLeftEquivCounit X ε).hom ⊗≫ 𝟙 _ :
        (𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ n) ⟶ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) =
      (tensorLeftComp X s t ≪≫ tensorLeftIso₁₁ X p ≪≫ (tensorLeftComp₃ X h m n).symm).inv := by
  have e1 : tensorLeftComp X h m ≪≫ tensorLeftIso₁₁ X (Iso.refl (s ≫ t ≫ n') ≪⊗≫ whiskerRightIso p n' ≪⊗≫
        whiskerLeftIso (h ≫ m) η.symm ≪⊗≫ Iso.refl (h ≫ m)).symm ≪≫ (tensorLeftComp₃ X s t n').symm =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m)) (whiskerLeftEquivUnit X η) ≪⊗≫
        whiskerRightIso (tensorLeftComp₃ X h m n ≪≫ tensorLeftIso₁₁ X p.symm ≪≫ (tensorLeftComp X s t).symm) (𝟙 X ⊗ₘ n') ≪⊗≫
        Iso.refl _ : (𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m) ≅ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ n')) := by
    have hθ : (Iso.refl (s ≫ t ≫ n') ≪⊗≫ whiskerRightIso p n' ≪⊗≫ whiskerLeftIso (h ≫ m) η.symm ≪⊗≫ Iso.refl (h ≫ m)).symm =
        whiskerLeftIso h ((ρ_ m).symm ≪≫ whiskerLeftIso m η ≪≫ (α_ m n n').symm) ≪≫ (α_ h (m ≫ n) n').symm ≪≫
          whiskerRightIso p.symm n' ≪≫ α_ s t n' := by
      ext
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory
    rw [hθ]
    simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
      tensorLeftIso₁₁_rightUnitor, tensorLeftIso₁₁_associator, whiskerLeftEquivUnit_eq_tensorLeftIso₁₁, tensorLeftComp₃]
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv, Category.comp_id]
    bicategory
  have e1' : (tensorLeftComp X h m).hom ≫ (tensorLeftIso₁₁ X (Iso.refl (s ≫ t ≫ n') ≪⊗≫ whiskerRightIso p n' ≪⊗≫
        whiskerLeftIso (h ≫ m) η.symm ≪⊗≫ Iso.refl (h ≫ m)).symm).hom ≫ (tensorLeftComp₃ X s t n').symm.hom = _ :=
    congrArg Iso.hom e1
  have hc : (tensorLeftComp X s t ≪≫ tensorLeftIso₁₁ X p ≪≫ (tensorLeftComp₃ X h m n).symm).inv =
      (tensorLeftComp₃ X h m n ≪≫ tensorLeftIso₁₁ X p.symm ≪≫ (tensorLeftComp X s t).symm).hom := by
    simp only [tensorLeftIso₁₁_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [e1', hc]
  generalize tensorLeftComp₃ X h m n ≪≫ tensorLeftIso₁₁ X p.symm ≪≫ (tensorLeftComp X s t).symm = c
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = (𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m)) ◁ (whiskerLeftEquivUnit X η).hom ▷ (𝟙 X ⊗ₘ n) ⊗≫
          (c.hom ▷ ((𝟙 X ⊗ₘ n') ≫ (𝟙 X ⊗ₘ n)) ≫ ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) ◁ (whiskerLeftEquivCounit X ε).hom) ⊗≫ 𝟙 _ :
          (𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ n) ⟶ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) := by bicategory
    _ = (𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m)) ◁ (whiskerLeftEquivUnit X η).hom ▷ (𝟙 X ⊗ₘ n) ⊗≫
          (((𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ n)) ◁ (whiskerLeftEquivCounit X ε).hom ≫ c.hom ▷ 𝟙 _) ⊗≫ 𝟙 _ :
          (𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ n) ⟶ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ h) ≫ (𝟙 X ⊗ₘ m)) ◁ ((whiskerLeftEquivUnit X η).hom ▷ (𝟙 X ⊗ₘ n) ≫
          (α_ (𝟙 X ⊗ₘ n) (𝟙 X ⊗ₘ n') (𝟙 X ⊗ₘ n)).hom ≫ (𝟙 X ⊗ₘ n) ◁ (whiskerLeftEquivCounit X ε).hom) ⊗≫ c.hom := by bicategory
    _ = _ := by rw [tri]; bicategory

end Cattrace.BraidedMonoidalBicategory
