import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters

/-!
# The right tetrahedron T2 of (Σ), region B3a: a unit under `− ⊗ U_W` meets the whiskered counit

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part of `TetraRight/BackSidesMid` (G2 hand t2; this part: G1 hand GA on loan, 2026-12-02).
Generic in the letters; no letter of the residue enters. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the statement is the agent's.

Step (3) of region B3a (`tetraRightBackBot_eq_mid`, `TetraRight/BackSidesMid`), behind the braiding `b_{Ez,·}`: the two units
`η' : 𝟙 ≅ k ⊙ k'` and `η : 𝟙 ≅ a ⊙ a'` that open a letter `s` to `k ⊙ (k' ⊙ s ⊙ a) ⊙ a'` come out of the braiding under `− ⊗ U_W`; the
three letters are split by the tensorator, and the last one, `a' ⊗ U_W`, meets the letter `a ⊗ U_W` of the frame in the whiskered counit
`ε ⊗ U_W`. `tensorRight_units_counit_triangle`: what is left is the unit `η'` alone under `− ⊗ U_W`, on the merged letter `(s ⊙ a) ⊗ U_W`,
between two tensorators — the triangle identity `η ▷ a ≫ α ≫ a ◁ ε = λ ≫ ρ⁻¹` of the equivalence `a` (a hypothesis), carried under
`− ⊗ U_W` by the step lemmas of `tensorRightIso₁₁` (`Weak/ThreeBlockXiAssoc/TensorChainLetters`: composition, whiskerings, associator,
right unitor; the whiskered counit by its definition). Binder `[BraidedMonoidalBicategoryStructWeak B]` (that of `tensorRightIso₁₁`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **Two units under `− ⊗ U_W` against the whiskered counit.** On `(s ⊗ W) ⊙ (a ⊗ W)`: the two units `η'`, `η` under `− ⊗ U_W`
(`s ≅ k ⊙ (k' ⊙ s ⊙ a) ⊙ a'`), the tensorator splitting the three letters, and the whiskered counit `ε ⊗ U_W` on `(a' ⊗ W) ⊙ (a ⊗ W)`,
are the tensorator merging `(s ⊗ W) ⊙ (a ⊗ W)`, the unit `η'` under `− ⊗ U_W` and the tensorator splitting `k ⊙ (k' ⊙ s ⊙ a)`. The
triangle identity `tri` of `(η, ε)`. -/
theorem tensorRight_units_counit_triangle {P P' Q R : B} (s : P ⟶ Q) {a : Q ⟶ R} {a' : R ⟶ Q} {k : P ⟶ P'} {k' : P' ⟶ P}
    (η : 𝟙 Q ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 R)
    (tri : η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom = (λ_ a).hom ≫ (ρ_ a).inv)
    (η' : 𝟙 P ≅ k ≫ k') (W : B) :
    𝟙 ((s ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W)) ⊗≫
        (tensorRightIso₁₁ (Iso.refl s ≪⊗≫ whiskerRightIso η' s ≪⊗≫ whiskerLeftIso (k ≫ k' ≫ s) η ≪⊗≫
          Iso.refl (k ≫ (k' ≫ s ≫ a) ≫ a')) W).hom ▷ (a ⊗ₘ 𝟙 W) ⊗≫
        (tensorRightComp₃ k (k' ≫ s ≫ a) a' W).inv ▷ (a ⊗ₘ 𝟙 W) ⊗≫
        ((k ⊗ₘ 𝟙 W) ≫ ((k' ≫ s ≫ a) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit ε W).hom ⊗≫
        𝟙 ((k ⊗ₘ 𝟙 W) ≫ ((k' ≫ s ≫ a) ⊗ₘ 𝟙 W)) =
      𝟙 ((s ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W)) ⊗≫
        (tensorRightComp s a W).hom ⊗≫
        (tensorRightIso₁₁ (Iso.refl (s ≫ a) ≪⊗≫ whiskerRightIso η' (s ≫ a) ≪⊗≫ Iso.refl (k ≫ k' ≫ s ≫ a)) W).hom ⊗≫
        (tensorRightComp k (k' ≫ s ≫ a) W).inv ⊗≫
        𝟙 ((k ⊗ₘ 𝟙 W) ≫ ((k' ≫ s ≫ a) ⊗ₘ 𝟙 W)) := by
  have hc : ∀ {x y : B} {f g h i : x ⟶ y} [BicategoricalCoherence g h] (e₁ : f ≅ g) (e₂ : h ≅ i),
      (e₁ ≪⊗≫ e₂).hom = e₁.hom ⊗≫ e₂.hom := fun _ _ => rfl
  -- the two units, and the one unit, as 2-isomorphisms of `B`
  obtain ⟨U, hU⟩ : ∃ U : s ≅ k ≫ (k' ≫ s ≫ a) ≫ a', U = Iso.refl s ≪⊗≫ whiskerRightIso η' s ≪⊗≫ whiskerLeftIso (k ≫ k' ≫ s) η ≪⊗≫
      Iso.refl (k ≫ (k' ≫ s ≫ a) ≫ a') := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : s ≫ a ≅ k ≫ k' ≫ s ≫ a, V = Iso.refl (s ≫ a) ≪⊗≫ whiskerRightIso η' (s ≫ a) ≪⊗≫ Iso.refl (k ≫ k' ≫ s ≫ a) :=
    ⟨_, rfl⟩
  rw [← hU, ← hV]
  -- the triangle identity in `B`: the one unit is the two units closed by the counit
  have hK : V = whiskerRightIso U a ≪≫ α_ k ((k' ≫ s ≫ a) ≫ a') a ≪≫ whiskerLeftIso k (α_ (k' ≫ s ≫ a) a' a) ≪≫
      whiskerLeftIso k (whiskerLeftIso (k' ≫ s ≫ a) ε) ≪≫ whiskerLeftIso k (ρ_ (k' ≫ s ≫ a)) := by
    ext
    simp only [hU, hV, hc, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    symm
    calc _ = 𝟙 _ ⊗≫ η'.hom ▷ (s ≫ a) ⊗≫ (k ≫ k' ≫ s) ◁ (η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [tri]
          bicategory
  -- the same under `− ⊗ U_W`
  have hT : (tensorRightComp s a W).hom ≫ (tensorRightIso₁₁ V W).hom ≫ (tensorRightComp k (k' ≫ s ≫ a) W).inv =
      𝟙 ((s ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W)) ⊗≫
        (tensorRightIso₁₁ U W).hom ▷ (a ⊗ₘ 𝟙 W) ⊗≫
        (tensorRightComp₃ k (k' ≫ s ≫ a) a' W).inv ▷ (a ⊗ₘ 𝟙 W) ⊗≫
        ((k ⊗ₘ 𝟙 W) ≫ ((k' ≫ s ≫ a) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit ε W).hom ⊗≫
        𝟙 ((k ⊗ₘ 𝟙 W) ≫ ((k' ≫ s ≫ a) ⊗ₘ 𝟙 W)) := by
    rw [hK]
    simp only [tensorRightIso₁₁_trans_weak, tensorRightIso₁₁_whiskerRightIso, tensorRightIso₁₁_associator,
      tensorRightIso₁₁_whiskerLeftIso, tensorRightIso₁₁_rightUnitor, whiskerRightEquivCounit_eq_tensorRightIso₁₁, tensorRightComp₃,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
    bicategory
  rw [← hT]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
