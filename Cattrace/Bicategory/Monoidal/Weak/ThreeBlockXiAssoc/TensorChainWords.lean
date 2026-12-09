import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters

/-!
# `X ⊗ (a small chain)` letter by letter: three words of units and counits

Generic module of brick TΞ (`lem_three_block_xi_lower_normal_form`; G3 hand TT for G2, 2026-12-02), second after `TensorChainLetters`
(the step lemmas (F1)–(F4), which it cites). The three small functoriality bridges of the brick (`xiTgtFrameL_eq`, `xiSrcFrameR_eq`,
`xiTgtFrameR_eq`: `SquareTgt`, `SquareSrc`) each say that `tensorLeftIso₁₁ X θ`, for a chain `θ` of two or three whiskered units and
counits, is the chain of the whiskered units and counits `whiskerLeftEquivUnit X −`, `whiskerLeftEquivCounit X −` on the letters
`X ⊗ −`, between tensorators. Here are these statements on GENERIC letters, one per bridge:

* `tensorLeftIso₁₁_nestedCaps_letters`: `ε⁻¹` followed by `a' ◁ ν⁻¹ ▷ a`, from the identity (the tail of `xiNFTgt`);
* `tensorLeftIso₁₁_unitThenCap_letters`: a counit `ν` closed and reopened, then `b ◁ η ▷ b'` and `− ◁ ε⁻¹` (the tail of `xiNFSrc`
  followed by `X ⊗ xiTurnFr`);
* `tensorLeftIso₁₁_innerCounit_letters`: `(p ≫ q) ◁ ε ▷ (t ≫ u)` on a word that the tensorators have merged in two groups (the tail of
  `xiEndTgt` followed by `X ⊗ xiTurnCu`), from its one-letter form `tensorLeftIso₁₁_innerCounit_letters₁`.

One proof pattern. The chain `θ` is written with the associators and unitors of the bicategory made explicit, in right-nested form
with single-letter whiskerings (so that every pair tensorator / inverse tensorator that the step lemmas produce is adjacent); the step
lemmas of `TensorChainLetters` turn `tensorLeftIso₁₁ X θ` into cells between tensorators; the tensorator pairs cancel (`simp only`);
what is left is coherence of the bicategory (`bicategory`). No axiom of the braiding is used; the class is the one of the definition
of `tensorLeftIso₁₁`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **`X ⊗ (two nested caps)` letter by letter** (DAG node `lem_three_block_xi_lower_target_frame`, step "bridges", generic form of
`xiTgtFrameL_eq`). For 2-isomorphisms `ε : a' ≫ a ≅ 𝟙` and `ν : b ≫ b' ≅ 𝟙`: the unit constraint `tensor.mapId⁻¹` followed by
`X ⊗ (ε⁻¹ ; a' ◁ ν⁻¹ ▷ a)` is `(whiskerLeftEquivCounit X ε)⁻¹`, then `(whiskerLeftEquivCounit X ν)⁻¹` between the letters `X ⊗ a'` and
`X ⊗ a`, then the tensorators that merge the four letters `X ⊗ a'`, `X ⊗ b`, `X ⊗ b'`, `X ⊗ a`.

Proof. The chain is `ε⁻¹ ≪≫ a' ◁ (λ⁻¹ ≪≫ ν⁻¹ ▷ a ≪≫ α)` (coherence). The step lemmas of `TensorChainLetters` (composition, the two
whiskerings, the left unitor, the associator, the counit) turn its image under `X ⊗ −` into cells between tensorators; the adjacent
tensorator pairs cancel; coherence. -/
theorem tensorLeftIso₁₁_nestedCaps_letters (X : B) {P Q R : B} {a' : P ⟶ Q} {a : Q ⟶ P} {b : Q ⟶ R} {b' : R ⟶ Q}
    (ε : a' ≫ a ≅ 𝟙 P) (ν : b ≫ b' ≅ 𝟙 Q) :
    ((tensorFun B).mapId (X, P)).symm ≪≫ tensorLeftIso₁₁ X
        (Iso.refl _ ≪⊗≫ ε.symm ≪⊗≫ whiskerLeftIso a' (whiskerRightIso ν.symm a) ≪⊗≫ Iso.refl _ : 𝟙 P ≅ a' ≫ b ≫ b' ≫ a) =
      (Iso.refl _ ≪⊗≫ (whiskerLeftEquivCounit X ε).symm ≪⊗≫
        whiskerLeftIso (𝟙 X ⊗ₘ a') (whiskerRightIso (whiskerLeftEquivCounit X ν).symm (𝟙 X ⊗ₘ a)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b)) (tensorLeftComp X b' a) ≪⊗≫
        tensorLeftComp₃ X a' b (b' ≫ a) ≪⊗≫ Iso.refl _ : 𝟙 (X ⊗ P) ≅ 𝟙 X ⊗ₘ (a' ≫ b ≫ b' ≫ a)) := by
  have hθ : (Iso.refl _ ≪⊗≫ ε.symm ≪⊗≫ whiskerLeftIso a' (whiskerRightIso ν.symm a) ≪⊗≫ Iso.refl _ : 𝟙 P ≅ a' ≫ b ≫ b' ≫ a) =
      ε.symm ≪≫ whiskerLeftIso a' ((λ_ a).symm ≪≫ whiskerRightIso ν.symm a ≪≫ α_ b b' a) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [hθ]
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_leftUnitor, tensorLeftIso₁₁_associator, whiskerLeftEquivCounit_eq_tensorLeftIso₁₁, tensorLeftComp₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc]
  bicategory

/-- **`X ⊗ (a counit closed and reopened, a unit inside, a cap behind)` letter by letter** (DAG node
`lem_three_block_xi_lower_source_frame`, step "bridges", generic form of `xiSrcFrameR_eq`). For 2-isomorphisms `ν : b ≫ b' ≅ 𝟙`,
`η : 𝟙 ≅ a ≫ a'`, `ε : e' ≫ e ≅ 𝟙`: the whiskered counit `whiskerLeftEquivCounit X ν`, the unit constraint `tensor.mapId⁻¹`,
`X ⊗ ν⁻¹` and `X ⊗ (b ◁ η ▷ b' ; − ◁ ε⁻¹)` compose to `whiskerLeftEquivUnit X η` between the letters `X ⊗ b` and `X ⊗ b'`, then
`(whiskerLeftEquivCounit X ε)⁻¹` behind them, then the tensorators that merge `X ⊗ a'`, `X ⊗ b'`, `X ⊗ e'`, then that letter with
`X ⊗ e`, then `X ⊗ b`, `X ⊗ a` and the rest.

Proof. The chain is `b ◁ (λ⁻¹ ≪≫ η ▷ b' ≪≫ α ≪≫ a ◁ (a' ◁ (ρ⁻¹ ≪≫ b' ◁ ε⁻¹ ≪≫ α⁻¹) ≪≫ α⁻¹))` (coherence). The step lemmas of
`TensorChainLetters` turn its image under `X ⊗ −` into cells between tensorators; `whiskerLeftEquivCounit X ν` is the tensorator of
`(b, b')`, `X ⊗ ν` and the unit constraint, which cancel against `tensor.mapId⁻¹` and `X ⊗ ν⁻¹`; the adjacent tensorator pairs
cancel; coherence. -/
theorem tensorLeftIso₁₁_unitThenCap_letters (X : B) {P Q R S : B} {b : P ⟶ Q} {b' : Q ⟶ P} (ν : b ≫ b' ≅ 𝟙 P) {a : Q ⟶ R}
    {a' : R ⟶ Q} (η : 𝟙 Q ≅ a ≫ a') {e' : P ⟶ S} {e : S ⟶ P} (ε : e' ≫ e ≅ 𝟙 P) :
    whiskerLeftEquivCounit X ν ≪≫ ((tensorFun B).mapId (X, P)).symm ≪≫ tensorLeftIso₁₁ X ν.symm ≪≫ tensorLeftIso₁₁ X
        (Iso.refl _ ≪⊗≫ whiskerLeftIso b (whiskerRightIso η b') ≪⊗≫ whiskerLeftIso (b ≫ a ≫ a' ≫ b') ε.symm ≪⊗≫ Iso.refl _ :
          b ≫ b' ≅ b ≫ a ≫ (a' ≫ b' ≫ e') ≫ e) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ b) (whiskerRightIso (whiskerLeftEquivUnit X η) (𝟙 X ⊗ₘ b')) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b')) (whiskerLeftEquivCounit X ε).symm ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ a)) (whiskerRightIso (tensorLeftComp₃ X a' b' e') (𝟙 X ⊗ₘ e)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ a)) (tensorLeftComp X (a' ≫ b' ≫ e') e) ≪⊗≫
        tensorLeftComp₃ X b a ((a' ≫ b' ≫ e') ≫ e) ≪⊗≫ Iso.refl _ :
        (𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ b') ≅ 𝟙 X ⊗ₘ (b ≫ a ≫ (a' ≫ b' ≫ e') ≫ e)) := by
  have hθ : (Iso.refl _ ≪⊗≫ whiskerLeftIso b (whiskerRightIso η b') ≪⊗≫ whiskerLeftIso (b ≫ a ≫ a' ≫ b') ε.symm ≪⊗≫ Iso.refl _ :
        b ≫ b' ≅ b ≫ a ≫ (a' ≫ b' ≫ e') ≫ e) =
      whiskerLeftIso b ((λ_ b').symm ≪≫ whiskerRightIso η b' ≪≫ α_ a a' b' ≪≫
        whiskerLeftIso a (whiskerLeftIso a' ((ρ_ b').symm ≪≫ whiskerLeftIso b' ε.symm ≪≫ (α_ b' e' e).symm) ≪≫
          (α_ a' (b' ≫ e') e).symm)) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [hθ]
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_leftUnitor, tensorLeftIso₁₁_rightUnitor, tensorLeftIso₁₁_associator, whiskerLeftEquivCounit_eq_tensorLeftIso₁₁,
    whiskerLeftEquivUnit_eq_tensorLeftIso₁₁, tensorLeftComp₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  bicategory

/-- **`X ⊗ (a counit inside a merged word)` letter by letter, one letter behind** (DAG node `lem_three_block_xi_lower_target_frame`,
step "bridges"; the one-letter form of `tensorLeftIso₁₁_innerCounit_letters`). For a 2-isomorphism `ε : r ≫ s ≅ 𝟙` and letters `p`, `q`
in front, `v` behind: the tensorators that merge `X ⊗ s`, `X ⊗ v` and then `X ⊗ (p ≫ q ≫ r)` with the result, followed by
`X ⊗ ((p ≫ q) ◁ ε ▷ v)`, are the inverse tensorator that splits `X ⊗ (p ≫ q ≫ r)` into its three letters, `whiskerLeftEquivCounit X ε`
on the letters `(X ⊗ r) ≫ (X ⊗ s)`, and the tensorator that merges `X ⊗ p`, `X ⊗ q`, `X ⊗ v`.

The cell `(p ≫ q) ◁ ε ▷ v` is written here with the associators and the right unitor of the bicategory made explicit (no coherence
instance occurs in it), so that the statement can be used at a composite `v`.

Proof. The step lemmas of `TensorChainLetters` (composition, the two whiskerings, the associator, the right unitor, the counit) turn
the image under `X ⊗ −` into cells between tensorators; the adjacent tensorator pairs cancel; coherence. -/
theorem tensorLeftIso₁₁_innerCounit_letters₁ (X : B) {P₀ P₁ P₂ P₃ P₄ : B} (p : P₀ ⟶ P₁) (q : P₁ ⟶ P₂) {r : P₂ ⟶ P₃}
    {s : P₃ ⟶ P₂} (ε : r ≫ s ≅ 𝟙 P₂) (v : P₂ ⟶ P₄) :
    whiskerLeftIso (𝟙 X ⊗ₘ (p ≫ q ≫ r)) (tensorLeftComp X s v) ≪≫ tensorLeftComp X (p ≫ q ≫ r) (s ≫ v) ≪≫ tensorLeftIso₁₁ X
        ((α_ (p ≫ q ≫ r) s v).symm ≪≫
          whiskerRightIso (α_ p (q ≫ r) s ≪≫ whiskerLeftIso p (α_ q r s ≪≫ whiskerLeftIso q ε ≪≫ ρ_ q)) v ≪≫ α_ p q v) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorLeftComp₃ X p q r).symm ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ v)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) (whiskerRightIso (whiskerLeftEquivCounit X ε) (𝟙 X ⊗ₘ v)) ≪⊗≫
        tensorLeftComp₃ X p q v ≪⊗≫ Iso.refl _ :
        (𝟙 X ⊗ₘ (p ≫ q ≫ r)) ≫ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ v) ≅ 𝟙 X ⊗ₘ (p ≫ q ≫ v)) := by
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_rightUnitor, tensorLeftIso₁₁_associator, whiskerLeftEquivCounit_eq_tensorLeftIso₁₁, tensorLeftComp₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  bicategory

/-- **`X ⊗ (a counit inside a merged word)` letter by letter** (DAG node `lem_three_block_xi_lower_target_frame`, step "bridges",
generic form of `xiTgtFrameR_eq`). For a 2-isomorphism `ε : r ≫ s ≅ 𝟙` and letters `p`, `q` in front, `t`, `u` behind: the
tensorators that merge `X ⊗ s`, `X ⊗ t`, `X ⊗ u` and then `X ⊗ (p ≫ q ≫ r)` with the result, followed by
`X ⊗ ((p ≫ q) ◁ ε ▷ (t ≫ u))`, are the inverse tensorator that splits `X ⊗ (p ≫ q ≫ r)` into its three letters,
`whiskerLeftEquivCounit X ε` on the letters `(X ⊗ r) ≫ (X ⊗ s)`, the tensorator of `(t, u)`, and the tensorator that merges `X ⊗ p`,
`X ⊗ q`, `X ⊗ (t ≫ u)`.

Proof. `tensorLeftComp₃ X s t u` is the tensorator of `(t, u)` behind `X ⊗ s` followed by the tensorator of `(s, t ≫ u)` (its
definition); the cell is brought to the explicit form of `tensorLeftIso₁₁_innerCounit_letters₁` (coherence), which is used at the
letter `v := t ≫ u`. It remains to move the tensorator of `(t, u)` behind the split of `X ⊗ (p ≫ q ≫ r)` and behind the counit: two
interchanges (`whisker_exchange`), between coherence steps. -/
theorem tensorLeftIso₁₁_innerCounit_letters (X : B) {P₀ P₁ P₂ P₃ P₄ P₅ : B} {p : P₀ ⟶ P₁} {q : P₁ ⟶ P₂} {r : P₂ ⟶ P₃}
    {s : P₃ ⟶ P₂} (ε : r ≫ s ≅ 𝟙 P₂) (t : P₂ ⟶ P₄) (u : P₄ ⟶ P₅) :
    whiskerLeftIso (𝟙 X ⊗ₘ (p ≫ q ≫ r)) (tensorLeftComp₃ X s t u) ≪≫ tensorLeftComp X (p ≫ q ≫ r) (s ≫ t ≫ u) ≪≫ tensorLeftIso₁₁ X
        (Iso.refl _ ≪⊗≫ whiskerLeftIso (p ≫ q) (whiskerRightIso ε (t ≫ u)) ≪⊗≫ Iso.refl _ :
          (p ≫ q ≫ r) ≫ s ≫ t ≫ u ≅ p ≫ q ≫ t ≫ u) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorLeftComp₃ X p q r).symm ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) (whiskerRightIso (whiskerLeftEquivCounit X ε) ((𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) (tensorLeftComp X t u) ≪⊗≫
        tensorLeftComp₃ X p q (t ≫ u) ≪⊗≫ Iso.refl _ :
        (𝟙 X ⊗ₘ (p ≫ q ≫ r)) ≫ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u) ≅ 𝟙 X ⊗ₘ (p ≫ q ≫ t ≫ u)) := by
  have hθ : (Iso.refl _ ≪⊗≫ whiskerLeftIso (p ≫ q) (whiskerRightIso ε (t ≫ u)) ≪⊗≫ Iso.refl _ :
        (p ≫ q ≫ r) ≫ s ≫ t ≫ u ≅ p ≫ q ≫ t ≫ u) =
      (α_ (p ≫ q ≫ r) s (t ≫ u)).symm ≪≫
        whiskerRightIso (α_ p (q ≫ r) s ≪≫ whiskerLeftIso p (α_ q r s ≪≫ whiskerLeftIso q ε ≪≫ ρ_ q)) (t ≫ u) ≪≫ α_ p q (t ≫ u) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h0 : whiskerLeftIso (𝟙 X ⊗ₘ (p ≫ q ≫ r)) (tensorLeftComp₃ X s t u) =
      whiskerLeftIso (𝟙 X ⊗ₘ (p ≫ q ≫ r)) (whiskerLeftIso (𝟙 X ⊗ₘ s) (tensorLeftComp X t u)) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (p ≫ q ≫ r)) (tensorLeftComp X s (t ≫ u)) := by
    ext
    simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp]
  rw [h0, Iso.trans_assoc, hθ, tensorLeftIso₁₁_innerCounit_letters₁ X p q ε (t ≫ u)]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ (p ≫ q ≫ r)) ◁ ((𝟙 X ⊗ₘ s) ◁ (tensorLeftComp X t u).hom) ≫
          (tensorLeftComp₃ X p q r).inv ▷ ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ (t ≫ u)))) ⊗≫
        ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) ◁ (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ (t ≫ u)) ⊗≫
        (tensorLeftComp₃ X p q (t ≫ u)).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp₃ X p q r).inv ▷ ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u)) ≫
          ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q) ≫ (𝟙 X ⊗ₘ r)) ◁ ((𝟙 X ⊗ₘ s) ◁ (tensorLeftComp X t u).hom)) ⊗≫
        ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) ◁ (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ (t ≫ u)) ⊗≫
        (tensorLeftComp₃ X p q (t ≫ u)).hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ X p q r).inv ▷ ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u)) ⊗≫
        ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) ◁ (((𝟙 X ⊗ₘ r) ≫ (𝟙 X ⊗ₘ s)) ◁ (tensorLeftComp X t u).hom ≫
          (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ (t ≫ u))) ⊗≫
        (tensorLeftComp₃ X p q (t ≫ u)).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ X p q r).inv ▷ ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u)) ⊗≫
        ((𝟙 X ⊗ₘ p) ≫ (𝟙 X ⊗ₘ q)) ◁ ((whiskerLeftEquivCounit X ε).hom ▷ ((𝟙 X ⊗ₘ t) ≫ (𝟙 X ⊗ₘ u)) ≫
          𝟙 _ ◁ (tensorLeftComp X t u).hom) ⊗≫
        (tensorLeftComp₃ X p q (t ≫ u)).hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

end BraidedMonoidalBicategory

end Cattrace
